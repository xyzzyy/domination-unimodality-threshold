"""Exact certificates for total domination with large minimum degree."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from itertools import combinations

from flint import fmpz, fmpz_poly

from local_bounds import density_bounds, power_bound, trace_upper


X = fmpz_poly([0, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly()


@dataclass(frozen=True)
class Family:
    blocks: int
    singletons: int
    bundles: int
    width: int

    @property
    def clause_count(self):
        return 2 * self.blocks * self.singletons * self.bundles

    @property
    def split_order(self):
        return self.clause_count + self.blocks * (self.singletons + self.width * self.bundles)

    @property
    def minimum_degree(self):
        return self.width + 1


WITNESSES = (
    Family(80, 22, 53, 2),
    Family(55, 15, 161, 4),
    Family(170, 20, 7091, 9),
    Family(413, 23, 32642, 11),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def split_or_bipartite(family, bipartite=False):
    """Build the graph for small checks or explicit export by a caller."""
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    variable_count = m * (p + q * b)
    left_a = [[i * p + j for j in range(p)] for i in range(m)]
    left_b = [
        [range(m * p + (i * q + j) * b, m * p + (i * q + j + 1) * b) for j in range(q)]
        for i in range(m)
    ]
    edges = []
    clause = variable_count
    for i in range(m):
        for bundle in left_b[i]:
            for vertex in left_a[i] + left_a[(i + 1) % m]:
                edges.append((vertex, clause))
                edges.extend((member, clause) for member in bundle)
                clause += 1
    if bipartite:
        dummy = clause
        anchors = range(dummy + 1, dummy + 1 + family.minimum_degree)
        edges.extend((vertex, anchor) for anchor in anchors for vertex in range(variable_count))
        edges.extend((dummy, anchor) for anchor in anchors)
        return anchors.stop, edges
    edges.extend(combinations(range(variable_count), 2))
    return clause, edges


def multiply_matrices(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def matrix_power(matrix, exponent):
    one = type(matrix[0])(1)
    zero = type(matrix[0])(0)
    result = (one, zero, zero, one)
    while exponent:
        if exponent & 1:
            result = multiply_matrices(result, matrix)
        exponent //= 2
        if exponent:
            matrix = multiply_matrices(matrix, matrix)
    return result


def family_poly(family, x=X, bipartite=False):
    """Return the full polynomial. Pass a substitution for a uniform independent blow-up."""
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    free = ONE + x
    a_full = x**p
    b_hit = (free**b - ONE)**q
    a_not_full = free**p - a_full
    b_free = free**(b * q)
    matrix = (a_not_full * b_hit, a_not_full * b_hit, a_full * b_hit, a_full * b_free)
    aa, _, _, bb = matrix_power(matrix, m)
    if bipartite:
        return (aa + bb) * free**(family.clause_count + 1) * (free**(b + 1) - ONE)
    return (aa + bb) * free**family.clause_count


def nonempty_moments(width):
    """Mean and variance for the size of a uniform nonempty subset."""
    hit = 1 - Fraction(1, 2**width)
    mean = Fraction(width, 2) / hit
    variance = Fraction(width, 4) / hit - Fraction(width**2, 4) * (1 - hit) / hit**2
    return mean, variance


def tail_upper(radius, variance, max_increment):
    """Rational upper bound on a one-sided Bernstein tail."""
    exponent = radius**2 / (2 * (variance + Fraction(max_increment * radius, 3)))
    return (1 + exponent / 32)**-32


def phase_moments(family, bipartite):
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    free = family.clause_count
    extra_mean, extra_variance, extra_width = 0, 0, 0
    if bipartite:
        free += 1
        extra_mean, extra_variance = nonempty_moments(b + 1)
        extra_width = b + 1
    bundle_mean, bundle_variance = nonempty_moments(b)
    mean_a = Fraction(free + m * (2 * p + b * q), 2) + extra_mean
    mean_b = Fraction(free + m * p, 2) + m * q * bundle_mean + extra_mean
    variance_a = Fraction(free + m * b * q, 4) + extra_variance
    variance_b = Fraction(free + m * p, 4) + m * q * bundle_variance + extra_variance
    return free, (mean_a, variance_a, max(1, extra_width)), (mean_b, variance_b, max(b, extra_width))


def verify_windows(family, bipartite=False):
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    _, (mean_a, variance_a, width_a), (mean_b, variance_b, width_b) = phase_moments(family, bipartite)
    radius = abs(mean_b - mean_a) // 4 - 1
    require(radius >= 1, 'The phase means are too close.')
    centers = [round(center) for center in (min(mean_a, mean_b), (mean_a + mean_b) / 2, max(mean_a, mean_b))]
    windows = [(center - radius, center + radius) for center in centers]
    require(all(left[1] < right[0] for left, right in zip(windows, windows[1:])), 'Windows overlap.')

    # Divide by the larger pure-family mass. Bound the smaller and the mixed mass.
    empty_side = (1 - Fraction(1, 2**b))**q
    ratio = 2**p * empty_side
    relative_pure = power_bound(min(ratio, 1) / max(ratio, 1), m)
    mixed_parameter = m * m * empty_side
    require(mixed_parameter < 1, 'The mixed mass bound does not converge.')
    relative_mixed = mixed_parameter / (1 - mixed_parameter)
    tail_a = tail_upper(radius, variance_a, width_a)
    tail_b = tail_upper(radius, variance_b, width_b)
    outer_lower = relative_pure * (1 - 2 * max(tail_a, tail_b))
    middle_upper = tail_a + tail_b + relative_mixed
    require(relative_pure > 0 and 2 * max(tail_a, tail_b) < 1, 'Invalid outer lower bound.')
    require(outer_lower > middle_upper, 'The rational bounds do not certify a valley.')

    # Display outward-rounded rationals with six decimal places.
    scale = 10**6
    lower_units = outer_lower * scale // 1
    upper_units = -((-middle_upper * scale) // 1)
    n = family.split_order + (b + 2 if bipartite else 0)
    graph_type = 'bipartite' if bipartite else 'split'
    print(f'{graph_type} d={b + 1} n={n} m,p,q,b={m},{p},{q},{b}')
    print(f'  windows {windows}')
    print(f'  relative outer mass >= {lower_units // scale}.{lower_units % scale:06d}')
    print(f'  relative middle mass <= {upper_units // scale}.{upper_units % scale:06d}')
    return windows


def verify_local(family, bipartite=False):
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    free, phase_a, phase_b = phase_moments(family, bipartite)
    indices = (round(phase_a[0]), round((phase_a[0] + phase_b[0]) / 2), round(phase_b[0]))
    require(indices[0] < indices[1] < indices[2], 'Incorrect order of the coefficient indices.')

    hit = (1 - Fraction(1, 2**b))**q
    ratio = 2**p * hit
    normalizer = max(Fraction(1), ratio)
    a_mass = 1 / normalizer
    b_mass = ratio / normalizer
    matrix = tuple(value / normalizer for value in (ratio - hit, ratio - hit, hit, Fraction(1)))
    mass_a = (power_bound(a_mass, m), power_bound(a_mass, m, upward=True))
    mass_b = (power_bound(b_mass, m), power_bound(b_mass, m, upward=True))
    overlap = power_bound(hit / normalizer, m, upward=True)
    mixed = trace_upper(matrix, m) - mass_a[0] - mass_b[0] + overlap
    require(mixed >= 0, 'Invalid directed residual bound.')

    fair_a, fair_b = free + m * b * q, free + m * p
    extra = ((nonempty_moments(b + 1)[1], b + 1),) if bipartite else ()
    other_b = ((m * q * nonempty_moments(b)[1], b),) + extra
    densities_a = [density_bounds(index, fair_a, *phase_a[:2], extra) for index in indices]
    densities_b = [density_bounds(index, fair_b, *phase_b[:2], other_b) for index in indices]
    free_mean, free_variance = Fraction(free, 2), Fraction(free, 4)
    free_mode = density_bounds(round(free_mean), free, free_mean, free_variance)[1]
    outer = min(mass_a[0] * densities_a[end][0] + mass_b[0] * densities_b[end][0]
                for end in (0, 2)) - overlap * free_mode
    middle = mass_a[1] * densities_a[1][1] + mass_b[1] * densities_b[1][1] + mixed * free_mode
    require(outer > middle, 'The rational coefficient bounds do not certify a valley.')
    n = family.split_order + (b + 2 if bipartite else 0)
    graph_type = 'bipartite' if bipartite else 'split'
    print(f'{graph_type} d={b + 1} n={n} m,p,q,b={m},{p},{q},{b}')
    print(f'  strict valley at {indices}')
    print(f'  scaled outer coefficients >= {outer * 10**9 // 1}e-9')
    print(f'  scaled middle coefficient <= {-((-middle * 10**9) // 1)}e-9')
    return indices


def pure_width_two(exponent, bundles, index):
    """Extract [x^index](1+x)^exponent(2+x)^bundles in exact integers."""
    low, high = max(0, index - exponent), min(index, bundles)
    if low > high:
        return fmpz(0)
    term = fmpz.bin_uiui(exponent, index - low) * fmpz.bin_uiui(bundles, low) * 2**(bundles - low)
    total = term
    for count in range(low, high):
        denominator = 2 * (exponent - index + count + 1) * (count + 1)
        term = (term * (index - count) * (bundles - count)) // denominator
        total += term
    return total


def verify_exact_integers(family, indices):
    """Independent split certificate with exact pure counts and exact residual mass."""
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    require(b == 2, 'The integer extraction in this check requires width two.')
    free, singletons, bundles = family.clause_count, m * p, m * q
    n_a = free + 2 * bundles
    pure = [fmpz.bin_uiui(n_a, index - singletons)
            + pure_width_two(free + singletons, bundles, index - bundles) for index in indices]
    overlap_mode = fmpz(3)**bundles * fmpz.bin_uiui(free, free // 2)
    left, middle, right = pure[0] - overlap_mode, pure[1], pure[2] - overlap_mode
    a_other, b_hit = fmpz(2**p - 1), fmpz(3)**q
    aa, _, _, bb = matrix_power((a_other * b_hit, a_other * b_hit, b_hit, fmpz(4)**q), m)
    residual_variables = aa + bb - fmpz(4)**bundles - fmpz(2)**singletons * fmpz(3)**bundles + fmpz(3)**bundles
    require(residual_variables >= 0, 'Invalid exact residual count.')
    middle += residual_variables * fmpz.bin_uiui(free, free // 2)
    require(middle < min(left, right), 'Exact integers do not certify the valley.')
    print('Independent degree-3 split check using exact integers')
    for index, value in zip(indices, (left, middle, right)):
        digest = sha256(format(int(value), 'x').encode('ascii')).hexdigest()
        print(f'  index {index}: bound has {int(value).bit_length()} bits, SHA-256 of lowercase hex {digest}')


def brute_total(order, edges):
    masks = [0] * order
    for u, v in edges:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    counts = [0] * (order + 1)
    for selection in range(1 << order):
        if all(selection & mask for mask in masks):
            counts[selection.bit_count()] += 1
    return fmpz_poly(counts)


def brute_ordinary(order, edges):
    masks = [1 << vertex for vertex in range(order)]
    for u, v in edges:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    counts = [0] * (order + 1)
    for selection in range(1 << order):
        if all(selection & mask for mask in masks):
            counts[selection.bit_count()] += 1
    return fmpz_poly(counts)


def blow_up(order, edges, width, clique=False):
    lifted = [(u * width + i, v * width + j) for u, v in edges for i in range(width) for j in range(width)]
    if clique:
        lifted.extend((v * width + i, v * width + j) for v in range(order) for i, j in combinations(range(width), 2))
    return order * width, lifted


def clique_formula(order, edges, width):
    masks = [0] * order
    for u, v in edges:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    hit = (ONE + X)**width - ONE
    total = ZERO
    for selected in range(1 << order):
        term = ONE
        for vertex, mask in enumerate(masks):
            if selected & mask:
                if (selected >> vertex) & 1:
                    term *= hit
            elif (selected >> vertex) & 1:
                term *= hit - width * X
            else:
                term = ZERO
                break
        total = total + term
    return total


def check_thinning(order, edges):
    """Check both product-measure derivative identities at probability one half."""
    neighborhoods = [0] * order
    for u, v in edges:
        neighborhoods[u] |= 1 << v
        neighborhoods[v] |= 1 << u
    valid = [all(selection & mask for mask in neighborhoods) for selection in range(1 << order)]
    first = second = rank_first = rank_second = 0
    for selection, accepted in enumerate(valid):
        if not accepted:
            continue
        selected = [1 << vertex for vertex in range(order) if (selection >> vertex) & 1]
        deletable = [bit for bit in selected if valid[selection ^ bit]]
        essential = len(selected) - len(deletable)
        failed_pairs = sum(not valid[selection ^ u ^ v] for u, v in combinations(deletable, 2))
        first += essential
        second += essential * (essential - 1) - 2 * failed_pairs
        centered_rank = 2 * len(selected) - order
        rank_first += centered_rank
        rank_second += centered_rank**2 - order
    require((first, second) == (rank_first, rank_second), 'A thinning identity fails.')


def check_small():
    for args in [(2, 1, 1, 1), (2, 1, 1, 2), (3, 1, 1, 2)]:
        family = Family(*args)
        for bipartite in (False, True):
            n, edges = split_or_bipartite(family, bipartite)
            degrees = [0] * n
            for u, v in edges:
                degrees[u] += 1
                degrees[v] += 1
            require(min(degrees) == family.minimum_degree, 'Incorrect minimum degree.')
            require(brute_total(n, edges) == family_poly(family, bipartite=bipartite), 'Graph enumeration disagrees with transfer.')
    for order in range(1, 5):
        pairs = list(combinations(range(order), 2))
        for signature in range(1 << len(pairs)):
            edges = [edge for index, edge in enumerate(pairs) if (signature >> index) & 1]
            check_thinning(order, edges)
            total = brute_total(order, edges)
            for width in (2, 3):
                independent = brute_total(*blow_up(order, edges, width))
                require(independent == total((ONE + X)**width - ONE), 'Independent blow-up identity fails.')
                require(brute_total(*blow_up(order, edges, width, clique=True)) == clique_formula(order, edges, width), 'Clique blow-up identity fails.')
    for signature in range(1 << 6):
        order = 5
        pairs = [(u, v) for u in range(2) for v in range(2, order)]
        edges = [edge for index, edge in enumerate(pairs) if (signature >> index) & 1]
        prism = edges + [(u + order, v + order) for u, v in edges] + [(v, v + order) for v in range(order)]
        require(brute_total(2 * order, prism) == brute_ordinary(order, edges)**2, 'Prism identity fails.')
    print('Direct subset enumeration agrees with the transfer, blow-up, prism, and thinning formulas.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--integer-check', action='store_true', help='also check the degree-3 split witness with exact FLINT integers')
    args = parser.parse_args()
    check_small()
    for family in WITNESSES:
        indices = verify_local(family)
        verify_local(family, bipartite=True)
        if args.integer_check and family.width == 2:
            verify_exact_integers(family, indices)
    for family in (Family(377, 23, 247, 4), Family(1793, 26, 9218, 9)):
        verify_windows(family)


if __name__ == '__main__':
    main()
