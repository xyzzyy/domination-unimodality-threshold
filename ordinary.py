"""Ordinary domination polynomials of the cyclic split witnesses.

For ordinary domination a clause vertex c may dominate itself, so a clause whose
two bundles are both empty is no longer forbidden: it forces c into the set
(weight x instead of 1 + x).  The clique is always dominated (if no variable is
selected, every clause is forced and every variable lies in some clause), so

    D(G, x) = sum over variable selections T of x^|T| (1+x)^#hit x^#unhit.

Track u = number of unselected singletons in a left block.  Right block i meets
left blocks i and i+1, so an empty right bundle leaves u_i + u_{i+1} of its 2p
clauses unhit.  With Y = (1+x)^b - 1,

    M[u, u'] = C(p, u) x^(p-u) * (Y (1+x)^(2p) + x^(u+u') (1+x)^(2p-u-u'))^q,
    D(G, x) = trace(M^m).

Replacing x^(u+u') (1+x)^(2p-u-u') by [u = u' = 0] (1+x)^(2p) gives the total
domination polynomial, which recovers the two-state transfer matrix in verify.py.

`--check` compares both transfer formulas with brute-force enumeration on small
graphs (needs python-flint).  Use `--certify` for rigorous bounds on selected
ordinary coefficients by complex ball arithmetic. Use `--smaller` to certify
the smaller ordinary and total witnesses. The default run evaluates both
polynomials for the four original split witnesses in floating point by an
aliased FFT on the unit circle.
"""

import argparse
from math import comb, isqrt, log, pi, sqrt

import numpy as np

from verify import WITNESSES, Family


def transfer_matrix(family, z, ordinary):
    """Normalized matrix: every vertex weight is divided by 2, so trace(M^m) = D(z) / 2^n."""
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    z = np.asarray(z, dtype=complex)
    h = (1 + z) / 2
    zh = z / 2
    nonempty = ((1 + z)**b - 1) / 2**b * h**(2 * p)
    u = np.arange(p + 1)
    s = u[:, None] + u[None, :]
    if ordinary:
        empty = 2.0**-b * h[..., None, None]**(2 * p - s) * zh[..., None, None]**s
    else:
        empty = np.where(s == 0, 2.0**-b, 0.0) * h[..., None, None]**(2 * p)
    bracket = (nonempty[..., None, None] + empty)**q
    left = np.array([comb(p, k) for k in u], dtype=float) / 2**p
    left = left * z[..., None]**(p - u)  # weight C(p,u) (1/2)^u (z/2)^(p-u)
    return left[..., :, None] * bracket


def batched_power(matrices, exponent):
    result = np.broadcast_to(np.eye(matrices.shape[-1], dtype=complex), matrices.shape).copy()
    base = matrices
    while exponent:
        if exponent & 1:
            result = result @ base
        exponent >>= 1
        if exponent:
            base = base @ base
    return result


def coefficient_window(family, ordinary, size, chunk=1 << 13):
    """Return (scale, c) with c[k mod size] approximately a_k / (2^n scale^m)."""
    perron = max(abs(np.linalg.eigvals(transfer_matrix(family, np.array(1.0), ordinary))))
    angles = 2 * pi * np.arange(size) / size
    values = np.empty(size, dtype=complex)
    for start in range(0, size, chunk):
        z = np.exp(1j * angles[start:start + chunk])
        mats = transfer_matrix(family, z, ordinary) / perron
        values[start:start + chunk] = np.trace(batched_power(mats, family.blocks), axis1=-2, axis2=-1)
    return perron, np.fft.fft(values) / size  # fft uses exp(-2 pi i jk/N): coefficient extraction


def analyse(family, size):
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    n = family.split_order
    out = {}
    for ordinary in (False, True):
        perron, c = coefficient_window(family, ordinary, size)
        out[ordinary] = (perron, c.real, abs(c.imag).max())
    # Scale to the units printed by verify.py: sqrt(2 pi) a_k / (2^(C + m b q) max(1, v)^m).
    e = (1 - 2.0**-b)**q
    v = 2**p * e
    rows = []
    for ordinary, (perron, c, imag) in out.items():
        log_scale = m * (p * log(2) + log(perron) - log(max(1.0, v)))
        rows.append((ordinary, log_scale, c, imag))
    return n, rows


def index_of(k, size):
    return k % size


def report(family, size, indices):
    n, rows = analyse(family, size)
    print(f'split d={family.minimum_degree} n={n} m,p,q,b={family.blocks},{family.singletons},{family.bundles},{family.width}  FFT size {size}')
    results = {}
    for ordinary, log_scale, c, imag in rows:
        name = 'ordinary D' if ordinary else 'total D_t'
        # c[k] approximates a_k / (2^n perron^m); multiply into verify.py units when not ordinary.
        vals = [c[index_of(k, size)] for k in indices]
        scaled = [sqrt(2 * pi) * val * np.exp(log_scale) for val in vals]
        lo, mid, hi = vals
        valley = mid < min(lo, hi)
        rel = (min(lo, hi) - mid) / mid
        print(f'  {name:11s} at {indices}: scaled {[f"{s:.9f}" for s in scaled]}'
              f'  strict valley: {valley}  margin {rel:+.4%}  (max |imag| {imag:.1e})')
        # Search the whole window for strict valleys (local max, local min, local max in the smoothed sense).
        start = indices[0] - 3 * (indices[2] - indices[0])
        stop = indices[2] + 3 * (indices[2] - indices[0])
        seg = np.array([c[index_of(k, size)] for k in range(start, stop)])
        pos = int(np.argmax(seg[: (len(seg) // 2)]))
        pos2 = len(seg) // 2 + int(np.argmax(seg[len(seg) // 2:]))
        dip = pos + int(np.argmin(seg[pos:pos2 + 1]))
        found = seg[dip] < min(seg[pos], seg[pos2])
        print(f'    peaks at {start + pos}, {start + pos2}; minimum between at {start + dip};'
              f' strict valley: {found}; depth {(min(seg[pos], seg[pos2]) - seg[dip]) / seg[dip]:+.4%}')
        results[ordinary] = valley
    return results


# ---------------------------------------------------------------------------
# Exact small checks


def exact_transfer(family, ordinary):
    from flint import fmpz_poly
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    one, x = fmpz_poly([1]), fmpz_poly([0, 1])
    free = one + x
    nonempty = (free**b - one) * free**(2 * p)
    size = p + 1
    mat = [[None] * size for _ in range(size)]
    for u in range(size):
        for w in range(size):
            if ordinary:
                empty = x**(u + w) * free**(2 * p - u - w)
            else:
                empty = free**(2 * p) if u == w == 0 else fmpz_poly()
            mat[u][w] = comb(p, u) * x**(p - u) * (nonempty + empty)**q

    def mul(a, c):
        return [[sum((a[i][k] * c[k][j] for k in range(size)), fmpz_poly()) for j in range(size)] for i in range(size)]

    result = [[one if i == j else fmpz_poly() for j in range(size)] for i in range(size)]
    base, e = mat, m
    while e:
        if e & 1:
            result = mul(result, base)
        e >>= 1
        if e:
            base = mul(base, base)
    return sum((result[i][i] for i in range(size)), fmpz_poly())


def check_small():
    from flint import ctx, fmpq
    from verify import ONE, X, brute_ordinary, brute_total, family_poly, split_or_bipartite
    for args in [(2, 1, 1, 1), (2, 1, 1, 2), (3, 1, 1, 2), (2, 2, 1, 1), (3, 2, 1, 1), (2, 1, 2, 1)]:
        family = Family(*args)
        n, edges = split_or_bipartite(family)
        exact_total = exact_transfer(family, False)
        exact_ordinary = exact_transfer(family, True)
        assert exact_total == brute_total(n, edges) == family_poly(family), args
        assert exact_ordinary == brute_ordinary(n, edges), args
        # Floating aliased FFT against the exact polynomial.
        exact = exact_ordinary.coeffs()
        _, c = coefficient_window(family, True, 64)
        perron = max(abs(np.linalg.eigvals(transfer_matrix(family, np.array(1.0), True))))
        approx = [c[k].real * 2**n * perron**family.blocks for k in range(n + 1)]
        assert max(abs(a - int(e)) for a, e in zip(approx, exact)) < 1e-6 * max(int(e) for e in exact), args
        # The rigorous enclosure must include every exact coefficient.
        scale = 2**(family.clause_count + family.blocks * family.width * family.bundles)
        for ordinary, polynomial in ((False, exact_total), (True, exact_ordinary)):
            bounds = coefficient_bounds(family, range(n + 1), ordinary=ordinary)
            assert all(bound.contains(fmpq(polynomial[k], scale)) for k, bound in enumerate(bounds)), args
        d = family.minimum_degree
        bipartite_polynomial = family_poly(family, bipartite=True)
        bipartite_scale = scale * 2 * (2**d - 1)
        bounds = coefficient_bounds(family, range(n + d + 2), ordinary=False, bipartite=True)
        # Allow for the conversion of the exact non-dyadic ratio to an Arb ball.
        with ctx.workprec(160):
            assert all(bound.contains(fmpq(bipartite_polynomial[k], bipartite_scale))
                       for k, bound in enumerate(bounds)), args
        if n + d + 1 <= 18:
            bipartite_order, edges = split_or_bipartite(family, bipartite=True)
            bipartite_ordinary = brute_ordinary(bipartite_order, edges)
            anchor_choices = (ONE + X)**d - ONE
            correction = X**family.clause_count * (anchor_choices - X**d)
            # Delete the anchors. The isolated dummy must be selected, so it
            # would dominate every deleted anchor in the original graph.
            anchor_free = brute_ordinary(n + 1, [(u, v) for u, v in edges if max(u, v) <= n])
            assert bipartite_ordinary - anchor_free == (ONE + X) * anchor_choices * exact_ordinary - correction, args
            excess = X * exact_ordinary - anchor_free
            assert all(a >= 0 for a in excess.coeffs()), args
            m, p, q, b = args
            assert excess(1) <= exact_ordinary(1) * (fmpq(m * p, 2**(2 * q)) +
                                                    fmpq(m * b * q, 2**(2 * p))), args
            bounds = coefficient_bounds(family, range(bipartite_order + 1), bipartite=True)
            with ctx.workprec(160):
                assert all(bound.contains(fmpq(bipartite_ordinary[k], bipartite_scale))
                           for k, bound in enumerate(bounds)), args
    print('Exact small counts agree with the transfer formulas, FFT evaluation, and Arb enclosures.')


def _evaluate_scaled(family, z, ordinary, bipartite):
    """Evaluate the scaled transfer polynomial, before bipartite corrections."""
    from flint import acb_mat
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    h = (1 + z) / 2
    all_clauses_free = h**(2 * p)
    nonempty = ((1 + z)**b - 1) * all_clauses_free / 2**b
    if not ordinary:
        full = z**p
        not_full = (1 + z)**p - full
        constrained = nonempty**q
        unconstrained = (h**b * all_clauses_free)**q
        matrix = acb_mat([[not_full * constrained, not_full * constrained],
                          [full * constrained, full * unconstrained]])
    else:
        empty = [(z / 2)**j * h**(2 * p - j) / 2**b for j in range(2 * p + 1)]
        right = [(nonempty + weight)**q for weight in empty]
        left = [comb(p, u) * z**(p - u) for u in range(p + 1)]
        matrix = acb_mat([[left[u] * right[u + w] for w in range(p + 1)]
                          for u in range(p + 1)])
    result = (matrix**m).trace()
    if bipartite:
        d = family.minimum_degree
        # In the ordinary case allow any nonempty choice of the anchors and
        # dummy here. Account for uncovered vertices after inversion.
        anchors = (1 + z)**(d + 1) - 1 if ordinary else (1 + z) * ((1 + z)**d - 1)
        result *= anchors / (2 * (2**d - 1))
    return result


def coefficient_bounds(family, indices, ordinary=True, bipartite=False, *, grid_check=False):
    """Return Arb enclosures for coefficients divided by the pure-A count.

    Use a truncated roots-of-unity sum. Bound the omitted terms with the fair
    clause choices and bound aliasing with two positive real evaluations.
    For bipartite ordinary domination, subtract the exact nonempty-anchor
    correction and bound the anchor-free selections that fail variable coverage.
    """
    from flint import acb, arb, ctx
    clauses = family.clause_count
    d = family.minimum_degree
    order = family.split_order + (d + 1 if bipartite else 0)
    scale = isqrt(order) + 1
    grid = 32 * scale + 1  # odd so all nonzero frequencies form conjugate pairs
    clause_root = isqrt(clauses)
    # The second method uses the rational bounds proved in FourierCertificate.
    # Its polynomial cosine bound needs more frequencies than the Gaussian bound.
    width = 6 if grid_check else 4
    stop = min((grid - 1) // 2, (width * grid + clause_root - 1) // clause_root)
    with ctx.workprec(96):
        mass = _evaluate_scaled(family, acb(1), ordinary, bipartite).real
        samples = [_evaluate_scaled(family, acb(arb(2 * j) / grid).exp_pi_i(), ordinary, bipartite)
                   for j in range(1, stop + 1)]
        tail = arb(0)
        if stop < (grid - 1) // 2:
            if grid_check:
                decay = 1 - 2 * (arb(stop + 1) / grid)**2
                tail = mass * decay**(clauses // 2 if ordinary else clauses)
            else:
                theta = 2 * arb.pi() * (stop + 1) / grid
                # C/2 fair clauses give |cos(theta/2)|^(C/2) <= exp(-C theta^2/16).
                tail = mass * (-clauses * theta**2 / 16).exp()
            if ordinary:
                # At most 2^(-C/2) of all subsets have a selection forcing
                # more than C/2 clauses and satisfy every forced clause.
                heavy = arb(2)**(family.singletons * family.blocks - clauses // 2)
                # The normalized bipartite choices have total weight below 2.
                tail += 2 * heavy if bipartite else heavy
        tau = arb(1) / scale
        r, s = (1 + tau, 1 - tau) if grid_check else (tau.exp(), (-tau).exp())
        mass_hi = _evaluate_scaled(family, acb(r), ordinary, bipartite).real
        mass_lo = _evaluate_scaled(family, acb(s), ordinary, bipartite).real
        anchor_free_loss = arb(0)
        if ordinary and bipartite:
            m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
            anchor_scale = 2 * (2**d - 1)
            pure_a_count = arb(2)**(clauses + m*b*q) * anchor_scale
            # An uncovered variable must omit every one of its incident clauses.
            # If any is forced the event is impossible. Otherwise all are fair.
            uncovered = m*p*arb(2)**(-2*q) + m*b*q*arb(2)**(-2*p)
            if grid_check:
                uncovered = m * (p + b*q) * arb(2)**(-2 * min(p, q))
            anchor_free_loss = mass * uncovered / anchor_scale
            if grid_check:
                # Bound every rank by the entire discarded proper-anchor mass.
                anchor_free_loss += 2**d / pure_a_count
        bounds = []
        for k in indices:
            partial = mass + 2 * sum(
                (value * acb(arb(-2 * ((j * k) % grid)) / grid).exp_pi_i()).real
                for j, value in enumerate(samples, 1)
            )
            approximate = partial / grid
            # Bound both alias tails by positive real evaluations.
            if grid_check:
                alias = mass_hi / r**(k + grid) + mass_lo / s**max(0, k - grid)
            else:
                alias = mass_hi * (-(k + grid) * tau).exp() + mass_lo * ((k - grid) * tau).exp()
            if ordinary and bipartite and not grid_check and 0 < k - clauses < d:
                # A proper nonempty anchor choice with no variable or dummy
                # leaves the other anchors undominated and forces all clauses.
                approximate -= comb(d, k - clauses) / pure_a_count
            bounds.append((approximate - tail - alias - anchor_free_loss).union(approximate + tail))
        return bounds


def certify_valley(family, indices, *, ordinary=True, bipartite=False, grid_check=False):
    """Compare rigorous coefficient bounds and return outward-rounded values."""
    from flint import ctx
    first, center, last = indices
    order = family.split_order + (family.minimum_degree + 1 if bipartite else 0)
    if not 0 <= first < center < last <= order:
        raise ValueError(f'Expected three increasing coefficient indices in [0, {order}].')
    left, middle, right = coefficient_bounds(family, indices, ordinary, bipartite, grid_check=grid_check)
    with ctx.workprec(96):
        lower = min((left * 10**12).lower(), (right * 10**12).lower())
        upper = (middle * 10**12).upper()
        outer_floor = int(lower.floor().unique_fmpz())
        middle_ceil = int(upper.ceil().unique_fmpz())
    if outer_floor <= middle_ceil:
        raise ValueError(f'The coefficient bounds do not certify a valley at {indices}.')
    return outer_floor, middle_ceil


SIZES = {3: 1 << 14, 5: 1 << 14, 10: 1 << 18, 12: 1 << 20}
INDICES = {
    3: (99280, 99547, 99813),
    5: (151360, 151744, 152128),
    10: (29537415, 29541873, 29546331),
    12: (384222160, 384237896, 384253632),
}
TOTAL_BIPARTITE = {
    3: (99282, 99549, 99816),
    5: (151363, 151747, 152131),
    10: (29537421, 29541878, 29546336),
    12: (384222167, 384237903, 384253639),
}
CERTIFIED_ORDINARY = INDICES | {3: (99300, 99493, 99790)}
CERTIFIED_ORDINARY_BIPARTITE = {
    3: (99302, 99495, 99792),
    5: (151363, 151747, 152131),
    10: (29537421, 29541879, 29546337),
    12: (384222167, 384237903, 384253639),
}

SMALLER_TOTAL = (
    (Family(68, 22, 53, 2), (84508, 84518, 84792), (84510, 84520, 84794)),
    (Family(39, 15, 161, 4), (107445, 107474, 107834), (107448, 107477, 107838)),
    (Family(151, 18, 6382, 9), (21686967, 21690112, 21690440), (21686973, 21690118, 21690446)),
    (Family(430, 19, 26965, 11), (284094063, 284094741, 284104808), (284094069, 284094748, 284104814)),
)
SMALLER_ORDINARY = (
    (Family(69, 22, 53, 2), (85733, 85776, 86042)),
    (Family(42, 15, 161, 4), (115707, 115729, 116137)),
    (Family(138, 18, 6382, 9), (19820928, 19822078, 19822550)),
    (Family(375, 21, 29804, 11), (296190643, 296201980, 296202343)),
)


def print_certificate(family, indices, *, ordinary=True, bipartite=False, grid_check=False):
    outer, middle = certify_valley(family, indices, ordinary=ordinary, bipartite=bipartite, grid_check=grid_check)
    degree = family.minimum_degree
    order = family.split_order + (degree + 1 if bipartite else 0)
    polynomial = 'ordinary' if ordinary else 'total'
    graph = 'bipartite' if bipartite else 'split'
    print(f'{polynomial} {graph} d={degree} n={order} strict valley at {indices}')
    print(f'  scaled outer coefficients >= {outer}e-12')
    print(f'  scaled middle coefficient <= {middle}e-12')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--degrees', type=int, nargs='*', default=[3, 5, 10, 12])
    parser.add_argument('--certify', action='store_true', help='certify the original ordinary examples')
    parser.add_argument('--smaller', action='store_true', help='certify the smaller ordinary and total examples')
    parser.add_argument('--grid-check', action='store_true',
                        help='check all original and smaller examples with rational alias and tail bounds')
    args = parser.parse_args()
    if args.grid_check:
        args.certify = args.smaller = True
    if args.check:
        check_small()
    if args.certify:
        for family in WITNESSES:
            d = family.minimum_degree
            if d in args.degrees:
                if args.grid_check:
                    print_certificate(family, INDICES[d], ordinary=False, grid_check=True)
                    print_certificate(family, TOTAL_BIPARTITE[d], ordinary=False, bipartite=True, grid_check=True)
                print_certificate(family, CERTIFIED_ORDINARY[d], grid_check=args.grid_check)
                print_certificate(family, CERTIFIED_ORDINARY_BIPARTITE[d], bipartite=True, grid_check=args.grid_check)
    if args.smaller:
        for family, split_indices, bipartite_indices in SMALLER_TOTAL:
            if family.minimum_degree in args.degrees:
                print_certificate(family, split_indices, ordinary=False, grid_check=args.grid_check)
                print_certificate(family, bipartite_indices, ordinary=False, bipartite=True, grid_check=args.grid_check)
        for family, indices in SMALLER_ORDINARY:
            if family.minimum_degree in args.degrees:
                print_certificate(family, indices, grid_check=args.grid_check)
    if args.certify or args.smaller:
        return
    for family in WITNESSES:
        d = family.minimum_degree
        if d in args.degrees:
            report(family, SIZES[d], INDICES[d])



# ---------------------------------------------------------------------------
# Rational certificate for the ordinary polynomial of a split witness


def residual_upper(family):
    """Directed upper bound on the residual mass relative to the larger pure mass.

    Units follow verify.py: the matrix N = M / (2^-p max(1, v)) has trace equal to
    the total mass divided by the larger pure mass.  The pure families (all
    singletons selected, or all right bundles nonempty) have no unhit clauses, so
    their masses and their intersection are exactly those of the total polynomial.
    """
    from fractions import Fraction
    from local_bounds import DYADIC, power_bound, rounded
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    e = (1 - Fraction(1, 2**b))**q
    v = 2**p * e
    norm = max(Fraction(1), v)
    size = p + 1
    base = [[rounded(comb(p, u) * ((1 - Fraction(1, 2**b)) + Fraction(1, 2**(b + u + w)))**q / norm, True)
             for w in range(size)] for u in range(size)]

    def mul(a, c):
        return [[(sum(a[i][k] * c[k][j] for k in range(size)) + DYADIC - 1) // DYADIC
                 for j in range(size)] for i in range(size)]

    result = [[DYADIC if i == j else 0 for j in range(size)] for i in range(size)]
    k = m
    while k:
        if k & 1:
            result = mul(result, base)
        k >>= 1
        if k:
            base = mul(base, base)
    total = Fraction(sum(result[i][i] for i in range(size)), DYADIC)
    mass_a = power_bound(1 / norm, m)
    mass_b = power_bound(v / norm, m)
    overlap = power_bound(e / norm, m, upward=True)
    return total - mass_a - mass_b + overlap, (mass_a, power_bound(1 / norm, m, upward=True)), \
        (mass_b, power_bound(v / norm, m, upward=True)), overlap


def certify_ordinary(family, indices, precomputed=None):
    """Certify a strict valley of D(G, x) at the given indices with rational bounds.

    A residual configuration with h unhit clauses has C - h fair clause choices.
    Those with h <= C/2 have point probabilities at most the mode of Bin(C/2, 1/2).
    Those with h > C/2 have total weight at most 2^(-C/2) in units of D(1)/2^n,
    hence at most 2^(pm - C/2) relative to the larger pure mass.
    """
    from fractions import Fraction
    from local_bounds import density_bounds
    from verify import nonempty_moments, phase_moments
    m, p, q, b = family.blocks, family.singletons, family.bundles, family.width
    free, phase_a, phase_b = phase_moments(family, False)
    residual, mass_a, mass_b, overlap = precomputed or residual_upper(family)
    other_b = ((m * q * nonempty_moments(b)[1], b),)
    dens_a = [density_bounds(k, free + m * b * q, *phase_a[:2]) for k in indices]
    dens_b = [density_bounds(k, free + m * p, *phase_b[:2], other_b) for k in indices]
    half = free // 2
    mode_full = density_bounds(free // 2, free, Fraction(free, 2), Fraction(free, 4))[1]
    mode_half = density_bounds(half // 2, half, Fraction(half, 2), Fraction(half, 4))[1]
    heavy = 3 * Fraction(2)**(p * m - free // 2)  # sqrt(2 pi) < 3 times the mass bound
    outer = min(mass_a[0] * dens_a[i][0] + mass_b[0] * dens_b[i][0] for i in (0, 2)) - overlap * mode_full
    middle = mass_a[1] * dens_a[1][1] + mass_b[1] * dens_b[1][1] + residual * mode_half + heavy
    return outer, middle, residual


def search_certificate(family, step=4, span=120):
    """Try index triples around the phase means and their midpoint (rational check)."""
    from verify import phase_moments
    _, a, b = phase_moments(family, False)
    lo, hi = sorted((round(a[0]), round(b[0])))
    best = None
    pre = residual_upper(family)
    for left in range(lo, lo + span + 1, step):
        for right in range(hi - span, hi + 1, step):
            for middle in range((left + right) // 2 - span, (left + right) // 2 + span + 1, step):
                outer, mid, residual = certify_ordinary(family, (left, middle, right), pre)
                if best is None or outer - mid > best[0]:
                    best = (outer - mid, (left, middle, right), outer, mid, residual)
    return best


if __name__ == '__main__':
    main()
