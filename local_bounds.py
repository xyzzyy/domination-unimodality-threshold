"""Rational coefficient bounds from the Fourier inversion formula."""

from fractions import Fraction
from math import isqrt


DYADIC = 1 << 96


def rounded(value, upward):
    return -((-value * DYADIC) // 1) if upward else (value * DYADIC) // 1


def power_bound(value, exponent, upward=False):
    """Return a directed rational bound on a nonnegative power."""
    base = rounded(value, upward)
    result = DYADIC
    adjustment = DYADIC - 1 if upward else 0
    while exponent:
        if exponent & 1:
            result = (result * base + adjustment) // DYADIC
        exponent //= 2
        if exponent:
            base = (base * base + adjustment) // DYADIC
    return Fraction(result, DYADIC)


def trace_upper(matrix, exponent):
    """Round each matrix product upward on a fixed dyadic grid."""
    def multiply(left, right):
        a, b, c, d = left
        e, f, g, h = right
        entries = (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)
        return tuple((value + DYADIC - 1) // DYADIC for value in entries)

    base = tuple(rounded(value, upward=True) for value in matrix)
    result = (DYADIC, 0, 0, DYADIC)
    while exponent:
        if exponent & 1:
            result = multiply(result, base)
        exponent //= 2
        if exponent:
            base = multiply(base, base)
    return Fraction(result[0] + result[3], DYADIC)


def exponential_bounds(z):
    """Use the two directed Taylor polynomials for exp(-z)."""
    total = term = Fraction(1)
    for degree in range(1, 19):
        term *= -z / degree
        total += term
    return max(Fraction(0), total + term * -z / 19), total


def density_bounds(index, free, mean, variance, other=()):
    """Enclose sqrt(2*pi) times the point probability of a sum.

    The sum has at least `free` independent fair Bernoulli terms.
    Each nonfair group gives its total variance and maximum range length.
    """
    c = Fraction(free - 1, 8)
    c_root_floor = isqrt(c.numerator // c.denominator)
    fair_variance = Fraction(free, 4)
    a = (fair_variance / 2 + sum(value * width for value, width in other)) / 6
    b = (fair_variance + sum(value * width**2 for value, width in other)) / 32
    # Bound the Fourier integral error, then multiply it by sqrt(2*pi) < 3.
    error = a / (2 * c**2) + 3 * b / (4 * c**2 * c_root_floor)
    error += 1 / (3 * variance * (1 + Fraction(9, 2) * variance))

    scale = 1 << 48
    sigma = isqrt(variance.numerator * scale**2 // variance.denominator)
    z = (index - mean)**2 / (2 * variance)
    exp_low, exp_high = exponential_bounds(z)
    return max(Fraction(0), exp_low * scale / (sigma + 1) - error), exp_high * scale / sigma + error
