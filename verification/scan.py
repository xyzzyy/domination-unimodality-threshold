"""Find candidate parameters for the exact finite certificates in verify.py."""

from math import ceil, exp, floor, log, log1p, sqrt


def scan_local(degree):
    width = degree - 1
    probability = 2.0 ** -width
    decay = -log1p(-probability)
    best = None
    for singletons in range(5, 70):
        balanced = singletons * log(2) / decay
        for bundles in sorted({floor(balanced), ceil(balanced)}):
            log_ratio = singletons * log(2) - bundles * decay
            hit = exp(-bundles * decay)
            ratio = exp(log_ratio)
            normalizer = max(1.0, ratio)
            discriminant = sqrt((ratio - hit - 1)**2 + 4 * (ratio - hit) * hit)
            eigenvalues = ((1 + ratio - hit + discriminant) / (2 * normalizer),
                           (1 + ratio - hit - discriminant) / (2 * normalizer))
            clauses = 2 * singletons * bundles
            order = clauses + singletons + width * bundles
            gap = (width * bundles * probability / (1 - probability) - singletons) / 2
            variance_a = (clauses + width * bundles) / 4
            variance_b = (clauses + singletons + bundles * (
                width / (1 - probability) - width**2 * probability / (1 - probability)**2)) / 4
            for blocks in range(2, 10000):
                if best and blocks * order >= best[0]:
                    break
                if blocks * log(eigenvalues[0]) >= 1:
                    break
                mass_a = exp(-max(0.0, log_ratio) * blocks)
                mass_b = exp(min(0.0, log_ratio) * blocks)
                mixed = sum(value**blocks for value in eigenvalues) - mass_a - mass_b
                peak_a, peak_b = mass_a / sqrt(variance_a), mass_b / sqrt(variance_b)
                z_a, z_b = blocks * gap**2 / (8 * variance_a), blocks * gap**2 / (8 * variance_b)
                outer = min(peak_a + peak_b * exp(-4 * z_b), peak_b + peak_a * exp(-4 * z_a))
                middle = peak_a * exp(-z_a) + peak_b * exp(-z_b) + mixed * sqrt(4 / clauses)
                if outer > middle * 1.04:
                    best = blocks * order, blocks, singletons, bundles
                    break
    return best


def scan_windows(degree):
    width = degree - 1
    probability = 2.0 ** -width
    decay = -log1p(-probability)
    best = None
    for singletons in range(2, 100):
        balanced = singletons * log(2) / decay
        for bundles in sorted({floor(balanced), ceil(balanced)}):
            if bundles < 1:
                continue
            log_ratio = abs(singletons * log(2) - bundles * decay)
            hit = exp(-bundles * decay)
            clauses = 2 * singletons * bundles
            order = clauses + singletons + width * bundles
            gap = abs(width * bundles * probability / (1 - probability) - singletons) / 2
            variance_a = (clauses + width * bundles) / 4
            variance_b = (clauses + singletons + bundles * (
                width / (1 - probability) - width**2 * probability / (1 - probability)**2)) / 4
            for blocks in range(2, min(30000, int(hit ** -0.5) + 1)):
                if best and blocks * order >= best[0]:
                    break
                mixed = blocks**2 * hit
                if mixed >= 1:
                    break
                mixed /= 1 - mixed
                relative_pure = exp(-blocks * log_ratio)
                radius = int(blocks * gap / 4) - 1
                if radius < 1:
                    continue
                tails = [
                    (1 + radius**2 / (64 * (blocks * variance + bound * radius / 3))) ** -32
                    for variance, bound in ((variance_a, 1), (variance_b, width))
                ]
                if 2 * max(tails) < 1 and relative_pure * (1 - 2 * max(tails)) > sum(tails) + mixed:
                    best = blocks * order, blocks, singletons, bundles
                    break
    return best


if __name__ == '__main__':
    print('Candidate tuples give split order, blocks, singletons, bundles.')
    for degree in (3, 5, 10, 12):
        print(f'd={degree}, local: {scan_local(degree)}, windows: {scan_windows(degree)}', flush=True)
