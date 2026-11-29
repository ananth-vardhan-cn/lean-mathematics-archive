"""Check the finite barrier probability with a Poisson arrival-time recurrence."""
import math

import numpy as np


def log_probability(n):
    # At the kth barrier the count of arrivals must be at most k-1.
    conditional = np.array([1.0])
    log_mass = 0.0
    for k in range(1, n + 1):
        interval = 1.0 + math.sqrt(n) / (math.sqrt(k) + math.sqrt(k - 1))
        probabilities = [math.exp(-interval)]
        for j in range(1, k):
            term = probabilities[-1] * interval / j
            if term == 0.0:
                break
            probabilities.append(term)
        conditional = np.convolve(conditional, probabilities)[:k]
        mass = conditional.sum()
        log_mass += math.log(mass)
        conditional /= mass
    return log_mass


if __name__ == "__main__":
    assert math.isclose(log_probability(1), -2.0)
    assert math.isclose(log_probability(2), -4.0 + math.log(4.0 - math.sqrt(2.0)))
    rate = -0.5 + math.log(1.5) - 0.25 * math.log(3.0)
    for n in [8, 32, 128, 512, 2048]:
        value = log_probability(n) / n
        action = sum(
            (m - 1.0 - math.log(m))
            for k in range(1, n+1)
            for m in [1.0 + math.sqrt(n) / (math.sqrt(k) + math.sqrt(k-1))]
        )
        assert value <= -action / n + 1.e-12
        print(f"n={n:4d}  log probability / n={value:.9f}  finite upper bound={-action/n:.9f}")
    print(f"limiting rate {rate:.12f}")
