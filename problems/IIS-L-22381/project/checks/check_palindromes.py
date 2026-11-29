"""Check the extremal cardinality directly, without the endpoint recurrence."""
from itertools import product


def scattered_palindromes(word):
    subsequences = {""}
    for a in word:
        subsequences |= {v + a for v in subsequences}
    return {v for v in subsequences if v and v == v[::-1]}


def main():
    maxima = []
    for n in range(13):
        words = ("".join(w) for w in product("01", repeat=n))
        observed = max(len(scattered_palindromes(w)) for w in words)
        alternating = ("01" * n)[:n]
        assert len(scattered_palindromes(alternating)) == observed
        expected = [0, 1, 2, 4][n] if n < 4 else 4 + maxima[n - 2] + maxima[n - 4]
        assert observed == expected
        maxima.append(observed)
    assert scattered_palindromes("0110") == {"0", "1", "00", "11", "010", "0110"}
    print(maxima)


if __name__ == "__main__":
    main()
