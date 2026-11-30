# Binary palindromic subsequences

Alternating binary words attain the maximum number of distinct nonempty palindromic subsequences for every length. Barker’s recurrence holds, and the proposed generating function needs a different numerator.

**iis:2611.00422** · IIS-L-22381 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A306473) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-22381) · [Journal paper](https://isitsolved.com/journal/6ad01921a6f3)

## Verification

The site has received the paper and archive. A site replay slot has yet to be reserved.

- `BinaryPalindromes.source_maximum`
- `BinaryPalindromes.source_conjectures`
- `BinaryPalindromes.alternating_attains`

[Written proof](project/papers/Palindromes.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/31ad63c060a6320196e88bd670b2095321519d861abf0920eb9f72b1bc199c82/IIS-L-22381-lean.zip)

Archive SHA-256: `31ad63c060a6320196e88bd670b2095321519d861abf0920eb9f72b1bc199c82`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

## Independent calculation

Run from the same `project` directory.

```sh
python3 checks/check_palindromes.py
```

[Replay guide](../../docs/replay.md)
