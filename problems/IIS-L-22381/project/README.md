# Alternating binary words maximize the number of distinct palindromic subsequences

Alternating binary words attain the maximum number of distinct nonempty palindromic subsequences for every length. Barker’s recurrence holds, and the proposed generating function needs a different numerator.

Catalogue: IIS-L-22381 (https://isitsolved.com/longlist/IIS-L-22381)

Primary source: https://oeis.org/A306473

The written argument is in papers/Palindromes.pdf.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `BinaryPalindromes.source_maximum`
- `BinaryPalindromes.source_conjectures`
- `BinaryPalindromes.alternating_attains`
