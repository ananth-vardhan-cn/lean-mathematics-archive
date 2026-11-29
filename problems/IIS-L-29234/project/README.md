# The sharp Euclidean strong-concavity modulus for the categorical covariance trace is √2

The sharp dimension-independent Euclidean strong-concavity modulus of tr√(diag(p)−ppᵀ) is √2. This refutes the proposed modulus 2 under the standard half-modulus convention.

Catalogue: IIS-L-29234 (https://isitsolved.com/longlist/IIS-L-29234)

Primary source: https://mathoverflow.net/questions/179651

The written argument is in notes/Covariance.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `SimplexCovariance.sharp_uniform_modulus`
- `SimplexCovariance.not_two_strongly_concave`
