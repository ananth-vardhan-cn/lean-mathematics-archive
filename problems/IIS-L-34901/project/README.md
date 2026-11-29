# The exact exponential rate for an exponential random walk above a square-root boundary

For independent exponential(1) increments, the probability of staying above the square-root boundary through time n has exact logarithmic rate −1/2 + log(3/2) − (log 3)/4.

Catalogue: IIS-L-34901 (https://isitsolved.com/longlist/IIS-L-34901)

Primary source: https://mathoverflow.net/questions/468731

The written argument is in notes/ExponentialBarrier.md.

## Replay

With elan installed, extract the archive into an empty directory and run from its root:

    lake exe cache get
    lake build

The cache command fetches prebuilt upstream mathlib artifacts and is optional. The local proof sources are compiled by Lake. Lean 4.24.0 and every library revision are pinned. ProofIndex.lean imports the results and prints their axiom dependencies.

- `ExponentialBarrier.normalized_running_minimum_rate`
