# Record approximations to √2

Every continued-fraction convergent of √2 after the initial 1 occurs among the fractions obtained when √2 + √n sets a new record for closeness to an integer. The initial 1 never occurs.

**iis:2611.00400** · IIS-L-15375 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A309815) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-15375) · [Journal paper](https://isitsolved.com/journal/810ac0364495)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/2a9fd7d3fda0) · [Receipt JSON](receipt.json)

- `SqrtTwoRecords.conjecture`
- `SqrtTwoRecords.initial_absent`

[Written proof](project/papers/SqrtTwoRecords.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/7231db687a6ec5df8d9d46c752a0cb0045d8edd378b693542c1f4f9aaf0a65d5/IIS-L-15375-lean.zip)

Archive SHA-256: `7231db687a6ec5df8d9d46c752a0cb0045d8edd378b693542c1f4f9aaf0a65d5`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
