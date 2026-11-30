# Sierpiński carpet domination

The level-n Sierpiński carpet graph has domination number 2^(3n−2)+2 for every n ≥ 2.

**iis:2611.00403** · IIS-L-09235 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A291775) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-09235) · [Journal paper](https://isitsolved.com/journal/e5d246664de7)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/c0cb73d01bec) · [Receipt JSON](receipt.json)

- `Carpet.grid_domination_number`

[Written proof](project/papers/carpet.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/71e1b68725a40116afae947c945edca87e047e26f115482a7b5387b06fae2e40/IIS-L-09235-lean.zip)

Archive SHA-256: `71e1b68725a40116afae947c945edca87e047e26f115482a7b5387b06fae2e40`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
