# Polycube cell symmetries

The minimum number of inequivalent polycube cells minus n/48 is eventually periodic, with least period 48.

**iis:2611.00413** · IIS-L-18178 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A376798) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-18178) · [Journal paper](https://isitsolved.com/journal/0376545ad6ff)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/ce8e08e4859a) · [Receipt JSON](receipt.json)

- `CubeCells.minimum_polycube_period`
- `CubeCells.minimum_spec`

[Written proof](project/papers/PolycubePeriod.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/65429fdc6d43593dea518536b408015b5fdb13584ca61e5211c124996e27938b/IIS-L-18178-lean.zip)

Archive SHA-256: `65429fdc6d43593dea518536b408015b5fdb13584ca61e5211c124996e27938b`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
