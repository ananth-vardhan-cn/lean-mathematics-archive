# Axial lattice images

Skutin’s union of normalized lattice images on an axis is a subgroup for an algebraic additive-group action. A six-dimensional multiplicative-group action gives a union containing 2 and 7 but missing 1. For the zero operator the stipulated least scale does not exist.

**iis:2611.00416** · IIS-L-36490 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://mathoverflow.net/questions/383352) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-36490) · [Journal paper](https://isitsolved.com/journal/d9b379356b41)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/a32ac0e6ef92) · [Receipt JSON](receipt.json)

- `Axial.AdditiveAction.subgroup`
- `Axial.Multiplicative.counterexample`
- `Axial.no_minimum_at_zero`

[Written proof](project/notes/Axial.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/5439a546a847734f404dbbb0897ab152f6b5931190ae5455fdad8244a374f7a7/IIS-L-36490-lean.zip)

Archive SHA-256: `5439a546a847734f404dbbb0897ab152f6b5931190ae5455fdad8244a374f7a7`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
