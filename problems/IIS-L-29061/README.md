# Symmetric polynomial squares

Let S₁ and S₂ be symmetric polynomials with rational coefficients in at least five variables. Then S₁ + xᵢS₂ is a polynomial square exactly when S₂ is zero and S₁ is already a square.

**iis:2611.00419** · IIS-L-29061 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://mathoverflow.net/questions/58717) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-29061) · [Journal paper](https://isitsolved.com/journal/3522e58d0922)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/a05f4783ace2) · [Receipt JSON](receipt.json)

- `SquarePencil.symmetric_square_iff`

[Written proof](project/notes/SquarePencil.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/036084d9fea4a27813da15336915da25429511b366c85715eeab34e536a49e3f/IIS-L-29061-lean.zip)

Archive SHA-256: `036084d9fea4a27813da15336915da25429511b366c85715eeab34e536a49e3f`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
