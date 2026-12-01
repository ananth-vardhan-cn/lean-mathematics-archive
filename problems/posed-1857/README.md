# Signed chromatic polynomials

Two signed complete graphs on eight vertices have identical even and odd chromatic polynomials and belong to different switching-isomorphism classes.

**iis:2611.00408** · posed-1857 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://arxiv.org/html/2407.00883#S2.Thmthm7) · [Catalogue listing](https://isitsolved.com/posed?status=claimed#p1857) · [Journal paper](https://isitsolved.com/journal/7216ab31d18a)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/3fe0b7331891) · [Receipt JSON](receipt.json)

- `SignedExample.cochromatic_complete_graphs`

[Written proof](project/papers/signed_chromatic.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/790652b8b5c73f0b3dfdac1d7bd8d016bc543a95337410a427a1f9992e329168/posed-1857-lean.zip)

Archive SHA-256: `790652b8b5c73f0b3dfdac1d7bd8d016bc543a95337410a427a1f9992e329168`.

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
python3 checks/check_signed_chromatic.py
```

[Replay guide](../../docs/replay.md)
