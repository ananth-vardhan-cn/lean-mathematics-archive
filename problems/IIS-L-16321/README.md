# Tilted lattice rectangles

The first failure of the tilted-rectangle minimum occurs at width 655. The least height is 104 and the predicted minimum is 115.

**iis:2611.00418** · IIS-L-16321 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A338885) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-16321) · [Journal paper](https://isitsolved.com/journal/1a3b14878e99)

## Verification

The site has received the paper and archive. A site replay slot has yet to be reserved.

- `LatticeRectangle.before_first_failure`
- `LatticeRectangle.first_minimum`
- `LatticeRectangle.predicted_minimum`

[Written proof](project/notes/Rectangles.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/3e56f3b8cfb3cd1030c837b32c3e98824eb0abac15610f5a5449da61c199692a/IIS-L-16321-lean.zip)

Archive SHA-256: `3e56f3b8cfb3cd1030c837b32c3e98824eb0abac15610f5a5449da61c199692a`.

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
python3 checks/check_rectangles.py
```

[Replay guide](../../docs/replay.md)
