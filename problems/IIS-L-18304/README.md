# Nested Pythagorean triangles

At step 95, Huber’s greedy primitive right triangle has semiperimeter 10353. A different primitive right triangle of semiperimeter 10234 strictly encloses the preceding one.

**iis:2611.00409** · IIS-L-18304 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A379600) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-18304) · [Journal paper](https://isitsolved.com/journal/f63ab7c15dc2)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/9c30bd523813) · [Receipt JSON](receipt.json)

- `HuberTriangle.source_conjecture_false`

[Written proof](project/papers/HuberTriangles.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/34c57a8196612a43cb39e6d2ec69a0a4c2f34845b6ba9057b8e4b51520b5f761/IIS-L-18304-lean.zip)

Archive SHA-256: `34c57a8196612a43cb39e6d2ec69a0a4c2f34845b6ba9057b8e4b51520b5f761`.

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
python3 checks/check_triangle_fit.py
```

[Replay guide](../../docs/replay.md)
