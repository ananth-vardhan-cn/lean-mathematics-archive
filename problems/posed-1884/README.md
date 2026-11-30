# Three colors on a triangular grid

Color the 45 points of a nine-row triangular grid with three colors. However you color them, three points of the same color form an equilateral triangle.

**iis:2611.00401** · posed-1884 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://arxiv.org/html/2405.12321#Thmquestion2) · [Catalogue listing](https://isitsolved.com/posed?status=claimed#p1884) · [Journal paper](https://isitsolved.com/journal/f5dd5b7c9f62)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/ecfb74e0c3b1) · [Receipt JSON](receipt.json)

- `TriangularRamsey.no_proper_three_coloring`

[Written proof](project/papers/triangular.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/11941f922491785cefc2e01230d439f00ecd0023756744d3ceec8baaa4518d80/posed-1884-lean.zip)

Archive SHA-256: `11941f922491785cefc2e01230d439f00ecd0023756744d3ceec8baaa4518d80`.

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
python3 checks/check_triangular.py
```

[Replay guide](../../docs/replay.md)
