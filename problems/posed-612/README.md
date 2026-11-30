# A gap in the rainbow-house coloring spectrum

In a proper edge-coloring of the complete graph on five vertices, the numbers of colors that can be used while avoiding a house-shaped subgraph with six different edge colors are exactly 5 and 7. Using 6 forces a rainbow house.

**iis:2611.00402** · posed-612 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://arxiv.org/html/2403.15602#S4.Thmthm2) · [Catalogue listing](https://isitsolved.com/posed?status=claimed#p612) · [Journal paper](https://isitsolved.com/journal/abd28dd7cf99)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/670b2b41f381) · [Receipt JSON](receipt.json)

- `HouseSpectrum.feasible_iff`
- `HouseSpectrum.not_an_interval`

[Written proof](project/notes/HouseSpectrum.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/8608bb91895f522a6903698811033851f6ccb5751e94f202f1103784cd2dedf6/posed-612-lean.zip)

Archive SHA-256: `8608bb91895f522a6903698811033851f6ccb5751e94f202f1103784cd2dedf6`.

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
python3 checks/check_house.py
```

[Replay guide](../../docs/replay.md)
