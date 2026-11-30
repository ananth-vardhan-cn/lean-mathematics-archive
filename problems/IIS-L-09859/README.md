# Theodorus spiral

Count the complete triangles in each turn of the Theodorus spiral. From one turn to the next, that count increases by 18, 19, 20 or 21. All four increases occur.

**iis:2611.00398** · IIS-L-09859 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A172164) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-09859) · [Journal paper](https://isitsolved.com/journal/fe50f620746a)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/05230961332e) · [Receipt JSON](receipt.json)

- `Theodorus.conjecture`

[Written proof](project/papers/Theodorus.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/f60e9f69e827e225e2d27f6adec564cefca64535803b98402076d582c600b273/IIS-L-09859-lean.zip)

Archive SHA-256: `f60e9f69e827e225e2d27f6adec564cefca64535803b98402076d582c600b273`.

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
python3 checks/check_crossings.py
```

[Replay guide](../../docs/replay.md)
