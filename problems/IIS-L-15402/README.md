# Shortest equalization walks can overshoot

Starting from a pair of numbers, a shortest walk that makes them equal can finish arbitrarily far above a value reachable by a longer walk. From (18, 0), a shortest walk reaches (80, 80), while a longer walk reaches (64, 64).

**iis:2611.00414** · IIS-L-15402 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A316232) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-15402) · [Journal paper](https://isitsolved.com/journal/73c87c85ba66)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/b625da274607) · [Receipt JSON](receipt.json)

- `Equalizing.family`
- `Equalizing.refutes_table_conjecture`

[Written proof](project/notes/Equalizing.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/61d17b19d6b8246de0fb3acbb9b0ad1a8d532f55438b8ce601e0aa87635f5a6e/IIS-L-15402-lean.zip)

Archive SHA-256: `61d17b19d6b8246de0fb3acbb9b0ad1a8d532f55438b8ce601e0aa87635f5a6e`.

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
python3 checks/check_equalizing.py
```

[Replay guide](../../docs/replay.md)
