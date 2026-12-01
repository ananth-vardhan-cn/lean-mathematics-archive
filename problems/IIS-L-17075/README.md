# Least missing Lucas values

If Fₖ ≤ n < Fₖ₊₁, the smallest missing value in the Lucas sequences with bounded initial pair is (n+1)Fₖ₊₂ − FₖFₖ₊₁.

**iis:2611.00411** · IIS-L-17075 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A354414) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-17075) · [Journal paper](https://isitsolved.com/journal/b21af63c7608)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/3ca5f26843cd) · [Receipt JSON](receipt.json)

- `Katsumoto.A354414`
- `Katsumoto.difference_iff`

[Written proof](project/papers/Katsumoto.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/da7adf3319dcb223a5c4a8268d4cdd2765288d5d75d37bb05032da23664b6212/IIS-L-17075-lean.zip)

Archive SHA-256: `da7adf3319dcb223a5c4a8268d4cdd2765288d5d75d37bb05032da23664b6212`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
