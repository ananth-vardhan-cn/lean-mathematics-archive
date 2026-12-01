# Rotating stars

In Nagy’s rotating-star construction the second vertex of the 2-star overwrites the 1-star. No other vertices coincide.

**iis:2611.00410** · IIS-L-18572 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A385330) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-18572) · [Journal paper](https://isitsolved.com/journal/6ca85e1c79d8)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/ee1d4ddba503) · [Receipt JSON](receipt.json)

- `RotatingStars.only_overwrite`

[Written proof](project/papers/RotatingStars.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/afebc7832a60470259bd8af6f9800de7f783973ac7151eb34a5d76eeded2e64b/IIS-L-18572-lean.zip)

Archive SHA-256: `afebc7832a60470259bd8af6f9800de7f783973ac7151eb34a5d76eeded2e64b`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
