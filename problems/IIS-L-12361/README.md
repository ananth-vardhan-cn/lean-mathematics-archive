# Harmonic blocks

Minimal harmonic blocks at threshold R have consecutive-length ratio tending to exp(R). At threshold log φ the lengths are exactly the Fibonacci numbers, starting 1, 1, 2.

**iis:2611.00406** · IIS-L-12361 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A245800) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-12361) · [Journal paper](https://isitsolved.com/journal/3033fcd275cc)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/233a39b02b2d) · [Receipt JSON](receipt.json)

- `HarmonicGroups.A245800`

[Written proof](project/notes/HarmonicGroups.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/5f7d565b3e8cae9abc86cf7000092262507f7a735e457ada744356190f5e47f1/IIS-L-12361-lean.zip)

Archive SHA-256: `5f7d565b3e8cae9abc86cf7000092262507f7a735e457ada744356190f5e47f1`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
