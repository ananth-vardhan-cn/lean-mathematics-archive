# Primitive sphere chains

There is a uniform finite upper bound on simple shared-triple chains of primitive sphere-radius quadruples. This disproves arbitrarily long chains and rules out an infinite one.

**iis:2611.00404** · IIS-L-18760 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A390148) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-18760) · [Journal paper](https://isitsolved.com/journal/26a78eaa44eb)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/ef75ade396f2) · [Receipt JSON](receipt.json)

- `HohnGraph.bounded_sphere_chains`

[Written proof](project/papers/HohnChains.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/7a7bf7f4dcd4b5d92fd343f1db32e1319fe90ec1bb7df1e2c44dd8264a08edd1/IIS-L-18760-lean.zip)

Archive SHA-256: `7a7bf7f4dcd4b5d92fd343f1db32e1319fe90ec1bb7df1e2c44dd8264a08edd1`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
