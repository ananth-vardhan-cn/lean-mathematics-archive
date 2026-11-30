# Fixed points in nearly increasing permutations

Fix m and choose a permutation of n elements uniformly among those whose longest increasing subsequence has length n−m. As n grows, the expected fraction of fixed points tends to the integral of sin(x)^(2m+1) from 0 to π/2. For m = 1, the limit is 2/3.

**iis:2611.00399** · posed-411 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://arxiv.org/html/2605.00378#S1.Thmtheorem6) · [Catalogue listing](https://isitsolved.com/posed?status=claimed#p411) · [Journal paper](https://isitsolved.com/journal/c33aa9679908)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/4b605c0b3431) · [Receipt JSON](receipt.json)

- `WallisEncoding.uniform_fixedPoint_proportions`

[Written proof](project/papers/wallis.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/37c83cb47fa5782c6f700318cf1763c51cfc621cba99f0b02f1598ac37ff84f7/posed-411-lean.zip)

Archive SHA-256: `37c83cb47fa5782c6f700318cf1763c51cfc621cba99f0b02f1598ac37ff84f7`.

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
python3 checks/check_wallis.py
```

[Replay guide](../../docs/replay.md)
