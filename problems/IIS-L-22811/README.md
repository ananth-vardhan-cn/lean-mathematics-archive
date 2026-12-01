# Greedy fourth powers

Dobbelaere’s greedy fourth-power sequence satisfies a(n) = 2a(n−12) for every n > 25. Its terms consist of twelve explicitly determined odd seeds times powers of two.

**iis:2611.00417** · IIS-L-22811 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A321291) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-22811) · [Journal paper](https://isitsolved.com/journal/809776387f37)

## Verification

The site has scheduled a Lean replay for this archive. [Public receipt](https://isitsolved.com/lean/receipts/6a2e7523dd62)

- `QuarticGreedy.greedy_explicit`
- `QuarticGreedy.greedy_doubling`

[Written proof](project/papers/Quartic.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/7668c904464a85a13c4050546a5704bb7273a92d5a71829c745da20751a7c57b/IIS-L-22811-lean.zip)

Archive SHA-256: `7668c904464a85a13c4050546a5704bb7273a92d5a71829c745da20751a7c57b`.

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
python3 checks/check_quartic.py
```

[Replay guide](../../docs/replay.md)
