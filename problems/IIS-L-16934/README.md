# Four consecutive lazy-Lucas-Niven numbers are impossible

Write each positive integer in its lazy Lucas representation and count its ones. Among any four consecutive integers, at least one is not divisible by its own count.

**iis:2611.00405** · IIS-L-16934 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://oeis.org/A351721) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-16934) · [Journal paper](https://isitsolved.com/journal/bb70fbadf24f)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/a6d49aa6a8a9) · [Receipt JSON](receipt.json)

- `LazyLucas.no_four_lazy_lucas_niven`
- `LazyLucas.source_word`
- `LazyLucas.maximum_count`

[Written proof](project/notes/LazyLucas.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/b1a1b1c207d0251c566a0ff6a869873c74b2fe953c337c867bf3e7eff29a9939/IIS-L-16934-lean.zip)

Archive SHA-256: `b1a1b1c207d0251c566a0ff6a869873c74b2fe953c337c867bf3e7eff29a9939`.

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
python3 checks/check_lazy_lucas.py
```

[Replay guide](../../docs/replay.md)
