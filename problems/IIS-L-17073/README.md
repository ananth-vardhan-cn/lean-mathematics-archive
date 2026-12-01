# Generalized ménage counts

The generalized ménage counts increase strictly with the gcd of the displacement and the size, apart from the specified six-seat exception.

**iis:2611.00412** · IIS-L-17073 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A354408) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-17073) · [Journal paper](https://isitsolved.com/journal/319b4531735f)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/3f39461901fd) · [Receipt JSON](receipt.json)

- `Menage.strict_gcd_order`
- `Menage.first_minimum`
- `Menage.exceptional_values`

[Written proof](project/notes/Menage.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/aab6f3a2ecc3d83eba02690b18e86992581cd6c7795acd8bcc15c1794b84e82f/IIS-L-17073-lean.zip)

Archive SHA-256: `aab6f3a2ecc3d83eba02690b18e86992581cd6c7795acd8bcc15c1794b84e82f`.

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
c++ -O2 -std=c++17 checks/check_menage.cpp -o /tmp/check_menage
/tmp/check_menage
```

[Replay guide](../../docs/replay.md)
