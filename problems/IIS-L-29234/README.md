# Covariance on the simplex

The sharp dimension-independent Euclidean strong-concavity modulus of tr√(diag(p)−ppᵀ) is √2. This refutes the proposed modulus 2 under the standard half-modulus convention.

**iis:2611.00421** · IIS-L-29234 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://mathoverflow.net/questions/179651) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-29234) · [Journal paper](https://isitsolved.com/journal/891e6fbcf6c9)

## Verification

The site has received the paper and archive. A site replay slot has yet to be reserved.

- `SimplexCovariance.sharp_uniform_modulus`
- `SimplexCovariance.not_two_strongly_concave`

[Written proof](project/notes/Covariance.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/ec917c0ab92f81fce7988658340e4625c56b991aa81260f8da7b897b9dc1ba9c/IIS-L-29234-lean.zip)

Archive SHA-256: `ec917c0ab92f81fce7988658340e4625c56b991aa81260f8da7b897b9dc1ba9c`.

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
python3 checks/check_covariance.py
```

[Replay guide](../../docs/replay.md)
