# Lattice polygons in a disk

At radius eight a half-lattice center permits polygon area 189, exceeding the lattice-centered maximum 186.

**iis:2611.00407** · IIS-L-18601 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://oeis.org/A386538) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-18601) · [Journal paper](https://isitsolved.com/journal/460c5f19b21a)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/b5be7fb0110c) · [Receipt JSON](receipt.json)

- `HuberDisk.refutes_center_conjecture`

[Written proof](project/papers/HuberDisk.pdf) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/33b4e29da6e292a06c0973ae2f1273973a1a09347cd22321c483ca0343cab1a2/IIS-L-18601-lean.zip)

Archive SHA-256: `33b4e29da6e292a06c0973ae2f1273973a1a09347cd22321c483ca0343cab1a2`.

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
python3 checks/check_huber_disk.py
```

[Replay guide](../../docs/replay.md)
