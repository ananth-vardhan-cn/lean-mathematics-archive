# Growth in weighted trees

A continuous family of weighted prefix trees over the binary shift has no almost-sure exponential growth rate under an invariant probability measure.

**iis:2611.00415** · IIS-L-38105 · Journal status on 1 December 2026 was **Accepted**.

[Original question](https://mathoverflow.net/questions/182455) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-38105) · [Journal paper](https://isitsolved.com/journal/a235343d4954)

## Verification

The site’s Lean checker accepted the declarations below. [Public receipt](https://isitsolved.com/lean/receipts/0bd3e21acf70) · [Receipt JSON](receipt.json)

- `Kempton.counterexample`

[Written proof](project/notes/Kempton.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/099127ee7e6891ee20a31e166d1a2be6e46bba42b8f06ac6e236073dfc85d904/IIS-L-38105-lean.zip)

Archive SHA-256: `099127ee7e6891ee20a31e166d1a2be6e46bba42b8f06ac6e236073dfc85d904`.

Run from this problem folder with elan and the pinned Lean toolchain available.

```sh
cd project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

[Replay guide](../../docs/replay.md)
