# Exponential random walk

For independent exponential(1) increments, the probability of staying above the square-root boundary through time n has exact logarithmic rate −1/2 + log(3/2) − (log 3)/4.

**iis:2611.00420** · IIS-L-34901 · Journal status on 30 November 2026 was **Accepted**.

[Original question](https://mathoverflow.net/questions/468731) · [Catalogue listing](https://isitsolved.com/longlist/IIS-L-34901) · [Journal paper](https://isitsolved.com/journal/1ac814d8ca0f)

## Verification

The site has received the paper and archive. A site replay slot has yet to be reserved.

- `ExponentialBarrier.normalized_running_minimum_rate`

[Written proof](project/notes/ExponentialBarrier.md) · [Lean declarations](project/ProofIndex.lean) · [Dependency lockfile](project/lake-manifest.json) · [Original source archive](https://files.isitsolved.com/files/19b82fb2c7030efa8c1c92ce07ce48ff53b34fc4e956a6c8ad62b548d9018920/IIS-L-34901-lean.zip)

Archive SHA-256: `19b82fb2c7030efa8c1c92ce07ce48ff53b34fc4e956a6c8ad62b548d9018920`.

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
python3 checks/check_exponential_barrier.py
```

[Replay guide](../../docs/replay.md)
