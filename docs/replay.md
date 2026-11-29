# Replaying a proof

Every catalogue ID has its own Lake project under `problems/<ID>/project/`. The problem README links the precise claim, original question, written argument and main Lean declarations. Time-stamped site receipts appear beside the problems that have them.

## Build a theorem locally

Install [elan](https://github.com/leanprover/elan) and select a problem directory. For example, run these commands from the repository root for the Theodorus spiral.

```sh
cd problems/IIS-L-09859/project
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

The toolchain file selects Lean 4.24.0. The Lake manifest pins mathlib to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and pins its dependencies. The cache command downloads upstream build artifacts. Lake compiles the local proof files and `ProofIndex.lean` prints the axiom dependencies of the named theorems.

## Check the archive and receipt

The following commands run from the repository root with Python 3.9 or later.

```sh
python3 scripts/verify.py
python3 scripts/verify.py IIS-L-09859 --archives
```

The first command checks the local source manifests, theorem lists and accepted receipt records. The second also downloads the exact submitted ZIP, checks its SHA-256 and compares each archive member against its local counterpart. Omit the catalogue ID to do this for every public archive. To enable the offline inventory check on pushes and pull requests, a repository maintainer can copy the [example GitHub Actions workflow](integrity-workflow-example.yml) to `.github/workflows/integrity.yml`. The commands in the preceding section perform a Lean build.

For a site-accepted proof, `receipt.json` is a copy of the public checker response. The receipt identifies the checked archive by its SHA-256, lists the declarations and records whether the build used proof placeholders, extra axioms or native evaluation. The public receipt link gives the site's own record. Some papers establish additional statements in prose. Use the declarations listed on the receipt when describing the scope of Lean verification.

## Independent calculations

The [recorded outputs](independent-checks.txt) cover 15 verification programs executed on 29 November 2026. Where a problem includes an independent finite enumeration or numerical check, its README gives the exact command. These calculations can confirm witnesses, finite instances or certificate inputs. The general assertions are proved in the Lean projects. For the house-graph example, the optional witness generator expects to sit beside `HouseSpectrum.lean`. To run it from that project's directory while keeping the archived files intact:

```sh
workdir=$(mktemp -d)
cp HouseSpectrum.lean checks/HouseWitnesses.py "$workdir/"
python3 "$workdir/HouseWitnesses.py"
```
