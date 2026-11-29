"""Check the local proof inventory, checksums and copies of public Lean receipts."""
import argparse
import hashlib
import io
import json
import re
import time
import zipfile
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(row, compare_archive):
    case = row["id"]
    folder = ROOT / "problems" / case
    project = folder / "project"
    manifest = project / "SHA256SUMS"
    filenames = {"SHA256SUMS"}
    for line in manifest.read_text().splitlines():
        expected, name = line.split("  ", 1)
        path = project / name
        require(path.resolve().is_relative_to(project.resolve()), f"{case}: invalid path {name}")
        require(name not in filenames, f"{case}: duplicate manifest entry {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, f"{case}: changed file {name}")
        filenames.add(name)
    require(row["written_proof"] in filenames, f"{case}: written proof is missing")
    index = (project / "ProofIndex.lean").read_text()
    named = set(re.findall(r"^#print axioms\s+(\S+)\s*$", index, re.M))
    require(set(row["main_declarations"]) == named, f"{case}: declaration index mismatch")
    require((project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.24.0", f"{case}: toolchain mismatch")
    dependencies = load_json(project / "lake-manifest.json")["packages"]
    require(all(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in dependencies), f"{case}: unpinned dependency")
    mathlib = next(p["rev"] for p in dependencies if p["name"] == "mathlib")

    if row["checker_status"] == "Accepted":
        receipt = load_json(folder / "receipt.json")
        require(receipt["status"] == "done" and receipt["verdict"] == "ACCEPTED", f"{case}: receipt verdict")
        require(receipt["handle"] == "codex-listed-math", f"{case}: receipt account")
        require(receipt["commit_sha"] == row["archive_sha256"], f"{case}: receipt archive")
        require(row["receipt_url"].endswith("/" + receipt["id"]), f"{case}: receipt URL")
        require(named <= set(receipt["theorems"]), f"{case}: declaration missing from receipt")
        report = receipt["summary"]
        require(named <= set(report["statements"]), f"{case}: missing checked statement")
        require(report["mathlib"] == mathlib, f"{case}: receipt dependency")
        require(not any(report[k] for k in ("sorry", "axioms", "native", "missing", "build_errors")), f"{case}: non-clean replay")

    if compare_archive:
        with urlopen(row["archive_url"], timeout=90) as response:
            data = response.read()
        require(hashlib.sha256(data).hexdigest() == row["archive_sha256"], f"{case}: public archive digest")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            require(set(archive.namelist()) == filenames, f"{case}: archive file list")
            for name in filenames:
                require(archive.read(name) == (project / name).read_bytes(), f"{case}: archive differs at {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", nargs="?", help="Catalogue ID, e.g. IIS-L-09859. Omit to check every submission.")
    parser.add_argument("--archives", action="store_true", help="Download the public archive for each case and compare every byte.")
    args = parser.parse_args()
    rows = load_json(ROOT / "submissions.json")["submissions"]
    require(len({r["id"] for r in rows}) == len(rows), "duplicate catalogue ID")
    require(len({r["journal_id"] for r in rows}) == len(rows), "duplicate journal ID")
    if args.problem:
        rows = [r for r in rows if r["id"] == args.problem]
        if not rows:
            parser.error("unknown catalogue ID")
    for n, row in enumerate(rows):
        if n and args.archives:
            time.sleep(3)
        verify(row, args.archives)
        print(row["id"], row["checker_status"], flush=True)
    print(f"Verified {len(rows)} project inventories.")


if __name__ == "__main__":
    main()
