"""Build supplement.zip from the source tree, without Git or build caches."""

from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
FILES = [
    "README.md", "LICENSE",
    "paper/main.typ", "paper/refs.bib", "paper/REPORT.md", "paper/make_supplement.py",
    "verification/AUDIT.md", "verification/verify.py", "verification/ordinary.py",
    "verification/local_bounds.py", "verification/scan.py",
    "verification/certificates.txt", "verification/grid-certificates.txt",
    "mathlib/README.md", "mathlib/lean-toolchain", "mathlib/lakefile.toml",
    "mathlib/lake-manifest.json", "mathlib/Audit.lean", "mathlib/DominationUnimodality.lean",
]


def main():
    modules = sorted((ROOT / "mathlib/DominationUnimodality").glob("*.lean"))
    if not modules:
        raise FileNotFoundError("No Lean proof modules found")
    paths = [ROOT / name for name in FILES] + modules
    with ZipFile(ROOT / "paper/supplement.zip", "w") as archive:
        for path in paths:
            entry = ZipInfo(path.relative_to(ROOT).as_posix())
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, path.read_bytes(), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    main()
