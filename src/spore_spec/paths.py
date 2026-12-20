from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GRAMMAR_FILE = ROOT / "spec/grammar/spore.ohm"
GRAMMAR_NAME = "Spore"
CST_SCRIPT = ROOT / "syntax/cst.mjs"
CASES_DIR = ROOT / "spec/conformance/cases"
RULES_FILE = ROOT / "spec/rules.toml"
CONTRACTS_DIR = ROOT / "spec/contracts"
EVIDENCE_DIR = ROOT / "spec/conformance/evidence"
IMPLEMENTATIONS_DIR = ROOT / "spec/conformance/implementations"
STATUS_DIR = ROOT / "spec/conformance/progress"


def example_files(directory: Path) -> list[Path]:
    files = sorted(directory.glob("*.sp"))
    if not files:
        raise ValueError(f"no .sp examples in {directory}")
    return files


def status_file(name: str) -> Path:
    return STATUS_DIR / f"{name}.toml"
