"""Scan the current Git-visible source without changing the index."""

import shutil
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
files = (
    subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=root
    )
    .decode()
    .split("\0")
)
with tempfile.TemporaryDirectory(prefix="spore-secrets-") as temporary:
    snapshot = Path(temporary)
    for name in set(files) - {""}:
        source = root / name
        if source.is_file() and not source.is_symlink():
            target = snapshot / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    subprocess.run(["gitleaks", "dir", "--redact", str(snapshot)], check=True)
