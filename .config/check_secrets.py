"""Scan Git-visible source files with gitleaks via symlinks without copying bytes."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
if len(sys.argv) > 1:
    candidates = sys.argv[1:]
else:
    candidates = (
        subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=root
        )
        .decode()
        .split("\0")
    )

targets: list[tuple[Path, Path]] = []
for raw in sorted(set(candidates) - {""}):
    source = (root / raw).resolve() if not Path(raw).is_absolute() else Path(raw)
    if not source.is_file() or (root / raw).is_symlink():
        continue
    try:
        rel = source.relative_to(root.resolve())
    except ValueError:
        continue
    targets.append((rel, source))

if targets:
    with tempfile.TemporaryDirectory(prefix="spore-secrets-") as temporary:
        snapshot = Path(temporary)
        for rel, source in targets:
            link = snapshot / rel
            link.parent.mkdir(parents=True, exist_ok=True)
            os.symlink(source, link)
        subprocess.run(
            ["gitleaks", "dir", "--follow-symlinks", "--no-banner", "--redact", str(snapshot)],
            check=True,
        )
