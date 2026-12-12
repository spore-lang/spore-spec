from __future__ import annotations

import json
import os
import shlex
import subprocess
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal

from spore_spec.paths import CST_SCRIPT, GRAMMAR_FILE, GRAMMAR_NAME

DEFAULT_NODE = "node"
type ParseMode = Literal["recognize", "cst", "shape", "headers", "bindings", "documentation"]


class OhmError(Exception):
    pass


@dataclass(frozen=True, slots=True)
class OhmResult:
    accepted: bool
    tree: Any
    returncode: int
    stderr: str
    command: tuple[str, ...]


def node_command() -> list[str]:
    return shlex.split(os.environ.get("NODE_BIN", DEFAULT_NODE))


def _run(cmd: list[str], payload: str | None = None) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            cmd, input=payload, capture_output=True, text=True, encoding="utf-8", check=False
        )
    except FileNotFoundError as error:
        raise OhmError(
            f"{cmd[0]!r} not found; install Node.js or set NODE_BIN (tried {' '.join(cmd)})"
        ) from error


def parse_batch(
    requests: Iterable[tuple[Path | str, ParseMode]], *, grammar: Path = GRAMMAR_FILE
) -> list[OhmResult]:
    """Paths are read by the parser; strings are exact in-memory source documents."""
    inputs = [
        {"path" if isinstance(source, Path) else "source": str(source), "mode": mode}
        for source, mode in requests
    ]
    if not inputs:
        return []
    cmd = [*node_command(), str(CST_SCRIPT), "--batch", "-f", str(grammar), "-g", GRAMMAR_NAME]
    process = _run(cmd, json.dumps({"version": 1, "inputs": inputs}))
    if process.returncode:
        raise OhmError(f"{' '.join(cmd)} exited {process.returncode}: {process.stderr.strip()}")
    try:
        response = json.loads(process.stdout)
        rows = response["results"]
        if response["version"] != 1 or not isinstance(rows, list) or len(rows) != len(inputs):
            raise ValueError("unexpected syntax batch version or result count")
        result = []
        for row in rows:
            accepted = row["accepted"]
            if not isinstance(accepted, bool) or not isinstance(row["message"], str):
                raise ValueError("invalid syntax result")
            result.append(
                OhmResult(accepted, row["tree"], 0 if accepted else 1, row["message"], tuple(cmd))
            )
        return result
    except (KeyError, TypeError, ValueError) as error:
        raise OhmError(f"invalid syntax batch response: {error}") from error


def parse_file(path: Path, *, grammar: Path = GRAMMAR_FILE, shape: bool = False) -> OhmResult:
    cmd = [
        *node_command(),
        CST_SCRIPT.as_posix(),
        path.as_posix(),
        "-f",
        grammar.as_posix(),
        "-g",
        GRAMMAR_NAME,
    ]
    if shape:
        cmd.append("--shape")
    completed = _run(cmd)
    if completed.returncode not in {0, 1}:
        detail = completed.stderr.strip() or completed.stdout.strip() or "no output"
        raise OhmError(f"{' '.join(cmd)} exited {completed.returncode}: {detail}")
    if completed.returncode == 1 and completed.stdout.strip():
        raise OhmError(
            f"{' '.join(cmd)} rejected with unexpected stdout: {completed.stdout.strip()}"
        )
    tree = None
    if completed.returncode == 0:
        try:
            tree = json.loads(completed.stdout)
        except json.JSONDecodeError as error:
            raise OhmError(f"{' '.join(cmd)} wrote invalid JSON: {error}") from error
    return OhmResult(
        accepted=completed.returncode == 0,
        tree=tree,
        returncode=completed.returncode,
        stderr=completed.stderr,
        command=tuple(cmd),
    )
