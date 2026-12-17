"""Check finite Rust observations by constructing safe Agda proof obligations.

Run from the repository root with Agda 2.9.0 on PATH. The observer only
receives Spore sources. Neither a reference evaluator nor a table of expected
results is needed in Python.
"""

import argparse
import re
import subprocess
from collections.abc import Iterator
from pathlib import Path
from tempfile import TemporaryDirectory

from rust_observer import run

HEADER = """{-# OPTIONS --safe --without-K #-}
module Observed where
open import Foundation
open import Arithmetic.Integer using (pos; neg)
open import Replay
"""


def observe(binary: Path, source: str) -> str:
    reply = run(binary, {"stage": "dynamic", "source": source, "bindings": ["main"]})
    values = reply.get("values")
    if reply.get("ok") is True and isinstance(values, dict) and not reply.get("errors"):
        value = values.get("main")
        if isinstance(value, str):
            return value
    raise ValueError(f"failed observation {reply!r} for {source}")


# Only validated numbers cross into the generated module. In particular
# no source, diagnostic or pretty-printed expression is copied into Agda.
def integer(n: int) -> str:
    return f"(pos {n})" if n >= 0 else f"(neg {-1 - n})"


def nat(value: str) -> str:
    if not re.fullmatch(r"[0-9]+", value):
        raise ValueError(f"invalid natural {value!r}")
    return value


def pair(value: str) -> str:
    match = re.fullmatch(r"\((-?[0-9]+), (-?[0-9]+)\)", value)
    if not match:
        raise ValueError(f"invalid pair {value!r}")
    x, y = map(int, match.groups())
    return f"({integer(x)} , {integer(y)})"


def events(value: str) -> str:
    item = re.compile(r"List\[Int\]\.Item \{ value: ([0-9]+), rest: ")
    numbers = []
    offset = 0
    while match := item.match(value, offset):
        numbers.append(int(match[1]))
        offset = match.end()
    if value[offset:] != "List[Int].Empty {}" + " }" * len(numbers):
        raise ValueError(f"invalid journal {value!r}")
    return "(" + "".join(f"{n} ∷ " for n in numbers) + "[])"


def divisions(binary: Path) -> Iterator[tuple[str, str]]:
    for x in (-17, -9, -6, -1, 0, 1, 6, 9, 17):
        for d in (-5, -3, -2, -1, 1, 2, 3, 5):
            source = f"static main = (({x}) / ({d}), ({x}) % ({d}));"
            result = pair(observe(binary, source))
            yield f"Division {integer(x)} {integer(d)} {result}", "division tt refl"


def machine_simulations(binary: Path) -> Iterator[tuple[str, str]]:
    for trace in ((), (1,), (2, 3, 5), (0, 7, 1, 4)):
        items = ", ".join(str(n) for n in trace)
        agda_list = "(" + "".join(f"{n} ∷ " for n in trace) + "[])"
        source = f"""
            import task;
            fn reply(q: Int) -> Type {{ Unit }}
            static counter: task.Machine[Int, Int, Int, reply] = task.Machine {{
                initial: 0,
                update: (s, e) => (s + e, [task.Task.done(())]),
            }};
            static main = task.Machine.simulate(counter, [{items}]);
        """
        result = nat(observe(binary, source))
        yield (
            f"MachineReplay.VerifiedSimulate {agda_list} {result}",
            "MachineReplay.verify-simulate refl",
        )


def module(claims: list[tuple[str, str]]) -> str:
    if not claims:
        raise ValueError("no observations")
    return HEADER + "".join(
        f"\ncase-{i} : {goal}\ncase-{i} = {proof}\n" for i, (goal, proof) in enumerate(claims)
    )


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--observer", required=True, type=Path)
    binary = cli.parse_args().observer.resolve(strict=True)
    claims = [
        *divisions(binary),
        *machine_simulations(binary),
    ]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Observed.agda"
        path.write_text(module(claims), encoding="utf-8")
        subprocess.run(
            [
                "agda",
                "--safe",
                "--without-K",
                "--no-libraries",
                "--warning=error",
                "--ignore-interfaces",
                "--no-write-interfaces",
                "-i",
                "proofs",
                "-i",
                tmp,
                path,
            ],
            check=True,
        )
    print(f"Agda verified {len(claims)} observations")


if __name__ == "__main__":
    main()
