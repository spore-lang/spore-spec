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


def routes(binary: Path) -> Iterator[tuple[str, str]]:
    for outer, inner in ((13, 7), (7, 13), (0, -1), (-9, 2)):
        source = f"""
            effect Read {{ fn get() -> Int; }}
            fn through[E: EffectSet](cb: () -[E]-> Int) -[E]-> (:Int,:Int) {{
                handle (cb(), Read.get()) {{ Read.get() => k => k({inner}) }}
            }}
            static main = handle through(() => Read.get()) {{ Read.get() => k => k({outer}) }};
        """
        result = pair(observe(binary, source))
        yield f"Read.routed {integer(outer)} {integer(inner)} ≡ {result}", "refl"


def projections(binary: Path) -> Iterator[tuple[str, str]]:
    for outer, inner in ((13, 7), (7, 13), (0, -1), (-9, 2)):
        for layer, abstract in (("Read", "false"), ("E", "true")):
            source = f"""
                effect Read {{ fn get() -> Int; }}
                type Task[E: EffectSet] {{
                    pub field first: Int;
                    pub field run: () -[E]-> Int;
                }}
                fn make() -[Read]-> Task[Read] {{
                    let n = Read.get();
                    Task[Read] {{ first: n, run: () => Read.get() }}
                }}
                fn through[E: EffectSet](get: () -[{layer}]-> Task[E]) -[E]-> (:Int,:Int) {{
                    handle {{
                        let job = get();
                        (job.first, job.run())
                    }} {{ Read.get() => k => k({inner}) }}
                }}
                static main = handle through[Read](make) {{ Read.get() => k => k({outer}) }};
            """
            result = pair(observe(binary, source))
            goal = f"Read.projected {abstract} {integer(outer)} {integer(inner)} ≡ {result}"
            yield goal, "refl"


def cleanup(binary: Path) -> Iterator[tuple[str, str]]:
    for ids in ((7, 1, 3, 8, 5), (10, 0, 9, 1, 25)):
        outer, first, second, later, arm = ids
        trace = " ".join(map(str, ids))
        for mode, binder, body in (
            ("immediate", "_", "nil"),
            ("unused", "k", "nil"),
            ("resumed", "k", "k(())"),
        ):
            source = f"""
                effect Journal {{ fn write(n: Int) -> Unit; }}
                effect Prompt {{ fn get() -> Unit; }}
                static nil: List[Int] = List[Int].Empty {{}};
                static main = handle {{
                    defer Journal.write({outer});
                    handle {{
                        defer Journal.write({first});
                        defer Journal.write({second});
                        Prompt.get();
                        defer Journal.write({later});
                        nil
                    }} {{
                        Prompt.get() => {binder} => {{ defer Journal.write({arm}); {body} }}
                    }}
                }} {{
                    Journal.write(let n) => ack => List[Int].Item {{value:n, rest:ack(())}}
                }};
            """
            result = events(observe(binary, source))
            yield (
                f"Trace.Verified {trace} {mode} {result}",
                f"Trace.verify {trace} {{m = {mode}}} refl",
            )


def interrupted(binary: Path) -> Iterator[tuple[str, str]]:
    for ids in ((7, 1, 3, 8, 5), (10, 0, 9, 1, 25), (4, 4, 4, 4, 4)):
        outer, first, second, later, arm = ids
        trace = " ".join(map(str, ids))
        for resume, body in (("false", "Cancel.fire(); nil"), ("true", "k(())")):
            source = f"""
                effect Journal {{ fn write(n: Int) -> Unit; }}
                effect Prompt {{ fn get() -> Unit; }}
                effect Cancel {{ fn fire() -> Unit; }}
                static nil: List[Int] = List[Int].Empty {{}};
                fn emit(erased skip: Int, n: Int) -[Journal]-> Unit {{ Journal.write(n) }}
                static main = handle {{
                    defer emit(999, {outer});
                    handle {{
                        defer emit(888, {first});
                        handle {{
                            defer emit(777, {second});
                            Prompt.get();
                            defer emit(666, {later});
                            Cancel.fire();
                            nil
                        }} {{ Prompt.get() => k => {{ defer emit(555, {arm}); {body} }} }}
                    }} {{ Cancel.fire() => _ => nil }}
                }} {{
                    Journal.write(let n) => ack => List[Int].Item {{value:n, rest:ack(())}}
                }};
            """
            result = events(observe(binary, source))
            yield (
                f"Interrupted.Verified {trace} {resume} {result}",
                f"Interrupted.from-evaluation {trace} {resume} refl",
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
        *routes(binary),
        *projections(binary),
        *cleanup(binary),
        *interrupted(binary),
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
