from __future__ import annotations

import platform
import sys
from importlib.metadata import PackageNotFoundError, version

from rich.console import Console, Group
from rich.live import Live
from rich.progress import (
    BarColumn,
    Progress,
    SpinnerColumn,
    TaskID,
    TaskProgressColumn,
    TextColumn,
    TimeElapsedColumn,
)
from rich.table import Column
from rich.text import Text

console = Console(highlight=False, emoji=False, soft_wrap=False)

WORD = {"pass": "pass", "fail": "fail", "uncovered": "uncovered"}
STYLE = {"pass": "bold green", "fail": "bold red", "uncovered": "bold yellow"}


def write_error(message: object) -> None:
    console.print(str(message), style="bold red")


class Reporter:
    def __init__(self, title: str, collected: int) -> None:
        self.collected = collected
        self.completed = 0
        self.passed = 0
        self.failed = 0
        self.uncovered = 0
        self.failures: list[tuple[str, str]] = []
        self._group = ""
        self._detail = False
        self._group_passed = 0
        self._group_failed = 0
        self._group_uncovered = 0
        self._current_name = ""
        self._progress: Progress | None = None
        self._task_id: TaskID | None = None
        self._live: Live | None = None
        _rule(title, "cyan")
        console.print(_session_meta())
        console.print(f"collected [bold]{collected}[/bold] items")
        console.print()
        if collected > 0:
            self._progress = Progress(
                SpinnerColumn(),
                BarColumn(bar_width=None),
                TextColumn(
                    "{task.completed}/{task.total}",
                    markup=False,
                    table_column=Column(no_wrap=True, min_width=9, justify="right"),
                ),
                TaskProgressColumn(),
                TimeElapsedColumn(),
                console=console,
                auto_refresh=False,
                expand=True,
            )
            self._task_id = self._progress.add_task("", total=collected)
            self._live = Live(
                self._live_renderable(),
                console=console,
                transient=True,
                refresh_per_second=16,
            )
            self._live.start()

    def start_group(self, label: str, *, detail: bool) -> None:
        self.end_group()
        self._group = label
        self._detail = detail
        self._group_passed = 0
        self._group_failed = 0
        self._group_uncovered = 0
        self._print(Text(label, style="bold cyan"))
        self.current("")

    def current(self, name: str) -> None:
        self._current_name = name
        self._refresh_live()

    def outcome(
        self,
        status: str,
        *,
        nodeid: str = "",
        detail: str = "",
        name: str = "",
        word: str | None = None,
    ) -> None:
        self.completed += 1
        if status == "fail":
            self.failed += 1
            self._group_failed += 1
            if nodeid or detail:
                self.failures.append((nodeid or name, detail))
        elif status == "pass":
            self.passed += 1
            self._group_passed += 1
        else:
            self.uncovered += 1
            self._group_uncovered += 1
        shown = name or nodeid
        if shown and (self._detail or status != "pass"):
            line = Text("  ", no_wrap=True, overflow="ellipsis")
            line.append(shown)
            line.append(" -> ", style="dim")
            line.append(word or WORD[status], style=STYLE[status])
            if detail and status != "pass":
                line.append("  ")
                line.append(detail.splitlines()[0], style=STYLE[status])
            self._print(line)
        self._update(advance=1)
        self.current("")

    def add_failure(self, nodeid: str, detail: str = "") -> None:
        self.failures.append((nodeid, detail))

    def end_group(self) -> None:
        if not self._group:
            return
        if not self._detail:
            line = Text("  ")
            line.append(self._group)
            line.append(" -> ", style="dim")
            line.append_text(_counts(self._group_passed, self._group_failed, self._group_uncovered))
            self._print(line)
        self._group = ""
        self.current("")

    def finish(self, extra: str | None = None, *, elapsed: float) -> None:
        self.end_group()
        if self._live is not None:
            self._live.stop()
            self._live = None
        self._progress = None
        failed = self.failed if self.failed else len(self.failures)
        if self.failures:
            console.print()
            _rule("FAILURES", "bold red")
            for nodeid, detail in self.failures:
                console.rule(Text(nodeid, style="bold red"), characters="_", style="red")
                if detail:
                    console.print(detail, style="red")
        console.print()
        _summary(passed=self.passed, failed=failed, uncovered=self.uncovered, elapsed=elapsed)
        if extra:
            console.print(extra, style="cyan")

    def abort(self) -> None:
        if self._live is not None:
            self._live.stop()
            self._live = None
        self._progress = None

    def _print(self, renderable: object) -> None:
        console.print(renderable)

    def _live_renderable(self) -> Group:
        current = Text("-> ", style="dim")
        if self._current_name:
            current.append(self._current_name, style="dim")
        progress = self._progress
        if progress is None:
            return Group(current)
        return Group(progress, current)

    def _refresh_live(self) -> None:
        if self._live is None:
            return
        self._live.update(self._live_renderable(), refresh=True)

    def _update(self, *, advance: float | None = None) -> None:
        if self._progress is None or self._task_id is None:
            return
        if advance is not None:
            self._progress.update(self._task_id, advance=advance)
        self._refresh_live()


def _counts(passed: int, failed: int, uncovered: int) -> Text:
    bits: list[tuple[str, str]] = []
    if failed:
        bits.append((f"{failed} failed", STYLE["fail"]))
    if passed:
        bits.append((f"{passed} passed", STYLE["pass"]))
    if uncovered:
        bits.append((f"{uncovered} uncovered", STYLE["uncovered"]))
    if not bits:
        bits.append(("no items", "dim"))
    text = Text()
    for index, (label, style) in enumerate(bits):
        if index:
            text.append(", ")
        text.append(label, style=style)
    return text


def _session_meta() -> str:
    try:
        pkg = version("spore-spec")
    except PackageNotFoundError:
        pkg = "(source tree)"
    return f"platform {sys.platform} -- Python {platform.python_version()}, spore-spec {pkg}"


def _rule(title: str, style: str) -> None:
    console.rule(Text(title, style=style), characters="=", style=style)


def _summary(*, passed: int, failed: int, uncovered: int, elapsed: float) -> None:
    title = _counts(passed, failed, uncovered)
    title.append(f" in {elapsed:.2f}s")
    if failed:
        line = "bold red"
    elif uncovered:
        line = "yellow"
    else:
        line = "bold green"
    console.rule(title, characters="=", style=line)
