"""Render the same checked reference for a terminal and a standalone HTML file."""

from __future__ import annotations

import re
from html import escape
from pathlib import Path
from string import Template
from textwrap import dedent

from spore_spec.documentation import Entry, Example, Reference, markdown


def _signature(entry: Entry) -> str:
    head, sep, tail = entry.signature.partition("\n")
    return head + sep + dedent(tail)


def _outcome(example: Example) -> str:
    if example.value is not None:
        return f"Expected value  {example.value}  ·  Type {example.type}"
    if example.type:
        return f"Expected type  {example.type}"
    return (
        "Expected static rejection"
        if example.stop == "static/reject"
        else "Expected static acceptance"
    )


def _status(example: Example) -> str:
    if not example.verified_by:
        return "Syntax checked · No matching implementation observation"
    return f"{example.stop} Verified · {', '.join(example.verified_by)}"


def _labels(entry: Entry) -> str:
    return " · ".join(
        label
        for label in (
            entry.kind,
            entry.origin,
            entry.group,
            f"since {entry.since}" if entry.since else None,
        )
        if label
    )


def _summary(entry: Entry) -> str:
    return entry.docstring.split("\n", 1)[0]


def render_text(ref: Reference, entry: Entry | None) -> str:
    lines = []
    if entry:
        lines.extend([f"{entry.name}  ·  {_labels(entry)}", f"{entry.file}:{entry.line}"])
        if entry.deprecated:
            lines.append(f"Deprecated · {entry.deprecated}")
        if entry.signature:
            lines.extend(["", _signature(entry)])
        lines.extend(["", entry.docstring])
        if entry.target:
            lines.extend(["", f"→ {entry.target}", _signature(ref.entries[entry.target])])
        for key in entry.examples:
            ex = ref.examples[key]
            lines.extend(
                [
                    "",
                    f"{key}  ·  {_status(ex)}",
                    ex.snippet or ex.source.rstrip(),
                    _outcome(ex),
                    ex.file,
                ]
            )
        lines.append("")
    for member in ref.members(entry.name if entry else ""):
        lines.append(f"{member.name}  {_summary(member)}")
    return "\n".join(lines).rstrip()


def _link(name: str, label: str = "") -> str:
    return f'<a href="#{escape(name)}">{escape(label or name)}</a>'


def _example_html(key: str, ex: Example) -> str:
    opened = " open" if not ex.snippet and len(ex.source.splitlines()) < 12 else ""
    return f"""<section class="example">
    <div class="key">{escape(key)}</div>
    {f"<pre>{escape(ex.snippet)}</pre>" if ex.snippet else ""}
    <div class="outcome">{escape(_outcome(ex))}</div>
    <small>{escape(_status(ex))}</small>
    <details{opened}><summary>Full case · {escape(ex.file)}</summary>
    <button type="button" class="copy">Copy program</button>
    <pre>{escape(ex.source.rstrip())}</pre><small>{escape(" · ".join(ex.rules))}</small>
    </details></section>"""


def _entry_html(ref: Reference, entry: Entry) -> str:
    def crosslink(match: re.Match[str]) -> str:
        code = match[1]
        for name in (code, f"{entry.module}.{code}"):
            if name in ref.entries and name != entry.name:
                return "<code>" + _link(name, code) + "</code>"
        return match[0]

    name = entry.name
    parts = name.split(".")
    parent = " / ".join(_link(".".join(parts[:i])) for i in range(1, len(parts)))
    body = markdown().render(entry.docstring)
    body = re.sub(r"<code>([\w.]+)</code>", crosslink, body)
    out = [
        f'<article id="{escape(name)}" data-group="{escape(entry.group or "")}">',
        f'<div class="crumb">{parent or "Standard library"} '
        f"<span>{escape(_labels(entry))}</span></div>",
        f"<h1>{_link(name)} </h1>",
        f"<small>{escape(entry.file)} · L{entry.line}</small>",
    ]
    if entry.deprecated:
        out.append(f'<p class="warning">Deprecated · {escape(entry.deprecated)}</p>')
    if entry.signature:
        out.append(f'<pre class="signature">{escape(_signature(entry))}</pre>')
    out.append(f'<div class="doc">{body}</div>')
    if entry.target:
        out.append(f"<p>Re-exported from {_link(entry.target)}</p>")
        out.append(f"<pre>{escape(_signature(ref.entries[entry.target]))}</pre>")
    members = ref.members(name)
    if members:
        out.append("<h2>Public members</h2>")
        group = None
        for member in members:
            if member.group and member.group != group:
                group = member.group
                out.append(f"<h3>{escape(group)}</h3>")
            out.append(
                f'<div class="row">{_link(member.name, member.name[len(name) + 1 :])}'
                f"<span>{markdown().renderInline(_summary(member))}</span></div>"
            )
    if entry.examples:
        out.append("<h2>Conformance examples</h2>")
        out.extend(_example_html(key, ref.examples[key]) for key in entry.examples)
    out.append("</article>")
    return "\n".join(out)


def render_html(ref: Reference, entry: Entry | None) -> str:
    page = Template(Path(__file__).with_name("reference.html").read_text(encoding="utf-8"))
    nav = []
    for item in ref.entries.values():
        if item.name == item.module:
            nav.append(f"<strong>{_link(item.name)}</strong>")
        else:
            local = item.name.removeprefix(item.module + ".")
            nav.append(_link(item.name, local))
    modules = ref.members("")
    return page.substitute(
        initial=escape(entry.name if entry else modules[0].name),
        modules="".join(_link(module.name) for module in modules),
        count=len(ref.entries),
        nav="\n".join(nav),
        articles="\n".join(_entry_html(ref, item) for item in ref.entries.values()),
    )
