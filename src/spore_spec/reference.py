"""Render the same checked reference for a terminal and a standalone HTML file."""

from __future__ import annotations

import json
import re
from html import escape
from pathlib import Path
from string import Template
from textwrap import dedent

from spore_spec.documentation import Entry, Example, Reference, markdown
from spore_spec.localization import Reading

# Kept separate from the prose catalog. Translation files cannot provide UI or evidence.
_ZH_HANS = {
    "Standard library": "标准库",
    "Search": "搜索",
    "Search library": "搜索标准库",
    "Search names, signatures, descriptions or examples": "搜索名字、签名、说明或示例",
    "Menu": "目录",
    "Modules and public declarations": "模块与公开声明",
    "results": "项结果",
    "No matches. Try a module or member name.": "无匹配结果。可尝试模块名或成员名。",
    "Copied": "已复制",
    "Copy program": "复制完整程序",
    "Selected. Copy manually.": "已选中。请手动复制",
    "Expected value": "预期值",
    "Type": "类型",
    "Expected type": "预期类型",
    "Expected static rejection": "预期静态拒绝",
    "Expected static acceptance": "预期静态接受",
    "Syntax checked · No matching implementation observation": "语法已检查 · 尚无匹配的实现观察",
    "Verified": "已核对",
    "Deprecated": "已弃用",
    "Full case": "完整案例",
    "Re-exported from": "再导出自",
    "Public members": "公开成员",
    "Conformance examples": "符合性示例",
    "Using original": "原文回退",
    "Next preference": "次选语言",
    "Language": "语言",
    "result": "项结果",
    "Original": "原文",
}


def _labels_for(view: Reading | None) -> dict[str, str]:
    if view and view.ui == "zh-Hans":
        return _ZH_HANS
    return {key: key for key in _ZH_HANS}


def _notice(view: Reading | None, key: str) -> str:
    if not view:
        return ""
    choice = view.choices[key]
    prefix = {"fallback": "Using original", "next_preference": "Next preference"}.get(
        choice.selection
    )
    if not prefix:
        return ""
    return _labels_for(view)[prefix] + " · " + choice.resolved_language


def _signature(entry: Entry) -> str:
    head, sep, tail = entry.signature.partition("\n")
    return head + sep + dedent(tail)


def _outcome(example: Example, labels: dict[str, str]) -> str:
    if example.value is not None:
        return f"{labels['Expected value']}  {example.value}  ·  {labels['Type']} {example.type}"
    if example.type:
        return f"{labels['Expected type']}  {example.type}"
    return labels[
        "Expected static rejection"
        if example.stop == "static/reject"
        else "Expected static acceptance"
    ]


def _status(example: Example, labels: dict[str, str]) -> str:
    if not example.verified_by:
        return labels["Syntax checked · No matching implementation observation"]
    return f"{example.stop} {labels['Verified']} · {', '.join(example.verified_by)}"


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


def render_text(ref: Reference, entry: Entry | None, view: Reading | None = None) -> str:
    labels = _labels_for(view)
    lines = []
    if entry:
        key = ref.key(entry)
        entry = ref.entries[key]
        if notice := _notice(view, key):
            lines.append(notice)
        lines.extend([f"{entry.name}  ·  {_labels(entry)}", f"{entry.file}:{entry.line}"])
        if entry.deprecated:
            lines.append(f"{labels['Deprecated']} · {entry.deprecated}")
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
                    f"{key}  ·  {_status(ex, labels)}",
                    ex.snippet or ex.source.rstrip(),
                    _outcome(ex, labels),
                    ex.file,
                ]
            )
        lines.append("")
    for member in ref.members(entry.name if entry else ""):
        notice = _notice(view, ref.key(member))
        lines.append(f"{ref.key(member)}  {_summary(member)}" + (f"  [{notice}]" if notice else ""))
    return "\n".join(lines).rstrip()


def _link(name: str, label: str = "") -> str:
    return f'<a href="#{escape(name)}">{escape(label or name)}</a>'


def _example_html(key: str, ex: Example, labels: dict[str, str]) -> str:
    opened = " open" if not ex.snippet and len(ex.source.splitlines()) < 12 else ""
    return f"""<section class="example">
    <div class="key">{escape(key)}</div>
    {f"<pre>{escape(ex.snippet)}</pre>" if ex.snippet else ""}
    <div class="outcome">{escape(_outcome(ex, labels))}</div>
    <small>{escape(_status(ex, labels))}</small>
    <details{opened}><summary>{labels["Full case"]} · {escape(ex.file)}</summary>
    <button type="button" class="copy">{labels["Copy program"]}</button>
    <pre>{escape(ex.source.rstrip())}</pre><small>{escape(" · ".join(ex.rules))}</small>
    </details></section>"""


def _entry_html(ref: Reference, entry: Entry, view: Reading | None) -> str:
    labels = _labels_for(view)
    key = ref.key(entry)
    lang = view.choices[key].resolved_language if view else ref.source_language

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
        f'<article id="{escape(key)}" data-group="{escape(entry.group or "")}">',
        f'<div class="crumb">{parent or labels["Standard library"]} '
        f"<span>{escape(_labels(entry))}</span></div>",
        f"<h1>{_link(key, name)} </h1>",
        f"<small>{escape(entry.file)} · L{entry.line}</small>",
    ]
    if notice := _notice(view, key):
        out.append(f'<p class="warning">{escape(notice)}</p>')
    if entry.deprecated:
        out.append(f'<p class="warning">{labels["Deprecated"]} · {escape(entry.deprecated)}</p>')
    if entry.signature:
        out.append(f'<pre class="signature">{escape(_signature(entry))}</pre>')
    out.append(f'<div class="doc" lang="{escape(lang)}" dir="auto">{body}</div>')
    if entry.target:
        out.append(f"<p>{labels['Re-exported from']} {_link(entry.target)}</p>")
        out.append(f"<pre>{escape(_signature(ref.entries[entry.target]))}</pre>")
    members = ref.members(name) if entry.kind in {"module", "type", "case"} else []
    if members:
        out.append(f"<h2>{labels['Public members']}</h2>")
        group = None
        for member in members:
            if member.group and member.group != group:
                group = member.group
                out.append(f"<h3>{escape(group)}</h3>")
            note = escape(_notice(view, ref.key(member)))
            out.append(
                f'<div class="row">{_link(ref.key(member), member.name[len(name) + 1 :])}'
                f'<span dir="auto">{markdown().renderInline(_summary(member))}'
                f"<small> {note}</small></span></div>"
            )
    if entry.examples:
        out.append(f"<h2>{labels['Conformance examples']}</h2>")
        out.extend(_example_html(key, ref.examples[key], labels) for key in entry.examples)
    out.append("</article>")
    return "\n".join(out)


def render_html(
    ref: Reference,
    entry: Entry | None,
    view: Reading | None = None,
    alternatives: list[Reading] | None = None,
) -> str:
    page = Template(Path(__file__).with_name("reference.html").read_text(encoding="utf-8"))
    nav = []

    def navigation(parent: str):
        for item in ref.members(parent):
            yield item
            if item.kind in {"module", "type", "case"}:
                yield from navigation(item.name)

    for item in navigation(""):
        if item.name == item.module:
            nav.append(f"<strong>{_link(item.name)}</strong>")
        else:
            local = item.name.removeprefix(item.module + ".")
            nav.append(_link(ref.key(item), local))
    modules = ref.members("")
    labels = _labels_for(view)
    options = []
    templates = []
    for index, choice in enumerate([view, *(alternatives or [])]):
        doc = choice.ref if choice else ref
        ui = choice.ui if choice else "en"
        language = (
            " → ".join(choice.requested) if choice and choice.requested else ref.source_language
        )
        title = {"zh-Hans": "简体中文", "en": "English"}.get(language, language)
        marker = ""
        if language == ref.source_language:
            marker = f' data-source="{escape(title)}"'
            title += " · " + labels["Original"]
        options.append(f'<option value="{index}" data-ui="{ui}"{marker}>{escape(title)}</option>')
        content = "\n".join(_entry_html(doc, item, choice) for item in doc.entries.values())
        if index:
            templates.append(f"<template>{content}</template>")
        else:
            articles = content
    return page.substitute(
        initial=escape(ref.key(entry) if entry else modules[0].name),
        modules="".join(_link(module.name) for module in modules),
        count=len(ref.entries),
        nav="\n".join(nav),
        ui=view.ui if view else "en",
        library=labels["Standard library"],
        menu=labels["Menu"],
        search=labels["Search library"],
        toc=labels["Modules and public declarations"],
        language=labels["Language"],
        messages=json.dumps(_ZH_HANS, ensure_ascii=False),
        options="".join(options),
        articles=articles,
        templates="".join(templates),
    )
