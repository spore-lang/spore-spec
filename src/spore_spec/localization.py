"""One per-build language decision for terminal, JSON and offline readers."""

from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass, replace
from pathlib import Path
from typing import Any

from langcodes import Language

from spore_spec.documentation import Entry, Reference, language_tag
from spore_spec.translations import (
    PACKAGE,
    Catalog,
    Record,
    code_slots,
    digest,
    materials,
    read_catalog,
)

UI = ("en", "zh-Hans")


def candidates(tag: str) -> list[str]:
    """Try exact, script-compatible parents. Never cross writing systems."""
    tag = language_tag(tag)
    locale = Language.get(tag)
    expanded = locale.maximize()
    base = locale.language
    if not base:
        return [tag]
    result = []
    value = tag
    while value != base and "-" in value:
        result.append(value)
        value = value.rpartition("-")[0]
        if len(value.rpartition("-")[2]) == 1:
            value = value.rpartition("-")[0]
    default_script = Language.get(base).maximize().script
    if (
        locale.territory
        and not locale.script
        and (base == "zh" or default_script != expanded.script)
    ):
        result.append(f"{base}-{expanded.script}-{locale.territory}")
    if base == "zh" or default_script != expanded.script:
        result.append(f"{base}-{expanded.script}")
    if base != "zh" and default_script == expanded.script:
        result.append(base)
    return list(dict.fromkeys(([tag] if tag != "zh" else []) + result))


@dataclass
class Choice:
    resolved_language: str
    selection: str
    skipped: list[dict[str, str]]
    fields: dict[str, str]
    revision: str


@dataclass
class Reading:
    ref: Reference
    requested: list[str]
    choices: dict[str, Choice]
    groups: dict[str, Choice]
    ui: str


class Library:
    def __init__(self, ref: Reference, directory: Path):
        self.ref = ref
        self.materials = materials(ref)
        self.catalogs = {
            lang: read_catalog(directory / "locales", lang, self.materials)
            for lang in ref.translations
        }

    def _choose(self, key: str, preferences: list[list[str]]) -> Choice:
        item = self.materials[key]
        skipped = []
        seen = set()
        source = self.ref.source_language
        for p, alternatives in enumerate(preferences):
            for i, lang in enumerate(alternatives):
                if lang in seen:
                    continue
                seen.add(lang)
                selection = "next_preference" if p else "parent" if i else "exact"
                if lang == source:
                    return Choice(lang, selection, skipped, {}, item.based_on)
                catalog = self.catalogs.get(lang)
                if catalog:
                    row = catalog.records[key]
                    if row.status == "current":
                        return Choice(
                            lang, selection, skipped, row.fields, digest([lang, row.fields])
                        )
                    reason = row.status
                else:
                    reason = "missing"
                skipped.append({"language": lang, "reason": reason})
        return Choice(source, "fallback" if preferences else "original", skipped, {}, item.based_on)

    def read(self, requested: list[str], ui: str | None = None) -> Reading:
        languages = [language_tag(tag) for tag in requested]
        preferences = [candidates(lang) for lang in languages]
        interface = [candidates(ui)] if ui else preferences
        default_ui = self.ref.source_language if self.ref.source_language in UI else "en"
        ui_language = next((tag for group in interface for tag in group if tag in UI), default_ui)
        groups = {key: self._choose(f"group:{key}", preferences) for key in self.ref.groups}
        titles = {k: c.fields.get("title", self.ref.groups[k]) for k, c in groups.items()}
        choices = {}
        entries = {}
        for key, e in self.ref.entries.items():
            choice = self._choose(f"{e.kind}:{e.name}", preferences)
            choices[key] = choice
            entries[key] = replace(
                e,
                docstring=choice.fields.get("text", e.docstring),
                deprecated=choice.fields.get("deprecated", e.deprecated),
                group=titles[e.group_id] if e.group_id else None,
            )
        ref = replace(self.ref, groups=titles, entries=entries)
        return Reading(ref, languages, choices, groups, ui_language)

    def export(self, reading: Reading | None, entry: Entry | None) -> dict[str, Any]:
        """Version 2 retains authoritative source fields separately from selected prose."""
        entries = {}
        examples = {}
        for key, item in self.ref.entries.items():
            if entry and key != self.ref.key(entry):
                continue
            data = asdict(item)
            # Interface tokens may include inferred initializers. They are review
            # material, not public search data or an implementation signature.
            del data["tokens"], data["definition"]
            if reading:
                current = reading.ref.entries[key]
                selected = reading.choices[key]
                data.update(
                    resolved_language=selected.resolved_language,
                    selection=selected.selection,
                    skipped=selected.skipped,
                    revision=selected.revision,
                    based_on=self.materials[f"{item.kind}:{item.name}"].based_on,
                    localized={
                        "text": current.docstring,
                        "deprecated": current.deprecated,
                        "group": current.group,
                    },
                )
            entries[key] = data
            examples.update({k: asdict(self.ref.examples[k]) for k in item.examples})
        if not reading:
            return {
                "version": 1,
                "source_language": self.ref.source_language,
                "groups": self.ref.groups,
                "order": self.ref.order,
                "entries": entries,
                "examples": examples,
            }
        return {
            "version": 2,
            "package": PACKAGE,
            "snapshot": digest(asdict(self.ref)),
            "source_language": self.ref.source_language,
            "requested": reading.requested,
            "ui": reading.ui,
            "entries": entries,
            "examples": examples,
            "groups": {
                k: dict(**asdict(v), title=reading.ref.groups[k])
                for k, v in reading.groups.items()
                if not entry or k == entry.group_id
            },
        }

    def report(self, languages: list[str]) -> dict[str, Any]:
        result = {}
        for lang in languages or self.ref.translations:
            tag = language_tag(lang)
            if tag == self.ref.source_language:
                continue
            catalog = self.catalogs.get(tag) or Catalog(
                tag, {k: Record("missing") for k in self.materials}
            )
            info = catalog.summary()
            info["coverage"] = {}
            for kind in ("module", "group", "declaration"):
                keys = [
                    key
                    for key, item in self.materials.items()
                    if (
                        item.source["kind"]
                        if item.source["kind"] in {"group", "module"}
                        else "declaration"
                    )
                    == kind
                ]
                counts = Counter(catalog.records[k].status for k in keys)
                info["coverage"][kind] = {"total": len(keys), "current": counts["current"]}
            info["ui"] = tag in UI
            info["parents"] = sum(
                choice.selection == "parent" for choice in self.read([tag]).choices.values()
            )
            info["complete"] = (
                info["ui"]
                and not catalog.errors
                and all(r.status == "current" for r in catalog.records.values())
            )
            result[tag] = info
        return result

    def review(self, baseline: dict[str, Any] | None = None) -> dict[str, Any]:
        previous = {}
        if baseline is not None:
            if (
                not isinstance(baseline, dict)
                or baseline.get("version") != 1
                or baseline.get("package") != PACKAGE
                or not isinstance(baseline.get("items"), dict)
                or not all(
                    isinstance(row, dict) and isinstance(row.get("source"), dict)
                    for row in baseline["items"].values()
                )
            ):
                raise ValueError("invalid review baseline")
            previous = baseline["items"]
        items = {}
        for key, item in self.materials.items():
            source = item.source
            text, slots = code_slots(source.get("text", source.get("title", "")))
            old = previous.get(key, {}).get("source", {})
            row = {
                "module": item.module,
                "source": source,
                "based_on": item.based_on,
                "template": text,
                "slots": slots,
                "translations": {
                    tag: {"status": c.records[key].status, "based_on": c.records[key].based_on}
                    for tag, c in self.catalogs.items()
                },
            }
            if source["kind"] != "group":
                e = self.ref.lookup(key)
                row["signature"] = e.signature
                row["location"] = f"{e.file}:{e.line}"
            if baseline:
                row["changes"] = {
                    k: {"before": old.get(k), "after": v}
                    for k, v in source.items()
                    if v != old.get(k)
                }
            items[key] = row
        return {
            "version": 1,
            "package": PACKAGE,
            "items": items,
            "removed": sorted(previous.keys() - items.keys()),
        }
