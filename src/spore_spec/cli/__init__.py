from __future__ import annotations

from typing import NoReturn

import typer

from spore_spec.display import write_error


def usage_error(message: object) -> NoReturn:
    write_error(message)
    raise typer.Exit(2)
