"""Read the computing times of the final runs from their logs.

The first line of a log is "package NAME, DATE TIME, cores A+B: SCRIPT ARGS",
and the last one is "exit CODE, DATE TIME". Every run used one thread.
"""

from __future__ import annotations

import datetime
import pathlib
import re

_FIRST = re.compile(r"package \S+, (\S+ \S+), cores [^:]+: (\S+\.py) ?(.*)")
_LAST = re.compile(r"exit 0, (\S+ \S+)")


def final_runs(
    logs: pathlib.Path, scripts: pathlib.Path
) -> dict[tuple[str, str], float]:
    """Return the time of the last successful run of every command.

    Args:
        logs: Folder with the logs.
        scripts: Folder with the scripts of the paper. Runs of other scripts,
            for example of pilot runs, do not count.

    Returns:
        The time in seconds for each pair of a script and its arguments.
    """
    found: dict[tuple[str, str], tuple[datetime.datetime, float]] = {}
    for path in sorted(logs.glob("*.log")):
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        first = _FIRST.match(lines[0]) if lines else None
        last = _LAST.match(lines[-1]) if lines else None
        if first is None or last is None:
            continue
        begin, script, arguments = first.groups()
        if "/" in script or not (scripts / script).exists():
            continue
        start = datetime.datetime.fromisoformat(begin)
        end = datetime.datetime.fromisoformat(last.group(1))
        command = script, arguments
        if command not in found or found[command][0] < start:
            found[command] = start, (end - start).total_seconds()
    return {command: seconds for command, (_, seconds) in found.items()}
