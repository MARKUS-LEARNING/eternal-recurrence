#!/usr/bin/env python3
"""Check that the axiom audit covers every Lean source module of the project.

Run from the repository root, after `lake build`:

    python3 scripts/check_module_coverage.py

1. Discover every `.lean` file under `EternalRecurrence/` on the filesystem, so an untracked
   new file is found too. Files that git ignores are skipped.
2. Separately list the tracked files, and report any tracked file missing from disk.
3. Require that `EternalRecurrence/Axioms.lean` (the audit environment) and `EternalRecurrence.lean`
   (the root) each import every discovered module, by exact `import` lines.
4. Write `.lake/coverage/AuditAll.lean`, which imports every discovered module and runs
   `#audit_axioms`, and compile it. This audits exactly the discovered set, whatever the
   hand-written imports say.

Exits non-zero, naming each problem, if any check fails.
"""
import pathlib
import re
import subprocess
import sys

SRC = pathlib.Path("EternalRecurrence")
AUDIT_FILE = SRC / "Axioms.lean"
ROOT_FILE = pathlib.Path("EternalRecurrence.lean")
AGGREGATE = pathlib.Path(".lake/coverage/AuditAll.lean")


def module_name(path: pathlib.Path) -> str:
    return ".".join(path.with_suffix("").parts)


def ignored(path: pathlib.Path) -> bool:
    return subprocess.run(["git", "check-ignore", "-q", str(path)]).returncode == 0


def imports(path: pathlib.Path) -> set[str]:
    pattern = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$")
    return {m.group(1) for line in path.read_text().splitlines() if (m := pattern.match(line))}


def main() -> int:
    on_disk = {module_name(p) for p in SRC.rglob("*.lean") if not ignored(p)}
    tracked_files = subprocess.run(
        ["git", "ls-files", "--", str(SRC)], capture_output=True, text=True, check=True
    ).stdout.split()
    tracked = {module_name(pathlib.Path(f)) for f in tracked_files if f.endswith(".lean")}

    problems = []
    for m in sorted(tracked - on_disk):
        problems.append(f"tracked but missing from disk: {m}")
    modules = on_disk | tracked
    audited, rooted = imports(AUDIT_FILE), imports(ROOT_FILE)
    for m in sorted(modules):
        if m != module_name(AUDIT_FILE) and m not in audited:
            problems.append(f"not imported by {AUDIT_FILE}: {m}")
        if m not in rooted:
            problems.append(f"not imported by {ROOT_FILE}: {m}")

    AGGREGATE.parent.mkdir(parents=True, exist_ok=True)
    AGGREGATE.write_text(
        "import EternalRecurrence.Audit\n"
        + "".join(f"import {m}\n" for m in sorted(modules))
        + "\n#audit_axioms\n"
    )
    result = subprocess.run(["lake", "env", "lean", str(AGGREGATE)], capture_output=True, text=True)
    if result.returncode != 0:
        problems.append("aggregate audit failed:\n" + (result.stdout + result.stderr).strip())

    for p in problems:
        print(f"coverage: {p}", file=sys.stderr)
    if problems:
        return 1
    print(f"coverage: all {len(modules)} modules are imported by the audit and the root, "
          f"and the aggregate audit passes")
    print((result.stdout + result.stderr).strip())
    return 0


if __name__ == "__main__":
    sys.exit(main())
