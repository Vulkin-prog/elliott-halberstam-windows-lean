#!/usr/bin/env python3
"""Read the compiled proof graph for the exact Comparator selection."""
import json
from collections import deque
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GRH_USERS = {
    "pairs", "pairsAlong", "illustration", "tuples", "tuplesAlong", "fixedLevel",
    "covariance", "largeValues", "absoluteLower", "absoluteUpper", "forward", "reverse",
    "explicitFormula", "moments", "dyadicMoment"
}
NONVANISHING = "New.grh"


def collect(targets):
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/DependencyAudit.lean", *targets],
        cwd=ROOT, text=True)
    data = {}
    for line in output.splitlines():
        name, module, kind, *children = json.loads(line)
        if name in data or kind == "axiom":
            raise ValueError(f"Unexpected declaration {name}")
        data[name] = (module, kind, children)
    return data


def visit(root, data):
    queue = deque([root])
    parent = {root: None}
    while queue:
        here = queue.popleft()
        for child in data[here][2]:
            if child not in parent:
                parent[child] = here
                queue.append(child)
    return parent


def path(name, parent):
    out = []
    while name in parent:
        out.append(name)
        name = parent[name]
    return out[::-1]


def audit(name, data):
    key = name.rsplit(".", 1)[1]
    if data[name][:2] != ("WindowSolution", "theorem"):
        raise ValueError(f"Unexpected root {name}")
    seen = visit(name, data)
    route = path(NONVANISHING, seen)
    if bool(route) != (key in GRH_USERS):
        raise ValueError(f"Check the path from {name} to {NONVANISHING}")
    modules = sorted({data[n][0].split(".")[0] for n in seen})
    return {"input": "New.grh" if route else "no GRH", "references": sorted(data[name][2]),
            "project_modules": modules, "path_to_grh": route}


def main():
    names = json.loads((ROOT / "comparator.json").read_text())["theorem_names"]
    data = collect(names)
    report = {name: audit(name, data) for name in names}
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    elif not sys.argv[1:]:
        for name, info in report.items():
            print(f"{info['input']:10} {name}")
    else:
        raise SystemExit("usage: python3 scripts/routes.py [--json]")


if __name__ == "__main__":
    main()
