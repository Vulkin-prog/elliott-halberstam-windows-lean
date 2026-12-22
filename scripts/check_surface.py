#!/usr/bin/env python3
"""Check the project-specific structure before the separate kernel comparison."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
NAMESPACE = "CommonWindow"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    statement = (ROOT / (CONFIG["challenge_module"] + ".lean")).read_text()
    proof = (ROOT / (CONFIG["solution_module"] + ".lean")).read_text()
    require(len(statement.encode()) <= 100 * 1024 and len(statement.splitlines()) <= 1000,
            "The specification is larger than the allowed review size")
    header = statement.split("/-!", 1)[0].splitlines()
    require(header[0] == "module" and all(not row or row.startswith("public import Mathlib.")
                                          for row in header[1:]), "Unexpected Challenge import")
    require(proof.count("import Windows\n") == 1, "Missing proof library")
    proof = proof.replace("import Windows\n", "", 1)
    require("sorry" not in proof and "admit" not in proof, "Unexpected proof placeholder")
    # These two files have one documented declaration per block. Compare all
    # their text, ignoring only the private import and the theorem proofs.
    left = statement.split("\n/-- ")
    right = proof.split("\n/-- ")
    require(len(left) == len(right), "Different numbers of declarations")
    names = []
    for i, (a, b) in enumerate(zip(left, right)):
        if "\ntheorem " not in a:
            require(a == b, f"Definition or preamble differs at block {i}")
            continue
        name = a.split("\ntheorem ", 1)[1].split()[0]
        names.append(f"{NAMESPACE}.{name}")
        signature, marker, end = a.partition(":= by sorry")
        require(marker and b.startswith(signature + ":="), f"Statement differs for {name}")
        require(not end.strip() or b.endswith(end), f"Different footer for {name}")
    require(names == CONFIG["theorem_names"], "Comparator selects a different theorem list")
    require(len(names) == len(set(names)) == statement.count("sorry"), "Placeholder mismatch")
    require(sorted(CONFIG["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected axiom policy")
    audit = (ROOT / "scripts/Audit.lean").read_text().splitlines()
    require(all(audit.count("#print axioms " + n) == 1 for n in names), "Incomplete audit")
    for path in (ROOT / "docs/proof-map.md", ROOT / "README.md"):
        text = path.read_text()
        for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if "://" not in link:
                require((path.parent / link).exists(), "Broken local link " + link)
        if path.name == "proof-map.md":
            for name in names:
                short = name.rsplit(".", 1)[1]
                pos = statement[:statement.index("theorem " + short + " ")].count("\n") + 1
                require(f"[{short}](../WindowChallenge.lean#L{pos})" in text,
                        "Update the proof map for " + short)
    print(f"{len(names)} matching statement texts, with all targets in the proof map")


if __name__ == "__main__":
    main()
