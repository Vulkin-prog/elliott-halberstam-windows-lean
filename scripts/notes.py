#!/usr/bin/env python3
"""Check all the listed supplementary results and trace the nonvanishing input."""
import json
from pathlib import Path
import subprocess
import tempfile
from routes import ROOT, NONVANISHING, visit

def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)

def main():
    targets = {
        "band_approx":False, "excluded_primes":False, "sample_error":False,
        "sample_limit":False, "prime_witness":False,
        "radii":False, "kernel_edge":False, "kernel_line":False,
        "stable_edge":False, "stable_line":True, "Stable.complete_iff":False,
        "Stable.transfer":False, "fixed_level":True, "pairs_edge":True,
        "pairs_line":True, "pair_family":True, "pair_sequence_short":True,
        "edge_decimal":False, "line_decimal":False, "shorter_example":True,
        "edge_limit":False, "line_limit":False,
        "union_removal":False, "excluded_max":False, "Stable.peak_bound":False, "Stable.transfer_many":True, "tuples_line":True, "tuples_edge":True, "tuple_sequence_short":True, "fixed_tests_short":True,
        "product_error":False, "Stable.small":False, "Stable.mixed":True, "Stable.large_values":True, "Stable.total_change":True, "theorem_2_2":True,
    }
    names = {"EHWindow.Short."+n: b for n,b in targets.items()}
    text = (ROOT / 'scripts/DependencyAudit.lean').read_text()
    assert text.count('`WindowSolution') == 2
    text = text.replace('`WindowSolution', '`ProofNotes')
    with tempfile.TemporaryDirectory() as d:
        audit = Path(d)/"Extra.lean"
        audit.write_text(text)
        refs = run('lake','env','lean','--run',str(audit),*names)
        data = {}
        for ln in refs.splitlines():
            n,m,k,*c = json.loads(ln)
            assert n not in data and k != 'axiom', n
            data[n] = (m,k,c)
        for n,b in names.items():
            assert data[n][1]=='theorem', n
            seen = visit(n,data)
            assert (NONVANISHING in seen)==b, n
            print(("New.grh " if b else "direct  ")+n)
        check = Path(d)/"Verify.lean"
        check.write_text("import ProofNotes\n"+"\n".join("#print axioms "+n for n in names)+"\n")
        lines = run('lake','env','lean',str(check)).splitlines()
        assert len(names)==len(lines), lines
        for line,n in zip(lines,names):
            assert line.startswith("'"+n+"' depends on axioms: [") and line.endswith("]"), line
            assert set(line.split("[")[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
        print(len(names),"axiom and dependency checks passed")

if __name__ == "__main__":
    main()
