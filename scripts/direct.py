#!/usr/bin/env python3
"""Check the direct proofs and inspect their compiled references."""
from pathlib import Path
import json
import subprocess
import tempfile

from routes import ROOT, NONVANISHING, visit, path

TARGETS = [
    "origin_simple", "den_left", "left_log", "full_heights",
    "residues", "explicit_window", "lemma_6_1",
    "weighted_sieve", "stair_sum", "cut_measure", "cut_error", "dyadic_second_moment",
    "imprimitive_formula", "max_transfer", "primitive_bound", "lemma_7_1", "transfer_close", "weighted_iff_primitive", "zeta_gap", "Z_one", "weighted_one", "weighted_iff_discrete",
    "max_of_BV", "max_below_half", "point_below_half", "maximal_one", "proposition_4_1", "weighted_low", "proposition_5_1", "primitive_parseval", "high_energy", "diagonal_saves", "pair_iff_primitive", "weighted_forward", "weighted_reverse", "even_moment", "theorem_1_1", "pair_criterion", "pair_sequence", "pairs_often", "pair_sufficient", "eh_maximal",
    "sqrt_cost", "penalty_sum", "exclude_uniform", "exclusion_equiv", "retained_primitive", "pair_iff_many", "theorem_2_1", "tuple_criterion", "tuple_sequence", "fixed_tests",
    "prime_saving", "prime_scale", "precise_weight", "normal_pnt", "central_average", "full_average", "short_average", "prime_covariance", "prime_short", "zero_energy", "lift_inner", "full_correlation", "short_correlation", "poly_energy", "diag_controlled", "mixed_sieve", "als_controlled", "envelope_sum", "short_fourth", "approximation", "energy_at", "covariance", "zero_short", "short_lower", "positive_proportion", "mass_lower", "mass_upper",
]

def run(*cmd):
    return subprocess.check_output(cmd,cwd=ROOT,text=True)

def main():
    names = ["EHWindow.Direct." + n for n in TARGETS]
    assert len(set(names)) == len(names)
    text = (ROOT / 'scripts/DependencyAudit.lean').read_text()
    assert text.count('`WindowSolution') == 2
    text = text.replace('`WindowSolution', '`Direct')
    text = text.replace('`Windows,', '`Windows, `ProofNotes, `LeanLab,')
    with tempfile.TemporaryDirectory() as d:
        audit = Path(d)/"Refs.lean"
        audit.write_text(text)
        refs = run('lake','env','lean','--run',str(audit),*names)
        data = {}
        for ln in refs.splitlines():
            n,m,k,*c = json.loads(ln)
            assert n not in data and k != 'axiom', n
            data[n] = (m,k,c)
        bad = []
        for n in names:
            assert data[n][1]=='theorem', n
            seen = visit(n,data)
            grh = sorted(z for z in seen if data[z][0].split('.')[0] in ('AffineGRH','ErdosGRH'))
            if NONVANISHING in seen:
                print(*path(NONVANISHING,seen),sep=' → ')
                bad.append(n)
            print(n,len(seen),len(grh),', '.join(grh[:3]))
        assert not bad, bad
        check = Path(d)/"Verify.lean"
        check.write_text("import Direct\n"+"\n".join("#print axioms "+n for n in names)+"\n")
        lines = run('lake','env','lean',str(check)).splitlines()
        assert len(names)==len(lines), lines
        for line,n in zip(lines,names):
            assert line.startswith("'"+n+"' depends on axioms: [") and line.endswith("]"), line
            assert set(line.split("[")[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
        print(len(names),"axiom and dependency checks passed")

if __name__ == '__main__':
    main()
