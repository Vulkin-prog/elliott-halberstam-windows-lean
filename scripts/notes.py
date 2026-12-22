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
        "Stable.transfer":False, "fixed_level":True, "pairs_edge":False,
        "pairs_line":True, "pair_family":True, "pair_sequence_short":True,
        "edge_decimal":False, "line_decimal":False, "shorter_example":True,
        "edge_limit":False, "line_limit":False,
        "union_removal":False, "excluded_max":False, "Stable.peak_bound":False, "Stable.transfer_many":False, "tuples_line":True, "tuples_edge":False, "tuple_sequence_short":True, "fixed_tests_short":True,
        "product_error":False, "Stable.small":False, "Stable.mixed":True, "Stable.large_values":False, "Stable.total_change":True, "theorem_2_2":True,
        "strip_iff":False, "strip_level":False, "strip_example":False,
        "strip_pairs":False, "strip_pairs_along":False, "Stable.iff_test":False,
        "cost_sum":False, "Stable.pay":False, "exclusion_equiv":False,
        "many_strip_iff":False, "strip_fixed_tests":False, "strip_tuples":False,
        "strip_tuples_along":False, "Stable.compare":False, "Stable.covariance":False,
        "Stable.mass_lower":False, "Stable.mass_upper":False, "strip_theorem_2_2":False,
        "shifted":False, "rate_pos":False, "rate_cont":False,
        "right_worst":False, "middle_worst":False, "right_crossing":False,
        "middle_crossing":False, "cost_bound_iff":False, "strip_cost_iff":False,
        "middle_cost_iff":False, "strip_unit_iff":False, "middle_unit_iff":False,
        "strip_poly_iff":False, "middle_poly_iff":False, "strip_scale_iff":False,
        "middle_scale_iff":False,
        "first_at":False, "second_at":False, "derivative_at_one":False,
        "derivative_at_half":False, "distance_of_scales":False, "opposite_conductor":False,
        "cancelled_pair":False, "cancelled_tuple":False, "normalized_error":False,
        "gaussian_limit":False, "separated_limit":False, "exponent_identity":False,
        "absolute_loss":False, "no_absolute_test":False, "upper_pairs":False,
        "absolute_pairs":False, "no_absolute_pairs":False,
        "affine_piece":False, "lastValue_le":False, "finite_endpoints":False,
        "attaining_endpoint":False, "attained_iff":False, "initial_error":False,
        "first_jump":False, "jump_gap":False, "supremum_not_attained":False,
        "example_two":False, "first_return":False, "discrete_le_sup":False,
        "rounding":False, "rounding_sum":False, "integer_iff":False,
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
