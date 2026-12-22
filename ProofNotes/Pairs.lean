module

public import ProofNotes.Energy
public import Direct.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # A strictly shorter common window for Theorem 1.1 -/

def pairs (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ χ ∈ prim q, ∑ ψ ∈ (prim q).erase χ, phase H b L t a χ * conj (phase H b L t a ψ)

def pairPeak (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := maxNorm (pairs (q:=q) H b L t)

def Test (H b : ℝ) :=
  GridEstimate X (fun L t => ∑ q ∈ moduli (Q b L), pairPeak H b L t q / φ q)

theorem diagonal_identity (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    pairs H b L t a + (energy H b L t q : ℂ) = ↑(‖project H b L t a‖^2 : ℝ) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',project,map_sum,sum_mul,pairs,energy,Complex.ofReal_sum,← sum_add_distrib]
  refine sum_congr rfl fun χ hχ => ?_
  rw [mul_sum, ← phase_norm H b L t a χ, Complex.ofReal_pow,← Complex.mul_conj']
  exact sum_erase_add _ _ hχ

theorem pair_close (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    |pairPeak H b L t q - peak H b L t q ^ 2| ≤ energy H b L t q := by
  have h (a : UnitClass q) : |‖pairs H b L t a‖ - ‖project H b L t a‖^2| ≤ energy H b L t q := by
    have hu := abs_norm_sub_norm_le (pairs H b L t a) (↑(‖project H b L t a‖^2 : ℝ) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖project H b L t a‖),
      ← diagonal_identity,sub_add_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (energy_nn ..)] at hu
    exact hu
  obtain ⟨i,hi⟩ := maxNorm_eq (pairs (q := q) H b L t)
  obtain ⟨j,hj⟩ := maxNorm_eq (project (q := q) H b L t)
  unfold pairPeak peak
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [hj]
    linarith [(abs_le.mp (h j)).1,norm_le_maxNorm (pairs H b L t) j]
  · rw [hi]
    linarith [(abs_le.mp (h i)).2,pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxNorm (project H b L t) i) 2]

/-- The only analytic input beyond stability that is needed to transfer
the test at two widths is the original saving on the diagonal. -/
theorem Stable.transfer (h : Stable b H) (hb : Admissible b)
    (hd : Diagonal b (fun L => moduli (Q b L))) : PairEstimate b ↔ Test H b := by
  let S := fun L => moduli (Q b L)
  have he := h.complete_iff hb (S:=S) (fun _ => Subset.refl _) (by decide : 0 < 1)
  have hd' := h.energy_saves hb (fun _ => Subset.refl _) hd
  rw [pairEstimate_iff,Test,gridEstimate_iff (fun L => (X_pos L).le)]
  refine Iff.trans ?_ (Iff.trans he ?_)
  · change pairTest b S ↔ completeTest b S 1
    unfold completeTest
    simp only [pow_one,mul_one]
    -- Only the old diagonal saving is needed here, too.
    apply close_saves (fun L => (X_pos L).le)
    apply (show Saves X _ from hd).mono
    exact fun _ _ => Eventually.of_forall fun L t _ => by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q _ => ?_)
      rw [← sub_div,abs_div,abs_of_nonneg (φ_nn _)]
      exact div_le_div_of_nonneg_right (EHWindow.pair_close ..) (φ_nn _)
  · unfold complete
    simp only [pow_one,mul_one]
    apply close_saves (fun L => (X_pos L).le)
    apply hd'.mono
    exact fun _ _ => Eventually.of_forall fun L t _ => by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q _ => ?_)
      rw [← sub_div,abs_div,abs_of_nonneg (φ_nn _),abs_sub_comm]
      exact div_le_div_of_nonneg_right (pair_close ..) (φ_nn _)

theorem Stable.iff_test (h : Stable b H) (hb : Admissible b) : PairEstimate b ↔ Test H b :=
  h.transfer hb (Direct.diagonal_saves hb (Eventually.of_forall fun _ => Subset.refl _))

theorem test_iff (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b) :
    PairEstimate b ↔ Test H b := (stable_line hb hu he).iff_test hb

theorem fixed_level (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b)
    (h : Test H b) : ∀ u, u < level b → MaximalAt u := by
  intro u hlt
  exact maximalAt_iff.mpr (Direct.pair_sufficient hb
    (pairEstimate_iff.mp ((test_iff hb hu he).mpr h)) u hlt)

/-- A family of radii chosen independently of L, t, q and the class. -/
theorem pair_family {w : ℝ → ℝ} (hw : ∀ b, Admissible b → line b ≤ w b ∧ w b ≤ T b) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Test (w b) b :=
  Direct.pair_criterion.trans (forall_congr' fun b =>
    forall_congr' fun hb => test_iff hb (hw b hb).1 (hw b hb).2)

theorem pair_sequence_short {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → line b ≤ w b ∧ w b ≤ T b)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (ha : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, Test (w (β n)) (β n) :=
  (Direct.pair_sequence ht ha).trans (forall_congr' fun n =>
    test_iff (ha n) (hw _ (ha n)).1 (hw _ (ha n)).2)

/-- The edge-radius estimate on each discarded zero is valid on the entire strip. -/
theorem pairs_edge : ElliottHalberstam ↔ ∀ b, Admissible b → Test (edge b) b :=
  Direct.pair_criterion.trans (forall_congr' fun _ => forall_congr' fun hb =>
    (stable_edge hb le_rfl (edge_lt_T hb).le).iff_test hb)

/-- The smaller line radius uses the imported proof of nonvanishing. -/
theorem pairs_line : ElliottHalberstam ↔ ∀ b, Admissible b → Test (line b) b :=
  pair_family fun _ hb => ⟨le_rfl, (line_lt_edge hb).le.trans (edge_lt_T hb).le⟩

/-- The entire interval of widths from the strip threshold up to the
original cutoff has the same test. No location theorem for zeros is used. -/
theorem strip_iff (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b) :
    PairEstimate b ↔ Test H b := (stable_edge hb hu he).iff_test hb

theorem strip_level (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b)
    (h : Test H b) : ∀ u, u < level b → MaximalAt u := by
  intro u hlt
  exact maximalAt_iff.mpr (Direct.pair_sufficient hb
    (pairEstimate_iff.mp ((strip_iff hb hu he).mpr h)) u hlt)

theorem strip_pairs {w : ℝ → ℝ} (hw : ∀ b, Admissible b → edge b ≤ w b ∧ w b ≤ T b) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Test (w b) b :=
  Direct.pair_criterion.trans (forall_congr' fun b =>
    forall_congr' fun hb => strip_iff hb (hw b hb).1 (hw b hb).2)

theorem strip_pairs_along {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → edge b ≤ w b ∧ w b ≤ T b)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (ha : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, Test (w (β n)) (β n) :=
  (Direct.pair_sequence ht ha).trans (forall_congr' fun n =>
    strip_iff (ha n) (hw _ (ha n)).1 (hw _ (ha n)).2)

end
end EHWindow.Short
