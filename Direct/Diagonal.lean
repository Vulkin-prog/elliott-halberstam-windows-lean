module

public import Direct.Mean
public import Direct.High
public import Direct.Forward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Removing the diagonal in every subfamily

At low moduli compare with the complete second moment by Parseval.
Above the square root use the summed multiplicative large sieve.
-/

theorem low_moment (hb : Admissible b) :
    squareTest b (fun L => moduli (low b L)) := by
  have he := (lemma_7_1 hb ((low_le_Q hb).mono fun _ h => moduli_mono h)
    (show 0 < 1 by decide)).mp (low_primitive hb)
  simpa only [squareTest,completeTest,pow_one,mul_one] using he

theorem V_sum_high (hb : Admissible b) {J : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, J L ⊆ moduli (Q b L))
    (hr : ∀ L, ∀ q ∈ J L, root L < (q:ℝ)) :
    Saves X (fun L t => ∑ q ∈ J L, V2 b L t q / φ q) := by
  intro A B _
  filter_upwards [high_energy hb B,hs,R_saving hb 1 4 A,eventually_gt_atTop 0]
    with L he hj hL hl t ht
  have hQ := Q_pos b L
  rw [one_mul,Real.rpow_ofNat] at hL
  refine le_trans ?_ ((mul_le_mul (Q_le_R b L)
    (he t (grid_bound hl ht) hj (hr L))
    (sum_nonneg (fun _ _ => energy_nn ..)) (R_pos _ _).le).trans hL)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have h := mem_moduli.mp (hj hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2 (energy_nn ..))
  rw [energy,mul_div_cancel₀ _ (by exact_mod_cast h.1.ne')]

theorem diagonal_saves (hb : Admissible b) (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    Saves X (fun L t => ∑ q ∈ S L, V2 b L t q / φ q) := by
  let p := fun L (q : ℕ) => (q:ℝ) ≤ low b L
  let J := fun L => (S L).filter fun q => ¬ p L q
  have hh : ∀ L, ∀ q ∈ J L, root L < (q:ℝ) := fun L q hq =>
    (root_low hb L).trans_lt (lt_of_not_ge (mem_filter.mp hq).2)
  have he := V_sum_high hb (J:=J) (hs.mono fun _ h => (filter_subset ..).trans h) hh
  have hl := low_moment hb
  unfold squareTest at hl
  apply (hl.add he (Eventually.of_forall fun _ => (X_pos _).le)).mono
  intro _ _
  filter_upwards [hs] with L hs' t _
  rw [← sum_filter_add_sum_filter_not (S L) (p L)]
  apply add_le_add_left
  have h : (S L).filter (p L) ⊆ moduli (low b L) := by
    intro q hq
    have hh := mem_filter.mp hq
    exact mem_moduli.mpr ⟨(mem_moduli.mp (hs' hh.1)).1,hh.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => div_nonneg (sq_nonneg _) (φ_nn _)))
  refine sum_le_sum fun q hq => ?_
  have := moduli_nz (h hq)
  exact div_le_div_of_nonneg_right (V2_le_max ..) (φ_nn _)

theorem pair_iff_square (hb : Admissible b) (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    pairTest b S ↔ squareTest b S := by
  have hd := diagonal_saves hb hs
  have hx := Eventually.of_forall (fun L => (X_pos L).le) (f := atTop)
  constructor
  · intro h
    apply ((show Saves _ _ from h).add hd hx).mono
    intro B _
    exact Eventually.of_forall fun L t _ => by
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (pair_close b L t q)).1]) (φ_nn q)
  · intro h
    apply ((show Saves _ _ from h).add hd hx).mono
    intro B _
    exact Eventually.of_forall fun L t _ => by
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (pair_close b L t q)).2]) (φ_nn q)

theorem pair_iff_primitive (hb : Admissible b) {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    pairTest b S ↔ primitiveTest b S := by
  refine (pair_iff_square hb hs).trans ?_
  simpa only [completeTest,squareTest,mul_one,pow_one] using
    (lemma_7_1 hb hs (show 0 < 1 by decide)).symm

end
end EHWindow.Direct
