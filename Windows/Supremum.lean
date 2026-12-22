module

public import Windows.ImpliedConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x u θ A B C α σ : ℝ} {q n L r : ℕ}

/-! # The supremum over all sharp cutoffs

The von Mangoldt sum can jump at the right endpoint. A greatest
value need not exist. We identify the genuine supremum *inside*
the sum with a bound uniform in independently chosen endpoints.
-/

def sharpSup (x : ℝ) (q : ℕ) :=
  sSup ((fun u => sharpMax u q) '' Set.Icc 0 x)

def MaximalAt (θ : ℝ) : Prop :=
  LogEstimate (fun x => ∑ q ∈ moduli (x^θ), sharpSup x q)

theorem sharp_bounded (x : ℝ) (q : ℕ) :
    BddAbove ((fun u => sharpMax u q) '' Set.Icc 0 x) := by
  refine ⟨(∑ n ∈ moduli x, Λ n) + x / φ q,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  refine sharpMax_le.mpr fun a => ?_
  rw [Δ]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have hn := fun n => mul_nonneg (mark_nn a n) (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
    rw [abs_of_nonneg (sum_nonneg (fun n _ => hn n))]
    have h := sum_le_sum_of_subset_of_nonneg (moduli_mono hy.2)
      (f:=fun n => Λ n) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact le_trans (sum_le_sum (fun n _ => mul_le_of_le_one_left
      ArithmeticFunction.vonMangoldt_nonneg (mark_le a n))) h
  · rw [abs_of_nonneg (div_nonneg hy.1 (φ_nn _))]
    exact div_le_div_of_nonneg_right hy.2 (φ_nn _)

theorem sharp_le_sup (q : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 x) :
    sharpMax y q ≤ sharpSup x q :=
  le_csSup (sharp_bounded x q) ⟨y,hy,rfl⟩

theorem sum_sup_le (hx : 0 ≤ x) (S : Finset ℕ) :
    ∑ q ∈ S, sharpSup x q ≤ C ↔
      ∀ y : ℕ → ℝ, (∀ q ∈ S, y q ∈ Set.Icc 0 x) → ∑ q ∈ S, sharpMax (y q) q ≤ C := by
  refine ⟨fun h y hy => (sum_le_sum (fun q hq => sharp_le_sup q (hy q hq))).trans h,?_⟩
  induction S using Finset.induction_on generalizing C with
  | empty => intro h; exact (by simpa using h (fun _ => 0) (by simp))
  | @insert q S hq ih =>
    intro h
    rw [sum_insert hq,← le_sub_iff_add_le]
    refine csSup_le ((Set.nonempty_Icc.mpr hx).image _) ?_
    rintro _ ⟨v,hv,rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro y hy
    let z := Function.update y q v
    have hh := h z (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · simpa [z] using hv
      · simpa [z,ne_of_mem_of_not_mem hs hq] using hy i hs)
    have he : ∑ i ∈ S, sharpMax (z i) i = ∑ i ∈ S, sharpMax (y i) i :=
      sum_congr rfl fun i hi => by rw [show z i = y i from
        Function.update_of_ne (ne_of_mem_of_not_mem hi hq) _ _]
    rw [sum_insert hq,he,show z q = v by simp [z],add_comm] at hh
    exact le_sub_iff_add_le.mpr hh

theorem maximalAt_iff : MaximalAt θ ↔ MaxLevel θ := by
  rw [MaximalAt,logEstimate_iff,MaxLevel]
  exact forall_congr' fun A => forall_congr' fun _ => eventually_congr
    ((eventually_ge_atTop (0:ℝ)).mono fun x hx => sum_sup_le hx _)

end
end EHWindow
