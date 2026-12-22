module

public import Direct.WeightedSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open Complex (I)
open scoped ArithmeticFunction
open Sieve Mix
variable {b t a u x y U V σ A B C D : ℝ} {q n L j k : ℕ} {χ : DC q}
variable {S J : Finset ℕ} {F G : Family} {f : ℕ → ℂ}


/-! # Summing the envelope on unit logarithmic intervals

The sum is bounded independently of the centre and of the width w ≥ 1.
The split between the floor and its successor avoids any rounding loss. -/

variable {w : ℝ}

def stair (a w : ℝ) (j : ℕ) := Real.exp (-(|(j:ℝ)-a|/w))/w

theorem stair_pos (a : ℝ) (hw : 0 < w) (j : ℕ) : 0 < stair a w j :=
  div_pos (Real.exp_pos _) hw

theorem geometric (hw : 1 ≤ w) (I : Finset ℕ) :
    ∑ i ∈ I, Real.exp (-(1/w)) ^ i ≤ 2*w := by
  have hp : 0 < w := by linarith
  have hr : Real.exp (-(1/w)) < 1 := Real.exp_lt_one_iff.mpr (by simp [hp])
  have ht := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  apply (ht.sum_le_tsum I (fun i _ => by positivity)).trans
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  have he : Real.exp (-(1/w)) ≤ w/(w+1) := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    linarith
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr)]
  have he' := (le_div_iff₀ (by positivity : 0 < w+1)).mp he
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hr.le)]

theorem stair_sum (ha : 0 ≤ a) (hw : 1 ≤ w) (J : Finset ℕ) :
    ∑ j ∈ J, stair a w j ≤ 4 := by
  have hp : 0 < w := by linarith
  have side (I : Finset ℕ) (g : ℕ → ℕ) (hi : Set.InjOn g I)
      (hg : ∀ j ∈ I, (g j:ℝ) ≤ |(j:ℝ)-a|) : ∑ j ∈ I, stair a w j ≤ 2 := by
    unfold stair
    rw [← sum_div,div_le_iff₀ hp]
    refine le_trans ?_ (geometric hw (I.image g))
    rw [sum_image hi]
    refine sum_le_sum fun j hj => ?_
    rw [← Real.exp_natCast_mul,mul_neg,← mul_div_assoc,mul_one]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (hg _ hj) hp.le))
  let m := ⌊a⌋₊
  rw [← sum_filter_add_sum_filter_not J (fun j => j ≤ m)]
  refine (add_le_add (side _ (fun j => m-j) ?_ ?_) (side _ (fun j => j-(m+1)) ?_ ?_)).trans
    (by norm_num)
  · intro j hj k hk he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    simp only at he
    omega
  · intro j hj
    rw [Nat.cast_sub (mem_filter.mp hj).2]
    have hn : (m:ℝ) ≤ a := Nat.floor_le ha
    linarith [neg_le_abs ((j:ℝ)-a)]
  · intro j hj k hk he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    simp only at he
    omega
  · intro j hj
    rw [Nat.cast_sub (show m+1 ≤ j from Nat.lt_of_not_ge (mem_filter.mp hj).2),
      Nat.cast_add,Nat.cast_one]
    have hn : a < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [le_abs_self ((j:ℝ)-a)]

theorem stair_le (hw : 1 ≤ w) (hn : 0 < n) :
    Real.exp (-(|Real.log n - a|/w))/w ≤
      Real.exp 1 * stair a w ⌊Real.log n⌋₊ := by
  have hp : 0 < w := by linarith
  rw [stair,← mul_div_assoc,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hp.le
  apply Real.exp_le_exp.mpr
  have h₁ := Nat.floor_le (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have h₂ := Nat.lt_floor_add_one (Real.log n)
  have he := abs_sub_le (⌊Real.log n⌋₊:ℝ) (Real.log n) a
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at he
  field_simp
  linarith


end
end EHWindow.Direct
