module

public import Windows.Induction
public import Windows.BasicWeight
import PrimeVariance.Conductors
import PrimeVariance.Mangoldt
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
open DirichletCharacter
variable {b t : ℝ} {q n L r : ℕ} {χ : DC q}


/-! # Terms lost at primes dividing the induced level -/

def partialTwist (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :=
  ∑ n ∈ cut L, χ n * primeTerm b L t n

theorem twist_tail (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {q : ℕ}, ∀ χ : DC q,
      ‖primeTwist b L t χ - partialTwist b L t χ‖ ≤ 1 := by
  filter_upwards [cut_tail hb] with L hL t q χ
  exact hL t (fun n : ℕ => χ n * primeTerm b L t n) fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem lift_partial (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {r : ℕ} (hr : r ∣ q), ∀ χ : DC r,
      ‖partialTwist b L t (changeLevel hr χ) - partialTwist b L t χ‖ ≤
        X L^b * (L:ℝ)^(4:ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [W_zero hb,absorb_constant (2000/Real.log 2) 3] with L hw h
  intro t q _ hq r hr χ
  have hp := X_pos L
  have ht := NeZero.pos q
  refine (PrimeVariance.excluded_error ((X_one _).trans (X_le_ceiling L))
    (fun n hn => (mem_moduli.mp hn).2) ht
    (by positivity : 0 ≤ 2*(L*X L^b)) (s:=cut L)
    (f:=fun n : ℕ => changeLevel hr χ n * primeTerm b L t n)
    (g:=fun n : ℕ => χ n * primeTerm b L t n) ?_ ?_).trans ?_
  · intro n _ hn
    have hh := χ.changeLevel_eq_cast_of_dvd' hr
      (PrimeVariance.coprime_int (w := (n : ℤ)) (by simpa using hn.symm))
    simp only [Int.cast_natCast] at hh
    rw [hh]
  · intro n _ _
    have hl := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
    rw [← sub_mul,norm_mul,primeTerm_norm]
    have hn := (norm_sub_le _ _).trans (add_le_add
      ((changeLevel hr χ).norm_le_one (n:ZMod q)) (χ.norm_le_one (n:ZMod r)))
    apply (mul_le_mul hn (mul_le_mul_of_nonneg_left (hw _) hl)
      (by positivity) (by norm_num)).trans_eq
    ring
  · rw [log_ceiling]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_le_L (by positivity) hq) (by positivity)) (by positivity)).trans
    have he : 2000 / Real.log 2 * (L:ℝ)^3 ≤ (L:ℝ)^(4:ℝ) := by
      convert h using 1
      · norm_num
      · norm_num
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    exact le_of_eq (by ring)

theorem lift_twist (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {r : ℕ} (hr : r ∣ q), ∀ χ : DC r,
      ‖primeTwist b L t (changeLevel hr χ) - primeTwist b L t χ‖ ≤
        X L^b * (L:ℝ)^(5:ℝ) := by
  filter_upwards [twist_tail hb,lift_partial hb,eventually_real 3] with L he hl hL
  intro t q _ hq r hr χ
  have hm := he t χ
  rw [norm_sub_rev] at hm
  refine (norm_approx (he t (changeLevel hr χ)) (norm_approx (hl t hq hr χ) hm)).trans ?_
  have h₁ : 1 ≤ X L^b * (L:ℝ)^(4:ℝ) := one_le_mul_of_one_le_of_one_le
    (Xb_one hb _) (Real.one_le_rpow (by linarith) (by norm_num))
  rw [show (5:ℝ)=4+1 by norm_num,Real.rpow_add_one (by linarith),← mul_assoc]
  nlinarith

theorem imprimitive_formula (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ q ∈ moduli (Q b L), ∀ a : UnitClass q,
      ‖(φ q : ℂ)*D b L t a + root L*U b L t a‖ ≤ φ q * (X L^b * (L:ℝ)^(max 5 (max 1 B+1)+1)) := by
  filter_upwards [lift_twist hb,lemma_6_1 hb B,absorb_sum 5 (max 1 B+1),eventually_gt_atTop 0]
    with L ht he ha hL t h q hq a
  have := moduli_nz hq
  have hp := X_pos L
  refine transfer hb hL t a (fun r hr χ hχ => ?_)
  have := moduli_nz (divisor_mem hq hr)
  exact (norm_approx (ht t ((mem_moduli.mp hq).2.trans (Q_le_X hb _)) hr χ)
    (he (mem_moduli.mp (divisor_mem hq hr)).2 (mem_prim.mp hχ) t h)).trans
    (scale_sum (by positivity) le_rfl le_rfl ha)

end
end EHWindow
