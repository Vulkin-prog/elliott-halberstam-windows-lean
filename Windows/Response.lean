module

public import Windows.TrigScale
public import Windows.Bulk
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
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


variable {M N : ℝ} {a : UnitClass q} {g : ℝ → ℂ}

/-! # Controlling the replicas in an arithmetic progression

Cost of replacing a multiplier by one that is close on the central
logarithmic interval. Outside the interval we use only a uniform bound. -/

theorem response_sub (b : ℝ) (L : ℕ) (a : UnitClass q) (f g : ℝ → ℂ) :
    response b L a f - response b L a g = response b L a (fun x => f x-g x) := by
  simp only [response,mul_sub,sum_sub_distrib]

theorem response_interval (hQ : 1 ≤ Q b L) (hq : q ∈ moduli (Q b L))
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h₀ : ∀ n ∈ cut L, Λ n * ‖W b L (n/X L)‖ * ‖g (logY b L n)‖ ≤ M)
    (h₁ : ∀ n ∈ cut L, (n:ℝ)*(Λ n * ‖W b L (n/X L)‖ * ‖g (logY b L n)‖) ≤ N) :
    φ q * ‖response b L a g‖ ≤ 2*(Q b L*M + N*(1+1000*L)) := by
  let f := fun n : ℕ => Λ n * ‖W b L (n/X L)‖ * ‖g (logY b L n)‖
  have ht := ap_sum_le (1:UnitClass 1) (Subset.refl (cut L)) hM hN f h₀ h₁
  simp only [Nat.cast_one,mark_one,one_mul] at ht
  have ha := ap_sum_le a (Subset.refl (cut L)) hM hN f h₀ h₁
  have := moduli_nz hq
  have hh : ‖response b L a g‖ ≤
      (∑ n ∈ cut L, mark a n * f n) + 1/φ q * ∑ n ∈ cut L, f n := by
    rw [mul_sum,← sum_add_distrib]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coeff_abs a n) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by unfold f; ring)
  apply (mul_le_mul_of_nonneg_left hh (φ_nn q)).trans
  rw [mul_add,← mul_assoc (φ q) (1/φ q),mul_div_cancel₀ _ φ_pos.ne',one_mul,two_mul]
  have hf : 0 ≤ ∑ n ∈ cut L, mark a n * f n :=
    sum_nonneg fun n _ => mul_nonneg (mark_nn ..)
      (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (norm_nonneg _)) (norm_nonneg _))
  exact add_le_add (((mul_le_mul_of_nonneg_right (φ_le q) hf).trans ha).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mem_moduli.mp hq).2 hM) le_rfl))
    (ht.trans (add_le_add (le_mul_of_one_le_left hM hQ) le_rfl))

theorem response_error_zero (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ g : ℝ → ℂ, (∀ u, ‖g u‖ ≤ (L:ℝ)^3) → ∀ n ∈ cut L,
      Λ n * ‖W b L (n/X L)‖ * ‖g (logY b L n)‖ ≤ X L^b * (L:ℝ)^(6:ℝ) := by
  filter_upwards [W_zero hb,eventually_real 1000] with L hw hL g hg n hn
  have hx := X_pos L
  rw [Real.rpow_ofNat]
  apply (mul_le_mul (mul_le_mul (cut_Λ hn) (hw _) (norm_nonneg _) (by positivity))
    (hg _) (norm_nonneg _) (by positivity)).trans
  have he := mul_le_mul_of_nonneg_right hL
    (by positivity : 0 ≤ X L^b*(L:ℝ)^5)
  convert he using 1 <;> ring

theorem response_error_one (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ g : ℝ → ℂ, (∀ u, ‖g u‖ ≤ (L:ℝ)^3) →
      (∀ u : ℝ, |u| ≤ L → ‖g u‖ ≤ (L:ℝ)^(-(A+3))) →
      ∀ n ∈ cut L, (n:ℝ)*(Λ n * ‖W b L (n/X L)‖ * ‖g (logY b L n)‖) ≤
        X L * (L:ℝ)^(-A) := by
  filter_upwards [remote_bound hb one_pos (A+2+3),profile_bound hb axis_one,
    eventually_real 1000] with L hr hu hl g hg hgc n hn
  have hp : (0:ℝ) < L := by linarith
  have hn' := (mem_moduli.mp hn).1
  have hx := X_pos L
  have he : ‖profile b L 1 (argX L n)‖ * ‖g (logY b L n)‖ ≤ (L:ℝ)^(-(A+2)) := by
    rcases le_total |logY b L n| (L:ℝ) with h|h
    · have h' : ‖profile b L 1 (argX L n)‖ ≤ (L:ℝ) := by
        simpa [amp] using (hu (argX L n)).1
      apply (mul_le_mul h' (hgc _ h) (norm_nonneg _) hp.le).trans_eq
      rw [mul_comm,← Real.rpow_add_one hp.ne',show -(A+3)+1 = -(A+2) by ring]
    · have hd : distant b L 1 (argX L n) := by simpa only [distant,one_mul,logY] using h
      apply (mul_le_mul (hr _ hd).1 (hg _) (norm_nonneg _) (by positivity)).trans_eq
      rw [← Real.rpow_ofNat (L:ℝ) 3,← Real.rpow_add hp,show -(A+2+3)+3=-(A+2) by ring]
  rw [W_eq_profile _ _ hn']
  apply le_trans _ (power_absorb hx.le hp (mul_le_mul_of_nonneg_left he hx.le)
    ArithmeticFunction.vonMangoldt_nonneg
    ((cut_Λ hn).trans (show 1000*(L:ℝ) ≤ (L:ℝ)^(2:ℝ) by rw [Real.rpow_two]; nlinarith)))
  exact le_of_eq (by field_simp)

end
end EHWindow
