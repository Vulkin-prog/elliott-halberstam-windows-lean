module

public import Direct.Transfer
public import Zeta23.FromPNTPlus.ZetaBounds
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

/-! # The classical zero-free region at conductor one

At polynomial heights in L, the region of width c/(log |t|)^9 is
more than enough to save the factor exp(−L^(1/3)).
-/

theorem ninth_power (b B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ u : ℝ, |u-t| ≤ T b → 3 < |u| → (Real.log |u|)^9 ≤ gap L := by
  filter_upwards [absorb_sum B 1,eventually_real (T b),eventually_real 1,
    log_le_power (by norm_num : (0:ℝ) < 1/27) (max B 1 + 1)]
    with L he hT hL hp t ht u hu h
  have h₀ : 0 < (L:ℝ) := by linarith
  have hm : |u| ≤ (L:ℝ)^(max B 1 + 1) := by
    rw [Real.rpow_one] at he
    linarith [abs_sub_abs_le_abs_sub u t]
  have hl := Real.log_le_log (by linarith : 0 < |u|) hm
  rw [Real.log_rpow h₀] at hl
  refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ |u|)) (hl.trans hp) 9).trans_eq ?_
  rw [← Real.rpow_mul_natCast h₀.le, gap]
  norm_num

theorem gap_square {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, 2 * gap L * gap L ≤ c * L := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2/c))] with L he
  have hp : (2:ℝ) ≤ gap L * c := (div_le_iff₀ hc).mp he
  have h : gap L ^ 3 = L := by
    rw [gap,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  calc
    _ ≤ (gap L * c) * gap L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (gap L))]
    _ = c * gap L ^ 3 := by ring
    _ = _ := by rw [h]

theorem zeta_gap (b B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ χ : DC 1, ∀ ρ ∈ window b t χ, 2 * gap L ≤ (1-ρ.re) * (L:ℝ) := by
  obtain ⟨c,hc,h⟩ := ZetaZeroFree
  obtain ⟨σ,hσ,h'⟩ := ZetaNoZerosInBox 3
  filter_upwards [ninth_power b B,gap_square hc.1,gap_le_linear
    (by linarith : 0 < (1-σ)/2)] with L hg hn hl t ht χ ρ hρ
  obtain ⟨⟨hz,_,h₁⟩,hu⟩ := hρ
  rw [dirL_eq,LFunction_modOne_eq] at hz
  have h₀ : riemannZeta ((ρ.re:ℂ)+ρ.im*Complex.I) = 0 := by
    rwa [Complex.re_add_im]
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  rcases le_or_gt |ρ.im| 3 with he|he
  · have hs : ρ.re < σ := lt_of_not_ge (fun hh => h' _ he ρ.re hh h₀)
    linarith [mul_le_mul_of_nonneg_right hs.le hL]
  have hm := hg t ht ρ.im hu he
  have hp : 0 < (Real.log |ρ.im|)^9 := pow_pos (Real.log_pos (by linarith)) _
  have hs : ρ.re < 1 - c / (Real.log |ρ.im|)^9 :=
    lt_of_not_ge (fun hh => h ρ.re ρ.im he ⟨hh,h₁⟩ h₀)
  have hv := (div_le_iff₀ hp).mp (by linarith : c/(Real.log |ρ.im|)^9 ≤ 1-ρ.re)
  apply le_of_mul_le_mul_right _ (hp.trans_le hm)
  calc
    _ ≤ c * L := hn
    _ ≤ ((1-ρ.re) * gap L) * L := mul_le_mul_of_nonneg_right
      (hv.trans (mul_le_mul_of_nonneg_left hm (by linarith))) hL
    _ = _ := by ring

end
end EHWindow.Direct
