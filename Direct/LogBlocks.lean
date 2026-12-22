module

public import Direct.Stair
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


/-! # Both normalisations simultaneously on logarithmic blocks

A single summable sequence majorises the profiles on the lines
Re s = 1/2 and Re s = 1, each at its own centre. -/

def piece (L j : ℕ) := (cut L).filter (fun n : ℕ => ⌊Real.log n⌋₊ = j)

theorem piece_mem (hn : n ∈ piece L j) : n ∈ cut L := (mem_filter.mp hn).1

theorem piece_pos (hn : n ∈ piece L j) : 0 < n := (mem_moduli.mp (piece_mem hn)).1

theorem piece_bounds (hn : n ∈ piece L j) : (n:ℝ) ≤ roof j ∧ roof j ≤ n*Real.exp 1 := by
  obtain ⟨_,rfl⟩ := mem_filter.mp hn
  have hp := piece_pos hn
  have h₀ : (0:ℝ) < n := by positivity
  have hh := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ n)
  constructor
  · rw [← Real.log_le_log_iff h₀ (roof_pos _),roof,Real.log_exp]
    exact (Nat.lt_floor_add_one _).le
  · rw [roof,Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
      (Nat.floor_le hh)).trans_eq (Real.exp_log h₀)) (Real.exp_pos _).le

theorem all_pieces (L : ℕ) (f : ℕ → ℂ) :
    poly (cut L) f = ∑ j ∈ blocks L, poly (piece L j) f := by
  funext q χ
  rw [family_sum]
  have hm (n : ℕ) (hn : n ∈ cut L) : ⌊Real.log n⌋₊ ∈ blocks L := by
    have hh := Nat.floor_le_of_le
      (show Real.log n ≤ ((1000*L:ℕ):ℝ) by simpa using cut_log hn)
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hh)
  exact (sum_fiberwise_of_maps_to hm (fun n => f n*χ n)).symm

def price (b σ : ℝ) (L j : ℕ) :=
  stair ((L:ℝ) + L*drift b σ) (width L) j

theorem price_pos (b σ : ℝ) (hL : 0 < L) (j : ℕ) :
    0 < price b σ L j := stair_pos _ (width_pos hL) _

theorem price_sum (hL : 0 < L) (hσ : -1 ≤ drift b σ) :
    ∑ j ∈ blocks L, price b σ L j ≤ 4 :=
  stair_sum (by nlinarith [Nat.cast_nonneg (α:=ℝ) L]) (one_le_width hL) _

theorem piece_profile (hb : Admissible b) (hσ : Axis σ) (hs : σ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ {j n}, n ∈ piece L j →
      ‖profile b L σ (argX L n)‖ ≤ C * price b σ L j := by
  obtain ⟨C,hC,h⟩ := profile_exp hb hσ 0
  refine ⟨C*Real.exp 1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L he hL j n hn
  have hp := piece_pos hn
  have hz := he (argX L n)
  simp only [iteratedDeriv_zero,Nat.zero_add,pow_one,amp,hs,ite_false,mul_one,
    coordinate,argX_eq L hp,abs_div,abs_of_pos (width_pos hL),sub_sub] at hz
  have hj := (mem_filter.mp hn).2
  subst j
  rw [argX_eq L hp]
  refine hz.trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc,mul_assoc C (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (stair_le (one_le_width hL) hp) hC.le

def charge (b : ℝ) (L j : ℕ) := price b (1/2) L j + price b 1 L j

theorem charge_nn (b : ℝ) (hL : 0 < L) (j : ℕ) :
    0 ≤ charge b L j := add_nonneg (price_pos _ _ hL _).le (price_pos _ _ hL _).le

theorem charge_sum (hb : Admissible b) (hL : 0 < L) :
    ∑ j ∈ blocks L, charge b L j ≤ 8 := by
  simp only [charge,sum_add_distrib]
  linarith [price_sum (b:=b) (σ:=1/2) hL (by rw [drift_half]; linarith [hb.2]),
    price_sum (b:=b) (σ:=1) hL (by rw [drift_one]; linarith [hb.d_pos])]


end
end EHWindow.Direct
