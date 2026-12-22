module

public import Windows.Progressions
public import Windows.LogPower
public import LeanLab.PNTPort.BVMax.Grid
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

/-! # The classical Bombieri–Vinogradov theorem for our sharp maximum

Each modulus has its own maximizing unit. Choose these units before
applying Bombieri–Vinogradov in the form for arbitrary reduced residues.
-/

open LeanLab

theorem congruence [NeZero q] (a : UnitClass q) (n : ℕ) :
    n % q = a.val.val % q ↔ a.val = n := by
  rw [← show (n : ZMod q) = ↑a.val.val ↔ n%q = a.val.val%q from
    ZMod.natCast_eq_natCast_iff n a.val.val q,ZMod.natCast_zmod_val,eq_comm]

theorem psi_eq [NeZero q] (x : ℝ) (a : UnitClass q) :
    Δ x a = HeathBrown1985.psi x q a.val.val - x / q.totient := by
  rw [Δ,φ,moduli,HeathBrown1985.psi,sum_filter]
  congr 1
  apply sum_congr rfl
  intro n _
  simp [mark,congruence,ite_mul]

theorem maximizing (x : ℝ) :
    ∃ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) ∧ ∀ q : ℕ, [NeZero q] →
      sharpMax x q = |HeathBrown1985.psi x q (a q) - x / q.totient| := by
  choose u hu using fun q : ℕ => maxNorm_eq (fun a : UnitClass q => (Δ x a : ℂ))
  refine ⟨fun q => (u q).val.val,fun q => ZMod.val_coe_unit_coprime (u q),?_⟩
  intro q _
  rw [sharpMax,hu,Complex.norm_real,Real.norm_eq_abs,psi_eq]

theorem max_of_BV (bv : PNTPort.BVMax.BombieriVinogradovMax) (hθ : θ < 1/2) :
    MaxLevel θ := by
  intro A hA
  obtain ⟨B,_,K,h⟩ := bv (A+1) (by linarith)
  filter_upwards [power_beats_log (sub_pos.mpr hθ) 1 B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop K),eventually_ge_atTop 2]
    with x hm hK hx y hy
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (by linarith : 1 < x)
  let z := fun q => if q ∈ moduli (x^θ) then y q else 0
  have hz (q : ℕ) : 0 ≤ z q ∧ z q ≤ x := by
    unfold z
    split
    next hq => exact hy _ hq
    next => exact ⟨le_rfl,hp.le⟩
  choose a ha he using fun q => maximizing (z q)
  have hu (q : ℕ) : Nat.Coprime (a q q) q := ha q q
  have hs : x^θ ≤ Real.sqrt x / Real.log x ^ B := by
    rw [one_mul] at hm
    rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ x^θ)).trans_eq ?_
    rw [← Real.rpow_add hp,add_sub_cancel]
  rw [show (∑ q ∈ moduli (x^θ), sharpMax (y q) q) =
      ∑ q ∈ moduli (x^θ), sharpMax (z q) q from
    sum_congr rfl fun q hq => by simp [z,hq]]
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun q => sharpMax (z q) q) (moduli_mono hs)
    (fun _ _ _ => sharpMax_nn ..)).trans
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) ((h x hx (fun q => a q q) hu z hz).trans ?_)
  · have := moduli_nz hq
    exact he q q
  · rw [Real.rpow_neg hl.le,← div_eq_mul_inv,Real.rpow_add_one hl.ne',div_le_div_iff₀
      (by positivity) (by positivity)]
    calc
      _ = K * (x * Real.log x ^ A) := by ring
      _ ≤ Real.log x * (x * Real.log x ^ A) := by gcongr
      _ = _ := by ring

end
end EHWindow.Direct
