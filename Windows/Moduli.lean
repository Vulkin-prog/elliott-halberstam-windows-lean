module

public import Windows.Growth
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Positive integer moduli, harmonic weights and uniform savings -/

def moduli (u : ℝ) : Finset ℕ := Icc 1 ⌊u⌋₊

def φ (q : ℕ) : ℝ := q.totient

variable {U V b : ℝ} {q L : ℕ} {S : Finset ℕ}

theorem mem_moduli : q ∈ moduli U ↔ 0 < q ∧ (q:ℝ) ≤ U := by
  rw [moduli,mem_Icc]
  by_cases hu : 0 ≤ U
  · rw [Nat.le_floor_iff hu]
    exact and_congr_left' Iff.rfl
  · have h : ¬ (q:ℝ) ≤ U := fun h => hu ((Nat.cast_nonneg _).trans h)
    simp [h,Nat.floor_of_nonpos (not_le.mp hu).le]
    omega

theorem moduli_mono (h : U ≤ V) : moduli U ⊆ moduli V :=
  fun _ hq => mem_moduli.mpr ⟨(mem_moduli.mp hq).1,(mem_moduli.mp hq).2.trans h⟩

theorem moduli_card (U : ℝ) : (moduli U).card = ⌊U⌋₊ := by
  simp [moduli,Nat.card_Icc]

theorem moduli_size (hU : 0 ≤ U) (hs : S ⊆ moduli U) : (S.card:ℝ) ≤ U :=
  (Nat.cast_le.mpr ((card_le_card hs).trans_eq (moduli_card U))).trans (Nat.floor_le hU)

theorem moduli_nz (hq : q ∈ moduli U) : NeZero q := ⟨(mem_moduli.mp hq).1.ne'⟩

theorem φ_pos [NeZero q] : 0 < φ q := by
  exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))

theorem φ_one_le [NeZero q] : 1 ≤ φ q := by
  unfold φ
  exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos _))

theorem φ_le (q : ℕ) : φ q ≤ q := Nat.cast_le.mpr (Nat.totient_le _)

theorem φ_nn (q : ℕ) : 0 ≤ φ q := Nat.cast_nonneg _

theorem φ_mul_le (j k : ℕ) : φ j * φ k ≤ φ (j*k) := by
  unfold φ
  exact_mod_cast Nat.totient_super_multiplicative j k

theorem moduli_sum_le (hU : 0 ≤ U) (hs : S ⊆ moduli U) {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ q ∈ S, f q ≤ C) : ∑ q ∈ S, f q ≤ U*C := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (moduli_size hU hs) hC

/-- At every polynomial grid, save every power of the logarithmic scale.
Arbitrary exponents allow the constant to be absorbed. -/
def Saves (x : ℕ → ℝ) (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ A B : ℝ, 0 < B → ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, M L t ≤ x L * (L:ℝ)^(-A)

namespace Saves

variable {x : ℕ → ℝ} {M N : ℕ → ℝ → ℝ}

theorem mono (h : Saves x M)
    (h' : ∀ B : ℝ, 0 < B → ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, N L t ≤ M L t) : Saves x N := by
  intro A B hB
  filter_upwards [h A B hB,h' B hB] with L hL hL' using fun t ht => (hL' t ht).trans (hL t ht)

theorem add (h : Saves x M) (h' : Saves x N) (hx : ∀ᶠ L in atTop, 0 ≤ x L) :
    Saves x (fun L t => M L t + N L t) := by
  intro A B hB
  filter_upwards [h (A+1) B hB,h' (A+1) B hB,hx,eventually_real 2] with L hL hL' hx h2 t ht
  have hp : 0 < (L:ℝ) := by linarith
  refine (add_le_add (hL t ht) (hL' t ht)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hx
  rw [← two_mul,show -(A+1) = -A-1 by ring,Real.rpow_sub hp,Real.rpow_one,mul_div_assoc',
    div_le_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem poly (h : Saves x M) (k : ℝ) : Saves x (fun L t => M L t * (L:ℝ)^k) := by
  intro A B hB
  filter_upwards [h (A+k) B hB,eventually_real 1] with L hL h1 t ht
  have hp : 0 < (L:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_right (hL t ht) (Real.rpow_pos_of_pos hp k).le).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hp, show -(A+k)+k = -A by ring]

end Saves

end
end EHWindow
