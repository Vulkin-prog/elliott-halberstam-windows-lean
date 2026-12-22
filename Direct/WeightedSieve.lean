module

public import Windows.Rotated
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


/-! # The multiplicative sieve with reciprocal totient weights

Retain the factor φ(q) in Parseval on the units. The lower limit on q
then contributes a full factor U on the left side of the sieve. -/

def measure (S : Finset ℕ) (F : Family) :=
  ∑ q ∈ S, (∑ χ ∈ prim q, ‖F q χ‖^2) / φ q

theorem measure_nn (S : Finset ℕ) (F : Family) : 0 ≤ measure S F :=
  sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (φ_nn _)

theorem weighted_transfer (q : ℕ) [NeZero q] (hu : U ≤ q) (T : Finset ℤ) (z : ℤ → ℂ) :
    U * ((∑ χ ∈ prim q, ‖∑ m ∈ T, z m * χ m‖^2) / φ q) ≤
      ∑ a : (ZMod q)ˣ, ‖PrimeVariance.additiveSum T z a‖^2 := by
  rw [← mul_div_assoc,div_le_iff₀ φ_pos,mul_comm _ (φ q)]
  refine (mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ ψ : DC q, ‖∑ a : (ZMod q)ˣ, PrimeVariance.additiveSum T z a * ψ a.val‖^2 := by
      exact sum_le_sum_of_injOn Inv.inv inv_injective.injOn (subset_univ _)
        (fun χ hχ => (PrimeVariance.primitive_transfer χ (mem_prim.mp hχ) T z).le)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := PrimeVariance.energy_units (q:=q) (PrimeVariance.additiveSum T z)

theorem weighted_sieve (hu : 0 < U) (hu' : ∀ q ∈ S, U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U)
    (hv : 1 ≤ V) (hj : ∀ n ∈ J, (n:ℝ) ≤ V) (f : ℕ → ℂ) :
    U * measure S (poly J f) ≤ (28*V+16*U^2)*mass J f := by
  let v : ↥S → ℕ := Subtype.val
  have hp (i : ↥S) : 0 < v i := Nat.cast_pos (α:=ℝ) |>.mp
    (hu.trans (hu' _ i.property).1)
  have : ∀ i, NeZero (v i) := fun i => ⟨(hp i).ne'⟩
  have hc : PrimeVariance.Farey.CommonBound v ((2*U)^2) := by
    intro i j
    refine ⟨v i * v j, Nat.mul_pos (hp i) (hp j),?_,dvd_mul_right _ _,dvd_mul_left _ _⟩
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (hu' _ i.property).2 (hu' _ j.property).2 (by positivity) (by positivity)
  let T := J.image (Nat.cast : ℕ → ℤ)
  have ht : ∀ m ∈ T, 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+V := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    simp only [Int.cast_zero,Int.cast_natCast,zero_add]
    exact ⟨by positivity,hj _ hn⟩
  let z : ℤ → ℂ := fun m => f m.toNat
  have hh := PrimeVariance.Farey.sieve v Subtype.val_injective hc (by positivity) hv T 0 ht z
  rw [Fintype.sum_sigma,show 4*(2*U)^2=16*U^2 by ring] at hh
  have hh' := (sum_le_sum (s:=univ) (fun (i : ↥S) _ =>
    weighted_transfer (v i) (hu' _ i.property).1.le T z)).trans hh
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) J := Nat.cast_injective.injOn
  simp only [T,sum_image hi,z,Int.cast_natCast,Int.toNat_natCast] at hh'
  rw [measure,mul_sum,← sum_coe_sort S]
  exact hh'


end
end EHWindow.Direct
