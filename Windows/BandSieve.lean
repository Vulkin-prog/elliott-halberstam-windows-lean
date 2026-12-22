module

public import Windows.AsymptoticSieve
public import Windows.BandCount
public import PrimeVariance.LargeSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction

namespace Mix

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # Large sieve with arbitrary coefficients over the same family -/

abbrev Point := Σ q : ℕ, DC q

def points (U : ℝ) : Finset Point := (Sieve.band U).sigma prim
def valAt (F : Family) (i : Point) := F i.1 i.2

theorem points_card (U : ℝ) : ((points U).card:ℝ) = pop U := by
  simp [points,card_sigma,pop]

theorem points_energy (U : ℝ) (F : Family) :
    ∑ i ∈ points U, ‖valAt F i‖^2 = energy U F := by
  rw [points,sum_sigma]
  rfl

theorem points_corr (U : ℝ) (F G : Family) :
    ∑ i ∈ points U, valAt F i*conj (valAt G i) = corr U F G := by
  rw [points,sum_sigma]
  rfl

theorem energy_nn (U : ℝ) (F : Family) : 0 ≤ energy U F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sieve (hU : 0 ≤ U) (hV : 1 ≤ V) (hs : ∀ n ∈ S, (n:ℝ) ≤ V) (f : ℕ → ℂ) :
    energy U (poly S f) ≤ (28*V+4*U^2)*mass S f := by
  let v : ↥(Sieve.band U) → ℕ := Subtype.val
  have : ∀ i, NeZero (v i) := fun i => ⟨(band_pos i.property).ne'⟩
  have hc : PrimeVariance.Farey.CommonBound v (U^2) := by
    intro i j
    refine ⟨v i * v j, Nat.mul_pos (band_pos i.property) (band_pos j.property),?_,
      dvd_mul_right _ _,dvd_mul_left _ _⟩
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (Sieve.mem_band.mp i.property).1.2 (Sieve.mem_band.mp j.property).1.2 (by positivity) hU
  let T := S.image (Nat.cast : ℕ → ℤ)
  have ht : ∀ m ∈ T, 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+V := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    simp only [Int.cast_zero,Int.cast_natCast,zero_add]
    exact ⟨by positivity,hs _ hn⟩
  have h := PrimeVariance.LargeSieve.sieve v Subtype.val_injective hc (by positivity) hV T 0 ht
    (fun m => f m.toNat)
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) S := Nat.cast_injective.injOn
  simp only [T,sum_image hi,Fintype.sum_sigma,PrimeVariance.LargeSieve.kernel,
    Int.cast_natCast,Int.toNat_natCast] at h
  refine le_trans ?_ h
  rw [energy,← sum_coe_sort (Sieve.band U) (fun q => ∑ χ ∈ prim q, ‖poly S f q χ‖^2)]
  exact le_of_eq (sum_congr rfl fun q _ =>
    (sum_coe_sort (prim (v q)) (fun χ => ‖poly S f (v q) χ‖^2)).symm)

theorem sieve_short (hU : 1 ≤ U) (hs : ∀ n ∈ S, (n:ℝ) ≤ U^2) (f : ℕ → ℂ) :
    energy U (poly S f) ≤ 32*U^2*mass S f := by
  exact (sieve (by linarith : 0 ≤ U) (one_le_pow₀ hU) hs f).trans_eq (by ring)


end Mix

end
end EHWindow
