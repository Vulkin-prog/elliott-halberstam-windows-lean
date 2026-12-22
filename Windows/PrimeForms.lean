module

public import Windows.PrimitiveKernel
public import Windows.PrimeOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {P r j ℓ : ℕ} {a U V : ℝ}
variable {q K : ℕ} {S T : Finset ℕ}
variable {A U₀ : Kernel} {f g : ℕ → ℂ} {C : ℝ}

/-! # The sesquilinear asymptotic sieve -/

abbrev Family := ∀ q : ℕ, DC q → ℂ

def corr (Q : ℝ) (F G : Family) :=
  ∑ q ∈ band Q, ∑ χ ∈ prim q, F q χ * conj (G q χ)

def poly (S : Finset ℕ) (f : ℕ → ℂ) : Family :=
  fun _ χ => ∑ m ∈ S, f m * χ m

def diag (Q : ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :=
  ∑ m ∈ S, (count Q m:ℂ)*f m*conj (g m)

def mask (S : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) := if m ∈ S then f m else 0

theorem corr_expansion (Q : ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    corr Q (poly S f) (poly S g) =
      ∑ m ∈ S, ∑ n ∈ S, (exactK Q m n : ℂ)*f m*conj (g n) := by
  simp only [corr,poly,map_sum,map_mul,mul_sum,← orthogonal_band,sum_mul]
  simp_rw [sum_comm (s:=prim _) (t:=S)]
  rw [sum_comm (s:=band Q),sum_comm (s:=S) (t:=S)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=band Q)]
  exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => sum_congr rfl fun χ _ => by ring

theorem mask_sum {A : Type*} [AddCommMonoid A] (hs : S ⊆ T)
    (F : ℕ → ℂ → A) (hz : ∀ n, F n 0 = 0) (f : ℕ → ℂ) :
    (∑ n ∈ T, F n (mask S f n)) = ∑ n ∈ S, F n (f n) := by
  refine (sum_subset hs (f:=fun n => F n (mask S f n))
    (fun n _ hn => by rw [mask,ite_eq_right hn,hz])).symm.trans ?_
  exact sum_congr rfl fun _ hn => by rw [mask,ite_eq_left hn]

theorem mask_len (hs : S ⊆ Icc 1 M) (f : ℕ → ℂ) :
    len M (mask S f) = √(mass S f) :=
  congrArg Real.sqrt (mask_sum hs (fun _ z => ‖z‖^2) (fun _ => by simp) f)

theorem corr_difference (Q : ℝ) (hs : S ⊆ Icc 1 M) (hp : ∀ p ∈ S, Nat.Prime p)
    (f g : ℕ → ℂ) :
    corr Q (poly S f) (poly S g) - diag Q S f g =
      form M (primeK Q) (mask S f) (mask S g) := by
  rw [corr_expansion,diag,← sum_sub_distrib,form,
    mask_sum hs (fun m z => ∑ n ∈ Icc 1 M, (primeK Q m n:ℂ)*z*conj (mask S g n))
      (fun _ => by simp)]
  refine sum_congr rfl fun m hm => ?_
  rw [mask_sum hs (fun n z => (primeK Q m n:ℂ)*f m*conj z) (fun _ => by simp),
    ← exactK_diagonal (hp m hm),← sum_erase_add _ _ hm,add_sub_cancel_right,
    ← sum_erase_add _ (fun n => (primeK Q m n:ℂ)*f m*conj (g n)) hm]
  simp [primeK,off,hp m hm]
  exact sum_congr rfl fun n hn => by
    obtain ⟨he,h⟩ := mem_erase.mp hn
    simp [hp n h,he.symm]

theorem bilinear_als :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1.001:ℝ) →
      ∀ S ⊆ primeSet ⌊V⌋₊, ∀ f g : ℕ → ℂ,
        ‖corr Q (poly S f) (poly S g) - diag Q S f g‖ ≤
          alsCost * Q^2 * Real.log (2+V/Q) / Real.log Q * √(mass S f) * √(mass S g) := by
  filter_upwards [prime_operator] with Q h V hv hu S hs f g
  have hh : S ⊆ Icc 1 (padded Q V) :=
    fun m hm => mem_Icc.mpr
      ⟨(mem_primeSet.mp (hs hm)).1.pos,(mem_primeSet.mp (hs hm)).2.trans
        (Nat.floor_le_of_le ((le_max_right ..).trans (padded_long Q V)))⟩
  rw [corr_difference Q hh (fun _ hm => (mem_primeSet.mp (hs hm)).1)]
  simpa only [mask_len hh] using h V hv hu (mask S f) (mask S g)


end Sieve

end
end EHWindow
