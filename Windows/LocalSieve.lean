module

public import Windows.Packing
public import Windows.Projection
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
variable {p : ℕ} {Z : ℝ}

/-! # A local sieve by multiplication with shifted frequencies -/

def spanCost (D : ℕ) := ztwo * (2*(1+4*Real.log D))

theorem spanCost_nn (hD : 0 < D) : 0 ≤ spanCost D := by
  have he := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
  unfold spanCost
  have h := ztwo_nn
  positivity

theorem packed_upper (hH : ((D*⌊Z⌋₊:ℕ):ℝ)^4 ≤ H) (a : ℕ) (b : ℚ → ℂ) :
    mass (seg a H) (synth (packs D Z) plus (packed b)) ≤
      2*H * (mass (spectrum D) b * harmon (rough D Z)) := by
  have he := (abs_le.mp (gram_bound (packs_sep D Z) packs_den (packed b) a H)).2
  have hs : ((packs D Z).card:ℝ) ≤ ((D*⌊Z⌋₊:ℕ):ℝ)^2 := by exact_mod_cast packs_size D Z
  have hl : ((D*⌊Z⌋₊:ℕ):ℝ)^2 * (packs D Z).card ≤ H :=
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans (by
      rw [← pow_add]; exact hH)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (packed_mass D Z b) (by positivity))
  linarith [mul_le_mul_of_nonneg_right hl (mass_nn (packs D Z) (packed b))]

theorem prime_fraction {a : ℕ} {S : Finset ℕ}
    (hD : 1 < D) (hZ : 1 < Z) (hH : 2*((D*⌊Z⌋₊:ℕ):ℝ)^4 ≤ H)
    (hs : S ⊆ seg a H) (hp : ∀ p ∈ S, Nat.Prime p ∧ Z < p)
    (b : ℚ → ℂ) :
    Real.log Z * mass S (synth (spectrum D) id b) ≤
      4 * spanCost D * mass (seg a H) (synth (spectrum D) id b) := by
  let W := harmon (rough D Z)
  let U := synth (spectrum D) id b
  let V := synth (packs D Z) plus (packed b)
  have hc : 0 ≤ spanCost D := spanCost_nn (by omega)
  have hZ' := Real.log_pos hZ
  have hW : Real.log Z ≤ spanCost D * W := rough_weight hD (by linarith)
  have hW' : 0 < W := pos_of_mul_pos_right (hZ'.trans_le hW) hc
  have hH' : 2*(D:ℝ)^4 ≤ H := by
    refine le_trans ?_ hH
    have hz : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by simpa using hZ.le)
    gcongr
    exact Nat.le_mul_of_pos_right D hz
  have hU : (H:ℝ) * mass (spectrum D) b ≤ 2*mass (seg a H) U := by
    have hl := gram_spectrum b D a H
    unfold U
    linarith [mul_le_mul_of_nonneg_right hH' (mass_nn (spectrum D) b)]
  have he : mass S V = mass S U * W^2 := by
    rw [mass,mass,sum_mul]
    exact sum_congr rfl fun p hp' => by
      rw [show V p = U p * (W:ℂ) from packed_value (hp _ hp').1 (hp _ hp').2 D b,
        norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hv : mass S V ≤ mass (seg a H) V :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hr := packed_upper (show ((D*⌊Z⌋₊:ℕ):ℝ)^4 ≤ H by
    linarith [show 0 ≤ (H:ℝ) by positivity]) a b
  have hm : W * mass S U ≤ 4 * mass (seg a H) U := by
    apply le_of_mul_le_mul_left _ hW'
    have h : mass S U * W^2 ≤ 2*H * (mass (spectrum D) b * W) := he.symm.le.trans (hv.trans hr)
    linarith [mul_le_mul_of_nonneg_right hU hW'.le]
  change Real.log Z * mass S U ≤ 4*spanCost D*mass (seg a H) U
  exact (mul_le_mul_of_nonneg_right hW (mass_nn _ _)).trans (by
    linarith [mul_le_mul_of_nonneg_left hm hc])

theorem prime_project_block (hD : 1 < D) (hZ : 1 < Z)
    (hH : 2*((D*⌊Z⌋₊:ℕ):ℝ)^4 ≤ H) (j : ℕ) {f : ℕ → ℂ}
    (hf : ∀ n ∈ block H j, f n ≠ 0 → Nat.Prime n ∧ Z < n) :
    Real.log Z * mass (block H j) (project D H f) ≤
      4 * spanCost D * mass (block H j) f := by
  let T := block H j
  let g := project D H f
  let S := T.filter (fun n => f n ≠ 0)
  have hs : S ⊆ T := filter_subset ..
  have hpr : ∀ p ∈ S, Nat.Prime p ∧ Z < p :=
    fun p h => hf p (hs h) (mem_filter.mp h).2
  obtain ⟨b,hb⟩ := project_rep D H j f
  have he (A : Finset ℕ) (hA : A ⊆ T) :
      mass A g = mass A (synth (spectrum D) id b) :=
    sum_congr rfl fun n hn => by rw [show g n = _ from hb n (hA hn)]
  have hi : Real.log Z * mass S g ≤ 4*spanCost D * mass T g := by
    rw [he S hs,he T (Subset.refl _)]
    exact prime_fraction hD hZ hH (a:=j*H) hs hpr b
  have hsum : ∑ n ∈ S, f n * conj (g n) = (mass T g : ℂ) := by
    refine (sum_subset hs ?_).trans (project_identity D H j f)
    intro n hn hns
    have hz : f n = 0 := Classical.byContradiction fun h => hns (mem_filter.mpr ⟨hn,h⟩)
    simp [hz]
  have hc : mass T g ^2 ≤ mass T f * mass S g := by
    have h := PrimeVariance.cauchy_sum S f (fun n => conj (g n))
    rw [hsum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    simp only [Complex.norm_conj] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (mass_nn _ _))
  change Real.log Z * mass T g ≤ 4*spanCost D * mass T f
  by_cases hp : 0 < mass T g
  · apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_left hc (Real.log_pos hZ).le,
      mul_le_mul_of_nonneg_left hi (mass_nn T f)]
  rw [le_antisymm (le_of_not_gt hp) (mass_nn _ _),mul_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (spanCost_nn (by omega))) (mass_nn ..)

theorem prime_project (hD : 1 < D) (hZ : 1 < Z)
    (hH : 2*((D*⌊Z⌋₊:ℕ):ℝ)^4 ≤ H) (hm : H ∣ M) {f : ℕ → ℂ}
    (hf : ∀ n ∈ Icc 1 M, f n ≠ 0 → Nat.Prime n ∧ Z < n) :
    Real.log Z * mass (Icc 1 M) (project D H f) ≤
      4 * spanCost D * mass (Icc 1 M) f := by
  rw [mass,mass,sum_blocks hm,sum_blocks hm,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => prime_project_block hD hZ hH j ?_
  intro n hn
  have hu := (Nat.mul_le_mul_right H (Nat.succ_le_of_lt (mem_range.mp hj))).trans
    (Nat.div_mul_le_self _ _)
  exact hf n (mem_Icc.mpr ⟨block_pos hn,(mem_block.mp hn).2.trans hu⟩)

end Sieve

end
end EHWindow
