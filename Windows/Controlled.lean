module

public import Windows.Envelope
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

/-! # Norms on initial segments and tails of the prime set -/

def Controlled (b : ℝ) (L : ℕ) (f : ℕ → ℂ) :=
  ∀ p : ℕ, ∀ u : ℝ, u ≤ |z b L p| →
    ‖f p‖^2 ≤ Real.exp (-u)^2 * envelope b L p

def GoodMass (b : ℝ) (L : ℕ) :=
  ∑ p ∈ core b L, envelope b L p ≤ coefficientCost b * width L

theorem g_controlled (hb : Admissible b) (L : ℕ) (t : ℝ) :
    Controlled b L (gCoeff b L t) :=
  fun p _ hu => coeff_envelope hb L p t hu

theorem Controlled.masked (hf : Controlled b L f) (S : Finset ℕ) :
    Controlled b L (mask S f) := by
  intro p u hu
  rw [mask]
  split
  · exact hf _ _ hu
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact (sq_nonneg _).trans (hf _ _ hu)

theorem Controlled.le (hf : Controlled b L f) (p : ℕ) :
    ‖f p‖^2 ≤ envelope b L p := by simpa using hf p 0 (abs_nonneg _)

theorem Controlled.mass (hf : Controlled b L f) (hb : Admissible b)
    (h : GoodMass b L) (hs : S ⊆ core b L) :
    Sieve.mass S f ≤ coefficientCost b * width L :=
  (sum_le_sum (fun p _ => hf.le p)).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => envelope_nn hb ..)).trans h)

def cutAt (b : ℝ) (L j : ℕ) := (core b L).filter fun p : ℕ => z b L p ≤ j
def capAt (b : ℝ) (L j : ℕ) := min (hi b L) (atZ b L j)

theorem capAt_one (hb : Admissible b) (L j : ℕ) : 1 ≤ capAt b L j := by
  apply le_min (hi_one hb L)
  rw [atZ,Real.one_le_exp_iff]
  have hw := width_nn L
  have hh : 0 ≤ 1-b := by linarith [hb.2]
  positivity

theorem capAt_le (b : ℝ) (L j : ℕ) : capAt b L j ≤ hi b L := min_le_left ..

theorem cutAt_core (b : ℝ) (L j : ℕ) : cutAt b L j ⊆ core b L := filter_subset ..

theorem cutAt_mono (b : ℝ) (L j : ℕ) : cutAt b L j ⊆ cutAt b L (j+1) :=
  fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans
    (by exact_mod_cast Nat.le_succ j)⟩

theorem cutAt_last (hL : 0 < L) (b : ℝ) : cutAt b L L = core b L := by
  refine filter_true_of_mem fun p hp => ?_
  have h := (mem_core.mp hp).2
  exact (le_abs_self _).trans (z_bound hL (Set.Ioc_subset_Icc_self h))

theorem cutAt_primes (hL : 0 < L) (b : ℝ) (j : ℕ) :
    cutAt b L j ⊆ primeSet ⌊capAt b L j⌋₊ := by
  intro p hp
  obtain ⟨h,hz⟩ := mem_filter.mp hp
  obtain ⟨hp',_,hu⟩ := mem_core.mp h
  refine mem_primeSet.mpr ⟨hp',Nat.le_floor (le_min hu ?_)⟩
  have he := atZ_mono b L hz
  rw [atZ_z hL _ (Nat.cast_pos.mpr hp'.pos)] at he
  exact he

theorem capAt_log (hL : 0 < L) (b : ℝ) (j : ℕ) :
    Real.log (2+capAt b L j / Q b L) ≤ (j+3)*width L := by
  have hq := Q_pos b L
  have hc : 0 < capAt b L j := lt_min (hi_pos ..) (atZ_pos ..)
  have he : capAt b L j / Q b L ≤ Real.exp (width L*j+gap L) := by
    refine (div_le_div_of_nonneg_right (min_le_right ..) hq.le).trans_eq ?_
    rw [atZ,Q,R,exp_scale,← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  have hw := one_le_width hL
  have hg : 0 ≤ gap L := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx : 1 ≤ Real.exp (width L*j+gap L) :=
    Real.one_le_exp_iff.mpr (by have := width_nn L; positivity)
  have ht := Real.log_le_log (by positivity : 0 < 2+capAt b L j / Q b L)
    (show 2+capAt b L j / Q b L ≤ 3*Real.exp (width L*j+gap L) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at ht
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),gap_le_width hL]


end Mix

end
end EHWindow
