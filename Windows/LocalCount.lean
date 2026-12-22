module

public import Windows.Spectral
import Zeta23.ThmE.LocalCountChi
import Zeta23.RvM.LocalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Local zero counts, including the trivial character modulo one

The available count is for half-open intervals. Enlarging on the left by
a full unit ensures that both endpoints of our closed window are covered. -/

variable {q : ℕ} [NeZero q] {χ : DC q} {b t u v : ℝ}

def band (χ : DC q) (u v : ℝ) : Set ℂ :=
  {ρ | NontrivialZero χ ρ ∧ u < ρ.im ∧ ρ.im ≤ v}

theorem finite_band (hχ : χ.IsPrimitive) (u v : ℝ) : (band χ u v).Finite := by
  rcases eq_or_lt_of_le (show 1 ≤ q from NeZero.one_le) with hq|hq
  · subst q
    simpa only [band,NontrivialZero,dirL_eq,DirichletCharacter.LFunction_modOne_eq,
      Zeta23.IsNontrivialZero, Set.ofPred_and] using Zeta23.zetaSeam.finite_window u v
  · simpa only [band,NontrivialZero,dirL_eq,Zeta23.ThmE.IsNontrivialZeroL,Set.ofPred_and]
      using (Zeta23.ThmE.LSeam_of hq hχ).finite_window u v

theorem finite_window (hχ : χ.IsPrimitive) (b t : ℝ) : (window b t χ).Finite := by
  refine (finite_band hχ (t-T b-1) (t+T b)).subset ?_
  rintro ρ ⟨hz,hu⟩
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  exact ⟨hz,by linarith,by linarith⟩

/-- An absolute constant for all primitive characters, including conductor one. -/
theorem unit_band_count :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DC q), χ.IsPrimitive → ∀ u : ℝ,
      ((∑ᶠ ρ ∈ band χ u (u+1), mult χ ρ : ℕ) : ℝ) ≤ C * Real.log (q * (|u|+3)) := by
  obtain ⟨A,hA,h⟩ := Zeta23.ThmE.localCountChi_uniform_proof
  obtain ⟨B,hB,h'⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨max A B, hA.trans (le_max_left ..),?_⟩
  intro q _ χ hχ u
  have hud : 1 ≤ |u|+3 := by linarith [abs_nonneg u]
  rcases eq_or_lt_of_le (show 1 ≤ q from NeZero.one_le) with hq|hq
  · subst q
    simp only [band,NontrivialZero,dirL_eq,DirichletCharacter.LFunction_modOne_eq,
      mult,Nat.cast_one,one_mul]
    exact (h' u).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg hud))
  · have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
    simp only [band,NontrivialZero,dirL_eq,mult]
    exact (h q χ hq hχ u).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq' hud)))

omit [NeZero q] in
/-- Subdivide a finite selection without deduplicating the multiplicities. -/
theorem count_by_units {u C : ℝ} (n : ℕ)
    (hu : ∀ i : ℕ, i < n → ∀ S : Finset ℂ, (S : Set ℂ) ⊆ band χ (u+i) (u+i+1) →
      (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤ C)
    (S : Finset ℂ) (hs : (S : Set ℂ) ⊆ band χ u (u+n)) :
    (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤ n*C := by
  induction n generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ρ hρ
      have ⟨_,h₁,h₂⟩ := hs hρ
      simp only [Nat.cast_zero,add_zero] at h₂
      linarith
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not S (fun ρ => ρ.im ≤ u+n),Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (fun i hi => hu i (by omega)) _ ?_) (hu n (by omega) _ ?_)
    · intro ρ hρ
      obtain ⟨ha,hb⟩ := mem_filter.mp hρ
      exact ⟨(hs ha).1,(hs ha).2.1,hb⟩
    · intro ρ hρ
      obtain ⟨ha,hb⟩ := mem_filter.mp hρ
      have hv := (hs ha).2.2
      rw [Nat.cast_succ,← add_assoc] at hv
      exact ⟨(hs ha).1,not_le.mp hb,hv⟩

theorem count_selected :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DC q), χ.IsPrimitive →
    ∀ (u : ℝ) (n : ℕ) (S : Finset ℂ), (S : Set ℂ) ⊆ band χ u (u+n) →
      (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤ n*(C * Real.log (q * (|u|+n+3))) := by
  obtain ⟨C,hC,h⟩ := unit_band_count
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ u n S hs
  refine count_by_units n ?_ S hs
  intro i hi s hsub
  have hu := h χ hχ (u+i)
  have hf := finite_band hχ (u+i) (u+i+1)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf,Nat.cast_sum] at hu
  have hsub' : s ⊆ hf.toFinset := fun x hx => hf.mem_toFinset.mpr (hsub hx)
  refine (sum_le_sum_of_subset_of_nonneg hsub' (fun ρ _ _ => Nat.cast_nonneg (mult χ ρ))).trans
    (hu.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by linarith)))
  · have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    positivity
  · refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
    have h' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    simpa using (abs_add_le u (i:ℝ)).trans (add_le_add_right
      (show |(i:ℝ)| ≤ n by simpa using h') _)

end
end EHWindow
