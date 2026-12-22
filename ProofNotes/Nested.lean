module

public import ProofNotes.Truncation
public import Windows.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # Stability of the zero sum in a nested window

Both ends are included at both widths. The estimate for the edge radius
uses no information on the zeros beyond the strip and the local count. -/

def smaller (H t : ℝ) (χ : DC q) : Set ℂ :=
  {ρ | NontrivialZero χ ρ ∧ |ρ.im-t| ≤ H}

/-- Use exactly the old transform and scaling. Only the half-width changes. -/
def cut (H b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :=
  ∑ᶠ ρ ∈ smaller H t χ, (mult χ ρ:ℂ)*kernel b L t ρ

@[simp] theorem cut_self (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    cut (T b) b L t χ = Z b L t χ := rfl

theorem finite_smaller [NeZero q] (hχ : χ.IsPrimitive) (he : H ≤ T b) (t : ℝ) :
    (smaller H t χ).Finite :=
  (finite_window hχ b t).subset fun _ h => ⟨h.1,h.2.trans he⟩

/-- Only zeros removed by the change of radius are tested. -/
theorem cut_error [NeZero q] (hχ : χ.IsPrimitive) (he : H ≤ T b)
    (hk : ∀ ρ, NontrivialZero χ ρ → H < |ρ.im-t| → ‖kernel b L t ρ‖ ≤ budget b L) :
    ‖Z b L t χ - cut H b L t χ‖ ≤ (count b t χ:ℝ)*budget b L := by
  have hf := finite_window hχ b t
  have hg := finite_smaller hχ he t
  have hs : hg.toFinset ⊆ hf.toFinset := by
    intro ρ hp
    obtain ⟨hz,hu⟩ := hg.mem_toFinset.mp hp
    exact hf.mem_toFinset.mpr ⟨hz,hu.trans he⟩
  rw [Z,cut,count,finsum_mem_eq_finite_toFinset_sum _ hf,finsum_mem_eq_finite_toFinset_sum _ hg,
    finsum_mem_eq_finite_toFinset_sum _ hf,Nat.cast_sum,← sum_sdiff_eq_sub hs,Finset.sum_mul]
  have hb₀ := budget_pos b L
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity))
  intro ρ hρ
  have hz := (hf.mem_toFinset.mp (mem_sdiff.mp hρ).1).1
  have hu : H < |ρ.im-t| :=
    lt_of_not_ge (fun hu => (mem_sdiff.mp hρ).2 (hg.mem_toFinset.mpr ⟨hz,hu⟩))
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hk _ hz hu) (Nat.cast_nonneg _)

/-- Stable at the per-character scale L X^b/√X. -/
def Stable (b H : ℝ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
    ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ X L/2 →
      ‖Z b L t χ - cut H b L t χ‖ ≤ C*L*budget b L

theorem stable_of_kernel (hb : Admissible b) (he : H ≤ T b)
    (hk : ∀ {q : ℕ} [NeZero q] {χ : DC q} (ρ : ℂ), NontrivialZero χ ρ → ∀ t : ℝ,
      H < |ρ.im-t| → ∀ L : ℕ, ‖kernel b L t ρ‖ ≤ budget b L) : Stable b H := by
  obtain ⟨C,hC,h⟩ := count_uniform b
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL
  intro q _ hq χ hχ t ht
  have hp := mem_prim.mp hχ
  refine (cut_error hp he (fun ρ hz hu => hk ρ hz t hu L)).trans ?_
  exact mul_le_mul_of_nonneg_right (hL (hq.trans (Q_le_X hb L)) χ hp t ht) (budget_pos _ _).le

theorem stable_edge (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b) :
    Stable b H :=
  stable_of_kernel hb he fun _ hz _ hw _ => kernel_edge hb hz.2.1.le hz.2.2.le (hu.trans hw.le)

theorem stable_line (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b) :
    Stable b H :=
  stable_of_kernel hb he fun _ hz _ hw _ => kernel_line hb (on_line hz) (hu.trans hw.le)

end
end EHWindow.Short
