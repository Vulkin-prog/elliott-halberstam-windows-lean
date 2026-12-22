module

public import ProofNotes.SharpCost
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
variable {b t H U u σ : ℝ} {L : ℕ} {z : ℂ}

/-- Test the actual summand uniformly on a deleted part of a window. The
    lower edge is open because ordinates at the new endpoints are retained. -/
def CostBound (P : ℝ → Prop) (b H U : ℝ) (L : ℕ) (t M : ℝ) : Prop :=
  ∀ ρ : ℂ, P ρ.re → H < |ρ.im-t| → |ρ.im-t| ≤ U →
    ‖kernel b L t ρ‖ ≤ budget b L * M

def inStrip (x : ℝ) : Prop := 0 < x ∧ x < 1

def inMiddle (x : ℝ) : Prop := x = 1/2

theorem cost_bound_iff {P : ℝ → Prop} {M : ℝ} :
    CostBound P b H U L t M ↔
      ∀ z : ℂ, P z.re → H < |z.im| → |z.im| ≤ U → rate b z ^ L ≤ M := by
  constructor
  · intro hm z hp h₀ h₁
    have hh := hm (z+t*I) (by simpa) (by simpa) (by simpa)
    rw [shifted,mul_le_mul_iff_right₀ (budget_pos _ _)] at hh
    exact hh
  · intro hm ρ hp h₀ h₁
    have hh := hm (ρ-t*I) (by simpa) (by simpa) (by simpa)
    have he := shifted b L t (ρ-t*I)
    rw [sub_add_cancel] at he
    rw [he,mul_le_mul_iff_right₀ (budget_pos _ _)]
    exact hh

private theorem close_bound {P : ℝ → Prop} {M a : ℝ} (hb : Admissible b)
    (hH : 0 ≤ H) (hU : H < U) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, P (σ-a*δ))
    (hm : CostBound P b H U L t M) : rate b (point σ H)^L ≤ M := by
  let f : ℝ → ℂ := fun δ => point (σ-a*δ) (H+δ)
  have hc : ContinuousAt f 0 := by unfold f point; fun_prop
  have hc' : ContinuousAt (rate b) (f 0) := by
    simpa [f] using rate_cont (z := point σ H) hb (by simpa) (by simpa)
  have ht : Tendsto (fun δ => rate b (f δ)^L) (𝓝[>] 0) (𝓝 (rate b (point σ H)^L)) := by
    have ha := ((hc'.comp hc).pow L).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    change Tendsto (fun δ => rate b (f δ)^L) (𝓝[>] 0) (𝓝 (rate b (f 0)^L)) at ha
    simpa [f] using ha
  apply le_of_tendsto ht
  have hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, H + δ < U :=
    (show ContinuousWithinAt (fun δ : ℝ => H+δ) (Set.Ioi 0) 0 by fun_prop).tendsto.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [hp,hi,self_mem_nhdsWithin] with δ hd hu hz
  change 0 < δ at hz
  refine cost_bound_iff.mp hm (f δ) ?_ ?_ ?_
  · simpa [f]
  · simpa [f,abs_of_pos (add_pos_of_nonneg_of_pos hH hz)]
  · simpa [f,abs_of_pos (add_pos_of_nonneg_of_pos hH hz)] using hu.le

/-- Least multiplier for all points of the open strip. The value comes
    from a limit at a point excluded by *both* open inequalities. -/
theorem strip_cost_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) {M : ℝ} :
    CostBound inStrip b H U L t M ↔ rate b (point 1 H)^L ≤ M := by
  constructor
  · apply close_bound (a:=1) hb hH hU zero_le_one le_rfl
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [hp,self_mem_nhdsWithin] with δ hi hz
    change 0 < δ at hz
    exact ⟨by linarith, by linarith⟩
  · intro hm
    rw [cost_bound_iff]
    intro z hz h₀ _
    exact le_trans (pow_le_pow_left₀ (rate_pos hb hz.1.le hz.2.le).le
      (right_worst hb hH hz.1.le hz.2.le h₀.le) L) hm

/-- Least multiplier on the critical line, with either end of the new window retained. -/
theorem middle_cost_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) {M : ℝ} :
    CostBound inMiddle b H U L t M ↔ rate b (point (1/2) H)^L ≤ M := by
  constructor
  · apply close_bound (a:=0) hb hH hU (by norm_num) (by norm_num)
    simp [inMiddle]
  · intro hm
    rw [cost_bound_iff]
    intro z hz h₀ _
    change z.re = 1/2 at hz
    exact le_trans (pow_le_pow_left₀
      (rate_pos hb (by rw [hz]; norm_num) (by rw [hz]; norm_num)).le
      (middle_worst hb hH hz h₀.le) L) hm

end
end EHWindow.Short
