module

public import Windows.Forward
public import Windows.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


/-! # The pair criterion

No cancellation estimate for the signed pair sum is assumed in the
equivalence. In the converse the sharp estimate is maximal in the
individual end points, with the strict restriction on the level. -/

def MaxEH := ∀ δ : ℝ, 0 < δ → δ < 1 → MaxLevel (1-δ)

theorem MaxEH.point (h : MaxEH) : EH :=
  fun δ hδ hδ' => max_implies_point (h δ hδ hδ')

theorem near_levels (hθ : θ < 1) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), Admissible b ∧ θ < level b := by
  have ha : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  filter_upwards [ha,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono
    nhdsWithin_le_nhds,(tendsto_level.eventually (eventually_gt_nhds hθ)).filter_mono
      nhdsWithin_le_nhds] with b hp hl h using ⟨⟨hp,hl⟩,h⟩

theorem maximal_of_often {P : ℝ → Prop}
    (h : ∀ b, Admissible b → P b → ∀ θ, θ < level b → MaxLevel θ)
    (hp : ∃ᶠ b in 𝓝[>] (0:ℝ), P b) : MaxEH := by
  intro δ hδ _
  obtain ⟨b,hb,ha,hl⟩ := (hp.and_eventually (near_levels (show 1-δ<1 by linarith))).exists
  exact h b ha hb _ hl

theorem maximal_of_sequence {P : ℝ → Prop} {β : ℕ → ℝ}
    (h : ∀ b, Admissible b → P b → ∀ θ, θ < level b → MaxLevel θ)
    (ht : Tendsto β atTop (𝓝 0)) (hp : ∃ᶠ n in atTop, Admissible (β n) ∧ P (β n)) :
    MaxEH := by
  intro δ hδ _
  have hh := (tendsto_level.comp ht).eventually
    (eventually_gt_nhds (show 1-δ<1 by linarith))
  obtain ⟨n,⟨ha,hb⟩,hl⟩ := (hp.and_eventually hh).exists
  exact h _ ha hb _ hl

def PairCondition (b : ℝ) := pairTest b (fun L => moduli (Q b L))

theorem pair_sufficient (hb : Admissible b) (h : PairCondition b) :
    ∀ θ, θ < level b → MaxLevel θ :=
  fun _ ht => proposition_5_1 hb ((weighted_iff_pair hb).mpr h) ht

theorem pairs_maximal (h : ∀ b, Admissible b → PairCondition b) : MaxEH :=
  maximal_of_often (P:=PairCondition) (fun _ => pair_sufficient)
    (((near_levels (by norm_num : (0:ℝ)<1)).mono fun b hb => h b hb.1).frequently)

/-- Theorem 1.1 at all window parameters. -/
theorem theorem_1_1 : EH ↔ ∀ b, Admissible b → PairCondition b :=
  ⟨fun h _ hb => pair_necessary hb h,fun h => (pairs_maximal h).point⟩

theorem pairs_sequence {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0))
    (ha : ∀ n, Admissible (β n)) :
    EH ↔ ∀ n, PairCondition (β n) := by
  refine ⟨fun h n => pair_necessary (ha n) h,fun h => ?_⟩
  exact (maximal_of_sequence (P:=PairCondition) (fun _ => pair_sufficient) ht
    (Eventually.of_forall (fun n => ⟨ha n,h n⟩)).frequently).point

theorem pairs_often : EH ↔ ∃ᶠ b in 𝓝[>] (0:ℝ), PairCondition b := by
  refine ⟨fun h => ?_,fun h => (maximal_of_often
    (P:=PairCondition) (fun _ => pair_sufficient) h).point⟩
  exact ((near_levels (by norm_num : (0:ℝ)<1)).mono fun _ hb => pair_necessary hb.1 h).frequently

theorem maximal_iff : MaxEH ↔ EH :=
  ⟨MaxEH.point,fun h => pairs_maximal (theorem_1_1.mp h)⟩

end
end EHWindow
