module

public import Windows.NormalWeight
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

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # Exact change to the critical logarithmic scale -/

theorem wt_change (hL : 0 < L) (a b w : ℝ) (hu : u ≤ v) :
    (∫ x in atZ b L u..atZ b L v, wt a b L w x) =
      (↑((1-b)*width L):ℂ) * (∫ r in u..v, normalTerm a w r) +
        ∫ r in u..v, (r:ℂ)*normalTerm a w r := by
  let G := fun r : ℝ => (↑((1-b)*width L):ℂ) * normalTerm a w r +
    (r:ℂ)*normalTerm a w r
  let x := atZ b L u
  let y := atZ b L v
  have hp (s : ℝ) (hs : s ∈ Set.uIcc x y) : 0 < s := by
    rw [Set.uIcc_of_le (atZ_mono b L hu)] at hs
    exact (atZ_pos ..).trans_le hs.1
  have hd (s : ℝ) (hs : s ∈ Set.uIcc x y) :
      HasDerivAt (z b L) (s⁻¹/width L) s :=
    ((Real.hasDerivAt_log (hp _ hs).ne').sub_const _).div_const _
  have hc : ContinuousOn (fun s : ℝ => s⁻¹/width L) (Set.uIcc x y) :=
    (continuousOn_id.inv₀ (fun s hs => (hp s hs).ne')).div_const _
  have he := intervalIntegral.integral_deriv_smul_comp hd hc
    (show Continuous G by unfold G normalTerm; fun_prop)
  unfold x y at he
  rw [z_atZ hL,z_atZ hL] at he
  have hi (r : ℝ) : Continuous (normalTerm a r) := by unfold normalTerm; fun_prop
  unfold G at he
  rw [intervalIntegral.integral_add
    (f:=fun r => (↑((1-b)*width L):ℂ) * normalTerm a w r)
    (g:=fun r => (r:ℂ)*normalTerm a w r)
    ((continuous_const.mul (hi w)).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.mul (hi w)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at he
  rw [← he]
  refine intervalIntegral.integral_congr fun s hs => ?_
  simp only [Function.comp_apply,Complex.real_smul,wt]
  rw [show (L:ℝ) = width L ^ 2 from (width_sq L).symm]
  unfold z
  rw [← width_sq]
  have hw : (width L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (width_pos hL).ne'
  push_cast
  field_simp
  ring


end Mix

end
end EHWindow
