module

public import Windows.Abel
public import Windows.CentreTest
public import Windows.SharpBridge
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


/-! # Proposition 4.1

The common proof uses a sharp level θ with the upper limit on the moduli
at most (X^(1+2d/3))^θ. This gives a positive margin for the low range. -/

theorem forward_range (hb : Admissible b) {V : ℕ → ℝ} (h : ForwardRange b θ V) :
    Weighted b V :=
  (weighted_iff_discrete hb h.small).mpr (forward_discrete hb h)

theorem weighted_Q (hb : Admissible b) (h : EH) : Weighted b (Q b) := by
  refine forward_range hb (θ:=1-b) ⟨by linarith [hb.2],h b hb.1 (by linarith [hb.2]),
    Eventually.of_forall (fun L => (Q_pos b L).le),Eventually.of_forall (fun _ => le_rfl),
    Eventually.of_forall (fun L => ?_)⟩
  exact (Q_le_R b L).trans (Real.rpow_le_rpow (X_pos _).le (X_le_bulk hb _)
    (by linarith [hb.2]))

theorem weighted_low (hb : Admissible b) : Weighted b (low b) := by
  have hd := hb.d_pos
  let θ := (1/2 + d b/4)/(1 + 2*d b/3)
  have hp : 0 < θ := by unfold θ; positivity
  have hu : θ < 1/2 := by
    unfold θ
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine forward_range hb ⟨hp,point_below_half hu,
    Eventually.of_forall (fun L => (low_pos b L).le),low_le_Q hb,
    Eventually.of_forall (fun L => ?_)⟩
  rw [low,bulk,← Real.rpow_mul (X_pos _).le]
  unfold θ
  rw [mul_div_cancel₀ _ (by positivity)]

theorem proposition_4_1 (hb : Admissible b) :
    (EH → Weighted b (Q b)) ∧ Weighted b (low b) :=
  ⟨weighted_Q hb,weighted_low hb⟩

theorem pair_necessary (hb : Admissible b) (h : EH) :
    pairTest b (fun L => moduli (Q b L)) :=
  (weighted_iff_pair hb).mp (weighted_Q hb h)

theorem low_primitive (hb : Admissible b) :
    primitiveTest b (fun L => moduli (low b L)) :=
  (weighted_iff_primitive hb (low_le_Q hb)).mp (weighted_low hb)

end
end EHWindow
