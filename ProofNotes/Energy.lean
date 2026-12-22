module

public import ProofNotes.Powers
public import Windows.CentreTest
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

/-! # Transferring the diagonal

The transfer only assumes the saving on the original diagonal. For this
step we do not need a pointwise estimate for either sum over zeros. -/

def energy (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  ∑ χ ∈ prim q, ‖cut H b L t χ‖ ^ 2

theorem energy_nn (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    0 ≤ energy H b L t q := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_change [NeZero q] {e : ℝ}
    (h : ∀ χ ∈ prim q, ‖Z b L t χ - cut H b L t χ‖ ≤ e) :
    energy H b L t q / φ q ≤ 4 * (V2 b L t q / φ q + e^2) := by
  rw [div_le_iff₀ φ_pos,mul_assoc,add_mul,div_mul_cancel₀ _ (ne_of_gt φ_pos)]
  have he (χ) (hχ : χ ∈ prim q) :
      ‖cut H b L t χ‖^2 ≤ 4*(‖Z b L t χ‖^2 + e^2) := by
    have hh := (abs_norm_sub_norm_le (Z b L t χ) (cut H b L t χ)).trans (h χ hχ)
    have hl := (abs_le.mp hh).1
    nlinarith [norm_nonneg (cut H b L t χ),sq_nonneg (‖Z b L t χ‖-e)]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,V2,mul_comm (e^2)]
  have hp : ((prim q).card:ℝ) ≤ φ q := Nat.cast_le.mpr card_prim_le
  gcongr

def Diagonal (b : ℝ) (S : ℕ → Finset ℕ) :=
  Saves X (fun L t => ∑ q ∈ S L, V2 b L t q / φ q)

variable {S : ℕ → Finset ℕ}

theorem Stable.energy_saves (h : Stable b H) (hb : Admissible b)
    (hs : ∀ L, S L ⊆ moduli (Q b L)) (hd : Diagonal b S) :
    Saves X (fun L t => ∑ q ∈ S L, energy H b L t q / φ q) := by
  obtain ⟨C,hC,h⟩ := h
  have hx := Eventually.of_forall (fun L => (X_pos L).le) (f:=atTop)
  unfold Diagonal at hd
  apply ((hd.add ((save_range hb).poly 4) hx).poly 1).mono
  intro B _
  filter_upwards [h,height_room B,eventually_real C,eventually_real 4,
    eventually_gt_atTop 0] with L hc hB hL h4 hl t ht
  have he : C*L*budget b L ≤ (L:ℝ)^2 := by
    have hp : 0 ≤ C := by linarith
    refine (mul_le_of_le_one_right (by positivity) (budget_le_one hb L)).trans ?_
    rw [sq]
    gcongr
  rw [Real.rpow_one, show (L:ℝ)^(4:ℝ)=(L:ℝ)^4 by norm_cast]
  calc
    _ ≤ ∑ q ∈ S L, 4*(V2 b L t q / φ q + ((L:ℝ)^2)^2) := by
      refine sum_le_sum fun q hq => ?_
      have hq' := hs L hq
      have := moduli_nz hq'
      exact energy_change fun χ hχ =>
        (hc (mem_moduli.mp hq').2 χ hχ _ ((grid_bound hl ht).trans hB)).trans he
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← pow_mul,
        show 2*2=4 by rfl,mul_comm (4:ℝ)]
      have hc' := moduli_size (Q_pos b L).le (hs L)
      have hd' : 0 ≤ ∑ q ∈ S L, V2 b L t q / φ q :=
        sum_nonneg fun _ _ => div_nonneg (V2_nn ..) (φ_nn _)
      have hQ := Q_pos b L
      gcongr

end
end EHWindow.Short
