module

public import Direct.Explicit
public import Windows.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Transfer and the moment comparison via the contour formula

Repeat the transfer in §§6–7 with the direct proof of Lemma 6.1.
This includes the pointwise primitive bound used for higher moments.
-/

theorem imprimitive_formula (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ q ∈ moduli (Q b L), ∀ a : UnitClass q,
      ‖(φ q : ℂ)*D b L t a + root L*U b L t a‖ ≤ φ q * (X L^b * (L:ℝ)^(max 5 (max 1 B+1)+1)) := by
  filter_upwards [lift_twist hb,lemma_6_1 hb B,absorb_sum 5 (max 1 B+1),eventually_gt_atTop 0]
    with L ht he ha hL t h q hq a
  have := moduli_nz hq
  have hp := X_pos L
  refine transfer hb hL t a (fun r hr χ hχ => ?_)
  have := moduli_nz (divisor_mem hq hr)
  exact (norm_approx (ht t ((mem_moduli.mp hq).2.trans (Q_le_X hb _)) hr χ)
    (he (mem_moduli.mp (divisor_mem hq hr)).2 (mem_prim.mp hχ) t h)).trans
    (scale_sum (by positivity) le_rfl le_rfl ha)

theorem max_transfer (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ q ∈ moduli (Q b L),
      |φ q*Dmax b L t q - root L*Umax b L t q| ≤ φ q * (X L^b * (L:ℝ)^loss B) := by
  filter_upwards [imprimitive_formula hb B] with L he t ht q hq
  have hh (a : UnitClass q) :
      |φ q*‖D b L t a‖ - root L*‖U b L t a‖| ≤ φ q * (X L^b * (L:ℝ)^loss B) := by
    have h := abs_norm_sub_norm_le ((φ q:ℂ)*D b L t a) (-((root L:ℂ)*U b L t a))
    rw [sub_neg_eq_add,norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (φ_nn _),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (root_pos _)] at h
    exact h.trans (he t ht q hq a)
  rw [abs_le]
  constructor
  · obtain ⟨a,ha⟩ := maxNorm_eq (U (q:=q) b L t)
    rw [Umax,ha]
    exact (abs_le.mp (hh a)).1.trans (sub_le_sub
      (mul_le_mul_of_nonneg_left (D_le b L t a) (φ_nn q)) le_rfl)
  · obtain ⟨a,ha⟩ := maxNorm_eq (D (q:=q) b L t)
    rw [Dmax,ha]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (norm_le_maxNorm (U (q:=q) b L t) a) (root_pos L).le) _).trans (abs_le.mp (hh a)).2

theorem primitive_bound (hb : Admissible b) : PrimitiveBound b := by
  intro B _
  let k := max 5 (loss B) + 1
  refine ⟨k,?_⟩
  filter_upwards [trivial_φ hb,max_transfer hb B,absorb_sum 5 (loss B),eventually_gt_atTop 0]
    with L hd ht ha hL t h
  have hx := X_pos L
  have hr := root_pos L
  have hu (q : ℕ) (hq : q ∈ moduli (Q b L)) : Umax b L t q ≤ root L * (L:ℝ)^k := by
    have he := (abs_le.mp (ht t (grid_bound hL h) q hq)).1
    have he' : φ q * (X L^b * (L:ℝ)^loss B) ≤ X L * (L:ℝ)^loss B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (φ_le q)
        (by positivity)).trans (q_budget' hq)) (by positivity)
    apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc,root_mul]
    exact le_trans (by linarith : root L*Umax b L t q ≤ φ q*Dmax b L t q +
      φ q * (X L^b * (L:ℝ)^loss B)) (scale_sum hx.le (hd t q hq) he' ha)
  intro q hq
  have := moduli_nz hq
  refine Pmax_le b L t |>.trans ((sum_le_sum
    (fun r hr => hu r (divisor_mem_moduli hq hr))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,τ,mul_assoc]

theorem lemma_7_1 (hb : Admissible b) {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) {r : ℕ} (hr : 0 < r) :
    primitiveTest b S ↔ completeTest b S r :=
  moments_of_bound hb (primitive_bound hb) hs hr

theorem transfer_close (hb : Admissible b) (hV : ∀ᶠ L in atTop, V L ≤ Q b L) :
    Saves X (fun L t => |Dsum b V L t - root L*∑ q ∈ moduli (V L),
      Umax b L t q / φ q|) := by
  intro A B hB
  filter_upwards [max_transfer hb B,hV,gap_saves b (loss B) A B hB,eventually_gt_atTop 0]
    with L ht hv hs hp t h
  have hx := X_pos L
  rw [Dsum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (moduli_sum_le (Q_pos b L).le (moduli_mono hv) (by positivity) ?_) (hs t h)
  intro q hq
  have := moduli_nz hq
  apply le_of_mul_le_mul_left _ (φ_pos (q:=q))
  have hq' := φ_pos (q:=q)
  rw [show ∀ x : ℝ, φ q*|x| = |φ q*x| by intro x; rw [abs_mul,abs_of_pos hq'],
    mul_sub,mul_left_comm (φ q) (root L),mul_div_cancel₀ _ hq'.ne']
  exact ht t (grid_bound hp h) q (moduli_mono hv hq)

theorem weighted_iff_primitive (hb : Admissible b) (hV : ∀ᶠ L in atTop, V L ≤ Q b L) :
    Weighted b V ↔ primitiveTest b (fun L => moduli (V L)) := by
  have he := (close_saves (fun L => (X_pos L).le) (transfer_close hb hV)).trans root_saves
  refine he.trans ?_
  unfold primitiveTest
  constructor
  · intro h
    apply (h.poly 4).mono
    intro B _
    filter_upwards [hV,eventually_real 2] with L hv hl t _
    refine divisor_transfer (hv.trans (Q_le_X hb _)) hl (Umax_nn b L t) fun q hq => ?_
    have := moduli_nz hq
    exact Pmax_le ..
  · intro h
    apply (h.poly 4).mono
    intro B _
    filter_upwards [hV,eventually_real 2] with L hv hl t _
    exact divisor_transfer (hv.trans (Q_le_X hb _)) hl (Pmax_nn b L t)
      fun q _ => Umax_le ..


end
end EHWindow.Direct
