module

public import Windows.ProgressionSum
public import Windows.Lift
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
open DirichletCharacter
variable {b t : ℝ} {q n L r : ℕ} {χ : DC q}


/-! # Trivial bound and pointwise control in the primitive conductor -/

theorem φ_sum_poly (hL : (2:ℝ) ≤ L) {S : Finset ℕ} (hS : S ⊆ moduli (X L)) :
    ∑ q ∈ S, 1 / φ q ≤ (L:ℝ)^4 := by
  have hh := φ_τ_moment (X_one L) hS 0
  simp only [pow_zero,zero_add,pow_one,log_X] at hh
  exact hh.trans ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+(L:ℝ))
    (show 1+(L:ℝ) ≤ (L:ℝ)^2 by nlinarith) 2).trans_eq (by ring))

theorem φ_ratio_sum [NeZero q] : (q:ℝ)/φ q ≤ ∑ r ∈ q.divisors, 1/φ r := by
  have he : (q:ℝ) = ∑ r ∈ q.divisors, φ (q/r) := by
    have h := Nat.sum_divisorsAntidiagonal' (n:=q) (fun r _ => r.totient)
    have h' := Nat.sum_divisorsAntidiagonal (n:=q) (fun r _ => r.totient)
    have hm : q = ∑ r ∈ q.divisors, (q/r).totient := by
      rw [← h, h',Nat.sum_totient]
    unfold φ
    exact_mod_cast hm
  conv_lhs => lhs; rw [he]
  rw [sum_div]
  refine sum_le_sum fun r hr => ?_
  have hp : NeZero r := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
  rw [div_le_div_iff₀ φ_pos φ_pos,one_mul]
  exact (φ_mul_le (q/r) r).trans_eq (congrArg φ (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)))

theorem φ_ratio_poly [NeZero q] (hL : (2:ℝ) ≤ L) (hq : (q:ℝ) ≤ X L) :
    (q:ℝ)/φ q ≤ (L:ℝ)^4 :=
  φ_ratio_sum.trans (φ_sum_poly hL fun _ =>
    divisor_mem_moduli (mem_moduli.mpr ⟨NeZero.pos q,hq⟩))

theorem pole_bound (hb : Admissible b) (L : ℕ) (t : ℝ) : ‖pole b L t‖ ≤ X L := by
  have hf := F_core hb L (s:=1-t*Complex.I) (by simp) (by simp)
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,sub_self,Real.rpow_zero] at hf
  rw [pole,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (X_pos _)]
  exact mul_le_of_le_one_right (X_pos _).le hf

def Wsum (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ n ∈ cut L, (mark a n:ℂ)*primeTerm b L t n

theorem Wsum_close (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {q : ℕ}, ∀ a : UnitClass q,
      ‖D b L t a - (Wsum b L t a - pole b L t / φ q)‖ ≤ 1 := by
  filter_upwards [cut_tail hb] with L hL t q a
  rw [D,sub_sub_sub_cancel_right]
  exact hL t _ fun _ => mark_norm ..

theorem trivial_D (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ q ∈ moduli (Q b L),
      (q:ℝ)*Dmax b L t q ≤ X L * (L:ℝ)^5 := by
  filter_upwards [Wsum_close hb,prime_cut_sum hb,eventually_real 3] with L hw h hL t q hq
  have hq' := (mem_moduli.mp hq).2.trans (Q_le_X hb _)
  have := moduli_nz hq
  have hx := X_pos L
  obtain ⟨a,ha⟩ := maxNorm_eq (D (q:=q) b L t)
  have he : (q:ℝ)*‖Wsum b L t a‖ ≤ X L * (L:ℝ)^4 := by
    have hn := h t q hq a
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mark_nn ..)] using hn
  have he' : (q:ℝ)*‖pole b L t / φ q‖ ≤ X L * (L:ℝ)^4 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos φ_pos,← mul_div_assoc,
      mul_comm (q:ℝ),mul_div_assoc]
    exact mul_le_mul (pole_bound hb L t) (φ_ratio_poly (by linarith) hq')
      (div_nonneg (by positivity) (φ_nn _)) hx.le
  rw [Dmax,ha]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
    (add_le_add (hw t a) (norm_sub_le _ _))) (Nat.cast_nonneg q)) ?_
  rw [mul_add,mul_one,mul_add]
  have hl := one_le_pow₀ (show (1:ℝ) ≤ L by linarith) (n:=4)
  have h' := mul_le_mul_of_nonneg_left hL (show 0 ≤ X L*(L:ℝ)^4 by positivity)
  nlinarith [le_mul_of_one_le_right hx.le hl]

theorem trivial_φ (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ q ∈ moduli (Q b L),
      φ q * Dmax b L t q ≤ X L * (L:ℝ)^(5:ℝ) := by
  filter_upwards [trivial_D hb] with L h t q hq
  rw [Real.rpow_ofNat]
  exact (mul_le_mul_of_nonneg_right (φ_le _) (Dmax_nn ..)).trans (h t q hq)

def loss (B : ℝ) := max 5 (max 1 B+1)+1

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

theorem pair_iff_primitive (hb : Admissible b) {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    pairTest b S ↔ primitiveTest b S :=
  (pair_of_bound hb (primitive_bound hb) hs).symm

end
end EHWindow
