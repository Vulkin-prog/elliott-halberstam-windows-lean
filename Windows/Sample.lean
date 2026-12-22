module

public import Windows.Remote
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


open Complex (I)

def variation (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :=
  max ‖sample b L t n‖ ((n:ℝ)*‖sample b L t n - sample b L t (n+1)‖)

theorem variation_nn (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :
    0 ≤ variation b L t n := (norm_nonneg _).trans (le_max_left ..)

def modulated (b : ℝ) (L : ℕ) (σ t v : ℝ) :=
  Complex.exp (-line σ t * v) * profile b L σ v

theorem mod_sample (b : ℝ) (L : ℕ) (σ t : ℝ) (hn : 0 < n) :
    modulated b L σ t (argX L n) = sample b L t n := by
  rw [modulated,profile,argX_exp _ hn,← mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
  unfold sample Wt argX line
  push_cast
  ring_nf

theorem exp_mod (σ t v : ℝ) :
    ‖Complex.exp (-line σ t * v)‖ = Real.exp (-σ*v) := by
  simp [Complex.norm_exp]

theorem mod_d (hb : Admissible b) (hL : 0 < L) (hσ : Axis σ) (t v : ℝ) :
    HasDerivAt (modulated b L σ t)
      (Complex.exp (-line σ t * v) * (-line σ t * profile b L σ v +
        deriv (profile b L σ) v)) v := by
  have ho : HasDerivAt Complex.ofReal (1:ℂ) v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have he := (ho.const_mul (-line σ t)).cexp
  exact (he.mul (profile_differentiable hb hL hσ v).hasDerivAt).congr_deriv (by ring)

theorem norm_line_le (hσ : Axis σ) (t : ℝ) : ‖line σ t‖ ≤ 1+|t| := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ.mem.1,
    Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact add_le_add hσ.mem.2 le_rfl

theorem variation_le (hb : Admissible b) (hL : 0 < L) (hσ : Axis σ) (t : ℝ) (hn : 0 < n)
    {H : ℝ} (h : ∀ v ∈ Set.Icc (argX L n) (argX L (n+1)), ProfileBound b L σ H v) :
    variation b L t n ≤ Real.exp (-σ * argX L n) * ((2+|t|)*H) := by
  obtain ⟨hl,hu⟩ := argX_step L hn
  have hm := (h _ (Set.left_mem_Icc.mpr hl)).1
  have hp := (norm_nonneg _).trans hm
  apply max_le
  · rw [← mod_sample _ _ σ _ hn,modulated,norm_mul,exp_mod]
    exact mul_le_mul_of_nonneg_left (hm.trans
      (le_mul_of_one_le_left hp (by linarith [abs_nonneg t]))) (Real.exp_pos _).le
  · let K := Real.exp (-σ*argX L n) * ((2+|t|)*H)
    have hK : 0 ≤ K := by unfold K; positivity
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a:=argX L n)
      (b:=argX L (n+1)) (C:=K)
      (fun x _ => (mod_d hb hL hσ t x).hasDerivWithinAt)
    have hk : ∀ x ∈ Set.Ico (argX L n) (argX L (n+1)),
        ‖Complex.exp (-line σ t * x) * (-line σ t * profile b L σ x +
          deriv (profile b L σ) x)‖ ≤ K := by
      intro x hx
      obtain ⟨h0,h1⟩ := h x ⟨hx.1,hx.2.le⟩
      rw [norm_mul,exp_mod]
      apply mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hσ.mem.1))) _ (norm_nonneg _) (by positivity)
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_neg]
      exact (add_le_add (mul_le_mul (norm_line_le hσ t) h0 (norm_nonneg _) (by positivity))
        h1).trans_eq (by ring)
    have he := (hh hk _ (Set.right_mem_Icc.mpr hl)).trans (mul_le_mul_of_nonneg_left hu hK)
    rw [mod_sample _ _ _ _ (by omega : 0 < n+1),mod_sample _ _ _ _ hn,norm_sub_rev] at he
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by
      unfold K
      field_simp)

theorem variation_zero (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ (t : ℝ) (n : ℕ), 0 < n →
      variation b L t n ≤ X L^b * ((2+|t|)*L) := by
  filter_upwards [profile_bound hb axis_zero,eventually_gt_atTop 0] with L h hL t n hn
  apply (variation_le hb hL axis_zero t hn (fun v _ => h v)).trans_eq
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,amp,ite_true]
  ring

theorem variation_one_bound (hb : Admissible b) (hL : 0 < L) (t : ℝ) (hn : 0 < n)
    {H : ℝ} (h : ∀ v ∈ Set.Icc (argX L n) (argX L (n+1)), ProfileBound b L 1 H v) :
    (n:ℝ)*variation b L t n ≤ X L * ((2+|t|)*H) := by
  apply (mul_le_mul_of_nonneg_left (variation_le hb hL axis_one t hn h)
    (Nat.cast_nonneg n)).trans_eq
  rw [neg_mul,one_mul,Real.exp_neg,argX_exp L hn,inv_div,← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]

theorem variation_one (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ (t : ℝ) (n : ℕ), 0 < n →
      (n:ℝ)*variation b L t n ≤ X L * ((2+|t|)*L) := by
  filter_upwards [profile_bound hb axis_one,eventually_gt_atTop 0] with L h hL t n hn
  exact variation_one_bound hb hL t hn (fun v _ => by simpa [amp] using h v)

def bulk (b : ℝ) (L : ℕ) := X L ^ (1+2*d b/3)

theorem log_bulk (b : ℝ) (L : ℕ) : Real.log (bulk b L) = (1+2*d b/3)*L := by
  rw [bulk,Real.log_rpow (X_pos _),log_X]

theorem X_le_bulk (hb : Admissible b) (L : ℕ) : X L ≤ bulk b L :=
  Real.self_le_rpow_of_one_le (X_one _) (by linarith [hb.d_pos])

theorem variation_small (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (t : ℝ) (n : ℕ), 0 < n → (n:ℝ) ≤ bulk b L →
      (n:ℝ)*variation b L t n ≤ X L * ((2+|t|)*(L:ℝ)^(-A)) := by
  have hd := hb.d_pos
  filter_upwards [remote_bound hb (by positivity : 0 < d b/4) A,
    eventually_real (12/d b),eventually_gt_atTop 0] with L h hL hp t n hn h₀
  refine variation_one_bound hb hp t hn (fun v hv => h v ?_)
  have he := Real.log_le_log (by positivity) h₀
  rw [log_bulk] at he
  rw [div_le_iff₀ hd] at hL
  have hs := (argX_step L hn).2
  rw [argX_eq L hn] at hs
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold distant
  linarith [hv.2,one_div_le_one_div_of_le zero_lt_one h1,neg_le_abs (v-L*d b)]

theorem grid_factor (B : ℝ) (hB : 0 < B) :
    ∀ᶠ L in atTop, ∀ t ∈ Grid L B, 2+|t| ≤ (L:ℝ)^(B+1) := by
  filter_upwards [eventually_real 3,eventually_gt_atTop 0] with L hl hp t ht
  rw [Real.rpow_add_one (by positivity)]
  have he := Real.one_le_rpow (by linarith : 1 ≤ (L:ℝ)) hB.le
  nlinarith [grid_bound hp ht]

end
end EHWindow
