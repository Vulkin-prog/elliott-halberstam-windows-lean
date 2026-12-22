module

public import Windows.ShortAP
public import Windows.Sample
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


/-! # From pointwise distribution to bounds uniform over a finite cutoff -/

variable {V : ℕ → ℝ}

theorem rpow_balance (x : ℝ) (hL : (0:ℝ) < L) (A k : ℝ) :
    x*(L:ℝ)^(-(A+k)) * (L:ℝ)^k = x*(L:ℝ)^(-A) := by
  rw [mul_assoc,← Real.rpow_add hL,show -(A+k)+k = -A by ring]

theorem rpow_two_terms {a b x : ℝ} (hx : 0 ≤ x) (hL : (2:ℝ) ≤ L)
    (ha : a ≤ x * (L:ℝ)^(-(A+1))) (hb : b ≤ x * (L:ℝ)^(-(A+1))) :
    a + b ≤ x * (L:ℝ)^(-A) := by
  have hp : (0:ℝ) < L := by linarith
  apply (add_le_add ha hb).trans
  rw [← mul_two]
  exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by
    simpa only [Real.rpow_one] using rpow_balance x hp A 1)

theorem power_absorb {a x k : ℝ} (hx : 0 ≤ x) (hL : (0:ℝ) < L)
    (ha : a ≤ x * (L:ℝ)^(-(A+k))) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ (L:ℝ)^k) :
    a*c ≤ x * (L:ℝ)^(-A) :=
  (mul_le_mul ha hc' hc (by positivity)).trans_eq (rpow_balance x hL A k)

theorem sharp_to_prefix {v : ℝ} (hL : (2:ℝ) ≤ L) (hV : v ≤ X L)
    (hh : v ≤ x) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (h : ∑ q ∈ moduli x, sharpMax y q ≤ y * (L:ℝ)^(-(A+5))) :
    ∑ q ∈ moduli v, prefixMax y q ≤ y * (L:ℝ)^(-A) := by
  have hl : (0:ℝ) < L := by linarith
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=sharpMax y) (moduli_mono hh)
    (fun q _ _ => sharpMax_nn ..)).trans h
  have he := (single_le_sum (f:=sharpMax y) (fun _ _ => sharpMax_nn ..)
    (mem_moduli.mpr ⟨one_pos,by simpa using hx⟩ : 1 ∈ moduli x)).trans h
  refine (sum_le_sum fun q _ => prefix_sharp y q).trans ?_
  rw [sum_add_distrib]
  apply rpow_two_terms hy hL
  · exact hu.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (L:ℝ)) (by linarith)) hy)
  have he' : sharpMax y 1 ≤ y * (L:ℝ)^(-(A+1+4)) := by
    rwa [show A+1+4=A+5 by ring]
  have hφ := φ_sum_poly hL (moduli_mono hV)
  rw [← Real.rpow_ofNat] at hφ
  apply le_trans _ (power_absorb hy hl he' (sum_nonneg fun q _ =>
    div_nonneg zero_le_one (φ_nn q)) hφ)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]

structure ForwardRange (b θ : ℝ) (V : ℕ → ℝ) : Prop where
  positive : 0 < θ
  level : PointLevel θ
  nonneg : ∀ᶠ L in atTop, 0 ≤ V L
  small : ∀ᶠ L in atTop, V L ≤ Q b L
  fits : ∀ᶠ L in atTop, V L ≤ bulk b L ^ θ

theorem bulk_prefix (hb : Admissible b) (h : ForwardRange b θ V) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℝ, bulk b L ≤ y →
      ∑ q ∈ moduli (V L), prefixMax y q ≤ y * (L:ℝ)^(-A) := by
  let k := max (A+5) 1
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_right ..)
  have hu := eventually_atTop.1 (h.level k hk)
  obtain ⟨x,hx⟩ := hu
  filter_upwards [h.small,h.fits,tends_X.eventually (eventually_ge_atTop x),eventually_real 2]
    with L hv hf he hl y hy
  have ht := (X_le_bulk hb L).trans hy
  have hp := (X_pos L).trans_le ht
  have h₁ := (X_one L).trans ht
  have hy' := hx y (he.trans ht)
  have hh : V L ≤ y^θ := hf.trans (Real.rpow_le_rpow
    ((X_pos L).le.trans (X_le_bulk hb L)) hy h.positive.le)
  refine sharp_to_prefix hl (hv.trans (Q_le_X hb _)) hh (Real.one_le_rpow h₁ h.positive.le)
    hp.le (hy'.trans (mul_le_mul_of_nonneg_left ?_ hp.le))
  have hlog : (L:ℝ) ≤ Real.log y := by simpa only [log_X] using Real.log_le_log (X_pos L) ht
  exact (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (L:ℝ)) hlog (neg_nonpos.mpr hk.le)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left ..)))

end
end EHWindow
