module

public import ProofNotes.Uniform
public import Direct.Mass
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
open Sieve
variable {H b t s a e A B : ℝ} {q L r : ℕ} {χ : DC q}

/-! # The shorter windows preserve the two-height covariance -/

def rotated (H b : ℝ) (L : ℕ) (t : ℝ) : Family :=
  fun _ χ => Mix.rotation b L t * cut H b L t χ

def covarianceAt (H b : ℝ) (L : ℕ) (t s : ℝ) :=
  Mix.average (Q b L) (rotated H b L t) (rotated H b L s)

theorem rotated_norm (H b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    ‖rotated H b L t q χ‖ = ‖cut H b L t χ‖ := by
  rw [rotated,norm_mul,Mix.rotation,Mix.cis_norm,one_mul]

theorem rotated_dist (H b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    ‖Mix.rotated b L t q χ - rotated H b L t q χ‖ = ‖Z b L t χ - cut H b L t χ‖ := by
  rw [Mix.rotated,rotated,← mul_sub,norm_mul,Mix.rotation,Mix.cis_norm,one_mul]

theorem average_change {Q : ℝ} (hQ : 0 < Q) {f g f' g' : Family} (he : 0 ≤ e)
    (h : ∀ q ∈ Sieve.band Q, ∀ χ ∈ prim q,
      ‖f q χ*conj (g q χ) - f' q χ*conj (g' q χ)‖ ≤ e) :
    ‖Mix.average Q f g - Mix.average Q f' g'‖ ≤ e := by
  rw [Mix.average,Mix.average,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity : 0 < Q^2),mul_comm e,
    corr,corr,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (pop_upper hQ.le) he))
  rw [pop,Finset.sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_sub_distrib,← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ e (h q hq))

theorem Stable.mixed (h : Stable b H) (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ X L/2 → |s| ≤ X L/2 →
      ‖Mix.average (Q b L) (Mix.rotated b L t) (Mix.rotated b L s) -
        covarianceAt H b L t s‖ ≤ (L:ℝ)^(-A) := by
  filter_upwards [h.simple hb,h.small hb (A+3),eventually_real 2] with L hp he hl t s ht hs
  have hl' : 0 < (L:ℝ) := by linarith
  refine average_change (Q_pos _ _) (by positivity) ?_
  intro q hq χ hχ
  have hq' := Sieve.band_subset _ hq
  let U := Mix.rotated b L t q χ
  let V := Mix.rotated b L s q χ
  let U' := rotated H b L t q χ
  let V' := rotated H b L s q χ
  change ‖U*conj V-U'*conj V'‖ ≤ _
  rw [show U*conj V-U'*conj V' = (U-U')*conj V + U'*conj (V-V') by rw [map_sub];ring]
  refine (norm_add_le ..).trans ?_
  unfold U V U' V'
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,rotated_dist,rotated_dist,
    rotated_norm,Mix.rotated_norm]
  refine (add_le_add (mul_le_mul (he q hq' χ hχ t ht) (hp q hq' χ hχ s hs).1 (norm_nonneg _)
      (by positivity))
    (mul_le_mul (hp q hq' χ hχ t ht).2 (he q hq' χ hχ s hs) (norm_nonneg _) (by positivity))).trans ?_
  rw [mul_comm ((L:ℝ)^2),← two_mul,← Real.rpow_two,← Real.rpow_add hl']
  calc
    _ ≤ (L:ℝ)^(1:ℝ) * (L:ℝ)^(-(A+3)+2) := by rw [Real.rpow_one];gcongr
    _ = _ := by rw [← Real.rpow_add hl',show 1+(-(A+3)+2) = -A by ring]

/-- Compare the two windows using only the proven second moment on the band.
The constants are independent of the height exponent. -/
theorem Stable.compare (h : Stable b H) (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      Sieve.energy (Q b L) (rotated H b L t - Mix.rotated b L t) ≤ C*Q b L^2/width L ∧
      Sieve.energy (Q b L) (Mix.rotated b L t) ≤ C*Q b L^2*width L ∧
      Sieve.energy (Q b L) (rotated H b L t) ≤ C*Q b L^2*width L := by
  obtain ⟨C,hC,h₀⟩ := Direct.energy_at hb
  let K := 2*(1+C)
  have hc : C ≤ K := by unfold K; linarith
  have hk : 1 ≤ K := by unfold K; linarith
  refine ⟨K,by linarith,fun B => ?_⟩
  filter_upwards [h₀ B,h.small hb 1,height_room B,eventually_gt_atTop 0]
    with L he hl hB hp t ht
  have hx := Q_pos b L
  have hw := one_le_width hp
  have hw' := width_pos hp
  have hd : Sieve.energy (Q b L) (rotated H b L t - Mix.rotated b L t) ≤
      Q b L^2 / (L:ℝ) := by
    have hu : (1/(L:ℝ))^2 ≤ 1/L := pow_le_of_le_one (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hp) (by positivity)) (by decide)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (sq_nonneg (Q b L))).trans_eq (by ring))
    apply Mix.energy_uniform hx.le
    intro q hq χ hχ
    rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev,rotated_dist,one_div]
    simpa only [Real.rpow_neg_one] using hl q (band_subset _ hq) χ hχ t (ht.trans hB)
  have ho : Sieve.energy (Q b L) (Mix.rotated b L t) ≤ C*Q b L^2*width L := by
    simpa only [Sieve.energy,Mix.negZ,Pi.neg_apply,norm_neg] using (he t ht).zero
  refine ⟨hd.trans (div_le_div₀ (show 0 ≤ K*Q b L^2 from
    mul_nonneg (zero_le_one.trans hk) (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) hk) hw' (width_le hp)),ho.trans (by gcongr),?_⟩
  have hf := Mix.energy_approx (Q b L) (rotated H b L t) (Mix.rotated b L t) 0
  simp only [sub_zero] at hf
  have h₁ := (div_le_self (sq_nonneg (Q b L)) (show (1:ℝ) ≤ L by exact_mod_cast hp)).trans
    (le_mul_of_one_le_right (sq_nonneg _) hw)
  exact hf.trans ((mul_le_mul_of_nonneg_left (add_le_add (hd.trans h₁) ho)
    zero_le_two).trans_eq (by unfold K; ring))

theorem Stable.covariance (h : Stable b H) (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖covarianceAt H b L t s - (Mix.predicted b L t s:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,h'⟩ := Direct.covariance hb
  obtain ⟨D,hD,hd⟩ := h.compare hb
  refine ⟨2*D+C,by positivity,fun B => ?_⟩
  filter_upwards [h' B,hd B,eventually_gt_atTop 0] with L hc he hp t s ht hs
  obtain ⟨ht₁,ht₂,_⟩ := he t ht
  obtain ⟨hs₁,_,hs₂⟩ := he s hs
  have hq := Q_pos b L
  have hh := Mix.corr_error (width_pos hp) hD.le ht₁ hs₂
  have hh' := Mix.corr_error (width_pos hp) hD.le hs₁ ht₂
  rw [Mix.corr_flip] at hh'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (hc t s ht hs))
  rw [covarianceAt,Mix.average,Mix.average,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity : 0 < Q b L^2),Mix.corr_difference]
  refine (norm_add_le ..).trans ((add_le_add hh hh').trans_eq ?_)
  ring

def tallCount (H b : ℝ) (L : ℕ) (t a : ℝ) :=
  ∑ q ∈ Sieve.band (Q b L),
    (((prim q).filter fun χ => a*(L:ℝ)^(1/4:ℝ) ≤ ‖cut H b L t χ‖).card:ℝ)

theorem Stable.large_values (h : Stable b H) (hb : Admissible b) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount H b L t a := by
  obtain ⟨a,ha,htall⟩ := Direct.positive_proportion hb
  refine ⟨a/2,by positivity,fun B => ?_⟩
  filter_upwards [htall B,h.small hb 1,height_room B,eventually_real (2/a),eventually_real 1]
    with L he hL hB hl h1 t ht
  have hp : 0 < (L:ℝ) := by linarith
  have hs : (L:ℝ)^(-(1:ℝ)) ≤ a/2 * (L:ℝ)^(1/4:ℝ) := by
    refine le_trans (b:=a/2) ?_ (le_mul_of_one_le_right (half_pos ha).le
      (Real.one_le_rpow h1 (by norm_num)))
    rw [Real.rpow_neg hp.le,Real.rpow_one,inv_le_iff_one_le_mul₀ hp]
    rw [div_le_iff₀ ha] at hl
    linarith
  refine ((mul_le_mul_of_nonneg_right (show a/2 ≤ a by linarith) (sq_nonneg _)).trans
    (he t ht)).trans ?_
  refine sum_le_sum fun q hq => Nat.cast_le.mpr (card_le_card ?_)
  intro χ hχ
  obtain ⟨hc,hh⟩ := mem_filter.mp hχ
  have hv := (abs_norm_sub_norm_le _ _).trans ((hL q (band_subset _ hq) χ hc t
    (ht.trans hB)).trans hs)
  exact mem_filter.mpr ⟨hc,by linarith [(abs_le.mp hv).2]⟩

end
end EHWindow.Short
