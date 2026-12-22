module

public import Direct.Average
public import Direct.Explicit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Sieve Mix

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}
variable {α θ : ℝ}
theorem zero_energy (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      Sieve.energy (Q b L) (negZ b L t - cutPoly b L t) ≤ Q b L^2/L := by
  filter_upwards [cutPoly_saving hb B,(tends_Q hb).eventually (eventually_ge_atTop 2),
    lemma_6_1 hb B,twist_tail hb,eventually_gt_atTop 0] with L hs hq he ht hL t h
  have hu : (1/(L:ℝ))^2 ≤ 1/L := pow_le_of_le_one (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)) (by decide)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (sq_nonneg (Q b L))).trans_eq (by ring))
  apply energy_uniform (Q_pos b L).le
  intro q hq' χ hχ
  let : NeZero q := ⟨(band_pos hq').ne'⟩
  have hq₁ : q ≠ 1 := by
    intro hh
    have h₁ := (Sieve.mem_band.mp hq').2
    rw [hh,Nat.cast_one] at h₁
    linarith
  have hh := he (Sieve.mem_band.mp hq').1.2 (mem_prim.mp hχ) t h
  rw [ite_eq_right hq₁,zero_sub,← neg_mul] at hh
  have h₀ := ht t χ
  rw [norm_sub_rev] at h₀
  rw [Pi.sub_apply,Pi.sub_apply,cutPoly_norm]
  exact (div_le_div_of_nonneg_right (norm_approx h₀ hh) (root_pos L).le).trans hs

theorem lift_inner (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ∀ a : ℝ, ‖innerPrime (core b L) f g - (a:ℂ)‖ ≤ covCost b →
        ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
          (↑(density*Q b L^2*a):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [mixed_sieve hb] with L h f g hf hg a ha
  have he := mul_nonneg density_pos.le (sq_nonneg (Q b L))
  refine (norm_approx (h _ _ hf hg) (c:=density*Q b L^2*covCost b) ?_).trans_eq ?_
  · rw [Complex.ofReal_mul (density*Q b L^2) a,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left ha he
  · unfold modelCost
    ring

theorem full_correlation (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖corr (Q b L) (full b L t) (full b L s) -
        (↑(density*Q b L^2*curve b L t s):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [lift_inner hb,prime_covariance hb B] with L h h' t s ht hs
  exact h _ _ (g_controlled hb L t) (g_controlled hb L s) _ (h' _ _ ht hs)

theorem short_correlation (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      ‖corr (Q b L) (full b L t) (shortTest b L t) -
        (↑(density*Q b L^2*(shortLead b*width L)):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [lift_inner hb,prime_short hb,brief_core b] with L h h' hh t
  rw [shortTest,← poly_mask hh]
  exact h _ _ (g_controlled hb L t) ((g_controlled hb L t).masked _) _
    (by rw [inner_mask hh]; exact h' t)

theorem poly_energy (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ S ⊆ core b L, ∀ t : ℝ,
      Sieve.energy (Q b L) (poly S (gCoeff b L t)) ≤ polyCost b * Q b L ^ 2 * width L := by
  filter_upwards [mixed_sieve hb,envelope_sum hb,eventually_gt_atTop 0]
    with L h h₁ hL S hs t
  let f := mask S (gCoeff b L t)
  have hc : Controlled b L f := (g_controlled hb L t).masked S
  have he := h f f hc hc
  have hm : innerPrime (core b L) f f = ↑(Sieve.mass (core b L) f) := by
    simp only [innerPrime,Sieve.mass,Complex.ofReal_sum,norm_sq_complex]
  rw [← energy_eq,hm,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    at he
  have hu := mul_le_mul_of_nonneg_left (hc.mass hb h₁ (Subset.refl _))
    (mul_nonneg density_pos.le (sq_nonneg (Q b L)))
  have hh := le_mul_of_one_le_right (mul_nonneg (sieveCost_pos hb).le (sq_nonneg (Q b L)))
    (one_le_width hL)
  rw [← poly_mask hs]
  change Sieve.energy _ (poly _ f) ≤ _
  unfold polyCost
  linarith [(abs_le.mp he).2]

theorem approximation (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      Sieve.energy (Q b L) (negZ b L t - full b L t) ≤ C*Q b L^2/L := by
  obtain ⟨C,hC,h⟩ := buffer_energy hb
  refine ⟨6+4*C,by positivity,fun B => ?_⟩
  filter_upwards [h,remote_energy hb,zero_energy hb B] with L hL he h₀ t ht
  let G := poly (moduli (buffer L)) (exactCoeff b L t)
  have hu : Sieve.energy (Q b L) (cutPoly b L t - G) ≤ Q b L^2/L := by
    unfold G cutPoly
    rw [poly_sdiff (show moduli (buffer L) ⊆ cut L from moduli_mono (buffer_cut L))]
    exact he t
  have hh := (energy_approx _ _ G _).trans (mul_le_mul_of_nonneg_left
    (add_le_add hu (hL t)) zero_le_two)
  exact (energy_approx _ _ (cutPoly b L t) _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (h₀ t ht) hh) zero_le_two).trans_eq (by ring))

theorem energy_at (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      EnergyAt (Q b L) (width L) C (negZ b L t) (full b L t) (shortTest b L t) := by
  obtain ⟨C,hC,h⟩ := approximation hb
  have hd := polyCost_pos hb
  let K := 2*(C+polyCost b)
  refine ⟨K,by unfold K; positivity,fun B => ?_⟩
  filter_upwards [h B,poly_energy hb,brief_core b,eventually_gt_atTop 0]
    with L he hL hs hp t ht
  have hw := one_le_width hp
  have hw' := width_pos hp
  have hh := he t ht
  have hc : C ≤ K := by unfold K; linarith
  have hc' : polyCost b ≤ K := by unfold K; linarith
  have h₀ : C*Q b L^2/L ≤ C*Q b L^2*width L := by
    exact (div_le_self (by positivity) (by exact_mod_cast hp)).trans
      (le_mul_of_one_le_right (by positivity) hw)
  have hf : Sieve.energy (Q b L) (full b L t) ≤ polyCost b * Q b L^2 * width L :=
    hL _ (Subset.refl _) t
  have h₁ : Sieve.energy (Q b L) (full b L t - 0) ≤ polyCost b * Q b L^2 * width L :=
    by simpa using hf
  have hz := (energy_approx _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hh.trans h₀) h₁) zero_le_two)
  rw [sub_zero] at hz
  have h₂ : polyCost b * Q b L^2 * width L ≤ K * Q b L^2 * width L := by gcongr
  exact ⟨hh.trans (div_le_div₀ (by have := Q_pos b L; unfold K; positivity)
    (by gcongr) hw' (width_le hp)),hz.trans_eq (by unfold K; ring),hf.trans h₂,
    (hL _ hs t).trans h₂⟩

theorem covariance (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖average (Q b L) (rotated b L t) (rotated b L s) - (predicted b L t s:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨2*C+modelCost b,add_pos (by positivity) (modelCost_pos hb),fun B => ?_⟩
  filter_upwards [h B,full_correlation hb B,eventually_gt_atTop 0]
    with L he hL hp t s ht hs
  obtain ⟨h₁,_,h₂,_⟩ := he t ht
  obtain ⟨h₃,h₄,_,_⟩ := he s hs
  have hh := corr_error (width_pos hp) hC.le h₁ h₄
  have hh' := corr_error (width_pos hp) hC.le h₃ h₂
  rw [corr_flip] at hh'
  rw [predicted_eq]
  apply normalized (Q_pos b L)
  rw [← corr_neg]
  refine (norm_approx (a:=C*Q b L^2+C*Q b L^2) ?_ (hL _ _ ht hs)).trans_eq (by ring)
  rw [Mix.corr_difference]
  exact (norm_add_le ..).trans (add_le_add hh hh')

theorem zero_short (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ‖corr (Q b L) (negZ b L t) (shortTest b L t) -
        (↑(density*Q b L^2*(shortLead b*width L)):ℂ)‖ ≤ C * Q b L^2 := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨C+modelCost b,add_pos hC (modelCost_pos hb),fun B => ?_⟩
  filter_upwards [h B,short_correlation hb,eventually_gt_atTop 0]
    with L he hL hp t ht
  obtain ⟨h₁,_,_,h₂⟩ := he t ht
  have hh := corr_error (width_pos hp) hC.le h₁ h₂
  rw [add_mul]
  refine norm_approx ?_ (hL t)
  simpa only [corr,Pi.sub_apply,sub_mul,sum_sub_distrib] using hh

theorem short_lower (hb : Admissible b) :
    ∃ w : ℝ, 0 < w ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      2*w*Q b L^2*width L ≤ ‖corr (Q b L) (negZ b L t) (shortTest b L t)‖ := by
  obtain ⟨C,hC,h⟩ := zero_short hb
  have hh := shortLead_pos hb
  have hd := density_pos
  refine ⟨density*shortLead b/4,by positivity,fun B => ?_⟩
  filter_upwards [h B,width_tends.eventually
    (eventually_ge_atTop (2*C/(density*shortLead b)))] with L hL hw t ht
  rw [div_le_iff₀ (by positivity)] at hw
  have h₁ := hL t ht
  rw [norm_sub_rev] at h₁
  have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ le_rfl)
  have := width_nn L
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h₂
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (Q b L))]

theorem positive_proportion (hb : Admissible b) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount b L t a := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  obtain ⟨w,hw,h'⟩ := short_lower hb
  let D := 64*coefficientCost b^2
  have hd : 0 < D := by have := coefficientCost_pos hb; unfold D; positivity
  let a := min (w/√C) (w^4/(C^2*D))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨a,ha,fun B => ?_⟩
  filter_upwards [h B,h' B,short_fourth hb,eventually_gt_atTop 0]
    with L he hm h₄ hp t ht
  rw [tall_count]
  exact large_values (Q_pos b L) (width_pos hp) hC hd hw (he t ht).zero (he t ht).part
    (h₄ t) (hm t ht) ha (min_le_left ..) (min_le_right ..)

theorem mass_lower (hb : Admissible b) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ Mix.mass r α θ b L t z := by
  obtain ⟨a,ha,h⟩ := positive_proportion hb
  let d := (a/4)^(2*r)/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(a/2)*d*a^(2*r),by positivity,fun α θ hα hθ B => ?_⟩
  filter_upwards [h B,rich_count hb ha,sparse_bad hb hα hθ hr hd] with L hu hL he t ht z
  have hp := Q_pos b L
  have hs : rich b L t a ⊆ upper b L := filter_subset ..
  have h₁ := hL t (hu t ht)
  have h₂ := sum_le_sum (fun q hq => rich_mass ha hq (he q (hs hq)) (z q))
    (s:=rich b L t a)
  have h₃ : (∑ q ∈ rich b L t a, massAt r α θ b L t (z q)) ≤ Mix.mass r α θ b L t z :=
    sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => massAt_nn (z q))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₂
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (h₂.trans (mul_le_mul_of_nonneg_left h₃ hp.le))
  exact le_trans (le_of_eq (by unfold d; ring)) (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem mass_upper (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, Mix.mass 1 α θ b L t z ≤ C*Q b L^2*√(L:ℝ) := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨C,hC,fun B => ?_⟩
  filter_upwards [h B] with L hL t ht α θ z
  have h₁ := (hL t ht).zero
  simp only [Sieve.energy,negZ_norm] at h₁
  refine le_trans ?_ h₁
  have h₂ : upper b L ⊆ Sieve.band (Q b L) := inter_subset_left
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂ (fun q _ _ => V2_nn ..))
  apply sum_le_sum
  intro q hq
  let : NeZero q := ⟨(Sieve.mem_band.mp (h₂ hq)).1.1.ne'⟩
  exact massAt_le (z q)

end
end EHWindow.Direct
