module

public import Windows.ZeroCount
public import Windows.ExclusionError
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

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}
variable {α θ : ℝ}

/-! # Many retained moduli have many large values -/

def upper (b : ℝ) (L : ℕ) := Sieve.band (Q b L) ∩ retained b L

def rich (b : ℝ) (L : ℕ) (t a : ℝ) :=
  (upper b L).filter fun q : ℕ => (a/4)*Q b L ≤ ((tall b L t a q).card:ℝ)

theorem low_below (hb : Admissible b) : ∀ᶠ L : ℕ in atTop, low b L ≤ Q b L/2 := by
  filter_upwards [Xpow_le_Q (by linarith [hb.2] : 0.74 < 1-b),
    le_Xpow (by norm_num : (0:ℝ)<0.1) 2 0] with L hL he
  rw [Real.rpow_zero,mul_one] at he
  have hp := X_pos L
  rw [le_div_iff₀' zero_lt_two]
  refine (mul_le_mul_of_nonneg_right he (low_pos b L).le).trans (le_trans ?_ hL)
  rw [low,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (X_one _) (by linarith [hb.d_lt])

theorem dropped (hb : Admissible b) (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop,
      ((Sieve.band (Q b L) \ upper b L).card:ℝ) ≤ a*Q b L := by
  filter_upwards [exceptional_sum 1,low_below hb,eventually_real (1/a),
    eventually_gt_atTop 0] with L he hl hL hp
  let S := Sieve.band (Q b L) \ upper b L
  have h : S ⊆ exceptional L := by
    intro q hq
    obtain ⟨hh,hu⟩ := Finset.mem_sdiff.mp hq
    have hs := band_subset _ hh
    exact mem_filter.mpr ⟨moduli_mono (Q_le_X hb L) hs,fun hr =>
      hu (mem_inter.mpr ⟨hh,mem_filter.mpr ⟨hs,hl.trans_lt (Sieve.mem_band.mp hh).2,hr⟩⟩)⟩
  have hh := (sum_le_sum_of_subset_of_nonneg h (f:=fun q : ℕ => 1/(q:ℝ))
    (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))).trans he
  rw [Real.rpow_neg_one] at hh
  have h₀ := Q_pos b L
  have h₁ : ∑ q ∈ S, 1/(q:ℝ) ≤ a :=
    hh.trans ((inv_le_iff_one_le_mul₀ (by positivity)).mpr
      (by rw [div_le_iff₀ ha] at hL; linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ h₀.le)
  rw [sum_mul]
  change (S.card:ℝ) ≤ _
  have he' : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [he']
  refine sum_le_sum fun q hq => ?_
  have hu := (Sieve.mem_band.mp (Finset.mem_sdiff.mp hq).1).1
  have hh := hu.1
  rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact hu.2

theorem tall_bound (hq : q ∈ Sieve.band (Q b L)) (t a : ℝ) :
    ((tall b L t a q).card:ℝ) ≤ Q b L :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_bound hq)

theorem rich_count (hb : Admissible b) (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, a*Q b L^2 ≤ tallCount b L t a →
      (a/2)*Q b L ≤ ((rich b L t a).card:ℝ) := by
  filter_upwards [dropped hb (by positivity : 0 < a/4)] with L h t ht
  have hp := Q_pos b L
  have hs : upper b L ⊆ Sieve.band (Q b L) := inter_subset_left
  have hr : rich b L t a ⊆ upper b L := filter_subset ..
  have h₁ : ∑ q ∈ Sieve.band (Q b L) \ upper b L, ((tall b L t a q).card:ℝ) ≤
      (a/4)*Q b L*Q b L := by
    refine (sum_le_sum (fun q hq => tall_bound (Finset.mem_sdiff.mp hq).1 t a)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h hp.le
  have h₂ : ∑ q ∈ upper b L \ rich b L t a, ((tall b L t a q).card:ℝ) ≤
      Q b L*((a/4)*Q b L) := by
    have hh' := moduli_size hp.le ((sdiff_subset.trans hs).trans (band_subset _))
      (S:=upper b L \ rich b L t a)
    have hu (q : ℕ) (hq : q ∈ upper b L \ rich b L t a) :
        ((tall b L t a q).card:ℝ) ≤ (a/4)*Q b L := by
      obtain ⟨hs',hn⟩ := Finset.mem_sdiff.mp hq
      exact le_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hs',hh⟩))
    refine (sum_le_sum hu).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hh' (by positivity)
  have h₃ : ∑ q ∈ rich b L t a, ((tall b L t a q).card:ℝ) ≤
      (rich b L t a).card*Q b L := by
    refine (sum_le_sum (fun q hq => tall_bound (hs (hr hq)) t a)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  rw [tallCount,← sum_sdiff hs,← sum_sdiff hr] at ht
  apply le_of_mul_le_mul_right _ hp
  linarith


end Mix

end
end EHWindow
