module

public import ProofNotes.Even
public import ProofNotes.Covariance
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

/-! # Stability of the unsigned cost of all tuples

A bound for the change in each absolute product suffices. The resulting
error saves all powers of L even before restricting to a prime modulus. -/

variable {α θ R : ℝ} {N : ℕ}

def massAt (r : ℕ) (α θ H b : ℝ) (L : ℕ) (t : ℝ) (z : UnitClass q) :=
  (∑ x ∈ kept r q (coeffBox α L) (cutoffC θ L q), ‖tupleWeight H b L t z x‖) / φ q

def total (r : ℕ) (α θ H b : ℝ) (L : ℕ) (t : ℝ) (z : ∀ q : ℕ, UnitClass q) :=
  ∑ q ∈ Mix.upper b L, massAt r α θ H b L t (z q)

theorem Stable.products (h : Stable b H) (hb : Admissible b) (A : ℝ) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ X L/2 → ∀ q ∈ moduli (Q b L),
      ∀ x : Slots r → DC q, (∀ i, (x i).IsPrimitive) → ∀ z : UnitClass q,
        |‖EHWindow.tupleWeight b L t z x‖ - ‖tupleWeight H b L t z x‖| ≤ (L:ℝ)^(-A) := by
  let k := 2*r
  filter_upwards [h.simple hb,h.small hb (1+2*(↑k:ℝ)+A),eventually_real 1,
    eventually_real (↑k:ℝ)] with L ht he hl hc t hu q hq x hx z
  have hp : 0 < (L:ℝ) := by linarith
  rw [EHWindow.tuple_norm,tuple_norm,← Real.norm_eq_abs]
  have hh (i : Slots r) := ht q hq (x i) (mem_prim.mpr (hx i)) t hu
  have h₀ (i : Slots r) := (abs_norm_sub_norm_le _ _).trans
    (he q hq (x i) (mem_prim.mpr (hx i)) t hu)
  let a := fun i => (‖Z b L t (x i)‖:ℂ)
  let c := fun i => (‖cut H b L t (x i)‖:ℂ)
  rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_prod,Complex.ofReal_prod]
  refine (product_error (x:=a) (y:=c) _ (by positivity : 0 ≤ (L:ℝ)^(-(1+2*(↑k:ℝ)+A)))
    (one_le_pow₀ hl (n:=2)) ?_ ?_ ?_).trans ?_
  · intro i
    simpa [a] using (hh i).1
  · intro i
    simpa [c] using (hh i).2
  · intro i
    unfold a c
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h₀ i
  · rw [card_univ,slots_card]
    refine le_trans (b:=(L:ℝ)*((L:ℝ)^2)^k*(L:ℝ)^(-(1+2*(↑k:ℝ)+A))) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (by positivity)
    rw [← Real.rpow_two,← Real.rpow_mul_natCast hp.le,mul_comm (L:ℝ) ((L:ℝ)^((2:ℝ)*k))]
    rw [← Real.rpow_add_one hp.ne',← Real.rpow_add hp]
    exact le_of_eq (by congr 1;ring)

theorem kept_size [NeZero q] (r N : ℕ) (R : ℝ) :
    ((kept r q N R).card:ℝ) ≤ φ q^(2*r) := by
  apply (Nat.cast_le.mpr (card_le_univ _)).trans
  rw [Fintype.card_fun,slots_card,card_DC,Nat.cast_pow]
  exact le_rfl

theorem mass_at_change [NeZero q] {U : ℝ} (hr : 0 < r) (hq : (q:ℝ) ≤ U)
    (he : 0 ≤ e)
    (hd : ∀ x : Slots r → DC q, (∀ i, (x i).IsPrimitive) → ∀ z : UnitClass q,
        |‖EHWindow.tupleWeight b L t z x‖ - ‖tupleWeight H b L t z x‖| ≤ e)
    (z : UnitClass q) :
    |Mix.massAt r α θ b L t z - massAt r α θ H b L t z| ≤ U^(2*r-1)*e := by
  let K := kept r q (coeffBox α L) (cutoffC θ L q)
  rw [Mix.massAt,massAt,← sub_div,abs_div,abs_of_nonneg (φ_nn _),
    div_le_iff₀ φ_pos,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul K _ e (fun x hx => hd x (mem_kept.mp hx).1 z)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (kept_size r _ _) he).trans ?_
  have hφ := (φ_le q).trans hq
  have hu := (φ_nn q).trans hφ
  calc
    _ = (φ q^(2*r-1)*e)*φ q := by
      rw [mul_right_comm _ e,← pow_succ,show 2*r-1+1=2*r by omega]
    _ ≤ _ := by have := φ_nn q;gcongr

theorem Stable.total_change (h : Stable b H) (hb : Admissible b) (hr : 0 < r) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ X L/2 → ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q,
      |Mix.mass r α θ b L t z - total r α θ H b L t z| ≤ Q b L^(2*r)*(L:ℝ)^(-A) := by
  filter_upwards [h.products hb A r] with L he t ht α θ z
  have hp := Q_pos b L
  have hu : Mix.upper b L ⊆ moduli (Q b L) := inter_subset_left.trans (band_subset _)
  rw [Mix.mass,total,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (moduli_sum_le hp.le hu
    (by positivity : 0 ≤ Q b L ^ (2*r-1)*(L:ℝ)^(-A)) ?_).trans_eq ?_
  · intro q hq
    have := moduli_nz (hu hq)
    exact mass_at_change hr (mem_moduli.mp (hu hq)).2 (by positivity) (he t ht q (hu hq)) (z q)
  rw [← mul_assoc,← pow_succ',show 2*r-1+1=2*r by omega]


theorem Stable.mass_lower (h : Stable b H) (hb : Admissible b) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ total r α θ H b L t z := by
  obtain ⟨c,hc,h₀⟩ := Mix.mass_lower hb hr
  refine ⟨c/2,by positivity,fun α θ hα hθ B => ?_⟩
  filter_upwards [h₀ α θ hα hθ B,h.total_change hb hr 1,height_room B,eventually_real (2/c),
    eventually_real 1] with L he hL hB hl h1 t ht z
  have hp : 0 < (L:ℝ) := by linarith
  have hs : (L:ℝ)^(-(1:ℝ)) ≤ c/2 * (L:ℝ)^((r:ℝ)/2) := by
    refine le_trans (b:=c/2) ?_ (le_mul_of_one_le_right (half_pos hc).le
      (Real.one_le_rpow h1 (by positivity)))
    rw [Real.rpow_neg hp.le,Real.rpow_one,inv_le_iff_one_le_mul₀ hp]
    rw [div_le_iff₀ hc] at hl
    linarith
  have hh := (abs_le.mp (hL t (ht.trans hB) α θ z)).2.trans
    (mul_le_mul_of_nonneg_left hs (pow_nonneg (Q_pos b L).le _))
  linarith [he t ht z]

theorem Stable.mass_upper (h : Stable b H) (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, total 1 α θ H b L t z ≤ C*Q b L^2*√(L:ℝ) := by
  obtain ⟨C,hC,h₀⟩ := Mix.mass_upper hb
  refine ⟨C+1,by positivity,fun B => ?_⟩
  filter_upwards [h₀ B,h.total_change hb (by decide : 0 < 1) 0,height_room B,eventually_real 1]
    with L he hL hB hl t ht α θ z
  have hh := (abs_le.mp (hL t (ht.trans hB) α θ z)).1
  rw [neg_zero,Real.rpow_zero,mul_one,mul_one] at hh
  have hu : 1 ≤ √(L:ℝ) := Real.one_le_sqrt.mpr hl
  linarith [he t ht α θ z,le_mul_of_one_le_right (sq_nonneg (Q b L)) hu]

/-- Every part of Theorem 2.2 holds for the shorter radii, with the original
coefficient, exponent, error term, and order of quantifiers. -/
theorem theorem_2_2 (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b) :
    (∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖covarianceAt H b L t s - (Mix.predicted b L t s:ℂ)‖ ≤ C) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount H b L t a) ∧
    (∀ r : ℕ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ total r α θ H b L t z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, total 1 α θ H b L t z ≤ C*Q b L^2*√(L:ℝ)) := by
  have h := stable_line hb hu he
  exact ⟨h.covariance hb,h.large_values hb,fun _ hr => h.mass_lower hb hr,h.mass_upper hb⟩

end
end EHWindow.Short
