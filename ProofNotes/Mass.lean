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


/-! The following bounds only use the second moment and the population of
large values in the original window. Restrict the lower sum to tuples
with large entries and apply the uniform perturbation bound there. -/

theorem massAt_nn (z : UnitClass q) : 0 ≤ massAt r α θ H b L t z :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (φ_nn _)

theorem large_product (ha : 0 < a) {x : Slots r → DC q}
    (hkeep : ∀ χ ∈ Mix.tall b L t a q, (a/2)*(L:ℝ)^(1/4:ℝ) ≤ ‖cut H b L t χ‖)
    (hx : x ∈ Mix.bigFree r α θ b L t a q) (z : UnitClass q) :
    (a/2)^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ ‖tupleWeight H b L t z x‖ := by
  have hh := (Mix.mem_bigFree.mp hx).1
  rw [tuple_norm]
  have hi (i : Slots r) (_ : i ∈ (univ : Finset (Slots r))) :
      (a/2)*(L:ℝ)^(1/4:ℝ) ≤ ‖cut H b L t (x i)‖ := hkeep _ (hh i)
  refine le_trans (le_of_eq ?_) (prod_le_prod₀ (fun _ _ => by positivity) hi)
  rw [prod_const,card_univ,slots_card,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem rich_mass (ha : 0 < a) (hq : q ∈ Mix.rich b L t a)
    (hkeep : ∀ χ ∈ Mix.tall b L t a q, (a/2)*(L:ℝ)^(1/4:ℝ) ≤ ‖cut H b L t χ‖)
    (he : ((Mix.badTuples r α θ L q).card:ℝ) ≤ ((a/4)^(2*r)/2)*Q b L^(2*r))
    (z : UnitClass q) :
    ((a/4)^(2*r)/2)*Q b L^(2*r) * ((a/2)^(2*r)*(L:ℝ)^((r:ℝ)/2)) ≤
      Q b L * massAt r α θ H b L t z := by
  have hu := (Sieve.mem_band.mp (mem_inter.mp (mem_filter.mp hq).1).1).1
  let : NeZero q := ⟨hu.1.ne'⟩
  have h := (φ_le q).trans hu.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (massAt_nn (H:=H) z))
  rw [massAt,mul_div_cancel₀ _ φ_pos.ne']
  refine (mul_le_mul_of_nonneg_right (Mix.big_count ha hq he) (by positivity)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ hx => large_product ha hkeep hx z)).trans
    (sum_le_sum_of_subset_of_nonneg Mix.bigFree_subset (fun _ _ _ => norm_nonneg _))

theorem Stable.mass_lower (hst : Stable b H) (hb : Admissible b) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ total r α θ H b L t z := by
  obtain ⟨a,ha,h⟩ := Direct.positive_proportion hb
  let d := (a/4)^(2*r)/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(a/2)*d*(a/2)^(2*r),by positivity,fun α θ hα hθ B => ?_⟩
  filter_upwards [h B,Mix.rich_count hb ha,Mix.sparse_bad hb hα hθ hr hd,
    hst.small hb 1,height_room B,eventually_real (2/a),eventually_real 1]
    with L hu hL he hm hh hl h1 t ht z
  have hp' : 0 < (L:ℝ) := by linarith
  have hr' : (L:ℝ)^(-(1:ℝ)) ≤ a/2 * (L:ℝ)^(1/4:ℝ) := by
    refine le_trans (b:=a/2) ?_ (le_mul_of_one_le_right (half_pos ha).le
      (Real.one_le_rpow h1 (by norm_num)))
    rw [Real.rpow_neg hp'.le,Real.rpow_one,inv_le_iff_one_le_mul₀ hp']
    rw [div_le_iff₀ ha] at hl
    linarith
  have hp := Q_pos b L
  have hs : Mix.rich b L t a ⊆ Mix.upper b L := filter_subset ..
  have h₁ := hL t (hu t ht)
  have hkeep (q : ℕ) (hq : q ∈ Mix.rich b L t a) (χ : DC q) (hχ : χ ∈ Mix.tall b L t a q) :
      a/2*(L:ℝ)^(1/4:ℝ) ≤ ‖cut H b L t χ‖ := by
    obtain ⟨hc,hh'⟩ := mem_filter.mp hχ
    have hu := band_subset _ (mem_inter.mp (hs hq)).1
    have hv := (abs_norm_sub_norm_le _ _).trans ((hm q hu χ hc t (ht.trans hh)).trans hr')
    linarith [(abs_le.mp hv).2]
  have h₂ := sum_le_sum (fun q hq => rich_mass ha hq (hkeep q hq) (he q (hs hq)) (z q))
    (s:=Mix.rich b L t a)
  have h₃ : (∑ q ∈ Mix.rich b L t a, massAt r α θ H b L t (z q)) ≤ total r α θ H b L t z :=
    sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => massAt_nn (z q))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₂
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (h₂.trans (mul_le_mul_of_nonneg_left h₃ hp.le))
  exact le_trans (le_of_eq (by unfold d; ring)) (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem massAt_le [NeZero q] (z : UnitClass q) :
    massAt 1 α θ H b L t z ≤ energy H b L t q := by
  let f := fun (_ : Slots 1) (χ : DC q) => if χ.IsPrimitive then ‖cut H b L t χ‖ else 0
  let S := kept 1 q (coeffBox α L) (cutoffC θ L q)
  have he : ∑ x ∈ S, ‖tupleWeight H b L t z x‖ =
      ∑ x ∈ S, ∏ i, f i (x i) := by
    refine sum_congr rfl fun x hx => ?_
    rw [tuple_norm]
    exact prod_congr rfl fun i _ => (ite_eq_left ((mem_kept.mp hx).1 i)).symm
  have hh : ∑ x ∈ S, ∏ i, f i (x i) ≤ ∑ x : Slots 1 → DC q, ∏ i, f i (x i) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    exact prod_nonneg (fun _ _ => by unfold f; split <;> positivity)
  have hf : ∑ x : Slots 1 → DC q, ∏ i, f i (x i) = (∑ χ ∈ prim q, ‖cut H b L t χ‖)^2 := by
    rw [← Fintype.prod_sum (κ:=fun _ => DC q) f]
    simp only [f,prim,sum_filter,prod_const,card_univ,slots_card,mul_one]
  have hc := sum_mul_sq_le_sq_mul_sq (prim q) (fun _ => (1:ℝ)) (fun χ => ‖cut H b L t χ‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [massAt,div_le_iff₀ φ_pos,mul_comm]
  exact he.le.trans (hh.trans (hf.le.trans (hc.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_prim_le) (energy_nn ..)))))

theorem Stable.mass_upper (hst : Stable b H) (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, total 1 α θ H b L t z ≤ C*Q b L^2*√(L:ℝ) := by
  obtain ⟨C,hC,h⟩ := hst.compare hb
  refine ⟨C,hC,fun B => ?_⟩
  filter_upwards [h B] with L hL t ht α θ z
  have h₁ := (hL t ht).2.2
  simp only [Sieve.energy,rotated_norm] at h₁
  refine le_trans ?_ h₁
  have h₂ : Mix.upper b L ⊆ Sieve.band (Q b L) := inter_subset_left
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂ (fun q _ _ => energy_nn ..))
  apply sum_le_sum
  intro q hq
  let : NeZero q := ⟨(Sieve.mem_band.mp (h₂ hq)).1.1.ne'⟩
  exact massAt_le (z q)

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

/-- The same four conclusions using only bounds on the full strip. -/
theorem strip_theorem_2_2 (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b) :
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
  have h := stable_edge hb hu he
  exact ⟨h.covariance hb,h.large_values hb,fun _ hr => h.mass_lower hb hr,h.mass_upper hb⟩

end
end EHWindow.Short
