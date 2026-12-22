module

public import Windows.TupleCount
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

/-! # The absolute sum in Theorem 2.2 -/

def massAt (r : ℕ) (α θ b : ℝ) (L : ℕ) (t : ℝ) (z : UnitClass q) :=
  (∑ x ∈ kept r q (coeffBox α L) (cutoffC θ L q), ‖tupleWeight b L t z x‖) / φ q

def mass (r : ℕ) (α θ b : ℝ) (L : ℕ) (t : ℝ) (z : ∀ q : ℕ, UnitClass q) :=
  ∑ q ∈ upper b L, massAt r α θ b L t (z q)

theorem massAt_nn (z : UnitClass q) : 0 ≤ massAt r α θ b L t z :=
  div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (φ_nn _)

theorem large_product (ha : 0 < a) {x : Slots r → DC q}
    (hx : x ∈ bigFree r α θ b L t a q) (z : UnitClass q) :
    a^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ ‖tupleWeight b L t z x‖ := by
  have hh := (mem_bigFree.mp hx).1
  rw [tuple_norm]
  have hi (i : Slots r) (_ : i ∈ (univ : Finset (Slots r))) :
      a*(L:ℝ)^(1/4:ℝ) ≤ ‖Z b L t (x i)‖ := (mem_filter.mp (hh i)).2
  refine le_trans (le_of_eq ?_) (prod_le_prod₀ (fun _ _ => by positivity) hi)
  rw [prod_const,card_univ,slots_card,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem rich_mass (ha : 0 < a) (hq : q ∈ rich b L t a)
    (he : ((badTuples r α θ L q).card:ℝ) ≤ ((a/4)^(2*r)/2)*Q b L^(2*r))
    (z : UnitClass q) :
    ((a/4)^(2*r)/2)*Q b L^(2*r) * (a^(2*r)*(L:ℝ)^((r:ℝ)/2)) ≤
      Q b L * massAt r α θ b L t z := by
  have hu := (Sieve.mem_band.mp (mem_inter.mp (mem_filter.mp hq).1).1).1
  let : NeZero q := ⟨hu.1.ne'⟩
  have h := (φ_le q).trans hu.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (massAt_nn z))
  rw [massAt,mul_div_cancel₀ _ φ_pos.ne']
  refine (mul_le_mul_of_nonneg_right (big_count ha hq he) (by positivity)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ hx => large_product ha hx z)).trans
    (sum_le_sum_of_subset_of_nonneg bigFree_subset (fun _ _ _ => norm_nonneg _))

theorem mass_lower (hb : Admissible b) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ mass r α θ b L t z := by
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
  have h₃ : (∑ q ∈ rich b L t a, massAt r α θ b L t (z q)) ≤ mass r α θ b L t z :=
    sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => massAt_nn (z q))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₂
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (h₂.trans (mul_le_mul_of_nonneg_left h₃ hp.le))
  exact le_trans (le_of_eq (by unfold d; ring)) (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem massAt_le [NeZero q] (z : UnitClass q) :
    massAt 1 α θ b L t z ≤ V2 b L t q := by
  let f := fun (_ : Slots 1) (χ : DC q) => if χ.IsPrimitive then ‖Z b L t χ‖ else 0
  let S := kept 1 q (coeffBox α L) (cutoffC θ L q)
  have he : ∑ x ∈ S, ‖tupleWeight b L t z x‖ =
      ∑ x ∈ S, ∏ i, f i (x i) := by
    refine sum_congr rfl fun x hx => ?_
    rw [tuple_norm]
    exact prod_congr rfl fun i _ => (ite_eq_left ((mem_kept.mp hx).1 i)).symm
  have hh : ∑ x ∈ S, ∏ i, f i (x i) ≤ ∑ x : Slots 1 → DC q, ∏ i, f i (x i) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    exact prod_nonneg (fun _ _ => by unfold f; split <;> positivity)
  have hf : ∑ x : Slots 1 → DC q, ∏ i, f i (x i) = (∑ χ ∈ prim q, ‖Z b L t χ‖)^2 := by
    rw [← Fintype.prod_sum (κ:=fun _ => DC q) f]
    simp only [f,prim,sum_filter,prod_const,card_univ,slots_card,mul_one]
  have hc := sum_mul_sq_le_sq_mul_sq (prim q) (fun _ => (1:ℝ)) (fun χ => ‖Z b L t χ‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [massAt,div_le_iff₀ φ_pos,mul_comm]
  exact he.le.trans (hh.trans (hf.le.trans (hc.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_prim_le) (V2_nn ..)))))

theorem mass_upper (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, mass 1 α θ b L t z ≤ C*Q b L^2*√(L:ℝ) := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨C,hC,fun B => ?_⟩
  filter_upwards [h B] with L hL t ht α θ z
  have h₁ := (hL t ht).zero
  simp only [energy,negZ_norm] at h₁
  refine le_trans ?_ h₁
  have h₂ : upper b L ⊆ Sieve.band (Q b L) := inter_subset_left
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂ (fun q _ _ => V2_nn ..))
  apply sum_le_sum
  intro q hq
  let : NeZero q := ⟨(Sieve.mem_band.mp (h₂ hq)).1.1.ne'⟩
  exact massAt_le (z q)

/-- Theorem 2.2. The covariance, the count at each real height and
both bounds for the absolute sum. All constants precede the choice of B. -/
theorem theorem_2_2 (hb : Admissible b) :
    (∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖average (Q b L) (rotated b L t) (rotated b L s) - (predicted b L t s:ℂ)‖ ≤ C) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount b L t a) ∧
    (∀ r : ℕ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ mass r α θ b L t z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q, mass 1 α θ b L t z ≤ C*Q b L^2*√(L:ℝ)) :=
  ⟨covariance hb,positive_proportion hb,fun _ hr => mass_lower hb hr,mass_upper hb⟩

end Mix

end
end EHWindow
