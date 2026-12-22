module

public import Windows.BasicWeight
public import Windows.Progressions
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


/-! # Counting in one class without losing a divisor factor

Charge the first term separately. After multiplying by the modulus,
the remaining terms reduce to a single harmonic sum. -/

variable {S : Finset ℕ} {M N : ℝ} {a : UnitClass q}

theorem ap_inj (S : Finset ℕ) (a : UnitClass q) :
    Set.InjOn (fun n : ℕ => n/q) ↑(S.filter fun n => a.val = (n:ℕ)) := by
  intro n hn m hm he
  have ht : (n : ZMod q) = m := (mem_filter.mp hn).2.symm.trans (mem_filter.mp hm).2
  have hr : n%q = m%q := (ZMod.natCast_eq_natCast_iff n m q).mp ht
  change n/q = m/q at he
  exact (Nat.div_add_mod n q).symm.trans (by rw [hr,he,Nat.div_add_mod])

theorem mark_sum (a : UnitClass q) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, mark a n * f n) = ∑ n ∈ S with a.val = (n:ℕ), f n := by
  simp only [mark,ite_mul,one_mul,zero_mul,sum_filter]

theorem ap_sum_le (a : UnitClass q) (hs : S ⊆ cut L)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (f : ℕ → ℝ)
    (h₀ : ∀ n ∈ S, f n ≤ M) (h₁ : ∀ n ∈ S, (n:ℝ)*f n ≤ N) :
    (q:ℝ)*(∑ n ∈ S, mark a n * f n) ≤ q*M + N*(1+1000*L) := by
  let g := fun k : ℕ => if k=0 then (q:ℝ)*M else N*(1/(k:ℝ))
  have hk : 0 ∉ cut L := fun h => (Nat.lt_irrefl 0) (mem_moduli.mp h).1
  have hr : ∑ k ∈ insert 0 (cut L), g k ≤ q*M + N*(1+1000*L) := by
    rw [sum_insert hk]
    have h := harmonic_le ((X_one _).trans (X_le_ceiling L))
    rw [log_ceiling] at h
    apply add_le_add (show g 0 ≤ _ by simp [g])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hN)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun k hm => ite_eq_right (mem_moduli.mp hm).1.ne')
  rw [mark_sum,mul_sum]
  refine le_trans (sum_le_sum_of_injOn _ (ap_inj S a) ?_ ?_ ?_) hr
  · apply image_subset_iff.mpr
    intro n hn
    rcases eq_or_ne (n/q) 0 with he|he
    · simp [he]
    exact mem_insert_of_mem (mem_moduli.mpr ⟨Nat.pos_of_ne_zero he,
      (Nat.cast_le.mpr (Nat.div_le_self n q)).trans
        (mem_moduli.mp (hs (mem_filter.mp hn).1)).2⟩)
  · intro n hn
    have hm := (mem_filter.mp hn).1
    unfold g
    split
    · exact mul_le_mul_of_nonneg_left (h₀ _ hm) (by positivity)
    next he =>
      have hp : (0:ℝ) < ↑(n/q) := by exact_mod_cast Nat.pos_of_ne_zero he
      rw [one_div,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm (q:ℝ),mul_assoc]
      have hd : (q:ℝ)*↑(n/q) ≤ n := by exact_mod_cast Nat.mul_div_le n q
      rcases le_total 0 (f n) with hf|hf
      · exact (mul_le_mul_of_nonneg_left hd hf).trans (by rw [mul_comm]; exact h₁ n hm)
      · exact (mul_nonpos_of_nonpos_of_nonneg hf (by positivity)).trans hN
  · intro k _ _
    unfold g
    split <;> positivity

theorem q_budget (hq : q ∈ moduli (Q b L)) :
    (q:ℝ)*X L^b ≤ X L * Real.exp (-gap L) :=
  (mul_le_mul_of_nonneg_right (mem_moduli.mp hq).2 (Real.rpow_nonneg (X_pos _).le _)).trans_eq
    (Q_budget ..)

theorem q_budget' (hq : q ∈ moduli (Q b L)) : (q:ℝ)*X L^b ≤ X L :=
  (q_budget hq).trans (mul_le_of_le_one_right (X_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))))

theorem prime_cut_sum (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ (t : ℝ), ∀ q ∈ moduli (Q b L), ∀ a : UnitClass q,
      (q:ℝ)*(∑ n ∈ cut L, mark a n * ‖primeTerm b L t n‖) ≤ X L * (L:ℝ)^4 := by
  filter_upwards [W_zero hb,W_one hb,eventually_real 1002000] with L hw hw' hl
  intro t q hq a
  have hx := X_pos L
  let K := 1000*(L:ℝ)^2
  have hk : 0 ≤ K := by unfold K; positivity
  apply (ap_sum_le a (Subset.refl (cut L)) (by positivity : 0 ≤ K * X L^b)
    (by positivity : 0 ≤ K * X L) _ ?_ ?_).trans
  · rw [mul_left_comm (q:ℝ)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (q_budget' hq) hk) le_rfl).trans
    rw [mul_right_comm _ (X L),← add_mul,mul_comm _ (X L)]
    apply mul_le_mul_of_nonneg_left _ hx.le
    unfold K
    have he : 1000+1000*(1+1000*(L:ℝ)) ≤ (L:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (L:ℝ))]
  · intro n hn
    rw [primeTerm_norm]
    exact (mul_le_mul (cut_Λ hn) (hw _) (norm_nonneg _) (by positivity)).trans_eq (by unfold K; ring)
  · intro n hn
    have hn' := (mem_moduli.mp hn).1
    rw [primeTerm_norm]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (cut_Λ hn) (hw' hn') (norm_nonneg _) (by positivity))
      (by positivity : 0 ≤ (n:ℝ))).trans_eq
    unfold K
    field_simp
end
end EHWindow
