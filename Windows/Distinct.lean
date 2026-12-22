module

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

open DirichletCharacter
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q L r N : ℕ} {R b α θ : ℝ}

/-! # The exclusions force distinctness and large order -/

theorem single_exponent (x : ι → DC q) (i : ι) (k : ℤ) :
    charProduct (Pi.single i k) x = x i ^ k := by
  change ∏ j, x j ^ (Pi.single (M:=fun _ => ℤ) i k j) = _
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zpow_zero]
  · simp

theorem FreeOfRelations.nontrivial [NeZero q] {x : ι → DC q} (hx : FreeOfRelations N R x)
    (hr : 1 ≤ R) {u : ι → ℤ} (hu : u ∈ vectors ι N) : charProduct u x ≠ 1 := by
  intro he
  have hh := hx u hu
  rw [he,conductor_one,Nat.cast_one] at hh
  exact hr.not_gt hh

theorem FreeOfRelations.large_order [NeZero q] {x : ι → DC q} (hx : FreeOfRelations N R x)
    (hr : 1 ≤ R) (i : ι) : N < orderOf (x i) := by
  by_contra! h
  have hm : Pi.single i (orderOf (x i):ℤ) ∈ vectors ι N := by
    refine mem_vectors.mpr ⟨?_,fun j => ?_⟩
    · intro he
      have hh := congrFun he i
      exact (orderOf_pos (x i)).ne' (by simpa using hh)
    · by_cases he : j = i
      · subst j; simpa using h
      · simp [Pi.single_eq_of_ne he]
  exact hx.nontrivial hr hm (by rw [single_exponent,zpow_natCast,pow_orderOf_eq_one])

theorem FreeOfRelations.distinct [NeZero q] {x : ι → DC q} (hx : FreeOfRelations N R x)
    (hr : 1 ≤ R) (hn : 1 ≤ N) : Function.Injective x := by
  intro i j he
  by_contra hij
  let u := Pi.single (M:=fun _ => ℤ) i 1 - Pi.single j 1
  have hm : u ∈ vectors ι N := by
    refine mem_vectors.mpr ⟨?_,fun k => ?_⟩
    · intro h
      have hh := congrFun h i
      simp [u,Pi.single_eq_of_ne hij] at hh
    · by_cases h : k = i
      · subst k; simpa [u,Pi.single_eq_of_ne hij] using hn
      · by_cases h' : k = j
        · subst k; simpa [u,Pi.single_eq_of_ne h] using hn
        · simp [u,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']
  apply hx.nontrivial hr hm
  change ∏ k, x k ^ (u k) = 1
  simp only [u,Pi.sub_apply,zpow_sub,prod_mul_distrib,prod_inv_distrib]
  change charProduct (Pi.single i (1:ℤ)) x * (charProduct (Pi.single j (1:ℤ)) x)⁻¹ = 1
  rw [single_exponent,single_exponent,he,mul_inv_cancel]

theorem cutoff_large (hb : Admissible b) (hθ : θ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ moduli (Q b L), 1 ≤ cutoffC θ L q := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually (eventually_ge_atTop b⁻¹),eventually_real 1] with L hL h q hq
  have hp : 0 < (L:ℝ) := by linarith
  have hx : 1 ≤ b*(L:ℝ)^(1-θ) := by
    simpa [inv_le_iff_one_le_mul₀ hb.1,mul_comm] using (show b⁻¹ ≤ (L:ℝ)^(1-θ) from hL)
  have hy := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hp.le θ)
  rw [one_mul,mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at hy
  obtain ⟨hn,hu⟩ := mem_moduli.mp hq
  rw [cutoffC,div_mul_eq_mul_div,one_le_div (by positivity)]
  refine hu.trans ((Q_le_R b L).trans ?_)
  rw [R,exp_scale,X,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem tuples_distinct (hb : Admissible b) (α : ℝ) (hθ : θ < 1) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ moduli (Q b L),
      ∀ x ∈ kept r q (coeffBox α L) (cutoffC θ L q),
        Function.Injective x ∧ ∀ i, Real.exp ((L:ℝ)^α) < (orderOf (x i):ℝ) := by
  filter_upwards [cutoff_large hb hθ] with L he q hq x hx
  let : NeZero q := moduli_nz hq
  have h := (mem_kept.mp hx).2
  have hn : 1 ≤ coeffBox α L :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨h.distinct (he q hq) hn,fun i => ?_⟩
  exact lt_of_not_ge (fun hh => (h.large_order (he q hq) i).not_ge (Nat.le_floor hh))

end
end EHWindow
