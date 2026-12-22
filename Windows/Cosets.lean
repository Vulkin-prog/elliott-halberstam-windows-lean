module

public import Windows.Dual
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

variable {A H : Type*} [CommGroup A] [Fintype A] [CommGroup H] [Fintype H]
variable {p v D : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ArithmeticFunction.Omega

/-! # Cosets and the depth of a strict intersection chain -/

def Coset (C : Finset A) : Prop :=
  ∃ (K : Subgroup A) (a : A), ∀ x, x ∈ C ↔ a⁻¹*x ∈ K

variable {C E : Finset A}

omit [Fintype A] in
theorem Coset.point (hC : Coset C) : C.Nonempty := by
  obtain ⟨K,a,h⟩ := hC
  exact ⟨a,(h _).mpr (by simp)⟩

omit [Fintype A] in
theorem Coset.base (hC : Coset C) {y : A} (hy : y ∈ C) :
    ∃ K : Subgroup A, ∀ x, x ∈ C ↔ y⁻¹*x ∈ K := by
  obtain ⟨K,a,h⟩ := hC
  refine ⟨K,fun x => ?_⟩
  have ha := (h y).mp hy
  rw [h x,← K.mul_mem_cancel_left ha (y := y⁻¹*x)]
  simp [mul_assoc]

omit [Fintype A] in
theorem Coset.inter [DecidableEq A] (hC : Coset C) (hE : Coset E) (hne : (C ∩ E).Nonempty) :
    Coset (C ∩ E) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨K,hK⟩ := hC.base (mem_inter.mp hx).1
  obtain ⟨M,hM⟩ := hE.base (mem_inter.mp hx).2
  exact ⟨K ⊓ M,x,fun y => by rw [mem_inter,hK,hM]; rfl⟩

theorem univ_coset (A : Type*) [CommGroup A] [Fintype A] :
    Coset (univ : Finset A) :=
  ⟨⊤,1,fun x => by simp⟩

omit [Fintype A] in
theorem coset_size {K : Subgroup A} {y : A} (h : ∀ x, x ∈ C ↔ y⁻¹*x ∈ K) :
    C.card = Nat.card K := by
  let e : ↥C ≃ K := {
    toFun := fun x => ⟨y⁻¹ * x.val, (h _).mp x.property⟩
    invFun := fun k => ⟨y*k.val,(h _).mpr (by simp)⟩
    left_inv := fun x => by simp
    right_inv := fun k => by simp }
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

omit [Fintype A] in
theorem Coset.dvd (hC : Coset C) (hE : Coset E) (h : C ⊆ E) : C.card ∣ E.card := by
  obtain ⟨x,hx⟩ := hC.point
  obtain ⟨K,hK⟩ := hC.base hx
  obtain ⟨M,hM⟩ := hE.base (h hx)
  rw [coset_size hK,coset_size hM]
  refine Subgroup.card_dvd_of_le (fun z hz => ?_)
  have : x*z ∈ C := (hK _).mpr (by simpa using hz)
  simpa using (hM _).mp (h this)

omit [Fintype A] in
theorem Coset.depth (hC : Coset C) (hE : Coset E) (h : C ⊂ E) :
    Ω C.card < Ω E.card := by
  have lt := card_lt_card h
  obtain ⟨m,hm⟩ := hC.dvd hE h.1
  rw [hm] at lt ⊢
  have h1 : 1 < m := (Nat.lt_mul_iff_one_lt_right (card_pos.mpr hC.point)).mp lt
  rw [ArithmeticFunction.cardFactors_mul (card_pos.mpr hC.point).ne' (by omega)]
  exact Nat.lt_add_of_pos_right (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr h1)

/-- The number of choices upon varying the given coordinate, leaving the others fixed. -/
def Thin (D : ℝ) (C : Finset (ι → A)) : Prop :=
  ∃ i : ι, ∀ x : ι → A,
    ((univ.filter (fun a : A => x * Pi.mulSingle i a ∈ C)).card:ℝ) ≤ D

theorem Thin.mono {C E : Finset (ι → A)} (h : C ⊆ E) (hE : Thin D E) : Thin D C := by
  obtain ⟨i,hi⟩ := hE
  exact ⟨i,fun x => (Nat.cast_le.mpr (card_le_card
    (monotone_filter_right _ fun _ _ he => h he))).trans (hi x)⟩

end
end EHWindow
