module

public import Windows.PowerKernel
public import Windows.CosetUnion
public import Windows.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction.Omega
open DirichletCharacter
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q l N L r : ℕ} {R b t α θ : ℝ}

/-! # Tuples cut out by small conductors

We first count with an arbitrary integer coefficient bound and real
conductor threshold. Primitivity only enters at the Fourier stage.
-/

def vectors (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset (fun _ : ι => Icc (-(N:ℤ)) N)).erase 0

@[simp] theorem mem_vectors {u : ι → ℤ} :
    u ∈ vectors ι N ↔ u ≠ 0 ∧ ∀ i, (u i).natAbs ≤ N := by
  simp only [vectors,mem_erase,Fintype.mem_piFinset,mem_Icc]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  omega

theorem vectors_card (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    (vectors ι N).card ≤ (2*N+1)^Fintype.card ι := by
  apply (card_le_card (erase_subset _ _)).trans_eq
  rw [Fintype.card_piFinset,prod_const,card_univ,Int.card_Icc]
  congr 1
  omega

def constraint (q l : ℕ) (u : ι → ℤ) : Finset (ι → DC q) :=
  univ.filter (fun x => (charProduct u x).FactorsThrough l)

@[simp] theorem mem_constraint {u : ι → ℤ} {x : ι → DC q} :
    x ∈ constraint q l u ↔ (charProduct u x).FactorsThrough l := by
  simp [constraint]

theorem constraint_coset (hl : l ∣ q) (u : ι → ℤ) : Coset (constraint q l u) := by
  let c := changeLevel (R:=ℂ) hl
  refine ⟨c.range.comap (charProduct u), 1, fun x => ?_⟩
  rw [mem_constraint,inv_one,one_mul,Subgroup.mem_comap,MonoidHom.mem_range]
  exact ⟨fun h => ⟨h.χ₀,h.eq_changeLevel.symm⟩,fun ⟨χ,h⟩ => ⟨hl,χ,h.symm⟩⟩

def forbidden (ι : Type*) [Fintype ι] [DecidableEq ι] (q N : ℕ) (R : ℝ) :=
  ((vectors ι N) ×ˢ (q.divisors.filter (fun l : ℕ => (l:ℝ) ≤ R))).image
    (fun p => constraint q p.2 p.1)

def FreeOfRelations (N : ℕ) (R : ℝ) (x : ι → DC q) : Prop :=
  ∀ u ∈ vectors ι N, R < ((charProduct u x).conductor : ℝ)

theorem free_iff [NeZero q] (x : ι → DC q) :
    FreeOfRelations N R x ↔ x ∉ (forbidden ι q N R).biUnion id := by
  constructor
  · intro h hm
    obtain ⟨E,hE,he⟩ := mem_biUnion.mp hm
    obtain ⟨⟨u,l⟩,hp,rfl⟩ := mem_image.mp hE
    obtain ⟨hu,hl⟩ := mem_product.mp hp
    have hh := mem_constraint.mp he
    have hc : (charProduct u x).conductor ≤ l :=
      Nat.sInf_le (s:= (charProduct u x).conductorSet) hh
    exact (h u hu).not_ge ((Nat.cast_le.mpr hc).trans (mem_filter.mp hl).2)
  · intro h u hu
    by_contra! hR
    let χ := charProduct u x
    refine h (mem_biUnion.mpr ⟨constraint q χ.conductor u,?_,
      mem_constraint.mpr χ.factorsThrough_conductor⟩)
    exact mem_image.mpr ⟨(u,χ.conductor),mem_product.mpr ⟨hu,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩,hR⟩⟩,rfl⟩

def relationCount (ι : Type*) [Fintype ι] (q N : ℕ) :=
  (2*N+1)^Fintype.card ι * q.divisors.card

theorem forbidden_card (ι : Type*) [Fintype ι] [DecidableEq ι] (q N : ℕ) (R : ℝ) :
    (forbidden ι q N R).card ≤ relationCount ι q N := by
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (vectors_card ι N) (card_filter_le _ _)

def choices (q N : ℕ) (R : ℝ) := (N:ℝ)^Ω q.totient * R

theorem forbidden_thin [NeZero q] {E : Finset (ι → DC q)} (h : E ∈ forbidden ι q N R) :
    Coset E ∧ Thin (choices q N R) E := by
  obtain ⟨⟨u,l⟩,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hl⟩ := mem_product.mp hp
  obtain ⟨hl,hr⟩ := mem_filter.mp hl
  have hd := Nat.dvd_of_mem_divisors hl
  have : NeZero l := ⟨(Nat.pos_of_mem_divisors hl).ne'⟩
  refine ⟨constraint_coset hd u,?_⟩
  obtain ⟨hn,hb⟩ := mem_vectors.mp hu
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! ht
    exact hn (funext ht)
  let T := univ.image (changeLevel (R:=ℂ) hd)
  have he : ∀ x ∈ constraint q l u, charProduct u x ∈ T := by
    intro x hx
    have hh := mem_constraint.mp hx
    exact mem_image.mpr ⟨hh.χ₀,mem_univ _,hh.eq_changeLevel.symm⟩
  obtain ⟨j,hj⟩ := product_thin u i hi T he
  refine ⟨j,fun x => (hj x).trans ?_⟩
  rw [card_DC]
  apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hb _)) _)
    _ (Nat.cast_nonneg _) (by positivity)
  have ht : T.card ≤ l := card_image_le.trans (by
    rw [card_univ,card_DC]; exact Nat.totient_le _)
  exact (Nat.cast_le.mpr ht).trans hr

end
end EHWindow
