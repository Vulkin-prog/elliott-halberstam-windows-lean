module

public import Windows.Cosets
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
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

/-! # The fibres of a signed power map -/

theorem omega_prod {I : Type*} (s : Finset I) (n : I → ℕ) (h : ∀ i ∈ s, n i ≠ 0) :
    Ω (∏ i ∈ s, n i) = ∑ i ∈ s, Ω (n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s ha ih =>
    have hs := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha,sum_insert ha,
      ArithmeticFunction.cardFactors_mul (h x (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hs),
      ih hs]

theorem power_kernel (A : Type*) [CommGroup A] [Finite A] {k : ℕ} (hk : 0 < k) :
    Nat.card (powMonoidHom k : A →* A).ker ≤ k^Ω (Nat.card A) := by
  obtain ⟨I,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let G (i : I) := Multiplicative (ZMod (n i))
  have (i : I) : NeZero (n i) := ⟨(one_pos.trans (hn i)).ne'⟩
  let E (i : I) := (powMonoidHom k : G i →* G i).ker
  let F : (powMonoidHom k : A →* A).ker → ((i : I) → E i) := fun x i => by
    refine ⟨e x.val i, ?_⟩
    change (e x.val i) ^ k = 1
    have hx : x.val ^ k = 1 := x.property
    simpa using congrFun (show (e x.val)^k = 1 by rw [← map_pow,hx,map_one]) i
  have hf : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply e.injective
    ext i
    exact congrArg Subtype.val (congrFun he i)
  apply (Nat.card_le_card_of_injective F hf).trans
  have hg (i : I) : Nat.card (G i) = n i :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have he : Nat.card A = ∏ i, n i := by
    rw [Nat.card_congr e.toEquiv,Nat.card_pi]
    exact prod_congr rfl fun i _ => hg i
  rw [Nat.card_pi,he,omega_prod _ _ (fun i _ => NeZero.ne _)]
  calc
    _ ≤ ∏ _i : I, k := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
      exact (IsCyclic.card_powMonoidHom_ker (G i) k).trans_le (Nat.gcd_le_right _ hk)
    _ ≤ _ := by
      rw [prod_const]
      apply Nat.pow_le_pow_right hk
      calc
        _ = ∑ _i : I, (1:ℕ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hn i)

omit [Fintype A] in
theorem signed_fiber {k : ℤ} (hk : k ≠ 0) (s : Finset A) [Finite A]
    (h : ∀ a ∈ s, ∀ b ∈ s, a^k = b^k) :
    s.card ≤ k.natAbs ^ Ω (Nat.card A) := by
  by_cases hn : s.Nonempty
  · obtain ⟨x,hx⟩ := hn
    let F : ↥s → (powMonoidHom k.natAbs : A →* A).ker := fun y => by
      refine ⟨y.val / x, ?_⟩
      change (y.val / x)^k.natAbs = 1
      have hy : (y.val / x)^k = 1 := by rw [div_zpow,h _ y.property _ hx,div_self']
      rw [← zpow_natCast,Int.natCast_natAbs]
      rcases le_total 0 k with h|h
      · rwa [abs_of_nonneg h]
      rw [abs_of_nonpos h,zpow_neg,hy,inv_one]
    have hi : Function.Injective F := fun _ _ he =>
      Subtype.ext (div_left_injective (congrArg Subtype.val he))
    exact (show s.card = Nat.card ↥s by simp [Nat.card_eq_fintype_card]).trans_le
      ((Nat.card_le_card_of_injective F hi).trans (power_kernel A (Int.natAbs_pos.mpr hk)))
  · simp [not_nonempty_iff_eq_empty.mp hn]

def charProduct (u : ι → ℤ) : (ι → A) →* A where
  toFun x := ∏ j, x j ^ u j
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply,mul_zpow,prod_mul_distrib]

omit [Fintype A] in
theorem charProduct_single (u : ι → ℤ) (i : ι) (a : A) :
    charProduct u (Pi.mulSingle i a) = a^(u i) := by
  change ∏ j, (Pi.mulSingle (M:=fun _ => A) i a j) ^ u j = _
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj,one_zpow]
  · simp

theorem product_thin (u : ι → ℤ) (i : ι) (hi : u i ≠ 0)
    (T : Finset A) {E : Finset (ι → A)} (he : ∀ x ∈ E, charProduct u x ∈ T) :
    Thin ((u i).natAbs ^ Ω (Fintype.card A) * (T.card : ℝ)) E := by
  refine ⟨i,fun x => ?_⟩
  let f := fun a : A => charProduct u (x * Pi.mulSingle i a)
  let S := univ.filter (fun a : A => x * Pi.mulSingle i a ∈ E)
  have ht : ∀ a ∈ S, f a ∈ T := fun _ ha => he _ (mem_filter.mp ha).2
  have hh : S.card ≤ (u i).natAbs ^ Ω (Nat.card A) * T.card := by
    refine card_le_mul_card_image_of_maps_to ht _ fun y _ => signed_fiber hi _ ?_
    intro a ha b hb
    have hab := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    simpa only [f,map_mul,charProduct_single,mul_right_inj] using hab
  rw [Nat.card_eq_fintype_card] at hh
  exact_mod_cast hh

end
end EHWindow
