module

public import Windows.Cosets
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

/-! # The bound for one coset in Lemma 8.1 -/

def FTBound (f : ι → A → ℂ) (p v : ℝ) : Prop :=
  ∀ i, (∀ χ, ‖ft (f i) χ‖ ≤ p) ∧ (∑ x, ‖f i x‖^2) ≤ v^2

def coordMap (u : (ι → A) →* H) (i : ι) : A →* H :=
  u.comp (MonoidHom.mulSingle (fun _ => A) i)

def localFT (u : (ι → A) →* H) (f : ι → A → ℂ) (χ : MulChar H ℂ) (i : ι) :=
  ft (fiberSum (coordMap u i) (f i)) χ

omit [Fintype ι] in
theorem localFT_bound {f : ι → A → ℂ} (h : FTBound f p v)
    (u : (ι → A) →* H) (χ : MulChar H ℂ) (i : ι) :
    ‖localFT u f χ i‖ ≤ p := by
  let _ : IsLocalHom (coordMap u i) := ⟨fun a _ => Group.isUnit _⟩
  rw [localFT,fiber_ft]
  exact (h i).1 (χ.compLocalHom (coordMap u i))

theorem localFT_prod (f : ι → A → ℂ) (u : (ι → A) →* H) (χ : MulChar H ℂ) :
    ∏ i, localFT u f χ i = ∑ x : ι → A, (∏ i, f i (x i)) * χ (u x) := by
  simp only [localFT,fiber_ft]
  rw [Fintype.prod_sum (κ:=fun _ => A)]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← map_prod]
  change _ * χ (∏ i, u (Pi.mulSingle i (x i))) = _
  rw [← map_prod,univ_prod_mulSingle]

theorem coset_fourier (f : ι → A → ℂ) (u : (ι → A) →* H)
    (C : Finset (ι → A)) (y : H) (h : ∀ x, x ∈ C ↔ y = u x) :
    ∑ χ ∈ chars H, conj (χ y) * ∏ i, localFT u f χ i =
      (Fintype.card H:ℂ) * ∑ x ∈ C, ∏ i, f i (x i) := by
  simp only [localFT_prod,mul_sum]
  rw [sum_comm]
  have hc : C = univ.filter fun x => y = u x := by ext; simp [h]
  rw [hc,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    arg 2; ext χ
    rw [mul_left_comm]
  rw [← mul_sum,orthogonal]
  split <;> simp [mul_comm]

omit [Fintype H] in
theorem thin_coord {u : (ι → A) →* H} {C : Finset (ι → A)}
    {y : H} (h : ∀ x, x ∈ C ↔ y = u x) (hC : C.Nonempty) (hD : Thin D C) :
    ∃ i, ∀ z, ((fiber (coordMap u i) z).card:ℝ) ≤ D := by
  obtain ⟨i,hi⟩ := hD
  obtain ⟨x,hx⟩ := hC
  refine ⟨i,fun z => ?_⟩
  by_cases hz : (fiber (coordMap u i) z).Nonempty
  · obtain ⟨a,ha⟩ := hz
    refine le_trans ?_ (hi (x * (Pi.mulSingle i a)⁻¹))
    refine Nat.cast_le.mpr (card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _,(h _).mpr ?_⟩)
    have h₁ : u (Pi.mulSingle i a) = z := (mem_filter.mp ha).2
    have h₂ : u (Pi.mulSingle i b) = z := (mem_filter.mp hb).2
    simp [map_mul,h₁,h₂,(h _).mp hx,mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
    exact (Nat.cast_le.mpr (Nat.zero_le _)).trans (hi x)

omit [Fintype ι] in
theorem localFT_L1 {f : ι → A → ℂ} (h : FTBound f p v)
    (u : (ι → A) →* H) (i : ι) (hv : 0 ≤ v) (hd : 0 ≤ D)
    (hc : ∀ z, ((fiber (coordMap u i) z).card:ℝ) ≤ D) :
    ∑ χ ∈ chars H, ‖localFT u f χ i‖ ≤ (Fintype.card H:ℝ) * √D * v := by
  let g := fiberSum (coordMap u i) (f i)
  have he := sum_mul_sq_le_sq_mul_sq (chars H) (fun _ => (1:ℝ)) (fun χ => ‖ft g χ‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,chars_card,parseval] at he
  have hh : (∑ z, ‖g z‖^2) ≤ D * v^2 :=
    (fiber_energy _ _ hc).trans (mul_le_mul_of_nonneg_left (h i).2 hd)
  apply le_of_sq_le_sq _ (by positivity)
  apply he.trans
  rw [mul_pow,mul_pow,Real.sq_sqrt hd]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (Fintype.card H))) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem one_coset {f : ι → A → ℂ} (h : FTBound f p v) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hd : 0 ≤ D) {C : Finset (ι → A)} (hC : Coset C) (hD : Thin D C) :
    ‖∑ x ∈ C, ∏ i, f i (x i)‖ ≤ p^(Fintype.card ι - 1) * √D * v := by
  obtain ⟨x,hx⟩ := hC.point
  obtain ⟨K,hK⟩ := hC.base hx
  let H₀ := (ι → A) ⧸ K
  let u := QuotientGroup.mk' K
  have hu : ∀ z, z ∈ C ↔ u x = u z := fun z => (hK z).trans QuotientGroup.eq.symm
  obtain ⟨i,hi⟩ := thin_coord hu hC.point hD
  have hc : (0:ℝ) < Fintype.card H₀ := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  have e := congrArg (‖·‖) (coset_fourier f u C (u x) hu)
  rw [norm_mul,Complex.norm_natCast] at e
  rw [← e]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ χ ∈ chars H₀, p^(Fintype.card ι - 1) * ‖localFT u f χ i‖ := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul,RCLike.norm_conj,char_abs,one_mul,norm_prod,← prod_erase_mul _ _ (mem_univ i)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [prod_const,card_erase_of_mem (mem_univ i),card_univ] using
        (prod_le_prod₀ (s:=univ.erase i) (fun j _ => norm_nonneg (localFT u f χ j))
          (fun j _ => localFT_bound h u χ j))
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (localFT_L1 h u i hv hd hi)
        (pow_nonneg hp (Fintype.card ι-1))).trans_eq
      ring

end
end EHWindow
