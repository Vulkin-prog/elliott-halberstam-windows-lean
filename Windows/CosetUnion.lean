module

public import Windows.FourierCoset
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

/-! # The union bound in Lemma 8.1

Simultaneous induction for the part of a coset covered by a family and the
part left over. Only the latter needs a bound on the ambient coset.
-/

def expense (J d : ℕ) : ℕ := ∑ k ∈ range (d+1), J.choose k

theorem expense_one (J d : ℕ) : 1 ≤ expense J d := by
  simpa only [Nat.choose_zero_right,expense] using
    (single_le_sum (f:=J.choose) (fun _ _ => Nat.zero_le _) (show 0 ∈ range (d+1) by simp))

theorem expense_mono {J J' d d' : ℕ} (hj : J ≤ J') (hd : d ≤ d') :
    expense J d ≤ expense J' d' := by
  apply (sum_le_sum (s:=range (d+1)) (fun k _ => Nat.choose_le_choose k hj)).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hd)) fun _ _ _ => Nat.zero_le _

theorem expense_succ (J d : ℕ) :
    expense (J+1) (d+1) = expense J (d+1) + expense J d := by
  unfold expense
  rw [sum_range_succ',sum_range_succ' (n:=d+1) (f:=Nat.choose J)]
  simp only [Nat.choose_succ_succ,sum_add_distrib,Nat.choose_zero_right,Nat.succ_eq_add_one]
  omega

def cosetBound (f : A → ℂ) (B : ℝ) (C : Finset A) : Prop :=
  ∀ E ⊆ C, Coset E → ‖∑ x ∈ E, f x‖ ≤ B

omit [Fintype A] in
theorem cosetBound.mono {f : A → ℂ} {B : ℝ} {C E : Finset A}
    (h : cosetBound f B C) (hE : E ⊆ C) : cosetBound f B E :=
  fun _ hs hc => h _ (hs.trans hE) hc

variable [DecidableEq A] in
omit [Fintype A] [CommGroup A] in
theorem union_split (C E T : Finset A) (f : A → ℂ) :
    (∑ x ∈ C ∩ (E ∪ T), f x) = (∑ x ∈ C ∩ T, f x) + ∑ x ∈ (C ∩ E) \ T, f x ∧
    (∑ x ∈ C \ (E ∪ T), f x) = (∑ x ∈ C \ T, f x) - ∑ x ∈ (C ∩ E) \ T, f x := by
  constructor
  · have eq : C ∩ (E ∪ T) = (C ∩ T) ∪ ((C ∩ E) \ T) := by
      ext x; simp only [mem_union,mem_inter,Finset.mem_sdiff]; tauto
    rw [eq,sum_union (by
      rw [Finset.disjoint_left]; intro z; simp only [Finset.mem_sdiff,mem_inter]; tauto)]
  · have eq : C \ T = (C \ (E ∪ T)) ∪ ((C ∩ E) \ T) := by
      ext x; simp only [mem_union,mem_inter,Finset.mem_sdiff]; tauto
    apply eq_sub_iff_add_eq.mpr
    rw [eq,sum_union (by
      rw [Finset.disjoint_left]; intro z; simp only [Finset.mem_sdiff,mem_inter,mem_union]; tauto)]

variable [DecidableEq A] in
omit [Fintype A] in
theorem coset_union_induct {f : A → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (T : Finset (Finset A)) (ht : ∀ E ∈ T, Coset E ∧ cosetBound f B E)
    (C : Finset A) (hc : Coset C) (d : ℕ) (hd : Ω C.card ≤ d) :
    ‖∑ x ∈ C ∩ T.biUnion id, f x‖ ≤ expense T.card d * B ∧
    (cosetBound f B C → ‖∑ x ∈ C \ T.biUnion id, f x‖ ≤ expense T.card d * B) := by
  have one (J n : ℕ) : B ≤ (expense J n : ℝ)*B := by
    exact le_mul_of_one_le_left hb (by exact_mod_cast expense_one J n)
  induction T using Finset.induction_on generalizing C d with
  | empty =>
    simpa only [Finset.biUnion_empty,inter_empty,Finset.sdiff_empty,sum_empty,norm_zero,card_empty]
      using And.intro (hb.trans (one 0 d))
        (fun h : cosetBound f B C => (h C (Subset.refl _) hc).trans (one 0 d))
  | @insert E T he ih =>
    obtain ⟨ce,be⟩ := ht E (mem_insert_self _ _)
    specialize ih (fun F hF => ht F (mem_insert_of_mem hF))
    rw [biUnion_insert,id_eq,card_insert_of_notMem he]
    by_cases h : C ⊆ E
    · have h' := h.trans (subset_union_left (s₂:=T.biUnion id))
      rw [inter_eq_left.mpr h',Finset.sdiff_eq_empty_iff_subset.mpr h',sum_empty,norm_zero]
      exact ⟨(be C h hc).trans (one _ _),fun _ => hb.trans (one _ _)⟩
    have splitSum := union_split C E (T.biUnion id) f
    rw [splitSum.1,splitSum.2]
    have bound :
        ‖∑ x ∈ (C ∩ E) \ T.biUnion id, f x‖ ≤
          (expense (T.card+1) d : ℝ)*B - (expense T.card d:ℝ)*B := by
      by_cases hn : (C ∩ E).Nonempty
      · have ci := hc.inter ce hn
        have hlt : Ω (C ∩ E).card < d :=
          (ci.depth hc ⟨inter_subset_left,fun hs => h (hs.trans inter_subset_right)⟩).trans_le hd
        cases d with
        | zero => omega
        | succ d =>
          rw [expense_succ,Nat.cast_add,add_mul,add_sub_cancel_left]
          exact (ih _ ci d (Nat.le_of_lt_succ hlt)).2 (be.mono inter_subset_right)
      · rw [not_nonempty_iff_eq_empty.mp hn,Finset.empty_sdiff,sum_empty,norm_zero]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (expense_mono (Nat.le_succ _) le_rfl)) hb)
    obtain ⟨u,w⟩ := ih C hc d hd
    exact ⟨(norm_add_le _ _).trans ((add_le_add u bound).trans_eq (by ring)),
      fun hC => (norm_sub_le _ _).trans ((add_le_add (w hC) bound).trans_eq (by ring))⟩

theorem coset_union {f : ι → A → ℂ} (h : FTBound f p v)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : 0 ≤ D)
    (T : Finset (Finset (ι → A))) (ht : ∀ E ∈ T, Coset E ∧ Thin D E) :
    ‖∑ x ∈ T.biUnion id, ∏ i, f i (x i)‖ ≤
      expense T.card (Fintype.card ι * Ω (Fintype.card A)) *
        (p^(Fintype.card ι - 1) * √D * v) := by
  let B := p^(Fintype.card ι - 1) * √D * v
  have hh : ∀ E ∈ T, Coset E ∧ cosetBound (fun x => ∏ i, f i (x i)) B E := by
    intro E he
    exact ⟨(ht E he).1,fun _ hs hc => one_coset h hp hv hd hc (Thin.mono hs (ht E he).2)⟩
  have h₀ : 0 ≤ B := by unfold B; positivity
  simpa only [B,univ_inter,card_univ,Fintype.card_fun,ArithmeticFunction.cardFactors_pow]
    using (coset_union_induct h₀ T hh univ (univ_coset _) _ le_rfl).1

section DualGroup

variable {M : Type*} [CommMonoid M] [Finite M] [Fintype (MulChar M ℂ)]

omit [Fintype ι] [DecidableEq ι] in
theorem ft_eval {f : ι → MulChar M ℂ → ℂ}
    (h : ∀ i, (∀ a : Mˣ, ‖∑ χ, f i χ * χ a.val‖ ≤ p) ∧ (∑ χ, ‖f i χ‖^2) ≤ v^2) :
    FTBound f p v := by
  refine fun i => ⟨fun η => ?_, (h i).2⟩
  simpa only [ft,MulChar.apply_mulCharEquiv] using (h i).1 (MulChar.mulCharEquiv M ℂ η)

/-- Lemma 8.1. The underlying group is `Mˣ`. For a finite abelian group take
`M` to be that group. For Dirichlet characters take `M = ZMod q`. -/
theorem lemma_8_1 {f : ι → MulChar M ℂ → ℂ}
    (h : ∀ i, (∀ a : Mˣ, ‖∑ χ, f i χ * χ a.val‖ ≤ p) ∧ (∑ χ, ‖f i χ‖^2) ≤ v^2)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : 0 ≤ D)
    (T : Finset (Finset (ι → MulChar M ℂ))) (ht : ∀ E ∈ T, Coset E ∧ Thin D E) :
    ‖∑ x ∈ T.biUnion id, ∏ i, f i (x i)‖ ≤
      expense T.card (Fintype.card ι * Ω (Nat.card Mˣ)) *
        (p^(Fintype.card ι - 1) * √D * v) := by
  simpa only [← Nat.card_eq_fintype_card (α:=MulChar M ℂ),
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity] using coset_union (ft_eval h) hp hv hd T ht

end DualGroup

end
end EHWindow
