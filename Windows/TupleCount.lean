module

public import Windows.RichModuli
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

/-! # Counting ordered tuples after all the exclusions of §2 -/

/-- Constant coefficients in Lemma 8.1 count the forbidden union. -/
theorem one_ft [NeZero q] (r : ℕ) :
    FTBound (fun (_ : Slots r) (_ : DC q) => (1:ℂ)) (q:ℝ) (√(q:ℝ)) := by
  apply ft_eval
  have hh : (q.totient:ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
  intro i
  constructor
  · intro y
    refine (norm_sum_le _ _).trans ?_
    simpa only [one_mul,DirichletCharacter.unit_norm_eq_one,sum_const,card_univ,card_DC,nsmul_eq_mul,mul_one]
      using hh
  · simpa only [Real.sq_sqrt (Nat.cast_nonneg q),norm_one,one_pow,sum_const,card_univ,
      card_DC,nsmul_eq_mul,mul_one] using hh

def mask (r q N : ℕ) (R : ℝ) := (forbidden (Slots r) q N R).biUnion id

theorem excluded_card [NeZero q] {R : ℝ} (hR : 0 ≤ R) (r N : ℕ) :
    ((mask r q N R).card:ℝ) ≤
      relationLoss r q N R * √(q:ℝ) * (q:ℝ)^(2*r-1) := by
  have hD : 0 ≤ choices q N R := by unfold choices; positivity
  have h := coset_union (one_ft (q:=q) r) (Nat.cast_nonneg q) (Real.sqrt_nonneg _) hD
    (forbidden (Slots r) q N R) (fun _ he => forbidden_thin he)
  simp only [prod_const_one,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,
    slots_card,card_DC] at h
  unfold mask
  exact h.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (expense_mono (forbidden_card _ q N R) le_rfl)) (by positivity)).trans_eq
      (by unfold relationLoss; ring))

theorem root_small (hb : Admissible b) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, root L ≤ c*Q b L := by
  filter_upwards [Xpow_le_Q (by linarith [hb.2] : 0.7 < 1-b),
    le_Xpow (by norm_num : (0:ℝ)<0.2) (1/c) 0] with L hL he
  rw [Real.rpow_zero,mul_one] at he
  rw [← div_le_iff₀' hc,div_eq_inv_mul,← one_div]
  refine (mul_le_mul_of_nonneg_right he (root_pos L).le).trans (le_trans ?_ hL)
  rw [root,Real.sqrt_eq_rpow,← Real.rpow_add (X_pos L)]
  norm_num

def badTuples (r : ℕ) (α θ : ℝ) (L q : ℕ) :=
  mask r q (coeffBox α L) (cutoffC θ L q)

theorem sparse_bad (hb : Admissible b) (hα : 0 < α) (hθ : α < θ)
    (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ upper b L,
      ((badTuples r α θ L q).card:ℝ) ≤ c*Q b L^(2*r) := by
  filter_upwards [cost_exponential hα hθ r 0 (by norm_num : (0:ℝ)<1/2), root_small hb hc]
    with L he hl q hq
  obtain ⟨hu,_,hR⟩ := mem_filter.mp (mem_inter.mp hq).2
  obtain ⟨hp,hq'⟩ := mem_moduli.mp hu
  let : NeZero q := ⟨hp.ne'⟩
  have hh := he q hp hR
  simp only [pow_zero,mul_one,neg_zero,zero_mul,Real.exp_zero] at hh
  unfold badTuples
  refine (excluded_card (q:=q) (cutoffC_nn θ L q) r (coeffBox α L)).trans ?_
  have h := Q_pos b L
  refine (mul_le_mul (hh.trans hl) (pow_le_pow_left₀ (Nat.cast_nonneg q) hq' _)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*r)]

def bigTuples (r : ℕ) (b : ℝ) (L : ℕ) (t a : ℝ) (q : ℕ) :=
  Fintype.piFinset (fun _ : Slots r => tall b L t a q)

def bigFree (r : ℕ) (α θ b : ℝ) (L : ℕ) (t a : ℝ) (q : ℕ) :=
  bigTuples r b L t a q \ badTuples r α θ L q

theorem mem_bigFree {x : Slots r → DC q} :
    x ∈ bigFree r α θ b L t a q ↔
      (∀ i, x i ∈ tall b L t a q) ∧ x ∉ badTuples r α θ L q := by
  simp only [bigFree,bigTuples,Finset.mem_sdiff,Fintype.mem_piFinset]

theorem bigFree_subset [NeZero q] :
    bigFree r α θ b L t a q ⊆ kept r q (coeffBox α L) (cutoffC θ L q) := by
  intro x hx
  obtain ⟨hu,hn⟩ := mem_bigFree.mp hx
  exact mem_kept.mpr ⟨fun i => mem_prim.mp (mem_filter.mp
    (hu i)).1,(free_iff x).mpr (by simpa only [badTuples,mask,mem_biUnion] using hn)⟩

theorem big_count (ha : 0 < a) (hq : q ∈ rich b L t a)
    (he : ((badTuples r α θ L q).card:ℝ) ≤ ((a/4)^(2*r)/2)*Q b L^(2*r)) :
    ((a/4)^(2*r)/2)*Q b L^(2*r) ≤ ((bigFree r α θ b L t a q).card:ℝ) := by
  have hh : ((bigTuples r b L t a q).card:ℝ) ≤
      ((bigFree r α θ b L t a q).card:ℝ) + ((badTuples r α θ L q).card:ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr card_le_card_sdiff_add_card
  have h := Q_pos b L
  have hu := pow_le_pow_left₀ (by positivity) (mem_filter.mp hq).2 (2*r)
  rw [bigTuples,Fintype.card_piFinset,prod_const,card_univ,slots_card,Nat.cast_pow] at hh
  rw [mul_pow] at hu
  linarith

end Mix

end
end EHWindow
