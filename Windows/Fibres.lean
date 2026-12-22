module

public import Windows.Distinct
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

open scoped ArithmeticFunction.Omega
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommGroup A] [Fintype A]
variable {q L r N : ℕ} {R D b α θ c : ℝ}

/-! # The direct bound of §12 and the prime conductor example of §13 -/

theorem Thin.card_le {E : Finset (ι → A)} (he : Thin D E) :
    (E.card:ℝ) ≤ (Fintype.card A:ℝ)^(Fintype.card ι - 1)*D := by
  obtain ⟨i,hi⟩ := he
  let f := fun x => if x ∈ E then (1:ℝ) else 0
  have hh (x : ι → A) : ∑ a : A, f (x * Pi.mulSingle (M:=fun _ => A) i a) ≤ D := by
    simpa only [f,sum_boole] using hi x
  have hu := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [sum_comm] at hu
  have hw (a : A) : ∑ x, f (x * Pi.mulSingle (M:=fun _ => A) i a) = (E.card:ℝ) := by
    refine (Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle (M:=fun _ => A) i a)) f).trans ?_
    simp [f]
  simp only [hw,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow] at hu
  have hp := Fintype.card_pos (α:=A)
  have hn := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ)<_)
  rwa [← mul_assoc,← pow_succ',Nat.sub_add_cancel hn]

theorem Thin.union_card {T : Finset (Finset (ι → A))} (h : ∀ E ∈ T, Thin D E) :
    ((T.biUnion id).card:ℝ) ≤
      T.card*((Fintype.card A:ℝ)^(Fintype.card ι - 1)*D) := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun E hE => (h E hE).card_le)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem count_le_expense (hq : 3 ≤ q) (hr : 0 < r) (J : ℕ) :
    J ≤ expense J (2*r*Ω q.totient)^2 := by
  have ht := Nat.totient_pos.mpr (by omega : 0 < q)
  have hn : q.totient ≠ 1 := by rw [Ne, Nat.totient_eq_one_iff]; omega
  have hp := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1 < q.totient)
  have hd : 1 ≤ 2*r*Ω q.totient := Nat.mul_pos (by omega) hp
  have h : J ≤ expense J (2*r*Ω q.totient) := by
    simpa only [Nat.choose_one_right,expense] using single_le_sum (f:=J.choose) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 1 < 2*r*Ω q.totient+1))
  exact h.trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) _)

theorem direct_count (hq : 3 ≤ q) (hr : 0 < r) (N : ℕ) (hR : 0 ≤ R) :
    ((Mix.mask r q N R).card:ℝ) ≤ (q:ℝ)^(2*r-1)*relationLoss r q N R^2 := by
  let : NeZero q := ⟨by omega⟩
  have hd : 0 ≤ choices q N R := by unfold choices; positivity
  have hh := Thin.union_card (T:=forbidden (Slots r) q N R)
    (fun _ h => (forbidden_thin h).2)
  rw [slots_card,card_DC] at hh
  unfold Mix.mask
  refine hh.trans ?_
  rw [relationLoss,mul_pow,Real.sq_sqrt hd,← mul_assoc,← mul_assoc,mul_comm _ (_^(_-1))]
  have hn := (forbidden_card (Slots r) q N R).trans (count_le_expense hq hr _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (φ_nn q) (φ_le q) _) (by exact_mod_cast hn)
    (by positivity) (by positivity)) hd

theorem excluded_fibres (hα : 0 < α) (hθ : α < θ) (hr : 0 < r) (hc : c < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ q : ℕ, 3 ≤ q → Regular L q →
      ((Mix.badTuples r α θ L q).card:ℝ) ≤
        (q:ℝ)^(2*r-2)*X L*Real.exp (-c*(L:ℝ)^θ) := by
  filter_upwards [cost_exponential hα hθ r 0 (show c/2 < 1/2 by linarith)]
    with L he q hq hR
  have hh := he q (by omega) hR
  rw [pow_zero,mul_one] at hh
  have hu := pow_le_pow_left₀ (mul_nonneg (relationLoss_nn ..) (Real.sqrt_nonneg _)) hh 2
  rw [mul_pow,mul_pow,root_sq,Real.sq_sqrt (Nat.cast_nonneg _),← Real.exp_natCast_mul,
    show (↑(2:ℕ):ℝ)*(-(c/2)*(L:ℝ)^θ) = -c*(L:ℝ)^θ by push_cast; ring] at hu
  refine (direct_count hq hr (coeffBox α L) (cutoffC_nn θ L q)).trans ?_
  rw [show 2*r-1 = 2*r-2+1 by omega,pow_succ,mul_assoc,mul_comm (q:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem prim_prime_count (hp : q.Prime) :
    ((prim q).card:ℝ) = (q:ℝ)-2 := by
  let : NeZero q := ⟨hp.ne_zero⟩
  have h := conductor_count (q:=q)
  have he := conductor_count (q:=1)
  simp only [Nat.divisors_one,sum_singleton,φ_one] at he
  rw [hp.divisors,sum_insert (by simpa using hp.ne_one.symm),sum_singleton,he,φ,
    Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at h
  linarith

theorem primitive_free [NeZero q] (r N : ℕ) (x : Slots r → DC q) (hR : R < 1) :
    FreeOfRelations N R x := by
  intro u _
  exact hR.trans_le (by exact_mod_cast (Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero (charProduct u x))))

theorem kept_count [NeZero q] (r qN : ℕ) (R : ℝ) :
    ((kept r q qN R).card:ℝ) ≤ ((prim q).card:ℝ)^(2*r) ∧
    ((prim q).card:ℝ)^(2*r) ≤ ((kept r q qN R).card:ℝ) + ((Mix.mask r q qN R).card:ℝ) := by
  let S := Fintype.piFinset (fun _ : Slots r => prim q)
  have he : (S.card:ℝ) = ((prim q).card:ℝ)^(2*r) := by
    unfold S
    rw [Fintype.card_piFinset,prod_const,card_univ,slots_card,Nat.cast_pow]
  have hl : kept r q qN R ⊆ S := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_prim.mpr ((mem_kept.mp hx).1 i)
  have hu : S ⊆ kept r q qN R ∪ Mix.mask r q qN R := by
    intro x hx
    by_cases hm : x ∈ Mix.mask r q qN R
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_kept.mpr ⟨fun i => mem_prim.mp (Fintype.mem_piFinset.mp hx i),
        (free_iff x).mpr (by simpa only [Mix.mask,mem_biUnion] using hm)⟩)
  rw [← he]
  exact ⟨Nat.cast_le.mpr (card_le_card hl),by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le ..))⟩

/-- Uniform version of the last example of §13 for every fixed moment. -/
theorem prime_conductor (hα : 0 < α) (hθ : α < θ) (hr : 0 < r) (hc : c < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ q : ℕ, q.Prime → 3 ≤ q → Regular L q →
      (q-2:ℝ)^(2*r) - (q:ℝ)^(2*r-2)*X L*Real.exp (-c*(L:ℝ)^θ) ≤
        ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ∧
      ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ≤ (q-2:ℝ)^(2*r) := by
  filter_upwards [excluded_fibres hα hθ hr hc] with L he q hp hq hR
  let : NeZero q := ⟨hp.ne_zero⟩
  have hh := kept_count (q:=q) r (coeffBox α L) (cutoffC θ L q)
  rw [prim_prime_count hp] at hh
  exact ⟨sub_le_iff_le_add.mpr (hh.2.trans (add_le_add le_rfl (he q hq hR))),hh.1⟩

theorem retained_large (hb : Admissible b) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ retained b L, 4 ≤ (q:ℝ) ∧ C*X L ≤ (q:ℝ)^2 := by
  filter_upwards [(tends_Xpow (by linarith [hb.d_pos] : 0 < 1/2+d b/4)).eventually
    (eventually_ge_atTop 4),(tends_Xpow (half_pos hb.d_pos)).eventually (eventually_ge_atTop C)]
    with L he hL q hq
  have hh := (mem_filter.mp hq).2.1.le
  refine ⟨he.trans hh,le_trans ?_ (pow_le_pow_left₀ (low_pos ..).le hh 2)⟩
  refine (mul_le_mul_of_nonneg_right hL (X_pos L).le).trans_eq ?_
  unfold low
  rw [← Real.rpow_mul_natCast (X_pos _).le,← Real.rpow_add_one (X_pos _).ne']
  push_cast
  ring_nf

theorem retained_prime_count (hb : Admissible b) (hα : 0 < α) (hθ : α < θ)
    (hr : 0 < r) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ retained b L, q.Prime →
      (q:ℝ)^(2*r)/2^(2*r+1) ≤ ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ∧
      ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ≤ (q:ℝ)^(2*r) := by
  filter_upwards [prime_conductor hα hθ hr zero_lt_one,retained_large hb (2^(2*r+1))]
    with L he hL q hq hp
  obtain ⟨h4,hx⟩ := hL q hq
  have h3 : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith)
  obtain ⟨hl,hu⟩ := he q hp h3 (mem_filter.mp hq).2.2
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one] at hl
  refine ⟨le_trans ?_ hl,hu.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  have ht := pow_le_pow_left₀ (by positivity) (show (q:ℝ)/2 ≤ (q:ℝ)-2 by linarith) (2*r)
  rw [div_pow] at ht
  have hh : (q:ℝ)^(2*r-2)*X L ≤ (q:ℝ)^(2*r) / 2^(2*r+1) := by
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (X L)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (q:ℝ)^(2*r-2))).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2*r)])
  rw [pow_succ (2:ℝ)] at hh ⊢
  linarith [show (q:ℝ)^(2*r)/(2^(2*r)*2) = ((q:ℝ)^(2*r)/2^(2*r))/2 by ring]

end
end EHWindow
