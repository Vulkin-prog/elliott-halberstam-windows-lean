module

public import Windows.Tuples
public import Windows.Exceptional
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
variable {q k d' N J L r : ℕ} {a t w α θ b : ℝ}

/-! # The combinatorial factor on regular moduli -/

def coeffBox (α : ℝ) (L : ℕ) := ⌊Real.exp ((L:ℝ)^α)⌋₊

def cutoffC (θ : ℝ) (L q : ℕ) := X L / q * Real.exp (-(L:ℝ)^θ)

theorem cutoffC_nn (θ : ℝ) (L q : ℕ) : 0 ≤ cutoffC θ L q :=
  mul_nonneg (div_nonneg (X_pos _).le (Nat.cast_nonneg _)) (Real.exp_pos _).le

theorem box_le (α : ℝ) (L : ℕ) : (coeffBox α L : ℝ) ≤ Real.exp ((L:ℝ)^α) :=
  Nat.floor_le (Real.exp_pos _).le

theorem log_fourth {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * Real.log (L:ℝ)^4 ≤ (L:ℝ)^σ := by
  filter_upwards [eventually_log 1,log_le_power (show 0 < σ/4 by positivity) (|C|+1)]
    with L hL h
  have hn : 0 ≤ Real.log (L:ℝ) := by linarith
  have hc : C ≤ (|C|+1)^4 := (le_abs_self _).trans ((le_add_of_nonneg_right
    zero_le_one).trans (le_self_pow₀ (by linarith [abs_nonneg C]) (by decide)))
  have he := pow_le_pow_left₀ (mul_nonneg (by positivity) hn) h 4
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg L),show σ/4*(4:ℕ) = σ by norm_num] at he
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans he

theorem two_exp : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]

theorem exp_pow_bound {x c : ℝ} (hx : 0 ≤ x) (h : x ≤ Real.exp c) (k : ℕ) :
    x^k ≤ Real.exp (k*c) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hx h k

theorem τ_regular (hq : 0 < q) (hR : Regular L q) (hl : 1 ≤ Real.log (L:ℝ)) :
    τ q ≤ Real.exp (3*Real.log (L:ℝ)^4) := by
  refine (τ_le_omega q).trans ((exp_pow_bound (by norm_num) two_exp _).trans
    (Real.exp_le_exp.mpr ?_))
  have hn : (Ω q:ℝ) ≤ (Ω q.totient:ℝ)+1 := by exact_mod_cast omega_le_totient hq
  unfold Regular at hR
  linarith [one_le_pow₀ (n:=4) hl]

theorem expense_bound (hJ : 1 ≤ J) (d : ℕ) : expense J d ≤ (2*J)^d := by
  have he : d+1 ≤ 2^d := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; omega
  calc
    _ ≤ ∑ _k ∈ range (d+1), J^d := sum_le_sum fun k hk =>
      (Nat.choose_le_pow J k).trans (Nat.pow_le_pow_right hJ
        (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ ≤ _ := by
      rw [sum_const,card_range,smul_eq_mul,mul_pow]
      exact Nat.mul_le_mul_right _ he

theorem relation_count_bound (hq : 0 < q) (hR : Regular L q) (ha : 1 ≤ a)
    (hl : 1 ≤ Real.log (L:ℝ)) (hw : 3*Real.log (L:ℝ)^4 ≤ a) (hn : (N:ℝ) ≤ Real.exp a)
    (r : ℕ) :
    ((2 * relationCount (Slots r) q N : ℕ):ℝ) ≤ Real.exp ((2+6*r)*a) := by
  have hp := Real.exp_pos a
  have ht := (τ_regular hq hR hl).trans (Real.exp_le_exp.mpr hw)
  have he : 2*(N:ℝ)+1 ≤ Real.exp (3*a) := by
    rw [show 3*a = 2*a+a by ring,Real.exp_add]
    have h₃ : 3 ≤ Real.exp (2*a) := by linarith [Real.add_one_le_exp (2*a)]
    have h₁ : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by linarith)
    nlinarith
  unfold relationCount
  rw [slots_card]
  push_cast
  change _ ≤ _
  refine (mul_le_mul (two_exp.trans (Real.exp_le_exp.mpr ha)) (mul_le_mul
    (exp_pow_bound (by positivity) he (2*r)) ht (τ_nn _) (Real.exp_pos _).le)
    (mul_nonneg (by positivity) (τ_nn _)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem expense_regular (hq : 0 < q) (hR : Regular L q) (ha : 1 ≤ a)
    (hl : 1 ≤ Real.log (L:ℝ)) (hw : 3*Real.log (L:ℝ)^4 ≤ a) (hn : (N:ℝ) ≤ Real.exp a)
    (r : ℕ) :
    (expense (relationCount (Slots r) q N) (2*r*Ω q.totient):ℝ) ≤
      Real.exp ((2+6*r)*(4*r)*Real.log (L:ℝ)^4*a) := by
  have hj : 1 ≤ relationCount (Slots r) q N := by
    have hc : 0 < q.divisors.card := card_pos.mpr
      ⟨q,Nat.mem_divisors.mpr ⟨dvd_refl q,hq.ne'⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hc
  refine (Nat.cast_le.mpr (expense_bound hj _)).trans ?_
  rw [Nat.cast_pow]
  apply (exp_pow_bound (by positivity) (relation_count_bound hq hR ha hl hw hn r) _).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have ha' : 0 ≤ a := by linarith
  have he := mul_le_mul_of_nonneg_right hR (show 0 ≤ 2*(r:ℝ)*((2+6*r)*a) by positivity)
  linarith

theorem choices_regular (hq : 0 < q) (hR : Regular L q) (ha : 1 ≤ a)
    (hn : (N:ℝ) ≤ Real.exp a) (θ : ℝ) :
    √(choices q N (cutoffC θ L q)) * √(q:ℝ) ≤
      root L * Real.exp (Real.log (L:ℝ)^4*a - (L:ℝ)^θ/2) := by
  have hn' : 0 ≤ choices q N (cutoffC θ L q) :=
    mul_nonneg (by positivity) (cutoffC_nn ..)
  have he : (N:ℝ)^Ω q.totient ≤ Real.exp (2*Real.log (L:ℝ)^4*a) :=
    (exp_pow_bound (by positivity) hn _).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hR (by linarith)))
  have hp := X_pos L
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply le_of_sq_le_sq _ (mul_nonneg (root_pos _).le (Real.exp_pos _).le)
  rw [mul_pow,mul_pow,Real.sq_sqrt hn',Real.sq_sqrt (Nat.cast_nonneg _),root_sq,
    ← Real.exp_natCast_mul]
  unfold choices
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (cutoffC_nn θ L q))
    hq'.le).trans_eq
  unfold cutoffC
  rw [show (↑(2:ℕ):ℝ)*(Real.log (L:ℝ)^4*a - (L:ℝ)^θ/2) =
    2*Real.log (L:ℝ)^4*a + -(L:ℝ)^θ by push_cast; ring,Real.exp_add]
  field_simp

def price (r k : ℕ) : ℝ := (2+6*r)*(4*r) + 1 + 3*k

theorem price_pos (r k : ℕ) : 0 < price r k := by unfold price; positivity

theorem cost_raw (hq : 0 < q) (hR : Regular L q) (ha : 1 ≤ a)
    (hl : 1 ≤ Real.log (L:ℝ)) (hw : 3*Real.log (L:ℝ)^4 ≤ a) (hn : (N:ℝ) ≤ Real.exp a)
    (θ : ℝ) (r k : ℕ) :
    relationLoss r q N (cutoffC θ L q) * √(q:ℝ) * τ q^k ≤
      root L * Real.exp (price r k * Real.log (L:ℝ)^4*a - (L:ℝ)^θ/2) := by
  rw [relationLoss,mul_assoc _ (Real.sqrt (choices ..))]
  refine (mul_le_mul (mul_le_mul (expense_regular hq hR ha hl hw hn r)
    (choices_regular hq hR ha hn θ) (by positivity) (Real.exp_pos _).le)
    (exp_pow_bound (τ_nn _) (τ_regular hq hR hl) k) (pow_nonneg (τ_nn _) _)
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (root_pos _).le (Real.exp_pos _).le))).trans ?_
  rw [mul_left_comm _ (root L),mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (root_pos _).le
  unfold price
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 3*(k:ℝ) * Real.log (L:ℝ)^4 by positivity)]

/-- The factor 1/3 can be replaced by any positive number below 1/2. -/
theorem cost_exponential (hα : 0 < α) (hθ : α < θ) (r k : ℕ) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ L : ℕ in atTop, ∀ q : ℕ, 0 < q → Regular L q →
      relationLoss r q (coeffBox α L) (cutoffC θ L q) * √(q:ℝ) * τ q^k ≤
        root L * Real.exp (-c * (L:ℝ)^θ) := by
  filter_upwards [eventually_log 1,eventually_real 1,log_fourth hα 3,
    log_fourth (sub_pos.mpr hθ) (price r k / (1/2-c))] with L hl h1 hw he q hq hR
  have ha := Real.one_le_rpow h1 hα.le
  refine (cost_raw hq hR ha hl hw (box_le α L) θ r k).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (root_pos _).le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (1:ℝ)/2-c)] at he
  have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (Nat.cast_nonneg L) α)
  rw [mul_right_comm _ (1/2-c),← Real.rpow_add (by linarith : 0 < (L:ℝ)),
    sub_add_cancel] at h
  linarith

end
end EHWindow
