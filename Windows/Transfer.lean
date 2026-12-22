module

public import Windows.Trivial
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


/-! # Equivalence of the two conditions of §6 on any initial interval -/

variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

theorem close_saves {x : ℕ → ℝ} {f g : ℕ → ℝ → ℝ}
    (hx : ∀ L, 0 ≤ x L) (he : Saves x fun L t => |f L t - g L t|) :
    Saves x f ↔ Saves x g := by
  constructor
  · intro hf
    apply (hf.add he (Eventually.of_forall hx)).mono
    exact fun _ _ => Eventually.of_forall fun L t _ => by linarith [neg_le_abs (f L t - g L t)]
  · intro hg
    apply (hg.add he (Eventually.of_forall hx)).mono
    exact fun _ _ => Eventually.of_forall fun L t _ => by linarith [le_abs_self (f L t - g L t)]

theorem gap_saves (b : ℝ) (k : ℝ) :
    Saves X (fun L _ => Q b L * (X L^b * (L:ℝ)^k)) := by
  intro A B _
  filter_upwards [gap_saving (A+k),eventually_gt_atTop 0] with L h hL t _
  rw [← mul_assoc,Q_budget,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (X_pos _).le
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L:ℝ)^k)).trans_eq
  rw [← Real.rpow_add (by positivity),show -(A+k)+k = -A by ring]

theorem root_saves {f : ℕ → ℝ → ℝ} :
    Saves X (fun L t => root L * f L t) ↔ Saves root f := by
  have he (A : ℝ) (L : ℕ) (t : ℝ) :
      root L * f L t ≤ X L * (L:ℝ)^(-A) ↔ f L t ≤ root L*(L:ℝ)^(-A) := by
    rw [← root_mul,mul_assoc,mul_le_mul_iff_right₀ (root_pos _)]
  simp only [Saves,he]

theorem transfer_close (hb : Admissible b) (hV : ∀ᶠ L in atTop, V L ≤ Q b L) :
    Saves X (fun L t => |Dsum b V L t - root L*∑ q ∈ moduli (V L),
      Umax b L t q / φ q|) := by
  intro A B hB
  filter_upwards [max_transfer hb B,hV,gap_saves b (loss B) A B hB,eventually_gt_atTop 0]
    with L ht hv hs hp t h
  have hx := X_pos L
  rw [Dsum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (moduli_sum_le (Q_pos b L).le (moduli_mono hv) (by positivity) ?_) (hs t h)
  intro q hq
  have := moduli_nz hq
  apply le_of_mul_le_mul_left _ (φ_pos (q:=q))
  have hq' := φ_pos (q:=q)
  rw [show ∀ x : ℝ, φ q*|x| = |φ q*x| by intro x; rw [abs_mul,abs_of_pos hq'],
    mul_sub,mul_left_comm (φ q) (root L),mul_div_cancel₀ _ hq'.ne']
  exact ht t (grid_bound hp h) q (moduli_mono hv hq)

theorem divisor_transfer {f g : ℕ → ℝ} {v : ℝ} (hv : v ≤ X L)
    (hL : (2:ℝ) ≤ L) (hf : ∀ q, 0 ≤ f q)
    (hg : ∀ q ∈ moduli v, g q ≤ ∑ r ∈ q.divisors, f r) :
    ∑ q ∈ moduli v, g q / φ q ≤ (∑ q ∈ moduli v, f q / φ q) * (L:ℝ)^(4:ℝ) := by
  let F := fun r => f r / φ r
  let G := fun r => 1 / φ r
  have hp (r : ℕ) (_ : r ∈ moduli v) : 0 ≤ F r := div_nonneg (hf _) (φ_nn _)
  have hp' (r : ℕ) (_ : r ∈ moduli v) : 0 ≤ G r := div_nonneg zero_le_one (φ_nn _)
  have h := sum_convolution_le (Subset.refl _) F G hp hp'
  rw [Real.rpow_ofNat]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (φ_sum_poly hL (moduli_mono hv)) (sum_nonneg hp)))
  refine sum_le_sum fun q hq => ?_
  apply (div_le_div_of_nonneg_right (hg q hq) (φ_nn q)).trans
  rw [sum_div]
  refine sum_le_sum fun r hr => ?_
  have hq' := (mem_moduli.mp hq).1
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
  have he := φ_mul_le r (q/r)
  rw [hm] at he
  have : NeZero r := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
  have : NeZero (q/r) := ⟨right_ne_zero_of_mul (hm.symm ▸ hq'.ne' : r*(q/r) ≠ 0)⟩
  unfold F G
  rw [div_mul_div_comm,mul_one]
  exact div_le_div_of_nonneg_left (hf _) (mul_pos φ_pos φ_pos) he

theorem weighted_iff_primitive (hb : Admissible b) (hV : ∀ᶠ L in atTop, V L ≤ Q b L) :
    Weighted b V ↔ primitiveTest b (fun L => moduli (V L)) := by
  have he := (close_saves (fun L => (X_pos L).le) (transfer_close hb hV)).trans root_saves
  refine he.trans ?_
  unfold primitiveTest
  constructor
  · intro h
    apply (h.poly 4).mono
    intro B _
    filter_upwards [hV,eventually_real 2] with L hv hl t _
    refine divisor_transfer (hv.trans (Q_le_X hb _)) hl (Umax_nn b L t) fun q hq => ?_
    have := moduli_nz hq
    exact Pmax_le ..
  · intro h
    apply (h.poly 4).mono
    intro B _
    filter_upwards [hV,eventually_real 2] with L hv hl t _
    exact divisor_transfer (hv.trans (Q_le_X hb _)) hl (Pmax_nn b L t)
      fun q _ => Umax_le ..

theorem weighted_iff_pair (hb : Admissible b) :
    Weighted b (Q b) ↔ pairTest b (fun L => moduli (Q b L)) :=
  (weighted_iff_primitive hb (Eventually.of_forall fun _ => le_rfl)).trans
    (pair_iff_primitive hb (Eventually.of_forall fun _ => Subset.refl _)).symm

end
end EHWindow
