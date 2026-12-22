module

public import Windows.Divisors
public import Windows.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Transferring savings between positive integral moments

Adjacent moments suffice, in both directions. The analytic input in this
file is kept explicit as a pointwise divisor bound on the primitive sums. -/

variable {b t U : ℝ} {S : ℕ → Finset ℕ} {L k : ℕ}

def root (L : ℕ) := Real.sqrt (X L)
theorem root_pos (L : ℕ) : 0 < root L := Real.sqrt_pos.mpr (X_pos L)
@[simp] theorem root_sq (L : ℕ) : (root L)^2 = X L := Real.sq_sqrt (X_pos L).le
@[simp] theorem root_mul (L : ℕ) : root L * root L = X L := by rw [← sq,root_sq]

def PolyGrid (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ d : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, M L t ≤ (L:ℝ)^d

def SmallGrid (M : ℕ → ℝ → ℝ) : Prop := Saves (fun _ => 1) M

theorem small_of_sq {M N D : ℕ → ℝ → ℝ} (hd : PolyGrid D) (hn : SmallGrid N)
    (h₀ : ∀ L t, 0 ≤ N L t)
    (hs : ∀ L t, M L t ^ 2 ≤ N L t * D L t) : SmallGrid M := by
  intro A B hB
  obtain ⟨d,h⟩ := hd B hB
  filter_upwards [h,hn (2*A+d) B hB,eventually_real 1] with L hL hN h1 t ht
  have hp : 0 < (L:ℝ) := by linarith
  rw [one_mul]
  have hn' := hN t ht
  rw [one_mul] at hn'
  apply le_of_sq_le_sq _ (by positivity)
  refine (hs L t).trans ?_
  refine (mul_le_mul_of_nonneg_left (hL t ht) (h₀ L t)).trans ?_
  refine (mul_le_mul_of_nonneg_right hn' (Real.rpow_pos_of_pos hp d).le).trans_eq ?_
  rw [sq,← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  ring

def pnorm (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := Pmax b L t q / root L

theorem Pmax_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ Pmax b L t q := maxNorm_nn _

theorem pnorm_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ pnorm b L t q :=
  div_nonneg (Pmax_nn ..) (root_pos L).le

def M (b : ℝ) (S : ℕ → Finset ℕ) (k L : ℕ) (t : ℝ) :=
  ∑ q ∈ S L, pnorm b L t q ^ k / φ q

theorem M_nn (b : ℝ) (S : ℕ → Finset ℕ) (k L : ℕ) (t : ℝ) : 0 ≤ M b S k L t :=
  sum_nonneg fun q _ => div_nonneg (pow_nonneg (pnorm_nn ..) _) (φ_nn q)

theorem M_logconvex (b : ℝ) (S : ℕ → Finset ℕ) (k L : ℕ) (t : ℝ) :
    M b S (k+1) L t ^ 2 ≤ M b S k L t * M b S (k+2) L t := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => div_nonneg
    (pow_nonneg (pnorm_nn ..) _) (φ_nn q)) (fun q _ => div_nonneg
    (pow_nonneg (pnorm_nn ..) _) (φ_nn q)) (fun q _ => le_of_eq ?_)
  rw [div_pow,div_mul_div_comm,← pow_add,← pow_mul,sq (φ q),show (k+1)*2=k+(k+2) by omega]

/-- Pointwise input corresponding to (6.3), with the constant absorbed. -/
def PrimitiveBound (b : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ d : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B,
    ∀ q ∈ moduli (Q b L), Pmax b L t q ≤ τ q * root L * (L:ℝ)^d

theorem M_poly (hb : Admissible b) (hp : PrimitiveBound b)
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) (k : ℕ) : PolyGrid (M b S k) := by
  intro B hB
  obtain ⟨c,hc⟩ := hp B hB
  let n : ℕ := 2^(k+1)
  refine ⟨2*(n:ℝ)+c*k,?_⟩
  filter_upwards [hc,hs,eventually_real 2] with L hL hS h2 t ht
  have hl : 0 < (L:ℝ) := by linarith
  have hx : 1 ≤ X L := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have he := φ_τ_moment hx (hS.trans (moduli_mono (Q_le_X hb L))) k
  rw [log_X] at he
  rw [Real.rpow_add hl,Real.rpow_mul_natCast hl.le,Real.rpow_mul_natCast hl.le,Real.rpow_two]
  calc
    _ ≤ ∑ q ∈ S L, (τ q ^ k / φ q) * ((L:ℝ)^c)^k := by
      refine sum_le_sum fun q hq => ?_
      have hn : pnorm b L t q ≤ τ q * (L:ℝ)^c := by
        rw [pnorm,div_le_iff₀ (root_pos _),mul_right_comm]
        exact hL t ht q (hS hq)
      rw [div_mul_eq_mul_div,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (pnorm_nn ..) hn _) (φ_nn _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_pow_left₀ (by positivity)
        (show 1+(L:ℝ) ≤ (L:ℝ)^2 by nlinarith) n)) (by positivity)

theorem moment_step (h : ∀ k, PolyGrid (M b S k)) (k : ℕ) :
    SmallGrid (M b S (k+1)) ↔ SmallGrid (M b S (k+2)) := by
  refine ⟨fun h₁ => small_of_sq (h (k+3)) h₁ (M_nn b S _) (M_logconvex b S (k+1)),
    fun h₂ => small_of_sq (h k) h₂ (M_nn b S _) (fun L t => ?_)⟩
  rw [mul_comm]
  exact M_logconvex b S k L t

theorem M_iff (h : ∀ k, PolyGrid (M b S k)) (hk : 0 < k) :
    SmallGrid (M b S 1) ↔ SmallGrid (M b S k) := by
  induction k, hk using Nat.le_induction with
  | base => exact Iff.rfl
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ k => exact ih.trans (moment_step h k)



def primitiveTest (b : ℝ) (S : ℕ → Finset ℕ) :=
  Saves root (fun L t => ∑ q ∈ S L, Pmax b L t q / φ q)

def completeTest (b : ℝ) (S : ℕ → Finset ℕ) (r : ℕ) :=
  Saves (fun L => X L ^ r) (fun L t => ∑ q ∈ S L, Pmax b L t q ^ (2*r) / φ q)

theorem M_unnormalized (b : ℝ) (S : ℕ → Finset ℕ) (k : ℕ) :
    SmallGrid (M b S k) ↔
      Saves (fun L => root L ^ k) (fun L t => ∑ q ∈ S L, Pmax b L t q ^ k / φ q) := by
  have he (L : ℕ) (t : ℝ) (A : ℝ) :
      M b S k L t ≤ 1 * (L:ℝ)^(-A) ↔
      ∑ q ∈ S L, Pmax b L t q ^ k / φ q ≤ root L ^ k * (L:ℝ)^(-A) := by
    have hu : M b S k L t = (∑ q ∈ S L, Pmax b L t q ^ k / φ q) / root L ^ k := by
      rw [M,sum_div]
      refine sum_congr rfl fun q _ => ?_
      rw [pnorm,div_pow,div_right_comm]
    rw [hu,one_mul,div_le_iff₀ (pow_pos (root_pos L) k),mul_comm]
  unfold SmallGrid Saves
  simp only [he]

theorem M_first (b : ℝ) (S : ℕ → Finset ℕ) :
    SmallGrid (M b S 1) ↔ primitiveTest b S := by
  simpa only [primitiveTest,pow_one] using M_unnormalized b S 1

theorem M_even (b : ℝ) (S : ℕ → Finset ℕ) (r : ℕ) :
    SmallGrid (M b S (2*r)) ↔ completeTest b S r := by
  simpa only [completeTest,pow_mul (root _) 2,root_sq] using M_unnormalized b S (2*r)

/-- Lemma 7.1 with the pointwise estimate as input. -/
theorem moments_of_bound (hb : Admissible b) (hp : PrimitiveBound b)
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) {r : ℕ} (hr : 0 < r) :
    primitiveTest b S ↔ completeTest b S r :=
  (M_first b S).symm.trans ((M_iff (M_poly hb hp hs) (by omega : 0 < 2*r)).trans (M_even b S r))

theorem pair_of_bound (hb : Admissible b) (hp : PrimitiveBound b)
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    primitiveTest b S ↔ pairTest b S := by
  apply Iff.trans _ (pair_iff_square hb hs).symm
  simpa only [completeTest,squareTest,mul_one,pow_one] using
    moments_of_bound hb hp hs (show 0 < 1 by decide)

end
end EHWindow
