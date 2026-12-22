module

public import Windows.SieveKernel
public import Windows.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {P r j ℓ : ℕ} {a U V : ℝ}
variable {q K : ℕ} {S T : Finset ℕ}
variable {A U₀ : Kernel} {f g : ℕ → ℂ} {C : ℝ}

/-! # Finite sesquilinear forms on an interval -/

def len (M : ℕ) (f : ℕ → ℂ) := √(mass (Icc 1 M) f)
def form (M : ℕ) (A : Kernel) (f g : ℕ → ℂ) :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (A m n:ℂ) * f m * conj (g n)

def OpBound (M : ℕ) (A : Kernel) (C : ℝ) :=
  ∀ f g, ‖form M A f g‖ ≤ C * len M f * len M g

theorem len_nn (M : ℕ) (f : ℕ → ℂ) : 0 ≤ len M f := Real.sqrt_nonneg _

@[simp] theorem len_sq (M : ℕ) (f : ℕ → ℂ) :
    len M f ^ 2 = mass (Icc 1 M) f := Real.sq_sqrt (mass_nn _ _)

theorem len_sub (M : ℕ) (f g : ℕ → ℂ) : len M (f-g) ≤ len M f + len M g := by
  have he (u) : len M u = ‖restrictTo (Icc 1 M) u‖ := by
    rw [len,mass_restrict,Real.sqrt_sq (norm_nonneg _)]
  rw [he,he,he]
  exact norm_sub_le (restrictTo _ f) (restrictTo _ g)

theorem project_len (hh : H ∣ M) (D : ℕ) (f : ℕ → ℂ) :
    len M (project D H f) ≤ len M f :=
  Real.sqrt_le_sqrt (project_contractive hh D f)

theorem form_add (M : ℕ) (A B : Kernel) (f g : ℕ → ℂ) :
    form M (A+B) f g = form M A f g + form M B f g := by
  simp only [form,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem form_sub (M : ℕ) (A B : Kernel) (f g : ℕ → ℂ) :
    form M (A-B) f g = form M A f g - form M B f g := by
  simp only [form,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem form_change (M : ℕ) (A : Kernel) (f g u v : ℕ → ℂ) :
    form M A f g - form M A u v = form M A (f-u) g + form M A u (g-v) := by
  simp only [form,Pi.sub_apply,map_sub,mul_sub,sub_mul,sum_sub_distrib]
  ring

theorem form_swap (h : ∀ m n, A m n = A n m) (M : ℕ) (f g : ℕ → ℂ) :
    ‖form M A f g‖ = ‖form M A g f‖ := by
  rw [← Complex.norm_conj (form M A g f)]
  congr 1
  simp only [form,map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by rw [h m n]; ring

theorem form_congr (h : ∀ m ∈ Icc 1 M, ∀ n ∈ Icc 1 M, A m n = U₀ m n)
    (f g : ℕ → ℂ) : form M A f g = form M U₀ f g := by
  exact sum_congr rfl fun m hm => sum_congr rfl fun n hn => by rw [h m hm n hn]

theorem form_mass (M : ℕ) (A : Kernel) (f g : ℕ → ℂ) :
    ‖form M A f g‖ ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |A m n| * ‖f m‖ * ‖g n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_sum_le _ _).trans_eq ?_)
  exact sum_congr rfl fun _ _ => by rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_conj]

theorem OpBound.mono (h : OpBound M A C) (h' : C ≤ B) : OpBound M A B :=
  fun f g => (h f g).trans (by have := len_nn M f; have := len_nn M g; gcongr)

theorem OpBound.add {A' : Kernel} (h : OpBound M A C) (h' : OpBound M A' B) :
    OpBound M (A+A') (C+B) := by
  intro f g
  rw [form_add,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h f g) (h' f g))

theorem schur (hc : 0 ≤ C)
    (hr : ∀ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |A m n| ≤ C)
    (hs : ∀ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M, |A m n| ≤ C) :
    OpBound M A C := by
  intro f g
  let T := Icc 1 M
  have hf : ∑ p ∈ T ×ˢ T, |A p.1 p.2| * ‖f p.1‖^2 ≤ C * mass T f := by
    rw [sum_product,mass,mul_sum]
    exact sum_le_sum fun m hm => by
      dsimp only
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr _ hm) (sq_nonneg _)
  have hg : ∑ p ∈ T ×ˢ T, |A p.1 p.2| * ‖g p.2‖^2 ≤ C * mass T g := by
    rw [sum_product,sum_comm,mass,mul_sum]
    exact sum_le_sum fun n hn => by
      dsimp only
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hs _ hn) (sq_nonneg _)
  have hp := len_nn M f
  have hq := len_nn M g
  refine (form_mass M A f g).trans ?_
  rw [← sum_product']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,len_sq,len_sq]
  refine le_trans ?_ ((mul_le_mul hf hg (sum_nonneg fun _ _ => by positivity)
    (mul_nonneg hc (mass_nn ..))).trans_eq (by unfold T; ring))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))

theorem schur_symm (hc : 0 ≤ C) (h : ∀ m n, A m n = A n m)
    (hr : ∀ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |A m n| ≤ C) : OpBound M A C := by
  apply schur hc hr
  intro n hn
  exact (sum_congr rfl fun m _ => congrArg abs (h m n)).trans_le (hr n hn)

theorem form_off (hc : 0 ≤ C) (h : ∀ n ∈ Icc 1 M, |A n n| ≤ C) (f g : ℕ → ℂ) :
    ‖form M (off A) f g‖ ≤ ‖form M A f g‖ + C * len M f * len M g := by
  let diag : Kernel := fun m n => if m=n then A m m else 0
  have he : off A = A - diag := by
    funext m n
    simp only [off,Pi.sub_apply,diag]
    split <;> simp_all only [sub_self,sub_zero]
  have hs : OpBound M diag C := by
    apply schur_symm hc
    · intro m n
      by_cases he : m=n
      · rw [he]
      simp [diag,he,Ne.symm he]
    intro m hm
    rw [sum_eq_single_of_mem m hm]
    · simpa only [diag,ite_true] using h m hm
    exact fun n _ hn => by simp [diag,hn.symm]
  rw [he,form_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hs f g))

theorem hilbert_schmidt (hc : 0 ≤ C)
    (he : ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |A m n|^2 ≤ C^2) : OpBound M A C := by
  intro f g
  let T := Icc 1 M
  refine (form_mass M A f g).trans ?_
  have hp := len_nn M f
  have hq := len_nn M g
  apply le_of_sq_le_sq _ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq (T ×ˢ T)
    (fun p => |A p.1 p.2|) (fun p => ‖f p.1‖ * ‖g p.2‖)
  simp only [sum_product,← mul_assoc,mul_pow] at h
  have hf : ∑ m ∈ T, ∑ n ∈ T, ‖f m‖^2 * ‖g n‖^2 = len M f ^ 2 * len M g ^ 2 := by
    rw [len_sq,len_sq,mass,mass,sum_mul_sum]
  rw [hf] at h
  exact h.trans ((mul_le_mul_of_nonneg_right he
    (show 0 ≤ len M f^2 * len M g^2 by positivity)).trans_eq (by ring))

end Sieve

end
end EHWindow
