import Moments.Powered
import Moments.Comparison

noncomputable section
open Finset
namespace Moments

open Real
variable {V : Type} [Fintype V]

def energy (z : V → ℝ) := ∑ v, z v ^ 2
def overlap (s : Sites V) (z : V → ℝ) := ∑ v, s.w v * |z v|
def boost (s : Sites V) (C : ℝ) (z : V → ℝ) (t : ℝ) :=
  C*t*overlap s z + t^2*energy z

def Supported (s : Sites V) (z : V → ℝ) (P : ℝ) :=
  ∀ v, P < s.deg v → z v = 0

lemma energy_nn (z : V → ℝ) : 0 ≤ energy z := sum_nonneg (fun _ _ => sq_nonneg _)
lemma overlap_nn (s : Sites V) (z : V → ℝ) : 0 ≤ overlap s z :=
  sum_nonneg (fun v _ => mul_nonneg (s.wp v).le (abs_nonneg _))

variable {s : Sites V} {P : ℝ} {z : V → ℝ}

lemma price_dot (hz : Supported s z P) (hP : 0 ≤ P) : Price s P (dot univ z) := by
  let a := univ.filter fun v => (s.deg v:ℝ) ≤ P
  have he : dot univ z = fun x => ∑ v ∈ a, z v*x v := by
    ext x
    apply (sum_subset (subset_univ _) ?_).symm
    intro v hv hm
    have h : P < s.deg v := lt_of_not_ge (fun he => hm (mem_filter.mpr ⟨hv,he⟩))
    rw [hz v h,zero_mul]
  rw [he]
  exact Price.local_sum a (fun v u => z v*u) hP fun v hv => (mem_filter.mp hv).2

lemma scaled_charge (s : Sites V) (C : ℝ) (z : V → ℝ) {u t : ℝ} (hu : |u| = t) :
    charge s C univ (fun v => u*z v) = boost s C z t := by
  unfold charge boost overlap energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [levy,abs_mul,hu,mul_pow,← sq_abs u,hu]
  ring

lemma dot_shift (u : ℝ) (z a : V → ℝ) :
    u * dot univ z a = dot univ (fun v => u*z v) a := by
  simp only [dot,mul_sum,mul_assoc]

def markedCost (U : ℝ) (k : ℕ) (t : ℝ) := 2 * U * powerCost k t

lemma markedCost_nn {U : ℝ} (hU : 0 ≤ U) (k : ℕ) (t : ℝ) : 0 ≤ markedCost U k t :=
  mul_nonneg (by positivity) (powerCost_nonneg _ _)

variable {Ω Γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [DecidableEq V]
  {X : Ω → V → ℝ} {Y : Γ → V → ℝ} {U D C A b : ℝ}
  {a : Finset V} {f : (V → ℝ) → ℝ} {t : ℝ} {k : ℕ}

theorem Control.marked (h : Control s X C a f A b) (hC : 0 ≤ C)
    (cmp : Comparison s D U Y X) (hz : Supported s z P) (hP : 0 ≤ P)
    (ht : 0 < t) (hr : A + 2*k*P ≤ D) :
    av (fun x => f (Y x) * dot univ z (Y x) ^ (2*k)) ≤
      markedCost U k t * exp (b + boost s C z t) := by
  have he := h.cost.multiply ((price_dot hz hP).power (2*k))
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  refine le_trans (cmp.transfer (he.weaken hr)
    (fun x => mul_nonneg (h.pos x) (even_nonneg ..))) ?_
  rw [markedCost,show 2*U*powerCost k t*exp (b+boost s C z t) =
    U*(2*powerCost k t*exp (b+boost s C z t)) by ring]
  apply mul_le_mul_of_nonneg_left _ cmp.nonneg
  apply with_power _ _ (fun x => h.pos _) ht
  intro u hu
  simp_rw [dot_shift]
  simpa only [scaled_charge s C z hu] using
    (h.complete cmp.prod hC).tilt (fun v => u*z v)

end Moments
