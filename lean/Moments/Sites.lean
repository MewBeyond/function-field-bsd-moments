import Moments.Frequency

noncomputable section
open Finset
namespace Moments

/-- A finite window of closed points, with the common factor q^(-1/2). -/
structure Sites (V : Type) where
  deg : V → ℕ
  pos : ∀ v, 0 < deg v
  r : ℝ
  rp : 0 < r
  small : r ≤ 3/4

lemma geom_le_four {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/4) (n : ℕ) :
    ∑ j ∈ range n, x^j ≤ 4 := by
  have h := geom_sum_mul_neg x n
  have hs : 0 ≤ ∑ j ∈ range n, x^j := sum_nonneg (fun _ _ => pow_nonneg hx _)
  nlinarith [pow_nonneg hx n]

lemma geom_icc {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/4) (n : ℕ) :
    ∑ j ∈ Icc 1 n, x^j ≤ 4 := by
  rw [sum_1_n]
  simp_rw [pow_succ]
  rw [← sum_mul]
  have hs : 0 ≤ ∑ j ∈ range n, x^j := sum_nonneg (fun _ _ => pow_nonneg hx _)
  exact (mul_le_of_le_one_right hs (by linarith)).trans (geom_le_four hx hu n)

namespace Sites

variable {V : Type} (s : Sites V)

def w (v : V) : ℝ := s.r ^ s.deg v

lemma r1 : s.r ≤ 1 := by linarith [s.small]

lemma wp (v : V) : 0 < s.w v := pow_pos s.rp _

lemma wu (v : V) : s.w v ≤ 3/4 :=
  (pow_le_of_le_one s.rp.le s.r1 (s.pos v).ne').trans s.small

lemma w1 (v : V) : s.w v ≤ 1 := by linarith [s.wu v]

lemma degree_le {v : V} {n : ℕ} (h : s.deg v = n) : s.w v = s.r^n := by
  simp [w,h]

variable [Fintype V]

def layer (n : ℕ) := univ.filter (fun v => s.deg v = n)
def below (M : ℕ) := univ.filter (fun v => s.deg v ≤ M)

@[simp] lemma in_layer {v : V} {n : ℕ} : v ∈ s.layer n ↔ s.deg v = n := by simp [layer]
@[simp] lemma in_below {v : V} {n : ℕ} : v ∈ s.below n ↔ s.deg v ≤ n := by simp [below]

def Count (C : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) * (∑ v ∈ s.layer n, s.w v ^ 2) ≤ C

lemma by_degree {F : Type} [AddCommMonoid F] (M : ℕ) (f : V → F) :
    ∑ v ∈ s.below M, f v = ∑ n ∈ Icc 1 M, ∑ v ∈ s.layer n, f v := by
  unfold below layer
  simp_rw [sum_filter]
  rw [sum_comm (s:=Icc 1 M)]
  apply sum_congr rfl
  intro v _
  simp [show 1 ≤ s.deg v from s.pos v]

lemma layer_le {C : ℝ} (hc : s.Count C) {n : ℕ} (hn : 0 < n) :
    ∑ v ∈ s.layer n, s.w v^2 ≤ C/n := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hc n

lemma layer_total {C : ℝ} (hc : s.Count C) {n : ℕ} (hn : 0 < n) :
    ∑ v ∈ s.layer n, s.w v^2 ≤ C := by
  exact (le_mul_of_one_le_left (sum_nonneg (fun v _ => sq_nonneg (s.w v)))
    (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans (hc n)

end Sites

end Moments
