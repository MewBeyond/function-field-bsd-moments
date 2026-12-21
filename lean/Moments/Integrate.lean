import Moments.Union

noncomputable section
open Finset
namespace Moments

open Real

def decay (g K R : ℝ) := exp (-(R/(4*g))*(rateLog R - K))

def Params.tailFee (p : Params) := 4*p.g*(p.tiltFee+p.rowFee+2)

def Params.major (p : Params) (U : ℝ) (d : ℕ) (R : ℝ) :=
  front p.m p.C U * (d:ℝ)^p.E * exp (p.tiltFee*R) *
    exp (p.rowFee*R - R/(4*p.g)*rateLog R)

lemma Params.major_nn (p : Params) {U : ℝ} (hu : 0 ≤ U) (d : ℕ) (R : ℝ) :
    0 ≤ p.major U d R := by
  have hm := front_nn p.m p.C hu
  unfold major
  positivity

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)
variable [Nonempty Γ] [Nonempty Ω]
include F w

lemma hit_estimate (ha : 0 < a) (hj : j < H) (hM : (H:ℝ) ≤ 2*|log s.r| * M) :
    av (fun x => hit (barrier (p.span d) j)
      (dot univ (s.signal f R (p.span d) M H a j) (Y x)) (W x)) ≤
      p.major U d R * toll H a := by
  apply (F.cell_moment w ha hj hM).trans
  have hm := front_nn p.m p.C F.cmp.nonneg
  unfold Params.major
  rw [mul_assoc _ (exp (p.rowFee * R - R / (4 * p.g) * rateLog R))]
  exact mul_le_mul_of_nonneg_left (w.penalty_rate ha hj) (by positivity)

theorem across (r : Γ → ℕ → ℕ) (hr : ∀ x, Below (r x) (u x))
    (hM : (H:ℝ) ≤ 2*|log s.r| * M) :
    weighted W r R ≤ p.major U d R * (2*H^2) := by
  apply (F.union w r hr).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (level_total H w.level.hp ⌊p.span d/R⌋₊)
    (p.major_nn F.cmp.nonneg d R))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj => F.hit_estimate w (mem_Icc.mp ha).1 (mem_range.mp hj) hM

end Frame

namespace Level

variable {p : Params} {R : ℝ} {H L : ℕ} (b : Level p R H L)
include b

lemma absorb {U : ℝ} (hu : 0 ≤ U) (d : ℕ) :
    p.major U d R * (2*H^2) ≤ 2*front p.m p.C U * (d:ℝ)^p.E * decay p.g p.tailFee R := by
  have hg := p.gp
  have hh : (H:ℝ) ≤ exp R := by linarith [b.hR,add_one_le_exp R]
  have he := pow_le_pow_left₀ (Nat.cast_nonneg H) hh 2
  rw [sq (exp R),← exp_add] at he
  have ht : decay p.g p.tailFee R = exp (p.tiltFee*R) *
      exp (p.rowFee*R - R/(4*p.g)*rateLog R) * exp (R+R) := by
    rw [decay,← exp_add,← exp_add,Params.tailFee]
    congr 1
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ)≤2)) (p.major_nn hu d R)).trans
  rw [ht,Params.major]
  exact le_of_eq (by ring)

end Level

end Moments
