import Moments.Frame

noncomputable section
open Finset
namespace Moments

open Real

def hit (r x v : ℝ) := if r ≤ |x| then v else 0

lemma hit_nn {v : ℝ} (hv : 0 ≤ v) (r x : ℝ) : 0 ≤ hit r x v := by
  unfold hit; split <;> simp [hv]

lemma markov_weighted {Γ : Type} [Fintype Γ] {W Z : Γ → ℝ} {k : ℕ} {r t T : ℝ}
    (hw : ∀ x, 0 ≤ W x) (hr : 0 < r)
    (hm : av (fun x => W x * (Z x)^(2*k)) ≤ T * powerCost k t) :
    av (fun x => hit r (Z x) (W x)) ≤ T * (powerCost k t / r^(2*k)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← av.mul_right]
  refine le_trans (av.mono ?_) hm
  intro x
  unfold hit
  split_ifs with h
  · rw [← even_abs (Z x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) (hw x)
  · rw [zero_mul]
    exact mul_nonneg (hw _) (even_nonneg ..)

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)
variable [Nonempty Γ] [Nonempty Ω]
include F w

theorem cell_moment (ha : 0 < a) (hj : j < H) (hM : (H:ℝ) ≤ 2*|log s.r| * M) :
    av (fun x => hit (barrier (p.span d) j)
      (dot univ (s.signal f R (p.span d) M H a j) (Y x)) (W x)) ≤
      front p.m p.C U * (d:ℝ)^p.E * exp (p.tiltFee*R) *
        penaltyBase R H a j ^ p.orderAt d H j M := by
  have hl : threshold p.m p.C p.E s.r ≤ L := by rw [F.rate]; exact w.level.large
  have ht := comparison_theorem F.src F.cmp (cell_budget (s:=s) (f:=f) w ha j)
    hl w.initial
  have hu := front_nn p.m p.C F.cmp.nonneg
  have hv := powerCost_nonneg (p.orderAt d H j M) (tiltTime R M H a j)
  have he := F.fees w ha j hM
  have hp : 0 ≤ front p.m p.C U * (d:ℝ)^p.E := by positivity
  have hm := ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (mul_nonneg hp hv))
  rw [mul_right_comm] at hm
  refine (markov_weighted (Z:=fun x => dot univ (s.signal f R (p.span d) M H a j) (Y x))
    F.src.weight (barrier_pos w.lens.positive j) hm).trans ?_
  exact mul_le_mul_of_nonneg_left (w.power_ratio ha hj) (mul_nonneg hp (exp_pos _).le)

end Frame

end Moments
