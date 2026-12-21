import Moments.CriticalAllocation

noncomputable section
open Finset
namespace Moments

open Real

def momentTower {Γ : Type} [Fintype Γ] (W : Γ → ℝ) (r : Γ → ℕ → ℕ) (g η δ : ℝ) :=
  av (fun x => W x * bump g η δ (tower (r x)))

theorem critical_mean {Γ : Type} [Fintype Γ] {W : Γ → ℝ} (r : Γ → ℕ → ℕ)
    {g K η δ Z A : ℝ} (hg : 0 < g) (h : Credit g K η δ Z)
    (hn : ∀ x, 0 ≤ W x) (h₀ : av W ≤ A)
    (ht : ∀ R : ℝ, 2 ≤ R → weighted W r R ≤ A * decay g K R) :
    momentTower W r g η δ ≤ (boundedScore g η δ Z + 4) * A := by
  let N := univ.sup (fun x => ⌊tower (r x)⌋₊)
  have he (x : Γ) : ⌊tower (r x)⌋₊ ≤ N :=
    le_sup (f:=fun x => ⌊tower (r x)⌋₊) (mem_univ x)
  refine (av.mono (fun x => allocation h hg (hn x) (he x))).trans ?_
  rw [av.add,av.mul,av.sum _ (fun n x => item g K (tower (r x)) (W x) n),add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
  have ha := (av.nonneg hn).trans h₀
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_series Z N) ha)
  rw [sum_mul]
  apply sum_le_sum
  intro n hne
  unfold item
  rw [av.mul]
  refine (mul_le_mul_of_nonneg_left (ht n (h.start.trans (mem_filter.mp hne).2))
    (exp_pos _).le).trans ?_
  rw [mul_comm A,← mul_assoc,repay]

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)
variable [Nonempty Ω] [Nonempty Γ]
include F

theorem critical {η δ Z : ℝ} (h : Credit p.g p.fee η δ Z)
    (hL : FixedScale p.m p.genus p.C p.E p.r L)
    (hd : 1024*(p.m:ℝ)*L^4 ≤ d) (hd0 : 0 < d)
    (r : Γ → ℕ → ℕ) (hr : ∀ x, Below (r x) (u x)) :
    momentTower W r p.g η δ ≤
      (boundedScore p.g η δ Z + 4) * (p.factor U L * (d:ℝ)^p.E) := by
  apply critical_mean r p.gp h F.src.weight _
    (fun _ hR => F.full_tower hL hd hd0 r hr hR)
  rw [← F.rate] at hL
  apply (ordinary F.src F.cmp hL hd).trans
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end Frame

end Moments
