import Moments.MarkRatio

noncomputable section
open Finset
namespace Moments

open Real

/-- The monitored abelian variety can be different from all moment coordinates. -/
structure Monitor {V Γ : Type} [Fintype V] (s : Sites V) (Y : Γ → V → ℝ)
    (f : V → Spectrum) (u : Γ → Spectrum) (g B : ℝ) (d : ℕ) : Prop where
  count : s.Count B
  size : ∀ x, ((u x).size:ℝ) ≤ 2*g*d+B
  euler : ∀ x, s.Euler f (Y x) (u x) B d

/-- A marked comparison instance and an additional Euler expansion. -/
structure Frame {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    (p : Params) (s : Sites V) (Y : Γ → V → ℝ) (X : Ω → V → ℝ)
    (c : ℕ → Coeff V) (W : Γ → ℝ) (f : V → Spectrum) (u : Γ → Spectrum)
    (U : ℝ) (d : ℕ) : Prop where
  rate : s.r = p.r
  cmp : Comparison s (p.budget d) U Y X
  src : Input s p.C p.E p.m d Y W c
  watched : Monitor s Y f u p.g p.B d

def Params.tiltFee (p : Params) :=
  coefficient p.C p.E + p.C*p.B^2 + p.B^3*densityCost p.r

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)
include F w

omit [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω] F in
lemma cell_budget (ha : 0 < a) (j : ℕ) :
    Budget s (s.signal f R (p.span d) M H a j) (M/speed H j) (tiltTime R M H a j)
      (p.budget d) p.C p.E (p.orderAt d H j M) d L :=
  ⟨s.supported f w.lens a j,div_nonneg w.lens.mp.le (speed_pos ..).le,
   tilt_pos w.level.rp w.lens.mp ha H j,w.order_cost j⟩

lemma fees [Nonempty Γ] (ha : 0 < a) (j : ℕ) (hM : (H:ℝ) ≤ 2*|log s.r| * M) :
    coefficient p.C p.E * L^4 +
      boost s p.C (s.signal f R (p.span d) M H a j) (tiltTime R M H a j) ≤
      p.tiltFee * R := by
  have he := (F.watched.euler (Classical.arbitrary Γ)).1
  have ht := tilt_pos w.level.rp w.lens.mp ha H j
  have hx := p.cp
  have hu := mul_le_mul_of_nonneg_left (s.overlap_bound f w.lens ha F.watched.count he j) ht.le
  have hb := mul_le_mul_of_nonneg_left (hu.trans (w.tilt_bias ha j)) hx.le
  have hv := s.energy_bound f w.lens ha F.watched.count he hM j
  rw [F.rate] at hv
  have hw := (mul_le_mul_of_nonneg_left hv (sq_nonneg (tiltTime R M H a j))).trans
    (w.tilt_variance ha j)
  unfold Params.tiltFee boost
  linarith [mul_le_mul_of_nonneg_left w.level.fourth (coefficient_nonneg hx.le p.E)]

end Frame

end Moments
