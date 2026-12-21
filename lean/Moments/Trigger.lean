import Moments.Lens

noncomputable section
open Finset
namespace Moments.Lens

open Real

variable {R D C M : ℝ} {H a : ℕ} (h : Lens R D C M H)
variable {V : Type} [Fintype V] {s : Sites V} {d : ℕ} {X : V → ℝ} {u : Spectrum}
    {f : V → Spectrum}

include h

theorem trigger (ha : 0 < a)
    (hc : s.Count C) (he : s.Euler f X u C d) (hx : ∀ v, |X v| ≤ 1)
    (hd : M ≤ d) (hs : (u.size:ℝ) ≤ D) (hr : a*R ≤ u.rank a) :
    excess R D M a * D / 4 ≤ |dot univ (s.marker f M a) X| := by
  have ht := Fejer.peak_bound u ha h.mp hs hr
  have hu := (abs_le.mp (s.prime_estimate f hc h.nonneg he hx ha h.mp hd)).2
  have h1 : excess R D M a * D = (Fejer.order M a:ℝ)*a*R-D := by
    rw [excess,sub_mul,div_mul_cancel₀ _ h.positive.ne',one_mul]
  have h2 : D/(4*(H:ℝ)) ≤ excess R D M a * D / 4 := by
    have hp := h.hp
    rw [show D/(4*(H:ℝ)) = (1/H)*D/4 by ring]
    gcongr
    · exact h.positive.le
    · exact h.boost_ge ha
  linarith [h.spare, neg_le_abs (dot univ (s.marker f M a) X)]

lemma min_length {r : ℝ} (hu : excess R D M a * D / 4 ≤ C^2*M*exp (M*|log r|))
    (ha : 0 < a) : (H:ℝ) ≤ 2*|log r| * M := by
  have hp := h.hp
  have hm := h.mp
  have hs := mul_le_mul_of_nonneg_right (h.boost_ge ha) h.positive.le
  have hv : D ≤ 4*H*(C^2*M*exp (M*|log r|)) := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hp] at hs
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hl : R ≤ 8*C^2*H*exp (M*|log r|) := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith [h.upper]
  have hr : exp H ≤ R := (exp_le_exp.mpr h.range).trans_eq (exp_log h.level)
  have ht := mul_le_mul_of_nonneg_right h.short_absorb (exp_pos (M*|log r|)).le
  have hh := hr.trans (hl.trans ht)
  rw [← exp_add, exp_le_exp] at hh
  linarith

end Moments.Lens
