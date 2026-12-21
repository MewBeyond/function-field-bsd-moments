import Moments.Envelope

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)
variable [Fintype V] {C : ℝ} {M : ℕ} {h : Shapes I}

variable [Fintype I]

omit [Fintype I] [Fintype V] in
lemma mono_scale (i : I) {n j : ℕ} {t x : ℝ} (h : |t| ≤ C) (hx : 0 ≤ x) :
    |weight M n * p.beta i n * x^j * t| ≤ p.scale i * C * x^j := by
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg hx, abs_of_nonneg (weight_nonneg ..)]
  calc
    _ ≤ 1 * p.scale i * x^j * C := by
      have he := p.scale_pos i
      gcongr
      · exact weight_le _ _
      · exact p.beta_abs i n
    _ = _ := by ring

omit [Fintype V] in
theorem line_size (hF : ∀ i v, ((f i v).size:ℝ) ≤ C) (M : ℕ) (v : V) :
    |(p.coeff s f M).lin v| ≤ p.amount * C * s.w v := by
  unfold amount
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  have h := p.mono_scale i (M:=M) (n:=s.deg v) (j:=1)
    (((f i v).tr_abs 1).trans (hF i v)) (s.wp v).le
  simpa only [pow_one] using h

omit [Fintype V] in
theorem quad_size (hF : ∀ i v, ((f i v).size:ℝ) ≤ C) (M : ℕ) (v : V) :
    |(p.coeff s f M).quad v| ≤ p.amount * C * s.w v^2 := by
  simp only [coeff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  unfold amount
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  exact p.mono_scale i (((f i v).tr_abs 2).trans (hF i v)) (s.wp v).le

end Moments.Legs
