import Moments.Extremal

noncomputable section
open Finset
namespace Moments.Obstruction

open Filter Topology Real

def height (w : ℝ) (n : ℕ) : ℝ := (w - w/3^n)*3^n / n

lemma height_eq (w : ℝ) (n : ℕ) : height w n = w*(3^n-1)/n := by
  rw [height,sub_mul,div_mul_cancel₀ _ (by positivity)]
  ring

variable {w : ℝ}

lemma relative (w : ℝ) :
    Tendsto (fun n : ℕ => w - w/(3:ℝ)^n) atTop (𝓝 w) := by
  simpa using (tendsto_const_nhds (x:=w) (f:=atTop (α:=ℕ))).sub
    ((tendsto_const_nhds (x:=w)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<3)))

lemma height_log (hw : 0 < w) :
    Tendsto (fun n : ℕ => log (height w n)/n) atTop (𝓝 (log 3)) := by
  have ht := ((relative w).log hw.ne').div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := (ht.add_const (log 3)).sub hl
  rw [zero_add,sub_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0,(relative w).eventually_const_lt hw] with n hn he
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [height,log_div (mul_ne_zero he.ne' (by positivity)) hp,
    log_mul he.ne' (by positivity),log_pow]
  field_simp

theorem threshold (hw : 0 < w) : Tendsto (height w) atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_pos
    (log_pos (show (1:ℝ) < 3 by norm_num)) (height_log hw)
  have hl : Tendsto (fun n => log (height w n)) atTop atTop := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hl
  filter_upwards [eventually_gt_atTop 0,(relative w).eventually_const_lt hw] with n hn he
  have hh : 0 < height w n := by unfold height; positivity
  exact (log_le_sub_one_of_pos hh).trans (by linarith)

lemma scaled_cost (hw : 0 < w) (c : ℝ) :
    Tendsto (fun n => c * height w n * log (height w n) / 3^n)
      atTop (𝓝 (c * w * log 3)) := by
  apply (((relative w).const_mul c).mul (height_log hw)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold height
  field_simp

theorem threshold_gap (hw : 0 < w) (c B : ℝ) (hc : 1 < c*w) :
    ∀ᶠ n : ℕ in atTop, ((3:ℝ)^n+2)*log 3 + B <
      c*height w n*log (height w n) := by
  have ht : Tendsto (fun n : ℕ => (((3:ℝ)^n+2)*log 3 + B)/3^n)
      atTop (𝓝 (log 3)) := by
    have h1 := ((tendsto_const_nhds (x:=2*log 3+B)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3))).const_add (log 3)
    rw [add_zero] at h1
    apply h1.congr'
    exact Eventually.of_forall fun n => by field_simp; ring
  have h2 := ht.eventually_lt (scaled_cost hw c)
    (lt_mul_of_one_lt_left (log_pos (by norm_num)) hc)
  filter_upwards [h2] with n hn
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<3^n)).mp hn

end Moments.Obstruction
