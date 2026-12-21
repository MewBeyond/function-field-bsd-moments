import Moments.Threshold
import Moments.RowLog

noncomputable section
open Finset
namespace Moments.Obstruction

open Real Filter Topology

variable {w : ℝ}

theorem rate_offset (hw : 0 < w) :
    Tendsto (fun n => rateLog (height w n) - (n:ℝ)*log 3)
      atTop (𝓝 (log (w*log 3))) := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  rw [log_mul hw.ne' hl.ne']
  apply (((relative w).log hw.ne').add ((height_log hw).log hl.ne')).congr'
  filter_upwards [eventually_gt_atTop 0, (relative w).eventually_const_lt hw,
    (threshold hw).eventually (eventually_gt_atTop 1)] with n hn he hh
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [rateLog,log_div (log_pos hh).ne' hp]
  have hz : log (height w n) =
      log (w-w/3^n) + n*log 3 - log n := by
    rw [height,log_div (mul_ne_zero he.ne' (by positivity)) hp,log_mul he.ne'
      (by positivity),log_pow]
  rw [hz]
  ring

def remainder (w B : ℝ) (n : ℕ) :=
  rateLog (height w n) - w * (((3:ℝ)^n+2)*log 3 + B) / height w n

theorem second_order (hw : 0 < w) (B : ℝ) :
    Tendsto (remainder w B) atTop (𝓝 (log (w*log 3))) := by
  have he := (rate_offset hw).sub ((tendsto_const_nhds (x:=w*(3*log 3+B))).div_atTop
    (threshold hw))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0,(threshold hw).eventually (eventually_gt_atTop 0)]
    with n hn hr
  have hh : (n:ℝ)*height w n = w*(3^n-1) := by
    rw [height_eq,mul_div_cancel₀ _ (by positivity)]
  unfold remainder
  field_simp
  linear_combination -log 3 * hh

end Moments.Obstruction
