import Moments.FullTower

noncomputable section
open Finset
namespace Moments

open Real

def fine (g ε R : ℝ) := exp (-((1/(4*g) - ε)*R*log R))

def relax (g K ε : ℝ) := exp (ε * exp ((K-log (log 2))/(4*g*ε)))

lemma shift_log {x : ℝ} (hx : 0 < x) (u : ℝ) :
    x*(u-log x) ≤ exp u := by
  have ht := log_le_sub_one_of_pos (div_pos (exp_pos u) hx)
  rw [log_div (exp_pos _).ne' hx.ne',log_exp] at ht
  have he := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub x (exp u / x),mul_div_cancel₀ _ hx.ne',mul_one] at he
  linarith

lemma decay_relax {g ε R : ℝ} (hg : 0 < g) (K : ℝ) (he : 0 < ε) (hr : 2 ≤ R) :
    decay g K R ≤ relax g K ε * fine g ε R := by
  have hp : 0 < R := by linarith
  have ha := log_le_log (log_pos (by norm_num : (1:ℝ) < 2))
    (log_le_log (by norm_num) hr)
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ R/(4*g) by positivity)
  have ht := mul_le_mul_of_nonneg_left (shift_log hp ((K-log (log 2))/(4*g*ε))) he.le
  have hu : ε*(R*((K-log (log 2))/(4*g*ε)-log R)) =
      R/(4*g)*(K-log (log 2)) - ε*R*log R := by field_simp
  rw [hu] at ht
  rw [decay,relax,fine,← exp_add,exp_le_exp,rateLog]
  simp only [div_eq_mul_inv] at hb ht ⊢
  linarith

end Moments
