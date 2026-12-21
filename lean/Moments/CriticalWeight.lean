import Moments.FullTower

noncomputable section
open Finset
namespace Moments

open Real

def score (g η δ x : ℝ) := x/(4*g)*(log x+η*log (log x)-δ)

def discount (g K : ℝ) := max 0 (6+K+4*g)

def majorScore (g K x : ℝ) := x/(4*g)*(rateLog x-K)-x

structure Credit (g K η δ Z : ℝ) : Prop where
  start : 2 ≤ Z
  slope : 1 ≤ log Z
  fraction : η ≤ 1
  margin : discount g K ≤ δ+(1-η)*log (log Z)

variable {g K η δ Z x y : ℝ}

lemma endpoint (g K : ℝ) : Credit g K 1 (discount g K) (exp 1) := by
  exact ⟨by linarith [add_one_le_exp 1],(log_exp 1).ge,le_rfl,by simp⟩

def thresholdScore (g K η : ℝ) := exp (exp (discount g K/(1-η)))

lemma subcritical (g K : ℝ) (h : η < 1) :
    Credit g K η 0 (thresholdScore g K η) := by
  have hu : 0 ≤ discount g K := le_max_left ..
  have hp : 0 < 1-η := sub_pos.mpr h
  have hn : 1 ≤ exp (discount g K/(1-η)) := one_le_exp_iff.mpr (by positivity)
  unfold thresholdScore
  refine ⟨?_,by rw [log_exp]; exact hn,h.le,?_⟩
  · exact le_trans (by linarith [add_one_le_exp 1]) (exp_le_exp.mpr hn)
  · rw [log_exp,log_exp,zero_add,mul_div_cancel₀ _ hp.ne']

lemma log_increment (hx : 1 ≤ x) (hy : 0 < y) (ht : y ≤ x+1) :
    log y ≤ log x+1 := by
  have he := log_le_log hy (show y ≤ x * exp 1 by nlinarith [add_one_le_exp 1])
  rw [log_mul (by linarith) (exp_pos _).ne',log_exp] at he
  exact he

lemma rate_increment (hx : 1 ≤ x) (hy : x ≤ y) (ht : y ≤ x+1) (hl : 1 ≤ log x) :
    y * rateLog y ≤ x*(rateLog x+6) := by
  have hp : 0 < x := by linarith
  have h1 := log_increment hx (hp.trans_le hy) ht
  have h2 := log_increment hl (lt_of_lt_of_le (by linarith) (log_le_log hp hy)) h1
  have h3 : rateLog y ≤ rateLog x+2 := by unfold rateLog; linarith
  have h4 : 0 ≤ rateLog x := by unfold rateLog; linarith [log_nonneg hl]
  have h5 : rateLog x ≤ 2*x := by
    unfold rateLog
    linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (show 0 < log x by linarith)]
  exact (mul_le_mul_of_nonneg_left h3 (hp.trans_le hy).le).trans (by
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ rateLog x + 2 by linarith)])

lemma Credit.compare (h : Credit g K η δ Z) (hg : 0 < g) (hx : Z ≤ x)
    (hy : x ≤ y) (ht : y ≤ x+1) : score g η δ y ≤ majorScore g K x := by
  have hz : 0 < Z := (by norm_num : (0:ℝ) < 2).trans_le h.start
  have hx1 := h.slope.trans (log_le_log hz hx)
  have hx0 := hz.trans_le hx
  have hy0 := hx0.trans_le hy
  have he := rate_increment (show 1 ≤ x by linarith [h.start]) hy ht hx1
  have ht' := log_le_log (show 0 < log Z by linarith [h.slope])
    (log_le_log hz (hx.trans hy))
  have hu : discount g K ≤ δ+(1-η)*log (log y) :=
    h.margin.trans (add_le_add_left (mul_le_mul_of_nonneg_left ht'
      (sub_nonneg.mpr h.fraction)) _)
  have hv := mul_le_mul_of_nonneg_left hu hy0.le
  have hb : x*(6+K+4*g) ≤ y*discount g K := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hx0.le)
    exact mul_le_mul_of_nonneg_right hy (le_max_left ..)
  unfold score majorScore
  field_simp
  unfold rateLog at he ⊢
  linarith

def boundedScore (g η δ Z : ℝ) :=
  exp ((Z+1)/(4*g) * (Z+1+|η| * (Z+1+|log (log 2)|) + |δ|))

lemma Credit.bounded (h : Credit g K η δ Z) (hg : 0 < g)
    (hx : 2 ≤ x) (hu : x ≤ Z+1) : exp (score g η δ x) ≤ boundedScore g η δ Z := by
  have hz : 0 < Z := (by norm_num : (0:ℝ) < 2).trans_le h.start
  have h0 : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos h0
  have he := log_le_sub_one_of_pos (log_pos (show 1 < x by linarith))
  have ht := log_le_log (log_pos (by norm_num : (1:ℝ) < 2))
    (log_le_log (by norm_num) hx)
  have hh : |log (log x)| ≤ Z+1+|log (log 2)| := by
    rw [abs_le]; constructor <;> linarith [abs_nonneg (log (log 2)),neg_le_abs (log (log 2))]
  rw [boundedScore,score,exp_le_exp]
  have hb : η*log (log x) ≤ |η| * (Z+1+|log (log 2)|) := by
    apply (le_abs_self _).trans
    rw [abs_mul]; gcongr
  apply le_trans (mul_le_mul_of_nonneg_left
    (show log x+η*log (log x)-δ ≤ Z+1+|η| * (Z+1+|log (log 2)|) + |δ|
      by linarith [neg_le_abs δ]) (by positivity : 0 ≤ x/(4*g)))
  gcongr

lemma repay (g K x : ℝ) : exp (majorScore g K x) * decay g K x = exp (-x) := by
  unfold majorScore decay
  rw [← exp_add]
  ring_nf

end Moments
