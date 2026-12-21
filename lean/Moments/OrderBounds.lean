import Moments.Focus

noncomputable section
open Finset
namespace Moments.Focus

variable {p : Params} {R M : ℝ} {H L d j : ℕ} (w : Focus p d R M H L)
include w

lemma order_cost (j : ℕ) :
    2*(p.orderAt d H j M:ℝ)*(M/speed H j) ≤
      p.budget d - reserve p.C p.E*(d/Real.log L) := by
  have hm := w.lens.mp
  have hs := speed_pos H j
  have ht := w.level.mass
  have he := mul_le_mul_of_nonneg_right
    (Nat.floor_le (show 0 ≤ (1-p.roll/H)*speed H j*d/(2*M) by positivity))
    (show 0 ≤ 2*(M/speed H j) by positivity)
  have ha : (1-p.roll/H)*speed H j*d/(2*M)*(2*(M/speed H j)) =
      (d:ℝ)-p.roll*(d/(H:ℝ)) := by field_simp
  rw [ha] at he
  unfold Params.orderAt Params.budget
  linarith [w.lost_length]

lemma order_upper (j : ℕ) :
    (p.orderAt d H j M:ℝ) ≤ R/(4*p.g) * speed H j := by
  have hp := p.gp
  have hh := w.level.hp
  have hs := speed_pos H j
  have hm := w.lens.mp
  have hl := w.level.mass
  have h0 : 2*p.g*d ≤ M*R := by
    rw [← w.lens.peak]
    apply le_trans _ (le_mul_of_one_le_right w.lens.positive.le
      (show 1 ≤ 1+1/(H:ℝ) from le_add_of_nonneg_right (by positivity)))
    exact le_add_of_nonneg_right p.hB
  have h1 : 1-p.roll/H ≤ 1 := sub_le_self _ (div_nonneg
    (zero_le_one.trans p.roll_ge) hh.le)
  unfold Params.orderAt
  refine (Nat.floor_le (by positivity)).trans ?_
  calc
    _ ≤ 1*speed H j*d/(2*M) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith

lemma order_simple (hj : j < H) : (p.orderAt d H j M:ℝ) ≤ R := by
  have hg := p.gp
  have hr := w.level.rp
  refine (w.order_upper j).trans ?_
  have hu : R/(4*p.g) ≤ R/4 := by
    gcongr
    linarith [p.hg]
  nlinarith [mul_le_mul hu (speed_le hj) (speed_pos ..).le (by positivity)]

lemma floor_correction :
    (1-(p.roll+3)/H)*(M*R) ≤ (1-p.roll/H)*(2*p.g*d) := by
  have hH := w.level.hp
  have ht := w.level.huge
  have hu := mul_le_mul_of_nonneg_left p.hg
    (show 0 ≤ p.defect by linarith [p.defect_ge])
  unfold Params.defect at ht hu
  have ha : 0 ≤ 1-(p.roll+3)/H := sub_nonneg.mpr
    ((div_le_one hH).mpr (by linarith [p.roll_ge]))
  have hb : 1-(p.roll+3)/H ≤ 1 := sub_le_self _ (by
    exact div_nonneg (by linarith [p.roll_ge]) hH.le)
  have hn : 1 ≤ (1+1/(H:ℝ))^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hx : (1+1/(H:ℝ))^2 ≤ 1+3/(H:ℝ) := by
    field_simp
    linarith [w.level.high]
  have hz : (1-(p.roll+3)/H)*(1+1/(H:ℝ))^2 ≤ 1-p.roll/H := by
    have hw := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hn)
    linarith [show (p.roll+3)/H=p.roll/H+3/(H:ℝ) by ring]
  have hw := w.level.span_control w.positive w.active
  have hg := p.gp
  rw [← w.lens.peak]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ 1+1/(H:ℝ) by positivity)) ha)
  linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ 2*p.g*d by positivity)]

lemma order_floor (j : ℕ) :
    (1-(p.roll+3)/H) * (R/(4*p.g)*speed H j) < (p.orderAt d H j M:ℝ)+1 := by
  unfold Params.orderAt
  refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
  have hm := w.lens.mp
  have hg := p.gp
  have hs := speed_pos H j
  have hh := w.level.hp
  have he := w.floor_correction
  field_simp at he ⊢
  linarith

lemma order_lower (hj : j < H) :
    R/(4*p.g) * speed H j - p.defect*(R/H) ≤ (p.orderAt d H j M:ℝ) := by
  have hg := p.gp
  have hs := speed_pos H j
  have hr := w.level.rp
  have hh := w.level.hp
  have hl := w.level.hR
  have h0 : R/(4*p.g) * speed H j ≤ R := by
    field_simp
    nlinarith [p.hg,speed_le hj]
  have h1 : 1 ≤ R/H := (one_le_div hh).mpr hl
  have h2 : 0 ≤ (p.roll+3)/H := div_nonneg (by linarith [p.roll_ge]) hh.le
  have he := mul_le_mul_of_nonneg_left h0 h2
  unfold Params.defect
  linarith [w.order_floor j,show (p.roll+3)/H*R = (p.roll+3)*(R/H) by ring]

lemma order_two (hj : j < H) : 2 ≤ p.orderAt d H j M := by
  have hg := p.gp
  have hh := w.level.hp
  have hr := w.level.rp
  have hb : p.defect*(R/H) ≤ R/(8*p.g) := by
    field_simp
    linarith [w.level.huge]
  have hm := w.level.many
  have h1 : 2 ≤ R/(8*p.g) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ R/(4*p.g)) (speed_ge H j)
  have he : R/(4*p.g) = 2*(R/(8*p.g)) := by ring
  exact_mod_cast (show 2 ≤ (p.orderAt d H j M:ℝ) by linarith [w.order_lower hj])

end Moments.Focus
