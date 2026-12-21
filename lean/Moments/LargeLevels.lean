import Moments.Parameters

noncomputable section
open Finset
namespace Moments

open Real

def crest (p : Params) :=
  max 1 (max p.need (max (4*p.load) (max (8*p.start) (32*p.scaleCost))))

def wall (p : Params) := exp (crest p + 1)

lemma wall_ge (p : Params) : 2 ≤ wall p := by
  unfold wall
  have he : 1 ≤ crest p := le_max_left ..
  linarith [add_one_le_exp (crest p+1)]

lemma exp_half_square {x : ℝ} (hx : 0 ≤ x) : (x/2)^2 ≤ exp x := by
  have he : x/2 ≤ exp (x/2) := by linarith [add_one_le_exp (x/2)]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rwa [sq (exp _),← exp_add,add_halves] at hh

theorem choose_level {p : Params} {R : ℝ} (hr : wall p ≤ R) :
    ∃ H L, Level p R H L := by
  have hp : 0 < R := by linarith [wall_ge p]
  have he := log_le_log (exp_pos _) hr
  rw [log_exp] at he
  let H := ⌊log R⌋₊
  have hh : log R < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : crest p ≤ H := by linarith
  simp only [crest,max_le_iff] at hv
  obtain ⟨h1,h2,h3,h4,h5⟩ := hv
  have h0 : 0 ≤ log R := by linarith [show 1 ≤ crest p from le_max_left ..]
  have hu : (H:ℝ) ≤ log R := Nat.floor_le h0
  let x := exp (log R/8)
  let L := ⌈x⌉₊
  have hl : x ≤ L := Nat.le_ceil x
  have h₀ : 1 ≤ x := one_le_exp_iff.mpr (by linarith)
  have hl' : (L:ℝ) ≤ 2*x := by linarith [show (L:ℝ) < x+1 from Nat.ceil_lt_add_one (by linarith)]
  have ha : log R/8 + 1 ≤ x := add_one_le_exp _
  have hL : log R/8 ≤ log L := by
    have hw := log_le_log (show 0 < x by linarith) hl
    rw [show log x = log R/8 by unfold x; rw [log_exp]] at hw
    exact hw
  refine ⟨H,L,h1,hu,hh,h2,?_,by linarith,?_,by linarith⟩
  · have ht := (exp_half_square (show 0 ≤ (H:ℝ) by positivity)).trans
      ((exp_le_exp.mpr hu).trans_eq (exp_log hp))
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg L) hl' 4) (zero_le_one.trans p.scale_ge)) ?_
    have ht : (2*x)^4 = 16*exp (log R/2) := by
      unfold x
      rw [mul_pow,← exp_nat_mul]
      norm_num
      ring_nf
    rw [ht]
    have he' : 16*p.scaleCost ≤ exp (log R/2) := by linarith [add_one_le_exp (log R/2)]
    have hx := mul_le_mul_of_nonneg_right he' (exp_pos (log R/2)).le
    rw [← exp_add,add_halves,exp_log hp] at hx
    linarith

end Moments
