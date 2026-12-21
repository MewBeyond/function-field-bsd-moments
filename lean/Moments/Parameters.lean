import Moments.Detect
import Moments.Mixed

noncomputable section
open Finset
namespace Moments

open Real

/-- Fixed data for the weighted tower estimate. The dimension is g, the
base genus is genus, and B bounds the additive error in spectral degree
and the local data of the object being monitored. -/
structure Params where
  g : ℝ
  B : ℝ
  genus : ℕ
  m : ℕ
  C : ℝ
  E : ℝ
  r : ℝ
  hg : 1 ≤ g
  hB : 0 ≤ B
  hm : 0 < m
  hC : 1 ≤ C

namespace Params
variable (p : Params)

def span (d : ℕ) := 2*p.g*d + p.B

def slope := 2*p.g+p.B

def roll := 8*reserve p.C p.E + 1

def defect := p.roll + 4

def need := max (128*p.B^2) (8*p.g*p.defect)

def load := max (8*(Sites.eulerCost p.B+p.B^2))
  (max (2*p.slope) ((p.B+2*p.genus)*p.slope))

def scaleCost := 1024*(p.m:ℝ)*p.slope

def start := threshold p.m p.C p.E p.r

lemma gp : 0 < p.g := zero_lt_one.trans_le p.hg
lemma cp : 0 < p.C := zero_lt_one.trans_le p.hC

lemma slope_ge : 2 ≤ p.slope := by unfold slope; linarith [p.hg,p.hB]

lemma slope_pos : 0 < p.slope := by linarith [p.slope_ge]

lemma span_pos {d : ℕ} (hd : 0 < d) : 0 < p.span d :=
  add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) p.gp) (by positivity)) p.hB

lemma span_le {d : ℕ} (hd : 0 < d) : p.span d ≤ p.slope*d := by
  unfold span slope
  nlinarith [p.hB,show (1:ℝ) ≤ d by exact_mod_cast hd]

lemma scale_ge : 1 ≤ p.scaleCost := by
  have hm : 1 ≤ (p.m:ℝ) := by exact_mod_cast p.hm
  unfold scaleCost
  nlinarith [p.slope_ge]

lemma roll_ge : 1 ≤ p.roll := by
  unfold roll reserve
  linarith [allowance_ge p.cp.le p.E]

lemma defect_ge : 5 ≤ p.defect := by unfold defect; linarith [p.roll_ge]

lemma load_ge : 2*p.slope ≤ p.load := le_trans (le_max_left _ _) (le_max_right _ _)

lemma load_pos : 0 < p.load := by linarith [p.slope_ge,p.load_ge]

lemma load_cost : 8*(Sites.eulerCost p.B+p.B^2) ≤ p.load := le_max_left _ _

lemma load_size : (p.B+2*p.genus)*p.slope ≤ p.load :=
  le_trans (le_max_right _ _) (le_max_right _ _)

def orderAt (d H j : ℕ) (M : ℝ) :=
  ⌊(1-p.roll/H)*speed H j*d/(2*M)⌋₊

def budget (d : ℕ) := (d:ℝ)+1-2*p.genus

end Params

structure Level (p : Params) (R : ℝ) (H L : ℕ) : Prop where
  high : 1 ≤ (H:ℝ)
  under : (H:ℝ) ≤ log R
  over : log R < H+1
  steps : p.need ≤ H
  room : p.load * H ≤ R
  large : p.start ≤ L
  grid : p.scaleCost * L^4 ≤ R
  margin : (H:ℝ) ≤ 8*log L

end Moments
