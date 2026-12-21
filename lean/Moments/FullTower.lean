import Moments.Integrate

noncomputable section
open Finset
namespace Moments

open Real

lemma rate_mono {R S : ℝ} (hr : 1 < R) (hs : R ≤ S) : rateLog R ≤ rateLog S :=
  add_le_add (log_le_log (by linarith) hs)
    (log_le_log (log_pos hr) (log_le_log (by linarith) hs))

lemma decay_pos (g K R : ℝ) : 0 < decay g K R := exp_pos _

lemma decay_mono {g R K B : ℝ} (hg : 0 < g) (hr : 0 ≤ R) (hk : K ≤ B) :
    decay g K R ≤ decay g B R := by
  rw [decay,decay,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left hk _) (neg_nonpos.mpr (by positivity))

def Params.fee (p : Params) := max p.tailFee (rateLog (wall p))

def Params.factor (p : Params) (U : ℝ) (L : ℕ) :=
  max (2*front p.m p.C U) (ordinaryCost p.m L p.C p.E U)

lemma Params.factor_nn (p : Params) {U : ℝ} (hu : 0 ≤ U) (L : ℕ) :
    0 ≤ p.factor U L := le_trans (mul_nonneg (by norm_num) (front_nn _ _ hu)) (le_max_left ..)

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)
variable [Nonempty Γ] [Nonempty Ω]
include F

theorem large_tail (hd : 0 < d) (r : Γ → ℕ → ℕ) (hr : ∀ x, Below (r x) (u x))
    (hR : wall p ≤ R) :
    weighted W r R ≤ 2*front p.m p.C U * (d:ℝ)^p.E * decay p.g p.tailFee R := by
  by_cases he : ∃ x, R ≤ tower (r x)
  · obtain ⟨x,hx⟩ := he
    have hu : R ≤ p.span d := hx.trans ((hr x).tower_le.trans (F.watched.size x))
    obtain ⟨H,L,b⟩ := choose_level hR
    obtain ⟨M,w⟩ := focus_at b hd hu
    exact (F.across w r hr (F.witness w (hr x) hx).1).trans (b.absorb F.cmp.nonneg d)
  · have hz (x : Γ) : tail R (tower (r x)) (W x) = 0 :=
      if_neg fun hn => he ⟨x,hn⟩
    simp only [weighted,hz,av.const]
    have hf := front_nn p.m p.C F.cmp.nonneg
    have ht := decay_pos p.g p.tailFee R
    positivity

theorem full_tower (hL : FixedScale p.m p.genus p.C p.E p.r L)
    (hd : 1024*(p.m:ℝ)*L^4 ≤ d) (hd0 : 0 < d)
    (r : Γ → ℕ → ℕ) (hr : ∀ x, Below (r x) (u x)) (hR : 2 ≤ R) :
    weighted W r R ≤ p.factor U L * (d:ℝ)^p.E * decay p.g p.fee R := by
  have hh := p.factor_nn F.cmp.nonneg L
  have hu : 0 < R := by linarith
  rcases le_total (wall p) R with he|he
  · apply (F.large_tail hd0 r hr he).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      (decay_mono p.gp hu.le (le_max_left ..)) (decay_pos ..).le (by positivity)
  · have hw : weighted W r R ≤ av W :=
      av.mono (fun x => tail_le (F.src.weight x) _ _)
    rw [← F.rate] at hL
    apply (hw.trans (ordinary F.src F.cmp hL hd)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    apply le_mul_of_one_le_right (show 0 ≤ p.factor U L * (d:ℝ)^p.E by positivity)
    rw [decay,one_le_exp_iff]
    have hg := p.gp
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
      (sub_nonpos.mpr ((rate_mono (by linarith) he).trans (le_max_right ..)))

end Frame

end Moments
