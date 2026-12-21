import Moments.CellVector

noncomputable section
open Finset
namespace Moments.Sites

open Real
variable {V : Type} [Fintype V] (s : Sites V) (f : V → Spectrum)
    {C M R D : ℝ} {a H j n : ℕ} (h : Lens R D C M H) (ha : 0 < a)
    (hc : s.Count C) (hf : ∀ v, ((f v).size:ℝ) ≤ C)

include h ha hc hf

lemma overlap_layer (hn : n ∈ cells H M a j) :
    ∑ v ∈ s.layer n, s.w v * |s.signal f R D M H a j v| ≤ (j+2)*C^2 := by
  have he := mul_le_mul_of_nonneg_left (hc n) (show 0 ≤ (j+2)*C by
    have := h.nonneg; positivity)
  rw [mul_sum,mul_sum] at he
  refine le_trans (sum_le_sum ?_) (he.trans_eq (by ring))
  intro v hv
  have h1 := s.in_layer.mp hv
  apply (mul_le_mul_of_nonneg_left
    (s.site_bound f h ha hf v (h1.symm ▸ hn)) (s.wp v).le).trans
  rw [h1]
  exact le_of_eq (by ring)

lemma energy_layer (hn : n ∈ cells H M a j) :
    ∑ v ∈ s.layer n, s.signal f R D M H a j v ^ 2 ≤ (j+2)^2*C^3*M := by
  have he := mul_le_mul_of_nonneg_left (hc n) (show 0 ≤ ((j:ℝ)+2)^2*C^2*n by positivity)
  rw [mul_sum,mul_sum] at he
  refine le_trans (sum_le_sum ?_) (he.trans ?_)
  · intro v hv
    have h1 := s.in_layer.mp hv
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (s.site_bound f h ha hf v (h1.symm ▸ hn)) 2).trans
    rw [h1]; exact le_of_eq (by ring)
  · have h₀ := h.nonneg
    linarith [mul_le_mul_of_nonneg_left (in_cell.mp hn).2.2.1.le
      (show 0 ≤ ((j:ℝ)+2)^2*C^3 by positivity)]

theorem overlap_bound (j : ℕ) :
    overlap s (s.signal f R D M H a j) ≤ (j+2)*C^2*M/a := by
  unfold overlap
  rw [s.collect (cells H M a j) _ (fun v hv => by rw [s.vanish f v hv,abs_zero,mul_zero])]
  refine (sum_le_sum (fun _ hn => s.overlap_layer f h ha hc hf hn)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (cell_total ha h.mp) (by positivity)).trans
  exact le_of_eq (by ring)

theorem energy_bound (hh : (H:ℝ) ≤ 2*|log s.r| * M) (j : ℕ) :
    energy (s.signal f R D M H a j) ≤
      ((j:ℝ)+2)^2*C^3*densityCost s.r*M^2/capacity H a := by
  have h₀ := h.nonneg
  have hm := h.mp
  unfold energy
  rw [s.collect (cells H M a j) _ (fun v hv => by rw [s.vanish f v hv]; norm_num)]
  refine (sum_le_sum (fun _ hn => s.energy_layer f h ha hc hf hn)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (cell_capacity ha h.hp h.mp hh) (by positivity)).trans
  exact le_of_eq (by ring)

end Moments.Sites
