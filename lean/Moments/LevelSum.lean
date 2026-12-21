import Moments.RowRate

noncomputable section
open Finset
namespace Moments

open Real

lemma toll_short {H a : ℕ} (ha : a ≤ H) (hp : 0 < (H:ℝ)) : toll H a = 1 := by
  rw [toll,capacity,max_eq_right (by exact_mod_cast ha),div_self hp.ne',one_pow]

lemma toll_long {H a : ℕ} (ha : H ≤ a) (hp : 0 < (H:ℝ)) :
    toll H (a+1) ≤ (H:ℝ)^2/a - (H:ℝ)^2/(a+1) := by
  have he : (0:ℝ) < a := hp.trans_le (by exact_mod_cast ha)
  rw [toll,capacity,max_eq_left (by exact_mod_cast Nat.le_succ_of_le ha),Nat.cast_succ,div_pow]
  field_simp
  nlinarith

lemma toll_total (H : ℕ) (hp : 0 < (H:ℝ)) (n : ℕ) :
    ∑ a ∈ Icc 1 n, toll H a ≤ 2*H := by
  have he (k : ℕ) (hk : k ≤ H) : ∑ a ∈ Icc 1 k, toll H a = k := by
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun _ ha => toll_short ((mem_Icc.mp ha).2.trans hk) hp)]
    simp [Nat.card_Icc]
  rcases le_total n H with h|h
  · rw [he n h]
    linarith [show (n:ℝ) ≤ H by exact_mod_cast h]
  suffices hl : ∑ a ∈ Icc 1 n, toll H a ≤ 2*H - (H:ℝ)^2/n from
    hl.trans (sub_le_self _ (by positivity))
  induction n, h using Nat.le_induction with
  | base =>
    rw [he H le_rfl,sq,mul_div_cancel_right₀ _ hp.ne']
    linarith
  | succ n hn ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _),Nat.cast_succ]
    linarith [toll_long hn hp]

theorem level_total (H : ℕ) (hp : 0 < (H:ℝ)) (n : ℕ) :
    ∑ a ∈ Icc 1 n, ∑ _j ∈ range H, toll H a ≤ 2*H^2 := by
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (toll_total H hp n) hp.le).trans_eq (by ring)

end Moments
