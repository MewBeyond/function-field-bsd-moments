import Moments.PassControl

noncomputable section
open Finset
namespace Moments

/-- Four dyadic steps per block make every depth an integer. -/
structure Grid (m d L J : ℕ) : Prop where
  base : 0 < m
  large : 6 ≤ (L:ℝ)
  lower : 1024*(m:ℝ)*L^4*16^J ≤ d
  upper : (d:ℝ) < 1024*(m:ℝ)*L^4*16^(J+1)

theorem choose_grid {m d L : ℕ} (hm : 0 < m) (hL : 6 ≤ (L:ℝ))
    (hd : 1024*(m:ℝ)*L^4 ≤ d) : ∃ J, Grid m d L J := by
  have hp : 0 < (L:ℝ) := by linarith
  have ht : 0 < 1024*(m:ℝ)*L^4 := by positivity
  obtain ⟨J,h1,h2⟩ := exists_nat_pow_near ((one_le_div ht).mpr hd) (show (1:ℝ)<16 by norm_num)
  rw [le_div_iff₀ ht,mul_comm] at h1
  rw [div_lt_iff₀ ht,mul_comm] at h2
  exact ⟨J,hm,hL,h1,h2⟩

def cut (m i : ℕ) := 16^i * m

def width (L J i : ℕ) := 2^(J-i)*L

lemma cut_step (m i : ℕ) : cut m (i+1) = 16*cut m i := by unfold cut; ring

@[simp] lemma cut_zero (m : ℕ) : cut m 0 = m := by simp [cut]

lemma cut_pos {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < cut m i := by unfold cut; positivity

lemma cut_mono (m : ℕ) : Monotone (cut m) := by
  intro i j he
  unfold cut
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)

lemma width_ge (L J i : ℕ) : L ≤ width L J i := Nat.le_mul_of_pos_left _ (by positivity)

lemma width_step {J i : ℕ} (L : ℕ) (hi : i < J) : width L J i = 2*width L J (i+1) := by
  unfold width
  rw [show J-i = (J-(i+1))+1 by omega,pow_succ]
  ring

@[simp] lemma width_end (L J : ℕ) : width L J J = L := by simp [width]

lemma width_card {L J i : ℕ} (hL : 0 < L) (hi : i ≤ J) :
    (Icc i J).card ≤ width L J i := by
  rw [Nat.card_Icc]
  have he : J - i < 2^(J-i) := Nat.lt_two_pow_self
  exact le_trans (show J+1-i ≤ 2^(J-i) by omega) (Nat.le_mul_of_pos_right _ hL)

lemma width_identity {J i : ℕ} (m L : ℕ) (hi : i ≤ J) :
    (cut m i:ℝ)*(width L J i:ℝ)^4 = (m:ℝ)*L^4*16^J := by
  simp only [cut,width,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_pow,← pow_mul (2:ℝ),mul_comm (J-i),pow_mul]
  norm_num
  rw [show (16:ℝ)^J = 16^i*16^(J-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
  ring

end Moments
