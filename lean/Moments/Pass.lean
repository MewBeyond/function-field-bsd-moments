import Moments.Taylor

noncomputable section
open Finset
namespace Moments.Poly

open Real

lemma two_inv (h : ℕ) : (2:ℝ)⁻¹^h ≤ exp (-(h:ℝ)/2) := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp, log_pow]
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg h)).trans (by ring_nf; norm_num)

lemma damp {B : ℝ} (hb : 0 < B) : exp (-2*B) ≤ (2*B)⁻¹ := by
  rw [neg_mul,exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (show 0 < 2*B by positivity)
    (show 2*B ≤ exp (2*B) by linarith [add_one_le_exp (2*B)])

lemma relative {B x : ℝ} {h : ℕ} (hb : 0 < B) (hx : |x| ≤ B) (hh : 10*B ≤ h) :
    |square h x - exp x| ≤ 3/B * exp x := by
  have he : exp (2*x) + exp (-2*x) ≤ 2 * exp (2*B) := by
    rw [two_mul (exp _)]
    gcongr exp ?_ + exp ?_ <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  refine (error h x).trans ?_
  calc
    _ ≤ 3 * exp (-(h:ℝ)/2) * (2 * exp (2*B)) := by gcongr; exact two_inv h
    _ = 6 * exp (-(h:ℝ)/2+2*B) := by rw [exp_add]; ring
    _ ≤ 6 * exp (-2*B+x) := by gcongr 6 * exp ?_; linarith [(abs_le.mp hx).1]
    _ ≤ 6 * ((2*B)⁻¹ * exp x) := by rw [exp_add]; gcongr; exact damp hb
    _ = _ := by ring

theorem success {B x : ℝ} {h : ℕ} (hb : 6 ≤ B) (hx : |x| ≤ B) (hh : 10*B ≤ h) :
    exp x ≤ exp (6/B) * square h x := by
  have hp : 0 < B := by linarith
  have he := (abs_le.mp (relative hp hx hh)).1
  have hw : (1-3/B)*exp x ≤ square h x := by linarith
  calc
    _ ≤ (6/B + 1) * ((1 - 3/B) * exp x) := by
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (exp_pos _).le
      field_simp
      linarith
    _ ≤ (6/B + 1) * square h x := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (nn ..)

lemma price {V : Type} {s : Sites V} {P : ℝ} {f : (V → ℝ) → ℝ}
    (h : ℕ) (hp : 0 ≤ P) (hc : Price s P f) :
    Price s (2*h*P) (fun x => square h (f x)) := by
  have ht : Price s (h*P) (fun x => trunc h (f x)) := by
    unfold trunc
    refine Price.sum (range (h+1)) (fun j x => (f x/2)^j / j.factorial) (by positivity) ?_
    intro j hj
    simp only [div_eq_mul_inv]
    exact ((((hc.right _).power j).right _).weaken
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)) hp))
  simpa only [Nat.cast_ofNat,square,mul_assoc] using ht.power 2

end Moments.Poly
