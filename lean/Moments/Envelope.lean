import Moments.LegFilter

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)
variable [Fintype V] {C : ℝ} {M : ℕ} {h : Shapes I}

variable [Fintype I]

def margin : ℝ := ∑ i, exp (p.u i/p.k i)

def amount : ℝ := ∑ i, p.scale i

lemma amount_nonneg : 0 ≤ p.amount := sum_nonneg fun i _ => (p.scale_pos i).le

lemma margin_le (i : I) : exp (p.u i/p.k i) ≤ p.margin :=
  single_le_sum (f:=fun i => exp (p.u i/p.k i))
    (fun _ _ => (exp_pos _).le) (mem_univ i)

lemma allowance {d : ℝ} (i : I) (hb : 2 * p.margin * M ≤ d) :
    exp (p.u i/p.k i) * M ≤ 3/4*d := by
  nlinarith [mul_le_mul_of_nonneg_right (p.margin_le i) (Nat.cast_nonneg (α:=ℝ) M),
    mul_nonneg (exp_pos (p.u i/p.k i)).le (Nat.cast_nonneg (α:=ℝ) M)]

lemma site_total (M : ℕ) (X : V → ℝ) :
    (∑ i, ∑ v, (p.first s f M i v * X v + p.second s f M i v / 2 * X v^2)) =
    ∑ v, (p.coeff s f M).atSign v (X v) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [Coeff.atSign,coeff,sum_add_distrib, sum_mul,sum_div]

omit [Fintype I] in
lemma cost_at (i : I) {d b : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hb : b ≤ C*d) (hm : M ≤ d) :
    p.scale i * Sites.eulerCost C + p.k i * (b * (2*p.a i / M)) ≤
      p.scale i * (Sites.eulerCost C + 2*C) * (d / M) := by
  have hc : 0 ≤ Sites.eulerCost C := by unfold Sites.eulerCost; positivity
  have hi := p.scale_pos i
  have hl : 1 ≤ d/M := (one_le_div (by positivity)).mpr hm
  have ht : b * p.scale i ≤ C*d*p.scale i :=
    mul_le_mul_of_nonneg_right hb hi.le
  have hs := le_mul_of_one_le_right (mul_nonneg hi.le hc) hl
  unfold scale at *
  field_simp at hs ⊢
  linarith

def rootCost (C : ℝ) := p.amount * (Sites.eulerCost C + 2*C)

theorem envelope {d : ℕ} (hM : 0 < M) (hm : p.base ∣ M) (hl : M ≤ d)
    (hb : 2*p.margin * M ≤ d) (hc : s.Count C) (hC : 0 ≤ C)
    (X : V → ℝ) (hx : ∀ v, |X v| ≤ 1) (b : I → Spectrum)
    (hsize : ∀ i, ((b i).size : ℝ) ≤ C*d)
    (he : ∀ i, s.Euler (f i) X (b i) C d) :
    p.moment d b ≤ exp ((∑ v, (p.coeff s f M).atSign v (X v)) +
      p.rootCost C * (d/M)) := by
  have hd : (0:ℝ) < d := by exact_mod_cast hM.trans_le hl
  rw [← p.exp_moment hd b, exp_le_exp, logMoment, ← p.site_total, rootCost, amount, sum_mul,
    sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht : s.Euler (f i) X (b i) C M := ⟨(he i).1,fun n hn =>
    (he i).2 n (Icc_subset_Icc le_rfl hl hn)⟩
  refine (p.contribution s f X i hM hd hm hx hc hC ht (p.allowance i hb)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (p.cost_at i hM hC (hsize i) (by exact_mod_cast hl))

end Moments.Legs
