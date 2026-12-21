import Moments.Higher

noncomputable section
open Finset
namespace Moments.Legs

open Real

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)
variable [Fintype V] {C : ℝ} {M : ℕ} {h : Shapes I}

def test (i : I) (M l : ℕ) : ℝ :=
  weight M l * p.beta i l / l

lemma is_test (i : I) (hM : 0 < M) : Sites.Test (p.test i M) (p.scale i) M := by
  constructor
  · intro l hl
    simp [test, weight_zero hM hl.le]
  intro l hl
  rw [test, abs_div,abs_mul,abs_of_nonneg (weight_nonneg ..),
    abs_of_pos (by positivity : (0:ℝ)<l)]
  apply div_le_self (mul_nonneg (weight_nonneg M l) (abs_nonneg (p.beta i l)))
    (show 1 ≤ (l:ℝ) by exact_mod_cast hl) |>.trans
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le ..)).trans (p.beta_abs _ _)

lemma test_eq (i : I) (M l : ℕ) :
    p.k i * Radial.filterWeight (p.a i) M l = p.test i M l := by
  unfold Radial.filterWeight test beta scale
  split_ifs <;> ring

omit [Fintype V] in
lemma test_terms (X : V → ℝ) (i : I) (M : ℕ) (v : V) :
    p.test i M (s.deg v)*s.term (f i) X v 1 +
    p.test i M (2*s.deg v)*s.term (f i) X v 2 =
      p.first s f M i v * X v + p.second s f M i v / 2 * X v^2 := by
  have hp := s.pos v
  simp only [test,Sites.term,first,second,Nat.cast_mul,Nat.cast_ofNat,pow_one]
  field_simp

lemma contribution [Fintype I] (X : V → ℝ) (i : I) {b : Spectrum} (hM : 0 < M)
    {d : ℝ} (hd : 0 < d) (hm : p.base ∣ M) (hx : ∀ v, |X v| ≤ 1)
    (hc : s.Count C) (hc' : 0 ≤ C) (he : s.Euler (f i) X b C M)
    (hbudget : exp (p.u i/p.k i) * M ≤ 3/4*d) :
    b.logWeight (p.a i) d (p.k i) (p.u i) ≤
      (∑ v, (p.first s f M i v * X v + p.second s f M i v / 2 * X v^2)) +
      p.scale i * Sites.eulerCost C + p.k i * (b.size*(2*p.a i/M)) := by
  have ht := s.two_powers (f i) X (p.is_test i hM) (p.scale_pos i).le hc' hc le_rfl he hx
  simp_rw [p.test_terms s f X i M] at ht
  have hb := b.logWeight_le (p.ha i) hM (dvd_trans (p.base_multiple i) hm) hd (p.hk i) hbudget
  rw [mul_add, mul_sum] at hb
  simp_rw [← mul_assoc (p.k i) (Radial.filterWeight _ _ _), p.test_eq] at hb
  linarith [le_abs_self ((∑ l ∈ Icc 1 M, p.test i M l * (-b.tr l)) -
      ∑ v, (p.first s f M i v * X v + p.second s f M i v / 2 * X v^2))]

end Moments.Legs
