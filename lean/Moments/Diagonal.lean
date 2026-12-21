import Moments.PhaseMultiplicity

noncomputable section
open Finset
namespace Moments

lemma Spectrum.rank_mono (s : Spectrum) {e a : ℕ} (h : e ∣ a) : s.rank e ≤ s.rank a := by
  obtain ⟨b,rfl⟩ := h
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [pow_mul,(mem_filter.mp hi).2,one_pow]

namespace Legs

variable {I : Type} (p : Legs I) (h : Shapes I) (i : I)

def diagonal : ℝ := p.variance h i i + p.bias h i

def defect : ℝ :=
  ((h.tensor i i).rank (p.a i) : ℝ) - (h.tensor i i).rank (step (p.a i)) +
    2*(h.sym i).rank (step (p.a i))

theorem defect_nonneg : 0 ≤ p.defect h i := by
  have hu : ((h.tensor i i).rank (step (p.a i)) : ℝ) ≤ (h.tensor i i).rank (p.a i) :=
    by exact_mod_cast Spectrum.rank_mono _ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  exact add_nonneg (sub_nonneg.mpr hu) (by positivity)

theorem defect_zero : p.defect h i = 0 ↔
    (h.tensor i i).rank (p.a i) = (h.tensor i i).rank (step (p.a i)) ∧
    (h.sym i).rank (step (p.a i)) = 0 := by
  have hu : ((h.tensor i i).rank (step (p.a i)) : ℝ) ≤ (h.tensor i i).rank (p.a i) :=
    by exact_mod_cast Spectrum.rank_mono _ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  unfold defect
  rw [add_eq_zero_iff_of_nonneg (sub_nonneg.mpr hu) (by positivity)]
  simp [sub_eq_zero]

theorem diagonal_identity (hs : Cyclic.Split h) :
    p.diagonal h i = p.k i * (p.a i).gcd 2 *
      ((p.k i * step (p.a i) - 1) * (h.tensor i i).rank (p.a i) + p.defect h i) := by
  have he : ((step (p.a i)):ℝ) * (p.a i).gcd 2 = p.a i := by exact_mod_cast step_mul _
  rw [diagonal,variance,bias,Nat.lcm_self,Nat.gcd_self,defect,hs.diagonal i (step_pos (p.ha i))]
  push_cast
  linear_combination - p.k i ^ 2 * ((h.tensor i i).rank (p.a i):ℝ) * he

theorem diagonal_nonneg (hs : Cyclic.Split h) (hk : 1 ≤ p.k i * step (p.a i)) :
    0 ≤ p.diagonal h i := by
  rw [p.diagonal_identity h i hs]
  exact mul_nonneg (mul_nonneg (p.hk i).le (Nat.cast_nonneg _))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg _)) (p.defect_nonneg h i))

def negativeCost : ℝ :=
  ((p.a i).gcd 2:ℝ) * (h.tensor i i).rank (p.a i) / (4 * step (p.a i))

theorem diagonal_completion (hs : Cyclic.Split h) :
    p.diagonal h i + p.negativeCost h i =
      p.negativeCost h i * (2*p.k i*step (p.a i) - 1)^2 +
        p.k i * (p.a i).gcd 2 * p.defect h i := by
  have he : 0 < (step (p.a i):ℝ) := by exact_mod_cast step_pos (p.ha i)
  rw [p.diagonal_identity h i hs,negativeCost]
  field_simp
  ring

theorem diagonal_bound (hs : Cyclic.Split h) : 0 ≤ p.diagonal h i + p.negativeCost h i := by
  rw [p.diagonal_completion h i hs]
  have hu := p.hk i
  have hd := p.defect_nonneg h i
  unfold negativeCost
  positivity

def ExactAt (t : ℝ) :=
  p.k i * step (p.a i) = t ∧
  (h.tensor i i).rank (p.a i) = (h.tensor i i).rank (step (p.a i)) ∧
  (h.sym i).rank (step (p.a i)) = 0

theorem diagonal_zero (hs : Cyclic.Split h) (hk : 1 ≤ p.k i * step (p.a i))
    (hp : 0 < (h.tensor i i).rank 1) : p.diagonal h i = 0 ↔ p.ExactAt h i 1 := by
  have hx : 0 < (p.a i).gcd 2 := Nat.gcd_pos_of_pos_left _ (p.ha i)
  have h1 : 0 < ((h.tensor i i).rank (p.a i):ℝ) :=
    by exact_mod_cast hp.trans_le (Spectrum.rank_mono _ (one_dvd _))
  have hw : 0 < p.k i * (p.a i).gcd 2 := mul_pos (p.hk i) (by positivity)
  rw [p.diagonal_identity h i hs,mul_eq_zero,or_iff_right hw.ne',
    add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hk) h1.le) (p.defect_nonneg h i),
    mul_eq_zero, or_iff_left h1.ne', sub_eq_zero,p.defect_zero]
  rfl

theorem diagonal_min (hs : Cyclic.Split h) (hp : 0 < (h.tensor i i).rank 1) :
    p.diagonal h i + p.negativeCost h i = 0 ↔ p.ExactAt h i (1/2) := by
  have hx : 0 < (p.a i).gcd 2 := Nat.gcd_pos_of_pos_left _ (p.ha i)
  have h1 : 0 < ((h.tensor i i).rank (p.a i):ℝ) :=
    by exact_mod_cast hp.trans_le (Spectrum.rank_mono _ (one_dvd _))
  have hw : 0 < p.k i * (p.a i).gcd 2 := mul_pos (p.hk i) (by positivity)
  have he := step_pos (p.ha i)
  have hu : 0 < p.negativeCost h i := by unfold negativeCost; positivity
  rw [p.diagonal_completion h i hs,
    add_eq_zero_iff_of_nonneg (mul_nonneg hu.le (sq_nonneg _))
      (mul_nonneg hw.le (p.defect_nonneg h i)),
    mul_eq_zero,or_iff_right hu.ne',sq_eq_zero_iff, mul_eq_zero,or_iff_right hw.ne',
    p.defect_zero,ExactAt]
  exact and_congr_left (fun _ => by constructor <;> intro hz <;> linarith)

end Legs

end Moments
