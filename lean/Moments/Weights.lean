import Moments.Euler

noncomputable section
open Finset
namespace Moments

/-- A finite list of signed local modes. Period one also represents
compactly supported cohomology in degrees zero and one. -/
structure Packet where
  size : ℕ
  deg : Fin size → ℕ
  degree : ∀ i, 0 < deg i
  root : Fin size → ℂ
  sign : Fin size → ℝ
  unit : ∀ i, |sign i| ≤ 1

namespace Packet

variable (p : Packet)

def value (n : ℕ) :=
  ∑ i, if p.deg i ∣ n then (p.deg i:ℝ)*p.sign i * (p.root i^(n/p.deg i)).re else 0

structure Pure (r C : ℝ) : Prop where
  weight : ∀ i, ‖p.root i‖ ≤ r^(p.deg i)
  length : ∑ i, (p.deg i:ℝ) ≤ C

lemma estimate {r C : ℝ} (hr : 0 < r) (h : p.Pure r C) (n : ℕ) :
    |p.value n| ≤ C*r^n := by
  apply (abs_sum_le_sum_abs ..).trans
  have he := mul_le_mul_of_nonneg_right h.length (pow_nonneg hr.le n)
  rw [sum_mul] at he
  refine (sum_le_sum ?_).trans he
  intro i _
  split_ifs with hd
  · have hu : |(p.root i^(n/p.deg i)).re| ≤ r^n := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (h.weight i) _).trans_eq
        (by rw [← pow_mul,Nat.mul_div_cancel' hd])
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (p.deg i) : (0:ℝ) ≤ _)]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (p.unit i)) hu
      (abs_nonneg _) (by positivity)
  · rw [abs_zero]; positivity

end Packet

namespace Sites

variable {V : Type} [Fintype V] (s : Sites V) (C : ℝ) (d : ℕ)

/-- Closed point data for the complete curve, with every degree through d. -/
structure PointData where
  zeta : Spectrum
  size : 2+(zeta.size:ℝ) ≤ C
  window : ∀ v, s.deg v ≤ d
  formula : ∀ n ∈ Icc 1 d,
    s.pointSum (fun _ _ => 1) n = 1 + (s.r^n)^2 - s.r^n*zeta.tr n

variable {s C d}

theorem PointData.count (h : s.PointData C d) : s.Count C := by
  intro n
  have hp : 0 ≤ C := by linarith [h.size,Nat.cast_nonneg (α:=ℝ) h.zeta.size]
  by_cases hn : n ∈ Icc 1 d
  · have he : n*(∑ v ∈ s.layer n, s.w v^2) ≤ s.pointSum (fun _ _ => 1) n := by
      rw [mul_sum,layer,sum_filter,pointSum]
      apply sum_le_sum
      intro v _
      split_ifs with h1 h2
      · rw [h1,s.degree_le h1,mul_one]
      · exact (h2 (h1 ▸ dvd_refl _)).elim
      · positivity
      · exact le_rfl
    rw [h.formula n hn] at he
    have hr := pow_nonneg s.rp.le n
    have h1 : s.r^n ≤ 1 := pow_le_one₀ s.rp.le s.r1
    have ha := (neg_le_abs _).trans (h.zeta.tr_abs n)
    nlinarith [h.size,pow_le_one₀ hr h1 (n:=2),
      mul_le_mul_of_nonneg_left ha hr,
      mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) h.zeta.size) h1]
  have he : s.layer n = ∅ := by
    ext v
    simp only [in_layer,notMem_empty,iff_false]
    exact fun h1 => hn (h1 ▸ mem_Icc.mpr ⟨s.pos v,h.window v⟩)
  simpa only [he,sum_empty,mul_zero] using hp

end Sites

end Moments
