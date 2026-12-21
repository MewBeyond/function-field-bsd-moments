import Moments.FullBSD

noncomputable section
open Finset
namespace Moments.Spectrum

open scoped ComplexConjugate

def omitRoot (z : ℂ) := if z = 1 then 1 else 1-z

lemma omit_conj (z : ℂ) : omitRoot (conj z) = conj (omitRoot z) := by
  by_cases h : z = 1
  · simp [h,omitRoot]
  have hz : conj z ≠ 1 := fun he => h (by simpa using congrArg conj he)
  simp [omitRoot,h,hz]

lemma omit_norm (z : ℂ) : ‖omitRoot z‖ = factor z := by
  unfold omitRoot factor
  split <;> simp

lemma omit_fixed {z : ℂ} (hz : ‖z‖ = 1) (h : conj z = z) :
    omitRoot z = (factor z : ℂ) := by
  by_cases h1 : z=1
  · simp [h1,omitRoot,factor]
  have hre : z.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq hz)
  rw [omitRoot,if_neg h1,factor,if_neg h1,← Complex.conj_eq_iff_re.mp h]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hre)]

lemma omit_pair (z : ℂ) :
    omitRoot z * omitRoot (conj z) = (factor z : ℂ) * (factor (conj z) : ℂ) := by
  rw [← omit_norm,← omit_norm,omit_conj,Complex.mul_conj,Complex.norm_conj,
    ← Complex.sq_norm,Complex.ofReal_pow,sq]

structure Reality (s : Spectrum) where
  swap : Fin s.size → Fin s.size
  twice : Function.Involutive swap
  pair : ∀ i, s.root (swap i) = conj (s.root i)

variable {s : Spectrum} (z : Reality s)

include z

lemma paired (a : ℕ) (t : Finset (Fin s.size)) (ht : ∀ i ∈ t, z.swap i ∈ t) :
    ∏ i ∈ t, omitRoot (s.root i^a) =
      ∏ i ∈ t, (factor (s.root i^a) : ℂ) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have hh : s.root (z.swap i)^a = conj (s.root i^a) := by rw [z.pair,map_pow]
    have hs := erase_ssubset hi
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => (factor (s.root j^a):ℂ)) hi]
    by_cases he : z.swap i = i
    · have hw : ∀ j ∈ t.erase i, z.swap j ∈ t.erase i := by
        intro j hj
        obtain ⟨hne,hmem⟩ := mem_erase.mp hj
        exact mem_erase.mpr ⟨fun heq => hne (z.twice.injective (heq.trans he.symm)),ht j hmem⟩
      rw [he] at hh
      rw [ih _ hs hw,omit_fixed (by rw [norm_pow,s.unit,one_pow]) hh.symm]
    have hk : z.swap i ∈ t.erase i := mem_erase.mpr ⟨he,ht i hi⟩
    have hx : ∀ j ∈ (t.erase i).erase (z.swap i), z.swap j ∈ (t.erase i).erase (z.swap i) := by
      intro j hj
      obtain ⟨hne,hmem⟩ := mem_erase.mp hj
      obtain ⟨heq,hmem⟩ := mem_erase.mp hmem
      exact mem_erase.mpr ⟨fun h1 => heq (z.twice.injective h1),mem_erase.mpr
        ⟨fun h1 => hne ((z.twice j).symm.trans (congrArg _ h1)),ht j hmem⟩⟩
    rw [← mul_prod_erase _ _ hk,← mul_prod_erase _ (fun j => (factor (s.root j^a):ℂ)) hk,
      ih _ ((erase_ssubset hk).trans hs) hx,← mul_assoc,← mul_assoc,hh,omit_pair]

theorem real_leading (a : ℕ) :
    ∏ i, omitRoot (s.root i^a) = (s.leading a:ℂ) := by
  rw [paired z a univ (by simp),leading,Complex.ofReal_prod]

end Moments.Spectrum
