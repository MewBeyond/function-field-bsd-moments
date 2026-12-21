import Moments.CyclePairs
import Moments.Geometry

noncomputable section
open Finset
namespace Moments.Cyclic

lemma sum_boole_nat {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then (1:ℕ) else 0) = #{x ∈ s | P x} := by
  simp

def multiplicity (s : Spectrum) (z : ℂ) : ℕ := #{i | s.root i * z = 1}

lemma nonzero (s : Spectrum) (i : Fin s.size) : s.root i ≠ 0 :=
  norm_pos_iff.mp ((zero_lt_one.trans_eq (s.unit i).symm))

lemma sum_counts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : Spectrum) :
    ∑ x ∈ phases a, ∑ y ∈ phases b, multiplicity s (x*y) =
      a.gcd b * s.rank (a.lcm b) := by
  rw [← sum_product']
  unfold multiplicity
  simp_rw [← sum_boole_nat]
  rw [sum_comm]
  simp_rw [sum_boole_nat]
  change ∑ i, pairCount a b (s.root i) = _
  simp_rw [fun i => pair_count ha hb (nonzero s i)]
  rw [Spectrum.rank,← sum_boole_nat,mul_sum]
  simp

lemma sum_fixed {a : ℕ} (ha : 0 < a) (s : Spectrum) :
    ∑ x ∈ phases a, multiplicity s (x*x) = a.gcd 2 * s.rank (step a) := by
  unfold multiplicity
  simp_rw [← sum_boole_nat,← sq]
  rw [sum_comm]
  simp_rw [sum_boole_nat]
  change ∑ i, fixedCount a (s.root i) = _
  simp_rw [fun i => fixed_count ha (nonzero s i)]
  rw [Spectrum.rank,← sum_boole_nat,mul_sum]
  simp

/-- Flip and symmetric/exterior splitting, stated on each eigenvalue. -/
structure Split {I : Type} (h : Shapes I) : Prop where
  flip : ∀ i j z, multiplicity (h.tensor i j) z = multiplicity (h.tensor j i) z
  halves : ∀ i z, multiplicity (h.tensor i i) z =
    multiplicity (h.sym i) z + multiplicity (h.alt i) z

variable {I : Type} {h : Shapes I}

lemma Split.diagonal (hs : Split h) (i : I) {a : ℕ} (ha : 0 < a) :
    (h.tensor i i).rank a = (h.sym i).rank a + (h.alt i).rank a := by
  have he := sum_counts ha ha (h.tensor i i)
  simp_rw [hs.halves,sum_add_distrib] at he
  rw [sum_counts ha ha,sum_counts ha ha,Nat.gcd_self,Nat.lcm_self,← mul_add] at he
  exact Nat.eq_of_mul_eq_mul_left ha he.symm

lemma Split.along {J : Type} (hs : Split h) (π : J → I) : Split (h.along π) :=
  ⟨fun i j => hs.flip (π i) (π j),fun i => hs.halves (π i)⟩

end Moments.Cyclic
