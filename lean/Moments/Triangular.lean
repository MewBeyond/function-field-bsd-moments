import Moments.Supremum
import Mathlib.LinearAlgebra.Eigenspace.Zero

noncomputable section
open Finset
namespace Moments

open Matrix Polynomial

lemma triangular_power {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (ht : T.BlockTriangular id) (a : ℕ) :
    (T^a).BlockTriangular id ∧ ∀ i, (T^a) i i = (T i i)^a := by
  induction a with
  | zero => exact ⟨by rw [pow_zero]; exact blockTriangular_one,fun i => by simp⟩
  | succ a ih =>
    rw [pow_succ]
    refine ⟨ih.1.mul ht,fun i => ?_⟩
    rw [mul_apply,sum_eq_single i,ih.2,pow_succ]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · rw [ih.1 h, zero_mul]
      · rw [ht h,mul_zero]
    · simp

lemma mult_linear_prod {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    rootMultiplicity 1 (∏ i ∈ S, (X - C (z i))) =
      ∑ i ∈ S, if z i = 1 then (1:ℕ) else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact rootMultiplicity_eq_zero (by simp)
  | @insert i U hi ih =>
    have hn : ∏ k ∈ U, (X - C (z k)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
    rw [prod_insert hi, sum_insert hi,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      rootMultiplicity_X_sub_C, ih]
    simp only [@eq_comm ℂ 1 (z i)]

/-- Upper triangular geometric Frobenius in a complex realization,
with the eigenvalues normalized by q. -/
structure Realization (s : Spectrum) where
  T : Matrix (Fin s.size) (Fin s.size) ℂ
  triangular : T.BlockTriangular id
  diagonal : ∀ i, T i i = s.root i

namespace Realization

variable {s : Spectrum} (f : Realization s)

def action (a : ℕ) := Matrix.toLin' (f.T ^ a)

lemma characteristic (a : ℕ) :
    (f.action a).charpoly = ∏ i, (X - C (s.root i ^ a)) := by
  have he := triangular_power f.triangular a
  rw [action,charpoly_toLin',charpoly_of_upperTriangular _ he.1]
  simp only [he.2,f.diagonal]

theorem rank_multiplicity (a : ℕ) :
    (f.action a).charpoly.rootMultiplicity 1 = s.rank a := by
  rw [f.characteristic,mult_linear_prod,Spectrum.rank]
  simp

end Realization

/-- Rationalized Kummer classes on a free basis after scalar extension.
Only linear independence and the geometric Frobenius action are specified. -/
structure Kummer (s : Spectrum) (r : ℕ → ℕ) where
  rep : Realization s
  classes : ∀ a, 0 < a → (Fin (r a) → ℂ) →ₗ[ℂ] (Fin s.size → ℂ)
  independent : ∀ a ha, Function.Injective (classes a ha)
  invariant : ∀ a ha x, rep.action a (classes a ha x) = classes a ha x

namespace Kummer

variable {s : Spectrum} {r : ℕ → ℕ} (k : Kummer s r)

include k

theorem rank_order : Below r s := by
  intro a ha
  let f : Module.End ℂ (Fin s.size → ℂ) := k.rep.action a
  let g := (k.classes a ha).codRestrict (f.eigenspace 1)
    (fun x => Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact k.invariant a ha x))
  have hinj : Function.Injective g := fun _ _ he =>
    k.independent a ha (congrArg Subtype.val he)
  have hu := (LinearMap.finrank_le_finrank_of_injective hinj).trans
    (LinearMap.finrank_eigenspace_le f 1)
  rw [Module.finrank_pi,Fintype.card_fin] at hu
  rw [← k.rep.rank_multiplicity a]
  exact hu

end Kummer

end Moments
