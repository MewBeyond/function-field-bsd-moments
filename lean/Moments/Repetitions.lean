import Moments.Geometry

noncomputable section
open Finset
namespace Moments

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

structure Merge (p : Legs I) (b : Legs J) (π : I → J) : Prop where
  levels : ∀ i, p.a i = b.a (π i)
  powers : ∀ j, (∑ i with π i = j, p.k i) = b.k j
  ranks : ∀ j, (∑ i with π i = j, p.u i) = b.u j

namespace Merge

variable {p : Legs I} {b : Legs J} {π : I → J} (z : Merge p b π)

lemma collect {u : I → ℝ} {v : J → ℝ} (hv : ∀ j, (∑ i with π i = j, u i) = v j)
    (f : J → ℝ) : (∑ i, u i * f (π i)) = ∑ j, v j * f j := by
  rw [← sum_fiberwise univ π (fun i => u i * f (π i))]
  apply sum_congr rfl
  intro j _
  rw [← hv,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

include z

lemma collect_pair (f : J → J → ℝ) :
    (∑ i, ∑ j, p.k i * (p.k j * f (π i) (π j))) =
     ∑ i, ∑ j, b.k i * (b.k j * f i j) := by
  simp_rw [← mul_sum,fun i => collect z.powers (f (π i))]
  exact collect z.powers (fun i => ∑ j, b.k j * f i j)

theorem exponent (h : Shapes J) : p.exponent (h.along π) = b.exponent h := by
  simp only [Legs.exponent,Legs.variance,Legs.bias,Shapes.along,z.levels,mul_assoc]
  congr 2
  · exact z.collect_pair (fun i j => ((b.a i).gcd (b.a j):ℝ) *
      (h.tensor i j).rank ((b.a i).lcm (b.a j)))
  · exact collect z.powers (fun i => ((b.a i).gcd 2:ℝ) *
      (((h.sym i).rank (step (b.a i)):ℝ) - (h.alt i).rank (step (b.a i))))

theorem moment {d : ℝ} (hd : 0 < d) (s : J → Spectrum) :
    p.moment d (fun i => s (π i)) = b.moment d s := by
  rw [← p.exp_moment hd,← b.exp_moment hd]
  simp only [Legs.logMoment,Spectrum.logWeight,z.levels,sum_add_distrib]
  exact congrArg Real.exp (congrArg₂ (· + ·)
    (collect z.ranks (fun j => ((s j).rank (b.a j):ℝ)))
    (collect z.powers (fun j => Real.log ((s j).leading (b.a j)) -
      ((s j).rank (b.a j):ℝ) * Real.log d)))

end Merge

end Moments
