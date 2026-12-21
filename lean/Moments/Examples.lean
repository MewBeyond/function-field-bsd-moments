import Moments.ExponentRange

noncomputable section
open Finset
namespace Moments.Examples

variable (p : Legs Unit) (h : Shapes Unit)

def constantMultiplicities (c : ℕ) (s : ℝ) : Prop :=
  ∀ e : ℕ, 0 < e → (h.tensor () ()).rank e = c ∧
    ((h.sym ()).rank e:ℝ) - (h.alt ()).rank e = s

lemma exponent (c : ℕ) (s : ℝ) (hc : constantMultiplicities h c s) :
    p.exponent h = (p.k ()^2 * p.a () * c + p.k () * (p.a ()).gcd 2 * s) / 2 := by
  simp [Legs.exponent,Legs.variance,Legs.bias,
    (hc _ (p.ha ())).1,(hc _ (step_pos (p.ha ()))).2,sq]

def Three (x y z : ℝ) : Prop :=
  (p.a () = 1 → p.exponent h = x) ∧
  (p.a () = 2 → p.exponent h = y) ∧
  (p.a () = 3 → p.exponent h = z)

theorem ordinary (hc : constantMultiplicities h 2 0) :
    Three p h (p.k ()^2) (2*p.k ()^2) (3*p.k ()^2) := by
  unfold Three
  rw [exponent p h 2 0 hc]
  refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] <;> push_cast <;> ring

theorem symplectic (hc : constantMultiplicities h 1 (-1)) :
    Three p h (p.k ()*(p.k ()-1)/2) (p.k ()*(p.k ()-1)) ((3*p.k ()^2-p.k ())/2) := by
  unfold Three
  rw [exponent p h 1 (-1) hc]
  refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] <;> norm_num <;> ring

theorem product (hc : constantMultiplicities h 3 (-1)) :
    Three p h ((3*p.k ()^2-p.k ())/2) (3*p.k ()^2-p.k ()) ((9*p.k ()^2-p.k ())/2) := by
  unfold Three
  rw [exponent p h 3 (-1) hc]
  refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] <;> norm_num <;> ring

end Moments.Examples
