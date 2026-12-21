import Moments.Legs

noncomputable section
open Finset
namespace Moments

/-- Linear and quadratic coefficients used in the comparison. -/
structure Coeff (V : Type) where
  lin : V → ℝ
  quad : V → ℝ

def Coeff.cost {V : Type} [Fintype V] (c : Coeff V) : ℝ :=
  ∑ v, (c.quad v + (c.lin v)^2/2)

def Coeff.atSign {V : Type} (c : Coeff V) (v : V) (x : ℝ) : ℝ :=
  c.lin v * x + c.quad v * x^2

namespace Legs

variable {I V : Type} (p : Legs I) (s : Sites V) (f : I → V → Spectrum)

def first (M : ℕ) (i : I) (v : V) : ℝ :=
  weight M (s.deg v) * p.beta i (s.deg v) * s.w v * (f i v).tr 1

def second (M : ℕ) (i : I) (v : V) : ℝ :=
  weight M (2*s.deg v) * p.beta i (2*s.deg v) * s.w v^2 * (f i v).tr 2

def coeff [Fintype I] (M : ℕ) : Coeff V :=
  ⟨fun v => ∑ i, p.first s f M i v, fun v => (∑ i, p.second s f M i v)/2⟩

lemma first_pair (M : ℕ) (i j : I) (v : V) :
    p.first s f M i v * p.first s f M j v =
    p.scale i * p.scale j *
    (if (p.a i).lcm (p.a j) ∣ s.deg v then
      weight M (s.deg v)^2 * (s.w v^2 * ((f i v).tr 1 * (f j v).tr 1)) else 0) := by
  unfold first beta
  simp only [Nat.lcm_dvd_iff]
  by_cases h : p.a i ∣ s.deg v <;> by_cases k : p.a j ∣ s.deg v <;> simp [h,k]
  ring

lemma second_pair (M : ℕ) (i : I) (v : V) :
    p.second s f M i v = p.scale i *
      ((if step (p.a i) ∣ s.deg v then weight M (2*s.deg v) *
        (s.w v^2 * (f i v).symTrace 1) else 0) -
       (if step (p.a i) ∣ s.deg v then weight M (2*s.deg v) *
        (s.w v^2 * (f i v).altTrace 1) else 0)) := by
  unfold second beta
  simp only [step_dvd (p.ha i), ← Spectrum.square_component]
  split_ifs <;> ring

lemma cutoff [Fintype I] {M : ℕ} (hM : 0 < M) {v : V} (h : M ≤ s.deg v) :
    (p.coeff s f M).lin v = 0 ∧ (p.coeff s f M).quad v = 0 := by
  have ht : M ≤ 2*s.deg v := by omega
  simp [coeff,first,second,weight_zero hM h,weight_zero hM ht]

def joint (C : ℝ) (M : ℕ) (h : Shapes I) [Fintype V] : Prop :=
  (∀ i j, s.Trace C M (fun v n => (f i v).tr n * (f j v).tr n) (h.tensor i j)) ∧
  (∀ i, s.Trace C M (fun v => (f i v).symTrace) (h.sym i)) ∧
  (∀ i, s.Trace C M (fun v => (f i v).altTrace) (h.alt i))

end Legs

end Moments
