import Moments.LevelSum
import Moments.Supremum

noncomputable section
open Finset
namespace Moments

def tail (R s x : ℝ) := if R ≤ s then x else 0

lemma tail_nn {x : ℝ} (hx : 0 ≤ x) (R s : ℝ) : 0 ≤ tail R s x := by
  unfold tail; split <;> simp [hx]

lemma tail_le {x : ℝ} (hx : 0 ≤ x) (R s : ℝ) : tail R s x ≤ x := by
  unfold tail; split <;> simp [hx]

def weighted {Γ : Type} [Fintype Γ] (W : Γ → ℝ) (r : Γ → ℕ → ℕ) (R : ℝ) :=
  av (fun x => tail R (tower (r x)) (W x))

namespace Frame

variable {V Γ Ω : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω]
    {p : Params} {s : Sites V} {Y : Γ → V → ℝ} {X : Ω → V → ℝ}
    {c : ℕ → Coeff V} {W : Γ → ℝ} {f : V → Spectrum} {u : Γ → Spectrum}
    {U : ℝ} {d : ℕ} (F : Frame p s Y X c W f u U d)
    {R M : ℝ} {H L a j : ℕ} (w : Focus p d R M H L)

include F w

theorem witness {x : Γ} {r : ℕ → ℕ} (hr : Below r (u x)) (ht : R ≤ tower r) :
    (H:ℝ) ≤ 2*|Real.log s.r| * M ∧ ∃ a ∈ Icc 1 ⌊p.span d/R⌋₊,
      ∃ j ∈ range H, barrier (p.span d) j ≤
        |dot univ (s.signal f R (p.span d) M H a j) (Y x)| := by
  obtain ⟨a,ha,he⟩ := hr.witness w.level.rp (D:=p.span d) (F.watched.size x) ht
  have hp := (mem_Icc.mp ha).1
  have hu := he.trans (show (r a:ℝ) ≤ (u x).rank a by exact_mod_cast hr a hp)
  have hh := w.lens.detect hp F.watched.count (F.watched.euler x)
    (F.cmp.bounded x) w.supported (F.watched.size x) hu
  exact ⟨hh.1,a,ha,hh.2⟩

theorem union (r : Γ → ℕ → ℕ) (hr : ∀ x, Below (r x) (u x)) :
    weighted W r R ≤ ∑ a ∈ Icc 1 ⌊p.span d/R⌋₊, ∑ j ∈ range H,
      av (fun x => hit (barrier (p.span d) j)
        (dot univ (s.signal f R (p.span d) M H a j) (Y x)) (W x)) := by
  let Z := fun a j x => hit (barrier (p.span d) j)
    (dot univ (s.signal f R (p.span d) M H a j) (Y x)) (W x)
  have hn (a j : ℕ) (x : Γ) : 0 ≤ Z a j x := hit_nn (F.src.weight _) ..
  have hd (x : Γ) (a : ℕ) : 0 ≤ ∑ j ∈ range H, Z a j x := sum_nonneg (fun j _ => hn a j x)
  have he : weighted W r R ≤
      av (fun x => ∑ a ∈ Icc 1 ⌊p.span d/R⌋₊, ∑ j ∈ range H, Z a j x) := by
    apply av.mono
    intro x
    unfold tail
    split_ifs with ht
    · obtain ⟨a,ha,j,hj,hz⟩ := (F.witness w (hr x) ht).2
      refine le_trans ?_ (single_le_sum (fun a _ => hd x a) ha)
      exact le_trans (show W x ≤ Z a j x by unfold Z hit; rw [if_pos hz])
        (single_le_sum (fun j _ => hn a j x) hj)
    · exact sum_nonneg (fun a _ => hd x a)
  rw [av.sum _ (fun a x => ∑ j ∈ range H, Z a j x)] at he
  simp_rw [av.sum _ (Z _)] at he
  exact he

end Frame

end Moments
