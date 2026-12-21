import Moments.SpectralInput
import Moments.Transfer
import Moments.Arithmetic

noncomputable section
open Finset
namespace Moments

open Real

def rate (q : ℕ) := √((q:ℝ)⁻¹)

lemma rate_pos {q : ℕ} (hq : 0 < q) : 0 < rate q := by unfold rate; positivity

lemma Covers.rate_eq {V Γ : Type} [Fintype V] [DecidableEq V]
    {s : Sites V} {q d g : ℕ} {Y : Γ → V → ℝ} (c : Covers s q d g Y) :
    s.r = rate q := by
  unfold rate
  rw [inv_eq_of_mul_eq_one_right c.hr.rate,sqrt_sq s.rp.le]

def Ready (q g : ℕ) (C : ℝ) (d : ℕ) : Prop :=
  0 < d ∧ SieveSize q g C d

lemma prepared (q g : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ n, ∀ d ≥ n, Ready q g C d := by
  obtain ⟨n,h⟩ := sieve_eventually q g hc
  exact ⟨n+1,fun d hd => ⟨by omega,h d (by omega)⟩⟩

namespace Legs

variable {I : Type} [Fintype I] (p : Legs I)

def arithWeight (q d : ℕ) (a : I → Arithmetic) :=
  exp (∑ i, p.u i * (a i).rank) *
    ∏ i, ((a i).normalized q (p.a i) / (d:ℝ)^(a i).rank) ^ p.k i

lemma arith_eq {q : ℕ} (hq : 1 < q) (d : ℕ) {a : I → Arithmetic} {b : I → Spectrum}
    (hp : ∀ i, (a i).P4 q (p.a i) (b i)) :
    p.arithWeight q d a = p.moment d b := by
  unfold arithWeight moment
  simp_rw [fun i => (a i).identify hq (p.ha i) (hp i),fun i => (hp i).1]

def Conditions (q g : ℕ) (C : ℝ) (h : Shapes I) (d L : ℕ) : Prop :=
  Ready q g C d ∧ FixedScale p.base g (p.slack C h) (p.exponent h) (rate q) L ∧
    1024*(p.base:ℝ)*L^4 ≤ d

lemma admissible (q g : ℕ) {C : ℝ} (hc : 0 ≤ C) (h : Shapes I) :
    ∃ L n, ∀ d ≥ n, p.Conditions q g C h d L := by
  obtain ⟨n,hn⟩ := prepared q g hc
  obtain ⟨L,hL⟩ := fixed_scale p.base g (p.slack C h) (p.exponent h) (rate q)
  obtain ⟨r,hr⟩ := exists_nat_gt (1024*(p.base:ℝ)*L^4)
  exact ⟨L,n+r,fun d hd => ⟨hn d (by omega),hL,hr.le.trans
    (by exact_mod_cast (show r ≤ d by omega))⟩⟩

variable {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    {s : Sites V} {q d g L : ℕ} {Y : Γ → V → ℝ}
    {f : I → V → Spectrum} {b : Γ → I → Spectrum} {h : Shapes I} {C : ℝ}

def mixedCost (C : ℝ) (h : Shapes I) (L : ℕ) :=
  ordinaryCost p.base L (p.slack C h) (p.exponent h) (baseMass C)⁻¹

theorem analytic_mixed (c : Covers s q d g Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q g C h d L) :
    av (fun x => p.moment d (b x)) ≤ p.mixedCost C h L * (d:ℝ)^p.exponent h := by
  have he := hd.2.1
  rw [← c.rate_eq] at he
  exact ordinary (p.derive hd.1.1 hs c.bounded)
    (c.comparison hs.count hs.nonneg hd.1.2) he hd.2.2

theorem complete_mixed (c : Covers s q d g Y) (hs : Spectral s Y f b h C d)
    (hd : p.Conditions q g C h d L) (hq : 1 < q) (a : Γ → I → Arithmetic)
    (hp : ∀ x i, (a x i).P4 q (p.a i) (b x i)) :
    av (fun x => p.arithWeight q d (a x)) ≤ p.mixedCost C h L * (d:ℝ)^p.exponent h := by
  simp_rw [fun x => p.arith_eq hq d (hp x)]
  exact p.analytic_mixed c hs hd

end Legs

end Moments
