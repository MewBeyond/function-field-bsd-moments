import Moments.CentralLimit

noncomputable section
open Finset
namespace Moments

open Filter Topology Real

/-- Numerical invariants in the all-place BSD formula. -/
structure Arithmetic where
  rank : ℕ
  shaOrder : ℕ
  reg : ℝ
  eulerChar : ℤ
  components : ℕ
  tors : ℕ
  dualTors : ℕ

namespace Arithmetic

variable (x : Arithmetic)

def raw (q a : ℕ) : ℝ :=
  ((x.shaOrder : ℝ) * x.reg * (((q : ℝ)^a)^x.eulerChar) * x.components) /
    ((x.tors:ℝ) * x.dualTors)

def normalized (q a : ℕ) := x.raw q a / (a*log q)^x.rank

/-- The order equality and the one-sided specialization of the leading term
in the variable s minus one. The order field includes all primary parts. -/
def P4 (q a : ℕ) (s : Spectrum) : Prop :=
  x.rank = s.rank a ∧
    Tendsto (fun t => s.eulerValue a (a*log q) t / t ^ x.rank)
      (𝓝[>] 0) (𝓝 (x.raw q a))

theorem identify {q a : ℕ} (hq : 1 < q) (ha : 0 < a)
    {s : Spectrum} (h : x.P4 q a s) : x.normalized q a = s.leading a := by
  have hl := log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have hp : 0 < (a:ℝ)*log q := by positivity
  have he := h.2
  rw [h.1] at he
  rw [normalized, h.1, tendsto_nhds_unique he (s.leading_limit a hp), mul_div_cancel_right₀]
  exact (pow_pos hp _).ne'

end Arithmetic

end Moments
