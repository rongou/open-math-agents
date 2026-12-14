import Mathlib

namespace OMA.S_oeis_a113571

/-- An unreduced numerator and denominator of the nth harmonic sum. -/
def harmonicParts : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let (p, q) := harmonicParts k
    (p * (k + 1) + q, q * (k + 1))

def harmonicSum (k : ℕ) : ℚ :=
  let (p, q) := harmonicParts k
  mkRat (Int.ofNat p) q

def dividesPart (d k : ℕ) : Prop :=
  d ∣ (harmonicSum k).num.natAbs ∨ d ∣ (harmonicSum k).den

/-- Indices at which A110545 equals k. -/
def firstAt (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ 0 < k ∧ dividesPart d k ∧
    ∀ j : Fin k, 0 < j.val → ¬ dividesPart d j.val}

/-- The conjectured last-occurrence indices for k = 1 through 14. -/
def proposed : Fin 14 → ℕ :=
  ![1, 3, 11, 25, 137, 49, 363, 761, 7129, 7381, 83711, 6617, 72072, 1117]

theorem main : ∀ i : Fin 14, IsGreatest (firstAt (i.val + 1)) (proposed i) := by
  sorry

end OMA.S_oeis_a113571
