import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2

/-!
Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R2` of the skewed-range
Second Hardy-Littlewood step (`69 ≤ y`, `2 * y < x`, `(x + y).Prime`).

Unconditionally proves:
1. Opposite parity `x % 2 ≠ y % 2` and mod-6 residue `(x + y) % 6 = 1 ∨ (x + y) % 6 = 5`
   from `(x + y).Prime` and `x + y ≥ 208`.
2. Explicit prime-counting lower bound `19 ≤ Nat.primeCounting y` (from `69 ≤ y`).

Splits the skewed regime `2 * y < x` at the square threshold `x = y^2`:
- `H1`: Moderate skew `2 * y < x ≤ y^2`.
- `H2`: Extreme skew `y^2 < x` (short-interval regime `y < √x`).
-/

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R2 of step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2
-- Credit: @danwahl

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2

open scoped Nat.Prime

private lemma prime_mod6_of_gt_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h3nd : ¬ (3 ∣ p) := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

private lemma pi_ge_19 {y : ℕ} (hy : 69 ≤ y) : 19 ≤ Nat.primeCounting y := by
  have h69 : Nat.primeCounting 69 = 19 := by decide
  calc 19 = Nat.primeCounting 69 := h69.symm
    _ ≤ Nat.primeCounting y := Nat.monotone_primeCounting hy

/-- Moderate skew `69 ≤ y`, `2 * y < x ≤ y^2`, opposite parity, `(x + y)` prime (mod 6 in `{1, 5}`),
and `19 ≤ π y`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 69 ≤ y → 2 * y < x → x ≤ y ^ 2 → x % 2 ≠ y % 2 →
    19 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Extreme skew `69 ≤ y`, `y^2 < x` (short interval `y < √x`), opposite parity, `(x + y)` prime
(mod 6 in `{1, 5}`), and `19 ≤ π y`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 69 ≤ y → y ^ 2 < x → x % 2 ≠ y % 2 →
    19 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H2 := by
  intro h1 h2 x y hy h2y hprime
  have hgt3 : 3 < x + y := by omega
  have hmod6 : (x + y) % 6 = 1 ∨ (x + y) % 6 = 5 := prime_mod6_of_gt_three hprime hgt3
  have hpar : x % 2 ≠ y % 2 := by omega
  have hpi : 19 ≤ Nat.primeCounting y := pi_ge_19 hy
  by_cases hsq : x ≤ y ^ 2
  · exact h1 x y hy h2y hsq hpar hpi hprime hmod6
  · exact h2 x y hy (by omega) hpar hpi hprime hmod6

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2
