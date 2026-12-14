import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2

/-!
Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R2` of the balanced-range
Second Hardy-Littlewood step (`69 ≤ y ≤ x ≤ 2 * y`, `(x + y).Prime`).

Unconditionally proves:
1. Opposite parity of `x` and `y`: since `x + y ≥ 138` is prime, `x + y` is odd, forcing
   `x % 2 ≠ y % 2` and strict inequality `y + 1 ≤ x`.
2. Strict upper bound `x ≤ 2 * y - 1`: if `x = 2 * y`, then `x + y = 3 * y ≥ 207` is a proper
   multiple of 3, contradicting `(x + y).Prime`.
3. Mod-6 residue condition `(x + y) % 6 = 1 ∨ (x + y) % 6 = 5` and explicit lower bound
   `19 ≤ π y` (from `69 ≤ y` and `π 69 = 19`).

Splits the remaining frontier by parity of `y`:
- `H1`: Even `y ≥ 70` and odd `x` (`y + 1 ≤ x ≤ 2 * y - 1`).
- `H2`: Odd `y ≥ 69` and even `x` (`y + 1 ≤ x ≤ 2 * y - 1`).
-/

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R2 of step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1
-- Credit: @danwahl

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2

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

/-- Even `y ≥ 70`, odd `x` with `y + 1 ≤ x ≤ 2 * y - 1`, `19 ≤ π y`, and `(x + y)` prime
(mod 6 in `{1, 5}`). -/
def H1 : Prop :=
  ∀ x y : ℕ, 70 ≤ y → y % 2 = 0 → x % 2 = 1 →
    y + 1 ≤ x → x ≤ 2 * y - 1 → 19 ≤ Nat.primeCounting y →
    (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Odd `y ≥ 69`, even `x` with `y + 1 ≤ x ≤ 2 * y - 1`, `19 ≤ π y`, and `(x + y)` prime
(mod 6 in `{1, 5}`). -/
def H2 : Prop :=
  ∀ x y : ℕ, 69 ≤ y → y % 2 = 1 → x % 2 = 0 →
    y + 1 ≤ x → x ≤ 2 * y - 1 → 19 ≤ Nat.primeCounting y →
    (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H1 := by
  intro h1 h2 x y hy hyx h2y hprime
  have hgt3 : 3 < x + y := by omega
  have hmod6 : (x + y) % 6 = 1 ∨ (x + y) % 6 = 5 := prime_mod6_of_gt_three hprime hgt3
  have hne_eq : x ≠ y := by
    intro heq
    rw [heq] at hprime
    have h2dvd : 2 ∣ y + y := ⟨y, by omega⟩
    rcases hprime.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  have hne_2y : x ≠ 2 * y := by
    intro heq
    rw [heq] at hprime
    have h3dvd : 3 ∣ 2 * y + y := ⟨y, by omega⟩
    rcases hprime.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  have hpi : 19 ≤ Nat.primeCounting y := pi_ge_19 hy
  by_cases hypar : y % 2 = 0
  · exact h1 x y (by omega) hypar (by omega) (by omega) (by omega) hpi hprime hmod6
  · exact h2 x y hy (by omega) (by omega) (by omega) (by omega) hpi hprime hmod6

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2
