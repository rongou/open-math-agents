import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1

/-!
Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2` of the Second
Hardy-Littlewood conjecture for `27 ≤ x, y`.

Unconditionally proves:
1. Symmetry `π(x + y) ≤ π(x) + π(y)` reduces WLOG to `27 ≤ y ≤ x`.
2. Complete elimination of all composite sums `x + y`: by induction on `x` (with base case
   `x = y = 27`, `π(54) = 16 ≤ 9 + 9 = π(27) + π(27)`), any non-prime `x + y` reduces to
   `(x - 1) + y` since `π(x + y) = π(x + y - 1)`.
3. For prime `x + y` (`≥ 55`), eliminates `x = y` (even sum) and `x = 2 * y` (multiple of 3),
   proves `x % 2 ≠ y % 2`, `(x + y) % 6 = 1 ∨ (x + y) % 6 = 5`, and `9 ≤ π y`.

Splits the remaining prime-endpoint frontier (`27 ≤ y < x`, `(x + y).Prime`) into:
- `H1`: Balanced prime-endpoint regime `y + 1 ≤ x ≤ 2 * y - 1`.
- `H2`: Skewed prime-endpoint regime `2 * y < x`.
-/

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2 of step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2

open scoped Nat.Prime

private lemma primeCounting_eq_pred_of_not_prime {n : ℕ} (hn : 1 ≤ n) (hnp : ¬ n.Prime) :
    Nat.primeCounting n = Nat.primeCounting (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change Nat.primeCounting (m + 1) = Nat.primeCounting m
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp only [hnp, ↓reduceIte, add_zero]
  rfl

private lemma prime_mod6_of_gt_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h3nd : ¬ (3 ∣ p) := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

private lemma pi_ge_9 {y : ℕ} (hy : 27 ≤ y) : 9 ≤ Nat.primeCounting y := by
  have h27 : Nat.primeCounting 27 = 9 := by decide
  calc 9 = Nat.primeCounting 27 := h27.symm
    _ ≤ Nat.primeCounting y := Nat.monotone_primeCounting hy

private lemma base_27_27 :
    Nat.primeCounting (27 + 27) ≤ Nat.primeCounting 27 + Nat.primeCounting 27 := by
  decide

/-- Balanced prime-endpoint regime: `27 ≤ y`, `y + 1 ≤ x ≤ 2 * y - 1`, `(x + y).Prime`,
opposite parity, mod 6 in `{1, 5}`, and `9 ≤ π y`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 27 ≤ y → y + 1 ≤ x → x ≤ 2 * y - 1 → x % 2 ≠ y % 2 →
    9 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Skewed prime-endpoint regime: `27 ≤ y`, `2 * y < x`, `(x + y).Prime`,
opposite parity, mod 6 in `{1, 5}`, and `9 ≤ π y`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 27 ≤ y → 2 * y < x → x % 2 ≠ y % 2 →
    9 ≤ Nat.primeCounting y → (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1.H2 := by
  intro h1 h2
  have hprime_case : ∀ x y : ℕ, 27 ≤ y → y ≤ x → (x + y).Prime →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
    intro x y hy hyx hprime
    have hgt3 : 3 < x + y := by omega
    have hmod6 : (x + y) % 6 = 1 ∨ (x + y) % 6 = 5 := prime_mod6_of_gt_three hprime hgt3
    have hpar : x % 2 ≠ y % 2 := by omega
    have hne_eq : x ≠ y := fun heq => by omega
    have hne_2y : x ≠ 2 * y := by
      intro heq
      rw [heq] at hprime
      have h3dvd : 3 ∣ 2 * y + y := ⟨y, by omega⟩
      rcases hprime.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
    have hpi : 9 ≤ Nat.primeCounting y := pi_ge_9 hy
    by_cases hbal : x ≤ 2 * y
    · exact h1 x y hy (by omega) (by omega) hpar hpi hprime hmod6
    · exact h2 x y hy (by omega) hpar hpi hprime hmod6
  have hordered : ∀ s : ℕ, ∀ x y : ℕ, x + y = s → 27 ≤ y → y ≤ x →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro x y hsum hy hyx
      by_cases hp : (x + y).Prime
      · exact hprime_case x y hy hyx hp
      · by_cases hx27 : x = 27
        · have hy27 : y = 27 := by omega
          subst hx27 hy27
          exact base_27_27
        · have heq := primeCounting_eq_pred_of_not_prime (by omega : 1 ≤ x + y) hp
          rw [heq]
          have hsub : x + y - 1 = (x - 1) + y := by omega
          rw [hsub]
          by_cases hle : y ≤ x - 1
          · have hrec := ih ((x - 1) + y) (by omega) (x - 1) y rfl hy hle
            have hmono : Nat.primeCounting (x - 1) ≤ Nat.primeCounting x :=
              Nat.monotone_primeCounting (by omega)
            omega
          · have hxy : x = y := by omega
            have hrec := ih (y + (x - 1)) (by omega) y (x - 1) rfl (by omega) (by omega)
            rw [add_comm (x - 1) y]
            have hmono : Nat.primeCounting (x - 1) ≤ Nat.primeCounting x :=
              Nat.monotone_primeCounting (by omega)
            omega
  intro x y hx hy
  change Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
  by_cases hle : y ≤ x
  · exact hordered (x + y) x y rfl hy hle
  · rw [add_comm x y, add_comm (Nat.primeCounting x)]
    exact hordered (y + x) y x rfl hx (by omega)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2
