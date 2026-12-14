import OMAStatements.S_oeis_a238703

-- Reduction oeis-a238703.R1 of A238703: a(n) = |{0 < k < n: floor(k*n/3) is prime}|.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a238703_R1

/-- The `m = 2` case: for every odd composite `n ≥ 9` with `(n - 1) / 2` composite,
the arithmetic progression `j * n + (n - 1) / 2` contains a prime with `j < (n - 1) / 2`
(equivalently below `n^2 / 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ n.Prime → 9 ≤ n → ¬ ((n - 1) / 2).Prime →
    ∃ j : ℕ, j < (n - 1) / 2 ∧ Nat.Prime (j * n + (n - 1) / 2)

/-- The remaining coprime case with `m ≥ 3`, composite `n`, and composite quotient `n / m ≥ 4`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime → 4 ≤ n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238703.main := by
  intro h1 h2 n m hm hmn hndvd
  let g := Nat.gcd m n
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m n
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  let m' := m / g
  let n' := n / g
  have hm_eq : m = m' * g := (Nat.div_mul_cancel hgm).symm
  have hn_eq : n = n' * g := (Nat.div_mul_cancel hgn).symm
  have hm'pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
  have hm'lt : m' < n' := by
    by_contra h
    have hle : n' ≤ m' := by omega
    have : n ≤ m := by
      rw [hm_eq, hn_eq]
      exact Nat.mul_le_mul_right g hle
    omega
  have hndvd' : ¬ m' ∣ n' := by
    intro hd
    rcases hd with ⟨c, hc⟩
    apply hndvd
    refine ⟨c, ?_⟩
    rw [hn_eq, hm_eq, hc]
    ring
  have hcop' : m'.Coprime n' := Nat.coprime_div_gcd_div_gcd hgpos
  have hred : ∃ k : ℕ, 0 < k ∧ k < n' ∧ Nat.Prime (k * n' / m') := by
    by_cases hnp : n'.Prime
    · refine ⟨m', hm'pos, hm'lt, ?_⟩
      rwa [Nat.mul_div_cancel_left n' hm'pos]
    by_cases hqp : (n' / m').Prime
    · refine ⟨1, by omega, by omega, ?_⟩
      simpa using hqp
    have hq1 : 1 ≤ n' / m' := Nat.div_pos hm'lt.le hm'pos
    by_cases hq_eq1 : n' / m' = 1
    · have hn_lt : n' < 2 * m' := by
        have hdiv := Nat.div_add_mod n' m'
        have hmod := Nat.mod_lt n' hm'pos
        rw [hq_eq1, mul_one] at hdiv
        omega
      have h2ge : 2 ≤ 2 * n' / m' := by
        rw [Nat.le_div_iff_mul_le hm'pos]
        omega
      have h2lt : 2 * n' / m' < 4 := by
        rw [Nat.div_lt_iff_lt_mul hm'pos]
        omega
      have hn3 : 2 < n' := by
        have hm2 : 2 ≤ m' := by
          by_contra h
          have : m' = 1 := by omega
          rw [this] at hndvd'
          exact hndvd' (one_dvd n')
        omega
      refine ⟨2, by omega, hn3, ?_⟩
      have h23 : 2 * n' / m' = 2 ∨ 2 * n' / m' = 3 := by omega
      rcases h23 with h | h <;> rw [h] <;> decide
    have hq4 : 4 ≤ n' / m' := by
      by_contra hlt
      have hcase : n' / m' = 2 ∨ n' / m' = 3 := by omega
      rcases hcase with h | h
      · exact hqp (h ▸ (by decide : Nat.Prime 2))
      · exact hqp (h ▸ (by decide : Nat.Prime 3))
    have hm2 : 2 ≤ m' := by
      by_contra h
      have : m' = 1 := by omega
      rw [this] at hndvd'
      exact hndvd' (one_dvd n')
    by_cases hm_eq2 : m' = 2
    · have hodd : Odd n' := by
        rw [Nat.odd_iff]
        by_contra heven
        apply hndvd'
        rw [hm_eq2]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hn9 : 9 ≤ n' := by
        rw [hm_eq2] at hq4
        rcases hodd with ⟨t, ht⟩
        omega
      have hq_eq : n' / m' = (n' - 1) / 2 := by
        rw [hm_eq2]
        rcases hodd with ⟨t, ht⟩
        omega
      rw [hq_eq] at hqp
      obtain ⟨j, hjlt, hjprime⟩ := h1 n' hodd hnp hn9 hqp
      refine ⟨2 * j + 1, by omega, by omega, ?_⟩
      have hcalc : (2 * j + 1) * n' / m' = j * n' + (n' - 1) / 2 := by
        rw [hm_eq2]
        rcases hodd with ⟨t, ht⟩
        have hmul : (2 * j + 1) * (2 * t + 1) = 2 * (j * (2 * t + 1) + t) + 1 := by ring
        rw [ht, hmul]
        omega
      rwa [hcalc]
    · exact h2 n' m' (by omega) hm'lt hcop' hnp hq4 hqp
  obtain ⟨k, hkpos, hklt, hkprime⟩ := hred
  have hn'le : n' ≤ n := Nat.div_le_self n g
  refine ⟨k, hkpos, lt_of_lt_of_le hklt hn'le, ?_⟩
  have hdiv_eq : k * n / m = k * n' / m' := by
    rw [hn_eq, hm_eq, ← Nat.mul_assoc]
    exact Nat.mul_div_mul_right (k * n') m' hgpos
  rwa [hdiv_eq]
end OMA.R_oeis_a238703_R1
