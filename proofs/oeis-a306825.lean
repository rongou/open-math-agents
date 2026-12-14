import OMAStatements.S_oeis_a306825

-- Original formalization: @agchua.
-- At a prime index the Möbius product is U(p); the Lucas addition formula factors U(2m+1).
open OMA.S_oeis_a306825 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306825.main := by
  have recU (n : ℕ) : U (n + 2) = 4 * U (n + 1) - U n := rfl
  have growth (n : ℕ) : 0 ≤ U n ∧ U n + 1 ≤ U (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      obtain ⟨h, h'⟩ := ih
      rw [recU]
      omega
  have addU (m n : ℕ) : U (m + n + 1) = U (m + 1) * U (n + 1) - U m * U n := by
    induction n using Nat.twoStepInduction with
    | zero => change U (m + 1) = U (m + 1) * 1 - U m * 0; ring
    | one => change 4 * U (m + 1) - U m = U (m + 1) * 4 - U m * 1; ring
    | more n h₀ h₁ =>
      have h₂ : U (m + (n + 2) + 1) = 4 * U (m + (n + 1) + 1) - U (m + n + 1) := rfl
      rw [h₂, h₀, h₁, recU (n + 1), recU n]
      ring
  have factors (p : ℕ) (hp : p.Prime) : ∃ x y : ℤ, 2 ≤ x ∧ 2 ≤ y ∧ U p = x * y := by
    rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
    · exact ⟨2, 2, le_rfl, le_rfl, rfl⟩
    have hm : 0 < m := by have := hp.two_le; omega
    have hpos : 1 ≤ U m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      change 1 ≤ U (k + 1)
      obtain ⟨h, h'⟩ := growth k
      omega
    have hrec := recU (m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hrec
    have hprev := (growth (m - 1)).2
    rw [show m - 1 + 1 = m by omega] at hprev
    refine ⟨U (m + 1) - U m, U (m + 1) + U m, by omega, by omega, ?_⟩
    rw [show 2 * m + 1 = m + m + 1 by omega, addU]
    ring
  have key (p : ℕ) (hp : p.Prime) : ¬ ∃ q : ℕ, q.Prime ∧ a p = q := by
    rintro ⟨q, hq, h⟩
    have hU : U p = (q : ℤ) := by
      rw [a, hp.divisors, Finset.prod_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
        ArithmeticFunction.moebius_apply_one, show U 1 = 1 from rfl] at h
      simp at h
      exact_mod_cast h
    obtain ⟨x, y, hx, hy, hxy⟩ := factors p hp
    have hprime := Nat.prime_iff_prime_int.mp hq
    rw [← hU, hxy] at hprime
    rcases hprime.irreducible.isUnit_or_isUnit rfl with h | h <;> simp [Int.isUnit_iff] at h <;> omega
  refine ⟨?_, key⟩
  have hempty : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ a p = q} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p h => key p h.1 h.2
  simp [hempty]
