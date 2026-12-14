import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3

/-! Split the carry condition at a logarithmic prime cutoff. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1

/-- Sieve the progression against prime divisors above the logarithmic cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → Nat.log 2 N < p →
        ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- Integers missing all higher carries in any small odd prime base
have density zero, even without a divisibility condition on the shifts. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ T : ℕ, ∀ N ≥ T, ∀ B : Finset ℕ,
    (∀ n ∈ B, n < N ∧ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ Nat.log 2 N ∧
      ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
    D * B.card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3.H1 := by
  classical
  intro large small k hk
  obtain ⟨C, hc⟩ := large k hk
  refine ⟨2 * C, fun T => ?_⟩
  obtain ⟨U, hu⟩ := small (2 * C)
  obtain ⟨N, hN, S, hS, hs⟩ := hc (max T U)
  let bad := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ Nat.log 2 N ∧
    ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j
  have hb := hu N (le_trans (le_max_right T U) hN) (S.filter bad) (by
    intro n hn
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hn
    exact ⟨(hs n hm).1, hp⟩)
  have hc' := Finset.card_filter_add_card_filter_not (s := S) bad
  refine ⟨N, le_trans (le_max_left T U) hN, S.filter (fun n => ¬ bad n), ?_, ?_⟩
  · rw [← hc', Nat.mul_add] at hS
    rw [Nat.mul_assoc] at hb ⊢
    omega
  · intro n hn
    obtain ⟨hm, hgood⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, hkn, hmod, hp⟩ := hs n hm
    refine ⟨hnN, hkn, hmod, ?_⟩
    intro p prime hpk i hi hd
    by_cases hcut : Nat.log 2 N < p
    · exact hp p prime hpk hcut i hi hd
    · by_contra! h
      exact hgood ⟨p, prime, by omega, by omega, h⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1
