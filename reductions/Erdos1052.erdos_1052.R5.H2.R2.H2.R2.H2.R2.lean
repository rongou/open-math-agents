import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R2

-- The order of p modulo q squared divides both 2e and q(q-1).
-- If q is odd and misses e, the order therefore divides q-1.
def H1 : Prop :=
  ∀ p e q : ℕ, q.Prime → 2 < q → q ^ 2 ∣ 1 + p ^ e →
    q ∣ e ∨ p ^ (q - 1) ≡ 1 [MOD q ^ 2]

-- In the exponent-divisibility case, only a first-power divisor is needed.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, q ∣ 1 + p ^ n.factorization p →
      q ∣ n.factorization p → q ≤ 2 * padicValNat 2 n

-- The other case concerns bases whose Fermat congruence lifts modulo q squared.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, q ∣ 1 + p ^ n.factorization p →
      ¬ q ∣ n.factorization p → p ^ (q - 1) ≡ 1 [MOD q ^ 2] →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H2 := by
  rintro hlift ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  rintro n hn hgt q hq hqn he ⟨p, hp, hs⟩
  by_cases hodd : 2 < q
  · have hd : q ∣ 1 + p ^ n.factorization p :=
      dvd_trans (by simp [pow_two] : q ∣ q ^ 2) hs
    by_cases hexp : q ∣ n.factorization p
    · exact hA n hn (lt_of_le_of_lt (le_max_left _ _) hgt) q hq hodd hqn he p hp hd hexp
    · exact hB n hn (lt_of_le_of_lt (le_max_right _ _) hgt) q hq hodd hqn he p hp hd hexp
        ((hlift p _ q hq hodd hs).resolve_left hexp)
  · omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R2
