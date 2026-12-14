import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2

/-! Separate binary divisors with power-of-two shifts and charge the rest to odd primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1

/-- A prime one below a power of two cannot divide a binary sum unless it is three. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → q ∣ 2^a+1 →
    (∀ r : ℕ, r.Prime → r ∣ 1+q → r = 2) → q ≤ 3

/-- A large prime dividing a shift is charged at most once in the balance. -/
def H2 : Prop :=
  ∀ (c a L : ℕ) (S T : Finset ℕ), 0 < c → 0 < L →
    (∀ q ∈ S, q.Prime) → (∀ r ∈ T, r.Prime ∧ c < r ∧ 2 < r) →
    L*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
    (S.filter (fun q => ∃ r ∈ T, r ∣ 1+q)).card ≤ T.card

/-- Find a bounded set of large primes meeting the rough shifts with an odd factor. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        ∃ T : Finset ℕ, T.card ≤ B ∧ (∀ r ∈ T, r.Prime ∧ c+3 < r) ∧
          ∀ q ∈ S, q ∣ 2^a+1 →
            (∀ r ∈ Finset.Icc 3 (c+3), r.Prime → ¬ r ∣ 1+q) →
            (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1+q) →
            ∃ r ∈ T, r ∣ 1+q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2.H2 := by
  classical
  intro mers charge factors c hc powerful exc K sieve
  obtain ⟨B, hb⟩ := factors c hc powerful exc sieve
  refine ⟨4+B, ?_⟩
  intro a S ha hs sub hp bal
  let V := S.filter (fun q => q ∣ 2^a+1 ∧
    ∀ r ∈ Finset.Icc 3 (c+3), r.Prime → ¬ r ∣ 1+q)
  obtain ⟨T, ht, primes, hits⟩ := hb a S ha hs sub hp bal
  have hK : 0 < K := Finset.prod_pos (fun p _ => by omega)
  have hh := charge c a ((2^a+1)*K) S T hc.pos (by positivity)
    (fun q hq => (hp q hq).1) (by
      intro r hr
      obtain ⟨pr, hgt⟩ := primes r hr
      exact ⟨pr, by omega, by omega⟩) bal
  have cover : V ⊆ Finset.range 4 ∪ S.filter (fun q => ∃ r ∈ T, r ∣ 1+q) := by
    intro q hq
    obtain ⟨hsq, hd, rough⟩ := Finset.mem_filter.mp hq
    by_cases small : q < 4
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr small)
    apply Finset.mem_union_right _
    refine Finset.mem_filter.mpr ⟨hsq, ?_⟩
    by_contra none
    apply small
    apply Nat.lt_succ_of_le (mers q a (hp q hsq).1 hd ?_)
    intro r pr dv
    by_contra ne
    exact none (hits q hsq hd rough ⟨r, pr, ne, dv⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (by simpa using Nat.add_le_add_left (hh.trans ht) 4))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1
