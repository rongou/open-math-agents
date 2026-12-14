import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H1_R2

-- Bound the exceptional primes in the initial shift after stripping threes
-- from the exponent.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → Even (n.factorization q) →
    ∀ a b : ℕ, n.factorization q = 3 ^ a * b → ¬ 3 ∣ b →
    ∀ r : ℕ, ¬ 3 ∣ (1 + q ^ b).factorization r → r ≤ B

-- Bound the exceptional primes in the sixth cyclotomic polynomial evaluated
-- at each intermediate prime power before its exponent is tripled.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → Even (n.factorization q) →
    ∀ a d : ℕ, n.factorization q = 3 ^ (a + 1) * d →
    let x := q ^ d
    ∀ r : ℕ, ¬ 3 ∣ (1 + (x - 1) * x).factorization r → r ≤ B

lemma triple_shift (x : ℕ) (hx : 0 < x) :
    1 + x ^ 3 = (1 + x) * (1 + (x - 1) * x) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn hs q hq hodd he hev
  have hqpos := (Nat.prime_of_mem_primeFactors hq).pos
  have descend (b : ℕ) : ∀ a : ℕ, n.factorization q = 3 ^ a * b →
      ∀ r : ℕ, ¬ 3 ∣ (1 + q ^ b).factorization r → r ≤ max B C := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab r hr
      by_cases hb : 3 ∣ b
      · obtain ⟨d, rfl⟩ := hb
        have hd : d ≠ 0 := by
          rintro rfl
          simp at hab
          omega
        have had : n.factorization q = 3 ^ (a + 1) * d := by rw [hab, pow_succ]; ring
        rw [Nat.mul_comm 3 d, pow_mul, triple_shift _ (pow_pos hqpos _),
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply] at hr
        by_cases hbase : 3 ∣ (1 + q ^ d).factorization r
        · exact (hC n hn hs q hq hodd he hev a d had r
            (fun hcycl => hr (dvd_add hbase hcycl))).trans (le_max_right _ _)
        · exact ih d (by omega) (a + 1) had r hbase
      · exact (hB n hn hs q hq hodd he hev a b hab hb r hr).trans (le_max_left _ _)
  dsimp only
  intro r _ hr
  exact descend (n.factorization q) 0 (by simp) r hr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H1_R2
