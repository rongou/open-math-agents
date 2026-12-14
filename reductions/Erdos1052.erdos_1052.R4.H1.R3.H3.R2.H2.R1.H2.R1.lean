import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1

-- Simple Mersenne prime divisors contribute to the pure power-of-two case.
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧
      1 + p = 2 ^ (1 + p).factorization 2)).card ≤ M

-- Each nontrivial cofactor has a prime divisor with bounded valuation in the balance product.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    ∀ p ∈ S, let d := (1 + p) / 2 ^ (1 + p).factorization 2
             d ≠ 1 → ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ (2 * n).factorization q ≤ K

-- Count simple prime factors contributing at least one copy of q to the divisor sum.
def H3 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)).card ≤
      (2 * n).factorization q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1.H2 := by
  rintro ⟨M, hM⟩ ⟨K, hK⟩ hcount
  refine ⟨max M K, ?_⟩
  intro n hn
  dsimp only
  intro d
  let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  let F := S.filter (fun p => (1 + p) / 2 ^ (1 + p).factorization 2 = d)
  change F.card ≤ max M K
  have parts (p : ℕ) : 2 ^ (1 + p).factorization 2 ∣ 1 + p :=
    Nat.ordProj_dvd _ _
  by_cases hd : d = 1
  · apply le_trans _ (le_max_left M K)
    apply le_trans _ (hM n hn)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, _, _, hsimple, _, _⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hm, hsimple, ?_⟩
    have hmul := Nat.div_mul_cancel (parts p)
    rw [he, hd, one_mul] at hmul
    exact hmul.symm
  · rcases F.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hdiv, hbound⟩ := hK n hn p hs (by simpa [he] using hd)
    rw [he] at hdiv
    apply le_trans _ (le_max_right M K)
    apply le_trans _ hbound
    apply le_trans _ (hcount n q hn hq)
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hsr, her⟩ := Finset.mem_filter.mp hr
    obtain ⟨hm, _, _, hsimple, _, _⟩ := Finset.mem_filter.mp hsr
    refine Finset.mem_filter.mpr ⟨hm, hsimple, hdiv.trans ?_⟩
    rw [← her]
    exact Nat.div_dvd_of_dvd (parts r)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1
