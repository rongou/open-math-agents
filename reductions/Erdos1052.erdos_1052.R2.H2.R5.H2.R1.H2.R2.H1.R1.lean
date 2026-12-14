import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2

/-! Cardinality bounds from the valuations of shifted prime factors at three and five. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2_H1_R1

/-- Each shifted prime divisible by three spends one unit of the valuation
of the fixed odd coefficient, with one further unit for the squarefree support. -/
def H1 : Prop :=
  ∀ (a d m : ℕ) (S : Finset ℕ), 0 < a → 0 < d →
    (∀ p ∈ S, p.Prime) →
    a * (∏ p ∈ S, (1 + p)) = 2 * 4 ^ m * d * ∏ p ∈ S, p →
    (S.filter (fun p => 3 ∣ 1 + p)).card ≤ d.factorization 3 + 1

/-- Only primes outside both shifted divisibility classes need a uniform estimate. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 5 ∣ c →
    ∀ t < c.factorization 5, ∃ K : ℕ, ∀ n : ℕ, Odd n → ¬ 5 ∣ n →
      let x := 4 ^ (5 ^ t * n)
      let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      3 ≤ 5 ^ t * n → ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 ((x + 1) * V) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      t + 1 + V.factorization 5 + (∑ p ∈ S, (1 + p).factorization 5) = c.factorization 5 →
      ((x + 1) / 5 ^ (t + 1)) * V * (∏ p ∈ S, (1 + p)) =
        2 * x * (c / 5 ^ (t + 1)) * ∏ p ∈ S, p → (S.filter (fun p => ¬ 3 ∣ 1 + p ∧ ¬ 5 ∣ 1 + p)).card ≤ K

lemma count_fives (S : Finset ℕ) :
    (S.filter (fun p => 5 ∣ 1 + p)).card ≤ ∑ p ∈ S, (1 + p).factorization 5 := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 5) (by omega) h)
  · exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2.H1 := by
  intro three rest c hc powerful h5 t ht
  obtain ⟨K, hK⟩ := rest c hc powerful h5 t ht
  let d := c / 5 ^ (t + 1)
  refine ⟨d.factorization 3 + 1 + c.factorization 5 + K, ?_⟩
  intro n hn h5n
  dsimp only
  intro hm S hs hsub hp hv he
  have hr := hK n hn h5n hm S hs hsub hp hv he
  let m := 5 ^ t * n
  let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let a := ((4 ^ m + 1) / 5 ^ (t + 1)) * V
  have hdvd := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hc.pos.ne').mpr ht
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hc.pos hdvd) (by positivity)
  have heq : a * (∏ p ∈ S, (1 + p)) = 2 * 4 ^ m * d * ∏ p ∈ S, p := he
  have hprod := Finset.prod_pos (s := S) (f := id) (fun p h => (hp p h).1.pos)
  have ha : 0 < a := by
    by_contra! hz
    rw [show a = 0 by omega, zero_mul] at heq
    have : 0 < 2 * 4 ^ m * d * ∏ p ∈ S, p := by
      apply Nat.mul_pos _ hprod
      positivity
    omega
  have h3 := three a d m S ha hd (fun p h => (hp p h).1) heq
  have h5c := count_fives S
  let A := S.filter (fun p => 3 ∣ 1 + p)
  let B := S.filter (fun p => 5 ∣ 1 + p)
  let C := S.filter (fun p => ¬ 3 ∣ 1 + p ∧ ¬ 5 ∣ 1 + p)
  have hcover : S ⊆ (A ∪ B) ∪ C := by
    intro p h
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, h, true_and]
    tauto
  have hu := Finset.card_le_card hcover
  have hu₁ := Finset.card_union_le A B
  have hu₂ := Finset.card_union_le (A ∪ B) C
  change A.card ≤ _ at h3
  change B.card ≤ _ at h5c
  change C.card ≤ _ at hr
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2_H1_R1
