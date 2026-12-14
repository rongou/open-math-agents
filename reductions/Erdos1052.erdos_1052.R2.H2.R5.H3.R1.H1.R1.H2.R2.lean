import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

/-! Count distinct Mersenne prime divisors by assigning each to a shift. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2

/-- A family of distinct shifts with distinct eligible prime representatives. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ∀ T ⊆ S, ∀ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) →
      (∀ q ∈ T, (f q).Prime ∧ f q ∣ 1 + q ∧
        ordCompl[2] (1 + f q) = 1 ∧ ¬ f q ∣ K) → T.card ≤ B

/-- The number of eligible prime factors of a single shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ∀ q ∈ S, ((1 + q).primeFactors.filter
        (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1.H2 := by
  classical
  intro packing width c hc powerful
  obtain ⟨M, hm⟩ := packing c hc powerful
  obtain ⟨W, hw⟩ := width c hc powerful
  refine ⟨M * W, ?_⟩
  intro a S
  dsimp only
  intro ha large interval primes bal four
  let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let F (q : ℕ) := (1 + q).primeFactors.filter
    (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)
  let P := (∏ q ∈ S, (1 + q)).primeFactors.filter
    (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)
  have supplier : ∀ p ∈ P, ∃ q ∈ S, p ∈ F q := by
    intro p hp
    obtain ⟨hfac, hcond⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hfac
    obtain ⟨q, hq, hdq⟩ := ((hprime.prime.dvd_finsetProd_iff _).mp hd)
    exact ⟨q, hq, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hprime, hdq, by omega⟩, hcond⟩⟩
  let g (p : ℕ) := if h : p ∈ P then (supplier p h).choose else 0
  have hg (p : ℕ) (h : p ∈ P) : g p ∈ S ∧ p ∈ F (g p) := by
    simpa [g, h] using (supplier p h).choose_spec
  let T := P.image g
  have rep : ∀ q ∈ T, ∃ p ∈ P, g p = q := fun _ h => Finset.mem_image.mp h
  let f (q : ℕ) := if h : q ∈ T then (rep q h).choose else 0
  have hf (q : ℕ) (h : q ∈ T) : f q ∈ P ∧ g (f q) = q := by
    simpa [f, h] using (rep q h).choose_spec
  have sub : T ⊆ S := by
    intro q h
    obtain ⟨p, hp, rfl⟩ := rep q h
    exact (hg p hp).1
  have bound : T.card ≤ M := by
    apply hm a S ha large interval primes bal four T sub f
    · intro x hx y hy eq
      exact (hf x hx).2.symm.trans ((congrArg g eq).trans (hf y hy).2)
    · intro q hq
      obtain ⟨hp, he⟩ := hf q hq
      have hmem := (hg _ hp).2
      rw [he] at hmem
      obtain ⟨hd, hcond⟩ := Finset.mem_filter.mp hmem
      exact ⟨Nat.prime_of_mem_primeFactors hd, Nat.dvd_of_mem_primeFactors hd, hcond⟩
  have cover : P ⊆ T.biUnion F := fun p hp =>
    Finset.mem_biUnion.mpr ⟨g p, Finset.mem_image_of_mem g hp, (hg p hp).2⟩
  calc
    P.card ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ q ∈ T, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, W := Finset.sum_le_sum fun q h =>
      hw a S ha large interval primes bal four q (sub h)
    _ = T.card * W := by simp
    _ ≤ M * W := Nat.mul_le_mul_right W bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2
