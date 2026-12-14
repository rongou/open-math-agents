import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2

/-! Count support primes according to which factor supplies them in the unitary balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2_H2_R2

-- Count the prime divisors introduced by the unitary divisor sum outside the base.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → (u.primeFactors.filter (fun p => ¬ p ∣ b)).card ≤ K

-- Each internal divisor is charged to a shifted support prime.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → (S.filter (fun p => ∃ q ∈ S, p ∣ 1+q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2.H2 := by
  intro seed shifted c ho hp hc
  obtain ⟨A, hA⟩ := seed c ho hp hc
  obtain ⟨B, hB⟩ := shifted c ho hp hc
  refine ⟨A+B, ?_⟩
  intro a ha
  dsimp only
  intro S hcard hsub hpr heq
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
  let T := u.primeFactors.filter (fun p => ¬ p ∣ b)
  let V := S.filter (fun p => ∃ q ∈ S, p ∣ 1+q)
  have ht : T.card ≤ A := hA a ha S hcard hsub hpr heq
  have hv : V.card ≤ B := hB a ha S hcard hsub hpr heq
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have cover : S ⊆ T ∪ V := by
    intro p h
    have hd := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h).mul_left (2*b)
    change p ∣ (2*b)*(∏ q ∈ S, q) at hd
    change u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) at heq
    rw [← heq] at hd
    rcases (hpr p h).1.dvd_mul.mp hd with hs | hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1, hs, hu⟩, (hpr p h).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨h, ((hpr p h).1.prime.dvd_finsetProd_iff (fun q : ℕ => 1+q)).mp hs⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ht hv))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2_H2_R2
