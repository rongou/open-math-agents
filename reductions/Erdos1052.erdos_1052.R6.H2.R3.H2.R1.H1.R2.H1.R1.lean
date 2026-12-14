import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2_H1_R1

/-- Each odd prime supplying three also supplies two in the product formula. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), S ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p) →
    6 ^ S.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

/-- Exclude simultaneous high divisibility at two and three. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → ¬ 6 ^ K ∣ 2 * n

lemma odd_sources_product : H1 := by
  intro n S hS h3
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hd (p : ℕ) (hp : p ∈ S) : 6 ∣ f p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hS hp)
    obtain ⟨t, ht⟩ := ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
      (n := n.factorization p)
    have he : 2 ∣ f p := ⟨t + 1, by dsimp [f]; omega⟩
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd he (h3 p hp)
  have hprod := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 6) f hd
  exact (by simpa using hprod : 6 ^ S.card ∣ ∏ p ∈ S, f p).trans
    (Finset.prod_dvd_prod_of_subset S n.primeFactors f
      (fun p hp => Finset.mem_of_mem_erase (hS hp)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2.H1 := by
  rintro hprod ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro n hn h3 hk
  let T := (n.primeFactors.erase 3).filter (fun p => 3 ∣ 1 + p ^ n.factorization p)
  change T.card ≤ K
  have hd := hprod n (T.erase 2) (by
    intro p hp
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1⟩)
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2)
  rw [OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula hn] at hd
  have hlt : (T.erase 2).card < K := by
    by_contra! h
    exact hK n hn h3 hk ((pow_dvd_pow 6 h).trans hd)
  have := Finset.pred_card_le_card_erase (s := T) (a := 2)
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R2_H1_R1
