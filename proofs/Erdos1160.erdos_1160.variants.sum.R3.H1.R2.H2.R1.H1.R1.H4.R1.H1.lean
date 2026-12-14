import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H1`.

If `|S| = 2m` with `m` odd, a Sylow 2-subgroup has order 2, hence is cyclic, and 2 is the smallest
prime factor of `|S|`. Burnside's transfer theorem (`IsCyclic.isComplement'`) then gives a normal
complement of index 2, which a nonabelian simple group cannot have.
-/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H1 := by
  intro S _ _ _ hS he
  by_contra h4
  have h2 := even_iff_two_dvd.mp he
  have hn : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using h2)
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn).mpr h4
  let P : Sylow 2 S := default
  have hP : Nat.card P = 2 := by rw [P.card_eq_multiplicity, show (Nat.card S).factorization 2 = 1 by omega, pow_one]
  suffices ∀ K : Subgroup S, K.Normal → K.IsComplement' P → False from
    this _ inferInstance (IsCyclic.isComplement' ((Nat.minFac_eq_two_iff _).2 h2) (isCyclic_of_prime_card hP))
  intro K hK hc
  have hc := hc.card_mul_card
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK with rfl | rfl <;> rw [hP] at hc
  · rw [Subgroup.card_bot, one_mul] at hc
    exact hS (have := isCyclic_of_prime_card hc.symm; inferInstance)
  · rw [Subgroup.card_top] at hc
    omega
