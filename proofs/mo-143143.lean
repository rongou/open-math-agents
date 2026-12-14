import OMAStatements.S_mo_143143

open OMA.S_mo_143143

theorem OMA.solution : type_of% @OMA.S_mo_143143.main := by
  intro p hp G _
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hfin, hnt, hG⟩
    have hZ : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
    have := hG.center_nontrivial
    obtain ⟨n, hn, hcard⟩ := hZ.nontrivial_iff_card.mp ‹_›
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hcard]; exact dvd_pow_self p hn.ne'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hle : Subgroup.zpowers (x : G) ≤ Subgroup.center G := Subgroup.zpowers_le.mpr x.2
    have hN : (Subgroup.zpowers (x : G)).Normal := ⟨fun k hk g => by
      have hkc := Subgroup.mem_center_iff.mp (hle hk) g
      rw [hkc, mul_assoc, mul_inv_cancel, mul_one]
      exact hk⟩
    refine ⟨Subgroup.zpowers (x : G), hN, hle, ?_, inferInstance, hG.to_quotient _⟩
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  · rintro ⟨K, hKn, _, hK, hQf, hQ⟩
    have hKp : IsPGroup p K := IsPGroup.of_card (n := 1) (by rw [hK, pow_one])
    have hcardG : Nat.card G = Nat.card (G ⧸ K) * Nat.card K :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hQpos : Nat.card (G ⧸ K) ≠ 0 := Nat.card_pos.ne'
    have hGpos : Nat.card G ≠ 0 := by
      rw [hcardG, hK]; exact mul_ne_zero hQpos hp.ne_zero
    have hGf : Finite G := Nat.finite_of_card_ne_zero hGpos
    refine ⟨hGf, ?_, ?_⟩
    · have h1 : 1 < Nat.card K := by rw [hK]; exact hp.one_lt
      have h2 : Nat.card K ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.val_injective
      exact Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le h1 h2)
    · intro g
      obtain ⟨j, hj⟩ := hQ (g : G ⧸ K)
      have hmem : g ^ p ^ j ∈ K := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
        exact hj
      obtain ⟨k, hk⟩ := hKp ⟨g ^ p ^ j, hmem⟩
      refine ⟨j + k, ?_⟩
      have := congrArg Subtype.val hk
      simp only [Subgroup.coe_pow, OneMemClass.coe_one] at this
      rw [pow_add, pow_mul, this]
