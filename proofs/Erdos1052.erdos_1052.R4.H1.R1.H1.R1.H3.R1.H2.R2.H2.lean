import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2.H2 := by
  classical
  intro C d hd S hS
  have htwo : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hsub : S ⊆ ((2 : ℕ) ^ d - 1).primeFactors := by
    intro p hp
    obtain ⟨hprime, hord, _⟩ := hS p hp
    have heq : (2 : ZMod p) ^ d = 1 := hord ▸ pow_orderOf_eq_one _
    have hmod : 2 ^ d ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using heq
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, (Nat.modEq_iff_dvd' htwo.le).mp hmod.symm, by omega⟩
  have hprod : (∏ p ∈ S, p) ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd (by omega) ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
      (Nat.prod_primeFactors_dvd _))
  apply (pow_le_pow_iff_right₀ htwo).mp
  calc
    (2 ^ d : ℕ) ^ S.card = ∏ _p ∈ S, 2 ^ d := by simp
    _ ≤ ∏ p ∈ S, p ^ C := Finset.prod_le_prod' fun p hp => (hS p hp).2.2
    _ = (∏ p ∈ S, p) ^ C := by rw [Finset.prod_pow]
    _ ≤ (2 ^ d) ^ C := Nat.pow_le_pow_left (by omega) _
