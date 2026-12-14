import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1

-- Credit: @longvvy

/-! A lower bound for the primorial preceding a prime. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1.H2 := by
  intro q _ hq
  classical
  let s := (Finset.range q).filter Nat.Prime
  let t := s.erase 2
  let U := ∏ p ∈ t, p
  have hmem {p : ℕ} (hp : p.Prime) (hlt : p < q) : p ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩
  have hP : (∏ p ∈ s, p) = 2 * U :=
    (Finset.mul_prod_erase s id (hmem Nat.prime_two (by omega))).symm
  have h15 : 15 ∣ U := by
    have hsub : ({3, 5} : Finset ℕ) ⊆ t := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨by decide, hmem (by decide) (by omega)⟩
      · exact Finset.mem_erase.mpr ⟨by decide, hmem (by decide) (by omega)⟩
    have hd := Finset.prod_dvd_prod_of_subset _ _ id hsub
    change (∏ p ∈ ({3, 5} : Finset ℕ), p) ∣ U at hd
    simpa using hd
  have hodd : ¬ 2 ∣ U := by
    intro hd
    obtain ⟨p, hp, hpdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hpne := (Finset.mem_erase.mp hp).1
    have hpp := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    exact hpne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hpdiv).symm
  have hU : 15 ≤ U := by
    have hpos : 0 < U := by
      apply Finset.prod_pos
      intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.pos
    exact Nat.le_of_dvd hpos h15
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show U - 2 ≠ 1 by omega)
  have hrq : q ≤ r := by
    by_contra! hlt
    have hrne : r ≠ 2 := by
      rintro rfl
      apply hodd
      have hh := Nat.dvd_add hrd (dvd_refl 2)
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ U)] at hh
    have hrU : r ∣ U := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hrne, hmem hr hlt⟩)
    have hr2 : r ∣ 2 := by
      have hh := Nat.dvd_sub hrU hrd
      rwa [show U - (U - 2) = 2 by omega] at hh
    exact hrne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
  have hrle := Nat.le_of_dvd (show 0 < U - 2 by omega) hrd
  change q < (∏ p ∈ s, p) - 1
  rw [hP]
  omega
