import OMAStatements.S_mo_369751

open OMA.S_mo_369751

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have pU : ∀ p ∈ U, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have pV : ∀ p ∈ V, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have sU : Squarefree (∏ p ∈ U, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pU a ha) (pU b hb)).mpr hab)
    · exact fun p hp => (pU p hp).squarefree
  have nzU : (∏ p ∈ U, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (pU p hp).ne_zero
  have nzV : (∏ p ∈ V, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (pV p hp).ne_zero
  have hg : (∏ p ∈ U ∩ V, p) = Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) := by
    have sq : Squarefree (Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p)) :=
      sU.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
    simpa only [Nat.primeFactors_gcd nzU nzV, Nat.primeFactors_prod pU, Nat.primeFactors_prod pV]
      using Nat.prod_primeFactors_of_squarefree sq
  refine ⟨?_, hg⟩
  rw [← hg]
  have hs : symmDiff U V = (U ∪ V) \ (U ∩ V) := symmDiff_eq_sup_sdiff_inf U V
  have hsub : U ∩ V ⊆ U ∪ V := Finset.inter_subset_left.trans Finset.subset_union_left
  have h1 : (∏ p ∈ symmDiff U V, p) * (∏ p ∈ U ∩ V, p) = (∏ p ∈ U ∪ V, p) := by
    rw [hs]
    exact Finset.prod_sdiff hsub
  have h2 : (∏ p ∈ U ∪ V, p) * (∏ p ∈ U ∩ V, p) = (∏ p ∈ U, p) * (∏ p ∈ V, p) :=
    Finset.prod_union_inter
  have hpos : 0 < (∏ p ∈ U ∩ V, p) := Finset.prod_pos fun p hp => (pU p (Finset.mem_inter.mp hp).1).pos
  symm
  apply Nat.div_eq_of_eq_mul_left (pow_pos hpos 2)
  rw [← h2, ← h1, pow_two]
  ring
