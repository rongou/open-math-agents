import OMAStatements.S_oeis_a076099

open OMA.S_oeis_a076099

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076099.main) := by
  intro h
  have hu : lastTerm 1 [] [] = 1 := by
    unfold lastTerm
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨by decide, by simp, 1, by simp⟩
    · intro m hm
      exact (show 0 < m from hm.1)
  have hp : preceding 1 = [1] := by
    simp [preceding, initialTerms, hu]
  have hf : firstUnused [1] = 2 := by
    unfold firstUnused
    apply IsLeast.csInf_eq
    constructor
    · decide
    · intro m hm
      change 0 < m ∧ m ∉ [1] at hm
      simp at hm
      omega
  have hi : initialTerms [1] 1 = [2] := by
    simp [initialTerms, hf]
  specialize h 2 (by decide)
  change (lastTerm 2 (preceding 1) (initialTerms (preceding 1) 1) : ℚ) = _ at h
  rw [hp, hi] at h
  have ht : Nat.Prime 2 := by decide
  simp [ht.factorization] at h
  norm_num at h
  have hn : 2 * (lastTerm 2 [1] [2] : ℚ) = 1 := by linarith
  have hn' : 2 * lastTerm 2 [1] [2] = 1 := by exact_mod_cast hn
  omega
