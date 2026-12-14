import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1

/- Count the residuals using the closed interval of tetrahedral indices. -/

open PollocksConjecture

-- Interval pigeonhole argument from @alexbesp18 and the Open Proof Network.
private theorem tetrahedral_strictMono : StrictMono tetrahedral := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h : k*(k+1)*(k+2)+6 ≤ (k+1)*(k+2)*(k+3) := by
    nlinarith [Nat.zero_le (k*k)]
  change k*(k+1)*(k+2)/6 < (k+1)*(k+2)*(k+3)/6
  omega

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1.H1 := by
  intro n lo hi start _ hhi hfirst hlast
  classical
  by_contra h
  let E := Set.Icc lo hi ∩ NotSumOfFourTetrahedral
  let I := Set.Icc start (start + E.ncard)
  have upper {i : ℕ} (hi' : i ∈ I) : lo + tetrahedral i ≤ n :=
    (Nat.add_le_add_left (tetrahedral_strictMono.monotone hi'.2) lo).trans hlast
  have hc : I.ncard ≤ E.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun i => n - tetrahedral i) ?_ ?_
      ((Set.finite_Icc lo hi).inter_of_left _)
    · intro i hi'
      have hl := tetrahedral_strictMono.monotone hi'.1
      have hu := upper hi'
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro f hf
      apply h
      refine ⟨Fin.snoc f i, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro i hi' j hj' he
      change n - tetrahedral i = n - tetrahedral j at he
      have hi := upper hi'
      have hj := upper hj'
      exact tetrahedral_strictMono.injective (by omega)
  simp only [I, Set.ncard_Icc_nat] at hc
  omega
