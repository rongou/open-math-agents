import OMAStatements.S_mo_368966

open OMA.S_mo_368966

theorem OMA.solution : type_of% @OMA.S_mo_368966.main := by
  intro n j l hl
  refine ⟨1, (l * Fintype.card (MultiIndexPair n j) : ℕ), one_pos, ?_, ?_⟩
  · have hcard : 0 < Fintype.card (MultiIndexPair n j) := by
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨(fun _ => ⟨0, Nat.succ_pos j⟩, fun _ => ⟨0, Nat.succ_pos j⟩), ?_⟩⟩
      simp
    exact Nat.cast_pos.mpr (Nat.mul_pos hl hcard)
  · intro d
    constructor
    · rw [one_mul]
      unfold wittmannMaxNorm gkSumNorm
      apply Finset.sup_le
      intro i _
      apply Finset.sup_le
      intro p _
      have h1 : d i p ≤ ∑ q : MultiIndexPair n j, d i q :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p)
      have h2 : (∑ q : MultiIndexPair n j, d i q) ≤
          ∑ r : Fin l, ∑ q : MultiIndexPair n j, d r q :=
        Finset.single_le_sum (f := fun r => ∑ q : MultiIndexPair n j, d r q)
          (fun _ _ => zero_le) (Finset.mem_univ i)
      exact le_trans h1 h2
    · unfold wittmannMaxNorm gkSumNorm
      have hle : ∀ i : Fin l, ∑ p : MultiIndexPair n j, d i p ≤
          (Fintype.card (MultiIndexPair n j) : NNReal) *
            Finset.univ.sup (fun i : Fin l => Finset.univ.sup (fun p : MultiIndexPair n j => d i p)) := by
        intro i
        calc ∑ p : MultiIndexPair n j, d i p
            ≤ ∑ _p : MultiIndexPair n j,
                Finset.univ.sup (fun r : Fin l => Finset.univ.sup (fun q : MultiIndexPair n j => d r q)) := by
              apply Finset.sum_le_sum
              intro p _
              exact le_trans (Finset.le_sup (f := fun q => d i q) (Finset.mem_univ p))
                (Finset.le_sup (f := fun r => Finset.univ.sup (fun q => d r q)) (Finset.mem_univ i))
          _ = (Fintype.card (MultiIndexPair n j) : NNReal) *
                Finset.univ.sup (fun r : Fin l => Finset.univ.sup (fun q : MultiIndexPair n j => d r q)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ i : Fin l, ∑ p : MultiIndexPair n j, d i p
          ≤ ∑ _i : Fin l,
              (Fintype.card (MultiIndexPair n j) : NNReal) *
                Finset.univ.sup (fun r : Fin l => Finset.univ.sup (fun q : MultiIndexPair n j => d r q)) :=
            Finset.sum_le_sum (fun i _ => hle i)
        _ = ((l * Fintype.card (MultiIndexPair n j) : ℕ) : NNReal) *
              Finset.univ.sup (fun r : Fin l => Finset.univ.sup (fun q : MultiIndexPair n j => d r q)) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
