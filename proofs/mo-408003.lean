import OMAStatements.S_mo_408003

private lemma one_ne_neg_one_of_two_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (1 : K) ≠ -1 := by
  intro h
  apply h2
  have : (1 : K) + 1 = 0 := by
    calc (1 : K) + 1 = -1 + 1 := by nth_rw 1 [h]
      _ = 0 := neg_add_cancel 1
  simpa [one_add_one_eq_two] using this

private def signVec {K : Type} [Field K] (k : Fin 8) : Fin 4 → K :=
  fun i =>
    if i = 0 then 1
    else if (k.val / 2 ^ (i.val - 1)) % 2 = 0 then 1
    else -1

private lemma signVec_sq {K : Type} [Field K] (k : Fin 8) (i : Fin 4) :
    signVec (K := K) k i * signVec (K := K) k i = 1 := by
  unfold signVec
  split_ifs <;> simp

private lemma signVec_sq' {K : Type} [Field K] (k : Fin 8) (i : Fin 4) :
    (signVec (K := K) k i) ^ 2 = 1 := by
  rw [sq, signVec_sq]

theorem OMA.solution : type_of% @OMA.S_mo_408003.main := by
  intro K _ h2
  have h1ne : (1 : K) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2
  constructor
  · -- Part 1: hyperplane reflection diag(1, 1, 1, -1)
    let d : Fin 4 → K := fun i => if i = 3 then -1 else 1
    let M : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal d
    refine ⟨M, ?_, ?_, ?_⟩
    · refine ⟨⟨M, M, ?_, ?_⟩, rfl⟩
      · ext i j
        simp only [M, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, d]
          split_ifs <;> simp
        · simp [hij]
      · ext i j
        simp only [M, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, d]
          split_ifs <;> simp
        · simp [hij]
    · intro c hc
      have h0 : M 0 0 = (c • (1 : Matrix (Fin 4) (Fin 4) K)) 0 0 := by rw [hc]
      have h3 : M 3 3 = (c • (1 : Matrix (Fin 4) (Fin 4) K)) 3 3 := by rw [hc]
      simp [M, d] at h0 h3
      exact h1ne (h0.trans h3.symm)
    · intro x hx
      ext i
      simp only [M, Matrix.mulVec_diagonal, d]
      by_cases hi : i = 3
      · subst hi
        simp [hx]
      · simp [hi]
  · -- Part 2: 8 sign-change matrices preserving both quadrics
    intro a
    let M : Fin 8 → Matrix (Fin 4) (Fin 4) K := fun k => Matrix.diagonal (signVec k)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro k
      refine ⟨⟨M k, M k, ?_, ?_⟩, rfl⟩
      · ext i j
        simp only [M, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp [signVec_sq]
        · simp [hij]
      · ext i j
        simp only [M, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp [signVec_sq]
        · simp [hij]
    · intro i j ⟨c, _, hcij⟩
      have h0 : M i 0 0 = (c • M j) 0 0 := by rw [hcij]
      simp [M, signVec] at h0
      subst h0
      have hdiag : ∀ m : Fin 4, signVec (K := K) i m = signVec (K := K) j m := by
        intro m
        have hm := congrFun (congrFun hcij m) m
        simpa [M] using hm
      have hbit : ∀ r : Fin 3, (i.val / 2 ^ r.val) % 2 = (j.val / 2 ^ r.val) % 2 := by
        intro r
        have hm := hdiag ⟨r.val + 1, by omega⟩
        simp only [signVec] at hm
        have hne0 : (⟨r.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
        simp only [hne0, ↓reduceIte, Nat.add_sub_cancel] at hm
        split_ifs at hm with hi' hj'
        · exact hi'.trans hj'.symm
        · exact absurd hm h1ne
        · exact absurd hm.symm h1ne
        · omega
      have hb0 := hbit 0
      have hb1 := hbit 1
      have hb2 := hbit 2
      simp at hb0 hb1 hb2
      ext
      omega
    · intro k x
      constructor
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [M, Matrix.mulVec_diagonal, mul_pow, signVec_sq', one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [M, Matrix.mulVec_diagonal, mul_pow, signVec_sq', one_mul]
