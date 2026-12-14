import OMAStatements.S_mo_198407

open Matrix OMA.S_mo_198407

lemma diag_binary {n : ℕ} (t : Finset (Fin n)) : binary (selectDiag t) := by
  intro i j
  by_cases h : i = j <;> by_cases ht : i ∈ t <;> simp_all [selectDiag]

lemma diag_rank {n : ℕ} (t : Finset (Fin n)) : (selectDiag t).rank = t.card := by
  classical
  rw [selectDiag, Matrix.rank_diagonal, Fintype.card_subtype]
  simp

lemma complement {n : ℕ} (t : Finset (Fin n)) :
    (1 : Mat n) - selectDiag t = selectDiag tᶜ := by
  ext i j
  by_cases h : i = j <;> by_cases ht : i ∈ t <;>
    simp_all [selectDiag]

theorem OMA.solution : type_of% @OMA.S_mo_198407.main := by
  classical
  constructor
  · intro n M Q hM
    constructor
    · rintro ⟨hQ, hC, hr⟩
      refine ⟨hQ, ?_, ⟨LinearEquiv.ofFinrankEq _ _ hr⟩⟩
      intro i j
      rcases hC i j with h | h <;> change M i j - Q i j = _ at h <;> linarith
    · rintro ⟨hQ, hle, ⟨e⟩⟩
      refine ⟨hQ, ?_, e.finrank_eq⟩
      intro i j
      have h := hle i j
      rcases hM i j with hm | hm <;> rcases hQ i j with hq | hq <;>
        simp_all <;> linarith
  have hId (n : ℕ) (Q : Mat n) : balanced 1 Q ↔
      ∃ t : Finset (Fin n), Q = selectDiag t ∧ 2 * t.card = n := by
    constructor
    · rintro ⟨hQ,hC,hr⟩
      let t := Finset.univ.filter fun i => Q i i = 1
      have he : Q = selectDiag t := by
        ext i j
        by_cases hij : i = j
        · subst j
          rcases hQ i i with h | h <;> simp [selectDiag,t,h]
        · rcases hQ i j with h | h
          · simp [selectDiag, hij, h]
          · have hc := hC i j
            norm_num [Matrix.sub_apply, Matrix.one_apply, hij, h] at hc
      refine ⟨t,he,?_⟩
      simp [he, complement, diag_rank, Finset.card_compl] at hr
      omega
    · rintro ⟨t,rfl,ht⟩
      refine ⟨diag_binary t, ?_, ?_⟩
      · rw [complement]
        exact diag_binary _
      · simp [complement, diag_rank, Finset.card_compl]
        omega
  refine ⟨hId, ?_⟩
  rintro n ⟨k,hk⟩ ⟨Q,hQ⟩
  obtain ⟨t,_,ht⟩ := (hId n Q).mp hQ
  omega
