import OMAStatements.S_arxiv_2312_16776

open OMA.S_arxiv_2312_16776

private lemma step_iter_none {n : ℕ} (a b : Fin n) :
    ∀ k, (step a b)^[k] none = none
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact step_iter_none a b k

private lemma step_isGreatest {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S : Finset (Fin n)) :
    IsGreatest {k : ℕ | (step a b)^[k] (some S) ≠ none} (lengthUp a b S) := by
  by_cases hb : b ∈ S <;> by_cases ha : a ∈ S
  · refine ⟨?_, ?_⟩
    · simp [lengthUp, step, hb, ha]
    · intro k hk
      simp only [Set.mem_setOf_eq] at hk
      simp only [lengthUp, hb, ha, ↓reduceIte]
      by_contra hlt
      have hge : 2 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [Function.iterate_add_apply] at hk
      have h2 : (step a b)^[2] (some S) = none := by
        simp [step, hb, ha]
      rw [h2, step_iter_none] at hk
      exact hk rfl
  · refine ⟨?_, ?_⟩
    · have h2 : (step a b)^[2] (some S) = some ((insert a S).erase b) := by
        simp [step, hb, ha]
      simp [lengthUp, hb, ha, h2]
    · intro k hk
      simp only [Set.mem_setOf_eq] at hk
      simp only [lengthUp, hb, ha, ↓reduceIte]
      by_contra hlt
      have hge : 3 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [Function.iterate_add_apply] at hk
      have h3 : (step a b)^[3] (some S) = none := by
        simp [step, hb, ha]
      rw [h3, step_iter_none] at hk
      exact hk rfl
  · refine ⟨by simp [lengthUp, hb], ?_⟩
    intro k hk
    simp only [Set.mem_setOf_eq] at hk
    simp only [lengthUp, hb, ↓reduceIte]
    cases k with
    | zero => exact le_rfl
    | succ m =>
      rw [Function.iterate_succ_apply] at hk
      have h1 : step a b (some S) = none := by simp [step, hb]
      rw [h1, step_iter_none] at hk
      exact absurd rfl hk
  · refine ⟨by simp [lengthUp, hb], ?_⟩
    intro k hk
    simp only [Set.mem_setOf_eq] at hk
    simp only [lengthUp, hb, ↓reduceIte]
    cases k with
    | zero => exact le_rfl
    | succ m =>
      rw [Function.iterate_succ_apply] at hk
      have h1 : step a b (some S) = none := by simp [step, hb]
      rw [h1, step_iter_none] at hk
      exact absurd rfl hk

private lemma step_nonempty {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S C : Finset (Fin n))
    (h : step a b (some S) = some C) : C.Nonempty := by
  by_cases hb : b ∈ S
  · by_cases ha : a ∈ S
    · simp [step, hb, ha] at h
      subst h
      exact ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩⟩
    · simp [step, hb, ha] at h
      subst h
      exact ⟨a, Finset.mem_insert_self a S⟩
  · simp [step, hb] at h

private lemma step_symm {n : ℕ} (a b : Fin n) (hab : a ≠ b) (S C : Finset (Fin n))
    (h : step a b (some S) = some C) : step b a (some C) = some S := by
  by_cases hb : b ∈ S
  · by_cases ha : a ∈ S
    · simp [step, hb, ha] at h
      subst h
      have ha' : a ∈ S.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
      have hb' : b ∉ S.erase b := Finset.notMem_erase b S
      simp [step, ha', hb', Finset.insert_erase hb]
    · simp [step, hb, ha] at h
      subst h
      have ha' : a ∈ insert a S := Finset.mem_insert_self a S
      have hb' : b ∈ insert a S := Finset.mem_insert_of_mem hb
      simp [step, ha', hb', Finset.erase_insert ha]
  · simp [step, hb] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _
  have hne : i ≠ j := by
    intro h
    rw [h] at hij
    omega
  refine ⟨step_isGreatest i j hne S, step_isGreatest j i hne.symm S, ?_, ?_, ?_, ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [lengthUp, hi, hj] <;> decide
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [lengthUp, weight, hi, hj]
  · intro C hC
    rcases hC with h1 | h2
    · exact step_nonempty i j hne S C h1
    · exact step_nonempty j i hne.symm S C h2
  · intro C
    refine ⟨⟨step_symm i j hne S C, step_symm j i hne.symm C S⟩, ?_⟩
    intro hC
    by_cases hj : j ∈ S
    · by_cases hi : i ∈ S
      · simp [step, hj, hi] at hC
        subst hC
        funext x
        simp only [Pi.sub_apply, lengthUp, hj, hi, ↓reduceIte,
          show ¬ Even (1 : ℕ) by decide, Pi.neg_apply, Pi.single_apply, weight]
        by_cases hxj : x = j
        · subst hxj; simp [hj]
        · simp [hxj]
      · simp [step, hj, hi] at hC
        subst hC
        funext x
        simp only [Pi.sub_apply, lengthUp, hj, hi, ↓reduceIte,
          show Even (2 : ℕ) by decide, Pi.single_apply, weight]
        by_cases hxi : x = i
        · subst hxi; simp [hi]
        · simp [hxi]
    · simp [step, hj] at hC
