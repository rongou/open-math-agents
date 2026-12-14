import OMAStatements.S_mo_40583

open OMA.S_mo_40583


private def c2_0 : Cell 2 := ⟨(0, 0), by decide⟩
private def c2_1 : Cell 2 := ⟨(0, 1), by decide⟩
private def c2_2 : Cell 2 := ⟨(0, 2), by decide⟩
private def c2_3 : Cell 2 := ⟨(1, 0), by decide⟩
private def c2_4 : Cell 2 := ⟨(1, 1), by decide⟩
private def c2_5 : Cell 2 := ⟨(2, 0), by decide⟩

private theorem u2 : (Finset.univ : Finset (Cell 2)) = {c2_0, c2_1, c2_2, c2_3, c2_4, c2_5} := by decide

private def f2 (i : Fin 5) (c : Cell 2) : ℕ :=
  if c = c2_0 then (![1 ,1 ,0 ,0 ,0] : Fin 5 → ℕ) i else
  if c = c2_1 then (![0 ,0 ,2 ,1 ,0] : Fin 5 → ℕ) i else
  if c = c2_2 then (![1 ,0 ,0 ,0 ,1] : Fin 5 → ℕ) i else
  if c = c2_3 then (![0 ,0 ,0 ,1 ,2] : Fin 5 → ℕ) i else
  if c = c2_4 then (![0 ,2 ,0 ,1 ,0] : Fin 5 → ℕ) i else
  (![1 ,0 ,1 ,0 ,0] : Fin 5 → ℕ) i

private theorem ext2 {a b : Cell 2 → ℕ}
    (h0 : a c2_0 = b c2_0)
    (h1 : a c2_1 = b c2_1)
    (h2 : a c2_2 = b c2_2)
    (h3 : a c2_3 = b c2_3)
    (h4 : a c2_4 = b c2_4)
    (h5 : a c2_5 = b c2_5)
    : a = b := by
  funext c
  have hc := Finset.mem_univ c
  rw [u2] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 4000000 in
private theorem count2 : omega 2 3 2 2 = 5 := by
  have hr : Sol 2 3 2 2 = Set.range f2 := by
    ext α
    constructor
    · intro h
      change (∑ c : Cell 2, c.val.1.val * α c) = 2 ∧ (∑ c : Cell 2, c.val.2.val * α c) = 2 ∧ (∑ c : Cell 2, α c) = 3 at h
      rcases h with ⟨h1,h2,h3⟩
      rw [u2] at h1 h2 h3
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h1 h2 h3
      change 0 * α c2_0 + (0 * α c2_1 + (0 * α c2_2 + (1 * α c2_3 + (1 * α c2_4 + (2 * α c2_5))))) = 2 at h1
      change 0 * α c2_0 + (1 * α c2_1 + (2 * α c2_2 + (0 * α c2_3 + (1 * α c2_4 + (0 * α c2_5))))) = 2 at h2
      change α c2_0 + (α c2_1 + (α c2_2 + (α c2_3 + (α c2_4 + (α c2_5))))) = 3 at h3
      have hh :
        (α c2_0 = 1 ∧ α c2_1 = 0 ∧ α c2_2 = 1 ∧ α c2_3 = 0 ∧ α c2_4 = 0 ∧ α c2_5 = 1) ∨
        (α c2_0 = 1 ∧ α c2_1 = 0 ∧ α c2_2 = 0 ∧ α c2_3 = 0 ∧ α c2_4 = 2 ∧ α c2_5 = 0) ∨
        (α c2_0 = 0 ∧ α c2_1 = 2 ∧ α c2_2 = 0 ∧ α c2_3 = 0 ∧ α c2_4 = 0 ∧ α c2_5 = 1) ∨
        (α c2_0 = 0 ∧ α c2_1 = 1 ∧ α c2_2 = 0 ∧ α c2_3 = 1 ∧ α c2_4 = 1 ∧ α c2_5 = 0) ∨
        (α c2_0 = 0 ∧ α c2_1 = 0 ∧ α c2_2 = 1 ∧ α c2_3 = 2 ∧ α c2_4 = 0 ∧ α c2_5 = 0) := by
        have a : α c2_2 ≤ 1 := by omega
        have b : α c2_5 ≤ 1 := by omega
        have c : α c2_4 ≤ 2 := by omega
        interval_cases α c2_2 <;> interval_cases α c2_5 <;> interval_cases α c2_4 <;> omega
      rcases hh with hh | hh | hh | hh | hh
      · refine ⟨0, ext2 ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 1 = α c2_0
          exact hh.1.symm
        · change 0 = α c2_1
          exact hh.2.1.symm
        · change 1 = α c2_2
          exact hh.2.2.1.symm
        · change 0 = α c2_3
          exact hh.2.2.2.1.symm
        · change 0 = α c2_4
          exact hh.2.2.2.2.1.symm
        · change 1 = α c2_5
          exact hh.2.2.2.2.2.symm
      · refine ⟨1, ext2 ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 1 = α c2_0
          exact hh.1.symm
        · change 0 = α c2_1
          exact hh.2.1.symm
        · change 0 = α c2_2
          exact hh.2.2.1.symm
        · change 0 = α c2_3
          exact hh.2.2.2.1.symm
        · change 2 = α c2_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c2_5
          exact hh.2.2.2.2.2.symm
      · refine ⟨2, ext2 ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c2_0
          exact hh.1.symm
        · change 2 = α c2_1
          exact hh.2.1.symm
        · change 0 = α c2_2
          exact hh.2.2.1.symm
        · change 0 = α c2_3
          exact hh.2.2.2.1.symm
        · change 0 = α c2_4
          exact hh.2.2.2.2.1.symm
        · change 1 = α c2_5
          exact hh.2.2.2.2.2.symm
      · refine ⟨3, ext2 ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c2_0
          exact hh.1.symm
        · change 1 = α c2_1
          exact hh.2.1.symm
        · change 0 = α c2_2
          exact hh.2.2.1.symm
        · change 1 = α c2_3
          exact hh.2.2.2.1.symm
        · change 1 = α c2_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c2_5
          exact hh.2.2.2.2.2.symm
      · refine ⟨4, ext2 ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c2_0
          exact hh.1.symm
        · change 0 = α c2_1
          exact hh.2.1.symm
        · change 1 = α c2_2
          exact hh.2.2.1.symm
        · change 2 = α c2_3
          exact hh.2.2.2.1.symm
        · change 0 = α c2_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c2_5
          exact hh.2.2.2.2.2.symm
    · rintro ⟨i, rfl⟩
      fin_cases i <;> change _ ∧ _ ∧ _ <;> decide
  rw [omega, hr, Set.ncard_range_of_injective]
  · simp
  · change ∀ i j : Fin 5, f2 i = f2 j → i = j
    decide

private def c3_0 : Cell 3 := ⟨(0, 0), by decide⟩
private def c3_1 : Cell 3 := ⟨(0, 1), by decide⟩
private def c3_2 : Cell 3 := ⟨(0, 2), by decide⟩
private def c3_3 : Cell 3 := ⟨(0, 3), by decide⟩
private def c3_4 : Cell 3 := ⟨(1, 0), by decide⟩
private def c3_5 : Cell 3 := ⟨(1, 1), by decide⟩
private def c3_6 : Cell 3 := ⟨(1, 2), by decide⟩
private def c3_7 : Cell 3 := ⟨(2, 0), by decide⟩
private def c3_8 : Cell 3 := ⟨(2, 1), by decide⟩
private def c3_9 : Cell 3 := ⟨(3, 0), by decide⟩

private theorem u3 : (Finset.univ : Finset (Cell 3)) = {c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9} := by decide

private def f3 (i : Fin 4) (c : Cell 3) : ℕ :=
  if c = c3_0 then (![0 ,0 ,0 ,0] : Fin 4 → ℕ) i else
  if c = c3_1 then (![1 ,0 ,0 ,0] : Fin 4 → ℕ) i else
  if c = c3_2 then (![0 ,1 ,0 ,0] : Fin 4 → ℕ) i else
  if c = c3_3 then (![0 ,0 ,0 ,0] : Fin 4 → ℕ) i else
  if c = c3_4 then (![0 ,0 ,1 ,0] : Fin 4 → ℕ) i else
  if c = c3_5 then (![0 ,0 ,0 ,2] : Fin 4 → ℕ) i else
  if c = c3_6 then (![0 ,0 ,1 ,0] : Fin 4 → ℕ) i else
  if c = c3_7 then (![0 ,1 ,0 ,0] : Fin 4 → ℕ) i else
  if c = c3_8 then (![1 ,0 ,0 ,0] : Fin 4 → ℕ) i else
  (![0 ,0 ,0 ,0] : Fin 4 → ℕ) i

private theorem ext3 {a b : Cell 3 → ℕ}
    (h0 : a c3_0 = b c3_0)
    (h1 : a c3_1 = b c3_1)
    (h2 : a c3_2 = b c3_2)
    (h3 : a c3_3 = b c3_3)
    (h4 : a c3_4 = b c3_4)
    (h5 : a c3_5 = b c3_5)
    (h6 : a c3_6 = b c3_6)
    (h7 : a c3_7 = b c3_7)
    (h8 : a c3_8 = b c3_8)
    (h9 : a c3_9 = b c3_9)
    : a = b := by
  funext c
  have hc := Finset.mem_univ c
  rw [u3] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 4000000 in
private theorem count3 : omega 3 2 2 2 = 4 := by
  have hr : Sol 3 2 2 2 = Set.range f3 := by
    ext α
    constructor
    · intro h
      change (∑ c : Cell 3, c.val.1.val * α c) = 2 ∧ (∑ c : Cell 3, c.val.2.val * α c) = 2 ∧ (∑ c : Cell 3, α c) = 2 at h
      rcases h with ⟨h1,h2,h3⟩
      rw [u3] at h1 h2 h3
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h1 h2 h3
      change 0 * α c3_0 + (0 * α c3_1 + (0 * α c3_2 + (0 * α c3_3 + (1 * α c3_4 + (1 * α c3_5 + (1 * α c3_6 + (2 * α c3_7 + (2 * α c3_8 + (3 * α c3_9))))))))) = 2 at h1
      change 0 * α c3_0 + (1 * α c3_1 + (2 * α c3_2 + (3 * α c3_3 + (0 * α c3_4 + (1 * α c3_5 + (2 * α c3_6 + (0 * α c3_7 + (1 * α c3_8 + (0 * α c3_9))))))))) = 2 at h2
      change α c3_0 + (α c3_1 + (α c3_2 + (α c3_3 + (α c3_4 + (α c3_5 + (α c3_6 + (α c3_7 + (α c3_8 + (α c3_9))))))))) = 2 at h3
      have hh :
        (α c3_0 = 0 ∧ α c3_1 = 1 ∧ α c3_2 = 0 ∧ α c3_3 = 0 ∧ α c3_4 = 0 ∧ α c3_5 = 0 ∧ α c3_6 = 0 ∧ α c3_7 = 0 ∧ α c3_8 = 1 ∧ α c3_9 = 0) ∨
        (α c3_0 = 0 ∧ α c3_1 = 0 ∧ α c3_2 = 1 ∧ α c3_3 = 0 ∧ α c3_4 = 0 ∧ α c3_5 = 0 ∧ α c3_6 = 0 ∧ α c3_7 = 1 ∧ α c3_8 = 0 ∧ α c3_9 = 0) ∨
        (α c3_0 = 0 ∧ α c3_1 = 0 ∧ α c3_2 = 0 ∧ α c3_3 = 0 ∧ α c3_4 = 1 ∧ α c3_5 = 0 ∧ α c3_6 = 1 ∧ α c3_7 = 0 ∧ α c3_8 = 0 ∧ α c3_9 = 0) ∨
        (α c3_0 = 0 ∧ α c3_1 = 0 ∧ α c3_2 = 0 ∧ α c3_3 = 0 ∧ α c3_4 = 0 ∧ α c3_5 = 2 ∧ α c3_6 = 0 ∧ α c3_7 = 0 ∧ α c3_8 = 0 ∧ α c3_9 = 0) := by
        have a : α c3_2 ≤ 1 := by omega
        have b : α c3_6 ≤ 1 := by omega
        have c : α c3_8 ≤ 1 := by omega
        have e : α c3_5 ≤ 2 := by omega
        interval_cases α c3_2 <;> interval_cases α c3_6 <;> interval_cases α c3_8 <;> interval_cases α c3_5 <;> omega
      rcases hh with hh | hh | hh | hh
      · refine ⟨0, ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c3_0
          exact hh.1.symm
        · change 1 = α c3_1
          exact hh.2.1.symm
        · change 0 = α c3_2
          exact hh.2.2.1.symm
        · change 0 = α c3_3
          exact hh.2.2.2.1.symm
        · change 0 = α c3_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c3_5
          exact hh.2.2.2.2.2.1.symm
        · change 0 = α c3_6
          exact hh.2.2.2.2.2.2.1.symm
        · change 0 = α c3_7
          exact hh.2.2.2.2.2.2.2.1.symm
        · change 1 = α c3_8
          exact hh.2.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_9
          exact hh.2.2.2.2.2.2.2.2.2.symm
      · refine ⟨1, ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c3_0
          exact hh.1.symm
        · change 0 = α c3_1
          exact hh.2.1.symm
        · change 1 = α c3_2
          exact hh.2.2.1.symm
        · change 0 = α c3_3
          exact hh.2.2.2.1.symm
        · change 0 = α c3_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c3_5
          exact hh.2.2.2.2.2.1.symm
        · change 0 = α c3_6
          exact hh.2.2.2.2.2.2.1.symm
        · change 1 = α c3_7
          exact hh.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_8
          exact hh.2.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_9
          exact hh.2.2.2.2.2.2.2.2.2.symm
      · refine ⟨2, ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c3_0
          exact hh.1.symm
        · change 0 = α c3_1
          exact hh.2.1.symm
        · change 0 = α c3_2
          exact hh.2.2.1.symm
        · change 0 = α c3_3
          exact hh.2.2.2.1.symm
        · change 1 = α c3_4
          exact hh.2.2.2.2.1.symm
        · change 0 = α c3_5
          exact hh.2.2.2.2.2.1.symm
        · change 1 = α c3_6
          exact hh.2.2.2.2.2.2.1.symm
        · change 0 = α c3_7
          exact hh.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_8
          exact hh.2.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_9
          exact hh.2.2.2.2.2.2.2.2.2.symm
      · refine ⟨3, ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · change 0 = α c3_0
          exact hh.1.symm
        · change 0 = α c3_1
          exact hh.2.1.symm
        · change 0 = α c3_2
          exact hh.2.2.1.symm
        · change 0 = α c3_3
          exact hh.2.2.2.1.symm
        · change 0 = α c3_4
          exact hh.2.2.2.2.1.symm
        · change 2 = α c3_5
          exact hh.2.2.2.2.2.1.symm
        · change 0 = α c3_6
          exact hh.2.2.2.2.2.2.1.symm
        · change 0 = α c3_7
          exact hh.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_8
          exact hh.2.2.2.2.2.2.2.2.1.symm
        · change 0 = α c3_9
          exact hh.2.2.2.2.2.2.2.2.2.symm
    · rintro ⟨i, rfl⟩
      fin_cases i <;> change _ ∧ _ ∧ _ <;> decide
  rw [omega, hr, Set.ncard_range_of_injective]
  · simp
  · change ∀ i j : Fin 4, f3 i = f3 j → i = j
    decide

theorem OMA.solution : type_of% @OMA.S_mo_40583.main := by
  intro h
  have hh := h 2 3 2 2
  rw [count2, count3] at hh
  omega
