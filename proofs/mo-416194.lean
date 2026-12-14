import OMAStatements.S_mo_416194

private def c1 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i

private def c2 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0

private def c3 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then x i * x j * x k else 0

private def m2 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i ^ 2

private def m21 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i ^ 2 * x j else 0

private def m3 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i ^ 3

private lemma c1_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c1 x = c1 (fun i => x i.castSucc) + x (Fin.last n) := by
  simp [c1, Fin.sum_univ_castSucc]

private lemma m2_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m2 x = m2 (fun i => x i.castSucc) + x (Fin.last n) ^ 2 := by
  simp [m2, Fin.sum_univ_castSucc]

private lemma m3_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m3 x = m3 (fun i => x i.castSucc) + x (Fin.last n) ^ 3 := by
  simp [m3, Fin.sum_univ_castSucc]

private lemma c2_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c2 x = c2 (fun i => x i.castSucc) + c1 (fun i => x i.castSucc) * x (Fin.last n) := by
  unfold c2 c1
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1), if Fin.last n < j then x (Fin.last n) * x j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : ¬ Fin.last n < j := not_lt.mpr (Fin.le_last j)
    simp [h]
  rw [hlast, add_zero]
  have hinner :
      (∑ i : Fin n, ∑ j : Fin (n + 1), if i.castSucc < j then x i.castSucc * x j else 0) =
      (∑ i : Fin n, ((∑ j : Fin n, if i < j then x i.castSucc * x j.castSucc else 0) +
        x i.castSucc * x (Fin.last n))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]
  rw [hinner, Finset.sum_add_distrib, Finset.sum_mul]

private lemma c3_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c3 x = c3 (fun i => x i.castSucc) + c2 (fun i => x i.castSucc) * x (Fin.last n) := by
  unfold c3 c2
  rw [Fin.sum_univ_castSucc]
  have hlast1 :
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if Fin.last n < j ∧ j < k then x (Fin.last n) * x j * x k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : ¬ Fin.last n < j := not_lt.mpr (Fin.le_last j)
    simp [h]
  rw [hlast1, add_zero]
  have hstep1 :
      (∑ i : Fin n, ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if i.castSucc < j ∧ j < k then x i.castSucc * x j * x k else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        ((∑ k : Fin n, if i < j ∧ j < k then x i.castSucc * x j.castSucc * x k.castSucc else 0) +
         (if i < j then x i.castSucc * x j.castSucc * x (Fin.last n) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    have hlast2 :
        (∑ k : Fin (n + 1),
          if i.castSucc < Fin.last n ∧ Fin.last n < k then
            x i.castSucc * x (Fin.last n) * x k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have h : ¬ Fin.last n < k := not_lt.mpr (Fin.le_last k)
      simp [h]
    rw [hlast2, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]
  rw [hstep1]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

private lemma m21_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m21 x = m21 (fun i => x i.castSucc) +
      m2 (fun i => x i.castSucc) * x (Fin.last n) +
      x (Fin.last n) ^ 2 * c1 (fun i => x i.castSucc) := by
  unfold m21 m2 c1
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ j : Fin (n + 1), if Fin.last n ≠ j then x (Fin.last n) ^ 2 * x j else 0) =
      x (Fin.last n) ^ 2 * ∑ j : Fin n, x j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp [Finset.mul_sum, fun j : Fin n => (Fin.castSucc_ne_last j).symm]
  have hinit :
      (∑ i : Fin n, ∑ j : Fin (n + 1),
        if i.castSucc ≠ j then x i.castSucc ^ 2 * x j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i.castSucc ^ 2 * x j.castSucc else 0) +
      (∑ i : Fin n, x i.castSucc ^ 2) * x (Fin.last n) := by
    have h1 :
        (∑ i : Fin n, ∑ j : Fin (n + 1),
          if i.castSucc ≠ j then x i.castSucc ^ 2 * x j else 0) =
        ∑ i : Fin n, ((∑ j : Fin n, if i ≠ j then x i.castSucc ^ 2 * x j.castSucc else 0) +
          x i.castSucc ^ 2 * x (Fin.last n)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]
    rw [h1, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hlast, hinit]

private lemma identities (n : ℕ) (x : Fin n → ℤ) :
    m2 x = c1 x ^ 2 - 2 * c2 x ∧
    m21 x = c1 x * c2 x - 3 * c3 x ∧
    m3 x = c1 x ^ 3 - 3 * c1 x * c2 x + 3 * c3 x := by
  induction n with
  | zero =>
    simp [c1, c2, c3, m2, m21, m3]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i => x i.castSucc)
    rw [c1_succ, c2_succ, c3_succ, m2_succ, m21_succ, m3_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h1, h2]; ring
    · rw [h3]; ring

theorem OMA.solution : type_of% @OMA.S_mo_416194.main := by
  intro n x
  exact identities n x
