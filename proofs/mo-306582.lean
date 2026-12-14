import OMAStatements.S_mo_306582

open OMA.S_mo_306582

private lemma vonNeumannList_length (n : ℕ) : (vonNeumannList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vonNeumannList, ih]

private lemma vonNeumannList_getElem (n : ℕ) (k : ℕ) (hk : k < (vonNeumannList n).length) :
    (vonNeumannList n)[k] = vonNeumann k := by
  induction n with
  | zero => simp [vonNeumannList] at hk
  | succ n ih =>
    have hlen : (vonNeumannList n).length = n := vonNeumannList_length n
    have hkn : k < n + 1 := by simpa [vonNeumannList_length] using hk
    simp only [vonNeumannList]
    by_cases hlt : k < n
    · rw [List.getElem_append_left (by omega)]
      exact ih (by omega)
    · have hkeq : k = n := by omega
      subst hkeq
      rw [List.getElem_append_right (by omega)]
      simp [hlen, vonNeumann]

private def diagOffset (side : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => diagOffset side k + side k + 1

private lemma diagOffset_mono (side : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    diagOffset side a ≤ diagOffset side b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    simp only [diagOffset]
    omega

private lemma diagOffset_add_le (side : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    diagOffset side a + side a ≤ diagOffset side b + side b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · have h1 : diagOffset side (a + 1) ≤ diagOffset side b := diagOffset_mono side hlt
    simp only [diagOffset] at h1
    omega

private lemma packable_vonNeumann_strong :
    ∀ n : ℕ, ∀ k ≤ n, ∃ s : ℕ, Packable (vonNeumann k) s s := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨3, Packable.empty⟩
  | succ n ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · let side : ℕ → ℕ := fun m =>
        if hm : m ≤ n then Classical.choose (ih m hm) else 0
      have hside : ∀ m (hm : m ≤ n), Packable (vonNeumann m) (side m) (side m) := by
        intro m hm
        simp only [side, dif_pos hm]
        exact Classical.choose_spec (ih m hm)
      let elems := vonNeumannList (n + 1)
      have hlen : elems.length = n + 1 := vonNeumannList_length (n + 1)
      have hne : elems ≠ [] := by
        intro h
        have : elems.length = 0 := by simp [h]
        omega
      let W := diagOffset side n + side n
      refine ⟨W + 4, ?_⟩
      change Packable (HFSet.mk elems) (W + 4) (W + 4)
      refine Packable.nonempty elems hne
        (fun i => side i.val) (fun i => side i.val)
        (fun i => diagOffset side i.val) (fun i => diagOffset side i.val)
        W W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        have hi : i.val < n + 1 := by omega
        have hget : elems.get i = vonNeumann i.val := by
          exact vonNeumannList_getElem (n + 1) i.val i.isLt
        rw [hget]
        exact hside i.val (Nat.le_of_lt_succ hi)
      · intro i
        have hi : i.val ≤ n := by omega
        exact diagOffset_add_le side hi
      · intro i
        have hi : i.val ≤ n := by omega
        exact diagOffset_add_le side hi
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨n, by omega⟩, rfl⟩
      · exact ⟨⟨n, by omega⟩, rfl⟩
      · intro i j hij
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt_ij | hgt_ij
        · left
          have h1 : diagOffset side (i.val + 1) ≤ diagOffset side j.val :=
            diagOffset_mono side hlt_ij
          simp only [diagOffset] at h1
          exact h1
        · right; left
          have h1 : diagOffset side (j.val + 1) ≤ diagOffset side i.val :=
            diagOffset_mono side hgt_ij
          simp only [diagOffset] at h1
          exact h1
    · exact ih k (Nat.le_of_lt_succ hlt)

theorem OMA.solution : type_of% @OMA.S_mo_306582.main := by
  intro n
  exact packable_vonNeumann_strong n n (le_refl n)
