import OMAStatements.S_mo_330704

open OMA.S_mo_330704

private theorem full_count {n c t : ℕ} {s : BinState n c}
    (ht : t ≤ c) (h : ∀ i, c ≤ (s i).val) : above n c t s = n := by
  unfold above
  rw [Finset.filter_true_of_mem]
  · simp
  · intro i hi
    exact ht.trans (h i)

private theorem deficit_step {n c : ℕ} {s : BinState n c} {i : Fin n}
    (hi : i ∈ available n c s) :
    deficit n c s = deficit n c (advance n c s i) + 1 := by
  have hlt : (s i).val < c := (Finset.mem_filter.mp hi).2
  unfold deficit
  calc
    _ = ∑ j : Fin n, ((c - (advance n c s i j).val) + (if j = i then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hb := (s j).isLt
      by_cases hji : j = i
      · subst j
        simp [advance, Nat.min_eq_right (by omega : (s i).val + 1 ≤ c)]
        omega
      · simp [advance, hji, Nat.min_eq_right (by omega : (s j).val ≤ c)]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem expected_full {n c t : ℕ} (ht : t ≤ c) (k : ℕ)
    (s : BinState n c) (hk : deficit n c s ≤ k) :
    expected n c t k s = n := by
  induction k generalizing s with
  | zero =>
    rw [expected]
    have hf : ∀ i, c ≤ (s i).val := by
      intro i
      have hb : c - (s i).val ≤ deficit n c s :=
        Finset.single_le_sum (f := fun j : Fin n => c - (s j).val)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [full_count ht hf]
  | succ k ih =>
    rw [expected]
    split
    next h =>
      have he : ∀ i ∈ available n c s, expected n c t k (advance n c s i) = (n : ℚ) := by
        intro i hi
        apply ih
        have hs := deficit_step hi
        omega
      rw [Finset.sum_congr rfl he]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hn : ((available n c s).card : ℚ) ≠ 0 := by
        exact_mod_cast h.card_ne_zero
      field_simp
    next h =>
      have hf : ∀ i, c ≤ (s i).val := by
        intro i
        by_contra! hlt
        exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [full_count ht hf]

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  classical
  intro m n c q hm hq hqn hc
  have hd : deficit n c (initialState n c) = n*c := by
    simp [deficit, initialState]
  have cert (t : ℕ) (ht : t ≤ c) :
      ∃ k : ℕ, k ≤ n*c ∧
        (q : ℚ) ≤ expected n c t k (initialState n c) ∧
        (∀ j : ℕ, j < k → ¬ ((q : ℚ) ≤ expected n c t j (initialState n c))) ∧
        (k ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c t j (initialState n c)) := by
    have hex : ∃ k : ℕ, (q : ℚ) ≤ expected n c t k (initialState n c) := by
      refine ⟨n*c, ?_⟩
      rw [expected_full ht _ _ hd.le]
      exact_mod_cast hqn
    have hb : (q : ℚ) ≤ expected n c t (n*c) (initialState n c) := by
      rw [expected_full ht _ _ hd.le]
      exact_mod_cast hqn
    refine ⟨Nat.find hex, Nat.find_min' hex hb, Nat.find_spec hex, ?_, ?_⟩
    · intro j hj
      exact Nat.find_min hex hj
    · constructor
      · intro h
        exact ⟨_, h, Nat.find_spec hex⟩
      · rintro ⟨j, hj, h⟩
        exact (Nat.find_min' hex h).trans hj
  obtain ⟨a, ha, hb, hd, he⟩ := cert (c/2) (Nat.div_le_self c 2)
  obtain ⟨b, hf, hg, hh, hi⟩ := cert c le_rfl
  exact ⟨a, b, ha, hb, hd, he, hf, hg, hh, hi⟩
