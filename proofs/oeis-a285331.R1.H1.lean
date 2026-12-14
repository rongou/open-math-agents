import OMAReductions.R_oeis_a285331_R1

-- Credit: @Aranduil
open OMA.S_oeis_a285331 OMA.R_oeis_a285331_R1

private theorem left_factors (n : ℕ) :
    (n.bitIndices.map (Nat.nth Nat.Prime)).Perm (A019565 n).primeFactorsList := by
  apply Nat.primeFactorsList_unique rfl
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem left_squarefree (n : ℕ) : Squarefree (A019565 n) := by
  have hp : 0 < A019565 n := by
    apply List.prod_pos
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
  apply (Nat.squarefree_iff_nodup_primeFactorsList hp.ne').mpr
  exact (left_factors n).nodup_iff.mp
    (Nat.bitIndices_nodup.map (Nat.nth_injective Nat.infinite_setOfPred_prime))

private theorem left_injective : Function.Injective A019565 := by
  intro a b hab
  have hperm := (left_factors a).trans ((hab ▸ left_factors b).symm)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, ← Nat.mem_bitIndices, ← Nat.mem_bitIndices]
  have h := hperm.mem_iff (a := Nat.nth Nat.Prime i)
  simpa [List.mem_map, (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff] using h

private theorem left_large {n : ℕ} (hn : 1 < n) : 2 < A019565 n := by
  have h0 : A019565 0 = 1 := by simp [A019565]
  have h1 : A019565 1 = 2 := by simp [A019565, Nat.nth_prime_zero_eq_two]
  have hne0 := (left_squarefree n).ne_zero
  have hne1 : A019565 n ≠ 1 := fun e ↦ (by omega : n ≠ 0) (left_injective (e.trans h0.symm))
  have hne2 : A019565 n ≠ 2 := fun e ↦ (by omega : n ≠ 1) (left_injective (e.trans h1.symm))
  omega

private theorem right_nonsquarefree {n : ℕ} (hn : 1 < n) : ¬ Squarefree (A065642 n) := by
  intro hs
  obtain ⟨hlt, hpf, _⟩ := successor_spec hn
  have hr := Nat.prod_primeFactors_of_squarefree hs
  rw [hpf] at hr
  have hdiv := Nat.prod_primeFactors_dvd n
  rw [hr] at hdiv
  exact hlt.not_ge (Nat.le_of_dvd (by omega) hdiv)

private theorem right_injective {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (he : A065642 a = A065642 b) : a = b := by
  obtain ⟨hia, hfa, hma⟩ := successor_spec ha
  obtain ⟨hib, hfb, hmb⟩ := successor_spec hb
  rw [he] at hfa hia
  have hba := hfb.symm.trans hfa
  rcases lt_trichotomy a b with hab | rfl | hba'
  · have := hma b hab hba
    omega
  · rfl
  · have := hmb a hba' hba.symm
    omega

private theorem tree_bounds (n : ℕ) :
    (0 < n → 1 < A285332 n) ∧ (2 ≤ n → 2 < A285332 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [A285332]
    have hn' : 1 < A285332 (n / 2) := (ih _ (by omega)).1 (by omega)
    have hlarge : 2 < A285332 n := by
      rw [tree_rec (by omega)]
      split
      · exact left_large hn'
      · have := (successor_spec hn').1
        omega
    exact ⟨fun _ ↦ by omega, fun _ ↦ hlarge⟩

private theorem tree_inj : Function.Injective A285332 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m he
    have hz : A285332 0 = 1 := by rw [A285332]
    have ho : A285332 1 = 2 := by rw [A285332]
    by_cases hn : n < 2
    · by_cases hm : m < 2
      · interval_cases n <;> interval_cases m <;> simp_all
      · have bm := (tree_bounds m).2 (by omega)
        interval_cases n <;> simp_all
    by_cases hm : m < 2
    · have bn := (tree_bounds n).2 (by omega)
      interval_cases m <;> simp_all
    have bn := (tree_bounds (n / 2)).1 (by omega)
    have bm := (tree_bounds (m / 2)).1 (by omega)
    rw [tree_rec (n := n) (by omega), tree_rec (n := m) (by omega)] at he
    by_cases pn : n % 2 = 0 <;> by_cases pm : m % 2 = 0 <;> simp only [pn, pm, if_true, if_false] at he
    · have := ih (n / 2) (by omega) (left_injective he)
      omega
    · exact False.elim ((right_nonsquarefree bm) (he ▸ left_squarefree _))
    · exact False.elim ((right_nonsquarefree bn) (he.symm ▸ left_squarefree _))
    · have := ih (n / 2) (by omega) (right_injective bn bm he)
      omega

theorem OMA.solution : OMA.R_oeis_a285331_R1.H1 := by
  refine ⟨fun k ↦ ?_, tree_inj⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [A285332]
  · have := (tree_bounds k).1 hk
    omega
