import OMAStatements.S_mo_338095

open OMA.S_mo_338095

private lemma mem_stabChain {G X : Type} [Group G] [MulAction G X] {n : ℕ} (b : Fin n → X)
    (k : ℕ) (g : G) :
    g ∈ stabChain G b k ↔ ∀ i : Fin n, i.val < k → g • b i = b i := by
  induction k with
  | zero =>
    simp [stabChain]
  | succ k ih =>
    unfold stabChain
    split_ifs with h
    · simp only [Subgroup.mem_inf, ih, MulAction.mem_stabilizer_iff]
      constructor
      · intro ⟨h1, h2⟩ i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact h1 i hlt
        · have : i = ⟨k, h⟩ := Fin.ext heq
          rw [this]
          exact h2
      · intro hall
        exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall ⟨k, h⟩ (Nat.lt_succ_self k)⟩
    · rw [ih]
      constructor
      · intro h1 i _
        exact h1 i (lt_of_lt_of_le i.isLt (not_lt.mp h))
      · intro h1 i hi
        exact h1 i (Nat.lt_succ_of_lt hi)

private lemma stabChain_antitone_step {G X : Type} [Group G] [MulAction G X] {n : ℕ}
    (b : Fin n → X) (k : ℕ) :
    stabChain G b (k + 1) ≤ stabChain G b k := by
  change (if h : k < n then stabChain G b k ⊓ MulAction.stabilizer G (b ⟨k, h⟩)
    else stabChain G b k) ≤ stabChain G b k
  split_ifs
  · exact inf_le_left
  · exact le_rfl

private lemma prod_relIndex_eq_index {G X : Type} [Group G] [MulAction G X] {n : ℕ}
    (b : Fin n → X) (k : ℕ) :
    ∏ j ∈ Finset.range k, (stabChain G b (j + 1)).relIndex (stabChain G b j) =
      (stabChain G b k).index := by
  induction k with
  | zero =>
    simp [stabChain]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, mul_comm, Subgroup.relIndex_mul_index (stabChain_antitone_step b k)]

theorem OMA.solution : type_of% @OMA.S_mo_338095.main := by
  intro G X _ _ n b hbase
  constructor
  · intro g h hgh
    have hmem : h⁻¹ * g ∈ stabChain G b n := by
      rw [mem_stabChain]
      intro i _
      rw [mul_smul, hgh i, inv_smul_smul]
    rw [hbase, Subgroup.mem_bot] at hmem
    exact (inv_mul_eq_one.mp hmem).symm
  · rw [← Subgroup.index_bot (G := G), ← hbase, ← prod_relIndex_eq_index b n,
      Fin.prod_univ_eq_prod_range (fun j => (stabChain G b (j + 1)).relIndex (stabChain G b j)) n]
