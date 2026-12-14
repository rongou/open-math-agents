import OMAReductions.R_wp_rota_s_basis_conjecture_R1

-- Credit: @bigdegenenergy
-- Rota's basis conjecture for matroids of rank at most 2 (step H1 of the reduction R1).
-- Rank 2 uses only plain basis exchange, applied four times, and a propositional case analysis.

lemma rota_range2 (f : Fin 2 → ℕ) : Set.range f = {f 0, f 1} := by
  ext x
  simp [Fin.exists_fin_two, eq_comm]

lemma rota_exch {M : Matroid ℕ} {a b c d : ℕ} (h1 : M.IsBase {a, b}) (h2 : M.IsBase {c, d})
    (ha : a ∉ ({c, d} : Set ℕ)) (hab : a ≠ b) : M.IsBase {c, b} ∨ M.IsBase {d, b} := by
  obtain ⟨y, hy, hb⟩ := h1.exchange h2 ⟨by simp, ha⟩
  have hs : ({a, b} : Set ℕ) \ {a} = {b} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, fun h' => hab (h'.symm.trans h)⟩
  rw [hs] at hb
  have hy' : y = c ∨ y = d := by
    have := hy.1
    simpa using this
  rcases hy' with rfl | rfl
  · exact Or.inl (by simpa using hb)
  · exact Or.inr (by simpa using hb)

theorem OMA.solution : OMA.R_wp_rota_s_basis_conjecture_R1.H1 := by
  unfold OMA.R_wp_rota_s_basis_conjecture_R1.H1
  intro M n hn hr B hB hD
  interval_cases n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  · have h1 : (B 0).encard = 1 := by
      rw [(hB 0).encard_eq_eRank, hr]
      rfl
    obtain ⟨a, ha⟩ := Set.encard_eq_one.1 h1
    refine ⟨fun _ _ => a, ?_, ?_⟩
    · intro i
      fin_cases i
      simp [ha]
    · intro j
      have := hB 0
      rw [ha] at this
      simpa using this
  · have e0 : (B 0).encard = 2 := by
      rw [(hB 0).encard_eq_eRank, hr]
      rfl
    have e1 : (B 1).encard = 2 := by
      rw [(hB 1).encard_eq_eRank, hr]
      rfl
    obtain ⟨a, b, hab, h0⟩ := Set.encard_eq_two.1 e0
    obtain ⟨c, d, hcd, h1⟩ := Set.encard_eq_two.1 e1
    have hdis := hD (show (0 : Fin 2) ≠ 1 by decide)
    have hb0 := hB 0
    have hb1 := hB 1
    simp only [Function.onFun] at hdis
    rw [h0, h1] at hdis
    rw [h0] at hb0
    rw [h1] at hb1
    have hac : a ≠ c := fun h => Set.disjoint_left.1 hdis
      (show a ∈ ({a, b} : Set ℕ) by simp) (show a ∈ ({c, d} : Set ℕ) by simp [h])
    have had : a ≠ d := fun h => Set.disjoint_left.1 hdis
      (show a ∈ ({a, b} : Set ℕ) by simp) (show a ∈ ({c, d} : Set ℕ) by simp [h])
    have hbc : b ≠ c := fun h => Set.disjoint_left.1 hdis
      (show b ∈ ({a, b} : Set ℕ) by simp) (show b ∈ ({c, d} : Set ℕ) by simp [h])
    have hbd : b ≠ d := fun h => Set.disjoint_left.1 hdis
      (show b ∈ ({a, b} : Set ℕ) by simp) (show b ∈ ({c, d} : Set ℕ) by simp [h])
    have f1 := rota_exch (a := a) (b := b) (c := c) (d := d) hb0 hb1
      (by simp [hac, had]) hab
    have f2 := rota_exch (a := b) (b := a) (c := c) (d := d)
      (by rwa [Set.pair_comm]) hb1 (by simp [hbc, hbd]) hab.symm
    have f3 := rota_exch (a := c) (b := d) (c := a) (d := b) hb1 hb0
      (by simp [hac.symm, hbc.symm]) hcd
    have f4 := rota_exch (a := d) (b := c) (c := a) (d := b)
      (by rwa [Set.pair_comm]) hb0 (by simp [had.symm, hbd.symm]) hcd.symm
    rw [Set.pair_comm c b, Set.pair_comm d b] at f1
    rw [Set.pair_comm c a, Set.pair_comm d a] at f2
    have key : (M.IsBase {a, d} ∧ M.IsBase {b, c}) ∨ (M.IsBase {a, c} ∧ M.IsBase {b, d}) := by
      tauto
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine ⟨![![a, b], ![d, c]], ?_, ?_⟩
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [rota_range2, h0]
          simp
        · rw [rota_range2, h1]
          simp [Set.pair_comm]
      · intro j
        fin_cases j
        · rw [rota_range2]
          simpa using k1
        · rw [rota_range2]
          simpa using k2
    · refine ⟨![![a, b], ![c, d]], ?_, ?_⟩
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · rw [rota_range2, h0]
          simp
        · rw [rota_range2, h1]
          simp
      · intro j
        fin_cases j
        · rw [rota_range2]
          simpa using k1
        · rw [rota_range2]
          simpa using k2
