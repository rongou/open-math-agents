import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R3.H2.R1
-- Credit: @josusanmartin
-- Each four point line contains 12 ordered pairs of distinct points of S and two distinct lines share no such pair, so 12 |D| is at most the number of ordered pairs of distinct points.

open EuclideanGeometry

-- The helpers oma_mem_lines, oma_line_eq and oma_pairs are copied from bank26 (LINES).
lemma oma_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧ ((L : Set ℝ²) ∩ S).ncard = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩ := h
  exact ⟨⟨a, ha, b, hb, hab, hL⟩, h4⟩

lemma oma_line_eq {L : AffineSubspace ℝ ℝ²} {a b p x : ℝ²} (hab : a ≠ b)
    (hL : affineSpan ℝ {a, b} = L) (hp : p ∈ L) (hx : x ∈ L) (hpx : p ≠ x) :
    L = affineSpan ℝ {p, x} := by
  subst hL
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair hp hx
  have h1 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hpx
  have h2 := hcol.affineSpan_eq_of_ne (by simp) (by simp) hab
  exact h2.trans h1.symm

lemma oma_pairs (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : 12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²),
      ∀ L, T L = (S.filter (fun x => x ∈ L)).offDiag := ⟨_, fun _ => rfl⟩
  have hcard : ∀ L ∈ A, (T L).card = 12 := by
    intro L hL
    have h4 := (oma_mem_lines (hA L hL)).2
    have hset : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [and_comm]
    have h4' : (S.filter (fun x => x ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact h4
    rw [hT, Finset.offDiag_card, h4']
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hT, Finset.mem_offDiag] at hx hx'
    obtain ⟨h1, h2, hxy⟩ := hx
    obtain ⟨h1', h2', _⟩ := hx'
    obtain ⟨a, _, b, _, hab, hLe⟩ := (oma_mem_lines (hA L hL)).1
    obtain ⟨a', _, b', _, hab', hLe'⟩ := (oma_mem_lines (hA L' hL')).1
    exact hne ((oma_line_eq hab hLe (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hxy).trans
      (oma_line_eq hab' hLe' (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2 hxy).symm)
  have hsub : A.biUnion T ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, hxT⟩ := Finset.mem_biUnion.mp hx
    rw [hT, Finset.mem_offDiag] at hxT
    obtain ⟨h1, h2, hxy⟩ := hxT
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hxy⟩
  have hcb : (A.biUnion T).card = ∑ L ∈ A, (T L).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsum : ∑ L ∈ A, (T L).card = 12 * A.card := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    ring
  have hle := Finset.card_le_card hsub
  rw [hcb, hsum, Finset.offDiag_card] at hle
  rw [Nat.mul_sub_one]
  exact hle

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro S D hD
  exact oma_pairs S D hD
