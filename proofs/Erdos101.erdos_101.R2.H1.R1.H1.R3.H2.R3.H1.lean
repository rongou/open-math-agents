import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3

/-!
# Linear bound for four-point lines through an anchor set
-/

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3
-- Credit: @stoyanov-x
-- H1 := ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →     (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

open EuclideanGeometry
open scoped Classical

lemma witness_exists {T B : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (L : ↥(L4.filter (fun L => ∃ b ∈ B, b ∈ L))) :
    ∃ z : ℝ² × ℝ²,
      z.1 ∈ B ∧ z.2 ∈ T ∧ z.1 ≠ z.2 ∧ line[ℝ, z.1, z.2] = L.1 := by
    have hLmem : L.1 ∈ L4 := (Finset.mem_filter.mp L.2).1
    obtain ⟨b, hbB, hbL⟩ := (Finset.mem_filter.mp L.2).2
    have hdet : ∃ p ∈ (T : Set ℝ²), ∃ q ∈ (T : Set ℝ²),
        p ≠ q ∧ line[ℝ, p, q] = L.1 := by
      simpa [EuclideanGeometry.linesWithPointsFor] using (hL4 L.1 hLmem).1
    obtain ⟨p, hpT, q, hqT, hpq, hlinepq⟩ := hdet
    by_cases hpb : p = b
    · refine ⟨(b, q), hbB, hqT, ?_, ?_⟩
      · intro hbq
        exact hpq (hpb.trans hbq)
      · simpa [hpb] using hlinepq
    · refine ⟨(b, p), hbB, hpT, (Ne.symm hpb), ?_⟩
      have hbOn : b ∈ line[ℝ, p, q] := by
        rw [hlinepq]
        exact hbL
      have hpOn : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
      have heq : line[ℝ, b, p] = line[ℝ, p, q] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hbOn hpOn (Ne.symm hpb)
      exact heq.trans hlinepq

noncomputable def witness {T B : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (L : ↥(L4.filter (fun L => ∃ b ∈ B, b ∈ L))) : ℝ² × ℝ² :=
  Classical.choose (witness_exists hL4 L)

lemma witness_spec {T B : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (L : ↥(L4.filter (fun L => ∃ b ∈ B, b ∈ L))) :
    (witness hL4 L).1 ∈ B ∧ (witness hL4 L).2 ∈ T ∧
      (witness hL4 L).1 ≠ (witness hL4 L).2 ∧
      line[ℝ, (witness hL4 L).1, (witness hL4 L).2] = L.1 :=
  Classical.choose_spec (witness_exists hL4 L)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H1 := by
  intro T B L4 hL4
  let L4B := L4.filter (fun L => ∃ b ∈ B, b ∈ L)
  let z : ↥L4B → ℝ² × ℝ² := witness hL4
  have hz : ∀ L : ↥L4B,
      (z L).1 ∈ B ∧ (z L).2 ∈ T ∧ (z L).1 ≠ (z L).2 ∧
        line[ℝ, (z L).1, (z L).2] = L.1 := by
    intro L
    simpa [z] using witness_spec hL4 L
  let f : ↥L4B → ↥B × ↥T := fun L =>
    (⟨(z L).1, (hz L).1⟩, ⟨(z L).2, (hz L).2.1⟩)
  have hf : Function.Injective f := by
    intro L K hLK
    apply Subtype.ext
    have hbEq : (z L).1 = (z K).1 :=
      congrArg (fun w : ↥B × ↥T => w.1.1) hLK
    have hpEq : (z L).2 = (z K).2 :=
      congrArg (fun w : ↥B × ↥T => w.2.1) hLK
    have h1 := (hz L).2.2.2
    have h2 := (hz K).2.2.2
    rw [hbEq, hpEq] at h1
    exact h1.symm.trans h2
  have hcard := Fintype.card_le_of_injective f hf
  simpa [L4B, Fintype.card_coe, Fintype.card_prod] using hcard
