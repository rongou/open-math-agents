import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2.H1,
-- solved in proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H1.R2.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H1.R2.H1.lean (via LTS Wiki)

/-! Count point-line incidences and encode each line by its two middle points. -/

open EuclideanGeometry
open scoped Classical

private lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter fun p => p ∈ L).card = 4 := by
  have he : (↑(T.filter fun p => p ∈ L) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact h.2

private lemma ordered_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (sep : Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²)) :
    ∃ f : Fin 4 → ℝ², (∀ i, f i ∈ T ∧ f i ∈ L) ∧ StrictMono (fun i => f i 0) := by
  classical
  let S := T.filter fun p => p ∈ L
  let X := S.image fun p => p 0
  have size : X.card = 4 :=
    (Finset.card_image_of_injOn (sep.mono (Finset.filter_subset _ _))).trans (four_card h)
  have liftPoint (i : Fin 4) := Finset.mem_image.mp (X.orderEmbOfFin_mem size i)
  choose f hf he using liftPoint
  refine ⟨f, fun i => Finset.mem_filter.mp (hf i), ?_⟩
  intro i j hij
  change f i 0 < f j 0
  rw [he i, he j]
  exact (X.orderEmbOfFin size).strictMono hij

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H1 := by
  classical
  intro η T _ sep dense
  have finiteLines : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
    apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := finiteLines.toFinset
  have memA {L} : L ∈ A ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := finiteLines.mem_toFinset
  let r := fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L
  have lo (p) (hp : p ∈ T) : η * T.card ≤ ((A.bipartiteAbove r p).card : ℝ) := by
    obtain ⟨B, hb, hs⟩ := dense p hp
    apply hb.trans
    exact_mod_cast Finset.card_le_card (show B ⊆ A.bipartiteAbove r p from
      fun L hL => Finset.mem_filter.mpr ⟨memA.mpr (hs L hL).2, (hs L hL).1⟩)
  have hi (L) (hL : L ∈ A) : ((T.bipartiteBelow r L).card : ℝ) ≤ 4 := by
    exact_mod_cast (four_card (memA.mp hL)).le
  have bound := Finset.card_nsmul_le_card_nsmul r lo hi
  simp only [nsmul_eq_mul] at bound
  choose f hf ho using fun (L : A) => ordered_four (memA.mp L.property) sep
  let e (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² :=
    if h : L ∈ A then (f ⟨L,h⟩ 1, f ⟨L,h⟩ 2) else (0,0)
  have span (L : A) : line[ℝ, f L 1, f L 2] = L.val := by
    have hn : f L 1 ≠ f L 2 := fun he => (ho L (show (1 : Fin 4) < 2 by decide)).ne
      (congrArg (fun p : ℝ² => p 0) he)
    obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := memA.mp L.property
    rw [← hab]
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne
    · exact hab.symm ▸ (hf L 1).2
    · exact hab.symm ▸ (hf L 2).2
    · exact hn
  refine ⟨A, e, by nlinarith, ?_, ?_⟩
  · intro L hL M hM he
    change L ∈ A at hL
    change M ∈ A at hM
    simp only [e, dif_pos hL, dif_pos hM, Prod.mk.injEq] at he
    exact (span ⟨L,hL⟩).symm.trans ((congrArg₂ (fun p q : ℝ² => line[ℝ, p, q]) he.1 he.2).trans (span ⟨M,hM⟩))
  · intro L hL
    let l : A := ⟨L,hL⟩
    simp only [e, dif_pos hL]
    refine ⟨(hf l 1).1, (hf l 2).1, ho l (by decide : (1 : Fin 4) < 2), memA.mp hL, ?_⟩
    intro t ht hu
    have left := ho l (by decide : (0 : Fin 4) < 1)
    have right := ho l (by decide : (2 : Fin 4) < 3)
    constructor
    · apply Finset.one_lt_card.mpr
      exact ⟨f l 0, Finset.mem_filter.mpr ⟨(hf l 0).1, (hf l 0).2, left.trans ht⟩,
        f l 1, Finset.mem_filter.mpr ⟨(hf l 1).1, (hf l 1).2, ht⟩,
        fun he => left.ne (congrArg (fun p : ℝ² => p 0) he)⟩
    · apply Finset.one_lt_card.mpr
      exact ⟨f l 2, Finset.mem_filter.mpr ⟨(hf l 2).1, (hf l 2).2, hu⟩,
        f l 3, Finset.mem_filter.mpr ⟨(hf l 3).1, (hf l 3).2, hu.trans right⟩,
        fun he => right.ne (congrArg (fun p : ℝ² => p 0) he)⟩
