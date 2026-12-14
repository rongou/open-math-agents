import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H2.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H2.R1.H1.lean

open EuclideanGeometry
open scoped Classical

private lemma lines_bound (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
    (h : ∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    D.card ≤ S.card * S.card := by
  let f := fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]
  have sub : D ⊆ (S ×ˢ S).image f := by
    intro L hL
    obtain ⟨p, hp, q, hq, _, he⟩ := (h L hL).1
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, he⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

private lemma erase_line {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hn : p ∉ L) :
    L ∈ linesWithPointsFor 4 (S.erase p : Set ℝ²) := by
  obtain ⟨⟨u, hu, v, hv, hne, he⟩, hc⟩ := h
  subst L
  have keep : ∀ x ∈ line[ℝ, u, v], x ≠ p := by
    rintro x hx rfl
    exact hn hx
  have hi : (line[ℝ, u, v] : Set ℝ²) ∩ ↑(S.erase p) = (line[ℝ, u, v] : Set ℝ²) ∩ ↑S := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, keep x h.1, h.2⟩⟩
  exact ⟨⟨u, Finset.mem_erase.mpr ⟨keep _ (left_mem_affineSpan_pair ℝ u v), hu⟩,
    v, Finset.mem_erase.mpr ⟨keep _ (right_mem_affineSpan_pair ℝ u v), hv⟩, hne, rfl⟩,
    hi ▸ hc⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro ε hε M
  obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ)^2 + 1) / (ε / 2))
  refine ⟨N+1, ?_⟩
  intro T hT a t b ha hb C dense strips
  let c := ε / 2 * (T.card : ℝ)
  have hTN : (N : ℝ) ≤ T.card := by exact_mod_cast (by omega : N ≤ T.card)
  have hone : (1 : ℝ) ≤ T.card := by exact_mod_cast (by omega : 1 ≤ T.card)
  have hc : (M : ℝ)^2 < c := by
    dsimp [c]
    have := (div_lt_iff₀ (half_pos hε)).mp hN
    nlinarith [mul_nonneg (half_pos hε).le (sub_nonneg.mpr hTN)]
  have cpos : 0 ≤ c := le_trans (sq_nonneg _) hc.le
  let Good := fun (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (∃ p ∈ S, p ∈ L ∧ p 0 < a) ∧
    (∃ p ∈ S, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
    (∃ p ∈ S, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
    (∃ p ∈ S, p ∈ L ∧ b < p 0)
  let rec peel (S : Finset ℝ²) (sub : S ⊆ T) (D : Finset (AffineSubspace ℝ ℝ²))
      (good : ∀ L ∈ D, Good S L)
      (mass : c * T.card + c * S.card ≤ D.card) :
      ∃ U ⊆ T, M ≤ U.card ∧ ∃ E : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ E, Good U L) ∧
        ∀ p ∈ U, ε / 2 * (U.card : ℝ) ≤ (E.filter fun L => p ∈ L).card := by
    by_cases done : ∀ p ∈ S, ε / 2 * (S.card : ℝ) ≤ (D.filter fun L => p ∈ L).card
    · refine ⟨S, sub, ?_, D, good, done⟩
      have bound : (D.card : ℝ) ≤ (S.card : ℝ) * S.card := by
        exact_mod_cast lines_bound S D fun L h => (good L h).1
      by_contra! small
      have hs : (S.card : ℝ) < M := by exact_mod_cast small
      nlinarith [mul_nonneg cpos (sub_nonneg.mpr hone),
        mul_nonneg cpos (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card),
        mul_self_le_mul_self (Nat.cast_nonneg S.card) hs.le]
    · push Not at done
      obtain ⟨p, hp, low⟩ := done
      let E := D.filter fun L => p ∉ L
      have keep : ∀ L ∈ E, Good (S.erase p) L := by
        intro L hL
        obtain ⟨hd, hn⟩ := Finset.mem_filter.mp hL
        obtain ⟨hl,h₁,h₂,h₃,h₄⟩ := good L hd
        refine ⟨erase_line hl hn, ?_, ?_, ?_, ?_⟩
        all_goals first
          | obtain ⟨x,hx,hxl,hh⟩ := h₁; exact ⟨x, Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hxl), hx⟩, hxl, hh⟩
          | obtain ⟨x,hx,hxl,hh⟩ := h₂; exact ⟨x, Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hxl), hx⟩, hxl, hh⟩
          | obtain ⟨x,hx,hxl,hh⟩ := h₃; exact ⟨x, Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hxl), hx⟩, hxl, hh⟩
          | obtain ⟨x,hx,hxl,hh⟩ := h₄; exact ⟨x, Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hxl), hx⟩, hxl, hh⟩
      apply peel (S.erase p) ((Finset.erase_subset _ _).trans sub) E keep
      have part : ((D.filter fun L => p ∈ L).card : ℝ) + E.card = D.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun L => p ∈ L)
      have drop : ((S.erase p).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hp
      have st : (S.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card sub
      have leC : ε / 2 * (S.card : ℝ) ≤ c := mul_le_mul_of_nonneg_left st (half_pos hε).le
      nlinarith [congrArg (fun x : ℝ => c * x) drop]
  termination_by S.card
  decreasing_by exact Finset.card_erase_lt_of_mem hp
  apply peel T (Finset.Subset.refl _) C strips
  dsimp [c]
  nlinarith
