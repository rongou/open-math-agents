import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1
open Finset

/-!
# Direct proof of Erdos101.erdos_101.R3.H2.R7.H2.R1.H1

Given `T, B` with `B ⊆ T`, `B.card ^ 2 ≤ 3 * T.card`, `NonCollinearFor 5 T`,
and `T.card ^ 2 ≤ s * (linesWithPointsFor 4 T).ncard`:
1. Every point `a ∈ B` lies on at most `T.card` four-point lines of `T` (in fact
   at most `(T.card - 1) / 3`), so at most `B.card * T.card` four-point lines of `T`
   intersect `B`.
2. For `N = 12 * s ^ 2 + 1`, `B.card * T.card < T.card ^ 2 / (2 * s)`, leaving a
   family `A0` of at least `T.card ^ 2 / (2 * s)` four-point lines of `U = T \ B`.
3. Minimum-cardinality feasible pruning over `U' ∈ U.powerset` with feasibility
   `T.card ^ 2 ≤ (2 * s) * A'(U').card + (U.card - U'.card) * (T.card / 2)`
   (scaled by `4 * s` in pure `ℕ`: `2 * T.card ^ 2 ≤ (4 * s) * A'(U').card + (U.card - U'.card) * T.card`)
   retains `(4 * s) * A'.card ≥ T.card ^ 2` while guaranteeing every `p ∈ U'` lies
   on at least `T.card / (4 * s)` lines of `A'`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R3H2R7H2R1H1Proof

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := hfilt ▸ four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp htwo
  obtain ⟨hpU, hpL⟩ := mem_filter.mp hp
  obtain ⟨hqU, hqL⟩ := mem_filter.mp hq
  refine ⟨⟨p, hpU, q, hqU, hpq, line_through hL hpL hqL hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

private lemma pencil_card_le {T : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (a : ℝ²) :
    (L4.filter (fun L => a ∈ L)).card ≤ T.card := by
  let P := L4.filter (fun L => a ∈ L)
  have hpick : ∀ L ∈ P, ∃ q ∈ T, q ∈ L ∧ q ≠ a := by
    intro L hL
    have h4 : (T.filter (fun q => q ∈ L)).card = 4 :=
      four_points (hL4 L (mem_filter.mp hL).1)
    have hgt1 : 1 < (T.filter (fun q => q ∈ L)).card := by omega
    obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.mp hgt1
    by_cases h1 : q1 = a
    · exact ⟨q2, (mem_filter.mp hq2).1, (mem_filter.mp hq2).2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨q1, (mem_filter.mp hq1).1, (mem_filter.mp hq1).2, h1⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if hL : L ∈ P then Classical.choose (hpick L hL) else 0
  have hf_sub : P.image f ⊆ T := by
    intro q hq
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hq
    simpa [f, dif_pos hL] using (Classical.choose_spec (hpick L hL)).1
  have hf_inj : Set.InjOn f (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 := Classical.choose_spec (hpick L1 hL1)
    have h2 := Classical.choose_spec (hpick L2 hL2)
    have hf1 : f L1 = Classical.choose (hpick L1 hL1) := dif_pos hL1
    have hf2 : f L2 = Classical.choose (hpick L2 hL2) := dif_pos hL2
    let q := f L1
    have hqL1 : q ∈ L1 := by simpa [q, hf1] using h1.2.1
    have hqL2 : q ∈ L2 := by
      have : q = Classical.choose (hpick L2 hL2) := heq.trans hf2
      rw [this]; exact h2.2.1
    have hqa : q ≠ a := by simpa [q, hf1] using h1.2.2
    have haL1 : a ∈ L1 := (mem_filter.mp hL1).2
    have haL2 : a ∈ L2 := (mem_filter.mp hL2).2
    have e1 := line_through (hL4 L1 (mem_filter.mp hL1).1) hqL1 haL1 hqa
    have e2 := line_through (hL4 L2 (mem_filter.mp hL2).1) hqL2 haL2 hqa
    exact e1.symm.trans e2
  rw [← card_image_of_injOn hf_inj]
  exact card_le_card hf_sub

end Erdos101R3H2R7H2R1H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H1 := by
  intro s hs
  refine ⟨12 * s ^ 2 + 1, ?_⟩
  intro T B hN _hnc hBT hBsq hL4ge
  let hfin := Erdos101R3H2R7H2R1H1Proof.four_lines_finite T
  let L4 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hL4mem : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset hfin).mp hL
  have hL4card : L4.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
  let hitB : Finset (AffineSubspace ℝ ℝ²) := L4.filter (fun L => ∃ a ∈ B, a ∈ L)
  have hhitB_le : hitB.card ≤ B.card * T.card := by
    have hsub : hitB ⊆ B.biUnion (fun a => L4.filter (fun L => a ∈ L)) := by
      intro L hL
      obtain ⟨hLL4, a, haB, haL⟩ := mem_filter.mp hL
      exact mem_biUnion.mpr ⟨a, haB, mem_filter.mpr ⟨hLL4, haL⟩⟩
    calc
      hitB.card ≤ (B.biUnion (fun a => L4.filter (fun L => a ∈ L))).card := card_le_card hsub
      _ ≤ ∑ a ∈ B, (L4.filter (fun L => a ∈ L)).card := card_biUnion_le
      _ ≤ ∑ _a ∈ B, T.card := sum_le_sum fun a _ =>
        Erdos101R3H2R7H2R1H1Proof.pencil_card_le hL4mem a
      _ = B.card * T.card := by simp
  let U : Finset ℝ² := T \ B
  let A0 : Finset (AffineSubspace ℝ ℝ²) := L4 \ hitB
  have hA0_card : L4.card ≤ A0.card + hitB.card := by
    have hsub : L4 ⊆ A0 ∪ hitB := by
      intro L hL
      by_cases hh : L ∈ hitB
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hL, hh⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have h2sB : 2 * s * B.card ≤ T.card := by
    have hsq : (2 * s * B.card) ^ 2 ≤ T.card ^ 2 := by nlinarith
    nlinarith
  have hA0_ge : T.card ^ 2 ≤ (2 * s) * A0.card := by
    have h1 : T.card ^ 2 ≤ s * L4.card := hL4card ▸ hL4ge
    have h2 : s * L4.card ≤ s * A0.card + s * (B.card * T.card) := by nlinarith
    nlinarith
  have hA0_lines : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    intro L hL
    obtain ⟨hLL4, hnot⟩ := mem_sdiff.mp hL
    refine Erdos101R3H2R7H2R1H1Proof.line_mem_four_of_subset sdiff_subset (hL4mem L hLL4) ?_
    intro p hp
    obtain ⟨hpT, hpL⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨hpT, fun hpB => hnot (mem_filter.mpr ⟨hLL4, p, hpB, hpL⟩)⟩
  let restr : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun W =>
    A0.filter (fun L => U.filter (fun p => p ∈ L) ⊆ W)
  let feas : Finset ℝ² → Prop := fun W =>
    2 * T.card ^ 2 ≤ (4 * s) * (restr W).card + (U.card - W.card) * T.card
  let dom : Finset (Finset ℝ²) := U.powerset.filter feas
  have hinit : U ∈ dom := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ?_⟩
    have hreq : restr U = A0 := by
      ext L
      simp only [restr, mem_filter, and_iff_left_iff_imp]
      intro _; exact filter_subset _ U
    dsimp [feas]
    rw [hreq, Nat.sub_self, zero_mul, add_zero]
    linarith
  obtain ⟨U', hU'dom, hU'min⟩ := exists_min_image dom card ⟨U, hinit⟩
  obtain ⟨hU'pow, hU'feas⟩ := mem_filter.mp hU'dom
  have hU'sub : U' ⊆ U := mem_powerset.mp hU'pow
  let A' : Finset (AffineSubspace ℝ ℝ²) := restr U'
  have hA'lines : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) := by
    intro L hL
    obtain ⟨hLA0, hsub⟩ := mem_filter.mp hL
    exact Erdos101R3H2R7H2R1H1Proof.line_mem_four_of_subset hU'sub (hA0_lines L hLA0) hsub
  have hUleT : U.card ≤ T.card := card_le_card sdiff_subset
  have hA'card : T.card ^ 2 ≤ (4 * s) * A'.card := by
    have h1 : 2 * T.card ^ 2 ≤ (4 * s) * A'.card + (U.card - U'.card) * T.card := hU'feas
    have h2 : (U.card - U'.card) * T.card ≤ T.card ^ 2 := by
      have : U.card - U'.card ≤ T.card := by omega
      nlinarith
    omega
  refine ⟨U', hU'sub, A', hA'lines, hA'card, ?_⟩
  intro p hpU'
  by_contra hlt
  push Not at hlt
  let W := U'.erase p
  have hWcard : W.card + 1 = U'.card := card_erase_add_one hpU'
  have hWsub : W ⊆ U := (erase_subset _ _).trans hU'sub
  have hpart : A' ⊆ restr W ∪ A'.filter (fun L => p ∈ L) := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact mem_union_right _ (mem_filter.mpr ⟨hL, hpL⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hL).1, ?_⟩)
      intro q hq
      have hqU' : q ∈ U' := (mem_filter.mp hL).2 hq
      have hqp : q ≠ p := fun h => hpL (h ▸ (mem_filter.mp hq).2)
      exact mem_erase.mpr ⟨hqp, hqU'⟩
  have hcard_le : A'.card ≤ (restr W).card + (A'.filter (fun L => p ∈ L)).card :=
    (card_le_card hpart).trans (card_union_le _ _)
  have hU'leU : U'.card ≤ U.card := card_le_card hU'sub
  have hdef_inc : U.card - W.card = (U.card - U'.card) + 1 := by omega
  have hfeasW : feas W := by
    have h1 : 2 * T.card ^ 2 ≤ (4 * s) * A'.card + (U.card - U'.card) * T.card := hU'feas
    change 2 * T.card ^ 2 ≤ (4 * s) * (restr W).card + (U.card - W.card) * T.card
    rw [hdef_inc]
    nlinarith
  have hWdom : W ∈ dom := mem_filter.mpr ⟨mem_powerset.mpr hWsub, hfeasW⟩
  have hmin := hU'min W hWdom
  omega
