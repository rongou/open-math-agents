import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3_H1_R2
import Mathlib

/-! A minimum-degree core for the family of four-point lines. -/
namespace FourPointCore

open EuclideanGeometry Finset
open scoped Classical

-- The geometric counting lemmas follow the anchor deletion reduction.
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt_eq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hfilt_eq]
    exact four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp htwo
  have hpU := Finset.mem_filter.mp hp
  have hqU := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpU.1, q, hqU.1, hpq, line_through hL hpU.2 hqU.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

noncomputable def lines (S : Finset ℝ²) := (four_lines_finite S).toFinset

noncomputable def neighbors (S : Finset ℝ²) (p : ℝ²) :=
  S.filter (fun q => q ≠ p ∧ line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²))

lemma degree {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) :
    (neighbors S p).card = 3 * ((lines S).filter (fun L => p ∈ L)).card := by
  let A := lines S
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ h => (four_lines_finite S).mem_toFinset.mp h
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have heq : neighbors S p = pencil.biUnion others := by
    ext q
    constructor
    · intro h
      obtain ⟨hq, hne, hL⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨line[ℝ,q,p], mem_filter.mpr
        ⟨(four_lines_finite S).mem_toFinset.mpr hL, right_mem_affineSpan_pair ..⟩,
        mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ..⟩⟩⟩
    · intro h
      obtain ⟨L, hL, hq⟩ := mem_biUnion.mp h
      obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      obtain ⟨hqS, hqL⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqS, hne, (line_through (hA L hLA) hqL hpL hne) ▸ hA L hLA⟩
  rw [heq, card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]

lemma total (S : Finset ℝ²) :
    ∑ p ∈ S, ((neighbors S p).card : ℝ) = 12 * (lines S).card := by
  have h : ∑ p ∈ S, ((lines S).filter (fun L => p ∈ L)).card = 4 * (lines S).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ L ∈ lines S, 4 := by
        apply sum_congr rfl
        intro L hL
        simpa only [card_filter] using four_points ((four_lines_finite S).mem_toFinset.mp hL)
      _ = _ := by simp [mul_comm]
  have hn : ∑ p ∈ S, (neighbors S p).card = 12 * (lines S).card := by
    rw [sum_congr rfl (fun p hp => degree hp), ← mul_sum, h]
    ring
  exact_mod_cast hn

lemma deletion {S : Finset ℝ²} {p : ℝ²} :
    (lines S).card ≤ (lines (S.erase p)).card + ((lines S).filter (fun L => p ∈ L)).card := by
  have hs : (lines S).filter (fun L => p ∉ L) ⊆ lines (S.erase p) := by
    intro L h
    obtain ⟨hL, hpL⟩ := mem_filter.mp h
    apply (four_lines_finite _).mem_toFinset.mpr
    apply line_mem_four_of_subset (erase_subset _ _) ((four_lines_finite S).mem_toFinset.mp hL)
    intro q hq
    obtain ⟨hqS, hqL⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun e => hpL (e ▸ hqL), hqS⟩
  have h := card_le_card hs
  have := card_filter_add_card_filter_not (s := lines S) (fun L => p ∈ L)
  omega

end FourPointCore

open FourPointCore EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2.H2 := by
  intro t e ht he M
  let d := t * e / 8
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨⌈(M : ℝ) / d⌉₊ + 1, ?_⟩
  intro S hN hcap hdense
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hM : (M : ℝ) ≤ d * S.card := by
    have h : (M : ℝ) / d ≤ S.card := (Nat.le_ceil _).trans (by exact_mod_cast
      (by omega : ⌈(M : ℝ) / d⌉₊ ≤ S.card))
    linarith [(div_le_iff₀ hd).mp h]
  let B := S.filter (fun p => t * (S.card : ℝ) ≤ (neighbors S p).card)
  change e * S.card ≤ (B.card : ℝ) at hdense
  have htotal : t * S.card * (e * S.card) ≤ 12 * (lines S).card := calc
    _ ≤ t * S.card * B.card := mul_le_mul_of_nonneg_left hdense (by positivity)
    _ = ∑ _p ∈ B, t * S.card := by simp [mul_comm]
    _ ≤ ∑ p ∈ B, ((neighbors S p).card : ℝ) := sum_le_sum fun p hp => (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ S, ((neighbors S p).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := total S
  let f := fun U : Finset ℝ² => 3 * ((lines U).card : ℝ) - d * S.card * U.card
  obtain ⟨T, hT, hmax⟩ := exists_max_image S.powerset f ⟨S, mem_powerset.mpr Subset.rfl⟩
  have hTS := mem_powerset.mp hT
  have hpos : 0 < f T := by
    apply lt_of_lt_of_le _ (hmax S (mem_powerset.mpr Subset.rfl))
    dsimp [f,d]
    nlinarith [mul_pos (mul_pos ht he) (mul_pos hn hn)]
  have hmin : ∀ p ∈ T, d * S.card ≤ (neighbors T p).card := by
    intro p hp
    have hm := hmax (T.erase p) (mem_powerset.mpr ((erase_subset _ _).trans hTS))
    have hc : ((T.erase p).card : ℝ) + 1 = T.card := by
      exact_mod_cast card_erase_add_one hp
    have hl : ((lines T).card : ℝ) ≤ (lines (T.erase p)).card +
        (((lines T).filter (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast deletion
    dsimp [f] at hm
    rw [degree hp, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [congrArg (fun x : ℝ => d * S.card * x) hc]
  have hne : T.Nonempty := by
    by_contra! hempty
    subst T
    have hz : lines (∅ : Finset ℝ²) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L h
      have h4 := four_points ((four_lines_finite _).mem_toFinset.mp h)
      simp at h4
    simp [f,hz] at hpos
  obtain ⟨p,hp⟩ := hne
  have hsize : (M : ℝ) ≤ T.card := (hM.trans (hmin p hp)).trans
    (by exact_mod_cast card_le_card (filter_subset _ T))
  exact ⟨T,hTS,by exact_mod_cast hsize, NonCollinearFor.subset hTS hcap,
    fun q hq => (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hTS) hd.le).trans
      (hmin q hq)⟩
