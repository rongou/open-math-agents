import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3_H1_R1_H1_R2

-- Step Erdos101.erdos_101.R21.H2.R3.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R21.H2.R3.H1.R1.H1.R2
-- H1 := pruning points of small degree leaves a large induced configuration.
-- Proof: lines with exactly four points of T and avoiding a stay four-point lines of T minus a, so
-- deleting a point a costs at most deg(a) lines. Prune by strong induction while some point has
-- degree below c |T| (c = u d / 8): at most c |S|^2 lines are lost. Double counting gives
-- 4 * lines(S) = sum of degrees >= u d |S|^2, so at least c |S|^2 lines survive, and a set T has at
-- most |T|^2 <= |T| |S| determined lines, hence |T| >= c |S|.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF

lemma fin4 (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply ((T ×ˢ T).finite_toSet.image (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2])).subset
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
  exact ⟨(p, q), by simp [Finset.mem_coe.1 hp, Finset.mem_coe.1 hq], rfl⟩

lemma card_le (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card * T.card := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      (((T ×ˢ T).image (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) : Finset _) : Set _) := by
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
    rw [Finset.coe_image]
    exact ⟨(p, q), by simp [Finset.mem_coe.1 hp, Finset.mem_coe.1 hq], rfl⟩
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

lemma lines_mono {U V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hVU : V ⊆ U)
    (h : ∀ p ∈ U, p ∈ L → p ∈ V) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hpqL⟩, hcard⟩ := hL
  have hpL : p ∈ L := by rw [← hpqL]; exact left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := by rw [← hpqL]; exact right_mem_affineSpan_pair ℝ p q
  have heq : (L : Set ℝ²) ∩ (V : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hxV⟩; exact ⟨hx, hVU hxV⟩
    · rintro ⟨hx, hxU⟩; exact ⟨hx, h x hxU hx⟩
  refine ⟨⟨p, ?_, q, ?_, hpq, hpqL⟩, ?_⟩
  · exact Finset.mem_coe.2 (h p (Finset.mem_coe.1 hp) hpL)
  · exact Finset.mem_coe.2 (h q (Finset.mem_coe.1 hq) hqL)
  · rw [heq]; exact hcard

lemma erase_le (T : Finset ℝ²) (a : ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard +
        (linesWithPointsFor 4 ((T.erase a : Finset ℝ²) : Set ℝ²)).ncard := by
  refine (Set.ncard_le_ncard ?_
    (((fin4 T).subset (Set.sep_subset _ _)).union (fin4 _))).trans (Set.ncard_union_le _ _)
  intro L hL
  by_cases ha : a ∈ L
  · exact Or.inl ⟨hL, ha⟩
  · right
    refine lines_mono hL (Finset.erase_subset _ _) ?_
    intro p hp hpL
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact ha hpL, hp⟩

lemma sum_deg (S : Finset ℝ²) :
    ∑ a ∈ S, {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard =
      4 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  set F := (fin4 S).toFinset with hF
  have h1 : ∀ a, {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard =
      (F.filter (fun L => a ∈ L)).card := by
    intro a
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [F]
  have h2 : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    simp [F]
  have h3 : ∀ L ∈ F, (S.filter (fun a => a ∈ L)).card = 4 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).1 hL
    rw [← hL'.2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [h1, h2]
  calc ∑ a ∈ S, (F.filter (fun L => a ∈ L)).card
        = ∑ a ∈ S, ∑ L ∈ F, if a ∈ L then 1 else 0 :=
          Finset.sum_congr rfl (fun a _ => Finset.card_filter _ _)
    _ = ∑ L ∈ F, ∑ a ∈ S, if a ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ F, (S.filter (fun a => a ∈ L)).card :=
          Finset.sum_congr rfl (fun L _ => (Finset.card_filter _ _).symm)
    _ = ∑ L ∈ F, 4 := Finset.sum_congr rfl h3
    _ = 4 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma prune (S : Finset ℝ²) (c : ℝ) (hc : 0 ≤ c) :
    ∀ (k : ℕ) (T : Finset ℝ²), T.card = k → T ⊆ S → ∃ T' ⊆ T,
      ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
        (linesWithPointsFor 4 (T' : Set ℝ²)).ncard + c * S.card * ((T.card : ℝ) - T'.card) ∧
      ∀ a ∈ T', c * T'.card ≤
        ({L ∈ linesWithPointsFor 4 (T' : Set ℝ²) | a ∈ L}.ncard : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hTS
    by_cases hall : ∀ a ∈ T, c * T.card ≤
        ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard : ℝ)
    · exact ⟨T, subset_rfl, by simp, hall⟩
    · push_neg at hall
      obtain ⟨a, ha, hlow⟩ := hall
      have hcard : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
      obtain ⟨T', hT', hineq, hdeg⟩ := ih (T.erase a).card (by omega) (T.erase a) rfl
        ((Finset.erase_subset _ _).trans hTS)
      refine ⟨T', hT'.trans (Finset.erase_subset _ _), ?_, hdeg⟩
      have he : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
          ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard : ℝ) +
            (linesWithPointsFor 4 ((T.erase a : Finset ℝ²) : Set ℝ²)).ncard := by
        exact_mod_cast erase_le T a
      have hTS' : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
      have hcard' : ((T.erase a).card : ℝ) = T.card - 1 := by
        rw [← hcard]; push_cast; ring
      have hm : c * T.card ≤ c * S.card := mul_le_mul_of_nonneg_left hTS' hc
      have hx : c * S.card * (((T.erase a).card : ℝ) - T'.card) =
          c * S.card * ((T.card : ℝ) - T'.card) - c * S.card := by
        rw [hcard']; ring
      linarith

end OMA.E101EF

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1_H1_R2.H1 := by
  intro S u d hu hd hcap hrich
  set c := u * d / 8 with hcdef
  have hc : 0 ≤ c := by positivity
  obtain ⟨T, hTS, hineq, hdeg⟩ := OMA.E101EF.prune S c hc S.card S rfl subset_rfl
  refine ⟨T, hTS, NonCollinearFor.subset (Finset.coe_subset.2 hTS) hcap, ?_, hdeg⟩
  have hsum := OMA.E101EF.sum_deg S
  have hsumR : ∑ a ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) =
      4 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    exact_mod_cast hsum
  have hR : ((S.filter (fun a => u * (S.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ) * (u * S.card) ≤
      ∑ a ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc _ ≤ ∑ a ∈ S.filter (fun a => u * (S.card : ℝ) ≤
          {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard),
            ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) :=
          Finset.sum_le_sum (fun a ha => (Finset.mem_filter.1 ha).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
  have hTle : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ T.card * S.card := by
    have h1 := OMA.E101EF.card_le T
    have h2 : T.card * T.card ≤ T.card * S.card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hTS)
    exact_mod_cast h1.trans h2
  have hTS' : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; simp
  · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have h1 : d * S.card * (u * S.card) ≤
        ((S.filter (fun a => u * (S.card : ℝ) ≤
          {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ) * (u * S.card) :=
      mul_le_mul_of_nonneg_right hrich (by positivity)
    have h2 : c * S.card * ((S.card : ℝ) - T.card) ≤ c * S.card * S.card :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
        (by positivity)
    have hc8 : c * S.card * S.card * 8 = d * S.card * (u * S.card) := by rw [hcdef]; ring
    have key : c * S.card * S.card ≤ T.card * S.card := by linarith
    exact le_of_mul_le_mul_right key hSpos
