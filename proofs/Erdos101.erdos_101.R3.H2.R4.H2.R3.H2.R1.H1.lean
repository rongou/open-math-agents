import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R4.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R4.H2.R3.H2.R1
-- H1 := the incidences between points of V and four-point lines of V through two points sharing an
-- anchor of B number at most 64 |V| |B|.
-- Proof: the incidence sum is 4 times the number of such collision lines. Each collision line is
-- line[x, y] for an ordered pair (x, y) of V sharing an anchor a of B on f x or g x and on f y or g y.
-- A witness line f x or g x meets V u B in at most 4 points (no 5 collinear), so x has at most 8
-- anchors; an anchor a lies on f y only if f y = line[a, b] for some b in B, and f is injective,
-- so a is an anchor of at most 2 |B| points y. Hence at most 16 |V| |B| pairs and lines.

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite four_points line_through)

namespace OMA.E101EF3

lemma cap_line {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

lemma key (V B : Finset ℝ²) (hnc : NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²))
    (f g : ℝ² → AffineSubspace ℝ ℝ²) (hf : Set.InjOn f V) (hg : Set.InjOn g V)
    (hM : ∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) :
    ((four_lines_finite V).toFinset.filter (fun L => ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
      ∃ a ∈ B, (a ∈ f x ∨ a ∈ g x) ∧ (a ∈ f y ∨ a ∈ g y))).card ≤ 16 * V.card * B.card := by
  have hA : ∀ L ∈ (four_lines_finite V).toFinset, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (Set.Finite.mem_toFinset _).1 hL
  have hcap : ∀ M ∈ V.image f ∪ V.image g, (B.filter (fun b => b ∈ M)).card ≤ 4 := by
    intro M hMm
    obtain ⟨a, -, b, -, -, rfl⟩ := hM M hMm
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans
      (cap_line hnc a b)
  let supp : ℝ² → Finset ℝ² := fun x => B.filter (fun a => a ∈ f x ∨ a ∈ g x)
  have hsupp : ∀ x ∈ V, (supp x).card ≤ 8 := by
    intro x hx
    have h1 : supp x = B.filter (fun a => a ∈ f x) ∪ B.filter (fun a => a ∈ g x) :=
      Finset.filter_or _ _ _
    rw [h1]
    have hfx := hcap (f x) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx))
    have hgx := hcap (g x) (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
    have := Finset.card_union_le (B.filter (fun a => a ∈ f x)) (B.filter (fun a => a ∈ g x))
    omega
  have hY1 : ∀ a ∈ B, ∀ h : ℝ² → AffineSubspace ℝ ℝ², Set.InjOn h V →
      (∀ y ∈ V, h y ∈ V.image f ∪ V.image g) → (V.filter (fun y => a ∈ h y)).card ≤ B.card := by
    intro a ha h hinj hmem
    calc (V.filter (fun y => a ∈ h y)).card = ((V.filter (fun y => a ∈ h y)).image h).card :=
          (Finset.card_image_of_injOn (hinj.mono (by
            intro y hy; exact (Finset.mem_filter.1 hy).1))).symm
      _ ≤ (B.image (fun b => line[ℝ, a, b])).card := by
          apply Finset.card_le_card
          intro M hMm
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hMm
          obtain ⟨hyV, hay⟩ := Finset.mem_filter.1 hy
          obtain ⟨a', ha', b', hb', hne, hab⟩ := hM (h y) (hmem y hyV)
          rw [Finset.mem_image]
          by_cases hea : a' = a
          · subst hea
            exact ⟨b', hb', hab.symm⟩
          · refine ⟨a', ha', ?_⟩
            rw [hab]
            exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hab ▸ hay)
              (left_mem_affineSpan_pair ℝ a' b') (Ne.symm hea)
      _ ≤ B.card := Finset.card_image_le
  have hY : ∀ a ∈ B, (V.filter (fun y => a ∈ f y ∨ a ∈ g y)).card ≤ 2 * B.card := by
    intro a ha
    have h1 : V.filter (fun y => a ∈ f y ∨ a ∈ g y) =
        V.filter (fun y => a ∈ f y) ∪ V.filter (fun y => a ∈ g y) := Finset.filter_or _ _ _
    rw [h1]
    have h2 := hY1 a ha f hf (fun y hy => Finset.mem_union_left _ (Finset.mem_image_of_mem f hy))
    have h3 := hY1 a ha g hg (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem g hy))
    have := Finset.card_union_le (V.filter (fun y => a ∈ f y)) (V.filter (fun y => a ∈ g y))
    omega
  let T : Finset (ℝ² × ℝ²) := V.biUnion (fun x => (supp x).biUnion (fun a =>
    (V.filter (fun y => a ∈ f y ∨ a ∈ g y)).image (fun y => (x, y))))
  have hT : T.card ≤ 16 * V.card * B.card := by
    calc T.card ≤ ∑ x ∈ V, ((supp x).biUnion (fun a =>
          (V.filter (fun y => a ∈ f y ∨ a ∈ g y)).image (fun y => (x, y)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ V, 16 * B.card := by
          apply Finset.sum_le_sum
          intro x hx
          calc _ ≤ ∑ a ∈ supp x, ((V.filter (fun y => a ∈ f y ∨ a ∈ g y)).image
                (fun y => (x, y))).card := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ supp x, 2 * B.card := Finset.sum_le_sum (fun a ha =>
                Finset.card_image_le.trans (hY a (Finset.mem_filter.1 ha).1))
            _ = (supp x).card * (2 * B.card) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 8 * (2 * B.card) := Nat.mul_le_mul_right _ (hsupp x hx)
            _ = 16 * B.card := by ring
      _ = 16 * V.card * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  refine le_trans ?_ hT
  calc _ ≤ (T.image (fun xy : ℝ² × ℝ² => line[ℝ, xy.1, xy.2])).card := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨hLA, x, hx, y, hy, hxy, hxL, hyL, a, ha, hax, hay⟩ := Finset.mem_filter.1 hL
        rw [Finset.mem_image]
        refine ⟨(x, y), ?_, line_through (hA L hLA) hxL hyL hxy⟩
        simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, supp]
        exact ⟨x, hx, a, ⟨ha, hax⟩, y, ⟨hy, hay⟩, rfl⟩
    _ ≤ T.card := Finset.card_image_le

end OMA.E101EF3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R1.H1 := by
  intro V B _hVB hnc f g hf hg _hfg _hp hM bad
  have hA : ∀ L ∈ (four_lines_finite V).toFinset, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (Set.Finite.mem_toFinset _).1 hL
  have hk := OMA.E101EF3.key V B hnc f g hf hg hM
  have h1 : ∑ p ∈ V, ((four_lines_finite V).toFinset.filter (fun L => p ∈ L ∧ bad L)).card =
      4 * ((four_lines_finite V).toFinset.filter bad).card := by
    calc ∑ p ∈ V, ((four_lines_finite V).toFinset.filter (fun L => p ∈ L ∧ bad L)).card
        = ∑ p ∈ V, (((four_lines_finite V).toFinset.filter bad).filter (fun L => p ∈ L)).card := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          congr 1
          ext L
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
      _ = ∑ p ∈ V, ∑ L ∈ (four_lines_finite V).toFinset.filter bad, if p ∈ L then 1 else 0 :=
          Finset.sum_congr rfl (fun p _ => Finset.card_filter _ _)
      _ = ∑ L ∈ (four_lines_finite V).toFinset.filter bad, ∑ p ∈ V, if p ∈ L then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ _L ∈ (four_lines_finite V).toFinset.filter bad, 4 := by
          refine Finset.sum_congr rfl (fun L hL => ?_)
          rw [← Finset.card_filter]
          exact four_points (hA L (Finset.mem_filter.1 hL).1)
      _ = 4 * ((four_lines_finite V).toFinset.filter bad).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1]
  calc 4 * ((four_lines_finite V).toFinset.filter bad).card ≤ 4 * (16 * V.card * B.card) :=
        Nat.mul_le_mul_left _ hk
    _ = 64 * V.card * B.card := by ring
