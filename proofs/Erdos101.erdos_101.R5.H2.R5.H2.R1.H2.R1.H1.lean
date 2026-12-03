import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1
import Mathlib
namespace OMAProof84986H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)


lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)



lemma greedy_indep {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (Δ : ℕ) :
    ∀ S : Finset α, (∀ p ∈ S, (S.filter (R p)).card ≤ Δ) →
      ∃ T ⊆ S, S.card ≤ (Δ + 1) * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ R a b := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hdeg
    rcases S.eq_empty_or_nonempty with hS | ⟨p, hp⟩
    · exact ⟨∅, by simp, by simp [hS], by simp⟩
    let S' := (S.erase p).filter (fun b => ¬ R p b)
    have hS'sub : S' ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hpS' : p ∉ S' := by
      intro h; exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, fun h => hpS' (h ▸ hp)⟩
    obtain ⟨T', hT'S', hcard', hind'⟩ := ih S' hss (fun a ha =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hS'sub)).trans (hdeg a (hS'sub ha)))
    have hpT' : p ∉ T' := fun h => hpS' (hT'S' h)
    refine ⟨insert p T', Finset.insert_subset hp (hT'S'.trans hS'sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpT']
      have h1 : ((S.erase p).filter (fun b => R p b)).card + S'.card = (S.erase p).card :=
        Finset.card_filter_add_card_filter_not _
      have h2 : ((S.erase p).filter (fun b => R p b)).card ≤ (S.filter (R p)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have h3 := hdeg p hp
      have h4 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hp
      nlinarith
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (Finset.mem_filter.mp (hT'S' hb)).2
      · intro h; exact (Finset.mem_filter.mp (hT'S' ha)).2 (hsymm _ _ h)
      · exact hind' a ha b hb hab

theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1.H1 := by
  intro V S₄ hSV hnc q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ _ _ _ _ hS hdisj
  -- notation
  let F : ℝ² → ℝ² → Finset ℝ² := fun p q => (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q
  let N3 : ℝ² → Finset ℝ² := fun p => ({q₁, q₂, q₃} : Finset ℝ²).biUnion (F p)
  let N4 : ℝ² → Finset ℝ² := fun p => ({q₁, q₂, q₃, q₄} : Finset ℝ²).biUnion (F p)
  have hN4 : ∀ p x, x ∈ N4 p ↔ x ∈ N3 p ∨ x ∈ F p q₄ := by
    intro p x
    simp only [N4, N3, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    tauto
  have hFcap : ∀ p q, q ∈ V → q ≠ p → (F p q).card ≤ 3 := by
    intro p q hq hqp
    have hmem : q ∈ V.filter (fun x => x ∈ line[ℝ, q, p]) :=
      Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ℝ q p⟩
    have h4 := line_cap4 hnc hqp
    have := Finset.card_erase_of_mem hmem
    show ((V.filter (fun x => x ∈ line[ℝ, q, p])).erase q).card ≤ 3
    omega
  have hne : ∀ p ∈ S₄, q₁ ≠ p ∧ q₂ ≠ p ∧ q₃ ≠ p ∧ q₄ ≠ p := by
    intro p hp
    obtain ⟨h12, -, h31, h14, -, -, -⟩ := hS p hp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact h12 (left_mem_affineSpan_pair ℝ _ _)
    · exact h12 (right_mem_affineSpan_pair ℝ _ _)
    · exact h31 (left_mem_affineSpan_pair ℝ _ _)
    · exact h14 (right_mem_affineSpan_pair ℝ _ _)
  have hN3cap : ∀ p ∈ S₄, (N3 p).card ≤ 9 := by
    intro p hp
    obtain ⟨n1, n2, n3, -⟩ := hne p hp
    refine (Finset.card_biUnion_le).trans ?_
    have hle : ∀ q ∈ ({q₁, q₂, q₃} : Finset ℝ²), (F p q).card ≤ 3 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hFcap p _ hq₁ n1
      · exact hFcap p _ hq₂ n2
      · exact hFcap p _ hq₃ n3
    refine (Finset.sum_le_card_nsmul _ _ 3 hle).trans ?_
    have := Finset.card_le_three (a := q₁) (b := q₂) (c := q₃)
    rw [smul_eq_mul]; omega
  -- N3 disjointness, pointwise
  have hN3uniq : ∀ x, ((S₄.filter (fun p' => x ∈ N3 p')).card ≤ 1) := by
    intro x
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    obtain ⟨haS, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hxb⟩ := Finset.mem_filter.mp hb
    by_contra hab
    have hd := hdisj (Finset.mem_coe.mpr haS) (Finset.mem_coe.mpr hbS) hab
    exact Finset.disjoint_left.mp hd hxa hxb
  -- line through q₄
  have hline : ∀ x p', x ∈ F p' q₄ → p' ∈ S₄ → p' ∈ (V.filter (fun y => y ∈ line[ℝ, q₄, x])).erase q₄ := by
    intro x p' hx hp'
    obtain ⟨hxq, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨-, hxl⟩ := Finset.mem_filter.mp hx'
    have he : line[ℝ, q₄, x] = line[ℝ, q₄, p'] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hxl (Ne.symm hxq)
    refine Finset.mem_erase.mpr ⟨(hne p' hp').2.2.2.symm, Finset.mem_filter.mpr ⟨hSV hp', ?_⟩⟩
    rw [he]; exact right_mem_affineSpan_pair ℝ _ _
  have hL4uniq : ∀ x, (S₄.filter (fun p' => x ∈ F p' q₄)).card ≤ 3 := by
    intro x
    by_cases hx : x = q₄
    · have : S₄.filter (fun p' => x ∈ F p' q₄) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p' _ h; exact (Finset.mem_erase.mp h).1 hx
      rw [this]; simp
    · have hsub : S₄.filter (fun p' => x ∈ F p' q₄) ⊆ F x q₄ := by
        intro p' hp'
        obtain ⟨hp'S, hxp'⟩ := Finset.mem_filter.mp hp'
        exact hline x p' hxp' hp'S
      exact (Finset.card_le_card hsub).trans (hFcap x q₄ hq₄ (Ne.symm hx))
  -- degree bound
  let R : ℝ² → ℝ² → Prop := fun a b => ¬ Disjoint (N4 a) (N4 b)
  have hdeg : ∀ p ∈ S₄, (S₄.filter (R p)).card ≤ 47 := by
    intro p hp
    let A := (F p q₄).biUnion (fun x => S₄.filter (fun p' => x ∈ N3 p'))
    let B := (N3 p).biUnion (fun x => S₄.filter (fun p' => x ∈ F p' q₄))
    have hsub : S₄.filter (R p) ⊆ insert p (A ∪ B ∪ F p q₄) := by
      intro p' hp'
      obtain ⟨hp'S, hR⟩ := Finset.mem_filter.mp hp'
      obtain ⟨x, hxp, hxp'⟩ := Finset.not_disjoint_iff.mp hR
      rw [hN4] at hxp hxp'
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union]
      rcases hxp with h1 | h1 <;> rcases hxp' with h2 | h2
      · left
        by_contra hpp
        have hd := hdisj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hp'S) (Ne.symm hpp)
        exact Finset.disjoint_left.mp hd h1 h2
      · right; left; right
        exact Finset.mem_biUnion.mpr ⟨x, h1, Finset.mem_filter.mpr ⟨hp'S, h2⟩⟩
      · right; left; left
        exact Finset.mem_biUnion.mpr ⟨x, h1, Finset.mem_filter.mpr ⟨hp'S, h2⟩⟩
      · right; right
        have hx := hline x p' h2 hp'S
        obtain ⟨hxq, hx1⟩ := Finset.mem_erase.mp h1
        obtain ⟨-, hxl⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hpq, hp1⟩ := Finset.mem_erase.mp hx
        obtain ⟨hp'V, hp'l⟩ := Finset.mem_filter.mp hp1
        have he : line[ℝ, q₄, x] = line[ℝ, q₄, p] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hxl (Ne.symm hxq)
        refine Finset.mem_erase.mpr ⟨hpq, Finset.mem_filter.mpr ⟨hp'V, ?_⟩⟩
        rw [← he]; exact hp'l
    have hA : A.card ≤ 3 := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 (fun x _ => hN3uniq x)).trans ?_
      rw [smul_eq_mul, mul_one]; exact hFcap p q₄ hq₄ (hne p hp).2.2.2
    have hB : B.card ≤ 27 := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 3 (fun x _ => hL4uniq x)).trans ?_
      rw [smul_eq_mul]; have := hN3cap p hp; omega
    have hC := hFcap p q₄ hq₄ (hne p hp).2.2.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le p (A ∪ B ∪ F p q₄)
    have h3 := Finset.card_union_le (A ∪ B) (F p q₄)
    have h4 := Finset.card_union_le A B
    omega
  obtain ⟨T, hTS, hcard, hind⟩ := greedy_indep R
    (fun a b h hd => h hd.symm) 47 S₄ hdeg
  refine ⟨T, hTS, by simpa using hcard, ?_⟩
  intro a ha b hb hab
  by_contra h
  exact hind a ha b hb hab h

end OMAProof84986H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1.H1 := OMAProof84986H1.main
