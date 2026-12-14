import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1
import Mathlib

/-! Peeling bound. Credit: the lemmas p3, p4,
directedEdges_le and unitDistNum_le are reused verbatim (namespace renamed) from the merged
proof proofs/Erdos92.erdos_92.variants.strong.lean by @Halldon (PR #3396). Some point has at
most f |P| unit neighbours; removing it and inducting bounds the directed unit-distance edges
by 2 |P| D, and each unordered unit distance gives a directed edge. -/

open Filter Finset
open scoped EuclideanGeometry Topology


abbrev Point := EuclideanSpace ℝ (Fin 2)

private noncomputable def p1 (P : Finset Point) (x : Point) : Finset Point :=
  (P.erase x).filter fun y => dist x y = 1

private noncomputable def p2 (P : Finset Point) : Finset (Point × Point) :=
  P.offDiag.filter fun e => dist e.1 e.2 = 1

private theorem p3 {P : Finset Point} (hP : P.Nonempty) :
    ∃ x ∈ P, (p1 P x).card ≤ Erdos92.f P.card := by
  by_contra! h
  have hproperty : Erdos92.hasMinEquidistantProperty (Erdos92.f P.card + 1) P := by
    refine ⟨hP, fun x hx => (Nat.succ_le_of_lt (h x hx)).trans ?_⟩
    have hnon : (p1 P x).Nonempty :=
      card_pos.1 (Nat.zero_lt_of_lt (h x hx))
    obtain ⟨y, hy⟩ := hnon
    have hy₁ := mem_filter.1 hy
    have hmem : 1 ∈ (P.erase x).image (dist x) :=
      mem_image.2 ⟨y, hy₁.1, hy₁.2⟩
    unfold Erdos92.maxEquidistantPointsAt
    refine le_csSup ?_ ?_
    · refine ⟨P.card, ?_⟩
      intro k hk
      change k ∈ ((P.erase x).image (dist x)).image
        (fun d => ((P.erase x).filter fun p => dist x p = d).card) at hk
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hk
      exact (card_filter_le _ _).trans card_erase_le
    · exact mem_image.2 ⟨1, hmem, rfl⟩
  have hf : Erdos92.f P.card + 1 ≤ Erdos92.f P.card :=
    le_csSup (Erdos92.possible_f_values_BddAbove P.card) ⟨P, rfl, hproperty⟩
  omega

private theorem p4 {P : Finset Point} (x : Point) :
    (p2 P).card ≤ (p2 (P.erase x)).card + 2 * (p1 P x).card := by
  let L := (p1 P x).image fun y => (x, y)
  let R := (p1 P x).image fun y => (y, x)
  have hsub : p2 P ⊆ (p2 (P.erase x) ∪ L) ∪ R := by
    rintro ⟨y, z⟩ he
    obtain ⟨hpair, hdist⟩ := mem_filter.1 he
    obtain ⟨hy, hz, hne⟩ := mem_offDiag.1 hpair
    by_cases hxy : y = x
    · subst y
      exact mem_union_left R (mem_union_right _
        (mem_image.2 ⟨z, mem_filter.2
          ⟨mem_erase.2 ⟨hne.symm, hz⟩, hdist⟩, rfl⟩))
    by_cases hxz : z = x
    · subst z
      exact mem_union_right _ (mem_image.2 ⟨y, mem_filter.2
        ⟨mem_erase.2 ⟨hxy, hy⟩, by simpa [dist_comm] using hdist⟩, rfl⟩)
    · exact mem_union_left R (mem_union_left L (mem_filter.2
        ⟨mem_offDiag.2
          ⟨mem_erase.2 ⟨hxy, hy⟩, mem_erase.2 ⟨hxz, hz⟩, hne⟩, hdist⟩))
  have hL : L.card ≤ (p1 P x).card := card_image_le
  have hR : R.card ≤ (p1 P x).card := card_image_le
  calc
    _ ≤ ((p2 (P.erase x) ∪ L) ∪ R).card := card_le_card hsub
    _ ≤ (p2 (P.erase x) ∪ L).card + R.card := card_union_le _ _
    _ ≤ (p2 (P.erase x)).card + L.card + R.card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by omega

theorem directedEdges_le (P : Finset Point) (D : ℝ)
    (hD : ∀ m ≤ P.card, (Erdos92.f m : ℝ) ≤ D) :
    ((p2 P).card : ℝ) ≤ 2 * (P.card : ℝ) * D := by
  revert hD
  refine strongInductionOn P ?_
  intro P ih hD
  by_cases hp : P.Nonempty
  · obtain ⟨x, hx, hdeg⟩ := p3 hp
    have hlt : P.erase x ⊂ P := erase_ssubset hx
    have hstep := ih (P.erase x) hlt
      (fun m hm => hD m (hm.trans card_erase_le))
    have hbound : ((p1 P x).card : ℝ) ≤ D :=
      (by exact_mod_cast hdeg : ((p1 P x).card : ℝ) ≤ (Erdos92.f P.card : ℝ)).trans
        (hD P.card le_rfl)
    have hcount : ((p2 P).card : ℝ) ≤
        ((p2 (P.erase x)).card : ℝ) + 2 * ((p1 P x).card : ℝ) := by
      exact_mod_cast p4 x (P := P)
    have hcard : ((P.erase x).card : ℝ) + 1 = (P.card : ℝ) := by
      rw [card_erase_of_mem hx]
      exact_mod_cast (Nat.sub_add_cancel (card_pos.2 hp))
    calc
      _ ≤ _ := hcount
      _ ≤ 2 * ((P.erase x).card : ℝ) * D + 2 * D := by linarith
      _ = 2 * (((P.erase x).card : ℝ) + 1) * D := by ring
      _ = _ := by rw [hcard]
  · rw [not_nonempty_iff_eq_empty.1 hp]
    simp [p2]

theorem unitDistNum_le (P : Finset Point) : unitDistNum P ≤ (p2 P).card := by
  unfold unitDistNum
  refine card_le_card_of_injOn (fun z : Sym2 Point => z.out) ?_ ?_
  · intro z hz
    obtain ⟨hzP, hzD⟩ := mem_filter.1 hz
    have he : s(z.out.1, z.out.2) = z := Quot.out_eq z
    have hxy := mk_mem_sym2_iff.1 (by rwa [he] :
      s(z.out.1, z.out.2) ∈ P.sym2)
    have hne : z.out.1 ≠ z.out.2 := by
      intro h
      simp [h] at hzD
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨hxy.1, hxy.2, hne⟩, hzD⟩
  · intro a _ b _ h
    change a.out = b.out at h
    calc
      a = s(a.out.1, a.out.2) := (Quot.out_eq a).symm
      _ = s(b.out.1, b.out.2) := by rw [h]
      _ = b := Quot.out_eq b


theorem OMA.solution : OMA.R_Erdos92_erdos_92_variants_weak_R1.H2 := by
  unfold OMA.R_Erdos92_erdos_92_variants_weak_R1.H2
  intro P D hD
  have hu : (unitDistNum P : ℝ) ≤ ((p2 P).card : ℝ) := by
    exact_mod_cast unitDistNum_le P
  exact hu.trans (directedEdges_le P D hD)
