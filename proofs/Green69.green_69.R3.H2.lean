import OMAReductions.R_Green69_green_69_R3

/-! Core pruning for Ben Green's problem 69, reduction PR #179123.
Deleting p can also destroy pairs with two surviving endpoints. Such a pair
lies on an exact three-point line, so its first endpoint determines it. -/
namespace GreenPruning

abbrev Point := ℝ × ℝ

private def Good (B : Finset Point) (x y : Point) : Prop :=
  x ≠ y ∧ ∃ z ∈ B, z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y]

noncomputable def edges (B : Finset Point) : Finset (Point × Point) := by
  classical exact (B ×ˢ B).filter fun e => Good B e.1 e.2

noncomputable def neighbors (B : Finset Point) (p : Point) : Finset Point := by
  classical exact B.filter (Good B p)

private lemma edge_iff {B : Finset Point} {x y : Point} :
    (x,y) ∈ edges B ↔ (x ∈ B ∧ y ∈ B) ∧ Good B x y := by
  classical simp [edges]

private lemma counted (B : Finset Point) : Green69.numPairsWithThird B = (edges B).card := by
  classical
  unfold Green69.numPairsWithThird edges
  apply congrArg Finset.card
  ext e
  simp [Good]

private lemma reverse {B : Finset Point} {x y : Point} (h : Good B x y) : Good B y x := by
  obtain ⟨hne,z,hz,hzx,hzy,hl⟩ := h
  exact ⟨hne.symm,z,hz,hzy,hzx,(AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := x) (p₂ := y)) ▸ hl⟩

private lemma deletion (B : Finset Point) (p : Point) :
    (edges B).card ≤ (edges (B.erase p)).card + 3 * (neighbors B p).card := by
  classical
  let D := B.erase p
  let U := ((edges B) \ (edges D)).filter fun e => e.1 ≠ p ∧ e.2 ≠ p
  have uniqueThird {x y : Point} (h : (x,y) ∈ U) :
      x ∈ D ∧ y ∈ D ∧ x ≠ y ∧ p ∈ line[ℝ,x,y] ∧
      ∀ z ∈ D, z ≠ x → z ≠ y → z ∉ line[ℝ,x,y] := by
    obtain ⟨h,hx,hy⟩ := Finset.mem_filter.mp h
    obtain ⟨hold,hnew⟩ := Finset.mem_sdiff.mp h
    obtain ⟨⟨hxB,hyB⟩,hxy,z,hz,hzx,hzy,hl⟩ := edge_iff.mp hold
    have hxD : x ∈ D := Finset.mem_erase.mpr ⟨hx,hxB⟩
    have hyD : y ∈ D := Finset.mem_erase.mpr ⟨hy,hyB⟩
    have noOther : ∀ w ∈ D, w ≠ x → w ≠ y → w ∉ line[ℝ,x,y] :=
      fun w hw hwx hwy hwL => hnew (edge_iff.mpr ⟨⟨hxD,hyD⟩,hxy,w,hw,hwx,hwy,hwL⟩)
    have he : z = p := by
      by_contra hn
      exact noOther z (Finset.mem_erase.mpr ⟨hn,hz⟩) hzx hzy hl
    exact ⟨hxD,hyD,hxy,he ▸ hl,noOther⟩
  have hu : U.card ≤ (neighbors B p).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,hxy,hp,-⟩ := uniqueThird h
      obtain ⟨hxp,hxB⟩ := Finset.mem_erase.mp hx
      obtain ⟨hyp,hyB⟩ := Finset.mem_erase.mp hy
      have hl : line[ℝ,p,x] = line[ℝ,x,y] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp (left_mem_affineSpan_pair _ _ _) hxp.symm
      apply Finset.mem_filter.mpr
      exact ⟨hxB,hxp.symm,y,hyB,hyp,hxy.symm,hl.symm ▸ right_mem_affineSpan_pair ℝ x y⟩
    · rintro ⟨x,y⟩ h ⟨x',w⟩ h' he
      change x = x' at he
      subst x'
      suffices y = w by rw [this]
      by_contra hne
      obtain ⟨hx,_,_,hp,noOther⟩ := uniqueThird h
      obtain ⟨_,hw,hxw,hp',_⟩ := uniqueThird h'
      have hpx := (Finset.mem_erase.mp hx).1.symm
      have hl := (affineSpan_pair_eq_of_right_mem_of_ne hp hpx).symm.trans
        (affineSpan_pair_eq_of_right_mem_of_ne hp' hpx)
      exact noOther w hw hxw.symm (Ne.symm hne) (hl.symm ▸ right_mem_affineSpan_pair ℝ x w)
  let N := neighbors B p
  have cover : edges B ⊆ ((edges D ∪ ({p} ×ˢ N)) ∪ (N ×ˢ {p})) ∪ U := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy⟩,hg⟩ := edge_iff.mp h
    by_cases ex : x = p
    · subst x
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr ⟨hy,hg⟩⟩)))
    by_cases ey : y = p
    · subst y
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hx,reverse hg⟩,Finset.mem_singleton_self _⟩))
    by_cases hD : (x,y) ∈ edges D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hD))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h,hD⟩,ex,ey⟩)
  have hcard := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (edges D ∪ ({p} ×ˢ N)) (N ×ˢ {p})
  have h1 := Finset.card_union_le (edges D) ({p} ×ˢ N)
  simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one] at h1 h2
  change (edges B).card ≤ (edges D).card + 3 * N.card
  change U.card ≤ N.card at hu
  omega

theorem core : OMA.R_Green69_green_69_R3.H2 := by
  classical
  intro δ hδ A hA
  let cost := δ * (A.card : ℝ) / 2
  let score := fun B : Finset Point => ((edges B).card : ℝ) - cost * B.card
  obtain ⟨B,hB,hbest⟩ := A.powerset.exists_max_image score ⟨A,Finset.mem_powerset_self _⟩
  have hsub := Finset.mem_powerset.mp hB
  have hfull := hbest A (Finset.mem_powerset_self _)
  change ((edges A).card : ℝ) - cost * A.card ≤ (edges B).card - cost * B.card at hfull
  rw [counted] at hA
  refine ⟨B,hsub,?_,?_⟩
  · rw [counted]
    have hpos : 0 ≤ cost * B.card := by dsimp [cost]; positivity
    dsimp [cost] at hfull hpos
    nlinarith
  · intro p hp
    have h := hbest (B.erase p) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub))
    change ((edges (B.erase p)).card : ℝ) - cost * (B.erase p).card ≤
      (edges B).card - cost * B.card at h
    have hcard : ((B.erase p).card : ℝ) + 1 = B.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have loss : ((edges B).card : ℝ) ≤ (edges (B.erase p)).card + 3 * (neighbors B p).card := by
      exact_mod_cast deletion B p
    convert_to δ / 6 * A.card ≤ ((neighbors B p).card : ℝ)
    · congr 2
      ext
      simp [neighbors, Good]
    nlinarith [congrArg (fun t : ℝ => cost * t) hcard, show cost = δ * A.card / 2 from rfl]

end GreenPruning

theorem OMA.solution : OMA.R_Green69_green_69_R3.H2 := GreenPruning.core
