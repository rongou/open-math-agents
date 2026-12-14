import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
# Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H1

On the horizontal triples (`t.1` and `t.2.1` have the same `y`-coordinate and different `x`-coordinates),
`t ↦ t.1` is injective: if `t.1 = t'.1 = a`, then `b' = t'.2.1` lies on `line[a, b]` with `b = t.2.1`
(it is `lineMap a b ((b' 0 - a 0) / (b 0 - a 0))`, both coordinates check), so
`line[a, b'] = line[a, b]`, and injectivity of the line map gives `t = t'`. Hence the filtered set has at
most `|S|` elements.
-/

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1
-- Credit: @SulkBash

open scoped Classical in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro S T hinj hx
  have key : ∀ t ∈ T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1),
      ∀ t' ∈ T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1), t.1 = t'.1 → t = t' := by
    intro t ht t' ht' h1
    obtain ⟨htT, hy⟩ := mem_filter.mp ht
    obtain ⟨htT', hy'⟩ := mem_filter.mp ht'
    apply hinj htT htT'
    have hab := hx t htT
    rw [h1] at hab hy
    have hab' := hx t' htT'
    show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)]
    rw [h1]
    have hd : (t.2.1 : ℝ²) 0 - (t'.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hmem : (t'.2.1 : ℝ²) ∈ line[ℝ, (t'.1 : ℝ²), (t.2.1 : ℝ²)] := by
      have heq : (t'.2.1 : ℝ²) = AffineMap.lineMap (t'.1 : ℝ²) (t.2.1 : ℝ²)
          (((t'.2.1 : ℝ²) 0 - (t'.1 : ℝ²) 0) / ((t.2.1 : ℝ²) 0 - (t'.1 : ℝ²) 0)) := by
        ext i
        fin_cases i
        · simp [AffineMap.lineMap_apply]
          field_simp
          ring
        · simp [AffineMap.lineMap_apply, ← hy, ← hy']
      rw [heq]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hne : (t'.1 : ℝ²) ≠ (t'.2.1 : ℝ²) := fun h => hab' (by rw [h])
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hmem hne).symm
  calc (T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1)).card
      ≤ (Finset.univ : Finset S).card :=
        card_le_card_of_injOn (fun t => t.1) (fun t _ => mem_univ _)
          (fun t ht t' ht' h => key t ht t' ht' h)
    _ = S.card := by rw [card_univ, Fintype.card_coe]
