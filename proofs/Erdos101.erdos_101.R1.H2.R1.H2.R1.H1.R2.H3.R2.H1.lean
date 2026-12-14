import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2
-- Credit: @tic-top

/-!
Random 3-colouring, derandomised by averaging. For a triple `t` of distinct points, the map
`f ↦ ((f t.1, f t.2.1, f t.2.2), f with t ↦ (0, 1, 2))` injects all colourings into
`Fin 3³ × {f | f t = (0, 1, 2)}`, so at least `1/27` of the colourings colour `t` as `(0, 1, 2)`.
Double counting then gives a colouring catching `|T| / 27` triples; its classes are `V1, V2, V3`.
-/

open Finset
open scoped BigOperators Classical

private lemma exists_coloring_catching {α : Type*} [Fintype α] (T : Finset (α × α × α))
    (hT : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∃ f : α → Fin 3,
      T.card ≤ 27 * (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
  have key : ∀ t ∈ T, Fintype.card (α → Fin 3) ≤
      27 * (univ.filter (fun f : α → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
    intro t ht
    obtain ⟨hab, hac, hbc⟩ := hT t ht
    calc Fintype.card (α → Fin 3) = (univ : Finset (α → Fin 3)).card := card_univ.symm
      _ ≤ ((univ : Finset (Fin 3 × Fin 3 × Fin 3)) ×ˢ
            univ.filter (fun f : α → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
        refine card_le_card_of_injOn
          (fun f => ((f t.1, f t.2.1, f t.2.2), fun x =>
            if x = t.1 then 0 else if x = t.2.1 then 1 else if x = t.2.2 then 2 else f x)) ?_ ?_
        · intro f _
          simp [hab.symm, hac.symm, hbc.symm]
        · intro f _ g _ hfg
          simp only [Prod.mk.injEq] at hfg
          obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hfg
          funext x
          have hx := congrFun h4 x
          by_cases hx1 : x = t.1
          · subst hx1; exact h1
          by_cases hx2 : x = t.2.1
          · subst hx2; exact h2
          by_cases hx3 : x = t.2.2
          · subst hx3; exact h3
          simpa [hx1, hx2, hx3] using hx
      _ = 27 * (univ.filter (fun f : α → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
        rw [card_product]
        simp
  have hdc : ∑ f : α → Fin 3, (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card
      = ∑ t ∈ T, (univ.filter (fun f : α → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : ∑ _f : α → Fin 3, T.card ≤
      ∑ f : α → Fin 3, 27 * (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
    calc ∑ _f : α → Fin 3, T.card = ∑ _t ∈ T, Fintype.card (α → Fin 3) := by
          simp [mul_comm]
      _ ≤ ∑ t ∈ T, 27 * (univ.filter
            (fun f : α → Fin 3 => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := sum_le_sum key
      _ = ∑ f : α → Fin 3, 27 * (T.filter
            (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
        rw [← mul_sum, ← mul_sum, hdc]
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨f, hf⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H1 := by
  intro S T hT
  obtain ⟨f, hf⟩ := exists_coloring_catching T hT
  let V : Fin 3 → Finset _ := fun i => (univ.filter (fun x : S => f x = i)).image Subtype.val
  have hVS : ∀ i, V i ⊆ S := by
    intro i y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact x.2
  have hmem : ∀ (x : S) (i : Fin 3), f x = i → x.1 ∈ V i := fun x i h =>
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy1
    obtain ⟨x', hx', hxx'⟩ := mem_image.mp hy2
    obtain rfl : x' = x := Subtype.ext hxx'
    exact hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  refine ⟨V 0, V 1, V 2, hVS 0, hVS 1, hVS 2, hdisj 0 1 (by decide), hdisj 0 2 (by decide),
    hdisj 1 2 (by decide), hf.trans (Nat.mul_le_mul le_rfl (card_le_card ?_))⟩
  intro t ht
  rw [mem_filter] at ht ⊢
  exact ⟨ht.1, hmem _ _ ht.2.1, hmem _ _ ht.2.2.1, hmem _ _ ht.2.2.2⟩
