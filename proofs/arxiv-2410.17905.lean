import OMAStatements.S_arxiv_2410_17905
import Mathlib

-- Problem: Key subgroups in the Polish group of all automorphisms of the rational circle
-- Upstream: formal-conjectures statements/arxiv-2410.17905.lean:0 (declaration OMA.S_arxiv_2410_17905.main)
-- Cech, Definition 2.8 and Remark 2.9: the standard circular relation of a linear order is a
-- circular order, and the cut order at a point is a strict linear order with least element that
-- induces the same circular order and keeps the circular intervals that avoid the cut point.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2410_17905

namespace CechCircular

variable {X : Type*}

/-! ## Part 1: a linear order gives a circular order -/

theorem isCircularOrder_of_linearOrder [LinearOrder X] :
    IsCircularOrder (circOfLt (fun x y : X => x < y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    simp only [circOfLt] at *
    tauto
  · intro a b c h1 h2
    simp only [circOfLt] at *
    grind
  · intro a b c d h1 h2
    simp only [circOfLt] at *
    grind
  · intro a b c hab hbc hac
    simp only [circOfLt]
    rcases lt_or_gt_of_ne hab with hab | hba <;>
      rcases lt_or_gt_of_ne hbc with hbc | hcb <;>
      rcases lt_or_gt_of_ne hac with hac | hca <;> tauto

/-! ## Part 2: the cut order of a circular order -/

section Circular

variable (R : X → X → X → Prop)

/-- Nothing sits strictly between a point and itself. -/
theorem not_self_self (hR : IsCircularOrder R) (a b : X) : ¬ R a a b := by
  intro h
  have h1 : R a b a := hR.1 a a b h
  have h2 : R a a a := hR.2.2.1 a a b a h h1
  exact hR.2.1 a a a h2 h2

/-- The middle slot cannot repeat the first one. -/
theorem not_mid_self (hR : IsCircularOrder R) (a b : X) : ¬ R a b a := by
  intro h
  have h1 : R b a a := hR.1 a b a h
  exact not_self_self R hR a b (hR.1 b a a h1)

/-- The last slot cannot repeat the first one. -/
theorem not_tail_self (hR : IsCircularOrder R) (a b : X) : ¬ R a b b := by
  intro h
  exact not_self_self R hR b a (hR.1 a b b h)

/-- Two chained arcs starting at the same point give the arc joining the far endpoints. -/
theorem four (hR : IsCircularOrder R) (z x y w : X) (h1 : R z x y) (h2 : R z y w) : R x y w := by
  have a1 : R x y z := hR.1 z x y h1
  have a2 : R y w z := hR.1 z y w h2
  have a3 : R y z x := hR.1 x y z a1
  have a4 : R y w x := hR.2.2.1 y w z x a2 a3
  exact hR.1 w x y (hR.1 y w x a4)

/-- Irreflexivity of the cut order. -/
theorem cut_no_self (hR : IsCircularOrder R) (z a : X) : ¬ cutLt R z a a := by
  rintro (⟨h1, h2⟩ | ⟨-, -, h3⟩)
  · exact h2 h1
  · exact not_tail_self R hR z a h3

/-- Transitivity of the cut order. -/
theorem cut_trans (hR : IsCircularOrder R) (z a b c : X) (hab : cutLt R z a b)
    (hbc : cutLt R z b c) : cutLt R z a c := by
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rcases hbc with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact absurd h4 h2
    · exact Or.inl ⟨h1, h5⟩
  · rcases hbc with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact absurd h4 h2
    · exact Or.inr ⟨h1, h5, hR.2.2.1 z a b c h3 h6⟩

/-- Trichotomy of the cut order. -/
theorem cut_trichotomy (hR : IsCircularOrder R) (z a b : X) :
    cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  by_cases haz : a = z
  · exact Or.inl (Or.inl ⟨haz, fun h => hab (haz.trans h.symm)⟩)
  by_cases hbz : b = z
  · exact Or.inr (Or.inr (Or.inl ⟨hbz, fun h => hab (h.trans hbz.symm)⟩))
  rcases hR.2.2.2 z a b (fun h => haz h.symm) hab (fun h => hbz h.symm) with h | h
  · exact Or.inl (Or.inr ⟨haz, hbz, h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hbz, haz, h⟩))

/-- The cut point is the least element. -/
theorem cut_least (z x : X) (hx : x ≠ z) : cutLt R z z x := Or.inl ⟨rfl, hx⟩

/-- Cutting at `z` and re-forming the circular order recovers the original one. -/
theorem cut_circ (hR : IsCircularOrder R) (z x y w : X) :
    circOfLt (cutLt R z) x y w ↔ R x y w := by
  have hc := hR.1
  have ha := hR.2.1
  have ht := hR.2.2.1
  have ho := hR.2.2.2
  have n1 := not_self_self R hR
  have n2 := not_mid_self R hR
  have n3 := not_tail_self R hR
  have f4 := four R hR
  simp only [circOfLt, cutLt]
  grind

/-- Circular intervals that avoid the cut point are unchanged by the cut. -/
theorem cut_interval (hR : IsCircularOrder R) (z c d : X) (hd : d ≠ z) (hnd : ¬ R c z d) (x : X) :
    cutLt R z c x ∧ cutLt R z x d ↔ R c x d := by
  have hc := hR.1
  have ha := hR.2.1
  have ht := hR.2.2.1
  have ho := hR.2.2.2
  have n1 := not_self_self R hR
  have n2 := not_mid_self R hR
  have n3 := not_tail_self R hR
  have f4 := four R hR
  simp only [cutLt]
  grind

/-- Remark 2.9 of the paper. -/
theorem cut_main (hR : IsCircularOrder R) (z : X) :
    ((∀ a, ¬ cutLt R z a a) ∧
        (∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c) ∧
        (∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a)) ∧
      (∀ x, x ≠ z → cutLt R z z x) ∧
      (∀ x y w, circOfLt (cutLt R z) x y w ↔ R x y w) ∧
      (∀ c d, d ≠ z → ¬ R c z d → ∀ x, cutLt R z c x ∧ cutLt R z x d ↔ R c x d) :=
  ⟨⟨fun a => cut_no_self R hR z a, fun a b c => cut_trans R hR z a b c,
      fun a b => cut_trichotomy R hR z a b⟩,
    fun x hx => cut_least R z x hx,
    fun x y w => cut_circ R hR z x y w,
    fun c d hd hnd x => cut_interval R hR z c d hd hnd x⟩

end Circular

end CechCircular

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    exact CechCircular.isCircularOrder_of_linearOrder
  · intro X R hR z
    exact CechCircular.cut_main R hR z
