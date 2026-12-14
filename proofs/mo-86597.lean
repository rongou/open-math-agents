import OMAStatements.S_mo_86597
import Mathlib

theorem OMA.key (s : Set ℝ) (f : ℝ → ℝ) (g : StrictConvexOn ℝ s f) (a b c : ℝ)
    (x : a ∈ s ∧ f a = 0) (y : b ∈ s ∧ f b = 0) (z : c ∈ s ∧ f c = 0)
    (p : a < b) (q : b < c) : False := by
  have := g.secant_strict_mono_aux1 x.1 z.1 p q
  rw [x.2, y.2, z.2] at this
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra h
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge h)
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, p, q, r, rfl⟩ := Set.encard_eq_three.mp ht
  have a : x ∈ s ∧ f x = 0 := hts (by simp)
  have b : y ∈ s ∧ f y = 0 := hts (by simp)
  have c : z ∈ s ∧ f z = 0 := hts (by simp)
  have K := OMA.key s f hf
  rcases lt_or_gt_of_ne p with u | u <;> rcases lt_or_gt_of_ne q with v | v <;>
    rcases lt_or_gt_of_ne r with w | w
  all_goals first
    | exact K x y z a b c u w
    | exact K x z y a c b v (by linarith)
    | exact K y x z b a c (by linarith) v
    | exact K y z x b c a w (by linarith)
    | exact K z x y c a b (by linarith) u
    | exact K z y x c b a (by linarith) (by linarith)
