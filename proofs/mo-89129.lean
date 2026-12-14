import OMAStatements.S_mo_89129
import Mathlib

open OMA.S_mo_89129

theorem OMA.solution : type_of% @OMA.S_mo_89129.main := by
  intro n f _ hn
  have forward (h : ∀ i j, QuasiconvexOn ℝ disk (fun x => f i x - f j x)) :
      ∀ a i, Convex ℝ (region f a i) := by
    intro a i x hx y hy s t hs ht hst
    refine ⟨convex_closedBall _ _ hx.1 hy.1 hs ht hst, fun j => ?_⟩
    have q := h i j (a j - a i) ⟨hx.1, by linarith [hx.2 j]⟩ ⟨hy.1, by linarith [hy.2 j]⟩ hs ht hst
    linarith [q.2]
  refine ⟨⟨forward, ?_⟩, fun h a i ne => ⟨ne, (forward h a i).isPreconnected⟩⟩
  intro allConv i j r x hx y hy s t hs ht hst
  refine ⟨convex_closedBall _ _ hx.1 hy.1 hs ht hst, ?_⟩
  by_cases hij : i = j
  · subst j; simpa using hx.2
  let a := fun k => if k = i then 0 else if k = j then r else max (f i x) (f i y)
  have ai : a i = 0 := by simp [a]
  have aj : a j = r := by simp [a, Ne.symm hij]
  have memRegion (z : ℂ) (hz : z ∈ disk) (hr : f i z - f j z ≤ r)
      (hb : f i z ≤ max (f i x) (f i y)) : z ∈ region f a i := by
    refine ⟨hz, fun k => ?_⟩
    by_cases ki : k = i
    · subst k; exact le_rfl
    by_cases kj : k = j
    · subst k; linarith [ai, aj]
    · rw [ai]; simp only [a, if_neg ki, if_neg kj]; linarith [hn k z hz]
  linarith [(allConv a i (memRegion x hx.1 hx.2 (le_max_left _ _))
    (memRegion y hy.1 hy.2 (le_max_right _ _)) hs ht hst).2 j, ai, aj]


