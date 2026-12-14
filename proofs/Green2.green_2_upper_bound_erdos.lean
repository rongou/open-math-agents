import FormalConjectures.GreensOpenProblems.«2»

/-! Take `A = [-a, b]` with `a = ⌊n/2⌋`, `b = n - 1 - a` (the interval of the incumbent proof, credited).
For an admissible `S`, the map `x ↦ max |x| ⌊n/4⌋` is injective on `S` into `[⌊n/4⌋, a]`: two distinct
elements of absolute value at most `⌊n/4⌋`, or `x` and `-x`, would have their sum in `A`. Hence
`M(A) ≤ a + 1 - ⌊n/4⌋ ≤ n/3 + 2`. The extraction of pair-sum facts from the disjointness hypothesis
(`disjoint_left` with `mem_image`/`mem_offDiag`) is reused from the incumbent. -/

open Finset

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_erdos := by
  refine ⟨2, .of_forall fun n => ?_⟩
  let I := Icc (-(n / 2 : ℤ)) (n - 1 - n / 2)
  have h : I.card = n := by rw [Int.card_Icc]; omega
  have : Green2.maxRestrictedSumAvoidingSubsetSize I ≤ n / 2 + 1 - n / 4 :=
    Finset.sup_le fun S hS => by
      rw [mem_filter, mem_powerset] at hS
      exact (card_le_card_of_injOn (max ·.natAbs (n / 4)) (fun x hx => by
        have := mem_Icc.1 (hS.1 hx); simp; omega) fun x hx y hy e => by
        by_contra hxy
        have := mem_Icc.1 (hS.1 hx); have := mem_Icc.1 (hS.1 hy)
        exact disjoint_left.1 hS.2 (mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩) (mem_Icc.2 (by dsimp at e; omega))).trans (Nat.card_Icc ..).le
  have := (by omega : ∀ m, m ≤ n / 2 + 1 - n / 4 → 3 * m ≤ I.card + 6) _ this
  refine ⟨I, h, ?_⟩
  rify at this
  linarith
