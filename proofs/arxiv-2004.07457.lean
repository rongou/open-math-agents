import OMAStatements.S_arxiv_2004_07457
import Mathlib

-- Proposition 5 of arXiv:2004.07457. Give the j-th vertex of B colours δ*j + i (i < δ) and
-- the vertex of A indexed by x : Fin k -> Fin δ colours δ*j + x_j. Any list colouring of B is such a tuple,
-- and the matching vertex of A then clashes with one of its neighbours.

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_07457.main := by
  intro δ k hδ hk
  classical
  have hδ0 : 0 < δ := by omega
  let e : (Fin k → Fin δ) ≃ Fin (δ ^ k) := finFunctionFinEquiv
  have hdiv : ∀ (j x : ℕ), x < δ → (δ * j + x) / δ = j := by
    intro j x hx; rw [Nat.mul_add_div hδ0, Nat.div_eq_of_lt hx, add_zero]
  let L : Fin (δ ^ k) ⊕ Fin k → Finset ℕ := fun v => match v with
    | Sum.inl a => Finset.univ.image (fun j : Fin k => δ * j.val + (e.symm a j).val)
    | Sum.inr j => Finset.univ.image (fun i : Fin δ => δ * j.val + i.val)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a
    dsimp only [L]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro j j' h; simp only at h
    exact Fin.ext (by rw [← hdiv j.val _ (e.symm a j).isLt, ← hdiv j'.val _ (e.symm a j').isLt, h])
  · intro j
    dsimp only [L]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i i' h; simp only at h; exact Fin.ext (by omega)
  · intro c hc
    choose f hf using fun j : Fin k => by simpa [L] using hc (Sum.inr j)
    have hA := hc (Sum.inl (e f))
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hA
    obtain ⟨j, hj⟩ := hA
    refine ⟨Sum.inl (e f), Sum.inr j, by simp, ?_⟩; rw [← hj, hf j]
