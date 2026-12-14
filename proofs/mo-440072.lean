import OMAStatements.S_mo_440072

/-! Both directions use `A *ᵥ x = ∑ j, x j • A.col j`: a kernel vector supported on an independent
set of columns vanishes, and a dependency among `rank` columns gives a kernel vector with small support. -/

open Finset Matrix OMA.S_mo_440072

lemma c {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    A *ᵥ x = ∑ j, x j • A.col j := by
  ext i
  simp [mulVec, dotProduct, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_440072.main := by
  classical
  intro n m A
  constructor
  · intro h x hx hne
    by_contra! hle
    obtain ⟨s, d, _, hs⟩ :=
      exists_subsuperset_card_eq (subset_univ (columnSupport x)) hle (by simpa using A.rank_le_width)
    have o (j) (hj : j ∉ s) : x j = 0 := by_contra fun h => hj (d (by simpa [columnSupport] using h))
    refine hne (funext fun j => if hj : j ∈ s then linearIndepOn_finset_iff.1 (h s hs) x ?_ j hj else o j hj)
    rw [← hx, c]
    exact sum_subset (subset_univ _) fun j _ hj => by simp [o j hj]
  · intro h s hs
    refine linearIndepOn_finset_iff.2 fun f hf j hj => ?_
    let x : Fin m → ℝ := fun i => if i ∈ s then f i else 0
    have hx : A *ᵥ x = 0 := by
      rw [c, ← hf, ← sum_subset (subset_univ s) fun i _ hi => by simp [x, hi]]
      exact sum_congr rfl fun i hi => by simp [x, hi]
    have d : columnSupport x ⊆ s := fun i hi => by_contra fun h => by simp [columnSupport, x, h] at hi
    simpa [x, hj] using congrFun (by_contra fun hn => (hs ▸ card_le_card d).not_gt (h x hx hn) : x = 0) j

