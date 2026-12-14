import OMAStatements.S_mo_467097
open Matrix

open OMA.S_mo_467097

private theorem jump_stoch {S : Type*} [Fintype S] [DecidableEq S] (a : S) (f : S → S) :
    jump a f ∈ rowStochastic ℝ S := by
  apply mem_rowStochastic.mpr
  constructor
  · intro i j
    by_cases h : (if i = a then a else f i) = j <;> simp [jump, h]
  · funext i
    simp [mulVec, dotProduct, jump]

private theorem jump_row {S : Type*} [Fintype S] [DecidableEq S] (a : S) (f : S → S)
    (M : Matrix S S ℝ) (i j : S) :
    (jump a f * M) i j = M (if i = a then a else f i) j := by
  simp [mul_apply, jump, ite_mul]

theorem OMA.solution : type_of% @OMA.S_mo_467097.main := by
  intro S _ _ _ P a h0 hsg hcont hs ha huniq l u hpos
  suffices H : evolution P a u l ∈ rowStochastic ℝ S ∧
      (∀ j, evolution P a u l a j = if a = j then 1 else 0) ∧
      (∀ i, hit P a u l i = evolution P a u l i a) by
    exact ⟨H.1, H.2.2⟩
  clear hpos
  induction l with
  | nil => simpa [evolution, hit] using And.intro (hs u) (And.intro (ha u) (fun i => rfl : ∀ i, P u i a = P u i a))
  | cons e l ih =>
    obtain ⟨d,f⟩ := e
    have he : evolution P a u ((d,f)::l) = P d * (jump a f * evolution P a u l) := by
      simp [evolution, mul_assoc]
    rw [he]
    refine ⟨(rowStochastic ℝ S).mul_mem (hs d) ((rowStochastic ℝ S).mul_mem (jump_stoch a f) ih.1), ?_, ?_⟩
    · intro j
      simpa [mul_apply, ha, ite_mul, jump] using ih.2.1 j
    · intro i
      rw [hit, mul_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [jump_row]
      by_cases h : j = a
      · simp [h, ih.2.1]
      · simp [h, ih.2.2]
