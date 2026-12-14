import OMAStatements.S_arxiv_1812_10258

open OMA.S_arxiv_1812_10258

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext <;> simp [changeCoordinates]
  · intro x y
    apply Prod.ext <;> (simp [changeCoordinates, multiply]; try ring)
  · intro x
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (simp [changeCoordinates, tensorChange, comultiply]; try ring)
  · intro x
    simp [changeCoordinates, ← mul_assoc]
  · intro b x
    apply Prod.ext <;> simp [changeCoordinates, mul_assoc]
