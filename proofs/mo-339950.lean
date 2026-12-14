import OMAStatements.S_mo_339950

-- B handles the division ring case directly (list induction via List.rec); the field case follows from B with a = 1 and linear_combination.
theorem B (D : Type*) [DivisionRing D] : OMA.S_mo_339950.SumsAreSquares D ↔ ∀ a : D, a ≠ 0 → ∀ x, ∃ y, a + x*a*x = y*a*y :=
  ⟨fun h a ha x => let ⟨z, hz⟩ := h [a, x*a]; ⟨z*a⁻¹, by simp [sq, ← mul_assoc, ha] at hz ⊢; simp [← hz, add_mul, ha]⟩,
   fun h l => l.rec ⟨0, by simp⟩ fun a l ⟨b, hb⟩ => (em (a = 0)).elim (fun ha => ⟨b, by simp [ha, hb]⟩) fun ha =>
    let ⟨y, hy⟩ := h a ha (b*a⁻¹); ⟨y*a, by simp [hb]; simp [sq, ← hy, ← mul_assoc, add_mul, ha]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_339950.main :=
  ⟨fun K _ => (B K).trans ⟨fun h x => by simpa [sq] using h 1 (by simp) x, fun h a _ x => (h x).imp fun y hy => by linear_combination a * hy⟩, B⟩
