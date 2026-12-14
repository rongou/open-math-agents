import OMAStatements.S_mo_257111

open OMA.S_mo_257111 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257111.main) := by
  intro h
  let F (_ : ℤ → Unit) : Set (ℤ → ℤ) := {g | Function.Injective g}
  have invariant : ∀ x, F (shift x) = shift '' F x := by
    intro x
    ext g
    simp only [F, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro hg
      refine ⟨fun i => g (i - 1), ?_, by funext i; simp [shift]⟩
      intro i j e
      have := hg e
      omega
    · rintro ⟨y, hy, rfl⟩ i j e
      have := hy e
      omega
  obtain ⟨f, hf, equivariant⟩ := h _ _ F (fun _ => ⟨id, fun _ _ => id⟩) invariant
  let x : ℤ → Unit := default
  have hx : shift x = x := rfl
  exact Int.zero_ne_one ((hf x) (by simpa [hx, shift] using congrFun (equivariant x) 0))

