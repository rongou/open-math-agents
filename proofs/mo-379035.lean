import OMAStatements.S_mo_379035
open OMA.S_mo_379035
-- Every cycle vanishes: simp_all on four cocycle instances (identity, squares of reflections, a product of two reflections),
-- so e maps the zero cycle to the identity map, contradiction.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379035.main) := by
  intro ⟨e⟩
  have (c : cycles) : c = 0 := by
    ext ⟨x, b⟩
    have := c.2 (0,false) (0,false)
    have := fun y => (c.2 (y,true) (y,true)).symm
    have := c.2 (x,true) (0,true)
    cases b <;> simp_all [mul]
  simpa using congr(e $(this (e.symm .id)) 1)
