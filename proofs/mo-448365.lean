import OMAStatements.S_mo_448365

open OMA.S_mo_448365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448365.main) := by
  intro h
  have key := h ⊤ PUnit Empty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) PUnit
    Empty.elim (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => PUnit.unit)
    CategoryTheory.GrothendieckTopology.top_covering (fun _ _ => rfl) (fun _ _ => rfl)
    ⟨⟨fun w => w.val.1.elim, fun w => w.1.elim, fun w => w.val.1.elim, fun w => w.1.elim⟩,
      fun w => w.val.1.elim, fun _ w => w.val.1.elim⟩
    ⟨⟨fun w => w.val.1.elim, fun w => w.1.elim, fun w => w.val.1.elim, fun w => w.1.elim⟩,
      fun w => w.val.1.elim, fun _ w => w.val.1.elim⟩
    (fun _ => rfl) (fun _ _ => rfl)
  have h2 := key.1 (a₁ := (1 : Multiplicative (ZMod 2))) (a₂ := Multiplicative.ofAdd 1) rfl
  exact absurd h2 (by decide)
