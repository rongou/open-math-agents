import OMAStatements.S_mo_324809

open OMA.S_mo_324809

theorem OMA.solution : type_of% @OMA.S_mo_324809.main := by
  intro m n
  let S : Sublattice (ℤ × (Fin n → ℤ)) :=
    { carrier := {x | -m ≤ x.1 ∧ x.1 ≤ -1 ∧ ∀ i, 1 + x.1 ≤ x.2 i ∧ x.2 i ≤ m + x.1}
      supClosed' := by
        intro x hx y hy
        refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
        · exact le_trans hx.1 (le_max_left _ _)
        · exact max_le hx.2.1 hy.2.1
        · change 1 + max x.1 y.1 ≤ max (x.2 i) (y.2 i)
          have h1 := (hx.2.2 i).1
          have h2 := (hy.2.2 i).1
          omega
        · change max (x.2 i) (y.2 i) ≤ m + max x.1 y.1
          have h1 := (hx.2.2 i).2
          have h2 := (hy.2.2 i).2
          omega
      infClosed' := by
        intro x hx y hy
        refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
        · exact le_min hx.1 hy.1
        · exact le_trans (min_le_left _ _) hx.2.1
        · change 1 + min x.1 y.1 ≤ min (x.2 i) (y.2 i)
          have h1 := (hx.2.2 i).1
          have h2 := (hy.2.2 i).1
          omega
        · change min (x.2 i) (y.2 i) ≤ m + min x.1 y.1
          have h1 := (hx.2.2 i).2
          have h2 := (hy.2.2 i).2
          omega }
  refine ⟨S, rfl, ?_⟩
  let e : box m n ≃ S :=
    { toFun := fun x =>
        ⟨centers x.1, by
          refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
          · have := x.2.2.1; dsimp [centers]; omega
          · have := x.2.1; dsimp [centers]; omega
          · have := (x.2.2.2 i).1; dsimp [centers]; omega
          · have := (x.2.2.2 i).2; dsimp [centers]; omega⟩
      invFun := fun y =>
        ⟨centers y.1, by
          refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
          · have := y.2.2.1; dsimp [centers]; omega
          · have := y.2.1; dsimp [centers]; omega
          · have := (y.2.2.2 i).1; dsimp [centers]; omega
          · have := (y.2.2.2 i).2; dsimp [centers]; omega⟩
      left_inv := by
        intro x
        ext
        · dsimp [centers]; omega
        · dsimp [centers]; omega
      right_inv := by
        intro y
        ext
        · dsimp [centers]; omega
        · dsimp [centers]; omega }
  refine ⟨e, fun x => rfl, ?_, ?_⟩
  · intro x y
    change (-x.1.1 ≤ -y.1.1 ∧ ∀ i, x.1.2 i - x.1.1 ≤ y.1.2 i - y.1.1) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  · intro x y
    constructor
    · ext i
      · change -(min (-x.1.1) (-y.1.1)) = max x.1.1 y.1.1; omega
      · change min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - min (-x.1.1) (-y.1.1) =
          min (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + max x.1.1 y.1.1; omega
    · ext i
      · change -(max (-x.1.1) (-y.1.1)) = min x.1.1 y.1.1; omega
      · change max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) - max (-x.1.1) (-y.1.1) =
          max (x.1.2 i - x.1.1) (y.1.2 i - y.1.1) + min x.1.1 y.1.1; omega
