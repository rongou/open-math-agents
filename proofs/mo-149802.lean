import OMAStatements.S_mo_149802

open OMA.S_mo_149802

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  classical
  intro α L
  constructor
  · rintro ⟨σ, hσ, M, hM⟩
    have hAppend (s : σ) (p q : List α) :
        M.evalFrom s (p ++ q) = M.evalFrom (M.evalFrom s p) q := by
      induction p generalizing s with
      | nil => rfl
      | cons a p ih => exact ih (M.step s a)
    let F : List α → σ → σ := fun w s => M.evalFrom s w
    let r : List α → List α → Prop := fun u v => F u = F v
    refine ⟨r, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩, ?_, ?_, ?_⟩
    · intro x y u v h
      funext s
      change M.evalFrom s (x ++ u ++ y) = M.evalFrom s (x ++ v ++ y)
      simp only [hAppend]
      rw [show M.evalFrom (M.evalFrom s x) u = M.evalFrom (M.evalFrom s x) v
        from congrFun h (M.evalFrom s x)]
    · let f : Quot r → σ → σ := Quot.lift F (fun _ _ h => h)
      apply Finite.of_injective f
      intro a b
      refine Quot.inductionOn a ?_
      intro u
      refine Quot.inductionOn b ?_
      intro v h
      exact Quot.sound h
    · intro u v h
      rw [← hM]
      change M.evalFrom M.start u ∈ M.accept ↔ M.evalFrom M.start v ∈ M.accept
      rw [show M.evalFrom M.start u = M.evalFrom M.start v from congrFun h M.start]
  · rintro ⟨r, _, hcongr, hfinite, hL⟩
    let : Finite (Quot r) := hfinite
    let M : DFA α (Quot r) :=
      { step := fun q a => Quot.lift
          (fun u => Quot.mk r (u ++ [a]))
          (fun u v h => Quot.sound (by simpa using hcongr [] [a] u v h)) q
        start := Quot.mk r []
        accept := fun q => Quot.lift
          (fun u => u ∈ L) (fun u v h => propext (hL u v h)) q }
    have heval (u w : List α) :
        M.evalFrom (Quot.mk r u) w = Quot.mk r (u ++ w) := by
      induction w generalizing u with
      | nil => simp [DFA.evalFrom]
      | cons a w ih =>
        change M.evalFrom (Quot.mk r (u ++ [a])) w = Quot.mk r (u ++ a :: w)
        rw [ih, List.append_assoc]
        rfl
    refine ⟨Quot r, Fintype.ofFinite (Quot r), M, ?_⟩
    apply Set.ext
    intro w
    change M.evalFrom (Quot.mk r []) w ∈ M.accept ↔ w ∈ L
    rw [heval, List.nil_append]
    rfl
