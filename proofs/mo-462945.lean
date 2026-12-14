import OMAStatements.S_mo_462945

open OMA.S_mo_462945

universe u v

section

variable {S : Type v} {arity : S → ℕ} {n : ℕ}
  {valid : Model.{u, v} arity n → Prop}

theorem mo462945_eval_natural (F : Free valid 1) (t : F.model.carrier)
    {X Y : Model arity n} (hX : valid X) (hY : valid Y)
    (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F t X hX x) = eval F t Y hY (φ.map x) := by
  let f := F.lift X hX (fun _ => x)
  let g : Hom F.model Y :=
    { map := fun y => φ.map (f.map y)
      op := by
        intro s a
        rw [f.op, φ.op]
      input := by
        intro i y
        rw [f.input, φ.input] }
  -- The composite and the lift have the same value on the generator.
  have hg := F.lift_unique Y hY (fun _ => φ.map x) g (by
    intro j
    change φ.map ((F.lift X hX (fun _ => x)).map (F.gen j)) = φ.map x
    rw [F.lift_gen])
  change g.map t = _
  rw [hg]
  rfl

theorem mo462945_eval_gen (F : Free valid 1) (t : F.model.carrier) :
    eval F t F.model F.isValid (F.gen 0) = t := by
  let ident : Hom F.model F.model := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  have hi := F.lift_unique F.model F.isValid (fun _ => F.gen 0) ident (by
    intro j
    rw [Subsingleton.elim j (0 : Fin 1)]
    rfl)
  unfold eval
  rw [← hi]
  rfl

theorem mo462945_operation_eval (F : Free valid 1) (t : F.model.carrier)
    (η : Operation valid) (ht : η.apply F.model F.isValid (F.gen 0) = t)
    (X : Model arity n) (hX : valid X) (x : X.carrier) :
    η.apply X hX x = eval F t X hX x := by
  have h := η.natural F.model X F.isValid hX (F.lift X hX (fun _ => x)) (F.gen 0)
  rw [ht, F.lift_gen] at h
  exact h.symm

theorem mo462945_operation_ext (η θ : Operation valid) (h : η.apply = θ.apply) :
    η = θ := by
  cases η
  cases θ
  cases h
  rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  constructor
  · intro h
    let η : Operation valid :=
      { apply := eval (F 1) t
        natural := fun _ _ hX hY φ x => mo462945_eval_natural (F 1) t hX hY φ x
        preserves := by
          intro X hX s x
          let A := F (arity s)
          let f := A.lift X hX x
          -- Transport the equation on free generators to this tuple.
          have hs := congrArg f.map (h s)
          change f.map (eval (F 1) t A.model A.isValid (A.model.op s A.gen)) =
            f.map (A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))) at hs
          rw [mo462945_eval_natural (F 1) t A.isValid hX f, f.op, f.op] at hs
          simpa only [mo462945_eval_natural (F 1) t A.isValid hX f, f, A, Free.lift_gen] using hs }
    refine ⟨η, mo462945_eval_gen (F 1) t, ?_⟩
    intro θ ht
    apply mo462945_operation_ext
    funext X hX x
    exact mo462945_operation_eval (F 1) t θ ht X hX x
  · rintro ⟨η, ht, _⟩ s
    dsimp only
    simpa only [mo462945_operation_eval (F 1) t η ht] using
      η.preserves (F (arity s)).model (F (arity s)).isValid s (F (arity s)).gen
