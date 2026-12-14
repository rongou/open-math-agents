import OMAStatements.S_mo_190603

open OMA.S_mo_190603 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_190603.main := by
  intro C _ J G P act hcomm hone hmul hnat htors hloc hGsh hPsep
  have hGcomp : ∀ {X Y Z : C} (r : Y ⟶ X) (f : Z ⟶ Y) (g : G.obj (Opposite.op X)),
      G.map (f ≫ r).op g = G.map f.op (G.map r.op g) := by
    intro X Y Z r f g
    rw [op_comp, Functor.map_comp]
    rfl
  have hinv : ∀ Y (p : P.obj (Opposite.op Y)) (g : G.obj (Opposite.op Y)),
      act Y (act Y p g) g⁻¹ = p := by
    intro Y p g
    rw [hmul, mul_inv_cancel, hone]
  have hinv' : ∀ Y (p : P.obj (Opposite.op Y)) (g : G.obj (Opposite.op Y)),
      act Y (act Y p g⁻¹) g = p := by
    intro Y p g
    rw [hmul, inv_mul_cancel, hone]
  let perm : ∀ Y, G.obj (Opposite.op Y) → Equiv.Perm (P.obj (Opposite.op Y)) := fun Y k =>
    { toFun := fun p => act Y p k
      invFun := fun p => act Y p k⁻¹
      left_inv := fun p => hinv Y p k
      right_inv := fun p => hinv' Y p k }
  let toE : ∀ X, G.obj (Opposite.op X) → EquivariantPerm P G X act := fun X g =>
    ⟨fun Y f => perm Y (G.map f.op g), by
      constructor
      · intro Y Z f r p
        show P.map r.op (act Y p (G.map f.op g)) = act Z (P.map r.op p) (G.map (r ≫ f).op g)
        rw [hnat, hGcomp]
      · intro Y f p k
        show act Y (act Y p k) (G.map f.op g) = act Y (act Y p (G.map f.op g)) k
        rw [hmul, hmul, hcomm]⟩
  have key : ∀ (Y : C) (F : Equiv.Perm (P.obj (Opposite.op Y)))
      (_ : ∀ p g, F (act Y p g) = act Y (F p) g) (a : G.obj (Opposite.op Y))
      (p : P.obj (Opposite.op Y)), act Y p a = F p → ∀ p', act Y p' a = F p' := by
    intro Y F hF a p hp p'
    obtain ⟨k, hk, -⟩ := htors Y p p'
    subst hk
    rw [hF, ← hp, hmul, hmul, hcomm]
  have inj : ∀ X, Function.Injective (toE X) := by
    intro X g g' h
    obtain ⟨S, hS, hSne⟩ := hloc X
    have hval : ∀ Z (r : Z ⟶ X), S r → G.map r.op g = G.map r.op g' := by
      intro Z r hr
      obtain ⟨p⟩ := hSne Z r hr
      have h1 : act Z p (G.map r.op g) = act Z p (G.map r.op g') :=
        congrArg (fun F : EquivariantPerm P G X act => F.val Z r p) h
      obtain ⟨k, -, hk⟩ := htors Z p (act Z p (G.map r.op g))
      exact (hk _ rfl).trans (hk _ h1.symm).symm
    obtain ⟨g0, -, huniq⟩ := hGsh X S hS (fun Z r _ => G.map r.op g)
      (fun Z W r t _ _ => (hGcomp r t g).symm)
    exact (huniq g (fun _ _ _ => rfl)).trans
      (huniq g' (fun Z r hr => (hval Z r hr).symm)).symm
  have surj : ∀ X, Function.Surjective (toE X) := by
    intro X F
    obtain ⟨Fv, hF1, hF2⟩ := F
    obtain ⟨S, hS, hSne⟩ := hloc X
    have hex : ∀ Z (r : Z ⟶ X), S r → ∃ a, ∀ p, act Z p a = Fv Z r p := by
      intro Z r hr
      obtain ⟨p⟩ := hSne Z r hr
      obtain ⟨a, ha, -⟩ := htors Z p (Fv Z r p)
      exact ⟨a, key Z (Fv Z r) (hF2 Z r) a p ha⟩
    choose a ha using hex
    have hcompat : ∀ (Z W : C) (r : Z ⟶ X) (t : W ⟶ Z) (hr : S r) (ht : S (t ≫ r)),
        G.map t.op (a Z r hr) = a W (t ≫ r) ht := by
      intro Z W r t hr ht
      obtain ⟨p⟩ := hSne Z r hr
      obtain ⟨k, -, hk⟩ := htors W (P.map t.op p) (Fv W (t ≫ r) (P.map t.op p))
      refine (hk _ ?_).trans (hk _ (ha W (t ≫ r) ht _)).symm
      show act W (P.map t.op p) (G.map t.op (a Z r hr)) = Fv W (t ≫ r) (P.map t.op p)
      rw [← hnat, ha Z r hr p, hF1]
    obtain ⟨g, hg, -⟩ := hGsh X S hS a hcompat
    refine ⟨g, Subtype.ext ?_⟩
    funext Y f
    apply Equiv.ext
    intro p
    show act Y p (G.map f.op g) = Fv Y f p
    apply hPsep Y (S.pullback f) (J.pullback_stable f hS)
    intro Z r hr
    have hr' : S (r ≫ f) := hr
    rw [hnat, ← hGcomp, hg Z (r ≫ f) hr', ha, hF1]
  refine ⟨fun X => Equiv.ofBijective (toE X) ⟨inj X, surj X⟩, ?_⟩
  intro X Y r Z f g h p
  refine ⟨rfl, ?_, ?_⟩
  · show act Z p (G.map (f ≫ r).op g) = act Z p (G.map f.op (G.map r.op g))
    rw [hGcomp]
  · show act Z p (G.map (f ≫ r).op (g * h)) =
      act Z (act Z p (G.map (f ≫ r).op h)) (G.map (f ≫ r).op g)
    rw [hmul, map_mul, hcomm]
