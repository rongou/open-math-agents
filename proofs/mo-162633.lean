import OMAStatements.S_mo_162633

open OMA.S_mo_162633

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_162633

abbrev pF : Discrete Bool ⥤ Discrete (Fin 3) :=
  Discrete.functor fun b => (⟨if b then 0 else 2⟩ : Discrete (Fin 3))

abbrev iF : Discrete Bool ⥤ Discrete (Fin 3) :=
  Discrete.functor fun b => (⟨if b then 0 else 1⟩ : Discrete (Fin 3))

lemma pres : PreservesFiniteLimits pF := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j⟩⟩
  · exfalso
    let s : Cone K :=
      { pt := ⟨!c.pt.as⟩
        π := { app := fun j => (IsEmpty.false j).elim
               naturality := fun j => (IsEmpty.false j).elim } }
    have h : (!c.pt.as) = c.pt.as := Discrete.eq_of_hom (hc.lift s)
    generalize c.pt.as = b at h
    cases b <;> simp at h
  · exact ⟨
      { lift := fun s => s.π.app j ≫
          pF.map (Discrete.eqToHom (Discrete.eq_of_hom (c.π.app j)).symm)
        fac := fun _ _ => Subsingleton.elim _ _
        uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

lemma iFull : iF.Full :=
  ⟨fun {X Y} f => ⟨Discrete.eqToHom (by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    have h := Discrete.eq_of_hom f
    cases x <;> cases y <;> simp_all), Subsingleton.elim _ _⟩⟩

lemma iFaithful : iF.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

lemma key (Y : Comma pF iF) : Y.left.as = true ∧ Y.right.as = true := by
  obtain ⟨⟨l⟩, ⟨r⟩, f⟩ := Y
  have h := Discrete.eq_of_hom f
  cases l <;> cases r <;> simp_all

def T : Comma pF iF := ⟨⟨true⟩, ⟨true⟩, 𝟙 _⟩

def hT : IsTerminal T :=
  IsTerminal.ofUniqueHom
    (fun Y => ⟨Discrete.eqToHom (by simp [T, (key Y).1]),
      Discrete.eqToHom (by simp [T, (key Y).2]),
      Subsingleton.elim _ _⟩)
    (fun _ _ => CommaMorphism.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end OMA.P_mo_162633

open OMA.P_mo_162633 in
theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro h
  have h1 := h (Discrete Bool) (Discrete (Fin 3)) (Discrete Bool) pF iF pres iFull iFaithful
  have h2 := hT.isTerminalObj (Comma.snd pF iF)
  have h3 := Discrete.eq_of_hom (h2.from (⟨false⟩ : Discrete Bool))
  simp [T] at h3
