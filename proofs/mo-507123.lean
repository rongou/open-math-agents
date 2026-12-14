import OMAStatements.S_mo_507123

open OMA.S_mo_507123

private def discreteBoolTwoCat : StrictTwoCat where
  Obj := Bool
  Hom a b := PLift (a = b)
  TwoCell f g := PLift (f = g)
  id₁ _ := ⟨rfl⟩
  comp₁ f g := ⟨f.down.trans g.down⟩
  id₂ _ := ⟨rfl⟩
  vcomp α β := ⟨α.down.trans β.down⟩
  hcomp α β := ⟨by cases α with | up h1 => cases β with | up h2 => subst h1; subst h2; rfl⟩
  id₁_comp₁ f := by cases f with | up h => subst h; rfl
  comp₁_id₁ f := by cases f with | up h => subst h; rfl
  comp₁_assoc f g h := by
    cases f with | up h1 => cases g with | up h2 => cases h with | up h3 =>
    subst h1; subst h2; subst h3; rfl
  id₂_vcomp α := by cases α with | up h => subst h; rfl
  vcomp_id₂ α := by cases α with | up h => subst h; rfl
  vcomp_assoc α β γ := by
    cases α with | up h1 => cases β with | up h2 => cases γ with | up h3 =>
    subst h1; subst h2; subst h3; rfl

private def idTwoFunctor (K : StrictTwoCat) : StrictTwoFunctor K K where
  obj a := a
  map₁ f := f
  map₂ α := α
  map₁_id _ := rfl
  map₁_comp _ _ := rfl
  map₂_id _ := rfl
  map₂_vcomp _ _ := rfl

private def idTwoMonad (K : StrictTwoCat) : StrictTwoMonad K where
  T := idTwoFunctor K
  η a := K.id₁ a
  μ a := K.id₁ a
  left_unit a := K.id₁_comp₁ (K.id₁ a)
  right_unit a := K.id₁_comp₁ (K.id₁ a)
  assoc _ := rfl

private def idTwoComonad (K : StrictTwoCat) : StrictTwoComonad K where
  Q := idTwoFunctor K
  ε a := K.id₁ a
  δ a := K.id₁ a
  left_counit a := K.id₁_comp₁ (K.id₁ a)
  right_counit a := K.id₁_comp₁ (K.id₁ a)
  coassoc _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_507123.main := by
  refine ⟨discreteBoolTwoCat, idTwoMonad discreteBoolTwoCat, idTwoComonad discreteBoolTwoCat,
    ?_, ?_, ?_⟩
  · intro ⟨t, ht⟩
    cases t
    · obtain ⟨u⟩ := ht true
      exact Bool.noConfusion u.default.down
    · obtain ⟨u⟩ := ht false
      exact Bool.noConfusion u.default.down
  · intro A B f
    refine ⟨⟨f.hom, ?_⟩, rfl⟩
    exact f.cell.hom.down
  · intro a
    constructor
    · exact ⟨⟨⟨rfl⟩, ⟨rfl⟩, rfl, rfl⟩⟩
    · exact ⟨⟨⟨rfl⟩, ⟨rfl⟩, rfl, rfl⟩⟩
