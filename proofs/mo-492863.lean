import OMAStatements.S_mo_492863

open OMA.S_mo_492863 CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_492863

universe u

def leftRegular (G : Type u) [Group G] : Action (Type u) G where
  V := G
  ρ :=
    { toFun := fun g => TypeCat.ofHom (fun h => g * h)
      map_one' := ConcreteCategory.hom_ext _ _ (fun h => one_mul h)
      map_mul' := fun g₁ g₂ => ConcreteCategory.hom_ext _ _ (fun h => mul_assoc g₁ g₂ h) }

def orbitHom {G : Type u} [Group G] {X : Action (Type u) G} (x : X.V) :
    leftRegular G ⟶ X where
  hom := TypeCat.ofHom (fun g => X.ρ g x)
  comm := fun g => by
    ext h
    let h' : G := h
    change X.ρ (g * h') x = X.ρ g (X.ρ h' x)
    rw [map_mul]
    rfl

def emptyAction (G : Type u) [Group G] : Action (Type u) G where
  V := PEmpty
  ρ := 1

lemma ρ_inv_mul {G : Type u} [Group G] (X : Action (Type u) G) (g : G) (x : X.V) :
    X.ρ g⁻¹ (X.ρ g x) = x := by
  have h : (X.ρ g ≫ X.ρ g⁻¹) x = (𝟙 X.V) x := by
    rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact h

lemma ρ_mul_inv {G : Type u} [Group G] (X : Action (Type u) G) (g : G) (x : X.V) :
    X.ρ g (X.ρ g⁻¹ x) = x := by
  have h : (X.ρ g⁻¹ ≫ X.ρ g) x = (𝟙 X.V) x := by
    rw [← End.mul_def, ← map_mul, mul_inv_cancel, map_one]
    rfl
  exact h

lemma hom_ρ {G : Type u} [Group G] {X Y : Action (Type u) G} (f : X ⟶ Y) (g : G) (x : X.V) :
    f.hom (X.ρ g x) = Y.ρ g (f.hom x) := by
  exact congrArg (fun k => k x) (f.comm g)

end OMA.P_mo_492863

theorem OMA.solution : type_of% @OMA.S_mo_492863.main := by
  intro G _ X Y f
  constructor
  · intro h Z p hmono
    have hempty : IsEmpty Z.V := by
      refine ⟨fun z => ?_⟩
      obtain ⟨x₁, x₂, hne, hx₁, hx₂⟩ := h (p.hom z)
      let q₁ : OMA.P_mo_492863.leftRegular G ⟶ X := OMA.P_mo_492863.orbitHom x₁
      let q₂ : OMA.P_mo_492863.leftRegular G ⟶ X := OMA.P_mo_492863.orbitHom x₂
      let r : OMA.P_mo_492863.leftRegular G ⟶ Z := OMA.P_mo_492863.orbitHom z
      have hcomm₁ : q₁ ≫ f = r ≫ p := by
        ext g
        let g' : G := g
        change f.hom (X.ρ g' x₁) = p.hom (Z.ρ g' z)
        rw [OMA.P_mo_492863.hom_ρ, OMA.P_mo_492863.hom_ρ, hx₁]
      have hcomm₂ : q₂ ≫ f = r ≫ p := by
        ext g
        let g' : G := g
        change f.hom (X.ρ g' x₂) = p.hom (Z.ρ g' z)
        rw [OMA.P_mo_492863.hom_ρ, OMA.P_mo_492863.hom_ρ, hx₂]
      let a₁ : OMA.P_mo_492863.leftRegular G ⟶ pullback f p := pullback.lift q₁ r hcomm₁
      let a₂ : OMA.P_mo_492863.leftRegular G ⟶ pullback f p := pullback.lift q₂ r hcomm₂
      have hsnd : a₁ ≫ pullback.snd f p = a₂ ≫ pullback.snd f p := by
        dsimp only [a₁, a₂]
        rw [pullback.lift_snd, pullback.lift_snd]
      have ha : a₁ = a₂ := (cancel_mono (pullback.snd f p)).mp hsnd
      have hfst : q₁ = q₂ := by
        have h' := congrArg (fun k => k ≫ pullback.fst f p) ha
        dsimp only [a₁, a₂] at h'
        rwa [pullback.lift_fst, pullback.lift_fst] at h'
      have h1 : q₁.hom (1 : G) = q₂.hom (1 : G) := congrArg (fun k => k.hom (1 : G)) hfst
      change X.ρ 1 x₁ = X.ρ 1 x₂ at h1
      rw [Action.ρ_one] at h1
      exact hne h1
    refine ⟨IsInitial.ofUniqueHom (fun W => ?_) (fun W m => ?_)⟩
    · refine ⟨TypeCat.ofHom (fun z => hempty.elim z), fun g => ?_⟩
      ext z
      exact hempty.elim z
    · ext z
      exact hempty.elim z
  · intro h y
    by_contra hnot
    have huniq : ∀ x₁ x₂ : X.V, f.hom x₁ = y → f.hom x₂ = y → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂
      by_contra hne
      exact hnot ⟨x₁, x₂, hne, hx₁, hx₂⟩
    let Z := OMA.P_mo_492863.leftRegular G
    let p : Z ⟶ Y := OMA.P_mo_492863.orbitHom y
    have hmono : Mono (pullback.snd f p) := by
      refine ⟨fun {W} u v huv => ?_⟩
      apply pullback.hom_ext
      · ext w
        have hgw : (u ≫ pullback.snd f p).hom w = (v ≫ pullback.snd f p).hom w :=
          congrArg (fun k => k.hom w) huv
        set g : G := (u ≫ pullback.snd f p).hom w
        set x₁ : X.V := (u ≫ pullback.fst f p).hom w
        set x₂ : X.V := (v ≫ pullback.fst f p).hom w
        have hcond₁ : f.hom x₁ = Y.ρ g y := by
          have hc := congrArg (fun k => (u ≫ k).hom w) (pullback.condition (f := f) (g := p))
          rw [← Category.assoc, ← Category.assoc] at hc
          exact hc
        have hcond₂ : f.hom x₂ = Y.ρ g y := by
          have hc := congrArg (fun k => (v ≫ k).hom w) (pullback.condition (f := f) (g := p))
          rw [← Category.assoc, ← Category.assoc] at hc
          change f.hom x₂ = Y.ρ ((v ≫ pullback.snd f p).hom w) y at hc
          rw [← hgw] at hc
          exact hc
        have hf₁ : f.hom (X.ρ g⁻¹ x₁) = y := by
          rw [OMA.P_mo_492863.hom_ρ, hcond₁, OMA.P_mo_492863.ρ_inv_mul]
        have hf₂ : f.hom (X.ρ g⁻¹ x₂) = y := by
          rw [OMA.P_mo_492863.hom_ρ, hcond₂, OMA.P_mo_492863.ρ_inv_mul]
        have hinv : X.ρ g⁻¹ x₁ = X.ρ g⁻¹ x₂ := huniq _ _ hf₁ hf₂
        have := congrArg (fun x => X.ρ g x) hinv
        rw [OMA.P_mo_492863.ρ_mul_inv, OMA.P_mo_492863.ρ_mul_inv] at this
        exact this
      · exact huv
    obtain ⟨hZ⟩ := h Z p hmono
    exact ((hZ.to (OMA.P_mo_492863.emptyAction G)).hom (1 : G)).elim
