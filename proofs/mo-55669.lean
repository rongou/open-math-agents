import OMAStatements.S_mo_55669

open OMA.S_mo_55669

namespace OMA.P_mo_55669

/-! ## Part 1: Cast and 2-Isomorphism Helpers -/

private theorem cast2_rfl (B : Strict2Cat) {x y : B.Obj} {f g : B.Hom1 x y}
    (α : B.Hom2 f g) : cast2 B rfl rfl α = α := rfl

private theorem cast2_trans (B : Strict2Cat) {x y : B.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : B.Hom1 x y}
    (hf1 : f₁ = f₂) (hf2 : f₂ = f₃) (hg1 : g₁ = g₂) (hg2 : g₂ = g₃)
    (α : B.Hom2 f₁ g₁) :
    cast2 B hf2 hg2 (cast2 B hf1 hg1 α) = cast2 B (hf1.trans hf2) (hg1.trans hg2) α := by
  cases hf1; cases hf2; cases hg1; cases hg2; rfl

private theorem cast2_id2 (B : Strict2Cat) {x y : B.Obj} {f g : B.Hom1 x y}
    (h : f = g) : cast2 B h h (B.id2 f) = B.id2 g := by
  cases h; rfl

private theorem cast2_vcomp (B : Strict2Cat) {x y : B.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : B.Hom1 x y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (β : B.Hom2 g₁ h₁) (α : B.Hom2 f₁ g₁) :
    cast2 B hf hh (B.vcomp β α) = B.vcomp (cast2 B hg hh β) (cast2 B hf hg α) := by
  cases hf; cases hg; cases hh; rfl

private theorem cast2_eq_iff (B : Strict2Cat) {x y : B.Obj}
    {f₁ f₂ g₁ g₂ : B.Hom1 x y} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (α : B.Hom2 f₁ g₁) (β : B.Hom2 f₂ g₂) :
    cast2 B hf hg α = β ↔ α = cast2 B hf.symm hg.symm β := by
  cases hf; cases hg; rfl

private theorem lwhisker_cast2 (B : Strict2Cat) {x y z : B.Obj} (g : B.Hom1 y z)
    {f₁ f₂ f₃ f₄ : B.Hom1 x y} (h1 : f₁ = f₂) (h2 : f₃ = f₄) (α : B.Hom2 f₁ f₃) :
    B.lwhisker g (cast2 B h1 h2 α) =
      cast2 B (congrArg (B.comp1 g) h1) (congrArg (B.comp1 g) h2) (B.lwhisker g α) := by
  cases h1; cases h2; rfl

private theorem rwhisker_cast2 (B : Strict2Cat) {x y z : B.Obj}
    {g₁ g₂ g₃ g₄ : B.Hom1 y z} (h1 : g₁ = g₂) (h2 : g₃ = g₄) (β : B.Hom2 g₁ g₃)
    (f : B.Hom1 x y) :
    B.rwhisker (cast2 B h1 h2 β) f =
      cast2 B (congrArg (fun u => B.comp1 u f) h1) (congrArg (fun u => B.comp1 u f) h2)
        (B.rwhisker β f) := by
  cases h1; cases h2; rfl

private theorem isIso2_cast2 (B : Strict2Cat) {x y : B.Obj} {f₁ f₂ g₁ g₂ : B.Hom1 x y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) {α : B.Hom2 f₁ g₁} (h : IsIso2 B α) :
    IsIso2 B (cast2 B hf hg α) := by
  cases hf; cases hg; exact h

private theorem isIso2_rwhisker (B : Strict2Cat) {x y z : B.Obj}
    {g₁ g₂ : B.Hom1 y z} {β : B.Hom2 g₁ g₂} (f : B.Hom1 x y) (h : IsIso2 B β) :
    IsIso2 B (B.rwhisker β f) := by
  rcases h with ⟨α, h1, h2⟩
  refine ⟨B.rwhisker α f, ?_, ?_⟩
  · rw [← B.rwhisker_vcomp, h1, B.rwhisker_id2]
  · rw [← B.rwhisker_vcomp, h2, B.rwhisker_id2]

private theorem vcomp_cancel_right_of_iso (B : Strict2Cat) {x y : B.Obj}
    {f g h : B.Hom1 x y} {α : B.Hom2 f g} {β₁ β₂ : B.Hom2 g h}
    (hiso : IsIso2 B α) (heq : B.vcomp β₁ α = B.vcomp β₂ α) : β₁ = β₂ := by
  rcases hiso with ⟨αi, _, hri⟩
  have := congrArg (fun t => B.vcomp t αi) heq
  rw [B.vcomp_assoc, B.vcomp_assoc, hri, B.vcomp_id2, B.vcomp_id2] at this
  exact this

/-! ## Part 2: Inner 2-Horn Filling -/

private theorem inner_horn_filler (B : Strict2Cat) : HasInner2HornFiller B := by
  intro x y z f g
  exact ⟨B.comp1 g f, ⟨⟨B.id2 (B.comp1 g f)⟩⟩⟩

/-! ## Part 3: Left Adjoints ↔ Stable Universal `Λ²₀` Fillers -/

private theorem isUniversalOuter2Horn0_of_eq (B : Strict2Cat) {x y z : B.Obj}
    {f : B.Hom1 x y} {h₁ h₂ : B.Hom1 x z} {g₁ g₂ : B.Hom1 y z}
    {α₁ : B.Hom2 (B.comp1 g₁ f) h₁} {α₂ : B.Hom2 (B.comp1 g₂ f) h₂}
    (hh : h₁ = h₂) (hg : g₁ = g₂)
    (hα : cast2 B (congrArg (fun u => B.comp1 u f) hg) hh α₁ = α₂)
    (hu : IsUniversalOuter2Horn0 B f h₁ g₁ α₁) :
    IsUniversalOuter2Horn0 B f h₂ g₂ α₂ := by
  cases hh; cases hg; cases hα; exact hu

private theorem adj_universal0 (B : Strict2Cat) {x y z : B.Obj}
    {l : B.Hom1 y x} {f : B.Hom1 x y} (adj : Adjunction B l f) (h : B.Hom1 x z) :
    IsUniversalOuter2Horn0 B f h (B.comp1 h l)
      (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit)) := by
  intro k β
  let γ0 : B.Hom2 k (B.comp1 h l) :=
    B.vcomp (B.rwhisker β l)
      (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit))
  refine ⟨γ0, ?_, ?_⟩
  · dsimp only
    have hstep1 :
        B.vcomp
          (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit))
          (B.rwhisker γ0 f) =
        B.vcomp
          (B.vcomp
            (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit))
            (B.rwhisker (B.rwhisker β l) f))
          (B.rwhisker
            (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit)) f) := by
      rw [B.rwhisker_vcomp, B.vcomp_assoc]
    rw [hstep1]
    have hnat :
        B.vcomp
          (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit))
          (B.rwhisker (B.rwhisker β l) f) =
        B.vcomp β
          (cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_id1 (B.comp1 k f))
            (B.lwhisker (B.comp1 k f) adj.counit)) := by
      have hrw : cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_assoc h l f).symm
          (B.rwhisker β (B.comp1 l f)) = B.rwhisker (B.rwhisker β l) f :=
        B.rwhisker_comp1 β l f
      rw [← hrw]
      have hcast :
          B.vcomp
            (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit))
            (cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_assoc h l f).symm
              (B.rwhisker β (B.comp1 l f))) =
          cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_id1 h)
            (B.vcomp (B.lwhisker h adj.counit) (B.rwhisker β (B.comp1 l f))) := by
        rw [cast2_vcomp]
      rw [hcast, B.interchange, cast2_vcomp B (B.comp1_assoc (B.comp1 k f) l f).symm
        (B.comp1_id1 (B.comp1 k f)) (B.comp1_id1 h)]
      have hrid : cast2 B (B.comp1_id1 (B.comp1 k f)) (B.comp1_id1 h) (B.rwhisker β (B.id1 x)) = β :=
        B.rwhisker_id1 β
      rw [hrid]
    rw [hnat, B.vcomp_assoc]
    have htri :
        B.vcomp
          (cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_id1 (B.comp1 k f))
            (B.lwhisker (B.comp1 k f) adj.counit))
          (B.rwhisker
            (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit)) f) =
        B.id2 (B.comp1 k f) := by
      rw [rwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc k (B.id1 y) f) (B.comp1_assoc k (B.comp1 f l) f)
          (B.rwhisker (B.lwhisker k adj.unit) f) = B.lwhisker k (B.rwhisker adj.unit f) :=
        B.whisker_assoc k adj.unit f
      have hmid_eq : B.comp1 k (B.comp1 (B.comp1 f l) f) = B.comp1 (B.comp1 (B.comp1 k f) l) f :=
        (B.comp1_assoc k (B.comp1 f l) f).symm.trans
          (congrArg (fun u => B.comp1 u f) (B.comp1_assoc k f l).symm)
      have hw' :
          cast2 B (congrArg (fun u => B.comp1 u f) (B.comp1_id1 k))
            (congrArg (fun u => B.comp1 u f) (B.comp1_assoc k f l).symm)
            (B.rwhisker (B.lwhisker k adj.unit) f) =
          cast2 B rfl hmid_eq
            (B.lwhisker k (cast2 B (B.id1_comp1 f) rfl (B.rwhisker adj.unit f))) := by
        rw [lwhisker_cast2, ← hw, cast2_trans, cast2_trans]
      have hlc : cast2 B (B.comp1_assoc k f (B.comp1 l f)) (B.comp1_assoc k f (B.id1 x))
          (B.lwhisker (B.comp1 k f) adj.counit) = B.lwhisker k (B.lwhisker f adj.counit) :=
        B.lwhisker_comp1 k f adj.counit
      have hlc' :
          cast2 B (B.comp1_assoc (B.comp1 k f) l f).symm (B.comp1_id1 (B.comp1 k f))
            (B.lwhisker (B.comp1 k f) adj.counit) =
          cast2 B hmid_eq rfl
            (B.lwhisker k (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f adj.counit))) := by
        rw [lwhisker_cast2, ← hlc, cast2_trans, cast2_trans]
      rw [hw', hlc']
      have hmid :
          B.vcomp
            (cast2 B hmid_eq rfl
              (B.lwhisker k (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f adj.counit))))
            (cast2 B rfl hmid_eq
              (B.lwhisker k (cast2 B (B.id1_comp1 f) rfl (B.rwhisker adj.unit f)))) =
          B.lwhisker k
            (B.vcomp
              (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f adj.counit))
              (cast2 B (B.id1_comp1 f) rfl (B.rwhisker adj.unit f))) := by
        rw [← cast2_vcomp B rfl hmid_eq rfl, ← B.lwhisker_vcomp]
        rfl
      rw [hmid, adj.right_triangle, B.lwhisker_id2]
    rw [htri, B.vcomp_id2]
  · intro γ hγ
    subst hγ
    change γ = B.vcomp
      (B.rwhisker
        (B.vcomp (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit))
          (B.rwhisker γ f)) l)
      (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit))
    rw [B.rwhisker_vcomp, B.vcomp_assoc]
    have hnat2 :
        B.vcomp (B.rwhisker (B.rwhisker γ f) l)
          (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit)) =
        B.vcomp
          (cast2 B (B.comp1_id1 (B.comp1 h l)) (B.comp1_assoc (B.comp1 h l) f l).symm
            (B.lwhisker (B.comp1 h l) adj.unit))
          γ := by
      have hrw : cast2 B (B.comp1_assoc k f l).symm (B.comp1_assoc (B.comp1 h l) f l).symm
          (B.rwhisker γ (B.comp1 f l)) = B.rwhisker (B.rwhisker γ f) l :=
        B.rwhisker_comp1 γ f l
      rw [← hrw]
      have hcast :
          B.vcomp
            (cast2 B (B.comp1_assoc k f l).symm (B.comp1_assoc (B.comp1 h l) f l).symm
              (B.rwhisker γ (B.comp1 f l)))
            (cast2 B (B.comp1_id1 k) (B.comp1_assoc k f l).symm (B.lwhisker k adj.unit)) =
          cast2 B (B.comp1_id1 k) (B.comp1_assoc (B.comp1 h l) f l).symm
            (B.vcomp (B.rwhisker γ (B.comp1 f l)) (B.lwhisker k adj.unit)) := by
        rw [cast2_vcomp]
      rw [hcast, ← B.interchange, cast2_vcomp B (B.comp1_id1 k) (B.comp1_id1 (B.comp1 h l))
        (B.comp1_assoc (B.comp1 h l) f l).symm]
      have hrid : cast2 B (B.comp1_id1 k) (B.comp1_id1 (B.comp1 h l)) (B.rwhisker γ (B.id1 y)) = γ :=
        B.rwhisker_id1 γ
      rw [hrid]
    rw [hnat2, ← B.vcomp_assoc]
    have htri1 :
        B.vcomp
          (B.rwhisker
            (cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit)) l)
          (cast2 B (B.comp1_id1 (B.comp1 h l)) (B.comp1_assoc (B.comp1 h l) f l).symm
            (B.lwhisker (B.comp1 h l) adj.unit)) =
        B.id2 (B.comp1 h l) := by
      rw [rwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc h (B.comp1 l f) l) (B.comp1_assoc h (B.id1 x) l)
          (B.rwhisker (B.lwhisker h adj.counit) l) = B.lwhisker h (B.rwhisker adj.counit l) :=
        B.whisker_assoc h adj.counit l
      have hlc : cast2 B (B.comp1_assoc h l (B.id1 y)) (B.comp1_assoc h l (B.comp1 f l))
          (B.lwhisker (B.comp1 h l) adj.unit) = B.lwhisker h (B.lwhisker l adj.unit) :=
        B.lwhisker_comp1 h l adj.unit
      have hmid_eq : B.comp1 h (B.comp1 l (B.comp1 f l)) = B.comp1 (B.comp1 (B.comp1 h l) f) l :=
        ((B.comp1_assoc h l (B.comp1 f l)).symm.trans (B.comp1_assoc (B.comp1 h l) f l).symm)
      have hleft :
          cast2 B (congrArg (fun u => B.comp1 u l) (B.comp1_assoc h l f).symm)
            (congrArg (fun u => B.comp1 u l) (B.comp1_id1 h))
            (B.rwhisker (B.lwhisker h adj.counit) l) =
          cast2 B hmid_eq rfl
            (B.lwhisker h (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker adj.counit l))) := by
        rw [lwhisker_cast2, cast2_trans]
        have h1 : B.rwhisker (B.lwhisker h adj.counit) l =
            cast2 B (B.comp1_assoc h (B.comp1 l f) l).symm (B.comp1_assoc h (B.id1 x) l).symm
              (B.lwhisker h (B.rwhisker adj.counit l)) :=
          (cast2_eq_iff B _ _ _ _).mp hw
        rw [h1, cast2_trans]
      have hright :
          cast2 B (B.comp1_id1 (B.comp1 h l)) (B.comp1_assoc (B.comp1 h l) f l).symm
            (B.lwhisker (B.comp1 h l) adj.unit) =
          cast2 B rfl hmid_eq
            (B.lwhisker h (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l adj.unit))) := by
        rw [lwhisker_cast2, cast2_trans]
        have h2 : B.lwhisker (B.comp1 h l) adj.unit =
            cast2 B (B.comp1_assoc h l (B.id1 y)).symm (B.comp1_assoc h l (B.comp1 f l)).symm
              (B.lwhisker h (B.lwhisker l adj.unit)) :=
          (cast2_eq_iff B _ _ _ _).mp hlc
        rw [h2, cast2_trans]
      rw [hleft, hright, ← cast2_vcomp B rfl hmid_eq rfl, ← B.lwhisker_vcomp, adj.left_triangle,
        B.lwhisker_id2]
      rfl
    rw [htri1, B.id2_vcomp]

private theorem leftAdjoints_to_stableUniversal0 (B : Strict2Cat)
    (hL : HasLeftAdjoints B) : HasStableUniversalOuter2Horn0 B := by
  intro x y z f h
  rcases hL f with ⟨⟨l, adj⟩⟩
  refine ⟨B.comp1 h l,
    cast2 B (B.comp1_assoc h l f).symm (B.comp1_id1 h) (B.lwhisker h adj.counit), ?_⟩
  intro w p
  refine isUniversalOuter2Horn0_of_eq B rfl (B.comp1_assoc p h l) ?_
    (adj_universal0 B adj (B.comp1 p h))
  rw [lwhisker_cast2, cast2_trans, cast2_trans]
  have hlc : cast2 B (B.comp1_assoc p h (B.comp1 l f)) (B.comp1_assoc p h (B.id1 x))
      (B.lwhisker (B.comp1 p h) adj.counit) = B.lwhisker p (B.lwhisker h adj.counit) :=
    B.lwhisker_comp1 p h adj.counit
  have hlc' : B.lwhisker (B.comp1 p h) adj.counit =
      cast2 B (B.comp1_assoc p h (B.comp1 l f)).symm (B.comp1_assoc p h (B.id1 x)).symm
        (B.lwhisker p (B.lwhisker h adj.counit)) :=
    (cast2_eq_iff B _ _ _ _).mp hlc
  rw [hlc', cast2_trans]

private theorem stableUniversal0_to_leftAdjoints (B : Strict2Cat)
    (hU : HasStableUniversalOuter2Horn0 B) : HasLeftAdjoints B := by
  intro x y f
  rcases hU f (B.id1 x) with ⟨l, ε, hstab⟩
  have hu0 : IsUniversalOuter2Horn0 B f (B.id1 x) l ε := by
    refine isUniversalOuter2Horn0_of_eq B (B.id1_comp1 (B.id1 x)) (B.id1_comp1 l) ?_
      (hstab x (B.id1 x))
    rw [cast2_trans]
    exact B.lwhisker_id1 ε
  have huf := hstab y f
  let β : B.Hom2 (B.comp1 (B.id1 y) f) (B.comp1 f (B.id1 x)) :=
    cast2 B (B.id1_comp1 f).symm (B.comp1_id1 f).symm (B.id2 f)
  rcases huf (B.id1 y) β with ⟨η, hη, _⟩
  have hrt :
      B.vcomp
        (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
        (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)) = B.id2 f := by
    have h1 := congrArg (cast2 B (B.id1_comp1 f) (B.comp1_id1 f)) hη
    rw [cast2_vcomp B (B.id1_comp1 f) rfl (B.comp1_id1 f), cast2_trans, cast2_trans] at h1
    exact h1
  have hlt :
      B.vcomp
        (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker ε l))
        (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l η)) = B.id2 l := by
    rcases hu0 l ε with ⟨γu, _, huniq⟩
    have hid : B.vcomp ε (B.rwhisker (B.id2 l) f) = ε := by
      rw [B.rwhisker_id2, B.vcomp_id2]
    have hlhs :
        B.vcomp ε
          (B.rwhisker
            (B.vcomp
              (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker ε l))
              (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l η))) f) = ε := by
      rw [B.rwhisker_vcomp, ← B.vcomp_assoc]
      have h1 :
          B.vcomp ε
            (B.rwhisker (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker ε l)) f) =
          B.vcomp ε
            (cast2 B (B.comp1_assoc l (B.comp1 f l) f).symm rfl
              (B.lwhisker l (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε)))) := by
        rw [rwhisker_cast2, lwhisker_cast2, cast2_trans]
        have hrw : cast2 B (B.comp1_assoc (B.comp1 l f) l f).symm (B.comp1_assoc (B.id1 x) l f).symm
            (B.rwhisker ε (B.comp1 l f)) = B.rwhisker (B.rwhisker ε l) f :=
          B.rwhisker_comp1 ε l f
        rw [← hrw, cast2_trans]
        have hlc : cast2 B (B.comp1_assoc l f (B.comp1 l f)) (B.comp1_assoc l f (B.id1 x))
            (B.lwhisker (B.comp1 l f) ε) = B.lwhisker l (B.lwhisker f ε) :=
          B.lwhisker_comp1 l f ε
        rw [← hlc, cast2_trans]
        have hint := B.interchange ε ε
        have hleft_eq :
            B.vcomp ε
              (cast2 B
                ((B.comp1_assoc (B.comp1 l f) l f).symm.trans
                  (congrArg (fun u => B.comp1 u f) (B.comp1_assoc l f l)))
                ((B.comp1_assoc (B.id1 x) l f).symm.trans
                  (congrArg (fun u => B.comp1 u f) (B.id1_comp1 l)))
                (B.rwhisker ε (B.comp1 l f))) =
            cast2 B
              ((B.comp1_assoc (B.comp1 l f) l f).symm.trans
                (congrArg (fun u => B.comp1 u f) (B.comp1_assoc l f l)))
              (B.id1_comp1 (B.id1 x))
              (B.vcomp (B.lwhisker (B.id1 x) ε) (B.rwhisker ε (B.comp1 l f))) := by
          rw [cast2_vcomp B _ (B.id1_comp1 (B.comp1 l f)) (B.id1_comp1 (B.id1 x))]
          have hlid : cast2 B (B.id1_comp1 (B.comp1 l f)) (B.id1_comp1 (B.id1 x))
              (B.lwhisker (B.id1 x) ε) = ε := B.lwhisker_id1 ε
          rw [hlid]
        have hright_eq :
            B.vcomp ε
              (cast2 B
                ((B.comp1_assoc l f (B.comp1 l f)).trans
                  ((congrArg (B.comp1 l) (B.comp1_assoc f l f).symm).trans
                    (B.comp1_assoc l (B.comp1 f l) f).symm))
                ((B.comp1_assoc l f (B.id1 x)).trans
                  ((congrArg (B.comp1 l) (B.comp1_id1 f)).trans rfl))
                (B.lwhisker (B.comp1 l f) ε)) =
            cast2 B
              ((B.comp1_assoc l f (B.comp1 l f)).trans
                ((congrArg (B.comp1 l) (B.comp1_assoc f l f).symm).trans
                  (B.comp1_assoc l (B.comp1 f l) f).symm))
              (B.comp1_id1 (B.id1 x))
              (B.vcomp (B.rwhisker ε (B.id1 x)) (B.lwhisker (B.comp1 l f) ε)) := by
          rw [cast2_vcomp B _ (B.comp1_id1 (B.comp1 l f)) (B.comp1_id1 (B.id1 x))]
          have hrid : cast2 B (B.comp1_id1 (B.comp1 l f)) (B.comp1_id1 (B.id1 x))
              (B.rwhisker ε (B.id1 x)) = ε := B.rwhisker_id1 ε
          rw [hrid]
        rw [hleft_eq, hright_eq, hint]
      rw [h1, B.vcomp_assoc]
      rw [rwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc l (B.id1 y) f) (B.comp1_assoc l (B.comp1 f l) f)
          (B.rwhisker (B.lwhisker l η) f) = B.lwhisker l (B.rwhisker η f) :=
        B.whisker_assoc l η f
      have hw' :
          cast2 B (congrArg (fun u => B.comp1 u f) (B.comp1_id1 l))
            (congrArg (fun u => B.comp1 u f) rfl)
            (B.rwhisker (B.lwhisker l η) f) =
          cast2 B rfl (B.comp1_assoc l (B.comp1 f l) f).symm
            (B.lwhisker l (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f))) := by
        rw [lwhisker_cast2, ← hw, cast2_trans, cast2_trans]
      rw [hw']
      have hmid :
          B.vcomp
            (cast2 B (B.comp1_assoc l (B.comp1 f l) f).symm rfl
              (B.lwhisker l (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))))
            (cast2 B rfl (B.comp1_assoc l (B.comp1 f l) f).symm
              (B.lwhisker l (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)))) =
          B.lwhisker l
            (B.vcomp
              (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
              (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f))) := by
        rw [← cast2_vcomp B rfl (B.comp1_assoc l (B.comp1 f l) f).symm rfl,
          ← B.lwhisker_vcomp]
        rfl
      rw [hmid, hrt, B.lwhisker_id2, B.vcomp_id2]
    exact (huniq _ hlhs).trans (huniq _ hid).symm
  exact ⟨⟨l, ⟨η, ε, hlt, hrt⟩⟩⟩

/-! ## Part 4: Right Adjoints ↔ Stable Universal `Λ²₂` Fillers -/

private theorem isUniversalOuter2Horn2_of_eq (B : Strict2Cat) {x y z : B.Obj}
    {g : B.Hom1 y z} {h₁ h₂ : B.Hom1 x z} {f₁ f₂ : B.Hom1 x y}
    {α₁ : B.Hom2 (B.comp1 g f₁) h₁} {α₂ : B.Hom2 (B.comp1 g f₂) h₂}
    (hh : h₁ = h₂) (hf : f₁ = f₂)
    (hα : cast2 B (congrArg (B.comp1 g) hf) hh α₁ = α₂)
    (hu : IsUniversalOuter2Horn2 B g h₁ f₁ α₁) :
    IsUniversalOuter2Horn2 B g h₂ f₂ α₂ := by
  cases hh; cases hf; cases hα; exact hu

private theorem adj_universal2 (B : Strict2Cat) {x y z : B.Obj}
    {g : B.Hom1 y z} {r : B.Hom1 z y} (adj : Adjunction B g r) (h : B.Hom1 x z) :
    IsUniversalOuter2Horn2 B g h (B.comp1 r h)
      (cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h)) := by
  intro k β
  let γ0 : B.Hom2 k (B.comp1 r h) :=
    B.vcomp (B.lwhisker r β)
      (cast2 B (B.id1_comp1 k) (B.comp1_assoc r g k) (B.rwhisker adj.unit k))
  refine ⟨γ0, ?_, ?_⟩
  · dsimp only
    rw [B.lwhisker_vcomp, ← B.vcomp_assoc]
    have hnat :
        B.vcomp
          (cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h))
          (B.lwhisker g (B.lwhisker r β)) =
        B.vcomp β
          (cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.id1_comp1 (B.comp1 g k))
            (B.rwhisker adj.counit (B.comp1 g k))) := by
      have hlc : cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.comp1_assoc g r h)
          (B.lwhisker (B.comp1 g r) β) = B.lwhisker g (B.lwhisker r β) :=
        B.lwhisker_comp1 g r β
      rw [← hlc]
      have hcast :
          B.vcomp
            (cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h))
            (cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.comp1_assoc g r h)
              (B.lwhisker (B.comp1 g r) β)) =
          cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.id1_comp1 h)
            (B.vcomp (B.rwhisker adj.counit h) (B.lwhisker (B.comp1 g r) β)) := by
        rw [cast2_vcomp]
      rw [hcast, ← B.interchange, cast2_vcomp B (B.comp1_assoc g r (B.comp1 g k))
        (B.id1_comp1 (B.comp1 g k)) (B.id1_comp1 h)]
      have hlid : cast2 B (B.id1_comp1 (B.comp1 g k)) (B.id1_comp1 h) (B.lwhisker (B.id1 z) β) = β :=
        B.lwhisker_id1 β
      rw [hlid]
    rw [hnat, B.vcomp_assoc]
    have htri :
        B.vcomp
          (cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.id1_comp1 (B.comp1 g k))
            (B.rwhisker adj.counit (B.comp1 g k)))
          (B.lwhisker g
            (cast2 B (B.id1_comp1 k) (B.comp1_assoc r g k) (B.rwhisker adj.unit k))) =
        B.id2 (B.comp1 g k) := by
      rw [lwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc g (B.id1 y) k) (B.comp1_assoc g (B.comp1 r g) k)
          (B.rwhisker (B.lwhisker g adj.unit) k) = B.lwhisker g (B.rwhisker adj.unit k) :=
        B.whisker_assoc g adj.unit k
      have hrw : cast2 B (B.comp1_assoc (B.comp1 g r) g k).symm (B.comp1_assoc (B.id1 z) g k).symm
          (B.rwhisker adj.counit (B.comp1 g k)) = B.rwhisker (B.rwhisker adj.counit g) k :=
        B.rwhisker_comp1 adj.counit g k
      have hmid_eq : B.comp1 (B.comp1 g (B.comp1 r g)) k = B.comp1 g (B.comp1 r (B.comp1 g k)) :=
        (B.comp1_assoc g (B.comp1 r g) k).trans (congrArg (B.comp1 g) (B.comp1_assoc r g k))
      have hleft :
          cast2 B (B.comp1_assoc g r (B.comp1 g k)) (B.id1_comp1 (B.comp1 g k))
            (B.rwhisker adj.counit (B.comp1 g k)) =
          cast2 B hmid_eq rfl
            (B.rwhisker (cast2 B (B.comp1_assoc g r g) (B.id1_comp1 g) (B.rwhisker adj.counit g)) k) := by
        rw [rwhisker_cast2, cast2_trans]
        have h1 : B.rwhisker adj.counit (B.comp1 g k) =
            cast2 B (B.comp1_assoc (B.comp1 g r) g k) (B.comp1_assoc (B.id1 z) g k)
              (B.rwhisker (B.rwhisker adj.counit g) k) :=
          (cast2_eq_iff B _ _ _ _).mp hrw
        rw [h1, cast2_trans]
      have hright :
          cast2 B (congrArg (B.comp1 g) (B.id1_comp1 k)) (congrArg (B.comp1 g) (B.comp1_assoc r g k))
            (B.lwhisker g (B.rwhisker adj.unit k)) =
          cast2 B rfl hmid_eq
            (B.rwhisker (cast2 B (B.comp1_id1 g) rfl (B.lwhisker g adj.unit)) k) := by
        rw [rwhisker_cast2, cast2_trans, ← hw, cast2_trans]
      rw [hleft, hright, ← cast2_vcomp B rfl hmid_eq rfl, ← B.rwhisker_vcomp, adj.left_triangle,
        B.rwhisker_id2]
      rfl
    rw [htri, B.vcomp_id2]
  · intro γ hγ
    subst hγ
    change γ = B.vcomp
      (B.lwhisker r
        (B.vcomp (cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h))
          (B.lwhisker g γ)))
      (cast2 B (B.id1_comp1 k) (B.comp1_assoc r g k) (B.rwhisker adj.unit k))
    rw [B.lwhisker_vcomp, B.vcomp_assoc]
    have hnat2 :
        B.vcomp (B.lwhisker r (B.lwhisker g γ))
          (cast2 B (B.id1_comp1 k) (B.comp1_assoc r g k) (B.rwhisker adj.unit k)) =
        B.vcomp
          (cast2 B (B.id1_comp1 (B.comp1 r h)) (B.comp1_assoc r g (B.comp1 r h))
            (B.rwhisker adj.unit (B.comp1 r h)))
          γ := by
      have hlc : cast2 B (B.comp1_assoc r g k) (B.comp1_assoc r g (B.comp1 r h))
          (B.lwhisker (B.comp1 r g) γ) = B.lwhisker r (B.lwhisker g γ) :=
        B.lwhisker_comp1 r g γ
      rw [← hlc]
      have hcast :
          B.vcomp
            (cast2 B (B.comp1_assoc r g k) (B.comp1_assoc r g (B.comp1 r h))
              (B.lwhisker (B.comp1 r g) γ))
            (cast2 B (B.id1_comp1 k) (B.comp1_assoc r g k) (B.rwhisker adj.unit k)) =
          cast2 B (B.id1_comp1 k) (B.comp1_assoc r g (B.comp1 r h))
            (B.vcomp (B.lwhisker (B.comp1 r g) γ) (B.rwhisker adj.unit k)) := by
        rw [cast2_vcomp]
      rw [hcast, B.interchange, cast2_vcomp B (B.id1_comp1 k) (B.id1_comp1 (B.comp1 r h))
        (B.comp1_assoc r g (B.comp1 r h))]
      have hlid : cast2 B (B.id1_comp1 k) (B.id1_comp1 (B.comp1 r h)) (B.lwhisker (B.id1 y) γ) = γ :=
        B.lwhisker_id1 γ
      rw [hlid]
    rw [hnat2, ← B.vcomp_assoc]
    have htri2 :
        B.vcomp
          (B.lwhisker r
            (cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h)))
          (cast2 B (B.id1_comp1 (B.comp1 r h)) (B.comp1_assoc r g (B.comp1 r h))
            (B.rwhisker adj.unit (B.comp1 r h))) =
        B.id2 (B.comp1 r h) := by
      rw [lwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc r (B.comp1 g r) h) (B.comp1_assoc r (B.id1 z) h)
          (B.rwhisker (B.lwhisker r adj.counit) h) = B.lwhisker r (B.rwhisker adj.counit h) :=
        B.whisker_assoc r adj.counit h
      have hrw : cast2 B (B.comp1_assoc (B.id1 y) r h).symm (B.comp1_assoc (B.comp1 r g) r h).symm
          (B.rwhisker adj.unit (B.comp1 r h)) = B.rwhisker (B.rwhisker adj.unit r) h :=
        B.rwhisker_comp1 adj.unit r h
      have hmid_eq : B.comp1 (B.comp1 (B.comp1 r g) r) h = B.comp1 r (B.comp1 g (B.comp1 r h)) :=
        (B.comp1_assoc (B.comp1 r g) r h).trans (B.comp1_assoc r g (B.comp1 r h))
      have hleft :
          cast2 B (congrArg (B.comp1 r) (B.comp1_assoc g r h))
            (congrArg (B.comp1 r) (B.id1_comp1 h))
            (B.lwhisker r (B.rwhisker adj.counit h)) =
          cast2 B hmid_eq rfl
            (B.rwhisker
              (cast2 B (B.comp1_assoc r g r).symm (B.comp1_id1 r) (B.lwhisker r adj.counit)) h) := by
        rw [rwhisker_cast2, cast2_trans, ← hw, cast2_trans]
      have hright :
          cast2 B (B.id1_comp1 (B.comp1 r h)) (B.comp1_assoc r g (B.comp1 r h))
            (B.rwhisker adj.unit (B.comp1 r h)) =
          cast2 B rfl hmid_eq
            (B.rwhisker (cast2 B (B.id1_comp1 r) rfl (B.rwhisker adj.unit r)) h) := by
        rw [rwhisker_cast2, cast2_trans]
        have h2 : B.rwhisker adj.unit (B.comp1 r h) =
            cast2 B (B.comp1_assoc (B.id1 y) r h) (B.comp1_assoc (B.comp1 r g) r h)
              (B.rwhisker (B.rwhisker adj.unit r) h) :=
          (cast2_eq_iff B _ _ _ _).mp hrw
        rw [h2, cast2_trans]
      rw [hleft, hright, ← cast2_vcomp B rfl hmid_eq rfl, ← B.rwhisker_vcomp, adj.right_triangle,
        B.rwhisker_id2]
      rfl
    rw [htri2, B.id2_vcomp]

private theorem rightAdjoints_to_stableUniversal2 (B : Strict2Cat)
    (hR : HasRightAdjoints B) : HasStableUniversalOuter2Horn2 B := by
  intro x y z g h
  rcases hR g with ⟨⟨r, adj⟩⟩
  refine ⟨B.comp1 r h,
    cast2 B (B.comp1_assoc g r h) (B.id1_comp1 h) (B.rwhisker adj.counit h), ?_⟩
  intro w q
  refine isUniversalOuter2Horn2_of_eq B rfl (B.comp1_assoc r h q).symm ?_
    (adj_universal2 B adj (B.comp1 h q))
  rw [rwhisker_cast2, cast2_trans, cast2_trans]
  have hrw : cast2 B (B.comp1_assoc (B.comp1 g r) h q).symm (B.comp1_assoc (B.id1 z) h q).symm
      (B.rwhisker adj.counit (B.comp1 h q)) = B.rwhisker (B.rwhisker adj.counit h) q :=
    B.rwhisker_comp1 adj.counit h q
  have hrw' : B.rwhisker adj.counit (B.comp1 h q) =
      cast2 B (B.comp1_assoc (B.comp1 g r) h q) (B.comp1_assoc (B.id1 z) h q)
        (B.rwhisker (B.rwhisker adj.counit h) q) :=
    (cast2_eq_iff B _ _ _ _).mp hrw
  rw [hrw', cast2_trans]

private theorem stableUniversal2_to_rightAdjoints (B : Strict2Cat)
    (hU : HasStableUniversalOuter2Horn2 B) : HasRightAdjoints B := by
  intro y z g
  rcases hU g (B.id1 z) with ⟨r, ε, hstab⟩
  have hu2 : IsUniversalOuter2Horn2 B g (B.id1 z) r ε := by
    refine isUniversalOuter2Horn2_of_eq B (B.comp1_id1 (B.id1 z)) (B.comp1_id1 r) ?_
      (hstab z (B.id1 z))
    rw [cast2_trans]
    exact B.rwhisker_id1 ε
  have hug := hstab y g
  let β : B.Hom2 (B.comp1 g (B.id1 y)) (B.comp1 (B.id1 z) g) :=
    cast2 B (B.comp1_id1 g).symm (B.id1_comp1 g).symm (B.id2 g)
  rcases hug (B.id1 y) β with ⟨η, hη, _⟩
  have hlt :
      B.vcomp
        (cast2 B (B.comp1_assoc g r g) (B.id1_comp1 g) (B.rwhisker ε g))
        (cast2 B (B.comp1_id1 g) rfl (B.lwhisker g η)) = B.id2 g := by
    have h1 := congrArg (cast2 B (B.comp1_id1 g) (B.id1_comp1 g)) hη
    rw [cast2_vcomp B (B.comp1_id1 g) rfl (B.id1_comp1 g), cast2_trans, cast2_trans] at h1
    exact h1
  have hrt :
      B.vcomp
        (cast2 B (B.comp1_assoc r g r).symm (B.comp1_id1 r) (B.lwhisker r ε))
        (cast2 B (B.id1_comp1 r) rfl (B.rwhisker η r)) = B.id2 r := by
    rcases hu2 r ε with ⟨γu, _, huniq⟩
    have hid : B.vcomp ε (B.lwhisker g (B.id2 r)) = ε := by
      rw [B.lwhisker_id2, B.vcomp_id2]
    have hlhs :
        B.vcomp ε
          (B.lwhisker g
            (B.vcomp
              (cast2 B (B.comp1_assoc r g r).symm (B.comp1_id1 r) (B.lwhisker r ε))
              (cast2 B (B.id1_comp1 r) rfl (B.rwhisker η r)))) = ε := by
      rw [B.lwhisker_vcomp, ← B.vcomp_assoc]
      have h1 :
          B.vcomp ε
            (B.lwhisker g (cast2 B (B.comp1_assoc r g r).symm (B.comp1_id1 r) (B.lwhisker r ε))) =
          B.vcomp ε
            (cast2 B (B.comp1_assoc g (B.comp1 r g) r) rfl
              (B.rwhisker (cast2 B (B.comp1_assoc g r g) (B.id1_comp1 g) (B.rwhisker ε g)) r)) := by
        rw [lwhisker_cast2, rwhisker_cast2, cast2_trans]
        have hlc : cast2 B (B.comp1_assoc g r (B.comp1 g r)) (B.comp1_assoc g r (B.id1 z))
            (B.lwhisker (B.comp1 g r) ε) = B.lwhisker g (B.lwhisker r ε) :=
          B.lwhisker_comp1 g r ε
        rw [← hlc, cast2_trans]
        have hrw : cast2 B (B.comp1_assoc (B.comp1 g r) g r).symm (B.comp1_assoc (B.id1 z) g r).symm
            (B.rwhisker ε (B.comp1 g r)) = B.rwhisker (B.rwhisker ε g) r :=
          B.rwhisker_comp1 ε g r
        rw [← hrw, cast2_trans]
        have hint := B.interchange ε ε
        have hleft_eq :
            B.vcomp ε
              (cast2 B
                ((B.comp1_assoc g r (B.comp1 g r)).trans
                  (congrArg (B.comp1 g) (B.comp1_assoc r g r).symm))
                ((B.comp1_assoc g r (B.id1 z)).trans (congrArg (B.comp1 g) (B.comp1_id1 r)))
                (B.lwhisker (B.comp1 g r) ε)) =
            cast2 B
              ((B.comp1_assoc g r (B.comp1 g r)).trans
                (congrArg (B.comp1 g) (B.comp1_assoc r g r).symm))
              (B.comp1_id1 (B.id1 z))
              (B.vcomp (B.rwhisker ε (B.id1 z)) (B.lwhisker (B.comp1 g r) ε)) := by
          rw [cast2_vcomp B _ (B.comp1_id1 (B.comp1 g r)) (B.comp1_id1 (B.id1 z))]
          have hrid : cast2 B (B.comp1_id1 (B.comp1 g r)) (B.comp1_id1 (B.id1 z))
              (B.rwhisker ε (B.id1 z)) = ε := B.rwhisker_id1 ε
          rw [hrid]
        have hright_eq :
            B.vcomp ε
              (cast2 B
                ((B.comp1_assoc (B.comp1 g r) g r).symm.trans
                  ((congrArg (fun u => B.comp1 u r) (B.comp1_assoc g r g)).trans
                    (B.comp1_assoc g (B.comp1 r g) r)))
                ((B.comp1_assoc (B.id1 z) g r).symm.trans
                  ((congrArg (fun u => B.comp1 u r) (B.id1_comp1 g)).trans rfl))
                (B.rwhisker ε (B.comp1 g r))) =
            cast2 B
              ((B.comp1_assoc (B.comp1 g r) g r).symm.trans
                ((congrArg (fun u => B.comp1 u r) (B.comp1_assoc g r g)).trans
                  (B.comp1_assoc g (B.comp1 r g) r)))
              (B.id1_comp1 (B.id1 z))
              (B.vcomp (B.lwhisker (B.id1 z) ε) (B.rwhisker ε (B.comp1 g r))) := by
          rw [cast2_vcomp B _ (B.id1_comp1 (B.comp1 g r)) (B.id1_comp1 (B.id1 z))]
          have hlid : cast2 B (B.id1_comp1 (B.comp1 g r)) (B.id1_comp1 (B.id1 z))
              (B.lwhisker (B.id1 z) ε) = ε := B.lwhisker_id1 ε
          rw [hlid]
        rw [hleft_eq, hright_eq, hint]
      rw [h1, B.vcomp_assoc]
      rw [lwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc g (B.id1 y) r) (B.comp1_assoc g (B.comp1 r g) r)
          (B.rwhisker (B.lwhisker g η) r) = B.lwhisker g (B.rwhisker η r) :=
        B.whisker_assoc g η r
      have hw' :
          cast2 B (congrArg (B.comp1 g) (B.id1_comp1 r)) (congrArg (B.comp1 g) rfl)
            (B.lwhisker g (B.rwhisker η r)) =
          cast2 B rfl (B.comp1_assoc g (B.comp1 r g) r)
            (B.rwhisker (cast2 B (B.comp1_id1 g) rfl (B.lwhisker g η)) r) := by
        rw [rwhisker_cast2, ← hw, cast2_trans, cast2_trans]
      rw [hw']
      have hmid :
          B.vcomp
            (cast2 B (B.comp1_assoc g (B.comp1 r g) r) rfl
              (B.rwhisker (cast2 B (B.comp1_assoc g r g) (B.id1_comp1 g) (B.rwhisker ε g)) r))
            (cast2 B rfl (B.comp1_assoc g (B.comp1 r g) r)
              (B.rwhisker (cast2 B (B.comp1_id1 g) rfl (B.lwhisker g η)) r)) =
          B.rwhisker
            (B.vcomp
              (cast2 B (B.comp1_assoc g r g) (B.id1_comp1 g) (B.rwhisker ε g))
              (cast2 B (B.comp1_id1 g) rfl (B.lwhisker g η))) r := by
        rw [← cast2_vcomp B rfl (B.comp1_assoc g (B.comp1 r g) r) rfl,
          ← B.rwhisker_vcomp]
        rfl
      rw [hmid, hlt, B.rwhisker_id2, B.vcomp_id2]
    exact (huniq _ hlhs).trans (huniq _ hid).symm
  exact ⟨⟨r, ⟨η, ε, hlt, hrt⟩⟩⟩

/-! ## Part 5: 2-Groupoid / Kan Complex Collapse for `(2,1)`-Categories -/

private theorem invert_adjunction (B : Strict2Cat) {x y : B.Obj}
    {l : B.Hom1 y x} {r : B.Hom1 x y} (adj : Adjunction B l r)
    (hunit : IsIso2 B adj.unit) (hcounit : IsIso2 B adj.counit) :
    Nonempty (Adjunction B r l) := by
  rcases hunit with ⟨ηi, _, hηr⟩
  rcases hcounit with ⟨εi, _, hεr⟩
  have hlt :
      B.vcomp
        (cast2 B (B.comp1_assoc r l r) (B.id1_comp1 r) (B.rwhisker ηi r))
        (cast2 B (B.comp1_id1 r) rfl (B.lwhisker r εi)) = B.id2 r := by
    have hcancel_l :
        B.vcomp
          (cast2 B (B.comp1_assoc r l r).symm (B.comp1_id1 r) (B.lwhisker r adj.counit))
          (cast2 B (B.comp1_id1 r) (B.comp1_assoc r l r).symm (B.lwhisker r εi)) = B.id2 r := by
      rw [← cast2_vcomp B (B.comp1_id1 r) (B.comp1_assoc r l r).symm (B.comp1_id1 r),
        ← B.lwhisker_vcomp, hεr, B.lwhisker_id2]
      exact cast2_id2 B _
    have hcancel_r :
        B.vcomp
          (cast2 B (B.id1_comp1 r) rfl (B.rwhisker adj.unit r))
          (cast2 B (B.comp1_assoc r l r) (B.id1_comp1 r) (B.rwhisker ηi r)) =
        cast2 B (B.comp1_assoc r l r) rfl (B.id2 (B.comp1 (B.comp1 r l) r)) := by
      rw [← cast2_vcomp B (B.comp1_assoc r l r) (B.id1_comp1 r) rfl,
        ← B.rwhisker_vcomp, hηr, B.rwhisker_id2]
    have hmid_id :
        B.vcomp
          (cast2 B (B.comp1_assoc r l r) rfl (B.id2 (B.comp1 (B.comp1 r l) r)))
          (cast2 B (B.comp1_id1 r) rfl (B.lwhisker r εi)) =
        cast2 B (B.comp1_id1 r) (B.comp1_assoc r l r).symm (B.lwhisker r εi) := by
      have hcast := cast2_vcomp B (B.comp1_id1 r) (B.comp1_assoc r l r) rfl
        (B.id2 (B.comp1 (B.comp1 r l) r))
        (cast2 B rfl (B.comp1_assoc r l r).symm (B.lwhisker r εi))
      rw [B.id2_vcomp, cast2_trans] at hcast
      rw [cast2_trans] at hcast
      exact hcast.symm
    have hstep :
        B.vcomp
          (cast2 B (B.comp1_assoc r l r).symm (B.comp1_id1 r) (B.lwhisker r adj.counit))
          (B.vcomp
            (cast2 B (B.id1_comp1 r) rfl (B.rwhisker adj.unit r))
            (B.vcomp
              (cast2 B (B.comp1_assoc r l r) (B.id1_comp1 r) (B.rwhisker ηi r))
              (cast2 B (B.comp1_id1 r) rfl (B.lwhisker r εi)))) = B.id2 r := by
      rw [← B.vcomp_assoc (cast2 B (B.id1_comp1 r) rfl (B.rwhisker adj.unit r)),
        hcancel_r, hmid_id, hcancel_l]
    rw [← B.vcomp_assoc, adj.right_triangle, B.id2_vcomp] at hstep
    exact hstep
  have hrt :
      B.vcomp
        (cast2 B (B.comp1_assoc l r l).symm (B.comp1_id1 l) (B.lwhisker l ηi))
        (cast2 B (B.id1_comp1 l) rfl (B.rwhisker εi l)) = B.id2 l := by
    have hcancel_l :
        B.vcomp
          (cast2 B (B.comp1_assoc l r l) (B.id1_comp1 l) (B.rwhisker adj.counit l))
          (cast2 B (B.id1_comp1 l) (B.comp1_assoc l r l) (B.rwhisker εi l)) = B.id2 l := by
      rw [← cast2_vcomp B (B.id1_comp1 l) (B.comp1_assoc l r l) (B.id1_comp1 l),
        ← B.rwhisker_vcomp, hεr, B.rwhisker_id2]
      exact cast2_id2 B _
    have hcancel_r :
        B.vcomp
          (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l adj.unit))
          (cast2 B (B.comp1_assoc l r l).symm (B.comp1_id1 l) (B.lwhisker l ηi)) =
        cast2 B (B.comp1_assoc l r l).symm rfl (B.id2 (B.comp1 l (B.comp1 r l))) := by
      rw [← cast2_vcomp B (B.comp1_assoc l r l).symm (B.comp1_id1 l) rfl,
        ← B.lwhisker_vcomp, hηr, B.lwhisker_id2]
    have hmid_id :
        B.vcomp
          (cast2 B (B.comp1_assoc l r l).symm rfl (B.id2 (B.comp1 l (B.comp1 r l))))
          (cast2 B (B.id1_comp1 l) rfl (B.rwhisker εi l)) =
        cast2 B (B.id1_comp1 l) (B.comp1_assoc l r l) (B.rwhisker εi l) := by
      have hcast := cast2_vcomp B (B.id1_comp1 l) (B.comp1_assoc l r l).symm rfl
        (B.id2 (B.comp1 l (B.comp1 r l)))
        (cast2 B rfl (B.comp1_assoc l r l) (B.rwhisker εi l))
      rw [B.id2_vcomp, cast2_trans] at hcast
      rw [cast2_trans] at hcast
      exact hcast.symm
    have hstep :
        B.vcomp
          (cast2 B (B.comp1_assoc l r l) (B.id1_comp1 l) (B.rwhisker adj.counit l))
          (B.vcomp
            (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l adj.unit))
            (B.vcomp
              (cast2 B (B.comp1_assoc l r l).symm (B.comp1_id1 l) (B.lwhisker l ηi))
              (cast2 B (B.id1_comp1 l) rfl (B.rwhisker εi l)))) = B.id2 l := by
      rw [← B.vcomp_assoc (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l adj.unit)),
        hcancel_r, hmid_id, hcancel_l]
    rw [← B.vcomp_assoc, adj.left_triangle, B.id2_vcomp] at hstep
    exact hstep
  exact ⟨⟨εi, ηi, hlt, hrt⟩⟩

private theorem promote_quasi_equiv (B : Strict2Cat) (hinv : All2CellsInvertible B)
    {x y : B.Obj} (f : B.Hom1 x y) (l : B.Hom1 y x)
    (ε : B.Hom2 (B.comp1 l f) (B.id1 x))
    (η₀ : B.Hom2 (B.id1 y) (B.comp1 f l)) :
    IsAdjointEquiv B f := by
  let β : B.Hom2 f f :=
    B.vcomp
      (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
      (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η₀ f))
  rcases hinv β with ⟨βi, hβl, _⟩
  let η : B.Hom2 (B.id1 y) (B.comp1 f l) := B.vcomp (B.rwhisker βi l) η₀
  have hrt :
      B.vcomp
        (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
        (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)) = B.id2 f := by
    rw [B.rwhisker_vcomp, cast2_vcomp B (B.id1_comp1 f) rfl rfl, ← B.vcomp_assoc]
    have hnat :
        B.vcomp
          (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
          (cast2 B rfl rfl (B.rwhisker (B.rwhisker βi l) f)) =
        B.vcomp βi
          (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε)) := by
      rw [cast2_rfl]
      have hrw : cast2 B (B.comp1_assoc f l f).symm (B.comp1_assoc f l f).symm
          (B.rwhisker βi (B.comp1 l f)) = B.rwhisker (B.rwhisker βi l) f :=
        B.rwhisker_comp1 βi l f
      rw [← hrw]
      have hcast :
          B.vcomp
            (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
            (cast2 B (B.comp1_assoc f l f).symm (B.comp1_assoc f l f).symm
              (B.rwhisker βi (B.comp1 l f))) =
          cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f)
            (B.vcomp (B.lwhisker f ε) (B.rwhisker βi (B.comp1 l f))) := by
        rw [cast2_vcomp]
      rw [hcast, B.interchange, cast2_vcomp B (B.comp1_assoc f l f).symm (B.comp1_id1 f)
        (B.comp1_id1 f)]
      have hrid : cast2 B (B.comp1_id1 f) (B.comp1_id1 f) (B.rwhisker βi (B.id1 x)) = βi :=
        B.rwhisker_id1 βi
      rw [hrid]
    rw [hnat, B.vcomp_assoc]
    exact hβl
  let γ : B.Hom2 l l :=
    B.vcomp
      (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker ε l))
      (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l η))
  have hfγ : B.lwhisker f γ = B.id2 (B.comp1 f l) := by
    apply vcomp_cancel_right_of_iso B (hinv η)
    rw [B.id2_vcomp]
    rw [B.lwhisker_vcomp, B.vcomp_assoc]
    have hstep1 :
        B.vcomp (B.lwhisker f (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l η))) η =
        B.vcomp
          (cast2 B rfl ((B.comp1_assoc (B.comp1 f l) f l).trans (B.comp1_assoc f l (B.comp1 f l)))
            (B.rwhisker (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)) l))
          η := by
      rw [lwhisker_cast2]
      have hlc : cast2 B (B.comp1_assoc f l (B.id1 y)) (B.comp1_assoc f l (B.comp1 f l))
          (B.lwhisker (B.comp1 f l) η) = B.lwhisker f (B.lwhisker l η) :=
        B.lwhisker_comp1 f l η
      rw [← hlc, cast2_trans]
      have hint := B.interchange η η
      have hleft :
          B.vcomp
            (cast2 B ((B.comp1_assoc f l (B.id1 y)).trans (congrArg (B.comp1 f) (B.comp1_id1 l)))
              (B.comp1_assoc f l (B.comp1 f l))
              (B.lwhisker (B.comp1 f l) η))
            η =
          cast2 B (B.id1_comp1 (B.id1 y)) (B.comp1_assoc f l (B.comp1 f l))
            (B.vcomp (B.lwhisker (B.comp1 f l) η) (B.rwhisker η (B.id1 y))) := by
        rw [cast2_vcomp B (B.id1_comp1 (B.id1 y)) (B.comp1_id1 (B.comp1 f l))
          (B.comp1_assoc f l (B.comp1 f l))]
        have hrid : cast2 B (B.id1_comp1 (B.id1 y)) (B.comp1_id1 (B.comp1 f l))
            (B.rwhisker η (B.id1 y)) = η := by
          have := B.rwhisker_id1 η
          exact this
        rw [hrid]
      have hright :
          B.vcomp
            (cast2 B rfl ((B.comp1_assoc (B.comp1 f l) f l).trans (B.comp1_assoc f l (B.comp1 f l)))
              (B.rwhisker (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)) l))
            η =
          cast2 B (B.id1_comp1 (B.id1 y)) (B.comp1_assoc f l (B.comp1 f l))
            (B.vcomp (B.rwhisker η (B.comp1 f l)) (B.lwhisker (B.id1 y) η)) := by
        rw [rwhisker_cast2, cast2_trans]
        have hrw : cast2 B (B.comp1_assoc (B.id1 y) f l).symm (B.comp1_assoc (B.comp1 f l) f l).symm
            (B.rwhisker η (B.comp1 f l)) = B.rwhisker (B.rwhisker η f) l :=
          B.rwhisker_comp1 η f l
        rw [← hrw, cast2_trans]
        rw [cast2_vcomp B (B.id1_comp1 (B.id1 y)) (B.id1_comp1 (B.comp1 f l))
          (B.comp1_assoc f l (B.comp1 f l))]
        have hlid : cast2 B (B.id1_comp1 (B.id1 y)) (B.id1_comp1 (B.comp1 f l))
            (B.lwhisker (B.id1 y) η) = η := B.lwhisker_id1 η
        rw [hlid]
      rw [hleft, hright, hint]
    rw [hstep1, ← B.vcomp_assoc]
    have hstep2 :
        B.vcomp
          (B.lwhisker f (cast2 B (B.comp1_assoc l f l) (B.id1_comp1 l) (B.rwhisker ε l)))
          (cast2 B rfl ((B.comp1_assoc (B.comp1 f l) f l).trans (B.comp1_assoc f l (B.comp1 f l)))
            (B.rwhisker (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f)) l)) =
        B.rwhisker
          (B.vcomp
            (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε))
            (cast2 B (B.id1_comp1 f) rfl (B.rwhisker η f))) l := by
      rw [B.rwhisker_vcomp, lwhisker_cast2]
      have hw : cast2 B (B.comp1_assoc f (B.comp1 l f) l) (B.comp1_assoc f (B.id1 x) l)
          (B.rwhisker (B.lwhisker f ε) l) = B.lwhisker f (B.rwhisker ε l) :=
        B.whisker_assoc f ε l
      have hleft :
          cast2 B (congrArg (B.comp1 f) (B.comp1_assoc l f l))
            (congrArg (B.comp1 f) (B.id1_comp1 l))
            (B.lwhisker f (B.rwhisker ε l)) =
          cast2 B ((B.comp1_assoc (B.comp1 f l) f l).trans (B.comp1_assoc f l (B.comp1 f l))) rfl
            (B.rwhisker (cast2 B (B.comp1_assoc f l f).symm (B.comp1_id1 f) (B.lwhisker f ε)) l) := by
        rw [rwhisker_cast2, ← hw, cast2_trans, cast2_trans]
      rw [hleft, ← cast2_vcomp B rfl ((B.comp1_assoc (B.comp1 f l) f l).trans (B.comp1_assoc f l (B.comp1 f l))) rfl, ← B.rwhisker_vcomp]
      rfl
    rw [hstep2, hrt, B.rwhisker_id2, B.id2_vcomp]
  have hlt : γ = B.id2 l := by
    have hlfg : B.lwhisker (B.comp1 l f) γ = B.id2 (B.comp1 (B.comp1 l f) l) := by
      have hlc : cast2 B (B.comp1_assoc l f l) (B.comp1_assoc l f l)
          (B.lwhisker (B.comp1 l f) γ) = B.lwhisker l (B.lwhisker f γ) :=
        B.lwhisker_comp1 l f γ
      have h1 : B.lwhisker (B.comp1 l f) γ =
          cast2 B (B.comp1_assoc l f l).symm (B.comp1_assoc l f l).symm
            (B.lwhisker l (B.lwhisker f γ)) :=
        (cast2_eq_iff B _ _ _ _).mp hlc
      rw [h1, hfγ, B.lwhisker_id2]
      exact cast2_id2 B _
    have hint := B.interchange ε γ
    rw [hlfg, B.vcomp_id2] at hint
    have h4 :
        B.vcomp
          (cast2 B (B.id1_comp1 l) (B.id1_comp1 l) (B.lwhisker (B.id1 x) γ))
          (cast2 B rfl (B.id1_comp1 l) (B.rwhisker ε l)) =
        cast2 B rfl (B.id1_comp1 l) (B.rwhisker ε l) := by
      rw [← cast2_vcomp B rfl (B.id1_comp1 l) (B.id1_comp1 l), hint]
    have hlid : cast2 B (B.id1_comp1 l) (B.id1_comp1 l) (B.lwhisker (B.id1 x) γ) = γ :=
      B.lwhisker_id1 γ
    rw [hlid] at h4
    apply vcomp_cancel_right_of_iso B (isIso2_cast2 B rfl (B.id1_comp1 l) (isIso2_rwhisker B l (hinv ε)))
    rw [B.id2_vcomp]
    exact h4
  exact ⟨l, ⟨η, ε, hlt, hrt⟩, hinv η, hinv ε⟩

private theorem twoGroupoid_collapse (B : Strict2Cat) (hinv : All2CellsInvertible B) :
    (HasAdjoints B ↔ IsTwoGroupoid B) ∧
    (IsTwoGroupoid B ↔ (HasInvertibleOuter2Horn0 B ∧ HasInvertibleOuter2Horn2 B)) := by
  have h1 : HasAdjoints B ↔ IsTwoGroupoid B := by
    constructor
    · intro ⟨hL, _⟩
      refine ⟨hinv, ?_⟩
      intro x y f
      rcases hL f with ⟨⟨l, adj⟩⟩
      exact ⟨l, adj, hinv adj.unit, hinv adj.counit⟩
    · intro ⟨_, heq⟩
      constructor
      · intro x y f
        rcases heq f with ⟨g, adj, _, _⟩
        exact ⟨⟨g, adj⟩⟩
      · intro x y f
        rcases heq f with ⟨g, adj, hu, hc⟩
        rcases invert_adjunction B adj hu hc with ⟨adj'⟩
        exact ⟨⟨g, adj'⟩⟩
  refine ⟨h1, ?_⟩
  constructor
  · intro h2g
    have ⟨hL, hR⟩ := h1.mpr h2g
    constructor
    · intro x y z f h
      rcases leftAdjoints_to_stableUniversal0 B hL f h with ⟨g, α, _⟩
      exact ⟨g, α, hinv α⟩
    · intro x y z g h
      rcases rightAdjoints_to_stableUniversal2 B hR g h with ⟨f, α, _⟩
      exact ⟨f, α, hinv α⟩
  · intro ⟨h0, h2⟩
    refine ⟨hinv, ?_⟩
    intro x y f
    rcases h0 f (B.id1 x) with ⟨l, ε, _⟩
    rcases h2 f (B.id1 y) with ⟨r, α, hα⟩
    rcases hα with ⟨αi, _, _⟩
    let lr : B.Hom2 l r :=
      B.vcomp
        (cast2 B (B.comp1_assoc l f r) (B.id1_comp1 r) (B.rwhisker ε r))
        (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l αi))
    rcases hinv lr with ⟨rl, _, _⟩
    let η₀ : B.Hom2 (B.id1 y) (B.comp1 f l) :=
      B.vcomp (B.lwhisker f rl) αi
    exact promote_quasi_equiv B hinv f l ε η₀

/-! ## Part 6: Non-Degenerate Positive and Negative Witnesses -/

private theorem monoidEndo_hasAdjoints : HasAdjoints monoidEndo2Cat := by
  have mkAdj : ∀ (f : Bool), Adjunction monoidEndo2Cat (x := ()) (y := ()) f f := by
    intro f
    refine
      { unit := ⟨PLift.up (by cases f <;> rfl), true⟩
        counit := ⟨PLift.up (by cases f <;> rfl), true⟩
        left_triangle := by cases f <;> rfl
        right_triangle := by cases f <;> rfl }
  exact ⟨fun f => ⟨⟨f, mkAdj f⟩⟩, fun f => ⟨⟨f, mkAdj f⟩⟩⟩

private theorem monoidEndo_not_allIso : ¬ All2CellsInvertible monoidEndo2Cat := by
  intro hall
  let bad : monoidEndo2Cat.Hom2 (x := ()) (y := ()) false false := ⟨PLift.up rfl, false⟩
  rcases hall bad with ⟨⟨_, b⟩, h1, _⟩
  have h2 := congrArg Prod.snd h1
  change (b && false) = true at h2
  cases b <;> exact Bool.noConfusion h2

private theorem z2Groupoid_isTwoGroupoid : IsTwoGroupoid z2Groupoid2Cat := by
  have hall : All2CellsInvertible z2Groupoid2Cat := by
    intro x y f g α
    exact ⟨PLift.up α.down.symm, rfl, rfl⟩
  refine ⟨hall, ?_⟩
  intro x y f
  refine ⟨f,
    { unit := PLift.up (by cases f <;> rfl)
      counit := PLift.up (by cases f <;> rfl)
      left_triangle := by cases f <;> rfl
      right_triangle := by cases f <;> rfl },
    hall _, hall _⟩

private theorem walkingArrow_no_horn0 : ¬ HasOuter2Horn0Filler walkingArrow2Cat := by
  intro h0
  let arr : walkingArrow2Cat.Hom1 false true := PLift.up (fun h => Bool.noConfusion h)
  rcases h0 arr (walkingArrow2Cat.id1 false) with ⟨g, _⟩
  exact Bool.noConfusion (g.down rfl)

private theorem walkingArrow_no_horn2 : ¬ HasOuter2Horn2Filler walkingArrow2Cat := by
  intro h2
  let arr : walkingArrow2Cat.Hom1 false true := PLift.up (fun h => Bool.noConfusion h)
  rcases h2 arr (walkingArrow2Cat.id1 true) with ⟨f, _⟩
  exact Bool.noConfusion (f.down rfl)

private theorem walkingArrow_no_leftAdj : ¬ HasLeftAdjoints walkingArrow2Cat := by
  intro hL
  let arr : walkingArrow2Cat.Hom1 false true := PLift.up (fun h => Bool.noConfusion h)
  rcases hL arr with ⟨⟨l, _⟩⟩
  exact Bool.noConfusion (l.down rfl)

private theorem walkingArrow_no_rightAdj : ¬ HasRightAdjoints walkingArrow2Cat := by
  intro hR
  let arr : walkingArrow2Cat.Hom1 false true := PLift.up (fun h => Bool.noConfusion h)
  rcases hR arr with ⟨⟨r, _⟩⟩
  exact Bool.noConfusion (r.down rfl)

end OMA.P_mo_55669

theorem OMA.solution : type_of% @OMA.S_mo_55669.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_55669.inner_horn_filler
  · intro B
    exact ⟨OMA.P_mo_55669.leftAdjoints_to_stableUniversal0 B,
      OMA.P_mo_55669.stableUniversal0_to_leftAdjoints B⟩
  · intro B
    exact ⟨OMA.P_mo_55669.rightAdjoints_to_stableUniversal2 B,
      OMA.P_mo_55669.stableUniversal2_to_rightAdjoints B⟩
  · exact OMA.P_mo_55669.twoGroupoid_collapse
  · have hA := OMA.P_mo_55669.monoidEndo_hasAdjoints
    exact ⟨⟨(), false, true, Bool.noConfusion⟩,
      hA,
      OMA.P_mo_55669.leftAdjoints_to_stableUniversal0 monoidEndo2Cat hA.1,
      OMA.P_mo_55669.rightAdjoints_to_stableUniversal2 monoidEndo2Cat hA.2,
      OMA.P_mo_55669.monoidEndo_not_allIso⟩
  · have h2g := OMA.P_mo_55669.z2Groupoid_isTwoGroupoid
    have hkan := ((OMA.P_mo_55669.twoGroupoid_collapse z2Groupoid2Cat h2g.1).2).mp h2g
    exact ⟨h2g, hkan.1, hkan.2⟩
  · exact ⟨OMA.P_mo_55669.walkingArrow_no_leftAdj,
      OMA.P_mo_55669.walkingArrow_no_rightAdj,
      OMA.P_mo_55669.walkingArrow_no_horn0,
      OMA.P_mo_55669.walkingArrow_no_horn2⟩
