import OMAStatements.S_mo_387546

namespace OMA

open OMA.S_mo_387546

universe u

section BicatLemmas

variable (B : Bicat.{u})

private theorem vcomp_cancel_left {a b : B.Obj} {f g h : B.Hom a b}
    (e : B.TwoCell f g) (eInv : B.TwoCell g f)
    (hInv : B.vcomp eInv e = B.id2 g)
    {α β : B.TwoCell g h}
    (heq : B.vcomp e α = B.vcomp e β) : α = β := by
  have h1 := congrArg (B.vcomp eInv) heq
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, hInv, B.vcomp_id_left, B.vcomp_id_left] at h1
  exact h1

private theorem vcomp_cancel_right {a b : B.Obj} {f g h : B.Hom a b}
    (e : B.TwoCell g h) (eInv : B.TwoCell h g)
    (hInv : B.vcomp e eInv = B.id2 g)
    {α β : B.TwoCell f g}
    (heq : B.vcomp α e = B.vcomp β e) : α = β := by
  have h1 := congrArg (fun x => B.vcomp x eInv) heq
  rw [B.vcomp_assoc, B.vcomp_assoc, hInv, B.vcomp_id_right, B.vcomp_id_right] at h1
  exact h1

private theorem whiskerL_vcomp {a b c : B.Obj} (g : B.Hom b c)
    {f₁ f₂ f₃ : B.Hom a b} (α₁ : B.TwoCell f₁ f₂) (α₂ : B.TwoCell f₂ f₃) :
    B.hcomp (B.id2 g) (B.vcomp α₁ α₂) =
    B.vcomp (B.hcomp (B.id2 g) α₁) (B.hcomp (B.id2 g) α₂) := by
  rw [← B.hcomp_vcomp, B.vcomp_id_left]

private theorem whiskerR_vcomp {a b c : B.Obj}
    {g₁ g₂ g₃ : B.Hom b c} (β₁ : B.TwoCell g₁ g₂) (β₂ : B.TwoCell g₂ g₃) (f : B.Hom a b) :
    B.hcomp (B.vcomp β₁ β₂) (B.id2 f) =
    B.vcomp (B.hcomp β₁ (B.id2 f)) (B.hcomp β₂ (B.id2 f)) := by
  rw [← B.hcomp_vcomp, B.vcomp_id_left]

private theorem assocInv_nat {a b c d : B.Obj}
    {h₁ h₂ : B.Hom c d} {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (γ : B.TwoCell h₁ h₂) (β : B.TwoCell g₁ g₂) (α : B.TwoCell f₁ f₂) :
    B.vcomp (B.hcomp γ (B.hcomp β α)) (B.assocInv h₂ g₂ f₂) =
    B.vcomp (B.assocInv h₁ g₁ f₁) (B.hcomp (B.hcomp γ β) α) := by
  apply vcomp_cancel_left B (B.assocHom h₁ g₁ f₁) (B.assocInv h₁ g₁ f₁) (B.assoc_inv_hom h₁ g₁ f₁)
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id_left]
  rw [← B.assoc_nat, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id_right]

private theorem whiskerL_id1_inj {a b : B.Obj} {f g : B.Hom a b}
    {α β : B.TwoCell f g}
    (h : B.hcomp (B.id2 (B.id1 b)) α = B.hcomp (B.id2 (B.id1 b)) β) : α = β := by
  have h1 := congrArg (fun x => B.vcomp x (B.lunitHom g)) h
  rw [B.lunit_nat, B.lunit_nat] at h1
  exact vcomp_cancel_left B (B.lunitHom f) (B.lunitInv f) (B.lunit_inv_hom f) h1

private theorem whiskerR_id1_inj {a b : B.Obj} {f g : B.Hom a b}
    {α β : B.TwoCell f g}
    (h : B.hcomp α (B.id2 (B.id1 a)) = B.hcomp β (B.id2 (B.id1 a))) : α = β := by
  have h1 := congrArg (fun x => B.vcomp x (B.runitHom g)) h
  rw [B.runit_nat, B.runit_nat] at h1
  exact vcomp_cancel_left B (B.runitHom f) (B.runitInv f) (B.runit_inv_hom f) h1

/-- Kelly's left unit coherence theorem: `α_{id, g, f} ≫ λ_{g ∘ f} = λ_g * id_f`. -/
private theorem lunit_comp {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.assocHom (B.id1 c) g f) (B.lunitHom (B.comp1 g f)) =
    B.hcomp (B.lunitHom g) (B.id2 f) := by
  apply whiskerL_id1_inj B
  apply vcomp_cancel_left B
    (B.assocHom (B.id1 c) (B.comp1 (B.id1 c) g) f)
    (B.assocInv (B.id1 c) (B.comp1 (B.id1 c) g) f)
    (B.assoc_inv_hom (B.id1 c) (B.comp1 (B.id1 c) g) f)
  apply vcomp_cancel_left B
    (B.hcomp (B.assocHom (B.id1 c) (B.id1 c) g) (B.id2 f))
    (B.hcomp (B.assocInv (B.id1 c) (B.id1 c) g) (B.id2 f))
    (by rw [← whiskerR_vcomp, B.assoc_inv_hom, B.hcomp_id])
  have hpent := B.pentagon (B.id1 c) (B.id1 c) g f
  have h1 := congrArg (fun x => B.vcomp x (B.hcomp (B.id2 (B.id1 c)) (B.lunitHom (B.comp1 g f)))) hpent
  simp only [B.vcomp_assoc] at h1
  rw [← whiskerL_vcomp] at h1
  have hrhs :
      B.vcomp (B.assocHom (B.comp1 (B.id1 c) (B.id1 c)) g f)
        (B.vcomp (B.assocHom (B.id1 c) (B.id1 c) (B.comp1 g f))
          (B.hcomp (B.id2 (B.id1 c)) (B.lunitHom (B.comp1 g f)))) =
      B.vcomp (B.hcomp (B.assocHom (B.id1 c) (B.id1 c) g) (B.id2 f))
        (B.vcomp (B.assocHom (B.id1 c) (B.comp1 (B.id1 c) g) f)
          (B.hcomp (B.id2 (B.id1 c)) (B.hcomp (B.lunitHom g) (B.id2 f)))) := by
    rw [B.triangle (B.id1 c) (B.comp1 g f)]
    rw [← B.hcomp_id g f]
    rw [← B.assoc_nat (B.runitHom (B.id1 c)) (B.id2 g) (B.id2 f)]
    rw [← B.triangle (B.id1 c) g]
    rw [whiskerR_vcomp]
    rw [B.vcomp_assoc]
    rw [B.assoc_nat (B.id2 (B.id1 c)) (B.lunitHom g) (B.id2 f)]
  exact h1.trans hrhs

private theorem lunit_comp_inv {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.assocInv (B.id1 c) g f) (B.hcomp (B.lunitHom g) (B.id2 f)) =
    B.lunitHom (B.comp1 g f) := by
  rw [← lunit_comp B g f, ← B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id_left]

/-- Kelly's right unit coherence theorem: `α_{g, f, id} ≫ (id_g * ρ_f) = ρ_{g ∘ f}`. -/
private theorem runit_comp {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.assocHom g f (B.id1 a)) (B.hcomp (B.id2 g) (B.runitHom f)) =
    B.runitHom (B.comp1 g f) := by
  apply whiskerR_id1_inj B
  apply vcomp_cancel_right B
    (B.assocHom g f (B.id1 a))
    (B.assocInv g f (B.id1 a))
    (B.assoc_hom_inv g f (B.id1 a))
  have hpent := B.pentagon g f (B.id1 a) (B.id1 a)
  have h1 := congrArg
    (fun x => B.vcomp x (B.hcomp (B.id2 g) (B.hcomp (B.id2 f) (B.lunitHom (B.id1 a))))) hpent
  simp only [B.vcomp_assoc] at h1
  have hlhs :
      B.vcomp (B.hcomp (B.assocHom g f (B.id1 a)) (B.id2 (B.id1 a)))
        (B.vcomp (B.assocHom g (B.comp1 f (B.id1 a)) (B.id1 a))
          (B.vcomp (B.hcomp (B.id2 g) (B.assocHom f (B.id1 a) (B.id1 a)))
            (B.hcomp (B.id2 g) (B.hcomp (B.id2 f) (B.lunitHom (B.id1 a)))))) =
      B.vcomp (B.hcomp (B.vcomp (B.assocHom g f (B.id1 a)) (B.hcomp (B.id2 g) (B.runitHom f)))
        (B.id2 (B.id1 a))) (B.assocHom g f (B.id1 a)) := by
    rw [← whiskerL_vcomp, B.triangle f (B.id1 a)]
    rw [← B.assoc_nat (B.id2 g) (B.runitHom f) (B.id2 (B.id1 a))]
    rw [← B.vcomp_assoc, ← whiskerR_vcomp]
  have hrhs :
      B.vcomp (B.assocHom (B.comp1 g f) (B.id1 a) (B.id1 a))
        (B.vcomp (B.assocHom g f (B.comp1 (B.id1 a) (B.id1 a)))
          (B.hcomp (B.id2 g) (B.hcomp (B.id2 f) (B.lunitHom (B.id1 a))))) =
      B.vcomp (B.hcomp (B.runitHom (B.comp1 g f)) (B.id2 (B.id1 a)))
        (B.assocHom g f (B.id1 a)) := by
    rw [← B.assoc_nat (B.id2 g) (B.id2 f) (B.lunitHom (B.id1 a))]
    rw [B.hcomp_id g f]
    rw [← B.vcomp_assoc, B.triangle (B.comp1 g f) (B.id1 a)]
  rw [hlhs, hrhs] at h1
  exact h1

private theorem runit_comp_inv {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.assocInv g f (B.id1 a)) (B.runitHom (B.comp1 g f)) =
    B.hcomp (B.id2 g) (B.runitHom f) := by
  rw [← runit_comp B g f, ← B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id_left]

private theorem triangle_inv {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    B.vcomp (B.assocInv g (B.id1 b) f) (B.hcomp (B.runitHom g) (B.id2 f)) =
    B.hcomp (B.id2 g) (B.lunitHom f) := by
  rw [← B.triangle g f, ← B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id_left]

/-- Canonical 5-fold unit reduction `((((id ∘ u) ∘ id) ∘ v) ∘ id) ⇒ u ∘ v`. -/
private def unpackUnit5 {a b c : B.Obj} (u : B.Hom b c) (v : B.Hom a b) :
    B.TwoCell
      (B.comp1 (B.comp1 (B.comp1 (B.comp1 (B.id1 c) u) (B.id1 b)) v) (B.id1 a))
      (B.comp1 u v) :=
  B.vcomp (B.runitHom _)
    (B.vcomp (B.hcomp (B.runitHom _) (B.id2 v))
      (B.hcomp (B.lunitHom u) (B.id2 v)))

private theorem unpackUnit5_packUnit5 {a b c : B.Obj} (u : B.Hom b c) (v : B.Hom a b) :
    B.vcomp (unpackUnit5 B u v) (packUnit5 B u v) =
    B.id2 (B.comp1 (B.comp1 (B.comp1 (B.comp1 (B.id1 c) u) (B.id1 b)) v) (B.id1 a)) := by
  dsimp [unpackUnit5, packUnit5]
  rw [B.vcomp_assoc, B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.lunitHom u) (B.id2 v)), ← whiskerR_vcomp,
    B.lunit_hom_inv, B.hcomp_id, B.vcomp_id_left]
  rw [← B.vcomp_assoc (B.hcomp (B.runitHom _) (B.id2 v)), ← whiskerR_vcomp,
    B.runit_hom_inv, B.hcomp_id, B.vcomp_id_left]
  exact B.runit_hom_inv _

private theorem packUnit5_unpackUnit5 {a b c : B.Obj} (u : B.Hom b c) (v : B.Hom a b) :
    B.vcomp (packUnit5 B u v) (unpackUnit5 B u v) = B.id2 (B.comp1 u v) := by
  dsimp [unpackUnit5, packUnit5]
  rw [B.vcomp_assoc, B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.runitInv _), B.runit_inv_hom, B.vcomp_id_left]
  rw [← B.vcomp_assoc (B.hcomp (B.runitInv _) (B.id2 v)), ← whiskerR_vcomp,
    B.runit_inv_hom, B.hcomp_id, B.vcomp_id_left]
  rw [← whiskerR_vcomp, B.lunit_inv_hom, B.hcomp_id]

end BicatLemmas

section ModificationCalculus

variable {C D : Bicat.{u}}

private def modComp {H K : PseudofunctorData C D}
    {α β γ : PseudonatData C D H K}
    (m₁ : Modification α β) (m₂ : Modification β γ) : Modification α γ where
  app := fun a => D.vcomp (m₁.app a) (m₂.app a)
  nat := fun f => by
    rw [whiskerL_vcomp, D.vcomp_assoc, m₂.nat f, ← D.vcomp_assoc, m₁.nat f,
      D.vcomp_assoc, ← whiskerR_vcomp]

private def isoModComp {H K : PseudofunctorData C D}
    {α β γ : PseudonatData C D H K}
    (e₁ : IsoModification α β) (e₂ : IsoModification β γ) : IsoModification α γ where
  hom := modComp e₁.hom e₂.hom
  inv := modComp e₂.inv e₁.inv
  hom_inv := fun a => by
    dsimp [modComp]
    rw [D.vcomp_assoc, ← D.vcomp_assoc (e₂.hom.app a), e₂.hom_inv a, D.vcomp_id_left, e₁.hom_inv a]
  inv_hom := fun a => by
    dsimp [modComp]
    rw [D.vcomp_assoc, ← D.vcomp_assoc (e₁.inv.app a), e₁.inv_hom a, D.vcomp_id_left, e₂.inv_hom a]

private def isoModSymm {H K : PseudofunctorData C D}
    {α β : PseudonatData C D H K}
    (e : IsoModification α β) : IsoModification β α where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private theorem mod_ext {H K : PseudofunctorData C D}
    {α β : PseudonatData C D H K}
    {m₁ m₂ : Modification α β}
    (h : ∀ a, m₁.app a = m₂.app a) : m₁ = m₂ := by
  cases m₁ with
  | mk app1 nat1 =>
    cases m₂ with
    | mk app2 nat2 =>
      have happ : app1 = app2 := funext h
      subst happ
      rfl

private theorem isoMod_ext {H K : PseudofunctorData C D}
    {α β : PseudonatData C D H K}
    {e₁ e₂ : IsoModification α β}
    (h : ∀ a, e₁.hom.app a = e₂.hom.app a) : e₁ = e₂ := by
  have hhom : e₁.hom = e₂.hom := mod_ext h
  have hinv : e₁.inv = e₂.inv := by
    apply mod_ext
    intro a
    apply vcomp_cancel_left D (e₁.hom.app a) (e₁.inv.app a) (e₁.inv_hom a)
    rw [e₁.hom_inv a, h a, e₂.hom_inv a]
  cases e₁; cases e₂
  dsimp at hhom hinv
  subst hhom
  subst hinv
  rfl

/-- Naturality of left unit elimination on a pseudonatural transformation `α`. -/
private theorem lunit_pnat_nat {a b c d : D.Obj}
    (kf : D.Hom c d) (hf : D.Hom a b)
    (αa : D.Hom a c) (αb : D.Hom b d)
    (natα : D.TwoCell (D.comp1 kf αa) (D.comp1 αb hf)) :
    D.vcomp (D.hcomp (D.id2 kf) (D.lunitHom αa)) natα =
    D.vcomp
      (D.vcomp (D.assocInv kf (D.id1 c) αa)
        (D.vcomp (D.hcomp (D.vcomp (D.runitHom kf) (D.lunitInv kf)) (D.id2 αa))
          (D.vcomp (D.assocHom (D.id1 d) kf αa)
            (D.vcomp (D.hcomp (D.id2 (D.id1 d)) natα)
              (D.assocInv (D.id1 d) αb hf)))))
      (D.hcomp (D.lunitHom αb) (D.id2 hf)) := by
  simp only [D.vcomp_assoc]
  rw [lunit_comp_inv D αb hf]
  rw [D.lunit_nat natα]
  rw [← D.vcomp_assoc (D.assocHom (D.id1 d) kf αa), lunit_comp D kf αa]
  rw [← D.vcomp_assoc (D.hcomp (D.vcomp (D.runitHom kf) (D.lunitInv kf)) (D.id2 αa))]
  rw [← whiskerR_vcomp, D.vcomp_assoc (D.runitHom kf), D.lunit_inv_hom, D.vcomp_id_right]
  rw [← D.vcomp_assoc (D.assocInv kf (D.id1 c) αa), triangle_inv D kf αa]

/-- Naturality of right unit elimination on a pseudonatural transformation `α`. -/
private theorem runit_pnat_nat {a b c d : D.Obj}
    (kf : D.Hom c d) (hf : D.Hom a b)
    (αa : D.Hom a c) (αb : D.Hom b d)
    (natα : D.TwoCell (D.comp1 kf αa) (D.comp1 αb hf)) :
    D.vcomp (D.hcomp (D.id2 kf) (D.runitHom αa)) natα =
    D.vcomp
      (D.vcomp (D.assocInv kf αa (D.id1 a))
        (D.vcomp (D.hcomp natα (D.id2 (D.id1 a)))
          (D.vcomp (D.assocHom αb hf (D.id1 a))
            (D.vcomp (D.hcomp (D.id2 αb) (D.vcomp (D.runitHom hf) (D.lunitInv hf)))
              (D.assocInv αb (D.id1 b) hf)))))
      (D.hcomp (D.runitHom αb) (D.id2 hf)) := by
  simp only [D.vcomp_assoc]
  rw [triangle_inv D αb hf]
  rw [← whiskerL_vcomp, D.vcomp_assoc (D.runitHom hf), D.lunit_inv_hom, D.vcomp_id_right]
  rw [runit_comp D αb hf]
  rw [D.runit_nat natα]
  rw [← D.vcomp_assoc (D.assocInv kf αa (D.id1 a)), runit_comp_inv D kf αa]

/-- Naturality of right whiskering of a modification 2-cell `m` by a pseudonatural transformation. -/
private theorem whiskerR_pnat_nat {a b c d e f0 : D.Obj}
    (lf : D.Hom e f0) (kf : D.Hom c d) (hf : D.Hom a b)
    (β₁a β₂a : D.Hom c e) (β₁b β₂b : D.Hom d f0)
    (αa : D.Hom a c) (αb : D.Hom b d)
    (natβ₁ : D.TwoCell (D.comp1 lf β₁a) (D.comp1 β₁b kf))
    (natβ₂ : D.TwoCell (D.comp1 lf β₂a) (D.comp1 β₂b kf))
    (natα : D.TwoCell (D.comp1 kf αa) (D.comp1 αb hf))
    (ma : D.TwoCell β₁a β₂a) (mb : D.TwoCell β₁b β₂b)
    (hm : D.vcomp (D.hcomp (D.id2 lf) ma) natβ₂ = D.vcomp natβ₁ (D.hcomp mb (D.id2 kf))) :
    D.vcomp (D.hcomp (D.id2 lf) (D.hcomp ma (D.id2 αa)))
      (D.vcomp (D.assocInv lf β₂a αa)
        (D.vcomp (D.hcomp natβ₂ (D.id2 αa))
          (D.vcomp (D.assocHom β₂b kf αa)
            (D.vcomp (D.hcomp (D.id2 β₂b) natα) (D.assocInv β₂b αb hf))))) =
    D.vcomp
      (D.vcomp (D.assocInv lf β₁a αa)
        (D.vcomp (D.hcomp natβ₁ (D.id2 αa))
          (D.vcomp (D.assocHom β₁b kf αa)
            (D.vcomp (D.hcomp (D.id2 β₁b) natα) (D.assocInv β₁b αb hf)))))
      (D.hcomp (D.hcomp mb (D.id2 αb)) (D.id2 hf)) := by
  simp only [D.vcomp_assoc]
  rw [← D.vcomp_assoc (D.hcomp (D.id2 lf) (D.hcomp ma (D.id2 αa))), assocInv_nat D (D.id2 lf) ma (D.id2 αa)]
  rw [D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp (D.hcomp (D.id2 lf) ma) (D.id2 αa))]
  rw [← whiskerR_vcomp, hm, whiskerR_vcomp, D.vcomp_assoc]
  apply congrArg (D.vcomp (D.assocInv lf β₁a αa))
  apply congrArg (D.vcomp (D.hcomp natβ₁ (D.id2 αa)))
  rw [← D.vcomp_assoc (D.hcomp (D.hcomp mb (D.id2 kf)) (D.id2 αa)), D.assoc_nat mb (D.id2 kf) (D.id2 αa)]
  rw [D.vcomp_assoc]
  apply congrArg (D.vcomp (D.assocHom β₁b kf αa))
  rw [← D.vcomp_assoc (D.hcomp mb (D.hcomp (D.id2 kf) (D.id2 αa))), D.hcomp_id kf αa]
  rw [← D.hcomp_vcomp, D.vcomp_id_right, D.vcomp_id_left]
  have hswap : D.hcomp mb natα = D.vcomp (D.hcomp (D.id2 β₁b) natα) (D.hcomp mb (D.id2 (D.comp1 αb hf))) := by
    rw [← D.hcomp_vcomp, D.vcomp_id_left, D.vcomp_id_right]
  rw [hswap, D.vcomp_assoc]
  apply congrArg (D.vcomp (D.hcomp (D.id2 β₁b) natα))
  rw [← D.hcomp_id αb hf, assocInv_nat D mb (D.id2 αb) (D.id2 hf)]

/-- Pure bicategorical naturality for the 5-fold unit reduction `unpackUnit5`. -/
private theorem unpackUnit5_pnat_nat {a b c d e f0 : D.Obj}
    (lf : D.Hom e f0) (kf : D.Hom c d) (hf : D.Hom a b)
    (ua : D.Hom c e) (ub : D.Hom d f0)
    (va : D.Hom a c) (vb : D.Hom b d)
    (natU : D.TwoCell (D.comp1 lf ua) (D.comp1 ub kf))
    (natV : D.TwoCell (D.comp1 kf va) (D.comp1 vb hf)) :
    let natSimple :=
      D.vcomp (D.assocInv lf ua va)
        (D.vcomp (D.hcomp natU (D.id2 va))
          (D.vcomp (D.assocHom ub kf va)
            (D.vcomp (D.hcomp (D.id2 ub) natV) (D.assocInv ub vb hf))))
    let nat1 :=
      D.vcomp (D.assocInv lf (D.id1 e) ua)
        (D.vcomp (D.hcomp (D.vcomp (D.runitHom lf) (D.lunitInv lf)) (D.id2 ua))
          (D.vcomp (D.assocHom (D.id1 f0) lf ua)
            (D.vcomp (D.hcomp (D.id2 (D.id1 f0)) natU) (D.assocInv (D.id1 f0) ub kf))))
    let nat2 :=
      D.vcomp (D.assocInv lf (D.comp1 (D.id1 e) ua) (D.id1 c))
        (D.vcomp (D.hcomp nat1 (D.id2 (D.id1 c)))
          (D.vcomp (D.assocHom (D.comp1 (D.id1 f0) ub) kf (D.id1 c))
            (D.vcomp (D.hcomp (D.id2 (D.comp1 (D.id1 f0) ub)) (D.vcomp (D.runitHom kf) (D.lunitInv kf)))
              (D.assocInv (D.comp1 (D.id1 f0) ub) (D.id1 d) kf))))
    let nat3 :=
      D.vcomp (D.assocInv lf (D.comp1 (D.comp1 (D.id1 e) ua) (D.id1 c)) va)
        (D.vcomp (D.hcomp nat2 (D.id2 va))
          (D.vcomp (D.assocHom (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) kf va)
            (D.vcomp (D.hcomp (D.id2 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d))) natV)
              (D.assocInv (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb hf))))
    let natFull :=
      D.vcomp (D.assocInv lf (D.comp1 (D.comp1 (D.comp1 (D.id1 e) ua) (D.id1 c)) va) (D.id1 a))
        (D.vcomp (D.hcomp nat3 (D.id2 (D.id1 a)))
          (D.vcomp (D.assocHom (D.comp1 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb) hf (D.id1 a))
            (D.vcomp (D.hcomp (D.id2 (D.comp1 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb))
              (D.vcomp (D.runitHom hf) (D.lunitInv hf)))
              (D.assocInv (D.comp1 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb) (D.id1 b) hf))))
    D.vcomp (D.hcomp (D.id2 lf) (unpackUnit5 D ua va)) natSimple =
    D.vcomp natFull (D.hcomp (unpackUnit5 D ub vb) (D.id2 hf)) := by
  intro natSimple nat1 nat2 nat3 natFull
  dsimp only [unpackUnit5]
  rw [whiskerL_vcomp, whiskerL_vcomp, D.vcomp_assoc, D.vcomp_assoc]
  have hL : D.vcomp (D.hcomp (D.id2 lf) (D.lunitHom ua)) natU =
      D.vcomp nat1 (D.hcomp (D.lunitHom ub) (D.id2 kf)) :=
    lunit_pnat_nat lf kf ua ub natU
  have hW1 := whiskerR_pnat_nat lf kf hf
    (D.comp1 (D.id1 e) ua) ua (D.comp1 (D.id1 f0) ub) ub va vb
    nat1 natU natV (D.lunitHom ua) (D.lunitHom ub) hL
  rw [hW1]
  rw [← D.vcomp_assoc (D.hcomp (D.id2 lf) (D.hcomp (D.runitHom _) (D.id2 va)))]
  have hR1 : D.vcomp (D.hcomp (D.id2 lf) (D.runitHom (D.comp1 (D.id1 e) ua))) nat1 =
      D.vcomp nat2 (D.hcomp (D.runitHom (D.comp1 (D.id1 f0) ub)) (D.id2 kf)) :=
    runit_pnat_nat lf kf (D.comp1 (D.id1 e) ua) (D.comp1 (D.id1 f0) ub) nat1
  have hW2 := whiskerR_pnat_nat lf kf hf
    (D.comp1 (D.comp1 (D.id1 e) ua) (D.id1 c)) (D.comp1 (D.id1 e) ua)
    (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) (D.comp1 (D.id1 f0) ub) va vb
    nat2 nat1 natV (D.runitHom _) (D.runitHom _) hR1
  rw [hW2]
  rw [← D.vcomp_assoc (D.hcomp (D.id2 lf) (D.runitHom _))]
  rw [← D.vcomp_assoc (D.hcomp (D.id2 lf) (D.runitHom _))]
  have hR2 : D.vcomp (D.hcomp (D.id2 lf) (D.runitHom (D.comp1 (D.comp1 (D.comp1 (D.id1 e) ua) (D.id1 c)) va))) nat3 =
      D.vcomp natFull (D.hcomp (D.runitHom (D.comp1 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb)) (D.id2 hf)) :=
    runit_pnat_nat lf hf
      (D.comp1 (D.comp1 (D.comp1 (D.id1 e) ua) (D.id1 c)) va)
      (D.comp1 (D.comp1 (D.comp1 (D.id1 f0) ub) (D.id1 d)) vb) nat3
  rw [hR2]
  simp only [D.vcomp_assoc, ← whiskerR_vcomp]

/-- Inverse modification axiom from a forward modification axiom for invertible components. -/
private theorem inv_mod_nat {H K : PseudofunctorData C D}
    {α β : PseudonatData C D H K}
    (m : Modification α β)
    (invApp : ∀ a, D.TwoCell (β.app a) (α.app a))
    (hhi : ∀ a, D.vcomp (m.app a) (invApp a) = D.id2 (α.app a))
    (hih : ∀ a, D.vcomp (invApp a) (m.app a) = D.id2 (β.app a))
    {a b : C.Obj} (f : C.Hom a b) :
    D.vcomp (D.hcomp (D.id2 (K.map1 f)) (invApp a)) (α.natHom f) =
    D.vcomp (β.natHom f) (D.hcomp (invApp b) (D.id2 (H.map1 f))) := by
  apply vcomp_cancel_left D
    (D.hcomp (D.id2 (K.map1 f)) (m.app a))
    (D.hcomp (D.id2 (K.map1 f)) (invApp a))
    (by rw [← whiskerL_vcomp, hih a, D.hcomp_id])
  rw [← D.vcomp_assoc, ← whiskerL_vcomp, hhi a, D.hcomp_id, D.vcomp_id_left]
  rw [← D.vcomp_assoc, m.nat f, D.vcomp_assoc, ← whiskerR_vcomp, hhi b, D.hcomp_id, D.vcomp_id_right]

/-- Canonical invertible modification `uGam : gurskiSourceGam F G η ε ≅ simpleSourceGam F G η ε`. -/
private def uGam
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    IsoModification (gurskiSourceGam F G η ε) (simpleSourceGam F G η ε) :=
  let homMod : Modification (gurskiSourceGam F G η ε) (simpleSourceGam F G η ε) :=
    { app := fun a => unpackUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))
      nat := fun {a b} f =>
        unpackUnit5_pnat_nat
          (F.map1 f) (F.map1 (G.map1 (F.map1 f))) (F.map1 f)
          (ε.app (F.obj a)) (ε.app (F.obj b))
          (F.map1 (η.app a)) (F.map1 (η.app b))
          (ε.natHom (F.map1 f)) ((whiskerLeftPnat F η).natHom f) }
  let hhi : ∀ a, D.vcomp (homMod.app a) (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))) =
      D.id2 ((gurskiSourceGam F G η ε).app a) :=
    fun a => unpackUnit5_packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))
  let hih : ∀ a, D.vcomp (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))) (homMod.app a) =
      D.id2 ((simpleSourceGam F G η ε).app a) :=
    fun a => packUnit5_unpackUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))
  { hom := homMod
    inv :=
      { app := fun a => packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))
        nat := fun f => inv_mod_nat homMod _ hhi hih f }
    hom_inv := hhi
    inv_hom := hih }

/-- Canonical invertible modification `uSig : gurskiTargetSig F G η ε ≅ simpleTargetSig F G η ε`. -/
private def uSig
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    IsoModification (gurskiTargetSig F G η ε) (simpleTargetSig F G η ε) :=
  let homMod : Modification (gurskiTargetSig F G η ε) (simpleTargetSig F G η ε) :=
    { app := fun b => unpackUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))
      nat := fun {a b} g =>
        unpackUnit5_pnat_nat
          (G.map1 g) (G.map1 (F.map1 (G.map1 g))) (G.map1 g)
          (G.map1 (ε.app a)) (G.map1 (ε.app b))
          (η.app (G.obj a)) (η.app (G.obj b))
          ((whiskerLeftPnat G ε).natHom g) (η.natHom (G.map1 g)) }
  let hhi : ∀ b, C.vcomp (homMod.app b) (packUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))) =
      C.id2 ((gurskiTargetSig F G η ε).app b) :=
    fun b => unpackUnit5_packUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))
  let hih : ∀ b, C.vcomp (packUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))) (homMod.app b) =
      C.id2 ((simpleTargetSig F G η ε).app b) :=
    fun b => packUnit5_unpackUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))
  { hom := homMod
    inv :=
      { app := fun b => packUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))
        nat := fun g => inv_mod_nat homMod _ hhi hih g }
    hom_inv := hhi
    inv_hom := hih }

end ModificationCalculus

section PseudofunctorUnpack

variable {C D : Bicat.{u}}

private theorem mapCompInv_nat (K : PseudofunctorData C D) (hK : IsPseudofunctor C D K)
    {a b c : C.Obj} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂) :
    D.vcomp (K.map2 (C.hcomp β α)) (K.mapCompInv g₂ f₂) =
    D.vcomp (K.mapCompInv g₁ f₁) (D.hcomp (K.map2 β) (K.map2 α)) := by
  apply vcomp_cancel_left D (K.mapCompHom g₁ f₁) (K.mapCompInv g₁ f₁) (hK.mapComp_inv_hom g₁ f₁)
  rw [← D.vcomp_assoc, ← D.vcomp_assoc, hK.mapComp_hom_inv g₁ f₁, D.vcomp_id_left]
  rw [← hK.mapComp_nat β α, D.vcomp_assoc, hK.mapComp_hom_inv g₂ f₂, D.vcomp_id_right]

private theorem map2_lunitHom (K : PseudofunctorData C D) (hK : IsPseudofunctor C D K)
    {a b : C.Obj} (f : C.Hom a b) :
    K.map2 (C.lunitHom f) =
    D.vcomp (K.mapCompInv (C.id1 b) f)
      (D.vcomp (D.hcomp (K.mapIdInv b) (D.id2 (K.map1 f))) (D.lunitHom (K.map1 f))) := by
  apply vcomp_cancel_left D (K.mapCompHom (C.id1 b) f) (K.mapCompInv (C.id1 b) f)
    (hK.mapComp_inv_hom (C.id1 b) f)
  apply vcomp_cancel_left D
    (D.hcomp (K.mapIdHom b) (D.id2 (K.map1 f)))
    (D.hcomp (K.mapIdInv b) (D.id2 (K.map1 f)))
    (by rw [← whiskerR_vcomp, hK.mapId_inv_hom b, D.hcomp_id])
  rw [hK.map_lunit f]
  rw [← D.vcomp_assoc (K.mapCompHom (C.id1 b) f), hK.mapComp_hom_inv (C.id1 b) f, D.vcomp_id_left]
  rw [← D.vcomp_assoc, ← whiskerR_vcomp, hK.mapId_hom_inv b, D.hcomp_id, D.vcomp_id_left]

private theorem map2_runitHom (K : PseudofunctorData C D) (hK : IsPseudofunctor C D K)
    {a b : C.Obj} (f : C.Hom a b) :
    K.map2 (C.runitHom f) =
    D.vcomp (K.mapCompInv f (C.id1 a))
      (D.vcomp (D.hcomp (D.id2 (K.map1 f)) (K.mapIdInv a)) (D.runitHom (K.map1 f))) := by
  apply vcomp_cancel_left D (K.mapCompHom f (C.id1 a)) (K.mapCompInv f (C.id1 a))
    (hK.mapComp_inv_hom f (C.id1 a))
  apply vcomp_cancel_left D
    (D.hcomp (D.id2 (K.map1 f)) (K.mapIdHom a))
    (D.hcomp (D.id2 (K.map1 f)) (K.mapIdInv a))
    (by rw [← whiskerL_vcomp, hK.mapId_inv_hom a, D.hcomp_id])
  rw [hK.map_runit f]
  rw [← D.vcomp_assoc (K.mapCompHom f (C.id1 a)), hK.mapComp_hom_inv f (C.id1 a), D.vcomp_id_left]
  rw [← D.vcomp_assoc, ← whiskerL_vcomp, hK.mapId_hom_inv a, D.hcomp_id, D.vcomp_id_left]

private theorem unpackUnder_eq (K : PseudofunctorData C D) (hK : IsPseudofunctor C D K)
    {a b c : C.Obj} (u : C.Hom b c) (v : C.Hom a b) :
    D.vcomp (K.map2 (unpackUnit5 C u v)) (K.mapCompInv u v) =
    unpackUnder K u v := by
  dsimp [unpackUnit5, unpackUnder]
  rw [hK.map2_vcomp, hK.map2_vcomp]
  rw [map2_runitHom K hK]
  simp only [D.vcomp_assoc]
  congr 1; congr 1; congr 1
  rw [mapCompInv_nat K hK (C.lunitHom u) (C.id2 v)]
  rw [← D.vcomp_assoc (K.map2 (C.hcomp (C.runitHom _) (C.id2 v)))]
  rw [mapCompInv_nat K hK (C.runitHom _) (C.id2 v)]
  rw [D.vcomp_assoc]
  congr 1
  rw [hK.map2_id v, ← whiskerR_vcomp]
  congr 1
  rw [map2_runitHom K hK, map2_lunitHom K hK]
  simp only [D.vcomp_assoc]

end PseudofunctorUnpack

section BiadjunctionEquiv

variable {C D : Bicat.{u}}
variable (F : PseudofunctorData C D) (G : PseudofunctorData D C)
variable (η : PseudonatData C C (psId C) (psComp G F))
variable (ε : PseudonatData D D (psComp F G) (psId D))

def modPairEquiv : GurskiModPair F G η ε ≃ SimpleModPair F G η ε where
  toFun := fun p =>
    { gam := isoModComp (isoModSymm (uGam F G η ε)) p.gam
      sig := isoModComp p.sig (uSig F G η ε) }
  invFun := fun q =>
    { gam := isoModComp (uGam F G η ε) q.gam
      sig := isoModComp q.sig (isoModSymm (uSig F G η ε)) }
  left_inv := fun p => by
    cases p with
    | mk gam sig =>
      dsimp
      congr 1
      · apply isoMod_ext
        intro a
        dsimp [isoModComp, isoModSymm, modComp]
        rw [← D.vcomp_assoc, (uGam F G η ε).hom_inv a, D.vcomp_id_left]
      · apply isoMod_ext
        intro b
        dsimp [isoModComp, isoModSymm, modComp]
        rw [C.vcomp_assoc, (uSig F G η ε).hom_inv b, C.vcomp_id_right]
  right_inv := fun q => by
    cases q with
    | mk gam sig =>
      dsimp
      congr 1
      · apply isoMod_ext
        intro a
        dsimp [isoModComp, isoModSymm, modComp]
        rw [← D.vcomp_assoc, (uGam F G η ε).inv_hom a, D.vcomp_id_left]
      · apply isoMod_ext
        intro b
        dsimp [isoModComp, isoModSymm, modComp]
        rw [C.vcomp_assoc, (uSig F G η ε).inv_hom b, C.vcomp_id_right]

private theorem swallowtail1_term_eq (hF : IsPseudofunctor C D F)
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) (b : D.Obj) :
    D.vcomp
      (D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 ((isoModComp sig (uSig F G η ε)).hom.app b))
            (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b))))))
      (D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.hcomp (D.id2 (ε.app b))
              ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app (G.obj b)))))) =
    D.vcomp
      (D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 (sig.hom.app b))
            (unpackUnder F (G.map1 (ε.app b)) (η.app (G.obj b))))))
      (D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.vcomp
              (D.hcomp (D.id2 (ε.app b))
                (packUnit5 D (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b)))))
              (D.hcomp (D.id2 (ε.app b)) (gam.hom.app (G.obj b))))))) := by
  have h1 :
      D.vcomp (F.map2 ((isoModComp sig (uSig F G η ε)).hom.app b))
        (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b))) =
      D.vcomp (F.map2 (sig.hom.app b))
        (unpackUnder F (G.map1 (ε.app b)) (η.app (G.obj b))) :=
    (congrArg (fun x => D.vcomp x (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b))))
      (hF.map2_vcomp (sig.hom.app b) (unpackUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))))).trans
      ((D.vcomp_assoc (F.map2 (sig.hom.app b))
        (F.map2 (unpackUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))))
        (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b)))).trans
        (congrArg (D.vcomp (F.map2 (sig.hom.app b)))
          (unpackUnder_eq F hF (G.map1 (ε.app b)) (η.app (G.obj b)))))
  have h2 :
      D.hcomp (D.id2 (ε.app b))
        ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app (G.obj b)) =
      D.vcomp
        (D.hcomp (D.id2 (ε.app b))
          (packUnit5 D (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b)))))
        (D.hcomp (D.id2 (ε.app b)) (gam.hom.app (G.obj b))) :=
    whiskerL_vcomp D (ε.app b)
      (packUnit5 D (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
      (gam.hom.app (G.obj b))
  have hL :
      D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 ((isoModComp sig (uSig F G η ε)).hom.app b))
            (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b))))) =
      D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 (sig.hom.app b))
            (unpackUnder F (G.map1 (ε.app b)) (η.app (G.obj b))))) :=
    congrArg (fun x => D.hcomp (D.id2 (ε.app b)) (D.vcomp (F.mapIdHom (G.obj b)) x)) h1
  have hR :
      D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.hcomp (D.id2 (ε.app b))
              ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app (G.obj b))))) =
      D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.vcomp
              (D.hcomp (D.id2 (ε.app b))
                (packUnit5 D (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b)))))
              (D.hcomp (D.id2 (ε.app b)) (gam.hom.app (G.obj b)))))) :=
    congrArg (fun x =>
      D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b)))) x))) h2
  exact congrArg₂ D.vcomp hL hR

private theorem swallowtail1_iff (hF : IsPseudofunctor C D F)
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) :
    GurskiSwallowtail1 F G η ε gam sig ↔
    SimpleSwallowtail1 F G η ε
      (isoModComp (isoModSymm (uGam F G η ε)) gam)
      (isoModComp sig (uSig F G η ε)) :=
  ⟨fun h b => (swallowtail1_term_eq F G η ε hF gam sig b).trans (h b),
   fun h b => (swallowtail1_term_eq F G η ε hF gam sig b).symm.trans (h b)⟩

private theorem swallowtail2_term_eq (hG : IsPseudofunctor D C G)
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) (a : C.Obj) :
    C.vcomp
      (C.hcomp ((isoModComp sig (uSig F G η ε)).hom.app (F.obj a)) (C.id2 (η.app a)))
      (C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
        (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
          (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
            (C.hcomp
              (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                (C.vcomp (G.map2 ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app a))
                  (G.mapIdInv (F.obj a))))
              (C.id2 (η.app a)))))) =
    C.vcomp
      (C.hcomp (sig.hom.app (F.obj a)) (C.id2 (η.app a)))
      (C.vcomp
        (C.hcomp
          (unpackUnit5 C (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))))
          (C.id2 (η.app a)))
        (C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
          (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
            (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
              (C.hcomp
                (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                  (C.vcomp (G.map2 (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))))
                    (C.vcomp (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a)))))
                (C.id2 (η.app a))))))) := by
  have h1 :
      C.hcomp ((isoModComp sig (uSig F G η ε)).hom.app (F.obj a)) (C.id2 (η.app a)) =
      C.vcomp
        (C.hcomp (sig.hom.app (F.obj a)) (C.id2 (η.app a)))
        (C.hcomp
          (unpackUnit5 C (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))))
          (C.id2 (η.app a))) :=
    whiskerR_vcomp C (sig.hom.app (F.obj a))
      (unpackUnit5 C (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a)))) (η.app a)
  have h2 :
      C.vcomp (G.map2 ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app a))
        (G.mapIdInv (F.obj a)) =
      C.vcomp (G.map2 (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))))
        (C.vcomp (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a))) :=
    (congrArg (fun x => C.vcomp x (G.mapIdInv (F.obj a)))
      (hG.map2_vcomp (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))) (gam.hom.app a))).trans
      (C.vcomp_assoc (G.map2 (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))))
        (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a)))
  have hR :
      C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
        (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
          (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
            (C.hcomp
              (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                (C.vcomp (G.map2 ((isoModComp (isoModSymm (uGam F G η ε)) gam).hom.app a))
                  (G.mapIdInv (F.obj a))))
              (C.id2 (η.app a))))) =
      C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
        (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
          (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
            (C.hcomp
              (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                (C.vcomp (G.map2 (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))))
                  (C.vcomp (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a)))))
              (C.id2 (η.app a))))) :=
    congrArg (fun x =>
      C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
        (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
          (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
            (C.hcomp (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a))) x)
              (C.id2 (η.app a)))))) h2
  exact (congrArg₂ C.vcomp h1 hR).trans (C.vcomp_assoc _ _ _)

private theorem swallowtail2_iff (hG : IsPseudofunctor D C G)
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) :
    GurskiSwallowtail2 F G η ε gam sig ↔
    SimpleSwallowtail2 F G η ε
      (isoModComp (isoModSymm (uGam F G η ε)) gam)
      (isoModComp sig (uSig F G η ε)) :=
  ⟨fun h a => (swallowtail2_term_eq F G η ε hG gam sig a).trans (h a),
   fun h a => (swallowtail2_term_eq F G η ε hG gam sig a).symm.trans (h a)⟩

def biadjEquiv (hF : IsPseudofunctor C D F) (hG : IsPseudofunctor D C G) :
    GurskiBiadjunction F G η ε ≃ SimpleBiadjunction F G η ε where
  toFun := fun b =>
    { gam := isoModComp (isoModSymm (uGam F G η ε)) b.gam
      sig := isoModComp b.sig (uSig F G η ε)
      swallowtail1 := (swallowtail1_iff F G η ε hF b.gam b.sig).1 b.swallowtail1
      swallowtail2 := (swallowtail2_iff F G η ε hG b.gam b.sig).1 b.swallowtail2 }
  invFun := fun s =>
    let gamG := isoModComp (uGam F G η ε) s.gam
    let sigG := isoModComp s.sig (isoModSymm (uSig F G η ε))
    have hgam : isoModComp (isoModSymm (uGam F G η ε)) gamG = s.gam := by
      apply isoMod_ext
      intro a
      dsimp [gamG, isoModComp, isoModSymm, modComp]
      rw [← D.vcomp_assoc, (uGam F G η ε).inv_hom a, D.vcomp_id_left]
    have hsig : isoModComp sigG (uSig F G η ε) = s.sig := by
      apply isoMod_ext
      intro b
      dsimp [sigG, isoModComp, isoModSymm, modComp]
      rw [C.vcomp_assoc, (uSig F G η ε).inv_hom b, C.vcomp_id_right]
    { gam := gamG
      sig := sigG
      swallowtail1 := (swallowtail1_iff F G η ε hF gamG sigG).2 (by rw [hgam, hsig]; exact s.swallowtail1)
      swallowtail2 := (swallowtail2_iff F G η ε hG gamG sigG).2 (by rw [hgam, hsig]; exact s.swallowtail2) }
  left_inv := fun b => by
    cases b with
    | mk gam sig sw1 sw2 =>
      dsimp
      congr 1
      · apply isoMod_ext
        intro a
        dsimp [isoModComp, isoModSymm, modComp]
        rw [← D.vcomp_assoc, (uGam F G η ε).hom_inv a, D.vcomp_id_left]
      · apply isoMod_ext
        intro b
        dsimp [isoModComp, isoModSymm, modComp]
        rw [C.vcomp_assoc, (uSig F G η ε).hom_inv b, C.vcomp_id_right]
  right_inv := fun s => by
    cases s with
    | mk gam sig sw1 sw2 =>
      dsimp
      congr 1
      · apply isoMod_ext
        intro a
        dsimp [isoModComp, isoModSymm, modComp]
        rw [← D.vcomp_assoc, (uGam F G η ε).inv_hom a, D.vcomp_id_left]
      · apply isoMod_ext
        intro b
        dsimp [isoModComp, isoModSymm, modComp]
        rw [C.vcomp_assoc, (uSig F G η ε).inv_hom b, C.vcomp_id_right]

end BiadjunctionEquiv

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_387546.main := by
  intro C D F G hF hG η ε _hη _hε
  exact ⟨⟨OMA.modPairEquiv F G η ε⟩, ⟨OMA.biadjEquiv F G η ε hF hG⟩⟩
