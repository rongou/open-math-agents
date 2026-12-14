import OMAStatements.S_mo_476600

/-!
# Proof of MathOverflow 476600: Powerful Functors and Adjoints (Giraud–Conduché Theorem)

We prove all four clauses of `OMA.S_mo_476600.main`:
1. `IsExponentiable p ↔ IsConduche p` for every functor `p : E → B` between small categories:
   - `(←)` Johnstone's direct construction of the right adjoint `Π_p : Cat / E → Cat / B` whose
     objects over `b ∈ B` are fiber sections `E_b → Y` and whose morphisms over `γ : b → b'` are
     vertically natural families of lifts; composition uses the Conduché existence and zigzag
     connectedness conditions.
   - `(→)` Using the strict pushout `3 = 2 ⨿₁ 2` in `Cat / B` and preservation of this pushout by
     the left adjoint `p*`, evaluated on the explicit amalgamated test category
     `Y_free = p*(2₁) ⨿_{p*(1)} p*(2₂)` over `E`.
2. Positive witness: `collapse32 : 3 → 2` is a non-trivial Conduché fibration and exponentiable.
3. Negative witness 1: `skip23 : 2 → 3` fails lifting existence.
4. Negative witness 2: `diamTo3 : Diamond → 3` satisfies lifting existence everywhere yet fails
   connectedness of liftings.
-/

namespace OMA.P_mo_476600

open OMA.S_mo_476600

/-! ### Part 1: Basic `castHom`, Functor, and Slice Extensionality Lemmas -/

private theorem castHom_rfl (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C rfl rfl f = f := rfl

private theorem castHom_trans (C : SmallCat) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (f : C.Hom X₁ Y₁) :
    castHom C hX₂ hY₂ (castHom C hX₁ hY₁ f) = castHom C (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hX₂; cases hY₁; cases hY₂; rfl

private theorem castHom_comp (C : SmallCat) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (castHom C hY hZ g) (castHom C hX hY f) = castHom C hX hZ (C.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem castHom_id (C : SmallCat) {X₁ X₂ : C.Obj} (h : X₁ = X₂) :
    castHom C h h (C.id X₁) = C.id X₂ := by
  cases h; rfl

private theorem map_castHom {C D : SmallCat} (F : CatFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    F.onHom (castHom C hX hY f) =
      castHom D (congrArg F.onObj hX) (congrArg F.onObj hY) (F.onHom f) := by
  cases hX; cases hY; rfl

private theorem castHom_eq_iff (C : SmallCat) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    castHom C hX hY f = g ↔ f = castHom C hX.symm hY.symm g := by
  cases hX; cases hY; rfl

private theorem pullbackHom_ext {E B : SmallCat} {p : CatFunctor E B} {X : SliceObj B}
    {a b : PullbackObjCarrier p X} {m₁ m₂ : PullbackHom a b}
    (hu : m₁.u = m₂.u) (hf : m₁.f = m₂.f) : m₁ = m₂ := by
  cases m₁; cases m₂; cases hu; cases hf; rfl

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hObj : ∀ x, F.onObj x = G.onObj x)
    (hHom : ∀ {x y} (f : C.Hom x y), castHom D (hObj x) (hObj y) (F.onHom f) = G.onHom f) :
    F = G := by
  cases F with
  | mk Fo Fh _ _ =>
    cases G with
    | mk Go Gh _ _ =>
      dsimp only at hObj hHom
      have hO : Fo = Go := funext hObj
      cases hO
      have hH : @Fh = @Gh := by
        funext x y f
        exact hHom f
      cases hH
      rfl

private theorem sliceHom_ext {B : SmallCat} {X Y : SliceObj B} {F G : SliceHom X Y}
    (hObj : ∀ x, F.func.onObj x = G.func.onObj x)
    (hHom : ∀ {x y} (u : X.cat.Hom x y),
      castHom Y.cat (hObj x) (hObj y) (F.func.onHom u) = G.func.onHom u) :
    F = G := by
  cases F; cases G
  have hf : _ = _ := catFunctor_ext hObj hHom
  simp only [SliceHom.mk.injEq]
  exact hf

/-! ### Part 2: `IsConduche p → IsExponentiable p` (Johnstone's Direct Construction of `Π_p`) -/

/-- A section of `Y → E` over the fiber `p⁻¹(b)` of `p : E → B` at `b : B.Obj`. -/
private structure FiberSection {E B : SmallCat} (p : CatFunctor E B) (Y : SliceObj E) (b : B.Obj) where
  onObj : ∀ (e : E.Obj), p.onObj e = b → Y.cat.Obj
  proj_obj : ∀ (e : E.Obj) (he : p.onObj e = b), Y.proj.onObj (onObj e he) = e
  onVert : ∀ {e₁ e₂ : E.Obj} (he₁ : p.onObj e₁ = b) (he₂ : p.onObj e₂ = b) (v : E.Hom e₁ e₂),
    castHom B he₁ he₂ (p.onHom v) = B.id b → Y.cat.Hom (onObj e₁ he₁) (onObj e₂ he₂)
  proj_vert : ∀ {e₁ e₂ : E.Obj} (he₁ : p.onObj e₁ = b) (he₂ : p.onObj e₂ = b)
    (v : E.Hom e₁ e₂) (hv : castHom B he₁ he₂ (p.onHom v) = B.id b),
    castHom E (proj_obj e₁ he₁) (proj_obj e₂ he₂) (Y.proj.onHom (onVert he₁ he₂ v hv)) = v
  vert_id : ∀ (e : E.Obj) (he : p.onObj e = b)
    (hid : castHom B he he (p.onHom (E.id e)) = B.id b),
    onVert he he (E.id e) hid = Y.cat.id (onObj e he)
  vert_comp : ∀ {e₁ e₂ e₃ : E.Obj}
    (he₁ : p.onObj e₁ = b) (he₂ : p.onObj e₂ = b) (he₃ : p.onObj e₃ = b)
    (v₂ : E.Hom e₂ e₃) (hv₂ : castHom B he₂ he₃ (p.onHom v₂) = B.id b)
    (v₁ : E.Hom e₁ e₂) (hv₁ : castHom B he₁ he₂ (p.onHom v₁) = B.id b)
    (hvc : castHom B he₁ he₃ (p.onHom (E.comp v₂ v₁)) = B.id b),
    onVert he₁ he₃ (E.comp v₂ v₁) hvc = Y.cat.comp (onVert he₂ he₃ v₂ hv₂) (onVert he₁ he₂ v₁ hv₁)

private theorem fiberSection_ext {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E} {b : B.Obj}
    {s₁ s₂ : FiberSection p Y b}
    (hObj : ∀ e he, s₁.onObj e he = s₂.onObj e he)
    (hVert : ∀ {e₁ e₂} (he₁ : p.onObj e₁ = b) (he₂ : p.onObj e₂ = b)
      (v : E.Hom e₁ e₂) (hv : castHom B he₁ he₂ (p.onHom v) = B.id b),
      castHom Y.cat (hObj e₁ he₁) (hObj e₂ he₂) (s₁.onVert he₁ he₂ v hv) = s₂.onVert he₁ he₂ v hv) :
    s₁ = s₂ := by
  cases s₁ with
  | mk o₁ _ v₁ _ _ _ =>
    cases s₂ with
    | mk o₂ _ v₂ _ _ _ =>
      dsimp only at hObj hVert
      have hO : o₁ = o₂ := by funext e he; exact hObj e he
      cases hO
      have hV : @v₁ = @v₂ := by
        funext e₁ e₂ he₁ he₂ v hv
        exact hVert he₁ he₂ v hv
      cases hV
      rfl

/-- Objects of `Π_p(Y)` over `B`. -/
private structure PiObj {E B : SmallCat} (p : CatFunctor E B) (Y : SliceObj E) where
  b : B.Obj
  sec : FiberSection p Y b

private theorem piObj_ext {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₁ S₂ : PiObj p Y} (hb : S₁.b = S₂.b)
    (ho : ∀ e (he₁ : p.onObj e = S₁.b) (he₂ : p.onObj e = S₂.b), S₁.sec.onObj e he₁ = S₂.sec.onObj e he₂)
    (hv : ∀ {e₁ e₂} (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₁.b)
      (he₁' : p.onObj e₁ = S₂.b) (he₂' : p.onObj e₂ = S₂.b)
      (v : E.Hom e₁ e₂) (hv₁ : castHom B he₁ he₂ (p.onHom v) = B.id S₁.b)
      (hv₂ : castHom B he₁' he₂' (p.onHom v) = B.id S₂.b),
      castHom Y.cat (ho e₁ he₁ he₁') (ho e₂ he₂ he₂') (S₁.sec.onVert he₁ he₂ v hv₁) =
        S₂.sec.onVert he₁' he₂' v hv₂) :
    S₁ = S₂ := by
  cases S₁ with | mk b₁ s₁ =>
  cases S₂ with | mk b₂ s₂ =>
  dsimp only at hb ho hv
  cases hb
  congr 1
  exact fiberSection_ext (fun e he => ho e he he) (fun he₁ he₂ v hv' => hv he₁ he₂ he₁ he₂ v hv' hv')

/-- Morphisms of `Π_p(Y)`: a morphism `mor : b₁ → b₂` in `B` together with a vertically natural
family of lifts in `Y`. -/
private structure PiHom {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    (S₁ S₂ : PiObj p Y) where
  mor : B.Hom S₁.b S₂.b
  onLift : ∀ {e₁ e₂ : E.Obj} (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₁ e₂), castHom B he₁ he₂ (p.onHom f) = mor →
    Y.cat.Hom (S₁.sec.onObj e₁ he₁) (S₂.sec.onObj e₂ he₂)
  proj_lift : ∀ {e₁ e₂ : E.Obj} (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₁ e₂) (hf : castHom B he₁ he₂ (p.onHom f) = mor),
    castHom E (S₁.sec.proj_obj e₁ he₁) (S₂.sec.proj_obj e₂ he₂)
      (Y.proj.onHom (onLift he₁ he₂ f hf)) = f
  nat_left : ∀ {e₀ e₁ e₂ : E.Obj}
    (he₀ : p.onObj e₀ = S₁.b) (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₁ e₂) (hf : castHom B he₁ he₂ (p.onHom f) = mor)
    (v : E.Hom e₀ e₁) (hv : castHom B he₀ he₁ (p.onHom v) = B.id S₁.b)
    (hcomp : castHom B he₀ he₂ (p.onHom (E.comp f v)) = mor),
    onLift he₀ he₂ (E.comp f v) hcomp =
      Y.cat.comp (onLift he₁ he₂ f hf) (S₁.sec.onVert he₀ he₁ v hv)
  nat_right : ∀ {e₁ e₂ e₃ : E.Obj}
    (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b) (he₃ : p.onObj e₃ = S₂.b)
    (w : E.Hom e₂ e₃) (hw : castHom B he₂ he₃ (p.onHom w) = B.id S₂.b)
    (f : E.Hom e₁ e₂) (hf : castHom B he₁ he₂ (p.onHom f) = mor)
    (hcomp : castHom B he₁ he₃ (p.onHom (E.comp w f)) = mor),
    onLift he₁ he₃ (E.comp w f) hcomp =
      Y.cat.comp (S₂.sec.onVert he₂ he₃ w hw) (onLift he₁ he₂ f hf)

private theorem piHom_ext {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₁ S₂ : PiObj p Y} {τ₁ τ₂ : PiHom S₁ S₂}
    (hmor : τ₁.mor = τ₂.mor)
    (hlift : ∀ {e₁ e₂} (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b)
      (f : E.Hom e₁ e₂) (hf₁ : castHom B he₁ he₂ (p.onHom f) = τ₁.mor)
      (hf₂ : castHom B he₁ he₂ (p.onHom f) = τ₂.mor),
      τ₁.onLift he₁ he₂ f hf₁ = τ₂.onLift he₁ he₂ f hf₂) :
    τ₁ = τ₂ := by
  cases τ₁ with
  | mk m₁ l₁ _ _ _ =>
    cases τ₂ with
    | mk m₂ l₂ _ _ _ =>
      dsimp only at hmor hlift
      cases hmor
      have hL : @l₁ = @l₂ := by
        funext e₁ e₂ he₁ he₂ f hf
        exact hlift he₁ he₂ f hf hf
      cases hL
      rfl

private def piId {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    (S : PiObj p Y) : PiHom S S where
  mor := B.id S.b
  onLift he₁ he₂ v hv := S.sec.onVert he₁ he₂ v hv
  proj_lift he₁ he₂ v hv := S.sec.proj_vert he₁ he₂ v hv
  nat_left he₀ he₁ he₂ f hf v hv hcomp := S.sec.vert_comp he₀ he₁ he₂ f hf v hv hcomp
  nat_right he₁ he₂ he₃ w hw f hf hcomp := S.sec.vert_comp he₁ he₂ he₃ w hw f hf hcomp

private theorem pf_cast_left {E B : SmallCat} {p : CatFunctor E B}
    {e₀ e₁ : E.Obj} {b₀ b₁ : B.Obj} (he₀ : p.onObj e₀ = b₀) (he₁ : p.onObj e₁ = b₁)
    (f₁ : E.Hom e₀ e₁) (α : B.Hom b₀ b₁)
    (h : castHom B rfl he₁ (p.onHom f₁) = castHom B he₀.symm rfl α) :
    castHom B he₀ he₁ (p.onHom f₁) = α := by
  have h1 := congrArg (castHom B he₀ rfl) h
  rw [castHom_trans, castHom_trans] at h1
  exact h1

private theorem pf_cast_right {E B : SmallCat} {p : CatFunctor E B}
    {e₁ e₂ : E.Obj} {b₁ b₂ : B.Obj} (he₁ : p.onObj e₁ = b₁) (he₂ : p.onObj e₂ = b₂)
    (f₂ : E.Hom e₁ e₂) (β : B.Hom b₁ b₂)
    (h : castHom B he₁ rfl (p.onHom f₂) = castHom B rfl he₂.symm β) :
    castHom B he₁ he₂ (p.onHom f₂) = β := by
  have h1 := congrArg (castHom B rfl he₂) h
  rw [castHom_trans, castHom_trans] at h1
  exact h1

private theorem castHom_id_eq {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    castHom C h rfl (C.id X) = castHom C rfl h.symm (C.id Y) := by
  cases h; rfl

private theorem castHom_id_eq' {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    castHom C rfl h (C.id X) = castHom C h.symm rfl (C.id Y) := by
  cases h; rfl

private theorem castHom_symm_cancel {C : SmallCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    castHom C (hX₂.symm.trans hX₁.symm) (hY₂.symm.trans hY₁.symm)
      (castHom C hX₂ hY₂ (castHom C hX₁ hY₁ f)) = f := by
  cases hX₁; cases hX₂; cases hY₁; cases hY₂; rfl

private theorem ulift_prop_eq {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

private theorem piHom_onLift_congr {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₁ S₂ : PiObj p Y} (τ : PiHom S₁ S₂)
    {e₁ e₂ : E.Obj} (he₁ : p.onObj e₁ = S₁.b) (he₂ : p.onObj e₂ = S₂.b)
    {f₁ f₂ : E.Hom e₁ e₂} (hf : f₁ = f₂)
    (h₁ : castHom B he₁ he₂ (p.onHom f₁) = τ.mor)
    (h₂ : castHom B he₁ he₂ (p.onHom f₂) = τ.mor) :
    τ.onLift he₁ he₂ f₁ h₁ = τ.onLift he₁ he₂ f₂ h₂ := by
  cases hf; rfl

private def evalCompLift {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₀ S₁ S₂ : PiObj p Y} (τ₂ : PiHom S₁ S₂) (τ₁ : PiHom S₀ S₁)
    {e₀ e₂ : E.Obj} (he₀ : p.onObj e₀ = S₀.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₀ e₂)
    (L : FactLift p f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)) :
    Y.cat.Hom (S₀.sec.onObj e₀ he₀) (S₂.sec.onObj e₂ he₂) :=
  Y.cat.comp
    (τ₂.onLift L.mid_eq he₂ L.f₂ (pf_cast_right L.mid_eq he₂ L.f₂ τ₂.mor L.pf₂))
    (τ₁.onLift he₀ L.mid_eq L.f₁ (pf_cast_left he₀ L.mid_eq L.f₁ τ₁.mor L.pf₁))

private theorem evalCompLift_step {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₀ S₁ S₂ : PiObj p Y} (τ₂ : PiHom S₁ S₂) (τ₁ : PiHom S₀ S₁)
    {e₀ e₂ : E.Obj} (he₀ : p.onObj e₀ = S₀.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₀ e₂)
    {L₁ L₂ : FactLift p f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)}
    (hstep : FactStep L₁ L₂) :
    evalCompLift τ₂ τ₁ he₀ he₂ f L₁ = evalCompLift τ₂ τ₁ he₀ he₂ f L₂ := by
  rcases hstep with ⟨v, hv, hf₁, hf₂⟩
  unfold evalCompLift
  have hcomp₂ : castHom B L₁.mid_eq he₂ (p.onHom (E.comp L₂.f₂ v)) = τ₂.mor := by
    rw [hf₂]; exact pf_cast_right L₁.mid_eq he₂ L₁.f₂ τ₂.mor L₁.pf₂
  have hcomp₁ : castHom B he₀ L₂.mid_eq (p.onHom (E.comp v L₁.f₁)) = τ₁.mor := by
    rw [hf₁]; exact pf_cast_left he₀ L₂.mid_eq L₂.f₁ τ₁.mor L₂.pf₁
  have hl : τ₂.onLift L₁.mid_eq he₂ L₁.f₂ (pf_cast_right L₁.mid_eq he₂ L₁.f₂ τ₂.mor L₁.pf₂) =
      Y.cat.comp (τ₂.onLift L₂.mid_eq he₂ L₂.f₂ (pf_cast_right L₂.mid_eq he₂ L₂.f₂ τ₂.mor L₂.pf₂))
        (S₁.sec.onVert L₁.mid_eq L₂.mid_eq v hv) := by
    have hnl := τ₂.nat_left L₁.mid_eq L₂.mid_eq he₂ L₂.f₂
      (pf_cast_right L₂.mid_eq he₂ L₂.f₂ τ₂.mor L₂.pf₂) v hv hcomp₂
    have heq : τ₂.onLift L₁.mid_eq he₂ (E.comp L₂.f₂ v) hcomp₂ =
        τ₂.onLift L₁.mid_eq he₂ L₁.f₂ (pf_cast_right L₁.mid_eq he₂ L₁.f₂ τ₂.mor L₁.pf₂) :=
      piHom_onLift_congr τ₂ L₁.mid_eq he₂ hf₂ hcomp₂ _
    exact heq.symm.trans hnl
  have hr : τ₁.onLift he₀ L₂.mid_eq L₂.f₁ (pf_cast_left he₀ L₂.mid_eq L₂.f₁ τ₁.mor L₂.pf₁) =
      Y.cat.comp (S₁.sec.onVert L₁.mid_eq L₂.mid_eq v hv)
        (τ₁.onLift he₀ L₁.mid_eq L₁.f₁ (pf_cast_left he₀ L₁.mid_eq L₁.f₁ τ₁.mor L₁.pf₁)) := by
    have hnr := τ₁.nat_right he₀ L₁.mid_eq L₂.mid_eq v hv L₁.f₁
      (pf_cast_left he₀ L₁.mid_eq L₁.f₁ τ₁.mor L₁.pf₁) hcomp₁
    have heq : τ₁.onLift he₀ L₂.mid_eq (E.comp v L₁.f₁) hcomp₁ =
        τ₁.onLift he₀ L₂.mid_eq L₂.f₁ (pf_cast_left he₀ L₂.mid_eq L₂.f₁ τ₁.mor L₂.pf₁) :=
      piHom_onLift_congr τ₁ he₀ L₂.mid_eq hf₁ hcomp₁ _
    exact heq.symm.trans hnr
  rw [hl, hr, Y.cat.comp_assoc]

private theorem evalCompLift_zigzag {E B : SmallCat} {p : CatFunctor E B} {Y : SliceObj E}
    {S₀ S₁ S₂ : PiObj p Y} (τ₂ : PiHom S₁ S₂) (τ₁ : PiHom S₀ S₁)
    {e₀ e₂ : E.Obj} (he₀ : p.onObj e₀ = S₀.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₀ e₂)
    {L₁ L₂ : FactLift p f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)}
    (hz : FactZigzag L₁ L₂) :
    evalCompLift τ₂ τ₁ he₀ he₂ f L₁ = evalCompLift τ₂ τ₁ he₀ he₂ f L₂ := by
  induction hz with
  | refl _ => rfl
  | fwd hs _ ih => exact (evalCompLift_step τ₂ τ₁ he₀ he₂ f hs).trans ih
  | bwd hs _ ih => exact (evalCompLift_step τ₂ τ₁ he₀ he₂ f hs).symm.trans ih

private theorem comp_cast_fact {E B : SmallCat} {p : CatFunctor E B}
    {b₀ b₁ b₂ : B.Obj} {e₀ e₂ : E.Obj} (he₀ : p.onObj e₀ = b₀) (he₂ : p.onObj e₂ = b₂)
    (β : B.Hom b₁ b₂) (α : B.Hom b₀ b₁) (f : E.Hom e₀ e₂)
    (hf : castHom B he₀ he₂ (p.onHom f) = B.comp β α) :
    B.comp (castHom B rfl he₂.symm β) (castHom B he₀.symm rfl α) = p.onHom f := by
  rw [castHom_comp B he₀.symm rfl he₂.symm β α]
  exact ((castHom_eq_iff B he₀ he₂ (p.onHom f) (B.comp β α)).mp hf).symm

private noncomputable def piComp {E B : SmallCat} {p : CatFunctor E B} (hp : IsConduche p)
    {Y : SliceObj E} {S₀ S₁ S₂ : PiObj p Y} (τ₂ : PiHom S₁ S₂) (τ₁ : PiHom S₀ S₁) :
    PiHom S₀ S₂ where
  mor := B.comp τ₂.mor τ₁.mor
  onLift {e₀ e₂} he₀ he₂ f hf :=
    let hcond := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
      (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor f hf)
    evalCompLift τ₂ τ₁ he₀ he₂ f (Classical.choice hcond.1)
  proj_lift {e₀ e₂} he₀ he₂ f hf := by
    let hcond := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
      (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor f hf)
    let L := Classical.choice hcond.1
    change castHom E (S₀.sec.proj_obj e₀ he₀) (S₂.sec.proj_obj e₂ he₂)
      (Y.proj.onHom (evalCompLift τ₂ τ₁ he₀ he₂ f L)) = f
    unfold evalCompLift
    rw [Y.proj.map_comp, ← castHom_comp E (S₀.sec.proj_obj e₀ he₀) (S₁.sec.proj_obj L.mid L.mid_eq)
          (S₂.sec.proj_obj e₂ he₂),
        τ₂.proj_lift, τ₁.proj_lift, L.comp_eq]
  nat_left {e₀ e₁ e₂} he₀ he₁ he₂ f hf v hv hcomp := by
    let hcond1 := hp f (castHom B he₁.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
      (comp_cast_fact he₁ he₂ τ₂.mor τ₁.mor f hf)
    let hcond0 := hp (E.comp f v) (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
      (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor (E.comp f v) hcomp)
    let L₁ := Classical.choice hcond1.1
    have hf₁v : castHom B he₀ L₁.mid_eq (p.onHom (E.comp L₁.f₁ v)) = τ₁.mor := by
      rw [p.map_comp, ← castHom_comp B he₀ he₁ L₁.mid_eq,
          pf_cast_left he₁ L₁.mid_eq L₁.f₁ τ₁.mor L₁.pf₁, hv, B.comp_id_right]
    let L₀ : FactLift p (E.comp f v) (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor) :=
      { mid := L₁.mid
        mid_eq := L₁.mid_eq
        f₁ := E.comp L₁.f₁ v
        f₂ := L₁.f₂
        pf₁ := by
          have h := congrArg (castHom B he₀.symm rfl) hf₁v
          rw [castHom_trans] at h; exact h
        pf₂ := L₁.pf₂
        comp_eq := by rw [← E.comp_assoc, L₁.comp_eq] }
    change evalCompLift τ₂ τ₁ he₀ he₂ (E.comp f v) (Classical.choice hcond0.1) =
      Y.cat.comp (evalCompLift τ₂ τ₁ he₁ he₂ f L₁) (S₀.sec.onVert he₀ he₁ v hv)
    rw [evalCompLift_zigzag τ₂ τ₁ he₀ he₂ (E.comp f v) (hcond0.2 (Classical.choice hcond0.1) L₀)]
    unfold evalCompLift
    rw [Y.cat.comp_assoc]
    congr 1
    exact τ₁.nat_left he₀ he₁ L₁.mid_eq L₁.f₁
      (pf_cast_left he₁ L₁.mid_eq L₁.f₁ τ₁.mor L₁.pf₁) v hv hf₁v
  nat_right {e₀ e₂ e₃} he₀ he₂ he₃ w hw f hf hcomp := by
    let hcond1 := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
      (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor f hf)
    let hcond3 := hp (E.comp w f) (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₃.symm τ₂.mor)
      (comp_cast_fact he₀ he₃ τ₂.mor τ₁.mor (E.comp w f) hcomp)
    let L₁ := Classical.choice hcond1.1
    have hwf₂ : castHom B L₁.mid_eq he₃ (p.onHom (E.comp w L₁.f₂)) = τ₂.mor := by
      rw [p.map_comp, ← castHom_comp B L₁.mid_eq he₂ he₃, hw,
          pf_cast_right L₁.mid_eq he₂ L₁.f₂ τ₂.mor L₁.pf₂, B.comp_id_left]
    let L₃ : FactLift p (E.comp w f) (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₃.symm τ₂.mor) :=
      { mid := L₁.mid
        mid_eq := L₁.mid_eq
        f₁ := L₁.f₁
        f₂ := E.comp w L₁.f₂
        pf₁ := L₁.pf₁
        pf₂ := by
          have h := congrArg (castHom B rfl he₃.symm) hwf₂
          rw [castHom_trans] at h; exact h
        comp_eq := by rw [E.comp_assoc, L₁.comp_eq] }
    change evalCompLift τ₂ τ₁ he₀ he₃ (E.comp w f) (Classical.choice hcond3.1) =
      Y.cat.comp (S₂.sec.onVert he₂ he₃ w hw) (evalCompLift τ₂ τ₁ he₀ he₂ f L₁)
    rw [evalCompLift_zigzag τ₂ τ₁ he₀ he₃ (E.comp w f) (hcond3.2 (Classical.choice hcond3.1) L₃)]
    unfold evalCompLift
    rw [← Y.cat.comp_assoc]
    congr 1
    exact τ₂.nat_right L₁.mid_eq he₂ he₃ w hw L₁.f₂
      (pf_cast_right L₁.mid_eq he₂ L₁.f₂ τ₂.mor L₁.pf₂) hwf₂

private theorem piComp_onLift_eq {E B : SmallCat} {p : CatFunctor E B} (hp : IsConduche p)
    {Y : SliceObj E} {S₀ S₁ S₂ : PiObj p Y} (τ₂ : PiHom S₁ S₂) (τ₁ : PiHom S₀ S₁)
    {e₀ e₂ : E.Obj} (he₀ : p.onObj e₀ = S₀.b) (he₂ : p.onObj e₂ = S₂.b)
    (f : E.Hom e₀ e₂) (hf : castHom B he₀ he₂ (p.onHom f) = B.comp τ₂.mor τ₁.mor)
    (L : FactLift p f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)) :
    (piComp hp τ₂ τ₁).onLift he₀ he₂ f hf = evalCompLift τ₂ τ₁ he₀ he₂ f L := by
  let hcond := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
    (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor f hf)
  exact evalCompLift_zigzag τ₂ τ₁ he₀ he₂ f (hcond.2 (Classical.choice hcond.1) L)

private noncomputable def piCat {E B : SmallCat} (p : CatFunctor E B) (hp : IsConduche p)
    (Y : SliceObj E) : SmallCat where
  Obj := PiObj p Y
  Hom := PiHom
  id := piId
  comp := piComp hp
  comp_id_left {S₁ S₂} τ := piHom_ext (B.comp_id_left τ.mor) (fun {e₁ e₂} he₁ he₂ f hf₁ hf₂ => by
    let L : FactLift p f (castHom B he₁.symm rfl τ.mor) (castHom B rfl he₂.symm (B.id S₂.b)) :=
      { mid := e₂
        mid_eq := he₂
        f₁ := f
        f₂ := E.id e₂
        pf₁ := by
          have h := congrArg (castHom B he₁.symm rfl) hf₂
          rw [castHom_trans] at h; exact h
        pf₂ := by rw [p.map_id]; exact castHom_id_eq he₂
        comp_eq := E.comp_id_left f }
    rw [piComp_onLift_eq hp (piId S₂) τ he₁ he₂ f hf₁ L]
    unfold evalCompLift piId
    dsimp only [L]
    rw [S₂.sec.vert_id e₂ he₂, Y.cat.comp_id_left])
  comp_id_right {S₁ S₂} τ := piHom_ext (B.comp_id_right τ.mor) (fun {e₁ e₂} he₁ he₂ f hf₁ hf₂ => by
    let L : FactLift p f (castHom B he₁.symm rfl (B.id S₁.b)) (castHom B rfl he₂.symm τ.mor) :=
      { mid := e₁
        mid_eq := he₁
        f₁ := E.id e₁
        f₂ := f
        pf₁ := by rw [p.map_id]; exact castHom_id_eq' he₁
        pf₂ := by
          have h := congrArg (castHom B rfl he₂.symm) hf₂
          rw [castHom_trans] at h; exact h
        comp_eq := E.comp_id_right f }
    rw [piComp_onLift_eq hp τ (piId S₁) he₁ he₂ f hf₁ L]
    unfold evalCompLift piId
    dsimp only [L]
    rw [S₁.sec.vert_id e₁ he₁, Y.cat.comp_id_right])
  comp_assoc {S₀ S₁ S₂ S₃} τ₃ τ₂ τ₁ :=
    piHom_ext (B.comp_assoc τ₃.mor τ₂.mor τ₁.mor) (fun {e₀ e₃} he₀ he₃ f hf₁ hf₂ => by
      let h1 := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₃.symm (B.comp τ₃.mor τ₂.mor))
        (comp_cast_fact he₀ he₃ (B.comp τ₃.mor τ₂.mor) τ₁.mor f hf₁)
      let L₁ := Classical.choice h1.1
      have hpf₂ : castHom B L₁.mid_eq he₃ (p.onHom L₁.f₂) = B.comp τ₃.mor τ₂.mor :=
        pf_cast_right L₁.mid_eq he₃ L₁.f₂ (B.comp τ₃.mor τ₂.mor) L₁.pf₂
      let h2 := hp L₁.f₂ (castHom B L₁.mid_eq.symm rfl τ₂.mor) (castHom B rfl he₃.symm τ₃.mor)
        (comp_cast_fact L₁.mid_eq he₃ τ₃.mor τ₂.mor L₁.f₂ hpf₂)
      let L₂ := Classical.choice h2.1
      -- Now f = L₂.f₂ ∘ (L₂.f₁ ∘ L₁.f₁) gives a lifting for (τ₃ ∘ τ₂) ∘ τ₁:
      have h21 : castHom B he₀ L₂.mid_eq (p.onHom (E.comp L₂.f₁ L₁.f₁)) = B.comp τ₂.mor τ₁.mor := by
        rw [p.map_comp, ← castHom_comp B he₀ L₁.mid_eq L₂.mid_eq,
            pf_cast_left L₁.mid_eq L₂.mid_eq L₂.f₁ τ₂.mor L₂.pf₁,
            pf_cast_left he₀ L₁.mid_eq L₁.f₁ τ₁.mor L₁.pf₁]
      let L_lhs : FactLift p f (castHom B he₀.symm rfl (B.comp τ₂.mor τ₁.mor))
          (castHom B rfl he₃.symm τ₃.mor) :=
        { mid := L₂.mid
          mid_eq := L₂.mid_eq
          f₁ := E.comp L₂.f₁ L₁.f₁
          f₂ := L₂.f₂
          pf₁ := by
            have h := congrArg (castHom B he₀.symm rfl) h21
            rw [castHom_trans] at h; exact h
          pf₂ := L₂.pf₂
          comp_eq := by rw [← E.comp_assoc, L₂.comp_eq, L₁.comp_eq] }
      let L_inner : FactLift p (E.comp L₂.f₁ L₁.f₁)
          (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl L₂.mid_eq.symm τ₂.mor) :=
        { mid := L₁.mid
          mid_eq := L₁.mid_eq
          f₁ := L₁.f₁
          f₂ := L₂.f₁
          pf₁ := L₁.pf₁
          pf₂ := by
            have h := congrArg (castHom B rfl L₂.mid_eq.symm)
              (pf_cast_left L₁.mid_eq L₂.mid_eq L₂.f₁ τ₂.mor L₂.pf₁)
            rw [castHom_trans] at h; exact h
          comp_eq := rfl }
      rw [piComp_onLift_eq hp (piComp hp τ₃ τ₂) τ₁ he₀ he₃ f hf₁ L₁,
          piComp_onLift_eq hp τ₃ (piComp hp τ₂ τ₁) he₀ he₃ f hf₂ L_lhs]
      unfold evalCompLift
      dsimp only [L_lhs]
      rw [piComp_onLift_eq hp τ₃ τ₂ L₁.mid_eq he₃ L₁.f₂ hpf₂ L₂,
          piComp_onLift_eq hp τ₂ τ₁ he₀ L₂.mid_eq (E.comp L₂.f₁ L₁.f₁) h21 L_inner]
      unfold evalCompLift
      dsimp only [L_inner]
      exact Y.cat.comp_assoc _ _ _)

private noncomputable def piObj {E B : SmallCat} (p : CatFunctor E B) (hp : IsConduche p)
    (Y : SliceObj E) : SliceObj B where
  cat := piCat p hp Y
  proj :=
    { onObj := fun S => S.b
      onHom := fun τ => τ.mor
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

private noncomputable def piMap {E B : SmallCat} (p : CatFunctor E B) (hp : IsConduche p)
    {Y₁ Y₂ : SliceObj E} (G : SliceHom Y₁ Y₂) :
    SliceHom (piObj p hp Y₁) (piObj p hp Y₂) where
  func :=
    { onObj := fun S =>
        { b := S.b
          sec :=
            { onObj := fun e he => G.func.onObj (S.sec.onObj e he)
              proj_obj := fun e he => (G.comm_obj (S.sec.onObj e he)).trans (S.sec.proj_obj e he)
              onVert := fun he₁ he₂ v hv => G.func.onHom (S.sec.onVert he₁ he₂ v hv)
              proj_vert := fun {e₁ e₂} he₁ he₂ v hv => by
                rw [← castHom_trans E (G.comm_obj _) (S.sec.proj_obj e₁ he₁)
                      (G.comm_obj _) (S.sec.proj_obj e₂ he₂),
                    G.comm_hom, S.sec.proj_vert]
              vert_id := fun e he hid => by rw [S.sec.vert_id e he hid, G.func.map_id]
              vert_comp := fun he₁ he₂ he₃ v₂ hv₂ v₁ hv₁ hvc => by
                rw [S.sec.vert_comp he₁ he₂ he₃ v₂ hv₂ v₁ hv₁ hvc, G.func.map_comp] } }
      onHom := fun {S₁ S₂} τ =>
        { mor := τ.mor
          onLift := fun he₁ he₂ f hf => G.func.onHom (τ.onLift he₁ he₂ f hf)
          proj_lift := fun {e₁ e₂} he₁ he₂ f hf => by
            rw [← castHom_trans E (G.comm_obj _) (S₁.sec.proj_obj e₁ he₁)
                  (G.comm_obj _) (S₂.sec.proj_obj e₂ he₂),
                G.comm_hom, τ.proj_lift]
          nat_left := fun he₀ he₁ he₂ f hf v hv hcomp => by
            rw [τ.nat_left he₀ he₁ he₂ f hf v hv hcomp, G.func.map_comp]
          nat_right := fun he₁ he₂ he₃ w hw f hf hcomp => by
            rw [τ.nat_right he₁ he₂ he₃ w hw f hf hcomp, G.func.map_comp] }
      map_id := fun _ => piHom_ext rfl (fun _ _ _ _ _ => rfl)
      map_comp := fun {S₀ S₁ S₂} τ₂ τ₁ => piHom_ext rfl (fun {e₀ e₂} he₀ he₂ f hf₁ hf₂ => by
        let hcond := hp f (castHom B he₀.symm rfl τ₁.mor) (castHom B rfl he₂.symm τ₂.mor)
          (comp_cast_fact he₀ he₂ τ₂.mor τ₁.mor f hf₁)
        let L := Classical.choice hcond.1
        change G.func.onHom ((piComp hp τ₂ τ₁).onLift he₀ he₂ f hf₁) =
          (piComp hp _ _).onLift he₀ he₂ f hf₂
        rw [piComp_onLift_eq hp τ₂ τ₁ he₀ he₂ f hf₁ L,
            piComp_onLift_eq hp _ _ he₀ he₂ f hf₂ L]
        unfold evalCompLift
        exact G.func.map_comp _ _) }
  comm_obj _ := rfl
  comm_hom _ := rfl

private noncomputable def piHomEquivTo {E B : SmallCat} (p : CatFunctor E B) (hp : IsConduche p)
    (X : SliceObj B) (Y : SliceObj E) (Φ : SliceHom (pullbackObj p X) Y) :
    SliceHom X (piObj p hp Y) where
  func :=
    { onObj := fun x =>
        { b := X.proj.onObj x
          sec :=
            { onObj := fun e he => Φ.func.onObj ⟨x, e, he.symm⟩
              proj_obj := fun e he => Φ.comm_obj ⟨x, e, he.symm⟩
              onVert := fun {e₁ e₂} he₁ he₂ v hv =>
                Φ.func.onHom
                  { u := X.cat.id x
                    f := v
                    eq_hom := by
                      rw [X.proj.map_id]
                      have h := congrArg (castHom B he₁.symm he₂.symm) hv
                      rw [castHom_trans] at h
                      exact h.symm }
              proj_vert := fun {e₁ e₂} he₁ he₂ v hv => Φ.comm_hom _
              vert_id := fun e he _ => Φ.func.map_id ⟨x, e, he.symm⟩
              vert_comp := fun {e₁ e₂ e₃} he₁ he₂ he₃ v₂ hv₂ v₁ hv₁ hvc => by
                let m₂ : PullbackHom (p := p) (X := X) ⟨x, e₂, he₂.symm⟩ ⟨x, e₃, he₃.symm⟩ :=
                  { u := X.cat.id x, f := v₂, eq_hom := by
                      rw [X.proj.map_id]
                      have h := congrArg (castHom B he₂.symm he₃.symm) hv₂
                      rw [castHom_trans] at h; exact h.symm }
                let m₁ : PullbackHom (p := p) (X := X) ⟨x, e₁, he₁.symm⟩ ⟨x, e₂, he₂.symm⟩ :=
                  { u := X.cat.id x, f := v₁, eq_hom := by
                      rw [X.proj.map_id]
                      have h := congrArg (castHom B he₁.symm he₂.symm) hv₁
                      rw [castHom_trans] at h; exact h.symm }
                let m₃ : PullbackHom (p := p) (X := X) ⟨x, e₁, he₁.symm⟩ ⟨x, e₃, he₃.symm⟩ :=
                  { u := X.cat.id x, f := E.comp v₂ v₁, eq_hom := by
                      rw [X.proj.map_id]
                      have h := congrArg (castHom B he₁.symm he₃.symm) hvc
                      rw [castHom_trans] at h; exact h.symm }
                have hcomp_eq : (pullbackObj p X).cat.comp m₂ m₁ = m₃ :=
                  pullbackHom_ext (X.cat.comp_id_left (X.cat.id x)) rfl
                exact (congrArg Φ.func.onHom hcomp_eq.symm).trans (Φ.func.map_comp m₂ m₁) } }
      onHom := fun {x₁ x₂} u =>
        { mor := X.proj.onHom u
          onLift := fun {e₁ e₂} he₁ he₂ f hf =>
            Φ.func.onHom
              { u := u
                f := f
                eq_hom := ((castHom_eq_iff B he₁ he₂ (p.onHom f) (X.proj.onHom u)).mp hf).symm }
          proj_lift := fun _ _ _ _ => Φ.comm_hom _
          nat_left := fun {e₀ e₁ e₂} he₀ he₁ he₂ f hf v hv hcomp => by
            let m₂ : PullbackHom (p := p) (X := X) ⟨x₁, e₁, he₁.symm⟩ ⟨x₂, e₂, he₂.symm⟩ :=
              { u := u, f := f, eq_hom := ((castHom_eq_iff B he₁ he₂ (p.onHom f) (X.proj.onHom u)).mp hf).symm }
            let m₁ : PullbackHom (p := p) (X := X) ⟨x₁, e₀, he₀.symm⟩ ⟨x₁, e₁, he₁.symm⟩ :=
              { u := X.cat.id x₁, f := v, eq_hom := by
                  rw [X.proj.map_id]
                  have h := congrArg (castHom B he₀.symm he₁.symm) hv
                  rw [castHom_trans] at h; exact h.symm }
            let m₃ : PullbackHom (p := p) (X := X) ⟨x₁, e₀, he₀.symm⟩ ⟨x₂, e₂, he₂.symm⟩ :=
              { u := u, f := E.comp f v, eq_hom := ((castHom_eq_iff B he₀ he₂ (p.onHom (E.comp f v)) (X.proj.onHom u)).mp hcomp).symm }
            have hcomp_eq : (pullbackObj p X).cat.comp m₂ m₁ = m₃ :=
              pullbackHom_ext (X.cat.comp_id_right u) rfl
            exact (congrArg Φ.func.onHom hcomp_eq.symm).trans (Φ.func.map_comp m₂ m₁)
          nat_right := fun {e₁ e₂ e₃} he₁ he₂ he₃ w hw f hf hcomp => by
            let m₂ : PullbackHom (p := p) (X := X) ⟨x₂, e₂, he₂.symm⟩ ⟨x₂, e₃, he₃.symm⟩ :=
              { u := X.cat.id x₂, f := w, eq_hom := by
                  rw [X.proj.map_id]
                  have h := congrArg (castHom B he₂.symm he₃.symm) hw
                  rw [castHom_trans] at h; exact h.symm }
            let m₁ : PullbackHom (p := p) (X := X) ⟨x₁, e₁, he₁.symm⟩ ⟨x₂, e₂, he₂.symm⟩ :=
              { u := u, f := f, eq_hom := ((castHom_eq_iff B he₁ he₂ (p.onHom f) (X.proj.onHom u)).mp hf).symm }
            let m₃ : PullbackHom (p := p) (X := X) ⟨x₁, e₁, he₁.symm⟩ ⟨x₂, e₃, he₃.symm⟩ :=
              { u := u, f := E.comp w f, eq_hom := ((castHom_eq_iff B he₁ he₃ (p.onHom (E.comp w f)) (X.proj.onHom u)).mp hcomp).symm }
            have hcomp_eq : (pullbackObj p X).cat.comp m₂ m₁ = m₃ :=
              pullbackHom_ext (X.cat.comp_id_left u) rfl
            exact (congrArg Φ.func.onHom hcomp_eq.symm).trans (Φ.func.map_comp m₂ m₁) }
      map_id := fun x => piHom_ext (X.proj.map_id x) (fun _ _ _ _ _ => rfl)
      map_comp := fun {x₀ x₁ x₂} u₂ u₁ =>
        piHom_ext (X.proj.map_comp u₂ u₁) (fun {e₀ e₂} he₀ he₂ f hf₁ hf₂ => by
          let hcond := hp f (castHom B he₀.symm rfl (X.proj.onHom u₁))
            (castHom B rfl he₂.symm (X.proj.onHom u₂))
            (comp_cast_fact he₀ he₂ (X.proj.onHom u₂) (X.proj.onHom u₁) f hf₂)
          let L := Classical.choice hcond.1
          change Φ.func.onHom { u := X.cat.comp u₂ u₁, f := f, eq_hom := _ } =
            (piComp hp _ _).onLift he₀ he₂ f hf₂
          rw [piComp_onLift_eq hp _ _ he₀ he₂ f hf₂ L]
          unfold evalCompLift
          let m₂ : PullbackHom (p := p) (X := X) ⟨x₁, L.mid, L.mid_eq.symm⟩ ⟨x₂, e₂, he₂.symm⟩ :=
            { u := u₂, f := L.f₂, eq_hom := ((castHom_eq_iff B L.mid_eq he₂ (p.onHom L.f₂) (X.proj.onHom u₂)).mp
                (pf_cast_right L.mid_eq he₂ L.f₂ (X.proj.onHom u₂) L.pf₂)).symm }
          let m₁ : PullbackHom (p := p) (X := X) ⟨x₀, e₀, he₀.symm⟩ ⟨x₁, L.mid, L.mid_eq.symm⟩ :=
            { u := u₁, f := L.f₁, eq_hom := ((castHom_eq_iff B he₀ L.mid_eq (p.onHom L.f₁) (X.proj.onHom u₁)).mp
                (pf_cast_left he₀ L.mid_eq L.f₁ (X.proj.onHom u₁) L.pf₁)).symm }
          let m₃ : PullbackHom (p := p) (X := X) ⟨x₀, e₀, he₀.symm⟩ ⟨x₂, e₂, he₂.symm⟩ :=
            { u := X.cat.comp u₂ u₁, f := f, eq_hom := ((castHom_eq_iff B he₀ he₂ (p.onHom f) (X.proj.onHom (X.cat.comp u₂ u₁))).mp hf₁).symm }
          have hcomp_eq : (pullbackObj p X).cat.comp m₂ m₁ = m₃ :=
            pullbackHom_ext rfl L.comp_eq
          exact (congrArg Φ.func.onHom hcomp_eq.symm).trans (Φ.func.map_comp m₂ m₁)) }
  comm_obj _ := rfl
  comm_hom _ := rfl

private theorem piHomEquivInv_eq_hom {E B : SmallCat} {p : CatFunctor E B} (hp : IsConduche p)
    {X : SliceObj B} {Y : SliceObj E} (Ψ : SliceHom X (piObj p hp Y))
    {a b : PullbackObjCarrier p X} (m : PullbackHom a b) :
    castHom B (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm)
      (b.eq_b.symm.trans (Ψ.comm_obj b.x).symm) (p.onHom m.f) = (Ψ.func.onHom m.u).mor := by
  have h1 : p.onHom m.f = castHom B a.eq_b b.eq_b (X.proj.onHom m.u) := m.eq_hom.symm
  have h2 : X.proj.onHom m.u = castHom B (Ψ.comm_obj a.x) (Ψ.comm_obj b.x) (Ψ.func.onHom m.u).mor :=
    (Ψ.comm_hom m.u).symm
  rw [h1, h2]
  exact castHom_symm_cancel (Ψ.comm_obj a.x) a.eq_b (Ψ.comm_obj b.x) b.eq_b (Ψ.func.onHom m.u).mor

private noncomputable def piHomEquivInv {E B : SmallCat} (p : CatFunctor E B) (hp : IsConduche p)
    (X : SliceObj B) (Y : SliceObj E) (Ψ : SliceHom X (piObj p hp Y)) :
    SliceHom (pullbackObj p X) Y where
  func :=
    { onObj := fun a =>
        (Ψ.func.onObj a.x).sec.onObj a.e (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm)
      onHom := fun {a b} m =>
        (Ψ.func.onHom m.u).onLift
          (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm)
          (b.eq_b.symm.trans (Ψ.comm_obj b.x).symm)
          m.f
          (piHomEquivInv_eq_hom hp Ψ m)
      map_id := fun a => by
        have hid := Ψ.func.map_id a.x
        have hlift : ∀ (τ₁ τ₂ : PiHom (Ψ.func.onObj a.x) (Ψ.func.onObj a.x)) (hτ : τ₁ = τ₂)
            (he : p.onObj a.e = (Ψ.func.onObj a.x).b)
            (h₁ : castHom B he he (p.onHom (E.id a.e)) = τ₁.mor)
            (h₂ : castHom B he he (p.onHom (E.id a.e)) = τ₂.mor),
            τ₁.onLift he he (E.id a.e) h₁ = τ₂.onLift he he (E.id a.e) h₂ := by
          intro τ₁ τ₂ hτ _ _ _; cases hτ; rfl
        have h1 := hlift (Ψ.func.onHom (X.cat.id a.x)) (piId (Ψ.func.onObj a.x)) hid
          (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm)
          (piHomEquivInv_eq_hom hp Ψ ((pullbackObj p X).cat.id a))
          (by rw [p.map_id, castHom_id]; rfl)
        exact h1.trans ((Ψ.func.onObj a.x).sec.vert_id a.e _ _)
      map_comp := fun {a b c} m₂ m₁ => by
        have hcomp := Ψ.func.map_comp m₂.u m₁.u
        have hlift : ∀ (τ₁ τ₂ : PiHom (Ψ.func.onObj a.x) (Ψ.func.onObj c.x)) (hτ : τ₁ = τ₂)
            (he₀ : p.onObj a.e = (Ψ.func.onObj a.x).b) (he₂ : p.onObj c.e = (Ψ.func.onObj c.x).b)
            (h₁ : castHom B he₀ he₂ (p.onHom (E.comp m₂.f m₁.f)) = τ₁.mor)
            (h₂ : castHom B he₀ he₂ (p.onHom (E.comp m₂.f m₁.f)) = τ₂.mor),
            τ₁.onLift he₀ he₂ (E.comp m₂.f m₁.f) h₁ = τ₂.onLift he₀ he₂ (E.comp m₂.f m₁.f) h₂ := by
          intro τ₁ τ₂ hτ _ _ _ _; cases hτ; rfl
        have hm₁ := piHomEquivInv_eq_hom hp Ψ m₁
        have hm₂ := piHomEquivInv_eq_hom hp Ψ m₂
        have hmc : castHom B (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm)
            (c.eq_b.symm.trans (Ψ.comm_obj c.x).symm) (p.onHom (E.comp m₂.f m₁.f)) =
            B.comp (Ψ.func.onHom m₂.u).mor (Ψ.func.onHom m₁.u).mor := by
          rw [p.map_comp, ← castHom_comp B _ (b.eq_b.symm.trans (Ψ.comm_obj b.x).symm) _, hm₂, hm₁]
          rfl
        let L : FactLift p (E.comp m₂.f m₁.f)
            (castHom B (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm).symm rfl (Ψ.func.onHom m₁.u).mor)
            (castHom B rfl (c.eq_b.symm.trans (Ψ.comm_obj c.x).symm).symm (Ψ.func.onHom m₂.u).mor) :=
          { mid := b.e
            mid_eq := b.eq_b.symm.trans (Ψ.comm_obj b.x).symm
            f₁ := m₁.f
            f₂ := m₂.f
            pf₁ := by
              have h := congrArg (castHom B (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm).symm rfl) hm₁
              rw [castHom_trans] at h; exact h
            pf₂ := by
              have h := congrArg (castHom B rfl (c.eq_b.symm.trans (Ψ.comm_obj c.x).symm).symm) hm₂
              rw [castHom_trans] at h; exact h
            comp_eq := rfl }
        have h1 := hlift (Ψ.func.onHom (X.cat.comp m₂.u m₁.u))
          (piComp hp (Ψ.func.onHom m₂.u) (Ψ.func.onHom m₁.u)) hcomp
          (a.eq_b.symm.trans (Ψ.comm_obj a.x).symm) (c.eq_b.symm.trans (Ψ.comm_obj c.x).symm)
          (piHomEquivInv_eq_hom hp Ψ ((pullbackObj p X).cat.comp m₂ m₁)) hmc
        exact h1.trans (piComp_onLift_eq hp (Ψ.func.onHom m₂.u) (Ψ.func.onHom m₁.u) _ _ _ hmc L) }
  comm_obj a := (Ψ.func.onObj a.x).sec.proj_obj a.e _
  comm_hom m := (Ψ.func.onHom m.u).proj_lift _ _ m.f _

private theorem conduche_implies_exponentiable {E B : SmallCat} (p : CatFunctor E B)
    (hp : IsConduche p) : IsExponentiable p := by
  refine ⟨piObj p hp, fun G => piMap p hp G, ?_, ?_, ?_, ?_, ?_⟩
  · -- R_id
    intro Y
    refine sliceHom_ext (fun S => by cases S; rfl) (fun {S₁ S₂} τ => by
      cases S₁; cases S₂; rfl)
  · -- R_comp
    intro Y₁ Y₂ Y₃ G F
    refine sliceHom_ext (fun S => by cases S; rfl) (fun {S₁ S₂} τ => by
      cases S₁; cases S₂; rfl)
  · -- homEquiv
    intro X Y
    refine
      { toFun := piHomEquivTo p hp X Y
        invFun := piHomEquivInv p hp X Y
        left_inv := fun Φ => sliceHom_ext (fun a => by cases a; rfl) (fun {a b} m => by
          cases a; cases b; cases m; rfl)
        right_inv := fun Ψ => by
          have hObj : ∀ x, (piHomEquivTo p hp X Y (piHomEquivInv p hp X Y Ψ)).func.onObj x =
              Ψ.func.onObj x := fun x =>
            piObj_ext (Ψ.comm_obj x).symm (fun _ _ _ => rfl)
              (fun {e₁ e₂} _ _ he₁' he₂' v _ hv₂ => by
                dsimp only [piHomEquivTo, piHomEquivInv]
                have hid := Ψ.func.map_id x
                have hlift : ∀ (τ₁ τ₂ : PiHom (Ψ.func.onObj x) (Ψ.func.onObj x)) (hτ : τ₁ = τ₂)
                    (h₁ : castHom B he₁' he₂' (p.onHom v) = τ₁.mor)
                    (h₂ : castHom B he₁' he₂' (p.onHom v) = τ₂.mor),
                    τ₁.onLift he₁' he₂' v h₁ = τ₂.onLift he₁' he₂' v h₂ := by
                  intro _ _ hτ _ _; cases hτ; rfl
                exact hlift (Ψ.func.onHom (X.cat.id x)) (piId (Ψ.func.onObj x)) hid _ hv₂)
          refine sliceHom_ext hObj (fun {x₁ x₂} u => ?_)
          have hcast : ∀ {a₁ a₂ b₁ b₂ : PiObj p Y} (ha : a₁ = a₂) (hb : b₁ = b₂)
              (τ : PiHom a₁ b₁) (τ' : PiHom a₂ b₂),
              castHom B (congrArg PiObj.b ha) (congrArg PiObj.b hb) τ.mor = τ'.mor →
              (∀ {e₁ e₂} (he₁ : p.onObj e₁ = a₂.b) (he₂ : p.onObj e₂ = b₂.b)
                (f : E.Hom e₁ e₂)
                (hf₁ : castHom B (he₁.trans (congrArg PiObj.b ha).symm)
                  (he₂.trans (congrArg PiObj.b hb).symm) (p.onHom f) = τ.mor)
                (hf₂ : castHom B he₁ he₂ (p.onHom f) = τ'.mor),
                HEq (τ.onLift (he₁.trans (congrArg PiObj.b ha).symm)
                  (he₂.trans (congrArg PiObj.b hb).symm) f hf₁) (τ'.onLift he₁ he₂ f hf₂)) →
              castHom (piCat p hp Y) ha hb τ = τ' := by
            intro _ _ _ _ ha hb τ τ' hm hl
            cases ha; cases hb
            exact piHom_ext hm (fun he₁ he₂ f hf₁ hf₂ => eq_of_heq (hl he₁ he₂ f hf₁ hf₂))
          refine hcast (hObj x₁) (hObj x₂) _ _ ?_ ?_
          · exact ((castHom_eq_iff B (Ψ.comm_obj x₁) (Ψ.comm_obj x₂) _ _).mp (Ψ.comm_hom u)).symm
          · intro e₁ e₂ he₁ he₂ f hf₁ hf₂
            dsimp only [piHomEquivTo, piHomEquivInv]
            exact HEq.rfl }
  · -- homEquiv_nat_left
    intro X₁ X₂ Y F Φ
    have hObj : ∀ x, (piHomEquivTo p hp X₁ Y (sliceComp Φ (pullbackMap p F))).func.onObj x =
        (sliceComp (piHomEquivTo p hp X₂ Y Φ) F).func.onObj x := fun x =>
      piObj_ext (F.comm_obj x).symm (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => by
        dsimp only [piHomEquivTo, sliceComp, pullbackMap, compFunctor]
        exact congrArg Φ.func.onHom (pullbackHom_ext (F.func.map_id x) rfl))
    refine sliceHom_ext hObj (fun {x₁ x₂} u => ?_)
    have hcast : ∀ {a₁ a₂ b₁ b₂ : PiObj p Y} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (τ : PiHom a₁ b₁) (τ' : PiHom a₂ b₂),
        castHom B (congrArg PiObj.b ha) (congrArg PiObj.b hb) τ.mor = τ'.mor →
        (∀ {e₁ e₂} (he₁ : p.onObj e₁ = a₂.b) (he₂ : p.onObj e₂ = b₂.b)
          (f : E.Hom e₁ e₂)
          (hf₁ : castHom B (he₁.trans (congrArg PiObj.b ha).symm)
            (he₂.trans (congrArg PiObj.b hb).symm) (p.onHom f) = τ.mor)
          (hf₂ : castHom B he₁ he₂ (p.onHom f) = τ'.mor),
          HEq (τ.onLift (he₁.trans (congrArg PiObj.b ha).symm)
            (he₂.trans (congrArg PiObj.b hb).symm) f hf₁) (τ'.onLift he₁ he₂ f hf₂)) →
        castHom (piCat p hp Y) ha hb τ = τ' := by
      intro _ _ _ _ ha hb τ τ' hm hl
      cases ha; cases hb
      exact piHom_ext hm (fun he₁ he₂ f hf₁ hf₂ => eq_of_heq (hl he₁ he₂ f hf₁ hf₂))
    refine hcast (hObj x₁) (hObj x₂) _ _ ?_ ?_
    · exact ((castHom_eq_iff B (F.comm_obj x₁) (F.comm_obj x₂) _ _).mp (F.comm_hom u)).symm
    · intro e₁ e₂ he₁ he₂ f hf₁ hf₂
      dsimp only [piHomEquivTo, sliceComp, pullbackMap, compFunctor]
      exact HEq.rfl
  · -- homEquiv_nat_right
    intro X Y₁ Y₂ G Φ
    refine sliceHom_ext (fun _ => rfl) (fun _ => rfl)

/-! ### Part 3: `IsExponentiable p → IsConduche p` (Pushout `3 = 2 ⨿₁ 2` & Amalgamated Test Category) -/

/-- The terminal category `1`. -/
private def cat1 : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ := rfl

section ExpToConduche

variable {E B : SmallCat} (p : CatFunctor E B)
variable {e₀ e₂ : E.Obj} (f : E.Hom e₀ e₂) {b : B.Obj}
variable (α : B.Hom (p.onObj e₀) b) (β : B.Hom b (p.onObj e₂))
variable (hβα : B.comp β α = p.onHom f)

private def x3Obj : Obj3 → B.Obj
  | .i0 => p.onObj e₀
  | .i1 => b
  | .i2 => p.onObj e₂

private def x3Slice : SliceObj B where
  cat := cat3
  proj :=
    { onObj := x3Obj p (e₀ := e₀) (e₂ := e₂) (b := b)
      onHom := fun {i j} h =>
        match i, j with
        | .i0, .i0 => B.id (p.onObj e₀)
        | .i0, .i1 => α
        | .i0, .i2 => p.onHom f
        | .i1, .i0 => False.elim (Nat.not_succ_le_zero 0 h.down)
        | .i1, .i1 => B.id b
        | .i1, .i2 => β
        | .i2, .i0 => False.elim (Nat.not_succ_le_zero 1 h.down)
        | .i2, .i1 => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
        | .i2, .i2 => B.id (p.onObj e₂)
      map_id := fun i => by cases i <;> rfl
      map_comp := fun {i j k} g h => by
        cases i <;> cases j <;> cases k
        · exact (B.comp_id_left _).symm
        · exact (B.comp_id_right _).symm
        · exact (B.comp_id_right _).symm
        · exact False.elim (Nat.not_succ_le_zero 0 g.down)
        · exact (B.comp_id_left _).symm
        · exact hβα.symm
        · exact False.elim (Nat.not_succ_le_zero 1 g.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
        · exact (B.comp_id_left _).symm
        · exact False.elim (Nat.not_succ_le_zero 0 h.down)
        · exact False.elim (Nat.not_succ_le_zero 0 h.down)
        · exact False.elim (Nat.not_succ_le_zero 0 h.down)
        · exact False.elim (Nat.not_succ_le_zero 0 g.down)
        · exact (B.comp_id_left _).symm
        · exact (B.comp_id_right _).symm
        · exact False.elim (Nat.not_succ_le_zero 1 g.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
        · exact (B.comp_id_left _).symm
        · exact False.elim (Nat.not_succ_le_zero 1 h.down)
        · exact False.elim (Nat.not_succ_le_zero 1 h.down)
        · exact False.elim (Nat.not_succ_le_zero 1 h.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
        · exact False.elim (Nat.not_succ_le_zero 1 g.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
        · exact (B.comp_id_left _).symm }

private def x2LeftSlice : SliceObj B where
  cat := cat2
  proj :=
    { onObj := fun
        | false => p.onObj e₀
        | true => b
      onHom := fun {i j} h =>
        match i, j with
        | false, false => B.id (p.onObj e₀)
        | false, true => α
        | true, false => False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        | true, true => B.id b
      map_id := fun i => by cases i <;> rfl
      map_comp := fun {i j k} g h => by
        cases i <;> cases j <;> cases k
        · exact (B.comp_id_left _).symm
        · exact (B.comp_id_right _).symm
        · exact False.elim (by rcases g.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact (B.comp_id_left _).symm
        · exact False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact False.elim (by rcases g.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact (B.comp_id_left _).symm }

private def x2RightSlice : SliceObj B where
  cat := cat2
  proj :=
    { onObj := fun
        | false => b
        | true => p.onObj e₂
      onHom := fun {i j} h =>
        match i, j with
        | false, false => B.id b
        | false, true => β
        | true, false => False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        | true, true => B.id (p.onObj e₂)
      map_id := fun i => by cases i <;> rfl
      map_comp := fun {i j k} g h => by
        cases i <;> cases j <;> cases k
        · exact (B.comp_id_left _).symm
        · exact (B.comp_id_right _).symm
        · exact False.elim (by rcases g.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact (B.comp_id_left _).symm
        · exact False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact False.elim (by rcases h.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact False.elim (by rcases g.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
        · exact (B.comp_id_left _).symm }

private def x1Slice : SliceObj B where
  cat := cat1
  proj :=
    { onObj := fun _ => b
      onHom := fun _ => B.id b
      map_id := fun _ => rfl
      map_comp := fun _ _ => (B.comp_id_left (B.id b)).symm }

private def inLeft : SliceHom (x2LeftSlice p (e₀ := e₀) α) (x3Slice p f α β hβα) where
  func :=
    { onObj := fun | false => .i0 | true => .i1
      onHom := fun {i j} h => ⟨by
        cases i <;> cases j
        · exact Nat.le_refl 0
        · exact Nat.zero_le 1
        · rcases h.down with h1 | h2; cases h1; cases h2
        · exact Nat.le_refl 1⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj i := by cases i <;> rfl
  comm_hom {i j} h := by
    cases i <;> cases j
    · rfl
    · rfl
    · rcases h.down with h1 | h2; cases h1; cases h2
    · rfl

private def inRight : SliceHom (x2RightSlice p (e₂ := e₂) β) (x3Slice p f α β hβα) where
  func :=
    { onObj := fun | false => .i1 | true => .i2
      onHom := fun {i j} h => ⟨by
        cases i <;> cases j
        · exact Nat.le_refl 1
        · exact Nat.le_succ 1
        · rcases h.down with h1 | h2; cases h1; cases h2
        · exact Nat.le_refl 2⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj i := by cases i <;> rfl
  comm_hom {i j} h := by
    cases i <;> cases j
    · rfl
    · rfl
    · rcases h.down with h1 | h2; cases h1; cases h2
    · rfl

private def jLeft : SliceHom (x1Slice (B := B) (b := b)) (x2LeftSlice p (e₀ := e₀) α) where
  func :=
    { onObj := fun _ => true
      onHom := fun _ => ⟨Or.inr rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_hom _ := rfl

private def jRight : SliceHom (x1Slice (B := B) (b := b)) (x2RightSlice p (e₂ := e₂) β) where
  func :=
    { onObj := fun _ => false
      onHom := fun _ => ⟨Or.inl rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comm_obj _ := rfl
  comm_hom _ := rfl

/-- `x3Slice` is the strict pushout of `x2LeftSlice ← x1Slice → x2RightSlice` in `Cat / B`. -/
private def x3Pushout (Z : SliceObj B)
    (G₁ : SliceHom (x2LeftSlice p (e₀ := e₀) α) Z)
    (G₂ : SliceHom (x2RightSlice p (e₂ := e₂) β) Z)
    (hagree : sliceComp G₁ (jLeft p α) = sliceComp G₂ (jRight p β)) :
    { G : SliceHom (x3Slice p f α β hβα) Z //
      sliceComp G (inLeft p f α β hβα) = G₁ ∧
      sliceComp G (inRight p f α β hβα) = G₂ } := by
  have hmid : G₂.func.onObj false = G₁.func.onObj true :=
    (congrArg (fun (K : SliceHom (x1Slice (B := B) (b := b)) Z) => K.func.onObj PUnit.unit) hagree).symm
  let g01 : Z.cat.Hom (G₁.func.onObj false) (G₁.func.onObj true) := G₁.func.onHom ⟨Or.inl rfl⟩
  let g12 : Z.cat.Hom (G₁.func.onObj true) (G₂.func.onObj true) :=
    castHom Z.cat hmid rfl (G₂.func.onHom ⟨Or.inl rfl⟩)
  let G : SliceHom (x3Slice p f α β hβα) Z :=
    { func :=
        { onObj := fun
            | .i0 => G₁.func.onObj false
            | .i1 => G₁.func.onObj true
            | .i2 => G₂.func.onObj true
          onHom := fun {i j} h =>
            match i, j with
            | .i0, .i0 => Z.cat.id (G₁.func.onObj false)
            | .i0, .i1 => g01
            | .i0, .i2 => Z.cat.comp g12 g01
            | .i1, .i0 => False.elim (Nat.not_succ_le_zero 0 h.down)
            | .i1, .i1 => Z.cat.id (G₁.func.onObj true)
            | .i1, .i2 => g12
            | .i2, .i0 => False.elim (Nat.not_succ_le_zero 1 h.down)
            | .i2, .i1 => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
            | .i2, .i2 => Z.cat.id (G₂.func.onObj true)
          map_id := fun i => by cases i <;> rfl
          map_comp := fun {i j k} g h => by
            cases i <;> cases j <;> cases k
            · exact (Z.cat.comp_id_left _).symm
            · exact (Z.cat.comp_id_right _).symm
            · exact (Z.cat.comp_id_right _).symm
            · exact False.elim (Nat.not_succ_le_zero 0 g.down)
            · exact (Z.cat.comp_id_left _).symm
            · rfl
            · exact False.elim (Nat.not_succ_le_zero 1 g.down)
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
            · exact (Z.cat.comp_id_left _).symm
            · exact False.elim (Nat.not_succ_le_zero 0 h.down)
            · exact False.elim (Nat.not_succ_le_zero 0 h.down)
            · exact False.elim (Nat.not_succ_le_zero 0 h.down)
            · exact False.elim (Nat.not_succ_le_zero 0 g.down)
            · exact (Z.cat.comp_id_left _).symm
            · exact (Z.cat.comp_id_right _).symm
            · exact False.elim (Nat.not_succ_le_zero 1 g.down)
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
            · exact (Z.cat.comp_id_left _).symm
            · exact False.elim (Nat.not_succ_le_zero 1 h.down)
            · exact False.elim (Nat.not_succ_le_zero 1 h.down)
            · exact False.elim (Nat.not_succ_le_zero 1 h.down)
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
            · exact False.elim (Nat.not_succ_le_zero 1 g.down)
            · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.down))
            · exact (Z.cat.comp_id_left _).symm }
      comm_obj := fun
        | .i0 => G₁.comm_obj false
        | .i1 => G₁.comm_obj true
        | .i2 => G₂.comm_obj true
      comm_hom := fun {i j} h => by
        have hg12 : castHom B (G₁.comm_obj true) (G₂.comm_obj true) (Z.proj.onHom g12) = β := by
          dsimp only [g12]
          rw [map_castHom Z.proj hmid rfl, castHom_trans]
          exact G₂.comm_hom ⟨Or.inl rfl⟩
        cases i <;> cases j
        · rw [Z.proj.map_id, castHom_id]; rfl
        · exact G₁.comm_hom ⟨Or.inl rfl⟩
        · dsimp only [x3Slice]
          refine (congrArg (castHom B (G₁.comm_obj false) (G₂.comm_obj true)) (Z.proj.map_comp g12 g01)).trans ?_
          refine (castHom_comp B (G₁.comm_obj false) (G₁.comm_obj true) (G₂.comm_obj true)
            (Z.proj.onHom g12) (Z.proj.onHom g01)).symm.trans ?_
          have hg01 : castHom B (G₁.comm_obj false) (G₁.comm_obj true) (Z.proj.onHom g01) = α :=
            G₁.comm_hom ⟨Or.inl rfl⟩
          exact (congrArg₂ B.comp hg12 hg01).trans hβα
        · exact False.elim (Nat.not_succ_le_zero 0 h.down)
        · rw [Z.proj.map_id, castHom_id]; rfl
        · exact hg12
        · exact False.elim (Nat.not_succ_le_zero 1 h.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.down))
        · rw [Z.proj.map_id, castHom_id]; rfl }
  refine ⟨G, ?_, ?_⟩
  · refine sliceHom_ext (fun i => by cases i <;> rfl) (fun {i j} h => by
      cases i <;> cases j
      · exact (G₁.func.map_id false).symm
      · rfl
      · rcases h.down with h1 | h2; cases h1; cases h2
      · exact (G₁.func.map_id true).symm)
  · refine sliceHom_ext (fun i => by cases i; exact hmid.symm; rfl) (fun {i j} h => by
      cases i <;> cases j
      · dsimp only [G, sliceComp, inRight, compFunctor]
        rw [castHom_id]; exact (G₂.func.map_id false).symm
      · dsimp only [G, g12, sliceComp, inRight, compFunctor]
        exact castHom_trans Z.cat hmid hmid.symm rfl rfl
          (G₂.func.onHom (⟨Or.inl rfl⟩ : (x2RightSlice p β).cat.Hom false true))
      · rcases h.down with h1 | h2; cases h1; cases h2
      · exact (G₂.func.map_id true).symm)

/-- The amalgamated free category `Y_free = p*(2₁) ⨿_{p*(1)} p*(2₂)` over `E`. -/
private structure Triple02 (a c : E.Obj) (ha : p.onObj a = p.onObj e₀) (hc : p.onObj c = p.onObj e₂) where
  mid : E.Obj
  he : p.onObj mid = b
  f₁ : E.Hom a mid
  f₂ : E.Hom mid c
  pf₁ : castHom B ha he (p.onHom f₁) = α
  pf₂ : castHom B he hc (p.onHom f₂) = β

/-- One-step vertical amalgamation relation on `Triple02`. -/
private def Rel02 {a c : E.Obj} {ha : p.onObj a = p.onObj e₀} {hc : p.onObj c = p.onObj e₂}
    (t₁ t₂ : Triple02 p (e₀ := e₀) (e₂ := e₂) (b := b) α β a c ha hc) : Prop :=
  ∃ v : E.Hom t₁.mid t₂.mid,
    castHom B t₁.he t₂.he (p.onHom v) = B.id b ∧
    E.comp v t₁.f₁ = t₂.f₁ ∧
    E.comp t₂.f₂ v = t₁.f₂

private def yFreeHom : PullbackObjCarrier p (x3Slice p f α β hβα) →
    PullbackObjCarrier p (x3Slice p f α β hβα) → Type 0
  | ⟨.i0, ea, hea⟩, ⟨.i2, ec, hec⟩ =>
    Quot (Rel02 p α β (a := ea) (c := ec) (ha := hea.symm) (hc := hec.symm))
  | a, c => PullbackHom a c

private def yFreeHomProj : {a c : PullbackObjCarrier p (x3Slice p f α β hβα)} →
    yFreeHom p f α β hβα a c → E.Hom a.e c.e
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩ =>
    Quot.lift (fun t => E.comp t.f₂ t.f₁) (fun t₁ t₂ ⟨v, _, hf₁, hf₂⟩ => by
      rw [← hf₂, E.comp_assoc, hf₁])
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩ => fun m => m.f
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩ => fun m => m.f
  | ⟨.i1, _, _⟩, ⟨.i0, _, _⟩ => fun m => m.f
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩ => fun m => m.f
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩ => fun m => m.f
  | ⟨.i2, _, _⟩, ⟨.i0, _, _⟩ => fun m => m.f
  | ⟨.i2, _, _⟩, ⟨.i1, _, _⟩ => fun m => m.f
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩ => fun m => m.f

private def yFreeId : (a : PullbackObjCarrier p (x3Slice p f α β hβα)) →
    yFreeHom p f α β hβα a a
  | ⟨.i0, ea, hea⟩ => (pullbackCat p (x3Slice p f α β hβα)).id ⟨.i0, ea, hea⟩
  | ⟨.i1, ea, hea⟩ => (pullbackCat p (x3Slice p f α β hβα)).id ⟨.i1, ea, hea⟩
  | ⟨.i2, ea, hea⟩ => (pullbackCat p (x3Slice p f α β hβα)).id ⟨.i2, ea, hea⟩

private def yFreeComp {a c d : PullbackObjCarrier p (x3Slice p f α β hβα)} :
    yFreeHom p f α β hβα c d → yFreeHom p f α β hβα a c → yFreeHom p f α β hβα a d :=
  match a, c, d with
  | ⟨.i0, ea, hea⟩, ⟨.i0, ec, hec⟩, ⟨.i2, ed, hed⟩ => fun g v =>
    Quot.lift
      (fun t => Quot.mk _
        { mid := t.mid
          he := t.he
          f₁ := E.comp t.f₁ v.f
          f₂ := t.f₂
          pf₁ := by
            have hv : castHom B hea.symm hec.symm (p.onHom v.f) = B.id (p.onObj e₀) := by
              have h := congrArg (castHom B hea.symm hec.symm) v.eq_hom.symm
              rw [castHom_trans] at h; exact h
            refine (congrArg (castHom B hea.symm t.he) (p.map_comp t.f₁ v.f)).trans ?_
            refine (castHom_comp B hea.symm hec.symm t.he (p.onHom t.f₁) (p.onHom v.f)).symm.trans ?_
            exact (congrArg₂ B.comp t.pf₁ hv).trans (B.comp_id_right α)
          pf₂ := t.pf₂ })
      (fun t₁ t₂ ⟨w, hw, hf₁, hf₂⟩ => Quot.sound ⟨w, hw, by rw [← E.comp_assoc, hf₁], hf₂⟩)
      g
  | ⟨.i0, ea, hea⟩, ⟨.i1, ec, hec⟩, ⟨.i2, ed, hed⟩ => fun g h =>
    Quot.mk _
      { mid := ec
        he := hec.symm
        f₁ := h.f
        f₂ := g.f
        pf₁ := by
          have hh := congrArg (castHom B hea.symm hec.symm) h.eq_hom.symm
          rw [castHom_trans] at hh; exact hh
        pf₂ := by
          have hg := congrArg (castHom B hec.symm hed.symm) g.eq_hom.symm
          rw [castHom_trans] at hg; exact hg }
  | ⟨.i0, ea, hea⟩, ⟨.i2, ec, hec⟩, ⟨.i2, ed, hed⟩ => fun w g =>
    Quot.lift
      (fun t => Quot.mk _
        { mid := t.mid
          he := t.he
          f₁ := t.f₁
          f₂ := E.comp w.f t.f₂
          pf₁ := t.pf₁
          pf₂ := by
            have hw : castHom B hec.symm hed.symm (p.onHom w.f) = B.id (p.onObj e₂) := by
              have h := congrArg (castHom B hec.symm hed.symm) w.eq_hom.symm
              rw [castHom_trans] at h; exact h
            refine (congrArg (castHom B t.he hed.symm) (p.map_comp w.f t.f₂)).trans ?_
            refine (castHom_comp B t.he hec.symm hed.symm (p.onHom w.f) (p.onHom t.f₂)).symm.trans ?_
            exact (congrArg₂ B.comp hw t.pf₂).trans (B.comp_id_left β) })
      (fun t₁ t₂ ⟨v, hv, hf₁, hf₂⟩ => Quot.sound ⟨v, hv, hf₁, by rw [E.comp_assoc, hf₂]⟩)
      g
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, ⟨.i0, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i0, _, _⟩, ⟨.i0, _, _⟩, ⟨.i1, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, ⟨.i0, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 0 g.u.down)
  | ⟨.i0, _, _⟩, ⟨.i1, _, _⟩, ⟨.i1, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 1 g.u.down)
  | ⟨.i0, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
  | ⟨.i1, _, _⟩, ⟨.i0, _, _⟩, ⟨_, _, _⟩ => fun _ h => False.elim (Nat.not_succ_le_zero 0 h.u.down)
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i0, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 0 g.u.down)
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i1, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i1, _, _⟩, ⟨.i1, _, _⟩, ⟨.i2, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 1 g.u.down)
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
  | ⟨.i1, _, _⟩, ⟨.i2, _, _⟩, ⟨.i2, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp
  | ⟨.i2, _, _⟩, ⟨.i0, _, _⟩, ⟨_, _, _⟩ => fun _ h => False.elim (Nat.not_succ_le_zero 1 h.u.down)
  | ⟨.i2, _, _⟩, ⟨.i1, _, _⟩, ⟨_, _, _⟩ => fun _ h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.u.down))
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i0, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 1 g.u.down)
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i1, _, _⟩ => fun g _ => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
  | ⟨.i2, _, _⟩, ⟨.i2, _, _⟩, ⟨.i2, _, _⟩ => (pullbackCat p (x3Slice p f α β hβα)).comp

private def yFreeCat : SmallCat where
  Obj := PullbackObjCarrier p (x3Slice p f α β hβα)
  Hom := yFreeHom p f α β hβα
  id := yFreeId p f α β hβα
  comp := yFreeComp p f α β hβα
  comp_id_left {a c} m := by
    rcases a with ⟨xa, ea, hea⟩
    rcases c with ⟨xc, ec, hec⟩
    cases xa <;> cases xc
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_left m
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_left m
    · refine Quot.inductionOn m (fun t => ?_)
      change Quot.mk _ { mid := t.mid, he := t.he, f₁ := t.f₁, f₂ := E.comp (E.id ec) t.f₂, pf₁ := _, pf₂ := _ } = Quot.mk _ t
      congr 1; cases t; dsimp only; congr 1; exact E.comp_id_left _
    · exact False.elim (Nat.not_succ_le_zero 0 m.u.down)
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_left m
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_left m
    · exact False.elim (Nat.not_succ_le_zero 1 m.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m.u.down))
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_left m
  comp_id_right {a c} m := by
    rcases a with ⟨xa, ea, hea⟩
    rcases c with ⟨xc, ec, hec⟩
    cases xa <;> cases xc
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_right m
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_right m
    · refine Quot.inductionOn m (fun t => ?_)
      change Quot.mk _ { mid := t.mid, he := t.he, f₁ := E.comp t.f₁ (E.id ea), f₂ := t.f₂, pf₁ := _, pf₂ := _ } = Quot.mk _ t
      congr 1; cases t; dsimp only; congr 1; exact E.comp_id_right _
    · exact False.elim (Nat.not_succ_le_zero 0 m.u.down)
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_right m
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_right m
    · exact False.elim (Nat.not_succ_le_zero 1 m.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m.u.down))
    · exact (pullbackCat p (x3Slice p f α β hβα)).comp_id_right m
  comp_assoc {a c d w} m₃ m₂ m₁ := by
    rcases a with ⟨xa, ea, hea⟩
    rcases c with ⟨xc, ec, hec⟩
    rcases d with ⟨xd, ed, hed⟩
    rcases w with ⟨xw, ew, hew⟩
    cases xa <;> cases xc <;> cases xd <;> cases xw
    -- i0 → i0 → i0 → *
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · refine Quot.inductionOn m₃ (fun t => ?_)
      apply congrArg (Quot.mk _)
      cases t
      dsimp only [yFreeComp]
      congr 1
      exact E.comp_assoc _ _ _
    -- i0 → i0 → i1 → *
    · exact False.elim (Nat.not_succ_le_zero 0 m₃.u.down)
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · rfl
    -- i0 → i0 → i2 → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · refine Quot.inductionOn m₂ (fun t => rfl)
    -- i0 → i1 → i0 → *
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    -- i0 → i1 → i1 → *
    · exact False.elim (Nat.not_succ_le_zero 0 m₃.u.down)
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · -- KEY CASE: i0 → i1 → i1 → i2! Connected by one vertical step Rel02!
      apply Quot.sound
      refine ⟨m₂.f, ?_, rfl, rfl⟩
      have hm₂ := congrArg (castHom B hec.symm hed.symm) m₂.eq_hom.symm
      rw [castHom_trans] at hm₂; exact hm₂
    -- i0 → i1 → i2 → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · rfl
    -- i0 → i2 → * → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · refine Quot.inductionOn m₁ (fun t => ?_)
      apply congrArg (Quot.mk _)
      cases t
      dsimp only [yFreeComp]
      congr 1
      exact E.comp_assoc _ _ _
    -- i1 → i0 → * → *
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₁.u.down)
    -- i1 → i1 → * → *
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 m₃.u.down)
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    -- i1 → i2 → * → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁
    -- i2 → i0 → * → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₁.u.down)
    -- i2 → i1 → * → *
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₁.u.down))
    -- i2 → i2 → * → *
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 1 m₂.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₂.u.down))
    · exact False.elim (Nat.not_succ_le_zero 1 m₃.u.down)
    · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ m₃.u.down))
    · exact (pullbackCat p _).comp_assoc m₃ m₂ m₁

private def yFreeSlice : SliceObj E where
  cat := yFreeCat p f α β hβα
  proj :=
    { onObj := fun a => a.e
      onHom := fun m => yFreeHomProj p f α β hβα m
      map_id := fun a => by rcases a with ⟨xa, _, _⟩; cases xa <;> rfl
      map_comp := fun {a c d} g h => by
        rcases a with ⟨xa, ea, hea⟩
        rcases c with ⟨xc, ec, hec⟩
        rcases d with ⟨xd, ed, hed⟩
        cases xa <;> cases xc <;> cases xd
        · rfl
        · rfl
        · refine Quot.inductionOn g (fun t => (E.comp_assoc t.f₂ t.f₁ h.f).symm)
        · exact False.elim (Nat.not_succ_le_zero 0 g.u.down)
        · rfl
        · rfl
        · exact False.elim (Nat.not_succ_le_zero 1 g.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
        · refine Quot.inductionOn h (fun t => E.comp_assoc g.f t.f₂ t.f₁)
        · exact False.elim (Nat.not_succ_le_zero 0 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 g.u.down)
        · rfl
        · rfl
        · exact False.elim (Nat.not_succ_le_zero 1 g.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
        · rfl
        · exact False.elim (Nat.not_succ_le_zero 1 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 1 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 1 h.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.u.down))
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.u.down))
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h.u.down))
        · exact False.elim (Nat.not_succ_le_zero 1 g.u.down)
        · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ g.u.down))
        · rfl }

private def phiLeftHom : {a c : PullbackObjCarrier p (x2LeftSlice p (e₀ := e₀) α)} →
    PullbackHom a c →
    yFreeHom p f α β hβα
      ((pullbackMap p (inLeft p f α β hβα)).func.onObj a)
      ((pullbackMap p (inLeft p f α β hβα)).func.onObj c)
  | ⟨false, _, _⟩, ⟨false, _, _⟩, m => (pullbackMap p (inLeft p f α β hβα)).func.onHom m
  | ⟨false, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (inLeft p f α β hβα)).func.onHom m
  | ⟨true, _, _⟩, ⟨false, _, _⟩, m => False.elim (by rcases m.u.down with h1 | h2; cases h1; cases h2)
  | ⟨true, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (inLeft p f α β hβα)).func.onHom m

private def phiLeft :
    SliceHom (pullbackObj p (x2LeftSlice p (e₀ := e₀) α)) (yFreeSlice p f α β hβα) where
  func :=
    { onObj := fun a => (pullbackMap p (inLeft p f α β hβα)).func.onObj a
      onHom := fun m => phiLeftHom p f α β hβα m
      map_id := fun a => by rcases a with ⟨xa, _, _⟩; cases xa <;> rfl
      map_comp := fun {a c d} g h => by
        rcases a with ⟨xa, _, _⟩
        rcases c with ⟨xc, _, _⟩
        rcases d with ⟨xd, _, _⟩
        cases xa <;> cases xc <;> cases xd
        · rfl
        · rfl
        · exact False.elim (by rcases g.u.down with h1 | h2; cases h1; cases h2)
        · rfl
        · exact False.elim (by rcases h.u.down with h1 | h2; cases h1; cases h2)
        · exact False.elim (by rcases h.u.down with h1 | h2; cases h1; cases h2)
        · exact False.elim (by rcases g.u.down with h1 | h2; cases h1; cases h2)
        · rfl }
  comm_obj _ := rfl
  comm_hom {a c} m := by
    rcases a with ⟨xa, _, _⟩
    rcases c with ⟨xc, _, _⟩
    cases xa <;> cases xc
    · rfl
    · rfl
    · exact False.elim (by rcases m.u.down with h1 | h2; cases h1; cases h2)
    · rfl

private def phiRightHom : {a c : PullbackObjCarrier p (x2RightSlice p (e₂ := e₂) β)} →
    PullbackHom a c →
    yFreeHom p f α β hβα
      ((pullbackMap p (inRight p f α β hβα)).func.onObj a)
      ((pullbackMap p (inRight p f α β hβα)).func.onObj c)
  | ⟨false, _, _⟩, ⟨false, _, _⟩, m => (pullbackMap p (inRight p f α β hβα)).func.onHom m
  | ⟨false, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (inRight p f α β hβα)).func.onHom m
  | ⟨true, _, _⟩, ⟨false, _, _⟩, m => False.elim (by rcases m.u.down with h1 | h2; cases h1; cases h2)
  | ⟨true, _, _⟩, ⟨true, _, _⟩, m => (pullbackMap p (inRight p f α β hβα)).func.onHom m

private def phiRight :
    SliceHom (pullbackObj p (x2RightSlice p (e₂ := e₂) β)) (yFreeSlice p f α β hβα) where
  func :=
    { onObj := fun a => (pullbackMap p (inRight p f α β hβα)).func.onObj a
      onHom := fun m => phiRightHom p f α β hβα m
      map_id := fun a => by rcases a with ⟨xa, _, _⟩; cases xa <;> rfl
      map_comp := fun {a c d} g h => by
        rcases a with ⟨xa, _, _⟩
        rcases c with ⟨xc, _, _⟩
        rcases d with ⟨xd, _, _⟩
        cases xa <;> cases xc <;> cases xd
        · rfl
        · rfl
        · exact False.elim (by rcases g.u.down with h1 | h2; cases h1; cases h2)
        · rfl
        · exact False.elim (by rcases h.u.down with h1 | h2; cases h1; cases h2)
        · exact False.elim (by rcases h.u.down with h1 | h2; cases h1; cases h2)
        · exact False.elim (by rcases g.u.down with h1 | h2; cases h1; cases h2)
        · rfl }
  comm_obj _ := rfl
  comm_hom {a c} m := by
    rcases a with ⟨xa, _, _⟩
    rcases c with ⟨xc, _, _⟩
    cases xa <;> cases xc
    · rfl
    · rfl
    · exact False.elim (by rcases m.u.down with h1 | h2; cases h1; cases h2)
    · rfl

include hβα in
private theorem exponentiable_implies_conduche_at (hexp : IsExponentiable p) :
    Nonempty (FactLift p f α β) ∧ ∀ L₁ L₂ : FactLift p f α β, FactZigzag L₁ L₂ := by
  rcases hexp with ⟨R, R_map, _, _, homEquiv, nat_left, _⟩
  let Y := yFreeSlice p f α β hβα
  let G₁ := homEquiv (x2LeftSlice p (e₀ := e₀) α) Y (phiLeft p f α β hβα)
  let G₂ := homEquiv (x2RightSlice p (e₂ := e₂) β) Y (phiRight p f α β hβα)
  have hphi_agree :
      sliceComp (phiLeft p f α β hβα) (pullbackMap p (jLeft p α)) =
      sliceComp (phiRight p f α β hβα) (pullbackMap p (jRight p β)) :=
    sliceHom_ext (fun _ => rfl) (fun _ => rfl)
  have hG_agree : sliceComp G₁ (jLeft p α) = sliceComp G₂ (jRight p β) := by
    rw [← nat_left Y (jLeft p α) (phiLeft p f α β hβα),
        ← nat_left Y (jRight p β) (phiRight p f α β hβα), hphi_agree]
  rcases x3Pushout p f α β hβα (R Y) G₁ G₂ hG_agree with ⟨G, hGL, hGR⟩
  let Ψ : SliceHom (pullbackObj p (x3Slice p f α β hβα)) Y :=
    (homEquiv (x3Slice p f α β hβα) Y).symm G
  have hΨL : sliceComp Ψ (pullbackMap p (inLeft p f α β hβα)) = phiLeft p f α β hβα := by
    apply (homEquiv (x2LeftSlice p (e₀ := e₀) α) Y).injective
    rw [nat_left Y (inLeft p f α β hβα) Ψ, (homEquiv _ Y).apply_symm_apply, hGL]
  have hΨR : sliceComp Ψ (pullbackMap p (inRight p f α β hβα)) = phiRight p f α β hβα := by
    apply (homEquiv (x2RightSlice p (e₂ := e₂) β) Y).injective
    rw [nat_left Y (inRight p f α β hβα) Ψ, (homEquiv _ Y).apply_symm_apply, hGR]
  -- Evaluate Ψ on objects (i0, e₀), (i1, mid), (i2, e₂):
  have hΨ0 : Ψ.func.onObj ⟨.i0, e₀, rfl⟩ = ⟨.i0, e₀, rfl⟩ :=
    congrArg (fun (K : SliceHom (pullbackObj p (x2LeftSlice p (e₀ := e₀) α)) Y) =>
      K.func.onObj ⟨false, e₀, rfl⟩) hΨL
  have hΨ2 : Ψ.func.onObj ⟨.i2, e₂, rfl⟩ = ⟨.i2, e₂, rfl⟩ :=
    congrArg (fun (K : SliceHom (pullbackObj p (x2RightSlice p (e₂ := e₂) β)) Y) =>
      K.func.onObj ⟨true, e₂, rfl⟩) hΨR
  let mf : PullbackHom (p := p) (X := x3Slice p f α β hβα) ⟨.i0, e₀, rfl⟩ ⟨.i2, e₂, rfl⟩ :=
    ⟨⟨Nat.zero_le 2⟩, f, rfl⟩
  let qf : yFreeHom p f α β hβα ⟨.i0, e₀, rfl⟩ ⟨.i2, e₂, rfl⟩ :=
    castHom Y.cat hΨ0 hΨ2 (Ψ.func.onHom mf)
  have hqf_proj : yFreeHomProj p f α β hβα qf = f := by
    have h1 := Ψ.comm_hom mf
    dsimp only [qf]
    have h2 : ∀ {a₁ a₂ c₁ c₂ : Y.cat.Obj} (ha : a₁ = a₂) (hc : c₁ = c₂) (m : Y.cat.Hom a₁ c₁),
        Y.proj.onHom (castHom Y.cat ha hc m) =
          castHom E (congrArg Y.proj.onObj ha) (congrArg Y.proj.onObj hc) (Y.proj.onHom m) :=
      fun ha hc m => map_castHom Y.proj ha hc m
    rw [show yFreeHomProj p f α β hβα (castHom Y.cat hΨ0 hΨ2 (Ψ.func.onHom mf)) =
          Y.proj.onHom (castHom Y.cat hΨ0 hΨ2 (Ψ.func.onHom mf)) from rfl,
        h2 hΨ0 hΨ2 (Ψ.func.onHom mf)]
    exact h1
  constructor
  · -- Existence of lifting:
    refine Quot.inductionOn (motive := fun q =>
        yFreeHomProj p f α β hβα (a := ⟨.i0, e₀, rfl⟩) (c := ⟨.i2, e₂, rfl⟩) q = f →
          Nonempty (FactLift p f α β))
      qf (fun t ht => ⟨⟨t.mid, t.he, t.f₁, t.f₂, t.pf₁, t.pf₂, ht⟩⟩) hqf_proj
  · -- Connectedness of liftings:
    intro L₁ L₂
    -- For any lifting L, Ψ maps mf to Quot.mk _ (toTriple L):
    have hΨ_lift : ∀ L : FactLift p f α β,
        qf = Quot.mk (Rel02 p α β (a := e₀) (c := e₂) (ha := rfl) (hc := rfl))
          ⟨L.mid, L.mid_eq, L.f₁, L.f₂, L.pf₁, L.pf₂⟩ := fun L => by
      have hΨ1 : Ψ.func.onObj ⟨.i1, L.mid, L.mid_eq.symm⟩ = ⟨.i1, L.mid, L.mid_eq.symm⟩ :=
        congrArg (fun (K : SliceHom (pullbackObj p (x2LeftSlice p (e₀ := e₀) α)) Y) =>
          K.func.onObj ⟨true, L.mid, L.mid_eq.symm⟩) hΨL
      let m1 : PullbackHom (p := p) (X := x3Slice p f α β hβα)
          ⟨.i0, e₀, rfl⟩ ⟨.i1, L.mid, L.mid_eq.symm⟩ :=
        ⟨⟨Nat.zero_le 1⟩, L.f₁, ((castHom_eq_iff B rfl L.mid_eq (p.onHom L.f₁) α).mp L.pf₁).symm⟩
      let m2 : PullbackHom (p := p) (X := x3Slice p f α β hβα)
          ⟨.i1, L.mid, L.mid_eq.symm⟩ ⟨.i2, e₂, rfl⟩ :=
        ⟨⟨Nat.le_succ 1⟩, L.f₂, ((castHom_eq_iff B L.mid_eq rfl (p.onHom L.f₂) β).mp L.pf₂).symm⟩
      have hmf : mf = (pullbackCat p (x3Slice p f α β hβα)).comp m2 m1 :=
        pullbackHom_ext rfl L.comp_eq.symm
      have hm1_eq : castHom Y.cat hΨ0 hΨ1 (Ψ.func.onHom m1) = m1 := by
        have hcast : ∀ {F₁ F₂ : SliceHom (pullbackObj p (x2LeftSlice p (e₀ := e₀) α)) Y}
            (hF : F₁ = F₂) (a c) (m : (pullbackObj p (x2LeftSlice p (e₀ := e₀) α)).cat.Hom a c),
            castHom Y.cat (congrArg (fun K => K.func.onObj a) hF)
              (congrArg (fun K => K.func.onObj c) hF) (F₁.func.onHom m) = F₂.func.onHom m := by
          intro _ _ hF _ _ _; cases hF; rfl
        exact hcast hΨL ⟨false, e₀, rfl⟩ ⟨true, L.mid, L.mid_eq.symm⟩ ⟨⟨Or.inl rfl⟩, L.f₁, m1.eq_hom⟩
      have hm2_eq : castHom Y.cat hΨ1 hΨ2 (Ψ.func.onHom m2) = m2 := by
        have hcast : ∀ {F₁ F₂ : SliceHom (pullbackObj p (x2RightSlice p (e₂ := e₂) β)) Y}
            (hF : F₁ = F₂) (a c) (m : (pullbackObj p (x2RightSlice p (e₂ := e₂) β)).cat.Hom a c),
            castHom Y.cat (congrArg (fun K => K.func.onObj a) hF)
              (congrArg (fun K => K.func.onObj c) hF) (F₁.func.onHom m) = F₂.func.onHom m := by
          intro _ _ hF _ _ _; cases hF; rfl
        exact hcast hΨR ⟨false, L.mid, L.mid_eq.symm⟩ ⟨true, e₂, rfl⟩ ⟨⟨Or.inl rfl⟩, L.f₂, m2.eq_hom⟩
      dsimp only [qf]
      have h1 : Ψ.func.onHom mf = Y.cat.comp (Ψ.func.onHom m2) (Ψ.func.onHom m1) :=
        (congrArg Ψ.func.onHom hmf).trans (Ψ.func.map_comp m2 m1)
      refine (congrArg (castHom Y.cat hΨ0 hΨ2) h1).trans ?_
      refine (castHom_comp Y.cat hΨ0 hΨ1 hΨ2 (Ψ.func.onHom m2) (Ψ.func.onHom m1)).symm.trans ?_
      rw [hm1_eq, hm2_eq]
      rfl
    have hqeq : Quot.mk (Rel02 p α β (a := e₀) (c := e₂) (ha := rfl) (hc := rfl))
          ⟨L₁.mid, L₁.mid_eq, L₁.f₁, L₁.f₂, L₁.pf₁, L₁.pf₂⟩ =
        Quot.mk (Rel02 p α β (a := e₀) (c := e₂) (ha := rfl) (hc := rfl))
          ⟨L₂.mid, L₂.mid_eq, L₂.f₁, L₂.f₂, L₂.pf₁, L₂.pf₂⟩ :=
      (hΨ_lift L₁).symm.trans (hΨ_lift L₂)
    -- Lift the predicate "reachable from L₁ via FactZigzag" across Quot (Rel02):
    let P : Triple02 p α β e₀ e₂ rfl rfl → Prop := fun t =>
      ∀ hcomp : E.comp t.f₂ t.f₁ = f, FactZigzag L₁ ⟨t.mid, t.he, t.f₁, t.f₂, t.pf₁, t.pf₂, hcomp⟩
    have hP_resp : ∀ t₁ t₂, Rel02 p α β t₁ t₂ → P t₁ = P t₂ := fun t₁ t₂ ⟨v, hv, hf₁, hf₂⟩ => by
      apply propext
      constructor
      · intro h₁ hcomp₂
        have hcomp₁ : E.comp t₁.f₂ t₁.f₁ = f := by rw [← hf₂, E.comp_assoc, hf₁, hcomp₂]
        have hstep : FactStep ⟨t₁.mid, t₁.he, t₁.f₁, t₁.f₂, t₁.pf₁, t₁.pf₂, hcomp₁⟩
            ⟨t₂.mid, t₂.he, t₂.f₁, t₂.f₂, t₂.pf₁, t₂.pf₂, hcomp₂⟩ := ⟨v, hv, hf₁, hf₂⟩
        have htrans : ∀ {A B C : FactLift p f α β}, FactZigzag A B → FactZigzag B C → FactZigzag A C := by
          intro A B C hAB hBC
          induction hAB with
          | refl _ => exact hBC
          | fwd s _ ih => exact .fwd s (ih hBC)
          | bwd s _ ih => exact .bwd s (ih hBC)
        exact htrans (h₁ hcomp₁) (.fwd hstep (.refl _))
      · intro h₂ hcomp₁
        have hcomp₂ : E.comp t₂.f₂ t₂.f₁ = f := by rw [← hf₁, ← E.comp_assoc, hf₂, hcomp₁]
        have hstep : FactStep ⟨t₁.mid, t₁.he, t₁.f₁, t₁.f₂, t₁.pf₁, t₁.pf₂, hcomp₁⟩
            ⟨t₂.mid, t₂.he, t₂.f₁, t₂.f₂, t₂.pf₁, t₂.pf₂, hcomp₂⟩ := ⟨v, hv, hf₁, hf₂⟩
        have htrans : ∀ {A B C : FactLift p f α β}, FactZigzag A B → FactZigzag B C → FactZigzag A C := by
          intro A B C hAB hBC
          induction hAB with
          | refl _ => exact hBC
          | fwd s _ ih => exact .fwd s (ih hBC)
          | bwd s _ ih => exact .bwd s (ih hBC)
        exact htrans (h₂ hcomp₂) (.bwd hstep (.refl _))
    let Pq : Quot (Rel02 p α β (a := e₀) (c := e₂) (ha := rfl) (hc := rfl)) → Prop :=
      Quot.lift P hP_resp
    have hP1 : Pq (Quot.mk _ ⟨L₁.mid, L₁.mid_eq, L₁.f₁, L₁.f₂, L₁.pf₁, L₁.pf₂⟩) :=
      fun _ => FactZigzag.refl L₁
    have hP2 : Pq (Quot.mk _ ⟨L₂.mid, L₂.mid_eq, L₂.f₁, L₂.f₂, L₂.pf₁, L₂.pf₂⟩) :=
      hqeq ▸ hP1
    exact hP2 L₂.comp_eq

end ExpToConduche

private theorem giraud_conduche {E B : SmallCat} (p : CatFunctor E B) :
    IsExponentiable p ↔ IsConduche p :=
  ⟨fun hexp _ _ f _ α β hβα => exponentiable_implies_conduche_at p f α β hβα hexp,
   conduche_implies_exponentiable p⟩

/-! ### Part 4: Concrete Positive and Negative Witnesses -/

private theorem collapse32_conduche : IsConduche collapse32 := by
  intro e₀ e₂ f b α β _
  -- Helper: any two liftings in `cat3` are ordered by `obj3Rank`, hence connected by a single step!
  have hstep_le : ∀ (L₁ L₂ : FactLift collapse32 f α β),
      obj3Rank L₁.mid ≤ obj3Rank L₂.mid → FactStep L₁ L₂ := fun L₁ L₂ hle =>
    ⟨⟨hle⟩, ulift_prop_eq _ _, rfl, rfl⟩
  have hconn : ∀ (L₁ L₂ : FactLift collapse32 f α β), FactZigzag L₁ L₂ := fun L₁ L₂ =>
    match Nat.le_total (obj3Rank L₁.mid) (obj3Rank L₂.mid) with
    | Or.inl hle => .fwd (hstep_le L₁ L₂ hle) (.refl _)
    | Or.inr hge => .bwd (hstep_le L₂ L₁ hge) (.refl _)
  refine ⟨?_, hconn⟩
  cases e₀ <;> cases e₂ <;> cases b
  · exact ⟨⟨.i0, rfl, ⟨Nat.le_refl 0⟩, ⟨Nat.le_refl 0⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact False.elim (by rcases β.down with h1 | h2; cases h1; cases h2)
  · exact ⟨⟨.i0, rfl, ⟨Nat.le_refl 0⟩, ⟨Nat.zero_le 1⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact False.elim (by rcases β.down with h1 | h2; cases h1; cases h2)
  · exact ⟨⟨.i0, rfl, ⟨Nat.le_refl 0⟩, ⟨Nat.zero_le 2⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.i2, rfl, ⟨Nat.zero_le 2⟩, ⟨Nat.le_refl 2⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact False.elim (Nat.not_succ_le_zero 0 f.down)
  · exact False.elim (Nat.not_succ_le_zero 0 f.down)
  · exact ⟨⟨.i1, rfl, ⟨Nat.le_refl 1⟩, ⟨Nat.le_refl 1⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact False.elim (by rcases β.down with h1 | h2; cases h1; cases h2)
  · exact ⟨⟨.i1, rfl, ⟨Nat.le_refl 1⟩, ⟨Nat.le_succ 1⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.i2, rfl, ⟨Nat.le_succ 1⟩, ⟨Nat.le_refl 2⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact False.elim (Nat.not_succ_le_zero 1 f.down)
  · exact False.elim (Nat.not_succ_le_zero 1 f.down)
  · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ f.down))
  · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ f.down))
  · exact False.elim (by rcases α.down with h1 | h2; cases h1; cases h2)
  · exact ⟨⟨.i2, rfl, ⟨Nat.le_refl 2⟩, ⟨Nat.le_refl 2⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩

private theorem clause2 :
    IsConduche collapse32 ∧ IsExponentiable collapse32 ∧
      ∃ (L₁ L₂ : FactLift collapse32 (⟨Nat.zero_le 2⟩ : cat3.Hom .i0 .i2)
          (cat2.id false) (⟨Or.inl rfl⟩ : cat2.Hom false true)),
        L₁.mid ≠ L₂.mid ∧ FactStep L₁ L₂ := by
  refine ⟨collapse32_conduche, (giraud_conduche collapse32).mpr collapse32_conduche, ?_⟩
  let L₁ : FactLift collapse32 (⟨Nat.zero_le 2⟩ : cat3.Hom .i0 .i2)
      (cat2.id false) (⟨Or.inl rfl⟩ : cat2.Hom false true) :=
    ⟨.i0, rfl, ⟨Nat.le_refl 0⟩, ⟨Nat.zero_le 2⟩, rfl, rfl, rfl⟩
  let L₂ : FactLift collapse32 (⟨Nat.zero_le 2⟩ : cat3.Hom .i0 .i2)
      (cat2.id false) (⟨Or.inl rfl⟩ : cat2.Hom false true) :=
    ⟨.i1, rfl, ⟨Nat.zero_le 1⟩, ⟨Nat.le_succ 1⟩, rfl, rfl, rfl⟩
  exact ⟨L₁, L₂, fun h => Obj3.noConfusion h, ⟨⟨Nat.zero_le 1⟩, rfl, rfl, rfl⟩⟩

private theorem skip23_not_conduche : ¬ IsConduche skip23 := by
  intro hc
  have h := (hc (⟨Or.inl rfl⟩ : cat2.Hom false true)
    (⟨Nat.zero_le 1⟩ : cat3.Hom .i0 .i1) (⟨Nat.le_succ 1⟩ : cat3.Hom .i1 .i2) rfl).1
  rcases h with ⟨L⟩
  cases hmid : L.mid
  · have hm := L.mid_eq; rw [hmid] at hm; exact Obj3.noConfusion hm
  · have hm := L.mid_eq; rw [hmid] at hm; exact Obj3.noConfusion hm

private theorem clause3 : ¬ IsConduche skip23 ∧ ¬ IsExponentiable skip23 :=
  ⟨skip23_not_conduche, fun he => skip23_not_conduche ((giraud_conduche skip23).mp he)⟩

private theorem diamTo3_lifts_exist :
    ∀ {e₀ e₂ : catDiam.Obj} (f : catDiam.Hom e₀ e₂) {b : cat3.Obj}
      (α : cat3.Hom (diamTo3.onObj e₀) b) (β : cat3.Hom b (diamTo3.onObj e₂)),
      cat3.comp β α = diamTo3.onHom f → Nonempty (FactLift diamTo3 f α β) := by
  intro e₀ e₂ f b α β _
  have hf := f.down
  have hα := α.down
  have hβ := β.down
  cases e₀ <;> cases e₂ <;> cases b <;> simp [diamLe, diamTo3, obj3Rank] at hf hα hβ
  · exact ⟨⟨.d0, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d0, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1a, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d0, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1b, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d0, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1a, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d2, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1a, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1a, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d2, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1b, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d1b, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d2, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩
  · exact ⟨⟨.d2, rfl, ⟨trivial⟩, ⟨trivial⟩, ulift_prop_eq _ _, ulift_prop_eq _ _, rfl⟩⟩

private theorem diamTo3_not_conduche : ¬ IsConduche diamTo3 := by
  intro hc
  let f : catDiam.Hom .d0 .d2 := ⟨trivial⟩
  let α : cat3.Hom .i0 .i1 := ⟨Nat.zero_le 1⟩
  let β : cat3.Hom .i1 .i2 := ⟨Nat.le_succ 1⟩
  let L₁ : FactLift diamTo3 f α β := ⟨.d1a, rfl, ⟨trivial⟩, ⟨trivial⟩, rfl, rfl, rfl⟩
  let L₂ : FactLift diamTo3 f α β := ⟨.d1b, rfl, ⟨trivial⟩, ⟨trivial⟩, rfl, rfl, rfl⟩
  have hzz : FactZigzag L₁ L₂ := (hc f α β rfl).2 L₁ L₂
  have hstep_eq : ∀ {A B : FactLift diamTo3 f α β}, FactStep A B → A.mid = B.mid := by
    intro A B ⟨v, _, _, _⟩
    have hv := v.down
    have hA := A.mid_eq
    have hB := B.mid_eq
    cases hmA : A.mid <;> cases hmB : B.mid <;> simp [hmA, hmB, diamLe, diamTo3] at hv hA hB ⊢ <;> rfl
  have hzz_eq : ∀ {A B : FactLift diamTo3 f α β}, FactZigzag A B → A.mid = B.mid := by
    intro A B hz
    induction hz with
    | refl _ => rfl
    | fwd s _ ih => exact (hstep_eq s).trans ih
    | bwd s _ ih => exact (hstep_eq s).symm.trans ih
  exact ObjDiam.noConfusion (hzz_eq hzz)

private theorem clause4 :
    (∀ {e₀ e₂ : catDiam.Obj} (f : catDiam.Hom e₀ e₂) {b : cat3.Obj}
        (α : cat3.Hom (diamTo3.onObj e₀) b) (β : cat3.Hom b (diamTo3.onObj e₂)),
        cat3.comp β α = diamTo3.onHom f → Nonempty (FactLift diamTo3 f α β)) ∧
      ¬ IsConduche diamTo3 ∧ ¬ IsExponentiable diamTo3 :=
  ⟨diamTo3_lifts_exist, diamTo3_not_conduche,
   fun he => diamTo3_not_conduche ((giraud_conduche diamTo3).mp he)⟩

end OMA.P_mo_476600

theorem OMA.solution : type_of% @OMA.S_mo_476600.main :=
  ⟨fun p => OMA.P_mo_476600.giraud_conduche p,
   OMA.P_mo_476600.clause2,
   OMA.P_mo_476600.clause3,
   OMA.P_mo_476600.clause4⟩
