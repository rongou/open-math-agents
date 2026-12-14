import OMAStatements.S_mo_491828

namespace OMA.P_mo_491828

open OMA.S_mo_491828

private lemma SmallPShHom.ext {A : SymMonCat} {F G : SmallPSh A} {α β : SmallPShHom F G}
    (h : ∀ (a : A.Obj) (x : F.obj a), α.app a x = β.app a x) : α = β := by
  cases α
  cases β
  congr 1
  funext a x
  exact h a x

private lemma LargePShHom.ext {A : SymMonCat} {X Y : LargePSh A} {α β : LargePShHom X Y}
    (h : ∀ (a : A.Obj) (x : X.obj a), α.app a x = β.app a x) : α = β := by
  cases α
  cases β
  congr 1
  funext a x
  exact h a x

private lemma MetaPShHom.ext {A : SymMonCat} {X Y : MetaPSh A} {α β : MetaPShHom X Y}
    (h : ∀ (F : SmallPSh A) (x : X.obj F), α.app F x = β.app F x) : α = β := by
  cases α
  cases β
  congr 1
  funext F x
  exact h F x

/-- Yoneda morphism `y(a) → F` corresponding to `x ∈ F(a)`. -/
private def yonedaMap (A : SymMonCat) (F : SmallPSh A) (a : A.Obj) (x : F.obj a) :
    SmallPShHom (smallYoneda A a) F where
  app _ g := F.map g x
  nat h g := F.map_comp g h x

private lemma yonedaMap_id (A : SymMonCat) (a : A.Obj) :
    yonedaMap A (smallYoneda A a) a (A.id a) = SmallPShHom.id (smallYoneda A a) := by
  apply SmallPShHom.ext
  intro b g
  exact A.id_comp g

private lemma yonedaMap_map {A : SymMonCat} (F : SmallPSh A) {a b : A.Obj}
    (u : A.Hom a b) (x : F.obj b) :
    yonedaMap A F a (F.map u x) = SmallPShHom.comp (yonedaMap A F b x) (smallYonedaMap u) := by
  apply SmallPShHom.ext
  intro c g
  exact (F.map_comp u g x).symm

private lemma yonedaMap_comp {A : SymMonCat} {F G : SmallPSh A} (p : SmallPShHom F G)
    (a : A.Obj) (x : F.obj a) :
    yonedaMap A G a (p.app a x) = SmallPShHom.comp p (yonedaMap A F a x) := by
  apply SmallPShHom.ext
  intro b g
  exact (p.nat g x).symm

private lemma smallPShHom_eq_yonedaMap {A : SymMonCat} {F : SmallPSh A} {a : A.Obj}
    (α : SmallPShHom (smallYoneda A a) F) :
    α = yonedaMap A F a (α.app a (A.id a)) := by
  apply SmallPShHom.ext
  intro b g
  change α.app b g = F.map g (α.app a (A.id a))
  rw [← α.nat g (A.id a)]
  change α.app b g = α.app b (A.comp (A.id a) g)
  rw [A.id_comp]

private lemma smallPShHom_eq_smallYonedaMap {A : SymMonCat} {a b : A.Obj}
    (α : SmallPShHom (smallYoneda A a) (smallYoneda A b)) :
    α = smallYonedaMap (α.app a (A.id a)) := by
  apply SmallPShHom.ext
  intro c g
  have hnat := α.nat g (A.id a)
  change α.app c (A.comp (A.id a) g) = A.comp (α.app a (A.id a)) g at hnat
  rw [A.id_comp] at hnat
  exact hnat

/-! ### Part 1: Yoneda factorization `y^*(ŷ(F)) ≅ lift(F)` -/

private lemma precompLargeYonedaToLift_bijective (A : SymMonCat) (F : SmallPSh A) (a : A.Obj) :
    Function.Bijective ((precompLargeYonedaToLift A F).app a) := by
  refine ⟨fun α₁ α₂ h => ?_, fun x => ⟨ULift.up (yonedaMap A F a x.down), ?_⟩⟩
  · have hv : α₁.down.app a (A.id a) = α₂.down.app a (A.id a) := congrArg ULift.down h
    cases α₁ with
    | up f₁ =>
      cases α₂ with
      | up f₂ =>
        apply congrArg ULift.up
        rw [smallPShHom_eq_yonedaMap f₁, smallPShHom_eq_yonedaMap f₂, hv]
  · apply congrArg ULift.up
    exact F.map_id a x.down

/-! ### Part 2: Question 1 — Strong symmetric monoidality of `y^*` -/

private lemma precompUnitMap_bijective (A : SymMonCat) (a : A.Obj) :
    Function.Bijective ((precompUnitMap A).app a) := by
  refine ⟨fun f₁ f₂ h => ?_, fun α => ⟨ULift.up (α.down.app a (A.id a)), ?_⟩⟩
  · cases f₁ with
    | up u₁ =>
      cases f₂ with
      | up u₂ =>
        have hm : smallYonedaMap u₁ = smallYonedaMap u₂ := congrArg ULift.down h
        have happ := congrArg (fun φ : SmallPShHom (smallYoneda A a) (smallYoneda A A.unit) =>
          φ.app a (A.id a)) hm
        change A.comp u₁ (A.id a) = A.comp u₂ (A.id a) at happ
        exact congrArg ULift.up ((A.comp_id u₁).symm.trans (happ.trans (A.comp_id u₂)))
  · cases α with
    | up φ =>
      apply congrArg ULift.up
      exact (smallPShHom_eq_smallYonedaMap φ).symm

/-- Inverse of `(precompDayMap A X Y).app a`, obtained by applying the co-Yoneda lemma inside
the Day convolution coend. -/
private def precompDayInv (A : SymMonCat) (X Y : MetaPSh A) (a : A.Obj) :
    (precompYoneda A (metaDayConv A X Y)).obj a →
      (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift
    (fun d => Quot.lift
      (fun s => Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
        s.a₁ s.a₂
        (X.map (yonedaMap A d.G₁ s.a₁ s.x₁) d.x₁)
        (Y.map (yonedaMap A d.G₂ s.a₂ s.x₂) d.x₂)
        s.mor))
      (fun _ _ h => by
        cases h with
        | step u v x₁ x₂ m =>
          rw [yonedaMap_map, yonedaMap_map, X.map_comp, Y.map_comp]
          exact Quot.sound (LargeDayRel.step (X := precompYoneda A X) (Y := precompYoneda A Y)
            u v (X.map (yonedaMap A d.G₁ _ x₁) d.x₁) (Y.map (yonedaMap A d.G₂ _ x₂) d.x₂) m))
      (d.mor.app a (A.id a)))
    (fun _ _ h => by
      cases h with
      | step p q x₁ x₂ φ =>
        have hq : ∀ (t : (smallDayConv A _ _).obj a),
            Quot.lift
              (fun s => Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
                s.a₁ s.a₂
                (X.map (yonedaMap A _ s.a₁ s.x₁) (X.map p x₁))
                (Y.map (yonedaMap A _ s.a₂ s.x₂) (Y.map q x₂))
                s.mor))
              (fun _ _ h => by
                cases h with
                | step u v g₁ g₂ m =>
                  rw [yonedaMap_map, yonedaMap_map, X.map_comp, Y.map_comp]
                  exact Quot.sound (LargeDayRel.step (X := precompYoneda A X) (Y := precompYoneda A Y)
                    u v (X.map (yonedaMap A _ _ g₁) (X.map p x₁))
                    (Y.map (yonedaMap A _ _ g₂) (Y.map q x₂)) m))
              t =
            Quot.lift
              (fun s => Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
                s.a₁ s.a₂
                (X.map (yonedaMap A _ s.a₁ s.x₁) x₁)
                (Y.map (yonedaMap A _ s.a₂ s.x₂) x₂)
                s.mor))
              (fun _ _ h => by
                cases h with
                | step u v g₁ g₂ m =>
                  rw [yonedaMap_map, yonedaMap_map, X.map_comp, Y.map_comp]
                  exact Quot.sound (LargeDayRel.step (X := precompYoneda A X) (Y := precompYoneda A Y)
                    u v (X.map (yonedaMap A _ _ g₁) x₁) (Y.map (yonedaMap A _ _ g₂) x₂) m))
              ((smallDayMap p q).app a t) := by
          refine Quot.ind (fun s => ?_)
          change Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
              s.a₁ s.a₂
              (X.map (yonedaMap A _ s.a₁ s.x₁) (X.map p x₁))
              (Y.map (yonedaMap A _ s.a₂ s.x₂) (Y.map q x₂))
              s.mor) =
            Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
              s.a₁ s.a₂
              (X.map (yonedaMap A _ s.a₁ (p.app s.a₁ s.x₁)) x₁)
              (Y.map (yonedaMap A _ s.a₂ (q.app s.a₂ s.x₂)) x₂)
              s.mor)
          rw [yonedaMap_comp, yonedaMap_comp, X.map_comp, Y.map_comp]
        exact hq (φ.app a (A.id a)))

private lemma precompDayInv_left_inv (A : SymMonCat) (X Y : MetaPSh A) (a : A.Obj)
    (z : (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a) :
    precompDayInv A X Y a ((precompDayMap A X Y).app a z) = z := by
  revert z
  refine Quot.ind (fun d => ?_)
  cases d with
  | mk a₁ a₂ x₁ x₂ mor =>
    apply congrArg (Quot.mk _)
    change LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
        a₁ a₂
        (X.map (yonedaMap A (smallYoneda A a₁) a₁ (A.id a₁)) x₁)
        (Y.map (yonedaMap A (smallYoneda A a₂) a₂ (A.id a₂)) x₂)
        (A.comp mor (A.id a)) =
      LargeDayGen.mk a₁ a₂ x₁ x₂ mor
    rw [yonedaMap_id, yonedaMap_id]
    congr 1
    · exact X.map_id (smallYoneda A a₁) x₁
    · exact Y.map_id (smallYoneda A a₂) x₂
    · exact A.comp_id mor

private lemma precompDayInv_right_inv (A : SymMonCat) (X Y : MetaPSh A) (a : A.Obj)
    (w : (precompYoneda A (metaDayConv A X Y)).obj a) :
    (precompDayMap A X Y).app a (precompDayInv A X Y a w) = w := by
  revert w
  refine Quot.ind (fun d => ?_)
  have haux : ∀ (q : (smallDayConv A d.G₁ d.G₂).obj a),
      d.mor.app a (A.id a) = q →
      (precompDayMap A X Y).app a (Quot.lift
        (fun s => Quot.mk _ (LargeDayGen.mk (X := precompYoneda A X) (Y := precompYoneda A Y)
          s.a₁ s.a₂
          (X.map (yonedaMap A d.G₁ s.a₁ s.x₁) d.x₁)
          (Y.map (yonedaMap A d.G₂ s.a₂ s.x₂) d.x₂)
          s.mor))
        (fun _ _ h => by
          cases h with
          | step u v x₁ x₂ m =>
            rw [yonedaMap_map, yonedaMap_map, X.map_comp, Y.map_comp]
            exact Quot.sound (LargeDayRel.step (X := precompYoneda A X) (Y := precompYoneda A Y)
              u v (X.map (yonedaMap A d.G₁ _ x₁) d.x₁) (Y.map (yonedaMap A d.G₂ _ x₂) d.x₂) m))
        q) = Quot.mk _ d := by
    refine Quot.ind (fun s hq => ?_)
    let φs : SmallPShHom (smallYoneda A a) (smallDayConv A (smallYoneda A s.a₁) (smallYoneda A s.a₂)) := {
      app := fun b g => Quot.mk _ (SmallDayGen.mk (F := smallYoneda A s.a₁) (G := smallYoneda A s.a₂)
        s.a₁ s.a₂ (A.id s.a₁) (A.id s.a₂) (A.comp s.mor g))
      nat := fun h g => by
        change Quot.mk _ (SmallDayGen.mk (F := smallYoneda A s.a₁) (G := smallYoneda A s.a₂)
            s.a₁ s.a₂ (A.id s.a₁) (A.id s.a₂) (A.comp s.mor (A.comp g h))) =
          Quot.mk _ (SmallDayGen.mk (F := smallYoneda A s.a₁) (G := smallYoneda A s.a₂)
            s.a₁ s.a₂ (A.id s.a₁) (A.id s.a₂) (A.comp (A.comp s.mor g) h))
        rw [A.comp_assoc]
    }
    have hrel := Quot.sound (MetaDayRel.step (X := X) (Y := Y) (F := smallYoneda A a)
      (yonedaMap A d.G₁ s.a₁ s.x₁) (yonedaMap A d.G₂ s.a₂ s.x₂) d.x₁ d.x₂ φs)
    refine hrel.trans ?_
    congr 1
    cases d with
    | mk G₁ G₂ x₁ x₂ mor =>
      congr 1
      apply SmallPShHom.ext
      intro b g
      change Quot.mk _ (SmallDayGen.mk (F := G₁) (G := G₂)
          s.a₁ s.a₂ (G₁.map (A.id s.a₁) s.x₁) (G₂.map (A.id s.a₂) s.x₂) (A.comp s.mor g)) =
        mor.app b g
      rw [G₁.map_id, G₂.map_id]
      have hnat := mor.nat g (A.id a)
      change mor.app b (A.comp (A.id a) g) = (smallDayConv A G₁ G₂).map g (mor.app a (A.id a)) at hnat
      rw [A.id_comp, hq] at hnat
      exact hnat.symm
  exact haux (d.mor.app a (A.id a)) rfl

private lemma precompDayMap_bijective (A : SymMonCat) (X Y : MetaPSh A) (a : A.Obj) :
    Function.Bijective ((precompDayMap A X Y).app a) := by
  refine ⟨fun z₁ z₂ h => ?_, fun w => ⟨precompDayInv A X Y a w, precompDayInv_right_inv A X Y a w⟩⟩
  rw [← precompDayInv_left_inv A X Y a z₁, ← precompDayInv_left_inv A X Y a z₂, h]

/-! ### Part 3: Question 2 — Adjoint triple `Lan_y ⊣ y^* ⊣ Ran_y` and full faithfulness -/

private def lanAdjEquiv (A : SymMonCat) (H : LargePSh A) (X : MetaPSh A) :
    MetaPShHom (lanYoneda A H) X ≃ LargePShHom H (precompYoneda A X) where
  toFun Φ := {
    app := fun a h => Φ.app (smallYoneda A a) (Quot.mk _ ⟨a, h, SmallPShHom.id (smallYoneda A a)⟩)
    nat := fun {a b} f h => by
      have hnat := Φ.nat (smallYonedaMap f)
        (Quot.mk (@LanRel A H (smallYoneda A b)) ⟨b, h, SmallPShHom.id (smallYoneda A b)⟩)
      have hrel := Quot.sound (LanRel.step (H := H) (F := smallYoneda A a)
        f h (SmallPShHom.id (smallYoneda A a)))
      exact (congrArg (Φ.app (smallYoneda A a)) hrel).trans hnat
  }
  invFun ψ := {
    app := fun F => Quot.lift
      (fun d => X.map d.mor (ψ.app d.a d.val))
      (fun _ _ h => by
        cases h with
        | step f x α =>
          have hnat := ψ.nat f x
          change X.map α (ψ.app _ (H.map f x)) =
            X.map (SmallPShHom.comp (smallYonedaMap f) α) (ψ.app _ x)
          rw [hnat]
          exact (X.map_comp (smallYonedaMap f) α (ψ.app _ x)).symm)
    nat := fun α => Quot.ind (fun d => by
      change X.map (SmallPShHom.comp d.mor α) (ψ.app d.a d.val) =
        X.map α (X.map d.mor (ψ.app d.a d.val))
      exact X.map_comp d.mor α (ψ.app d.a d.val))
  }
  left_inv Φ := by
    apply MetaPShHom.ext
    intro F
    refine Quot.ind (fun d => ?_)
    have hnat := Φ.nat d.mor
      (Quot.mk (@LanRel A H (smallYoneda A d.a)) ⟨d.a, d.val, SmallPShHom.id (smallYoneda A d.a)⟩)
    exact hnat.symm
  right_inv ψ := by
    apply LargePShHom.ext
    intro a h
    change X.map (SmallPShHom.id (smallYoneda A a)) (ψ.app a h) = ψ.app a h
    exact X.map_id (smallYoneda A a) (ψ.app a h)

private def lanUnitInv (A : SymMonCat) (H : LargePSh A) (a : A.Obj) :
    (precompYoneda A (lanYoneda A H)).obj a → H.obj a :=
  Quot.lift
    (fun d => H.map (d.mor.app a (A.id a)) d.val)
    (fun _ _ h => by
      cases h with
      | step f x α =>
        change H.map (α.app a (A.id a)) (H.map f x) = H.map (A.comp f (α.app a (A.id a))) x
        exact (H.map_comp f (α.app a (A.id a)) x).symm)

private lemma lanUnit_bijective (A : SymMonCat) (H : LargePSh A) (a : A.Obj) :
    Function.Bijective ((lanUnit A H).app a) := by
  refine ⟨fun x₁ x₂ h => ?_, fun w => ⟨lanUnitInv A H a w, ?_⟩⟩
  · have hi := congrArg (lanUnitInv A H a) h
    change H.map (A.id a) x₁ = H.map (A.id a) x₂ at hi
    rw [H.map_id, H.map_id] at hi
    exact hi
  · revert w
    refine Quot.ind (fun d => ?_)
    change Quot.mk _ (LanGen.mk a (H.map (d.mor.app a (A.id a)) d.val)
        (SmallPShHom.id (smallYoneda A a))) =
      Quot.mk _ d
    have hrel := Quot.sound (LanRel.step (H := H) (F := smallYoneda A a)
      (d.mor.app a (A.id a)) d.val (SmallPShHom.id (smallYoneda A a)))
    refine hrel.trans ?_
    congr 1
    cases d with
    | mk b val mor =>
      congr 1
      exact (smallPShHom_eq_smallYonedaMap mor).symm

private def ranAdjEquiv (A : SymMonCat) (X : MetaPSh A) (H : LargePSh A) :
    LargePShHom (precompYoneda A X) H ≃ MetaPShHom X (ranYoneda A H) where
  toFun φ := {
    app := fun F x => {
      app := fun a u => φ.app a (X.map (yonedaMap A F a u.down) x)
      nat := fun {a b} f u => by
        change φ.app a (X.map (yonedaMap A F a (F.map f u.down)) x) =
          H.map f (φ.app b (X.map (yonedaMap A F b u.down) x))
        rw [yonedaMap_map, X.map_comp]
        exact φ.nat f (X.map (yonedaMap A F b u.down) x)
    }
    nat := fun α x => by
      apply LargePShHom.ext
      intro a u
      change φ.app a (X.map (yonedaMap A _ a u.down) (X.map α x)) =
        φ.app a (X.map (yonedaMap A _ a (α.app a u.down)) x)
      rw [yonedaMap_comp, X.map_comp]
  }
  invFun Φ := {
    app := fun a x => (Φ.app (smallYoneda A a) x).app a (ULift.up (A.id a))
    nat := fun {a b} f x => by
      change (Φ.app (smallYoneda A a) (X.map (smallYonedaMap f) x)).app a (ULift.up (A.id a)) =
        H.map f ((Φ.app (smallYoneda A b) x).app b (ULift.up (A.id b)))
      rw [Φ.nat (smallYonedaMap f) x]
      change (Φ.app (smallYoneda A b) x).app a (ULift.up (A.comp f (A.id a))) =
        H.map f ((Φ.app (smallYoneda A b) x).app b (ULift.up (A.id b)))
      rw [A.comp_id, ← (Φ.app (smallYoneda A b) x).nat f (ULift.up (A.id b))]
      change (Φ.app (smallYoneda A b) x).app a (ULift.up f) =
        (Φ.app (smallYoneda A b) x).app a (ULift.up (A.comp (A.id b) f))
      rw [A.id_comp]
  }
  left_inv φ := by
    apply LargePShHom.ext
    intro a x
    change φ.app a (X.map (yonedaMap A (smallYoneda A a) a (A.id a)) x) = φ.app a x
    rw [yonedaMap_id]
    exact congrArg (φ.app a) (X.map_id (smallYoneda A a) x)
  right_inv Φ := by
    apply MetaPShHom.ext
    intro F x
    apply LargePShHom.ext
    intro a u
    cases u with
    | up u0 =>
      change (Φ.app (smallYoneda A a) (X.map (yonedaMap A F a u0) x)).app a (ULift.up (A.id a)) =
        (Φ.app F x).app a (ULift.up u0)
      rw [Φ.nat (yonedaMap A F a u0) x]
      change (Φ.app F x).app a (ULift.up (F.map (A.id a) u0)) = (Φ.app F x).app a (ULift.up u0)
      rw [F.map_id]

private lemma ranCounit_bijective (A : SymMonCat) (H : LargePSh A) (a : A.Obj) :
    Function.Bijective ((ranCounit A H).app a) := by
  refine ⟨fun ψ₁ ψ₂ h => ?_, fun x => ⟨{
    app := fun _ u => H.map u.down x
    nat := fun f u => H.map_comp u.down f x
  }, H.map_id a x⟩⟩
  apply LargePShHom.ext
  intro b u
  have h1 := ψ₁.nat u.down (ULift.up (A.id a))
  have h2 := ψ₂.nat u.down (ULift.up (A.id a))
  change ψ₁.app b (ULift.up (A.comp (A.id a) u.down)) =
    H.map u.down (ψ₁.app a (ULift.up (A.id a))) at h1
  change ψ₂.app b (ULift.up (A.comp (A.id a) u.down)) =
    H.map u.down (ψ₂.app a (ULift.up (A.id a))) at h2
  rw [A.id_comp] at h1 h2
  exact h1.trans ((congrArg (H.map u.down) h).trans h2.symm)

end OMA.P_mo_491828

theorem OMA.solution : type_of% @OMA.S_mo_491828.main :=
  ⟨OMA.P_mo_491828.precompLargeYonedaToLift_bijective,
   OMA.P_mo_491828.precompUnitMap_bijective,
   OMA.P_mo_491828.precompDayMap_bijective,
   fun A H X => ⟨OMA.P_mo_491828.lanAdjEquiv A H X⟩,
   OMA.P_mo_491828.lanUnit_bijective,
   fun A X H => ⟨OMA.P_mo_491828.ranAdjEquiv A X H⟩,
   OMA.P_mo_491828.ranCounit_bijective⟩
