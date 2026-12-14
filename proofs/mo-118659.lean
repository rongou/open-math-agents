import OMAStatements.S_mo_118659

/-!
# Proof of MathOverflow 118659: Compatibility between strength and costrength of a monoidal monad

Constructive proof (zero `Classical.choice`) of all four clauses of `OMA.S_mo_118659.main`:
1. Kock's bijection `TensorialStrength T ≃ KockEnrichment T`.
2. Costrength-mate bijection `CotensorialStrength T ≃ CotensorialMate T`.
3. Exact mate equivalences `CompatDiamond ↔ MateDiamond` and `CompatHeart ↔ MateHeart`.
4. Non-degenerate positive and negative witnesses (`z2Monoid`, `leftZeroMonoid`, `gradedBit3Monad`).
-/

namespace OMA.S_mo_118659.Proof

open OMA.S_mo_118659

/-! ### 1. Right-Closed Monoidal Calculus -/

namespace CMC

variable {C : ClosedMonoidalCat}

private theorem curry_inj {X A B : C.Obj} {f₁ f₂ : C.Hom (C.tensor X A) B}
    (h : C.curry f₁ = C.curry f₂) : f₁ = f₂ := by
  have := congrArg C.uncurry h
  rwa [C.uncurry_curry, C.uncurry_curry] at this

private theorem uncurry_inj {X A B : C.Obj} {g₁ g₂ : C.Hom X (C.ihom A B)}
    (h : C.uncurry g₁ = C.uncurry g₂) : g₁ = g₂ := by
  have := congrArg C.curry h
  rwa [C.curry_uncurry, C.curry_uncurry] at this

private theorem uncurry_eq {X A B : C.Obj} (g : C.Hom X (C.ihom A B)) :
    C.uncurry g = C.comp (C.ev A B) (C.tensorHom g (C.id A)) := by
  apply curry_inj
  rw [C.curry_uncurry, C.curry_nat_left]
  unfold ClosedMonoidalCat.ev
  rw [C.curry_uncurry, C.id_comp]

private theorem ev_curry {X A B : C.Obj} (f : C.Hom (C.tensor X A) B) :
    C.comp (C.ev A B) (C.tensorHom (C.curry f) (C.id A)) = f := by
  rw [← uncurry_eq, C.uncurry_curry]

private theorem ev_curry_comp {X Y A B : C.Obj} (f : C.Hom (C.tensor Y A) B) (g : C.Hom X Y) :
    C.comp (C.ev A B) (C.tensorHom (C.comp (C.curry f) g) (C.id A)) =
    C.comp f (C.tensorHom g (C.id A)) := by
  rw [← C.curry_nat_left, ev_curry]

private theorem ev_curry_tensor {X Y A₁ A₂ B : C.Obj}
    (f : C.Hom (C.tensor Y A₂) B) (g : C.Hom X Y) (h : C.Hom A₁ A₂) :
    C.comp (C.ev A₂ B) (C.tensorHom (C.comp (C.curry f) g) h) =
    C.comp f (C.tensorHom g h) := by
  calc C.comp (C.ev A₂ B) (C.tensorHom (C.comp (C.curry f) g) h)
      = C.comp (C.ev A₂ B) (C.tensorHom (C.comp (C.curry f) g) (C.comp (C.id A₂) h)) := by
          rw [C.id_comp]
    _ = C.comp (C.ev A₂ B) (C.comp (C.tensorHom (C.curry f) (C.id A₂)) (C.tensorHom g h)) := by
          rw [C.tensor_comp]
    _ = C.comp (C.comp (C.ev A₂ B) (C.tensorHom (C.curry f) (C.id A₂))) (C.tensorHom g h) := by
          rw [← C.comp_assoc]
    _ = C.comp f (C.tensorHom g h) := by rw [ev_curry]

private theorem ev_coev {X A : C.Obj} :
    C.comp (C.ev A (C.tensor X A)) (C.tensorHom (C.coev X A) (C.id A)) = C.id (C.tensor X A) :=
  ev_curry (C.id (C.tensor X A))

private theorem ev_ihomMap {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂) :
    C.comp (C.ev A₁ B₂) (C.tensorHom (C.ihomMap f g) (C.id A₁)) =
    C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom (C.id (C.ihom A₂ B₁)) f)) :=
  ev_curry _

private theorem ev_ihomMap_comp {X A₁ A₂ B₁ B₂ : C.Obj}
    (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂) (h : C.Hom X (C.ihom A₂ B₁)) :
    C.comp (C.ev A₁ B₂) (C.tensorHom (C.comp (C.ihomMap f g) h) (C.id A₁)) =
    C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom h f)) := by
  calc C.comp (C.ev A₁ B₂) (C.tensorHom (C.comp (C.ihomMap f g) h) (C.id A₁))
      = C.comp (C.ev A₁ B₂) (C.comp (C.tensorHom (C.ihomMap f g) (C.id A₁)) (C.tensorHom h (C.id A₁))) := by
          rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.ev A₁ B₂) (C.tensorHom (C.ihomMap f g) (C.id A₁))) (C.tensorHom h (C.id A₁)) := by
          rw [← C.comp_assoc]
    _ = C.comp (C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom (C.id (C.ihom A₂ B₁)) f))) (C.tensorHom h (C.id A₁)) := by
          rw [ev_ihomMap]
    _ = C.comp g (C.comp (C.ev A₂ B₁) (C.comp (C.tensorHom (C.id (C.ihom A₂ B₁)) f) (C.tensorHom h (C.id A₁)))) := by
          rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom h f)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]

private theorem ev_ihomMap_tensor {X A₀ A₁ A₂ B₁ B₂ : C.Obj}
    (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂) (h : C.Hom X (C.ihom A₂ B₁)) (k : C.Hom A₀ A₁) :
    C.comp (C.ev A₁ B₂) (C.tensorHom (C.comp (C.ihomMap f g) h) k) =
    C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom h (C.comp f k))) := by
  calc C.comp (C.ev A₁ B₂) (C.tensorHom (C.comp (C.ihomMap f g) h) k)
      = C.comp (C.ev A₁ B₂) (C.comp (C.tensorHom (C.comp (C.ihomMap f g) h) (C.id A₁)) (C.tensorHom (C.id X) k)) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
    _ = C.comp (C.comp (C.ev A₁ B₂) (C.tensorHom (C.comp (C.ihomMap f g) h) (C.id A₁))) (C.tensorHom (C.id X) k) := by
          rw [← C.comp_assoc]
    _ = C.comp (C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom h f))) (C.tensorHom (C.id X) k) := by
          rw [ev_ihomMap_comp]
    _ = C.comp g (C.comp (C.ev A₂ B₁) (C.comp (C.tensorHom h f) (C.tensorHom (C.id X) k))) := by
          rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom h (C.comp f k))) := by
          rw [← C.tensor_comp, C.comp_id]

private theorem curry_comp_ihomMap {X A₁ A₂ B₁ B₂ : C.Obj}
    (f : C.Hom (C.tensor X A₂) B₁) (p : C.Hom A₁ A₂) (q : C.Hom B₁ B₂) :
    C.comp (C.ihomMap p q) (C.curry f) =
    C.curry (C.comp q (C.comp f (C.tensorHom (C.id X) p))) := by
  apply uncurry_inj
  rw [uncurry_eq, ev_ihomMap_comp, C.uncurry_curry]
  calc C.comp q (C.comp (C.ev A₂ B₁) (C.tensorHom (C.curry f) p))
      = C.comp q (C.comp (C.ev A₂ B₁) (C.comp (C.tensorHom (C.curry f) (C.id A₂)) (C.tensorHom (C.id X) p))) := by
          rw [← C.tensor_comp, C.comp_id, C.id_comp]
    _ = C.comp q (C.comp (C.comp (C.ev A₂ B₁) (C.tensorHom (C.curry f) (C.id A₂))) (C.tensorHom (C.id X) p)) := by
          rw [← C.comp_assoc (C.ev A₂ B₁)]
    _ = C.comp q (C.comp f (C.tensorHom (C.id X) p)) := by rw [ev_curry]

private theorem ev_iid {A : C.Obj} :
    C.comp (C.ev A A) (C.tensorHom (C.iid A) (C.id A)) = C.leftUnitHom A :=
  ev_curry _

private theorem ev_icompose {A B D : C.Obj} :
    C.comp (C.ev A D) (C.tensorHom (C.icompose A B D) (C.id A)) =
    C.comp (C.ev B D) (C.comp (C.tensorHom (C.id (C.ihom B D)) (C.ev A B))
      (C.assocHom (C.ihom B D) (C.ihom A B) A)) :=
  ev_curry _

private theorem ev_unitIhomHom {B : C.Obj} :
    C.comp (C.ev C.unitObj B) (C.tensorHom (C.unitIhomHom B) (C.id C.unitObj)) = C.rightUnitHom B :=
  ev_curry _

private theorem ev_curryIhomHom_1 {A B D : C.Obj} :
    C.comp (C.ev A (C.ihom B D)) (C.tensorHom (C.curryIhomHom A B D) (C.id A)) =
    C.curry (C.comp (C.ev (C.tensor A B) D) (C.assocHom (C.ihom (C.tensor A B) D) A B)) :=
  ev_curry _

private theorem ev_curryIhomHom_2 {A B D : C.Obj} :
    C.comp (C.ev B D)
      (C.tensorHom (C.comp (C.ev A (C.ihom B D)) (C.tensorHom (C.curryIhomHom A B D) (C.id A))) (C.id B)) =
    C.comp (C.ev (C.tensor A B) D) (C.assocHom (C.ihom (C.tensor A B) D) A B) := by
  rw [ev_curryIhomHom_1, ev_curry]

private theorem curry_eq_of_ev_eq {X A B : C.Obj} {g₁ g₂ : C.Hom X (C.ihom A B)}
    (h : C.comp (C.ev A B) (C.tensorHom g₁ (C.id A)) =
         C.comp (C.ev A B) (C.tensorHom g₂ (C.id A))) : g₁ = g₂ := by
  apply uncurry_inj
  rw [uncurry_eq, uncurry_eq, h]

private theorem double_curry_eq_of_ev_eq {X A B D : C.Obj} {g₁ g₂ : C.Hom X (C.ihom A (C.ihom B D))}
    (h : C.comp (C.ev B D)
           (C.tensorHom (C.comp (C.ev A (C.ihom B D)) (C.tensorHom g₁ (C.id A))) (C.id B)) =
         C.comp (C.ev B D)
           (C.tensorHom (C.comp (C.ev A (C.ihom B D)) (C.tensorHom g₂ (C.id A))) (C.id B))) :
    g₁ = g₂ := by
  apply curry_eq_of_ev_eq
  apply curry_eq_of_ev_eq
  exact h

end CMC

/-! ### 2. Clause 1: Kock's Bijection `TensorialStrength T ≃ KockEnrichment T` -/

section Clause1

variable {C : ClosedMonoidalCat} {T : MonadOn C}

private theorem ev_strengthToTau (S : TensorialStrength T) (A B : C.Obj) :
    C.comp (C.ev (T.onObj A) (T.onObj B)) (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A))) =
    C.comp (T.onHom (C.ev A B)) (S.σ (C.ihom A B) A) :=
  CMC.ev_curry _

private theorem ev_strengthToTau_tensor (S : TensorialStrength T) {X A₁ A₂ B : C.Obj}
    (h : C.Hom X (C.ihom A₂ B)) (k : C.Hom A₁ (T.onObj A₂)) :
    C.comp (C.ev (T.onObj A₂) (T.onObj B)) (C.tensorHom (C.comp (strengthToTau S A₂ B) h) k) =
    C.comp (T.onHom (C.ev A₂ B)) (C.comp (S.σ (C.ihom A₂ B) A₂) (C.tensorHom h k)) := by
  calc C.comp (C.ev (T.onObj A₂) (T.onObj B)) (C.tensorHom (C.comp (strengthToTau S A₂ B) h) k)
      = C.comp (C.ev (T.onObj A₂) (T.onObj B))
          (C.comp (C.tensorHom (strengthToTau S A₂ B) (C.id (T.onObj A₂))) (C.tensorHom h k)) := by
          rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.ev (T.onObj A₂) (T.onObj B)) (C.tensorHom (strengthToTau S A₂ B) (C.id (T.onObj A₂))))
          (C.tensorHom h k) := by rw [← C.comp_assoc]
    _ = C.comp (T.onHom (C.ev A₂ B)) (C.comp (S.σ (C.ihom A₂ B) A₂) (C.tensorHom h k)) := by
          rw [ev_strengthToTau, C.comp_assoc]

private def strengthToEnrichment (S : TensorialStrength T) : KockEnrichment T where
  τ := strengthToTau S
  τ_nat {A₁ A₂ B₁ B₂} f g := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, ev_strengthToTau_tensor]
    calc C.comp (T.onHom g)
            (C.comp (C.ev (T.onObj A₂) (T.onObj B₁)) (C.tensorHom (strengthToTau S A₂ B₁) (T.onHom f)))
        = C.comp (T.onHom g)
            (C.comp (C.ev (T.onObj A₂) (T.onObj B₁))
              (C.comp (C.tensorHom (strengthToTau S A₂ B₁) (C.id (T.onObj A₂)))
                (C.tensorHom (C.id (C.ihom A₂ B₁)) (T.onHom f)))) := by
            rw [← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (T.onHom g)
            (C.comp (C.comp (C.ev (T.onObj A₂) (T.onObj B₁))
              (C.tensorHom (strengthToTau S A₂ B₁) (C.id (T.onObj A₂))))
              (C.tensorHom (C.id (C.ihom A₂ B₁)) (T.onHom f))) := by
            rw [← C.comp_assoc (C.ev (T.onObj A₂) (T.onObj B₁))]
      _ = C.comp (T.onHom g)
            (C.comp (T.onHom (C.ev A₂ B₁))
              (C.comp (S.σ (C.ihom A₂ B₁) A₂) (C.tensorHom (C.id (C.ihom A₂ B₁)) (T.onHom f)))) := by
            rw [ev_strengthToTau, C.comp_assoc]
      _ = C.comp (T.onHom (C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom (C.id (C.ihom A₂ B₁)) f))))
            (S.σ (C.ihom A₂ B₁) A₁) := by
            rw [← S.σ_nat, ← C.comp_assoc, ← C.comp_assoc, ← T.map_comp, ← T.map_comp, C.comp_assoc]
      _ = C.comp (T.onHom (C.comp (C.ev A₁ B₂) (C.tensorHom (C.ihomMap f g) (C.id A₁))))
            (S.σ (C.ihom A₂ B₁) A₁) := by
            rw [CMC.ev_ihomMap]
      _ = C.comp (T.onHom (C.ev A₁ B₂))
            (C.comp (T.onHom (C.tensorHom (C.ihomMap f g) (C.id A₁))) (S.σ (C.ihom A₂ B₁) A₁)) := by
            rw [T.map_comp, C.comp_assoc]
      _ = C.comp (T.onHom (C.ev A₁ B₂))
            (C.comp (S.σ (C.ihom A₁ B₂) A₁) (C.tensorHom (C.ihomMap f g) (C.id (T.onObj A₁)))) := by
            rw [S.σ_nat, T.map_id]
  τ_id A := by
    apply CMC.curry_eq_of_ev_eq
    rw [ev_strengthToTau_tensor, CMC.ev_iid]
    calc C.comp (T.onHom (C.ev A A)) (C.comp (S.σ (C.ihom A A) A) (C.tensorHom (C.iid A) (C.id (T.onObj A))))
        = C.comp (T.onHom (C.ev A A)) (C.comp (S.σ (C.ihom A A) A) (C.tensorHom (C.iid A) (T.onHom (C.id A)))) := by
            rw [T.map_id]
      _ = C.comp (T.onHom (C.ev A A)) (C.comp (T.onHom (C.tensorHom (C.iid A) (C.id A))) (S.σ C.unitObj A)) := by
            rw [← S.σ_nat]
      _ = C.comp (T.onHom (C.comp (C.ev A A) (C.tensorHom (C.iid A) (C.id A)))) (S.σ C.unitObj A) := by
            rw [← C.comp_assoc, ← T.map_comp]
      _ = C.comp (T.onHom (C.leftUnitHom A)) (S.σ C.unitObj A) := by rw [CMC.ev_iid]
      _ = C.leftUnitHom (T.onObj A) := S.σ_leftUnit A
  τ_comp A B D := by
    apply CMC.curry_eq_of_ev_eq
    rw [ev_strengthToTau_tensor]
    calc C.comp (T.onHom (C.ev A D))
            (C.comp (S.σ (C.ihom A D) A) (C.tensorHom (C.icompose A B D) (C.id (T.onObj A))))
        = C.comp (T.onHom (C.ev A D))
            (C.comp (S.σ (C.ihom A D) A) (C.tensorHom (C.icompose A B D) (T.onHom (C.id A)))) := by
            rw [T.map_id]
      _ = C.comp (T.onHom (C.comp (C.ev A D) (C.tensorHom (C.icompose A B D) (C.id A))))
            (S.σ (C.tensor (C.ihom B D) (C.ihom A B)) A) := by
            rw [← S.σ_nat, ← C.comp_assoc, ← T.map_comp]
      _ = C.comp (T.onHom (C.comp (C.ev B D) (C.comp (C.tensorHom (C.id (C.ihom B D)) (C.ev A B))
            (C.assocHom (C.ihom B D) (C.ihom A B) A))))
            (S.σ (C.tensor (C.ihom B D) (C.ihom A B)) A) := by
            rw [CMC.ev_icompose]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (T.onHom (C.tensorHom (C.id (C.ihom B D)) (C.ev A B)))
              (C.comp (T.onHom (C.assocHom (C.ihom B D) (C.ihom A B) A))
                (S.σ (C.tensor (C.ihom B D) (C.ihom A B)) A))) := by
            rw [T.map_comp, T.map_comp, C.comp_assoc, C.comp_assoc]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (T.onHom (C.tensorHom (C.id (C.ihom B D)) (C.ev A B)))
              (C.comp (S.σ (C.ihom B D) (C.tensor (C.ihom A B) A))
                (C.comp (C.tensorHom (C.id (C.ihom B D)) (S.σ (C.ihom A B) A))
                  (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A))))) := by
            rw [S.σ_assoc]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (S.σ (C.ihom B D) B)
              (C.comp (C.tensorHom (C.id (C.ihom B D)) (T.onHom (C.ev A B)))
                (C.comp (C.tensorHom (C.id (C.ihom B D)) (S.σ (C.ihom A B) A))
                  (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A))))) := by
            rw [← C.comp_assoc (T.onHom (C.tensorHom _ _)), S.σ_nat, C.comp_assoc]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (S.σ (C.ihom B D) B)
              (C.comp (C.tensorHom (C.id (C.ihom B D))
                  (C.comp (T.onHom (C.ev A B)) (S.σ (C.ihom A B) A)))
                (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A)))) := by
            rw [← C.comp_assoc (C.tensorHom _ _), ← C.tensor_comp, C.id_comp]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (S.σ (C.ihom B D) B)
              (C.comp (C.tensorHom (C.id (C.ihom B D))
                  (C.comp (C.ev (T.onObj A) (T.onObj B))
                    (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A)))))
                (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A)))) := by
            rw [ev_strengthToTau]
      _ = C.comp (C.comp (T.onHom (C.ev B D)) (S.σ (C.ihom B D) B))
            (C.comp (C.tensorHom (C.id (C.ihom B D)) (C.ev (T.onObj A) (T.onObj B)))
              (C.comp (C.tensorHom (C.id (C.ihom B D))
                  (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A))))
                (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A)))) := by
            rw [← C.comp_assoc (C.tensorHom (C.id (C.ihom B D)) _), ← C.tensor_comp, C.id_comp, ← C.comp_assoc (T.onHom (C.ev B D))]
      _ = C.comp (C.ev (T.onObj B) (T.onObj D))
            (C.comp (C.tensorHom (strengthToTau S B D) (C.id (T.onObj B)))
              (C.comp (C.tensorHom (C.id (C.ihom B D)) (C.ev (T.onObj A) (T.onObj B)))
                (C.comp (C.tensorHom (C.id (C.ihom B D))
                    (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A))))
                  (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A))))) := by
            rw [← ev_strengthToTau, C.comp_assoc]
      _ = C.comp (C.ev (T.onObj B) (T.onObj D))
            (C.comp (C.tensorHom (C.id (C.ihom (T.onObj B) (T.onObj D))) (C.ev (T.onObj A) (T.onObj B)))
              (C.comp (C.tensorHom (strengthToTau S B D)
                  (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A))))
                (C.assocHom (C.ihom B D) (C.ihom A B) (T.onObj A)))) := by
            rw [← C.comp_assoc (C.tensorHom (strengthToTau S B D) _), ← C.tensor_comp,
                C.comp_id, C.id_comp,
                ← C.comp_assoc (C.tensorHom (strengthToTau S B D) _), ← C.tensor_comp, C.comp_id]
            conv =>
              rhs
              rw [← C.comp_assoc (C.tensorHom (C.id _) _), ← C.tensor_comp, C.id_comp]
      _ = C.comp (C.ev (T.onObj B) (T.onObj D))
            (C.comp (C.tensorHom (C.id (C.ihom (T.onObj B) (T.onObj D))) (C.ev (T.onObj A) (T.onObj B)))
              (C.comp (C.assocHom (C.ihom (T.onObj B) (T.onObj D)) (C.ihom (T.onObj A) (T.onObj B)) (T.onObj A))
                (C.tensorHom (C.tensorHom (strengthToTau S B D) (strengthToTau S A B)) (C.id (T.onObj A))))) := by
            rw [← C.assoc_nat]
      _ = C.comp (C.ev (T.onObj A) (T.onObj D))
            (C.tensorHom (C.comp (C.icompose (T.onObj A) (T.onObj B) (T.onObj D))
              (C.tensorHom (strengthToTau S B D) (strengthToTau S A B))) (C.id (T.onObj A))) := by
            rw [← C.id_comp (C.id (T.onObj A)), C.tensor_comp, ← C.comp_assoc (C.ev (T.onObj A) (T.onObj D)), CMC.ev_icompose, C.comp_assoc, C.comp_assoc, C.id_comp]
  τ_eta A B := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, CMC.ev_ihomMap, C.id_comp]
    calc C.comp (C.ev (T.onObj A) (T.onObj B)) (C.tensorHom (strengthToTau S A B) (T.eta A))
        = C.comp (C.ev (T.onObj A) (T.onObj B))
            (C.comp (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A)))
              (C.tensorHom (C.id (C.ihom A B)) (T.eta A))) := by
            rw [← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (T.onHom (C.ev A B))
            (C.comp (S.σ (C.ihom A B) A) (C.tensorHom (C.id (C.ihom A B)) (T.eta A))) := by
            rw [← C.comp_assoc, ev_strengthToTau, C.comp_assoc]
      _ = C.comp (T.onHom (C.ev A B)) (T.eta (C.tensor (C.ihom A B) A)) := by rw [S.σ_eta]
      _ = C.comp (T.eta B) (C.ev A B) := T.eta_nat (C.ev A B)
      _ = C.comp (T.eta B) (C.comp (C.ev A B) (C.tensorHom (C.id (C.ihom A B)) (C.id A))) := by
            rw [C.tensor_id, C.comp_id]
  τ_mu A B := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, C.id_comp, CMC.ev_ihomMap_comp]
    calc C.comp (C.ev (T.onObj A) (T.onObj B)) (C.tensorHom (strengthToTau S A B) (T.mu A))
        = C.comp (C.ev (T.onObj A) (T.onObj B))
            (C.comp (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A)))
              (C.tensorHom (C.id (C.ihom A B)) (T.mu A))) := by
            rw [← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (T.onHom (C.ev A B))
            (C.comp (S.σ (C.ihom A B) A) (C.tensorHom (C.id (C.ihom A B)) (T.mu A))) := by
            rw [← C.comp_assoc, ev_strengthToTau, C.comp_assoc]
      _ = C.comp (T.onHom (C.ev A B))
            (C.comp (T.mu (C.tensor (C.ihom A B) A))
              (C.comp (T.onHom (S.σ (C.ihom A B) A)) (S.σ (C.ihom A B) (T.onObj A)))) := by
            rw [S.σ_mu]
      _ = C.comp (T.mu B)
            (C.comp (T.onHom (C.comp (T.onHom (C.ev A B)) (S.σ (C.ihom A B) A)))
              (S.σ (C.ihom A B) (T.onObj A))) := by
            rw [← C.comp_assoc (T.onHom (C.ev A B)), T.mu_nat, C.comp_assoc, ← C.comp_assoc (T.onHom (T.onHom _)),
                ← T.map_comp]
      _ = C.comp (T.mu B)
            (C.comp (T.onHom (C.comp (C.ev (T.onObj A) (T.onObj B))
                (C.tensorHom (strengthToTau S A B) (C.id (T.onObj A)))))
              (S.σ (C.ihom A B) (T.onObj A))) := by
            rw [ev_strengthToTau]
      _ = C.comp (T.mu B)
            (C.comp (T.onHom (C.ev (T.onObj A) (T.onObj B)))
              (C.comp (S.σ (C.ihom (T.onObj A) (T.onObj B)) (T.onObj A))
                (C.tensorHom (strengthToTau S A B) (C.id (T.onObj (T.onObj A)))))) := by
            rw [T.map_comp, C.comp_assoc, S.σ_nat, T.map_id]
      _ = C.comp (T.mu B)
            (C.comp (C.ev (T.onObj (T.onObj A)) (T.onObj (T.onObj B)))
              (C.tensorHom (C.comp (strengthToTau S (T.onObj A) (T.onObj B)) (strengthToTau S A B))
                (C.id (T.onObj (T.onObj A))))) := by
            rw [← ev_strengthToTau_tensor]

private def enrichmentToSigma (E : KockEnrichment T) (A B : C.Obj) :
    C.Hom (C.tensor A (T.onObj B)) (T.onObj (C.tensor A B)) :=
  C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
    (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B)))

private theorem enrichmentToSigma_eq_ev (E : KockEnrichment T) (A B : C.Obj) :
    enrichmentToSigma E A B =
    C.uncurry (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) :=
  (CMC.uncurry_eq _).symm

private theorem enrichment_ev_sigma (E : KockEnrichment T) (A B : C.Obj) :
    C.comp (T.onHom (C.ev A B)) (enrichmentToSigma E (C.ihom A B) A) =
    C.comp (C.ev (T.onObj A) (T.onObj B)) (C.tensorHom (E.τ A B) (C.id (T.onObj A))) := by
  unfold enrichmentToSigma
  have h1 : C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A) = C.id (C.ihom A B) := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, C.tensor_id, C.comp_id]
  calc C.comp (T.onHom (C.ev A B))
          (C.comp (C.ev (T.onObj A) (T.onObj (C.tensor (C.ihom A B) A)))
            (C.tensorHom (C.comp (E.τ A (C.tensor (C.ihom A B) A)) (C.coev (C.ihom A B) A)) (C.id (T.onObj A))))
      = C.comp (C.ev (T.onObj A) (T.onObj B))
          (C.tensorHom
            (C.comp (C.ihomMap (C.id (T.onObj A)) (T.onHom (C.ev A B)))
              (C.comp (E.τ A (C.tensor (C.ihom A B) A)) (C.coev (C.ihom A B) A)))
            (C.id (T.onObj A))) := by
          rw [CMC.ev_ihomMap_comp]
    _ = C.comp (C.ev (T.onObj A) (T.onObj B))
          (C.tensorHom
            (C.comp (C.comp (C.ihomMap (T.onHom (C.id A)) (T.onHom (C.ev A B)))
              (E.τ A (C.tensor (C.ihom A B) A))) (C.coev (C.ihom A B) A))
            (C.id (T.onObj A))) := by
          rw [T.map_id, C.comp_assoc]
    _ = C.comp (C.ev (T.onObj A) (T.onObj B))
          (C.tensorHom
            (C.comp (E.τ A B) (C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A)))
            (C.id (T.onObj A))) := by
          rw [E.τ_nat, C.comp_assoc]
    _ = C.comp (C.ev (T.onObj A) (T.onObj B)) (C.tensorHom (E.τ A B) (C.id (T.onObj A))) := by
          rw [h1, C.comp_id]

private def enrichmentToStrength (E : KockEnrichment T) : TensorialStrength T where
  σ := enrichmentToSigma E
  σ_nat {A₁ A₂ B₁ B₂} f g := by
    have hcoev : C.comp (C.ihomMap (C.id B₁) (C.tensorHom f g)) (C.coev A₁ B₁) =
        C.comp (C.ihomMap g (C.id (C.tensor A₂ B₂))) (C.comp (C.coev A₂ B₂) f) := by
      apply CMC.curry_eq_of_ev_eq
      rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, CMC.ev_ihomMap_comp, C.id_comp]
      calc C.tensorHom f g
          = C.comp (C.id (C.tensor A₂ B₂)) (C.tensorHom f g) := (C.id_comp _).symm
        _ = C.comp (C.ev B₂ (C.tensor A₂ B₂))
              (C.comp (C.tensorHom (C.coev A₂ B₂) (C.id B₂)) (C.tensorHom f g)) := by
              rw [← CMC.ev_coev, C.comp_assoc]
        _ = C.comp (C.ev B₂ (C.tensor A₂ B₂)) (C.tensorHom (C.comp (C.coev A₂ B₂) f) g) := by
              rw [← C.tensor_comp, C.id_comp]
    unfold enrichmentToSigma
    calc C.comp (T.onHom (C.tensorHom f g))
            (C.comp (C.ev (T.onObj B₁) (T.onObj (C.tensor A₁ B₁)))
              (C.tensorHom (C.comp (E.τ B₁ (C.tensor A₁ B₁)) (C.coev A₁ B₁)) (C.id (T.onObj B₁))))
        = C.comp (C.ev (T.onObj B₁) (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (C.ihomMap (T.onHom (C.id B₁)) (T.onHom (C.tensorHom f g)))
                (C.comp (E.τ B₁ (C.tensor A₁ B₁)) (C.coev A₁ B₁)))
              (C.id (T.onObj B₁))) := by
            rw [T.map_id, CMC.ev_ihomMap_comp]
      _ = C.comp (C.ev (T.onObj B₁) (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (E.τ B₁ (C.tensor A₂ B₂))
                (C.comp (C.ihomMap (C.id B₁) (C.tensorHom f g)) (C.coev A₁ B₁)))
              (C.id (T.onObj B₁))) := by
            rw [← C.comp_assoc (C.ihomMap _ _), E.τ_nat, C.comp_assoc]
      _ = C.comp (C.ev (T.onObj B₁) (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (E.τ B₁ (C.tensor A₂ B₂))
                (C.comp (C.ihomMap g (C.id (C.tensor A₂ B₂))) (C.comp (C.coev A₂ B₂) f)))
              (C.id (T.onObj B₁))) := by
            rw [hcoev]
      _ = C.comp (C.ev (T.onObj B₁) (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (C.ihomMap (T.onHom g) (C.id (T.onObj (C.tensor A₂ B₂))))
                (C.comp (E.τ B₂ (C.tensor A₂ B₂)) (C.comp (C.coev A₂ B₂) f)))
              (C.id (T.onObj B₁))) := by
            rw [← C.comp_assoc (E.τ _ _), ← E.τ_nat, T.map_id, C.comp_assoc]
      _ = C.comp (C.ev (T.onObj B₂) (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom (C.comp (E.τ B₂ (C.tensor A₂ B₂)) (C.comp (C.coev A₂ B₂) f)) (T.onHom g)) := by
            rw [CMC.ev_ihomMap_comp, C.id_comp]
      _ = C.comp
            (C.comp (C.ev (T.onObj B₂) (T.onObj (C.tensor A₂ B₂)))
              (C.tensorHom (C.comp (E.τ B₂ (C.tensor A₂ B₂)) (C.coev A₂ B₂)) (C.id (T.onObj B₂))))
            (C.tensorHom f (T.onHom g)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.comp_assoc]
  σ_leftUnit B := by
    have hcoev : C.comp (C.ihomMap (C.id B) (C.leftUnitHom B)) (C.coev C.unitObj B) = C.iid B := by
      apply CMC.curry_eq_of_ev_eq
      rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, CMC.ev_iid]
    unfold enrichmentToSigma
    calc C.comp (T.onHom (C.leftUnitHom B))
            (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor C.unitObj B)))
              (C.tensorHom (C.comp (E.τ B (C.tensor C.unitObj B)) (C.coev C.unitObj B)) (C.id (T.onObj B))))
        = C.comp (C.ev (T.onObj B) (T.onObj B))
            (C.tensorHom
              (C.comp (C.ihomMap (T.onHom (C.id B)) (T.onHom (C.leftUnitHom B)))
                (C.comp (E.τ B (C.tensor C.unitObj B)) (C.coev C.unitObj B)))
              (C.id (T.onObj B))) := by
            rw [T.map_id, CMC.ev_ihomMap_comp]
      _ = C.comp (C.ev (T.onObj B) (T.onObj B))
            (C.tensorHom (C.comp (E.τ B B) (C.iid B)) (C.id (T.onObj B))) := by
            rw [← C.comp_assoc (C.ihomMap _ _), E.τ_nat, C.comp_assoc, hcoev]
      _ = C.leftUnitHom (T.onObj B) := by rw [E.τ_id, CMC.ev_iid]
  σ_assoc A B D := by
    have hcoev :
        C.comp (C.ihomMap (C.id D) (C.assocHom A B D)) (C.coev (C.tensor A B) D) =
        C.comp (C.icompose D (C.tensor B D) (C.tensor A (C.tensor B D)))
          (C.tensorHom (C.coev A (C.tensor B D)) (C.coev B D)) := by
      apply CMC.curry_eq_of_ev_eq
      rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
      calc C.assocHom A B D
          = C.comp (C.ev (C.tensor B D) (C.tensor A (C.tensor B D)))
              (C.comp (C.tensorHom (C.coev A (C.tensor B D)) (C.id (C.tensor B D))) (C.assocHom A B D)) := by
              rw [← C.comp_assoc, CMC.ev_coev, C.id_comp]
        _ = C.comp (C.ev (C.tensor B D) (C.tensor A (C.tensor B D)))
              (C.comp (C.tensorHom (C.id (C.ihom (C.tensor B D) (C.tensor A (C.tensor B D))))
                  (C.ev D (C.tensor B D)))
                (C.comp (C.tensorHom (C.coev A (C.tensor B D)) (C.tensorHom (C.coev B D) (C.id D)))
                  (C.assocHom A B D))) := by
              rw [← C.comp_assoc (C.tensorHom (C.id _) _), ← C.tensor_comp, C.id_comp, CMC.ev_coev]
        _ = C.comp (C.ev (C.tensor B D) (C.tensor A (C.tensor B D)))
              (C.comp (C.tensorHom (C.id (C.ihom (C.tensor B D) (C.tensor A (C.tensor B D))))
                  (C.ev D (C.tensor B D)))
                (C.comp (C.assocHom _ _ D)
                  (C.tensorHom (C.tensorHom (C.coev A (C.tensor B D)) (C.coev B D)) (C.id D)))) := by
              rw [← C.assoc_nat]
        _ = C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.icompose D (C.tensor B D) (C.tensor A (C.tensor B D)))
                  (C.tensorHom (C.coev A (C.tensor B D)) (C.coev B D)))
                (C.id D)) := by
              rw [← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc (C.ev D _), CMC.ev_icompose, C.comp_assoc, C.comp_assoc, C.id_comp]
    unfold enrichmentToSigma
    calc C.comp (T.onHom (C.assocHom A B D))
            (C.comp (C.ev (T.onObj D) (T.onObj (C.tensor (C.tensor A B) D)))
              (C.tensorHom (C.comp (E.τ D (C.tensor (C.tensor A B) D)) (C.coev (C.tensor A B) D))
                (C.id (T.onObj D))))
        = C.comp (C.ev (T.onObj D) (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (C.ihomMap (T.onHom (C.id D)) (T.onHom (C.assocHom A B D)))
                (C.comp (E.τ D (C.tensor (C.tensor A B) D)) (C.coev (C.tensor A B) D)))
              (C.id (T.onObj D))) := by
            rw [T.map_id, CMC.ev_ihomMap_comp]
      _ = C.comp (C.ev (T.onObj D) (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (E.τ D (C.tensor A (C.tensor B D)))
                (C.comp (C.icompose D (C.tensor B D) (C.tensor A (C.tensor B D)))
                  (C.tensorHom (C.coev A (C.tensor B D)) (C.coev B D))))
              (C.id (T.onObj D))) := by
            rw [← C.comp_assoc (C.ihomMap _ _), E.τ_nat, C.comp_assoc, hcoev]
      _ = C.comp (C.ev (T.onObj D) (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (C.icompose (T.onObj D) (T.onObj (C.tensor B D)) (T.onObj (C.tensor A (C.tensor B D))))
                (C.tensorHom
                  (C.comp (E.τ (C.tensor B D) (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)))
                  (C.comp (E.τ D (C.tensor B D)) (C.coev B D))))
              (C.id (T.onObj D))) := by
            rw [← C.comp_assoc (E.τ _ _), E.τ_comp, C.comp_assoc, ← C.tensor_comp]
      _ = C.comp (C.ev (T.onObj (C.tensor B D)) (T.onObj (C.tensor A (C.tensor B D))))
            (C.comp (C.tensorHom (C.id _) (C.ev (T.onObj D) (T.onObj (C.tensor B D))))
              (C.comp (C.assocHom _ _ (T.onObj D))
                (C.tensorHom
                  (C.tensorHom
                    (C.comp (E.τ (C.tensor B D) (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)))
                    (C.comp (E.τ D (C.tensor B D)) (C.coev B D)))
                  (C.id (T.onObj D))))) := by
            rw [← C.id_comp (C.id (T.onObj D)), C.tensor_comp, ← C.comp_assoc, CMC.ev_icompose,
                C.comp_assoc, C.comp_assoc, C.id_comp]
      _ = C.comp (C.ev (T.onObj (C.tensor B D)) (T.onObj (C.tensor A (C.tensor B D))))
            (C.comp (C.tensorHom (C.id _) (C.ev (T.onObj D) (T.onObj (C.tensor B D))))
              (C.comp
                (C.tensorHom
                  (C.comp (E.τ (C.tensor B D) (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)))
                  (C.tensorHom (C.comp (E.τ D (C.tensor B D)) (C.coev B D)) (C.id (T.onObj D))))
                (C.assocHom A B (T.onObj D)))) := by
            rw [C.assoc_nat]
      _ = C.comp
            (C.comp (C.ev (T.onObj (C.tensor B D)) (T.onObj (C.tensor A (C.tensor B D))))
              (C.tensorHom (C.comp (E.τ (C.tensor B D) (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)))
                (C.id (T.onObj (C.tensor B D)))))
            (C.comp
              (C.tensorHom (C.id A)
                (C.comp (C.ev (T.onObj D) (T.onObj (C.tensor B D)))
                  (C.tensorHom (C.comp (E.τ D (C.tensor B D)) (C.coev B D)) (C.id (T.onObj D)))))
              (C.assocHom A B (T.onObj D))) := by
            rw [← C.comp_assoc (C.tensorHom (C.id _) _), ← C.tensor_comp, C.id_comp]
            rw [C.comp_assoc (C.ev _ _), ← C.comp_assoc (C.tensorHom _ (C.id _)), ← C.tensor_comp,
                C.comp_id, C.id_comp]
  σ_eta A B := by
    unfold enrichmentToSigma
    calc C.comp
            (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
              (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B))))
            (C.tensorHom (C.id A) (T.eta B))
        = C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
            (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (T.eta B)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (C.ev B (T.onObj (C.tensor A B)))
            (C.tensorHom
              (C.comp (C.ihomMap (T.eta B) (C.id (T.onObj (C.tensor A B))))
                (C.comp (E.τ B (C.tensor A B)) (C.coev A B)))
              (C.id B)) := by
            rw [CMC.ev_ihomMap_comp, C.id_comp]
      _ = C.comp (C.ev B (T.onObj (C.tensor A B)))
            (C.tensorHom
              (C.comp (C.ihomMap (C.id B) (T.eta (C.tensor A B))) (C.coev A B))
              (C.id B)) := by
            rw [← C.comp_assoc, E.τ_eta]
      _ = T.eta (C.tensor A B) := by
            rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
  σ_mu A B := by
    unfold enrichmentToSigma
    calc C.comp
            (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
              (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B))))
            (C.tensorHom (C.id A) (T.mu B))
        = C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
            (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (T.mu B)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (C.tensor A B)))
            (C.tensorHom
              (C.comp (C.ihomMap (T.mu B) (C.id (T.onObj (C.tensor A B))))
                (C.comp (E.τ B (C.tensor A B)) (C.coev A B)))
              (C.id (T.onObj (T.onObj B)))) := by
            rw [CMC.ev_ihomMap_comp, C.id_comp]
      _ = C.comp (T.mu (C.tensor A B))
            (C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (T.onObj (C.tensor A B))))
              (C.tensorHom
                (C.comp (E.τ (T.onObj B) (T.onObj (C.tensor A B)))
                  (C.comp (E.τ B (C.tensor A B)) (C.coev A B)))
                (C.id (T.onObj (T.onObj B))))) := by
            rw [← C.comp_assoc, E.τ_mu, C.comp_assoc, C.comp_assoc, CMC.ev_ihomMap_comp]
      _ = C.comp (T.mu (C.tensor A B))
            (C.comp (T.onHom (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
                (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B)))))
              (C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (C.tensor A (T.onObj B))))
                (C.tensorHom (C.comp (E.τ (T.onObj B) (C.tensor A (T.onObj B))) (C.coev A (T.onObj B)))
                  (C.id (T.onObj (T.onObj B)))))) := by
            have hcoev :
                C.comp (C.ihomMap (C.id (T.onObj B))
                    (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
                      (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B)))))
                  (C.coev A (T.onObj B)) =
                C.comp (E.τ B (C.tensor A B)) (C.coev A B) := by
              apply CMC.curry_eq_of_ev_eq
              rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
            congr 1
            calc C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (T.onObj (C.tensor A B))))
                    (C.tensorHom
                      (C.comp (E.τ (T.onObj B) (T.onObj (C.tensor A B)))
                        (C.comp (E.τ B (C.tensor A B)) (C.coev A B)))
                      (C.id (T.onObj (T.onObj B))))
                = C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (T.onObj (C.tensor A B))))
                    (C.tensorHom
                      (C.comp (E.τ (T.onObj B) (T.onObj (C.tensor A B)))
                        (C.comp (C.ihomMap (C.id (T.onObj B))
                            (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
                              (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B)))))
                          (C.coev A (T.onObj B))))
                      (C.id (T.onObj (T.onObj B)))) := by rw [hcoev]
              _ = C.comp (C.ev (T.onObj (T.onObj B)) (T.onObj (T.onObj (C.tensor A B))))
                    (C.tensorHom
                      (C.comp (C.ihomMap (T.onHom (C.id (T.onObj B)))
                          (T.onHom (C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
                            (C.tensorHom (C.comp (E.τ B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B))))))
                        (C.comp (E.τ (T.onObj B) (C.tensor A (T.onObj B))) (C.coev A (T.onObj B))))
                      (C.id (T.onObj (T.onObj B)))) := by
                    rw [← C.comp_assoc (E.τ _ _), ← E.τ_nat, C.comp_assoc]
              _ = _ := by rw [T.map_id, CMC.ev_ihomMap_comp]

private theorem strength_ext {S₁ S₂ : TensorialStrength T}
    (h : ∀ A B, S₁.σ A B = S₂.σ A B) : S₁ = S₂ := by
  cases S₁; cases S₂
  have hfn : (fun A B => _) = (fun A B => _) := funext fun A => funext fun B => h A B
  congr

private theorem enrichment_ext {E₁ E₂ : KockEnrichment T}
    (h : ∀ A B, E₁.τ A B = E₂.τ A B) : E₁ = E₂ := by
  cases E₁; cases E₂
  have hfn : (fun A B => _) = (fun A B => _) := funext fun A => funext fun B => h A B
  congr

private def strengthEquivEnrichment : TensorialStrength T ≃ KockEnrichment T where
  toFun := strengthToEnrichment
  invFun := enrichmentToStrength
  left_inv S := by
    apply strength_ext; intro A B
    change C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
      (C.tensorHom (C.comp (strengthToTau S B (C.tensor A B)) (C.coev A B)) (C.id (T.onObj B))) = S.σ A B
    rw [ev_strengthToTau_tensor, ← T.map_id B, ← S.σ_nat, ← C.comp_assoc, ← T.map_comp,
        CMC.ev_coev, T.map_id, C.id_comp]
  right_inv E := by
    apply enrichment_ext; intro A B
    apply CMC.curry_eq_of_ev_eq
    dsimp only [strengthToEnrichment, enrichmentToStrength]
    rw [ev_strengthToTau, enrichment_ev_sigma]

end Clause1

/-! ### 3. Clause 2: Bijection `CotensorialStrength T ≃ CotensorialMate T` -/

section Clause2

variable {C : ClosedMonoidalCat} {T : MonadOn C}

private theorem ev_costrengthToTau' (S' : CotensorialStrength T) (A B : C.Obj) :
    C.comp (C.ev A (T.onObj B)) (C.tensorHom (costrengthToTau' S' A B) (C.id A)) =
    C.comp (T.onHom (C.ev A B)) (S'.σ' (C.ihom A B) A) :=
  CMC.ev_curry _

private theorem ev_costrengthToTau'_tensor (S' : CotensorialStrength T) {X A₁ A₂ B : C.Obj}
    (h : C.Hom X (T.onObj (C.ihom A₂ B))) (k : C.Hom A₁ A₂) :
    C.comp (C.ev A₂ (T.onObj B)) (C.tensorHom (C.comp (costrengthToTau' S' A₂ B) h) k) =
    C.comp (T.onHom (C.ev A₂ B)) (C.comp (S'.σ' (C.ihom A₂ B) A₂) (C.tensorHom h k)) := by
  calc C.comp (C.ev A₂ (T.onObj B)) (C.tensorHom (C.comp (costrengthToTau' S' A₂ B) h) k)
      = C.comp (C.ev A₂ (T.onObj B))
          (C.comp (C.tensorHom (costrengthToTau' S' A₂ B) (C.id A₂)) (C.tensorHom h k)) := by
          rw [← C.tensor_comp, C.id_comp]
    _ = C.comp (C.comp (C.ev A₂ (T.onObj B)) (C.tensorHom (costrengthToTau' S' A₂ B) (C.id A₂)))
          (C.tensorHom h k) := by rw [← C.comp_assoc]
    _ = C.comp (T.onHom (C.ev A₂ B)) (C.comp (S'.σ' (C.ihom A₂ B) A₂) (C.tensorHom h k)) := by
          rw [ev_costrengthToTau', C.comp_assoc]

private def costrengthToMate (S' : CotensorialStrength T) : CotensorialMate T where
  τ' := costrengthToTau' S'
  τ'_nat {A₁ A₂ B₁ B₂} f g := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, ev_costrengthToTau'_tensor]
    calc C.comp (T.onHom g)
            (C.comp (C.ev A₂ (T.onObj B₁)) (C.tensorHom (costrengthToTau' S' A₂ B₁) f))
        = C.comp (T.onHom g)
            (C.comp (C.ev A₂ (T.onObj B₁))
              (C.comp (C.tensorHom (costrengthToTau' S' A₂ B₁) (C.id A₂))
                (C.tensorHom (C.id (T.onObj (C.ihom A₂ B₁))) f))) := by
            rw [← C.tensor_comp, C.comp_id, C.id_comp]
      _ = C.comp (T.onHom g)
            (C.comp (T.onHom (C.ev A₂ B₁))
              (C.comp (S'.σ' (C.ihom A₂ B₁) A₂) (C.tensorHom (T.onHom (C.id (C.ihom A₂ B₁))) f))) := by
            rw [← C.comp_assoc (C.ev _ _), ev_costrengthToTau', T.map_id, C.comp_assoc]
      _ = C.comp (T.onHom (C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom (C.id (C.ihom A₂ B₁)) f))))
            (S'.σ' (C.ihom A₂ B₁) A₁) := by
            rw [← S'.σ'_nat, ← C.comp_assoc, ← C.comp_assoc, ← T.map_comp, ← T.map_comp, C.comp_assoc]
      _ = C.comp (T.onHom (C.comp (C.ev A₁ B₂) (C.tensorHom (C.ihomMap f g) (C.id A₁))))
            (S'.σ' (C.ihom A₂ B₁) A₁) := by
            rw [CMC.ev_ihomMap]
      _ = C.comp (T.onHom (C.ev A₁ B₂))
            (C.comp (S'.σ' (C.ihom A₁ B₂) A₁) (C.tensorHom (T.onHom (C.ihomMap f g)) (C.id A₁))) := by
            rw [T.map_comp, C.comp_assoc, S'.σ'_nat]
  τ'_unit B := by
    apply CMC.curry_eq_of_ev_eq
    rw [ev_costrengthToTau'_tensor, CMC.ev_unitIhomHom, ← S'.σ'_nat,
        ← C.comp_assoc, ← T.map_comp, CMC.ev_unitIhomHom, S'.σ'_rightUnit]
  τ'_curry A B D := by
    apply CMC.double_curry_eq_of_ev_eq
    calc C.comp (C.ev B (T.onObj D))
            (C.tensorHom
              (C.comp (C.ev A (C.ihom B (T.onObj D)))
                (C.tensorHom (C.comp (C.curryIhomHom A B (T.onObj D)) (costrengthToTau' S' (C.tensor A B) D)) (C.id A)))
              (C.id B))
        = C.comp (C.ev B (T.onObj D))
            (C.tensorHom
              (C.comp (C.comp (C.ev A (C.ihom B (T.onObj D))) (C.tensorHom (C.curryIhomHom A B (T.onObj D)) (C.id A)))
                (C.tensorHom (costrengthToTau' S' (C.tensor A B) D) (C.id A)))
              (C.id B)) := by
            rw [← C.id_comp (C.id A), C.tensor_comp, ← C.comp_assoc, C.id_comp]
      _ = C.comp (C.comp (C.ev B (T.onObj D))
            (C.tensorHom (C.comp (C.ev A (C.ihom B (T.onObj D))) (C.tensorHom (C.curryIhomHom A B (T.onObj D)) (C.id A)))
              (C.id B)))
            (C.tensorHom (C.tensorHom (costrengthToTau' S' (C.tensor A B) D) (C.id A)) (C.id B)) := by
            rw [← C.id_comp (C.id B), C.tensor_comp, ← C.comp_assoc, C.id_comp]
      _ = C.comp (C.ev (C.tensor A B) (T.onObj D))
            (C.comp (C.assocHom (C.ihom (C.tensor A B) (T.onObj D)) A B)
              (C.tensorHom (C.tensorHom (costrengthToTau' S' (C.tensor A B) D) (C.id A)) (C.id B))) := by
            rw [CMC.ev_curryIhomHom_2, C.comp_assoc]
      _ = C.comp (C.ev (C.tensor A B) (T.onObj D))
            (C.comp (C.tensorHom (costrengthToTau' S' (C.tensor A B) D) (C.id (C.tensor A B)))
              (C.assocHom (T.onObj (C.ihom (C.tensor A B) D)) A B)) := by
            rw [C.assoc_nat, C.tensor_id]
      _ = C.comp (T.onHom (C.ev (C.tensor A B) D))
            (C.comp (S'.σ' (C.ihom (C.tensor A B) D) (C.tensor A B))
              (C.assocHom (T.onObj (C.ihom (C.tensor A B) D)) A B)) := by
            rw [← C.comp_assoc, ev_costrengthToTau', C.comp_assoc]
      _ = C.comp (T.onHom (C.comp (C.ev (C.tensor A B) D) (C.assocHom (C.ihom (C.tensor A B) D) A B)))
            (C.comp (S'.σ' (C.tensor (C.ihom (C.tensor A B) D) A) B)
              (C.tensorHom (S'.σ' (C.ihom (C.tensor A B) D) A) (C.id B))) := by
            rw [← S'.σ'_assoc, ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp]
      _ = C.comp (T.onHom (C.comp (C.ev B D)
            (C.tensorHom (C.comp (C.ev A (C.ihom B D)) (C.tensorHom (C.curryIhomHom A B D) (C.id A))) (C.id B))))
            (C.comp (S'.σ' (C.tensor (C.ihom (C.tensor A B) D) A) B)
              (C.tensorHom (S'.σ' (C.ihom (C.tensor A B) D) A) (C.id B))) := by
            rw [CMC.ev_curryIhomHom_2]
      _ = C.comp (T.onHom (C.ev B D))
            (C.comp (S'.σ' (C.ihom B D) B)
              (C.tensorHom
                (C.comp (T.onHom (C.ev A (C.ihom B D)))
                  (C.comp (T.onHom (C.tensorHom (C.curryIhomHom A B D) (C.id A)))
                    (S'.σ' (C.ihom (C.tensor A B) D) A)))
                (C.id B))) := by
            rw [T.map_comp, C.comp_assoc, ← C.comp_assoc (T.onHom (C.tensorHom _ _)), S'.σ'_nat,
                C.comp_assoc, ← C.tensor_comp, C.id_comp, T.map_comp, C.comp_assoc]
      _ = C.comp (C.ev B (T.onObj D))
            (C.tensorHom
              (C.comp (costrengthToTau' S' B D)
                (C.comp (C.ev A (T.onObj (C.ihom B D)))
                  (C.tensorHom (C.comp (costrengthToTau' S' A (C.ihom B D)) (T.onHom (C.curryIhomHom A B D)))
                    (C.id A))))
              (C.id B)) := by
            rw [S'.σ'_nat, ← ev_costrengthToTau'_tensor, ← ev_costrengthToTau'_tensor]
      _ = C.comp (C.ev B (T.onObj D))
            (C.tensorHom
              (C.comp (C.ev A (C.ihom B (T.onObj D)))
                (C.tensorHom
                  (C.comp (C.ihomMap (C.id A) (costrengthToTau' S' B D))
                    (C.comp (costrengthToTau' S' A (C.ihom B D)) (T.onHom (C.curryIhomHom A B D))))
                  (C.id A)))
              (C.id B)) := by
            rw [CMC.ev_ihomMap_comp]
  τ'_eta A B := by
    apply CMC.curry_eq_of_ev_eq
    rw [ev_costrengthToTau'_tensor, S'.σ'_eta, T.eta_nat, CMC.ev_ihomMap, C.tensor_id, C.comp_id]
  τ'_mu A B := by
    apply CMC.curry_eq_of_ev_eq
    rw [ev_costrengthToTau'_tensor, S'.σ'_mu, ← C.comp_assoc (T.onHom (C.ev A B)), T.mu_nat,
        C.comp_assoc, ← C.comp_assoc (T.onHom (T.onHom _)), ← T.map_comp,
        ← ev_costrengthToTau', T.map_comp, C.comp_assoc, S'.σ'_nat,
        ← ev_costrengthToTau'_tensor, ← CMC.ev_ihomMap_comp]

private def mateToSigma' (M : CotensorialMate T) (A B : C.Obj) :
    C.Hom (C.tensor (T.onObj A) B) (T.onObj (C.tensor A B)) :=
  C.comp (C.ev B (T.onObj (C.tensor A B)))
    (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B))

private theorem mate_ev_sigma' (M : CotensorialMate T) (A B : C.Obj) :
    C.comp (T.onHom (C.ev A B)) (mateToSigma' M (C.ihom A B) A) =
    C.comp (C.ev A (T.onObj B)) (C.tensorHom (M.τ' A B) (C.id A)) := by
  have h1 : C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A) = C.id (C.ihom A B) := by
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, C.tensor_id, C.comp_id]
  unfold mateToSigma'
  calc C.comp (T.onHom (C.ev A B))
          (C.comp (C.ev A (T.onObj (C.tensor (C.ihom A B) A)))
            (C.tensorHom (C.comp (M.τ' A (C.tensor (C.ihom A B) A)) (T.onHom (C.coev (C.ihom A B) A)))
              (C.id A)))
      = C.comp (C.ev A (T.onObj B))
          (C.tensorHom
            (C.comp (C.ihomMap (C.id A) (T.onHom (C.ev A B)))
              (C.comp (M.τ' A (C.tensor (C.ihom A B) A)) (T.onHom (C.coev (C.ihom A B) A))))
            (C.id A)) := by rw [CMC.ev_ihomMap_comp]
    _ = C.comp (C.ev A (T.onObj B))
          (C.tensorHom
            (C.comp (M.τ' A B)
              (T.onHom (C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A))))
            (C.id A)) := by
          rw [← C.comp_assoc (C.ihomMap _ _), M.τ'_nat, C.comp_assoc, ← T.map_comp]
    _ = C.comp (C.ev A (T.onObj B)) (C.tensorHom (M.τ' A B) (C.id A)) := by
          rw [h1, T.map_id, C.comp_id]

private def mateToCostrength (M : CotensorialMate T) : CotensorialStrength T where
  σ' := mateToSigma' M
  σ'_nat {A₁ A₂ B₁ B₂} f g := by
    have hcoev : C.comp (C.ihomMap (C.id B₁) (C.tensorHom f g)) (C.coev A₁ B₁) =
        C.comp (C.ihomMap g (C.id (C.tensor A₂ B₂))) (C.comp (C.coev A₂ B₂) f) := by
      apply CMC.curry_eq_of_ev_eq
      rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, CMC.ev_ihomMap_comp, C.id_comp]
      calc C.tensorHom f g
          = C.comp (C.ev B₂ (C.tensor A₂ B₂))
              (C.comp (C.tensorHom (C.coev A₂ B₂) (C.id B₂)) (C.tensorHom f g)) := by
              rw [← C.comp_assoc, CMC.ev_coev, C.id_comp]
        _ = C.comp (C.ev B₂ (C.tensor A₂ B₂)) (C.tensorHom (C.comp (C.coev A₂ B₂) f) g) := by
              rw [← C.tensor_comp, C.id_comp]
    unfold mateToSigma'
    calc C.comp (T.onHom (C.tensorHom f g))
            (C.comp (C.ev B₁ (T.onObj (C.tensor A₁ B₁)))
              (C.tensorHom (C.comp (M.τ' B₁ (C.tensor A₁ B₁)) (T.onHom (C.coev A₁ B₁))) (C.id B₁)))
        = C.comp (C.ev B₁ (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (C.ihomMap (C.id B₁) (T.onHom (C.tensorHom f g)))
                (C.comp (M.τ' B₁ (C.tensor A₁ B₁)) (T.onHom (C.coev A₁ B₁))))
              (C.id B₁)) := by rw [CMC.ev_ihomMap_comp]
      _ = C.comp (C.ev B₁ (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (M.τ' B₁ (C.tensor A₂ B₂))
                (T.onHom (C.comp (C.ihomMap (C.id B₁) (C.tensorHom f g)) (C.coev A₁ B₁))))
              (C.id B₁)) := by
            rw [← C.comp_assoc (C.ihomMap _ _), M.τ'_nat, C.comp_assoc, ← T.map_comp]
      _ = C.comp (C.ev B₁ (T.onObj (C.tensor A₂ B₂)))
            (C.tensorHom
              (C.comp (C.ihomMap g (C.id (T.onObj (C.tensor A₂ B₂))))
                (C.comp (M.τ' B₂ (C.tensor A₂ B₂)) (C.comp (T.onHom (C.coev A₂ B₂)) (T.onHom f))))
              (C.id B₁)) := by
            rw [hcoev, T.map_comp, T.map_comp, ← C.comp_assoc (M.τ' _ _), ← M.τ'_nat, T.map_id,
                C.comp_assoc]
      _ = C.comp
            (C.comp (C.ev B₂ (T.onObj (C.tensor A₂ B₂)))
              (C.tensorHom (C.comp (M.τ' B₂ (C.tensor A₂ B₂)) (T.onHom (C.coev A₂ B₂))) (C.id B₂)))
            (C.tensorHom (T.onHom f) g) := by
            rw [CMC.ev_ihomMap_comp, C.id_comp, C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.comp_assoc]
  σ'_rightUnit A := by
    have hcoev : C.comp (C.ihomMap (C.id C.unitObj) (C.rightUnitHom A)) (C.coev A C.unitObj) =
        C.unitIhomHom A := by
      apply CMC.curry_eq_of_ev_eq
      rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id, CMC.ev_unitIhomHom]
    unfold mateToSigma'
    calc C.comp (T.onHom (C.rightUnitHom A))
            (C.comp (C.ev C.unitObj (T.onObj (C.tensor A C.unitObj)))
              (C.tensorHom (C.comp (M.τ' C.unitObj (C.tensor A C.unitObj)) (T.onHom (C.coev A C.unitObj)))
                (C.id C.unitObj)))
        = C.comp (C.ev C.unitObj (T.onObj A))
            (C.tensorHom
              (C.comp (C.ihomMap (C.id C.unitObj) (T.onHom (C.rightUnitHom A)))
                (C.comp (M.τ' C.unitObj (C.tensor A C.unitObj)) (T.onHom (C.coev A C.unitObj))))
              (C.id C.unitObj)) := by rw [CMC.ev_ihomMap_comp]
      _ = C.comp (C.ev C.unitObj (T.onObj A))
            (C.tensorHom (C.comp (M.τ' C.unitObj A) (T.onHom (C.unitIhomHom A))) (C.id C.unitObj)) := by
            rw [← C.comp_assoc (C.ihomMap _ _), M.τ'_nat, C.comp_assoc, ← T.map_comp, hcoev]
      _ = C.rightUnitHom (T.onObj A) := by rw [M.τ'_unit, CMC.ev_unitIhomHom]
  σ'_assoc A B D := by
    have hcoev :
        C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)) =
        C.comp (C.ihomMap (C.id B) (C.ihomMap (C.id D) (C.assocHom A B D)))
          (C.comp (C.ihomMap (C.id B) (C.coev (C.tensor A B) D)) (C.coev A B)) := by
      apply CMC.double_curry_eq_of_ev_eq
      calc C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom (C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D))) (C.id B)))
                (C.id D))
          = C.comp (C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.id B)))
                (C.id D)))
              (C.tensorHom (C.tensorHom (C.coev A (C.tensor B D)) (C.id B)) (C.id D)) := by
              rw [← C.id_comp (C.id B), C.tensor_comp, ← C.comp_assoc, C.id_comp,
                  ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc, C.id_comp]
        _ = C.comp (C.ev (C.tensor B D) (C.tensor A (C.tensor B D)))
              (C.comp (C.tensorHom (C.coev A (C.tensor B D)) (C.id (C.tensor B D))) (C.assocHom A B D)) := by
              rw [CMC.ev_curryIhomHom_2, C.comp_assoc, C.assoc_nat, C.tensor_id]
        _ = C.assocHom A B D := by rw [← C.comp_assoc, CMC.ev_coev, C.id_comp]
        _ = C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ihomMap (C.id D) (C.assocHom A B D))
                  (C.comp (C.coev (C.tensor A B) D)
                    (C.comp (C.ev B (C.tensor A B)) (C.tensorHom (C.coev A B) (C.id B)))))
                (C.id D)) := by
              rw [CMC.ev_coev, C.comp_id, CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
        _ = C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom
                    (C.comp (C.ihomMap (C.id B) (C.ihomMap (C.id D) (C.assocHom A B D)))
                      (C.comp (C.ihomMap (C.id B) (C.coev (C.tensor A B) D)) (C.coev A B)))
                    (C.id B)))
                (C.id D)) := by
              rw [CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp]
    have hStep :
        C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
          (C.tensorHom
            (C.comp (C.ev B (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
              (C.tensorHom
                (C.comp (C.curryIhomHom B D (T.onObj (C.tensor A (C.tensor B D))))
                  (C.comp (M.τ' (C.tensor B D) (C.tensor A (C.tensor B D))) (T.onHom (C.coev A (C.tensor B D)))))
                (C.id B)))
            (C.id D)) =
        C.comp (mateToSigma' M A (C.tensor B D)) (C.assocHom (T.onObj A) B D) := by
      unfold mateToSigma'
      calc C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
                  (C.tensorHom
                    (C.comp (C.curryIhomHom B D (T.onObj (C.tensor A (C.tensor B D))))
                      (C.comp (M.τ' (C.tensor B D) (C.tensor A (C.tensor B D))) (T.onHom (C.coev A (C.tensor B D)))))
                    (C.id B)))
                (C.id D))
          = C.comp (C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
                  (C.tensorHom (C.curryIhomHom B D (T.onObj (C.tensor A (C.tensor B D)))) (C.id B)))
                (C.id D)))
              (C.tensorHom
                (C.tensorHom (C.comp (M.τ' (C.tensor B D) (C.tensor A (C.tensor B D)))
                  (T.onHom (C.coev A (C.tensor B D)))) (C.id B))
                (C.id D)) := by
              rw [← C.id_comp (C.id B), C.tensor_comp, ← C.comp_assoc, C.id_comp,
                  ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc, C.id_comp]
        _ = C.comp (C.ev (C.tensor B D) (T.onObj (C.tensor A (C.tensor B D))))
              (C.comp (C.tensorHom (C.comp (M.τ' (C.tensor B D) (C.tensor A (C.tensor B D)))
                  (T.onHom (C.coev A (C.tensor B D)))) (C.id (C.tensor B D)))
                (C.assocHom (T.onObj A) B D)) := by
              rw [CMC.ev_curryIhomHom_2, C.comp_assoc, C.assoc_nat, C.tensor_id]
        _ = _ := by rw [← C.comp_assoc]
    rw [← hStep, ← C.comp_assoc (C.curryIhomHom _ _ _), M.τ'_curry]
    calc C.comp (T.onHom (C.assocHom A B D))
            (C.comp (mateToSigma' M (C.tensor A B) D) (C.tensorHom (mateToSigma' M A B) (C.id D)))
        = C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (C.ihomMap (C.id D) (T.onHom (C.assocHom A B D)))
                (C.comp (M.τ' D (C.tensor (C.tensor A B) D))
                  (C.comp (T.onHom (C.coev (C.tensor A B) D)) (mateToSigma' M A B))))
              (C.id D)) := by
            unfold mateToSigma'
            rw [CMC.ev_ihomMap_comp, C.comp_assoc (C.ev D _), ← C.tensor_comp, C.id_comp, C.comp_assoc (M.τ' D _)]
      _ = C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (M.τ' D (C.tensor A (C.tensor B D)))
                (C.comp (T.onHom (C.comp (C.ihomMap (C.id D) (C.assocHom A B D)) (C.coev (C.tensor A B) D)))
                  (mateToSigma' M A B)))
              (C.id D)) := by
            rw [← C.comp_assoc (C.ihomMap _ _), M.τ'_nat, C.comp_assoc,
                ← C.comp_assoc (T.onHom (C.ihomMap _ _)), ← T.map_comp]
      _ = C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (M.τ' D (C.tensor A (C.tensor B D)))
                (C.comp (C.ev B (T.onObj (C.ihom D (C.tensor A (C.tensor B D)))))
                  (C.tensorHom
                    (C.comp (M.τ' B (C.ihom D (C.tensor A (C.tensor B D))))
                      (T.onHom (C.comp (C.ihomMap (C.id B)
                          (C.comp (C.ihomMap (C.id D) (C.assocHom A B D)) (C.coev (C.tensor A B) D)))
                        (C.coev A B))))
                    (C.id B))))
              (C.id D)) := by
            unfold mateToSigma'
            rw [← CMC.ev_ihomMap_comp, ← C.comp_assoc (C.ihomMap _ _),
                M.τ'_nat, C.comp_assoc, ← T.map_comp]
      _ = C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
            (C.tensorHom
              (C.comp (C.ev B (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
                (C.tensorHom
                  (C.comp (C.ihomMap (C.id B) (M.τ' D (C.tensor A (C.tensor B D))))
                    (C.comp (M.τ' B (C.ihom D (C.tensor A (C.tensor B D))))
                      (C.comp (T.onHom (C.curryIhomHom B D (C.tensor A (C.tensor B D))))
                        (T.onHom (C.coev A (C.tensor B D))))))
                  (C.id B)))
              (C.id D)) := by
            have hMap :
                C.comp (C.ihomMap (C.id B)
                    (C.comp (C.ihomMap (C.id D) (C.assocHom A B D)) (C.coev (C.tensor A B) D)))
                  (C.coev A B) =
                C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)) := by
              rw [hcoev]; apply CMC.curry_eq_of_ev_eq
              rw [CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, C.comp_assoc]
            rw [hMap, T.map_comp, CMC.ev_ihomMap_comp]
      _ = _ := by rw [C.comp_assoc, C.comp_assoc]
  σ'_eta A B := by
    unfold mateToSigma'
    calc C.comp
            (C.comp (C.ev B (T.onObj (C.tensor A B)))
              (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B)))
            (C.tensorHom (T.eta A) (C.id B))
        = C.comp (C.ev B (T.onObj (C.tensor A B)))
            (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (C.comp (T.onHom (C.coev A B)) (T.eta A))) (C.id B)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.id_comp, ← C.comp_assoc, C.comp_assoc]
      _ = C.comp (C.ev B (T.onObj (C.tensor A B)))
            (C.tensorHom (C.comp (C.ihomMap (C.id B) (T.eta (C.tensor A B))) (C.coev A B)) (C.id B)) := by
            rw [T.eta_nat, ← C.comp_assoc, M.τ'_eta]
      _ = T.eta (C.tensor A B) := by rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
  σ'_mu A B := by
    unfold mateToSigma'
    calc C.comp
            (C.comp (C.ev B (T.onObj (C.tensor A B)))
              (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B)))
            (C.tensorHom (T.mu A) (C.id B))
        = C.comp (C.ev B (T.onObj (C.tensor A B)))
            (C.tensorHom
              (C.comp (C.comp (M.τ' B (C.tensor A B)) (T.mu (C.ihom B (C.tensor A B))))
                (T.onHom (T.onHom (C.coev A B))))
              (C.id B)) := by
            rw [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_assoc (M.τ' _ _),
                T.mu_nat, ← C.comp_assoc (M.τ' _ _)]
      _ = C.comp (T.mu (C.tensor A B))
            (C.comp (C.ev B (T.onObj (T.onObj (C.tensor A B))))
              (C.tensorHom
                (C.comp (M.τ' B (T.onObj (C.tensor A B)))
                  (T.onHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B)))))
                (C.id B))) := by
            rw [M.τ'_mu, C.comp_assoc, C.comp_assoc, ← T.map_comp, CMC.ev_ihomMap_comp]
      _ = C.comp (T.mu (C.tensor A B))
            (C.comp (T.onHom (C.comp (C.ev B (T.onObj (C.tensor A B)))
                (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B))))
              (C.comp (C.ev B (T.onObj (C.tensor (T.onObj A) B)))
                (C.tensorHom (C.comp (M.τ' B (C.tensor (T.onObj A) B)) (T.onHom (C.coev (T.onObj A) B)))
                  (C.id B)))) := by
            have hcoev :
                C.comp (C.ihomMap (C.id B)
                    (C.comp (C.ev B (T.onObj (C.tensor A B)))
                      (C.tensorHom (C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B))))
                  (C.coev (T.onObj A) B) =
                C.comp (M.τ' B (C.tensor A B)) (T.onHom (C.coev A B)) := by
              apply CMC.curry_eq_of_ev_eq
              rw [CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
            conv => lhs; rw [← hcoev]
            rw [T.map_comp, ← C.comp_assoc (M.τ' _ _), ← M.τ'_nat, C.comp_assoc,
                CMC.ev_ihomMap_comp]

private theorem costrength_ext {S₁ S₂ : CotensorialStrength T}
    (h : ∀ A B, S₁.σ' A B = S₂.σ' A B) : S₁ = S₂ := by
  cases S₁; cases S₂
  have hfn : (fun A B => _) = (fun A B => _) := funext fun A => funext fun B => h A B
  congr

private theorem mate_ext {M₁ M₂ : CotensorialMate T}
    (h : ∀ A B, M₁.τ' A B = M₂.τ' A B) : M₁ = M₂ := by
  cases M₁; cases M₂
  have hfn : (fun A B => _) = (fun A B => _) := funext fun A => funext fun B => h A B
  congr

private def costrengthEquivMate : CotensorialStrength T ≃ CotensorialMate T where
  toFun := costrengthToMate
  invFun := mateToCostrength
  left_inv S' := by
    apply costrength_ext; intro A B
    change C.comp (C.ev B (T.onObj (C.tensor A B)))
      (C.tensorHom (C.comp (costrengthToTau' S' B (C.tensor A B)) (T.onHom (C.coev A B))) (C.id B)) = S'.σ' A B
    rw [ev_costrengthToTau'_tensor, ← S'.σ'_nat, ← C.comp_assoc, ← T.map_comp,
        CMC.ev_coev, T.map_id, C.id_comp]
  right_inv M := by
    apply mate_ext; intro A B
    apply CMC.curry_eq_of_ev_eq
    dsimp only [costrengthToMate, mateToCostrength]
    rw [ev_costrengthToTau', mate_ev_sigma']

end Clause2

/-! ### 4. Clause 3: Exact Mate Equivalences for `(diamond)` and `(heart)` -/

section Clause3

variable {C : ClosedMonoidalCat} {T : MonadOn C}
variable (S : TensorialStrength T) (S' : CotensorialStrength T)

private theorem compatDiamond_iff_mateDiamond :
    CompatDiamond S S' ↔ MateDiamond (strengthToTau S) (costrengthToTau' S') := by
  constructor
  · intro hD A B
    apply CMC.curry_eq_of_ev_eq
    rw [CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp]
    rw [ev_costrengthToTau'_tensor, ← S'.σ'_nat, ← C.comp_assoc (T.onHom (C.ev _ _)),
        ← T.map_comp, ev_strengthToTau, T.map_comp, C.comp_assoc]
    rw [ev_strengthToTau_tensor, ← T.map_id A, ← S.σ_nat, ← C.comp_assoc (T.onHom (C.ev _ _)),
        ← T.map_comp, ev_costrengthToTau', T.map_comp, C.comp_assoc]
    rw [← C.comp_assoc (T.mu B), ← T.mu_nat, C.comp_assoc,
        ← C.comp_assoc (T.mu B), ← T.mu_nat, C.comp_assoc]
    have hD_inst := hD (C.ihom A B) A
    rw [← C.comp_assoc (T.mu _), ← C.comp_assoc (T.mu _)] at hD_inst
    calc C.comp (T.onHom (C.ev A B))
            (C.comp (T.mu (C.tensor (C.ihom A B) A))
              (C.comp (T.onHom (S.σ (C.ihom A B) A)) (S'.σ' (C.ihom A B) (T.onObj A))))
        = C.comp (T.onHom (C.ev A B))
            (C.comp (C.comp (T.mu (C.tensor (C.ihom A B) A)) (T.onHom (S.σ (C.ihom A B) A)))
              (S'.σ' (C.ihom A B) (T.onObj A))) := by rw [← C.comp_assoc (T.mu _)]
      _ = C.comp (T.onHom (C.ev A B))
            (C.comp (C.comp (T.mu (C.tensor (C.ihom A B) A)) (T.onHom (S'.σ' (C.ihom A B) A)))
              (S.σ (T.onObj (C.ihom A B)) A)) := by rw [← hD_inst]
      _ = _ := by rw [C.comp_assoc]
  · intro hM A B
    have hM_ev := congrArg (fun g => C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
      (C.tensorHom (C.comp g (T.onHom (C.coev A B))) (C.id (T.onObj B)))) (hM B (C.tensor A B))
    have hL :
        C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
          (C.tensorHom
            (C.comp
              (C.comp (C.ihomMap (C.id (T.onObj B)) (T.mu (C.tensor A B)))
                (C.comp (costrengthToTau' S' (T.onObj B) (T.onObj (C.tensor A B)))
                  (T.onHom (strengthToTau S B (C.tensor A B)))))
              (T.onHom (C.coev A B)))
            (C.id (T.onObj B))) =
        C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S.σ A B)) (S'.σ' A (T.onObj B))) := by
      rw [C.comp_assoc, C.comp_assoc, CMC.ev_ihomMap_comp,
          ev_costrengthToTau'_tensor, ← T.map_comp, ← S'.σ'_nat,
          ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp,
          ev_strengthToTau_tensor, ← T.map_id B, ← S.σ_nat,
          ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp, CMC.ev_coev, T.map_id, C.id_comp]
    have hR :
        C.comp (C.ev (T.onObj B) (T.onObj (C.tensor A B)))
          (C.tensorHom
            (C.comp
              (C.comp (C.ihomMap (C.id (T.onObj B)) (T.mu (C.tensor A B)))
                (C.comp (strengthToTau S B (T.onObj (C.tensor A B)))
                  (costrengthToTau' S' B (C.tensor A B))))
              (T.onHom (C.coev A B)))
            (C.id (T.onObj B))) =
        C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S'.σ' A B)) (S.σ (T.onObj A) B)) := by
      rw [C.comp_assoc, C.comp_assoc, CMC.ev_ihomMap_comp,
          ev_strengthToTau_tensor, ← T.map_id B, ← S.σ_nat,
          ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp,
          ev_costrengthToTau'_tensor, ← S'.σ'_nat,
          ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp, CMC.ev_coev, T.map_id, C.id_comp]
    rw [hL, hR] at hM_ev
    exact hM_ev.symm

private theorem compatHeart_iff_mateHeart :
    CompatHeart S S' ↔ MateHeart (strengthToTau S) (costrengthToTau' S') S' := by
  constructor
  · intro hH B D E
    apply CMC.double_curry_eq_of_ev_eq
    have hLHS :
        C.comp (C.ev D (T.onObj E))
          (C.tensorHom
            (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj E)))
              (C.tensorHom
                (C.comp (C.curryIhomHom (T.onObj B) D (T.onObj E))
                  (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (strengthToTau S (C.tensor B D) E)))
                (C.id (T.onObj B))))
            (C.id D)) =
        C.comp (T.onHom (C.ev (C.tensor B D) E))
          (C.comp (S.σ (C.ihom (C.tensor B D) E) (C.tensor B D))
            (C.comp (C.tensorHom (C.id (C.ihom (C.tensor B D) E)) (S'.σ' B D))
              (C.assocHom (C.ihom (C.tensor B D) E) (T.onObj B) D))) := by
      calc C.comp (C.ev D (T.onObj E))
              (C.tensorHom
                (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj E)))
                  (C.tensorHom
                    (C.comp (C.curryIhomHom (T.onObj B) D (T.onObj E))
                      (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (strengthToTau S (C.tensor B D) E)))
                    (C.id (T.onObj B))))
                (C.id D))
          = C.comp (C.comp (C.ev D (T.onObj E))
              (C.tensorHom
                (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj E)))
                  (C.tensorHom (C.curryIhomHom (T.onObj B) D (T.onObj E)) (C.id (T.onObj B))))
                (C.id D)))
              (C.tensorHom
                (C.tensorHom
                  (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (strengthToTau S (C.tensor B D) E))
                  (C.id (T.onObj B)))
                (C.id D)) := by
              rw [← C.id_comp (C.id (T.onObj B)), C.tensor_comp, ← C.comp_assoc, C.id_comp,
                  ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc, C.id_comp]
        _ = C.comp (C.ev (C.tensor (T.onObj B) D) (T.onObj E))
              (C.comp (C.tensorHom
                  (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (strengthToTau S (C.tensor B D) E))
                  (C.id (C.tensor (T.onObj B) D)))
                (C.assocHom (C.ihom (C.tensor B D) E) (T.onObj B) D)) := by
              rw [CMC.ev_curryIhomHom_2, C.comp_assoc, C.assoc_nat, C.tensor_id]
        _ = C.comp (C.ev (T.onObj (C.tensor B D)) (T.onObj E))
              (C.comp (C.tensorHom (strengthToTau S (C.tensor B D) E) (S'.σ' B D))
                (C.assocHom (C.ihom (C.tensor B D) E) (T.onObj B) D)) := by
              rw [← C.comp_assoc (C.ev _ _), CMC.ev_ihomMap_comp, C.id_comp, C.comp_assoc]
        _ = _ := by
              rw [← C.comp_assoc (C.ev _ _),
                  show C.tensorHom (strengthToTau S (C.tensor B D) E) (S'.σ' B D) =
                    C.comp (C.tensorHom (strengthToTau S (C.tensor B D) E) (C.id (T.onObj (C.tensor B D))))
                      (C.tensorHom (C.id (C.ihom (C.tensor B D) E)) (S'.σ' B D)) by
                    rw [← C.tensor_comp, C.comp_id, C.id_comp],
                  ← C.comp_assoc (C.ev _ _), ev_strengthToTau, C.comp_assoc, C.comp_assoc]
    have hRHS :
        C.comp (C.ev D (T.onObj E))
          (C.tensorHom
            (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj E)))
              (C.tensorHom
                (C.comp (C.ihomMap (C.id (T.onObj B)) (costrengthToTau' S' D E))
                  (C.comp (strengthToTau S B (C.ihom D E)) (C.curryIhomHom B D E)))
                (C.id (T.onObj B))))
            (C.id D)) =
        C.comp (T.onHom (C.ev (C.tensor B D) E))
          (C.comp (T.onHom (C.assocHom (C.ihom (C.tensor B D) E) B D))
            (C.comp (S'.σ' (C.tensor (C.ihom (C.tensor B D) E) B) D)
              (C.tensorHom (S.σ (C.ihom (C.tensor B D) E) B) (C.id D)))) := by
      rw [CMC.ev_ihomMap_comp, ev_strengthToTau_tensor, ← T.map_id B, ← S.σ_nat]
      rw [← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp, CMC.ev_curryIhomHom_1]
      rw [ev_costrengthToTau'_tensor, ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc (S'.σ' _ _),
          ← S'.σ'_nat, ← C.comp_assoc (T.onHom (C.ev D E)), ← C.comp_assoc (T.onHom (C.ev D E)),
          ← T.map_comp, CMC.ev_curry, T.map_comp, C.comp_assoc, C.comp_assoc, C.id_comp]
    rw [hLHS, hRHS, hH]
  · intro hM A B D
    have hcoev :
        C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)) =
        C.comp (C.ihomMap (C.id B) (C.ihomMap (C.id D) (C.assocHom A B D)))
          (C.comp (C.ihomMap (C.id B) (C.coev (C.tensor A B) D)) (C.coev A B)) := by
      apply CMC.double_curry_eq_of_ev_eq
      calc C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom (C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D))) (C.id B)))
                (C.id D))
          = C.comp (C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.id B)))
                (C.id D)))
              (C.tensorHom (C.tensorHom (C.coev A (C.tensor B D)) (C.id B)) (C.id D)) := by
              rw [← C.id_comp (C.id B), C.tensor_comp, ← C.comp_assoc, C.id_comp,
                  ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc, C.id_comp]
        _ = C.comp (C.ev (C.tensor B D) (C.tensor A (C.tensor B D)))
              (C.comp (C.tensorHom (C.coev A (C.tensor B D)) (C.id (C.tensor B D))) (C.assocHom A B D)) := by
              rw [CMC.ev_curryIhomHom_2, C.comp_assoc, C.assoc_nat, C.tensor_id]
        _ = C.assocHom A B D := by rw [← C.comp_assoc, CMC.ev_coev, C.id_comp]
        _ = C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ihomMap (C.id D) (C.assocHom A B D))
                  (C.comp (C.coev (C.tensor A B) D)
                    (C.comp (C.ev B (C.tensor A B)) (C.tensorHom (C.coev A B) (C.id B)))))
                (C.id D)) := by
              rw [CMC.ev_coev, C.comp_id, CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
        _ = C.comp (C.ev D (C.tensor A (C.tensor B D)))
              (C.tensorHom
                (C.comp (C.ev B (C.ihom D (C.tensor A (C.tensor B D))))
                  (C.tensorHom
                    (C.comp (C.ihomMap (C.id B) (C.ihomMap (C.id D) (C.assocHom A B D)))
                      (C.comp (C.ihomMap (C.id B) (C.coev (C.tensor A B) D)) (C.coev A B)))
                    (C.id B)))
                (C.id D)) := by
              rw [CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp]
    have hM_ev := congrArg
      (fun g => C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
        (C.tensorHom
          (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
            (C.tensorHom (C.comp g (C.coev A (C.tensor B D))) (C.id (T.onObj B))))
          (C.id D)))
      (hM B D (C.tensor A (C.tensor B D)))
    have hL :
        C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
          (C.tensorHom
            (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
              (C.tensorHom
                (C.comp
                  (C.comp (C.curryIhomHom (T.onObj B) D (T.onObj (C.tensor A (C.tensor B D))))
                    (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj (C.tensor A (C.tensor B D)))))
                      (strengthToTau S (C.tensor B D) (C.tensor A (C.tensor B D)))))
                  (C.coev A (C.tensor B D)))
                (C.id (T.onObj B))))
            (C.id D)) =
        C.comp (S.σ A (C.tensor B D))
          (C.comp (C.tensorHom (C.id A) (S'.σ' B D)) (C.assocHom A (T.onObj B) D)) := by
      calc _ = C.comp (C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
                (C.tensorHom
                  (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
                    (C.tensorHom (C.curryIhomHom (T.onObj B) D (T.onObj (C.tensor A (C.tensor B D))))
                      (C.id (T.onObj B))))
                  (C.id D)))
                (C.tensorHom
                  (C.tensorHom
                    (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj (C.tensor A (C.tensor B D)))))
                      (C.comp (strengthToTau S (C.tensor B D) (C.tensor A (C.tensor B D)))
                        (C.coev A (C.tensor B D))))
                    (C.id (T.onObj B)))
                  (C.id D)) := by
              rw [C.comp_assoc (C.curryIhomHom _ _ _), C.comp_assoc (C.ihomMap _ _),
                  ← C.id_comp (C.id (T.onObj B)), C.tensor_comp, ← C.comp_assoc, C.id_comp,
                  ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc, C.id_comp]
        _ = C.comp (C.ev (C.tensor (T.onObj B) D) (T.onObj (C.tensor A (C.tensor B D))))
              (C.comp
                (C.tensorHom
                  (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj (C.tensor A (C.tensor B D)))))
                    (C.comp (strengthToTau S (C.tensor B D) (C.tensor A (C.tensor B D)))
                      (C.coev A (C.tensor B D))))
                  (C.id (C.tensor (T.onObj B) D)))
                (C.assocHom A (T.onObj B) D)) := by
              rw [CMC.ev_curryIhomHom_2, C.comp_assoc, C.assoc_nat, C.tensor_id]
        _ = C.comp (C.ev (T.onObj (C.tensor B D)) (T.onObj (C.tensor A (C.tensor B D))))
              (C.comp
                (C.tensorHom
                  (C.comp (strengthToTau S (C.tensor B D) (C.tensor A (C.tensor B D)))
                    (C.coev A (C.tensor B D)))
                  (S'.σ' B D))
                (C.assocHom A (T.onObj B) D)) := by
              rw [← C.comp_assoc (C.ev _ _), CMC.ev_ihomMap_comp, C.id_comp, C.comp_assoc]
        _ = C.comp (T.onHom (C.ev (C.tensor B D) (C.tensor A (C.tensor B D))))
              (C.comp (S.σ (C.ihom (C.tensor B D) (C.tensor A (C.tensor B D))) (C.tensor B D))
                (C.comp (C.tensorHom (C.coev A (C.tensor B D)) (S'.σ' B D))
                  (C.assocHom A (T.onObj B) D))) := by
              rw [← C.comp_assoc (C.ev _ _), ev_strengthToTau_tensor, C.comp_assoc, C.comp_assoc]
        _ = C.comp (S.σ A (C.tensor B D))
              (C.comp (C.tensorHom (C.id A) (S'.σ' B D)) (C.assocHom A (T.onObj B) D)) := by
              have hsplit : C.tensorHom (C.coev A (C.tensor B D)) (S'.σ' B D) =
                  C.comp (C.tensorHom (C.coev A (C.tensor B D)) (T.onHom (C.id (C.tensor B D))))
                    (C.tensorHom (C.id A) (S'.σ' B D)) := by
                rw [T.map_id, ← C.tensor_comp, C.comp_id, C.id_comp]
              rw [hsplit, ← C.comp_assoc (S.σ _ _), ← C.comp_assoc (S.σ _ _), ← S.σ_nat,
                  ← C.comp_assoc (T.onHom (C.ev _ _)), ← C.comp_assoc (T.onHom (C.ev _ _)),
                  ← C.comp_assoc (T.onHom (C.ev _ _)),
                  ← T.map_comp, CMC.ev_coev, T.map_id, C.id_comp, C.comp_assoc]
    have hR :
        C.comp (C.ev D (T.onObj (C.tensor A (C.tensor B D))))
          (C.tensorHom
            (C.comp (C.ev (T.onObj B) (C.ihom D (T.onObj (C.tensor A (C.tensor B D)))))
              (C.tensorHom
                (C.comp
                  (C.comp (C.ihomMap (C.id (T.onObj B)) (costrengthToTau' S' D (C.tensor A (C.tensor B D))))
                    (C.comp (strengthToTau S B (C.ihom D (C.tensor A (C.tensor B D))))
                      (C.curryIhomHom B D (C.tensor A (C.tensor B D)))))
                  (C.coev A (C.tensor B D)))
                (C.id (T.onObj B))))
            (C.id D)) =
        C.comp (T.onHom (C.assocHom A B D))
          (C.comp (S'.σ' (C.tensor A B) D) (C.tensorHom (S.σ A B) (C.id D))) := by
      rw [C.comp_assoc, C.comp_assoc, hcoev, CMC.ev_ihomMap_comp, ev_strengthToTau_tensor,
          ← T.map_id B, ← S.σ_nat, ← C.comp_assoc (T.onHom (C.ev _ _)), ← T.map_comp,
          CMC.ev_ihomMap_comp, CMC.ev_ihomMap_comp, CMC.ev_coev, C.comp_id]
      rw [ev_costrengthToTau'_tensor, ← C.id_comp (C.id D), C.tensor_comp, ← C.comp_assoc (S'.σ' _ _),
          ← S'.σ'_nat, ← C.comp_assoc (T.onHom (C.ev _ _)), ← C.comp_assoc (T.onHom (C.ev _ _)),
          ← T.map_comp, CMC.ev_ihomMap_comp, C.id_comp, CMC.ev_coev, C.comp_id, C.comp_assoc]
    rw [hL, hR] at hM_ev
    exact hM_ev.symm

end Clause3

/-! ### 5. Clause 4: Positive and Negative Witnesses -/

section Clause4

private theorem z2_compatDiamond :
    CompatDiamond (writerStrength z2Monoid) (writerCostrength z2Monoid) := by
  intro A B
  funext ⟨⟨m₁, a⟩, ⟨m₂, b⟩⟩
  change (xor m₂ m₁, (a, b)) = (xor m₁ m₂, (a, b))
  cases m₁ <;> cases m₂ <;> rfl

private theorem writer_compatHeart (M : SimpleMonoid) :
    CompatHeart (writerStrength M) (writerCostrength M) := by
  intro A B D
  rfl

private theorem leftZero_not_compatDiamond :
    ¬ CompatDiamond (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid) := by
  intro hD
  have h := congrFun (hD PUnit PUnit) ((some false, PUnit.unit), (some true, PUnit.unit))
  have hfst := congrArg Prod.fst h
  change (some true : Option Bool) = some false at hfst
  exact Bool.noConfusion (Option.some.inj hfst)

private theorem graded_not_compatHeart :
    ¬ CompatHeart gradedPhiStrength gradedPsiCostrength := by
  intro hH
  let U : Bool → Type := fun _ => PUnit
  let p : z2GradedClosedCat.tensor
      (z2GradedClosedCat.tensor U (gradedBit3Monad.onObj U)) U true :=
    ⟨false, true, ⟨rfl⟩,
      ⟨true, true, ⟨rfl⟩, PUnit.unit, ((true, false, false), PUnit.unit)⟩,
      PUnit.unit⟩
  have h := congrFun (congrFun (hH U U U) true) p
  have hfst := congrArg Prod.fst h
  change ((false, false, true) : Bit3) = (false, true, false) at hfst
  have h2 := congrArg (fun x : Bit3 => x.2.1) hfst
  exact Bool.noConfusion h2

end Clause4

/-! ### 6. Main Theorem Assembly -/

private theorem main_proof :
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C),
      Nonempty (TensorialStrength T ≃ KockEnrichment T)) ∧
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C),
      Nonempty (CotensorialStrength T ≃ CotensorialMate T)) ∧
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C)
      (S : TensorialStrength T) (S' : CotensorialStrength T),
      (CompatDiamond S S' ↔ MateDiamond (strengthToTau S) (costrengthToTau' S')) ∧
      (CompatHeart S S' ↔ MateHeart (strengthToTau S) (costrengthToTau' S') S')) ∧
    ((CompatDiamond (writerStrength z2Monoid) (writerCostrength z2Monoid) ∧
      CompatHeart (writerStrength z2Monoid) (writerCostrength z2Monoid)) ∧
     (CompatHeart (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid) ∧
      ¬ CompatDiamond (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid)) ∧
     ¬ CompatHeart gradedPhiStrength gradedPsiCostrength) :=
  ⟨fun _ _ => ⟨strengthEquivEnrichment⟩,
   fun _ _ => ⟨costrengthEquivMate⟩,
   fun _ _ S S' => ⟨compatDiamond_iff_mateDiamond S S', compatHeart_iff_mateHeart S S'⟩,
   ⟨⟨z2_compatDiamond, writer_compatHeart z2Monoid⟩,
    ⟨writer_compatHeart leftZeroMonoid, leftZero_not_compatDiamond⟩,
    graded_not_compatHeart⟩⟩

end OMA.S_mo_118659.Proof

theorem OMA.solution : type_of% @OMA.S_mo_118659.main :=
  OMA.S_mo_118659.Proof.main_proof
