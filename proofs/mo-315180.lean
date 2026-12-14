import OMAStatements.S_mo_315180
import Mathlib

namespace LabA
open OMA.S_mo_315180

theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D} {α β : NatTrans F G}
    (h : ∀ a, α.app a = β.app a) : α = β := by
  obtain ⟨f, hf⟩ := α
  obtain ⟨g, hg⟩ := β
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem functor_ext {C D : SmallCat} (F G : CatFunctor C D)
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b : C.Obj} (f : C.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  obtain ⟨Fo, Fm, Fi, Fc⟩ := F
  obtain ⟨Go, Gm, Gi, Gc⟩ := G
  have ho : Fo = Go := funext hobj
  subst ho
  have hm : @Fm = @Gm := by
    funext a b f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

theorem emAlg_ext {B : SmallCat} {M : SmallMonad B} (X Y : EMAlgebra M)
    (hc : X.carrier = Y.carrier) (ha : HEq X.act Y.act) : X = Y := by
  obtain ⟨c, act, hu, hs⟩ := X
  obtain ⟨c', act', hu', hs'⟩ := Y
  have hc' : c = c' := hc
  subst hc'
  have ha' : act = act' := eq_of_heq ha
  subst ha'
  rfl

theorem act_heq {B : SmallCat} {M : SmallMonad B} {X Y : EMAlgebra M} (h : X = Y) :
    HEq X.act Y.act := by
  subst h
  exact HEq.rfl

theorem emHom_ext {B : SmallCat} {M : SmallMonad B} {X Y : EMAlgebra M} (f g : EMAlgHom X Y)
    (h : f.hom = g.hom) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have h' : f = g := h
  subst h'
  rfl

theorem emHom_heq {B : SmallCat} {M : SmallMonad B} {X Y X' Y' : EMAlgebra M}
    (hX : X = X') (hY : Y = Y') (f : EMAlgHom X Y) (g : EMAlgHom X' Y')
    (h : HEq f.hom g.hom) : HEq f g := by
  subst hX
  subst hY
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have h' : f = g := eq_of_heq h
  subst h'
  exact HEq.rfl

theorem monadMorphism_ext {B : SmallCat} {S M : SmallMonad B} (φ ψ : MonadMorphism S M)
    (h : φ.toNat = ψ.toNat) : φ = ψ := by
  obtain ⟨n, h1, h2⟩ := φ
  obtain ⟨n', h1', h2'⟩ := ψ
  have h' : n = n' := h
  subst h'
  rfl

theorem kan_uniq {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) {F : CatFunctor B B}
    (α α' : NatTrans F R.T)
    (h : ∀ a, B.comp (R.counit.app a) (α.app (j.obj a)) =
      B.comp (R.counit.app a) (α'.app (j.obj a))) : α = α' :=
  (R.univ F (NatTrans.vcomp R.counit (NatTrans.whiskerRight α j))).unique rfl
    (natTrans_ext (fun a => (h a).symm))

noncomputable def kanLift {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j)
    (F : CatFunctor B B) (β : NatTrans (CatFunctor.comp F j) j) : NatTrans F R.T :=
  Classical.choose (R.univ F β).exists

theorem kanLift_app {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j)
    (F : CatFunctor B B) (β : NatTrans (CatFunctor.comp F j) j) (a : A.Obj) :
    B.comp (R.counit.app a) ((kanLift R F β).app (j.obj a)) = β.app a := by
  have h := Classical.choose_spec (R.univ F β).exists
  have h2 := congrArg (fun n => NatTrans.app n a) h
  exact h2

def etaBeta {A B : SmallCat} (j : CatFunctor A B) :
    NatTrans (CatFunctor.comp (CatFunctor.id B) j) j where
  app a := B.id (j.obj a)
  naturality f := (B.comp_id (j.map f)).trans (B.id_comp (j.map f)).symm

def muBeta {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    NatTrans (CatFunctor.comp (CatFunctor.comp R.T R.T) j) j where
  app a := B.comp (R.counit.app a) (R.T.map (R.counit.app a))
  naturality {a b} f := by
    have hn : B.comp (j.map f) (R.counit.app a) =
        B.comp (R.counit.app b) (R.T.map (j.map f)) := R.counit.naturality f
    show B.comp (j.map f) (B.comp (R.counit.app a) (R.T.map (R.counit.app a))) =
      B.comp (B.comp (R.counit.app b) (R.T.map (R.counit.app b))) (R.T.map (R.T.map (j.map f)))
    refine Eq.trans (b := B.comp (B.comp (j.map f) (R.counit.app a)) (R.T.map (R.counit.app a))) ((B.comp_assoc _ _ _).symm) ?_
    refine Eq.trans (b := B.comp (B.comp (R.counit.app b) (R.T.map (j.map f))) (R.T.map (R.counit.app a))) (congrArg (fun x => B.comp x (R.T.map (R.counit.app a))) hn) ?_
    refine Eq.trans (b := B.comp (R.counit.app b) (B.comp (R.T.map (j.map f)) (R.T.map (R.counit.app a)))) (B.comp_assoc _ _ _) ?_
    refine Eq.trans (b := B.comp (R.counit.app b) (R.T.map (B.comp (j.map f) (R.counit.app a)))) (congrArg (fun x => B.comp (R.counit.app b) x) (R.T.map_comp _ _).symm) ?_
    refine Eq.trans (b := B.comp (R.counit.app b) (R.T.map (B.comp (R.counit.app b) (R.T.map (j.map f))))) (congrArg (fun x => B.comp (R.counit.app b) (R.T.map x)) hn) ?_
    refine Eq.trans (b := B.comp (R.counit.app b)
            (B.comp (R.T.map (R.counit.app b)) (R.T.map (R.T.map (j.map f))))) (congrArg (fun x => B.comp (R.counit.app b) x) (R.T.map_comp _ _)) ?_
    exact (B.comp_assoc _ _ _).symm

noncomputable def codEta {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    NatTrans (CatFunctor.id B) R.T :=
  kanLift R (CatFunctor.id B) (etaBeta j)

theorem codEta_spec {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (a : A.Obj) :
    B.comp (R.counit.app a) ((codEta R).app (j.obj a)) = B.id (j.obj a) :=
  kanLift_app R (CatFunctor.id B) (etaBeta j) a

noncomputable def codMu {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    NatTrans (CatFunctor.comp R.T R.T) R.T :=
  kanLift R (CatFunctor.comp R.T R.T) (muBeta R)

theorem codMu_spec {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (a : A.Obj) :
    B.comp (R.counit.app a) ((codMu R).app (j.obj a)) =
      B.comp (R.counit.app a) (R.T.map (R.counit.app a)) :=
  kanLift_app R (CatFunctor.comp R.T R.T) (muBeta R) a

theorem cod_left_unit {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (b : B.Obj) :
    B.comp ((codMu R).app b) ((codEta R).app (R.T.obj b)) = B.id (R.T.obj b) := by
  have key : (NatTrans.vcomp (codMu R) (NatTrans.whiskerRight (codEta R) R.T) :
      NatTrans (CatFunctor.comp (CatFunctor.id B) R.T) R.T) = NatTrans.id R.T := by
    apply kan_uniq R
    intro a
    have hη : B.comp (R.T.map (R.counit.app a)) ((codEta R).app (R.T.obj (j.obj a))) =
        B.comp ((codEta R).app (j.obj a)) (R.counit.app a) :=
      (codEta R).naturality (R.counit.app a)
    show B.comp (R.counit.app a)
        (B.comp ((codMu R).app (j.obj a)) ((codEta R).app (R.T.obj (j.obj a)))) =
      B.comp (R.counit.app a) (B.id (R.T.obj (j.obj a)))
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (j.obj a)))
            ((codEta R).app (R.T.obj (j.obj a)))) ((B.comp_assoc _ _ _).symm) ?_
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
            ((codEta R).app (R.T.obj (j.obj a)))) (congrArg (fun x => B.comp x ((codEta R).app (R.T.obj (j.obj a)))) (codMu_spec R a)) ?_
    refine Eq.trans (b := B.comp (R.counit.app a)
            (B.comp (R.T.map (R.counit.app a)) ((codEta R).app (R.T.obj (j.obj a))))) (B.comp_assoc _ _ _) ?_
    refine Eq.trans (b := B.comp (R.counit.app a) (B.comp ((codEta R).app (j.obj a)) (R.counit.app a))) (congrArg (fun x => B.comp (R.counit.app a) x) hη) ?_
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codEta R).app (j.obj a))) (R.counit.app a)) ((B.comp_assoc _ _ _).symm) ?_
    refine Eq.trans (b := B.comp (B.id (j.obj a)) (R.counit.app a)) (congrArg (fun x => B.comp x (R.counit.app a)) (codEta_spec R a)) ?_
    refine Eq.trans (b := R.counit.app a) (B.id_comp _) ?_
    exact (B.comp_id _).symm
  exact congrArg (fun n => NatTrans.app n b) key

theorem cod_right_unit {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (b : B.Obj) :
    B.comp ((codMu R).app b) (R.T.map ((codEta R).app b)) = B.id (R.T.obj b) := by
  have key : (NatTrans.vcomp (codMu R) (NatTrans.whiskerLeft R.T (codEta R)) :
      NatTrans (CatFunctor.comp R.T (CatFunctor.id B)) R.T) = NatTrans.id R.T := by
    apply kan_uniq R
    intro a
    show B.comp (R.counit.app a)
        (B.comp ((codMu R).app (j.obj a)) (R.T.map ((codEta R).app (j.obj a)))) =
      B.comp (R.counit.app a) (B.id (R.T.obj (j.obj a)))
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (j.obj a)))
            (R.T.map ((codEta R).app (j.obj a)))) ((B.comp_assoc _ _ _).symm) ?_
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
            (R.T.map ((codEta R).app (j.obj a)))) (congrArg (fun x => B.comp x (R.T.map ((codEta R).app (j.obj a)))) (codMu_spec R a)) ?_
    refine Eq.trans (b := B.comp (R.counit.app a)
            (B.comp (R.T.map (R.counit.app a)) (R.T.map ((codEta R).app (j.obj a))))) (B.comp_assoc _ _ _) ?_
    refine Eq.trans (b := B.comp (R.counit.app a)
            (R.T.map (B.comp (R.counit.app a) ((codEta R).app (j.obj a))))) (congrArg (fun x => B.comp (R.counit.app a) x) (R.T.map_comp _ _).symm) ?_
    refine Eq.trans (b := B.comp (R.counit.app a) (R.T.map (B.id (j.obj a)))) (congrArg (fun x => B.comp (R.counit.app a) (R.T.map x)) (codEta_spec R a)) ?_
    exact congrArg (fun x => B.comp (R.counit.app a) x) (R.T.map_id _)
  exact congrArg (fun n => NatTrans.app n b) key

theorem cod_assoc {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (b : B.Obj) :
    B.comp ((codMu R).app b) ((codMu R).app (R.T.obj b)) =
      B.comp ((codMu R).app b) (R.T.map ((codMu R).app b)) := by
  have key : (NatTrans.vcomp (codMu R) (NatTrans.whiskerRight (codMu R) R.T) :
      NatTrans (CatFunctor.comp (CatFunctor.comp R.T R.T) R.T) R.T) =
      NatTrans.vcomp (codMu R) (NatTrans.whiskerLeft R.T (codMu R)) := by
    apply kan_uniq R
    intro a
    have hμ : B.comp (R.T.map (R.counit.app a)) ((codMu R).app (R.T.obj (j.obj a))) =
        B.comp ((codMu R).app (j.obj a)) (R.T.map (R.T.map (R.counit.app a))) :=
      (codMu R).naturality (R.counit.app a)
    have h1 : B.comp (R.counit.app a)
          (B.comp ((codMu R).app (j.obj a)) ((codMu R).app (R.T.obj (j.obj a)))) =
        B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
          (R.T.map (R.T.map (R.counit.app a))) := by
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (j.obj a)))
              ((codMu R).app (R.T.obj (j.obj a)))) ((B.comp_assoc _ _ _).symm) ?_
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
              ((codMu R).app (R.T.obj (j.obj a)))) (congrArg (fun x => B.comp x ((codMu R).app (R.T.obj (j.obj a)))) (codMu_spec R a)) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (R.counit.app a)) ((codMu R).app (R.T.obj (j.obj a))))) (B.comp_assoc _ _ _) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp ((codMu R).app (j.obj a)) (R.T.map (R.T.map (R.counit.app a))))) (congrArg (fun x => B.comp (R.counit.app a) x) hμ) ?_
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (j.obj a)))
              (R.T.map (R.T.map (R.counit.app a)))) ((B.comp_assoc _ _ _).symm) ?_
      exact congrArg (fun x => B.comp x (R.T.map (R.T.map (R.counit.app a)))) (codMu_spec R a)
    have h2 : B.comp (R.counit.app a)
          (B.comp ((codMu R).app (j.obj a)) (R.T.map ((codMu R).app (j.obj a)))) =
        B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
          (R.T.map (R.T.map (R.counit.app a))) := by
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (j.obj a)))
              (R.T.map ((codMu R).app (j.obj a)))) ((B.comp_assoc _ _ _).symm) ?_
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
              (R.T.map ((codMu R).app (j.obj a)))) (congrArg (fun x => B.comp x (R.T.map ((codMu R).app (j.obj a)))) (codMu_spec R a)) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (R.counit.app a)) (R.T.map ((codMu R).app (j.obj a))))) (B.comp_assoc _ _ _) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (R.T.map (B.comp (R.counit.app a) ((codMu R).app (j.obj a))))) (congrArg (fun x => B.comp (R.counit.app a) x) (R.T.map_comp _ _).symm) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (R.T.map (B.comp (R.counit.app a) (R.T.map (R.counit.app a))))) (congrArg (fun x => B.comp (R.counit.app a) (R.T.map x)) (codMu_spec R a)) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (R.counit.app a)) (R.T.map (R.T.map (R.counit.app a))))) (congrArg (fun x => B.comp (R.counit.app a) x) (R.T.map_comp _ _)) ?_
      exact (B.comp_assoc _ _ _).symm
    exact h1.trans h2.symm
  exact congrArg (fun n => NatTrans.app n b) key

noncomputable def codMonad {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    SmallMonad B where
  T := R.T
  eta := codEta R
  mu := codMu R
  left_unit := cod_left_unit R
  right_unit := cod_right_unit R
  assoc := cod_assoc R

noncomputable def codLiftFunctor {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    CatFunctor A (emAlgCat (codMonad R)) where
  obj a := (EMAlgebra.mk (j.obj a) (R.counit.app a) (codEta_spec R a) (codMu_spec R a) :
    EMAlgebra (codMonad R))
  map f := EMAlgHom.mk (j.map f) (R.counit.naturality f)
  map_id a := emHom_ext _ _ (j.map_id a)
  map_comp g f := emHom_ext _ _ (j.map_comp g f)

noncomputable def codLift {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    MonadLift j (codMonad R) where
  lift := codLiftFunctor R
  fac := rfl

def liftBeta {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S)) :
    NatTrans (CatFunctor.comp S.T (CatFunctor.comp (emForget S) lift))
      (CatFunctor.comp (emForget S) lift) where
  app a := (lift.obj a).act
  naturality f := (lift.map f).comm

noncomputable def phiNat {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) : NatTrans S.T R.T :=
  kanLift R S.T (liftBeta S lift)

theorem phi_spec {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) (a : A.Obj) :
    B.comp (R.counit.app a) ((phiNat S lift R).app (lift.obj a).carrier) = (lift.obj a).act :=
  kanLift_app R S.T (liftBeta S lift) a

theorem phi_eta {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) (b : B.Obj) :
    B.comp ((phiNat S lift R).app b) (S.eta.app b) = (codEta R).app b := by
  have key : NatTrans.vcomp (phiNat S lift R) S.eta = codEta R := by
    apply kan_uniq R
    intro a
    show B.comp (R.counit.app a)
        (B.comp ((phiNat S lift R).app (lift.obj a).carrier) (S.eta.app (lift.obj a).carrier)) =
      B.comp (R.counit.app a) ((codEta R).app (lift.obj a).carrier)
    refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((phiNat S lift R).app (lift.obj a).carrier))
            (S.eta.app (lift.obj a).carrier)) ((B.comp_assoc _ _ _).symm) ?_
    refine Eq.trans (b := B.comp (lift.obj a).act (S.eta.app (lift.obj a).carrier)) (congrArg (fun x => B.comp x (S.eta.app (lift.obj a).carrier)) (phi_spec S lift R a)) ?_
    refine Eq.trans (b := B.id (lift.obj a).carrier) ((lift.obj a).unit) ?_
    exact (codEta_spec R a).symm
  exact congrArg (fun n => NatTrans.app n b) key

theorem phi_mu {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) (b : B.Obj) :
    B.comp ((phiNat S lift R).app b) (S.mu.app b) =
      B.comp ((codMu R).app b)
        (B.comp (R.T.map ((phiNat S lift R).app b)) ((phiNat S lift R).app (S.T.obj b))) := by
  have key : NatTrans.vcomp (phiNat S lift R) S.mu =
      NatTrans.vcomp (codMu R)
        (NatTrans.vcomp (NatTrans.whiskerLeft R.T (phiNat S lift R))
          (NatTrans.whiskerRight (phiNat S lift R) S.T)) := by
    apply kan_uniq R
    intro a
    have hφ : B.comp (R.T.map (lift.obj a).act)
          ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)) =
        B.comp ((phiNat S lift R).app (lift.obj a).carrier) (S.T.map (lift.obj a).act) :=
      (phiNat S lift R).naturality (lift.obj a).act
    have h1 : B.comp (R.counit.app a)
          (B.comp ((phiNat S lift R).app (lift.obj a).carrier) (S.mu.app (lift.obj a).carrier)) =
        B.comp (lift.obj a).act (S.T.map (lift.obj a).act) := by
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((phiNat S lift R).app (lift.obj a).carrier))
              (S.mu.app (lift.obj a).carrier)) ((B.comp_assoc _ _ _).symm) ?_
      refine Eq.trans (b := B.comp (lift.obj a).act (S.mu.app (lift.obj a).carrier)) (congrArg (fun x => B.comp x (S.mu.app (lift.obj a).carrier)) (phi_spec S lift R a)) ?_
      exact (lift.obj a).assoc
    have h2 : B.comp (R.counit.app a)
          (B.comp ((codMu R).app (lift.obj a).carrier)
            (B.comp (R.T.map ((phiNat S lift R).app (lift.obj a).carrier))
              ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) =
        B.comp (lift.obj a).act (S.T.map (lift.obj a).act) := by
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((codMu R).app (lift.obj a).carrier))
              (B.comp (R.T.map ((phiNat S lift R).app (lift.obj a).carrier))
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) ((B.comp_assoc _ _ _).symm) ?_
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) (R.T.map (R.counit.app a)))
              (B.comp (R.T.map ((phiNat S lift R).app (lift.obj a).carrier))
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) (congrArg (fun x => B.comp x
              (B.comp (R.T.map ((phiNat S lift R).app (lift.obj a).carrier))
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) (codMu_spec R a)) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (R.counit.app a))
                (B.comp (R.T.map ((phiNat S lift R).app (lift.obj a).carrier))
                  ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier))))) (B.comp_assoc _ _ _) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (B.comp (R.T.map (R.counit.app a))
                  (R.T.map ((phiNat S lift R).app (lift.obj a).carrier)))
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) (congrArg (fun x => B.comp (R.counit.app a) x) (B.comp_assoc _ _ _).symm) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (B.comp (R.counit.app a)
                  ((phiNat S lift R).app (lift.obj a).carrier)))
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) (congrArg (fun x => B.comp (R.counit.app a)
              (B.comp x ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier))))
              (R.T.map_comp _ _).symm) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp (R.T.map (lift.obj a).act)
                ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier)))) (congrArg (fun x => B.comp (R.counit.app a)
              (B.comp (R.T.map x) ((phiNat S lift R).app (S.T.obj (lift.obj a).carrier))))
              (phi_spec S lift R a)) ?_
      refine Eq.trans (b := B.comp (R.counit.app a)
              (B.comp ((phiNat S lift R).app (lift.obj a).carrier) (S.T.map (lift.obj a).act))) (congrArg (fun x => B.comp (R.counit.app a) x) hφ) ?_
      refine Eq.trans (b := B.comp (B.comp (R.counit.app a) ((phiNat S lift R).app (lift.obj a).carrier))
              (S.T.map (lift.obj a).act)) ((B.comp_assoc _ _ _).symm) ?_
      exact congrArg (fun x => B.comp x (S.T.map (lift.obj a).act)) (phi_spec S lift R a)
    exact h1.trans h2.symm
  exact congrArg (fun n => NatTrans.app n b) key

noncomputable def phiMor {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) : MonadMorphism S (codMonad R) where
  toNat := phiNat S lift R
  map_eta := phi_eta S lift R
  map_mu := phi_mu S lift R

theorem phi_obj {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) (a : A.Obj) :
    (CatFunctor.comp (restrictAlg (phiMor S lift R)) (codLift R).lift).obj a = lift.obj a :=
  emAlg_ext _ _ rfl (heq_of_eq (phi_spec S lift R a))

theorem phi_fac {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) :
    CatFunctor.comp (restrictAlg (phiMor S lift R)) (codLift R).lift = lift :=
  functor_ext _ _ (phi_obj S lift R)
    (fun {a b} _ => emHom_heq (phi_obj S lift R a) (phi_obj S lift R b) _ _ HEq.rfl)

theorem phi_unique {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift))
    (φ' : MonadMorphism S (codMonad R))
    (h : CatFunctor.comp (restrictAlg φ') (codLift R).lift = lift) :
    φ' = phiMor S lift R := by
  apply monadMorphism_ext
  show φ'.toNat = phiNat S lift R
  apply kan_uniq R
  intro a
  have h1 : (CatFunctor.comp (restrictAlg φ') (codLift R).lift).obj a = lift.obj a :=
    congrArg (fun G => CatFunctor.obj G a) h
  have h2 : B.comp (R.counit.app a) (φ'.toNat.app (lift.obj a).carrier) = (lift.obj a).act :=
    eq_of_heq (act_heq h1)
  exact h2.trans (phi_spec S lift R a).symm

theorem terminal_aux {A B : SmallCat} (S : SmallMonad B) (lift : CatFunctor A (emAlgCat S))
    (R : CodensityKan (CatFunctor.comp (emForget S) lift)) :
    ∃! (φ : MonadMorphism S (codMonad R)),
      CatFunctor.comp (restrictAlg φ) (codLift R).lift = lift :=
  ExistsUnique.intro (phiMor S lift R) (phi_fac S lift R)
    (fun φ' h => phi_unique S lift R φ' h)

theorem terminal {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) (S : SmallMonad B)
    (L : MonadLift j S) :
    ∃! (φ : MonadMorphism S (codMonad R)),
      CatFunctor.comp (restrictAlg φ) (codLift R).lift = L.lift := by
  obtain ⟨lift, fac⟩ := L
  subst fac
  exact terminal_aux S lift R

theorem part1 : ∀ {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j),
      ∃ (M : SmallMonad B) (K : MonadLift j M) (hT : M.T = R.T),
        (∀ a, B.comp (R.counit.app a)
          (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hT) (M.eta.app (j.obj a))) =
          B.id (j.obj a)) ∧
        (∀ (S : SmallMonad B) (L : MonadLift j S),
          ∃! (φ : MonadMorphism S M),
            CatFunctor.comp (restrictAlg φ) K.lift = L.lift) := by
  intro A B j R
  exact ⟨codMonad R, codLift R, rfl, fun a => codEta_spec R a, fun S L => terminal R S L⟩

end LabA

namespace LabB
open OMA.S_mo_315180

theorem nat_ext {C D : SmallCat} {F G : CatFunctor C D} (α β : NatTrans F G)
    (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α with
  | mk a1 n1 =>
    cases β with
    | mk a2 n2 =>
      have h' : a1 = a2 := funext h
      subst h'
      rfl

theorem typeNat_ext {F G : TypeFunctor} (α β : TypeNat F G)
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α with
  | mk a1 n1 =>
    cases β with
    | mk a2 n2 =>
      have h' : a1 = a2 := funext (fun X => funext (fun x => h X x))
      subst h'
      rfl

theorem core_counit_nat {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B)
    (ε : ∀ a, A.Hom (F.obj (j.obj a)) a)
    (hε : ∀ {a a' : A.Obj} (f : A.Hom a a'),
      A.comp f (ε a) = A.comp (ε a') (F.map (j.map f)))
    {a a' : A.Obj} (f : A.Hom a a') :
    B.comp (j.map f) (j.map (ε a)) = B.comp (j.map (ε a')) (j.map (F.map (j.map f))) :=
  (j.map_comp f (ε a)).symm.trans
    ((congrArg j.map (hε f)).trans (j.map_comp (ε a') (F.map (j.map f))))

theorem core_lift_nat {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B)
    (G : CatFunctor B B)
    (η : ∀ b, B.Hom b (j.obj (F.obj b)))
    (hη : ∀ {b b' : B.Obj} (g : B.Hom b b'),
      B.comp (j.map (F.map g)) (η b) = B.comp (η b') g)
    (β : ∀ a, B.Hom (G.obj (j.obj a)) (j.obj a))
    (hβ : ∀ {a a' : A.Obj} (f : A.Hom a a'),
      B.comp (j.map f) (β a) = B.comp (β a') (G.map (j.map f)))
    {b b' : B.Obj} (g : B.Hom b b') :
    B.comp (j.map (F.map g)) (B.comp (β (F.obj b)) (G.map (η b))) =
      B.comp (B.comp (β (F.obj b')) (G.map (η b'))) (G.map g) := by
  rw [← B.comp_assoc, hβ, B.comp_assoc, ← G.map_comp, hη, G.map_comp, ← B.comp_assoc]

theorem core_lift_prop {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B)
    (G : CatFunctor B B)
    (η : ∀ b, B.Hom b (j.obj (F.obj b)))
    (ε : ∀ a, A.Hom (F.obj (j.obj a)) a)
    (tr : ∀ a, B.comp (j.map (ε a)) (η (j.obj a)) = B.id (j.obj a))
    (β : ∀ a, B.Hom (G.obj (j.obj a)) (j.obj a))
    (hβ : ∀ {a a' : A.Obj} (f : A.Hom a a'),
      B.comp (j.map f) (β a) = B.comp (β a') (G.map (j.map f)))
    (a : A.Obj) :
    B.comp (j.map (ε a)) (B.comp (β (F.obj (j.obj a))) (G.map (η (j.obj a)))) = β a := by
  rw [← B.comp_assoc, hβ, B.comp_assoc, ← G.map_comp, tr, G.map_id, B.comp_id]

theorem core_uniq {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B)
    (G : CatFunctor B B)
    (η : ∀ b, B.Hom b (j.obj (F.obj b)))
    (ε : ∀ a, A.Hom (F.obj (j.obj a)) a)
    (tl : ∀ b, A.comp (ε (F.obj b)) (F.map (η b)) = A.id (F.obj b))
    (α : ∀ b, B.Hom (G.obj b) (j.obj (F.obj b)))
    (hα : ∀ {b b' : B.Obj} (g : B.Hom b b'),
      B.comp (j.map (F.map g)) (α b) = B.comp (α b') (G.map g))
    (β : ∀ a, B.Hom (G.obj (j.obj a)) (j.obj a))
    (hαβ : ∀ a, B.comp (j.map (ε a)) (α (j.obj a)) = β a)
    (b : B.Obj) :
    α b = B.comp (β (F.obj b)) (G.map (η b)) := by
  rw [← hαβ, B.comp_assoc, ← hα, ← B.comp_assoc, ← j.map_comp, tl, j.map_id, B.id_comp]

theorem core_mu {A B : SmallCat} (F : CatFunctor B A) (j : CatFunctor A B)
    (η : ∀ b, B.Hom b (j.obj (F.obj b)))
    (ε : ∀ a, A.Hom (F.obj (j.obj a)) a)
    (tl : ∀ b, A.comp (ε (F.obj b)) (F.map (η b)) = A.id (F.obj b))
    (b : B.Obj) :
    B.comp (B.comp (j.map (ε (F.obj b))) (j.map (F.map (j.map (ε (F.obj b))))))
        (j.map (F.map (j.map (F.map (η b))))) = j.map (ε (F.obj b)) := by
  rw [B.comp_assoc, ← j.map_comp, ← F.map_comp, ← j.map_comp (ε (F.obj b)) (F.map (η b)),
    tl, j.map_id, F.map_id, j.map_id, B.comp_id]

def adjCounit {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) :
    NatTrans (CatFunctor.comp (CatFunctor.comp j F) j) j where
  app := fun a => j.map (adj.counit.app a)
  naturality := fun {_ _} f =>
    core_counit_nat F j adj.counit.app (fun g => adj.counit.naturality g) f

def adjLift {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) (G : CatFunctor B B)
    (β : NatTrans (CatFunctor.comp G j) j) : NatTrans G (CatFunctor.comp j F) where
  app := fun b => B.comp (β.app (F.obj b)) (G.map (adj.unit.app b))
  naturality := fun {_ _} g =>
    core_lift_nat F j G adj.unit.app (fun h => adj.unit.naturality h) β.app
      (fun f => β.naturality f) g

def adjKan {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) : CodensityKan j where
  T := CatFunctor.comp j F
  counit := adjCounit adj
  univ := fun G β =>
    ExistsUnique.intro (adjLift adj G β)
      (nat_ext _ _ (fun a =>
        core_lift_prop F j G adj.unit.app adj.counit.app adj.triangle_right β.app
          (fun f => β.naturality f) a))
      (fun α' hα' => nat_ext _ _ (fun b =>
        core_uniq F j G adj.unit.app adj.counit.app adj.triangle_left α'.app
          (fun g => α'.naturality g) β.app
          (fun a => congrArg (fun t => NatTrans.app t a) hα') b))

theorem part2_monad {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) (M : SmallMonad B) (hMT : M.T = CatFunctor.comp j F)
    (h1 : ∀ a, B.comp (j.map (adj.counit.app a))
      (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hMT) (M.eta.app (j.obj a))) =
      B.id (j.obj a))
    (h2 : ∀ a, B.comp (j.map (adj.counit.app a))
      (castHom (congrArg (fun G => G.obj (G.obj (j.obj a))) hMT)
        (congrArg (fun G => G.obj (j.obj a)) hMT) (M.mu.app (j.obj a))) =
      B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a))))) :
    M = adjMonad adj := by
  cases M with
  | mk T eta mu lu ru as =>
    dsimp only at hMT h1 h2
    subst hMT
    have h1' : ∀ a, B.comp (j.map (adj.counit.app a)) (eta.app (j.obj a)) =
        B.id (j.obj a) := h1
    have h2' : ∀ a, B.comp (j.map (adj.counit.app a)) (mu.app (j.obj a)) =
        B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a)))) := h2
    have he : eta = adj.unit := nat_ext _ _ (fun b =>
      (core_uniq F j (CatFunctor.id B) adj.unit.app adj.counit.app adj.triangle_left
        eta.app (fun g => eta.naturality g) (fun a => B.id (j.obj a)) h1' b).trans
        (B.id_comp _))
    have hm : mu = (adjMonad adj).mu := nat_ext _ _ (fun b =>
      (core_uniq F j (CatFunctor.comp (CatFunctor.comp j F) (CatFunctor.comp j F))
        adj.unit.app adj.counit.app adj.triangle_left
        mu.app (fun g => mu.naturality g)
        (fun a => B.comp (j.map (adj.counit.app a))
          (j.map (F.map (j.map (adj.counit.app a))))) h2' b).trans
        (core_mu F j adj.unit.app adj.counit.app adj.triangle_left b))
    subst he
    subst hm
    rfl

theorem part2 {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) :
    ∃ (R : CodensityKan j) (hT : R.T = CatFunctor.comp j F),
      (∀ a, castHom (congrArg (fun G => G.obj (j.obj a)) hT) rfl (R.counit.app a) =
        j.map (adj.counit.app a)) ∧
      (∀ (M : SmallMonad B) (hMT : M.T = CatFunctor.comp j F),
        (∀ a, B.comp (j.map (adj.counit.app a))
          (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hMT) (M.eta.app (j.obj a))) =
          B.id (j.obj a)) →
        (∀ a, B.comp (j.map (adj.counit.app a))
          (castHom (congrArg (fun G => G.obj (G.obj (j.obj a))) hMT)
            (congrArg (fun G => G.obj (j.obj a)) hMT) (M.mu.app (j.obj a))) =
          B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a))))) →
        M = adjMonad adj) :=
  ⟨adjKan adj, rfl, fun _ => rfl, fun M hMT h1 h2 => part2_monad adj M hMT h1 h2⟩

def contEquiv (F : TypeFunctor) :
    TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool) where
  toFun := fun α x => α.app Bool x id
  invFun := fun h =>
    { app := fun _ x k => h (F.map k x)
      naturality := fun f x => funext (fun k => congrArg h (F.map_comp k f x)) }
  left_inv := fun α => typeNat_ext _ _ (fun _ x =>
    funext (fun k => (congrFun (α.naturality k x) id).symm))
  right_inv := fun h => funext (fun x => congrArg h (F.map_id x))

theorem part4 :
    (∀ (F : TypeFunctor),
        Nonempty (TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool))) ∧
      (∃ Φ : (contFunctor Bool).obj Bool, ∀ b : Bool, (fun k => k b) ≠ Φ) := by
  refine ⟨fun F => ⟨contEquiv F⟩, ⟨fun _ => true, fun b h => ?_⟩⟩
  have h' : false = true := congrFun h (fun _ => false)
  exact Bool.noConfusion h'

end LabB

namespace LabC
open OMA.S_mo_315180

/-- Natural transformations with equal components are equal. -/
theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D} (α β : NatTrans F G)
    (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α with | mk a1 n1 =>
  cases β with | mk a2 n2 =>
  have h' : a1 = a2 := funext h
  subst h'
  rfl

/-- Functor extensionality: equal on objects, heterogeneously equal on morphisms. -/
theorem functor_ext {C D : SmallCat} (F G : CatFunctor C D)
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b : C.Obj} (f : C.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk Fo Fm Fi Fc =>
  cases G with | mk Go Gm Gi Gc =>
  have ho : Fo = Go := funext hobj
  subst ho
  have hm : @Fm = @Gm := by
    funext a b f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

/-- In a category with all objects equal and all parallel morphisms equal, any two
morphisms are heterogeneously equal. -/
theorem heq_of_trivial {C : SmallCat}
    (hobj : ∀ a b : C.Obj, a = b)
    (hhom : ∀ (a b : C.Obj) (f g : C.Hom a b), f = g)
    {a b c d : C.Obj} (f : C.Hom a b) (g : C.Hom c d) : HEq f g := by
  have h1 : a = c := hobj a c
  have h2 : b = d := hobj b d
  subst h1
  subst h2
  exact heq_of_eq (hhom _ _ f g)

/-- A category with an object, all objects equal and all parallel morphisms equal is
isomorphic to the terminal category. -/
theorem iso_unit_of_trivial (C : SmallCat) (x0 : C.Obj)
    (hobj : ∀ a b : C.Obj, a = b)
    (hhom : ∀ (a b : C.Obj) (f g : C.Hom a b), f = g) :
    Nonempty (CatIso C unitCat) := by
  refine ⟨⟨⟨fun _ => (), fun _ => (), fun _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ => x0, fun _ => C.id x0, fun _ => rfl, fun _ _ => (C.id_comp _).symm⟩, ?_, ?_⟩⟩
  · apply functor_ext
    · intro a
      exact hobj _ _
    · intro a b f
      exact heq_of_trivial hobj hhom _ _
  · rfl

/-- Parallel morphisms of the walking arrow are equal. -/
theorem arrow_hom_eq {a b : arrowCat.Obj} (f g : arrowCat.Hom a b) : f = g := by
  cases f
  cases g
  rfl

/-- Parallel morphisms of the terminal category are equal. -/
theorem unit_hom_eq {a b : unitCat.Obj} (f g : unitCat.Hom a b) : f = g := rfl

/- The identity monad and part 3. -/

/-- The identity monad on `B`. -/
def idMonad (B : SmallCat) : SmallMonad B where
  T := CatFunctor.id B
  eta := NatTrans.id (CatFunctor.id B)
  mu := ⟨fun b => B.id b, fun f =>
    (B.comp_id f).trans (B.id_comp f).symm⟩
  left_unit _ := B.id_comp _
  right_unit _ := B.id_comp _
  assoc _ := rfl

/-- The functor `b ↦ (b, id_b)` into the algebras of the identity monad. -/
def idAlg (B : SmallCat) : CatFunctor B (emAlgCat (idMonad B)) where
  obj b := (EMAlgebra.mk b (B.id b) (B.id_comp _) rfl : EMAlgebra (idMonad B))
  map f := EMAlgHom.mk f ((B.comp_id f).trans (B.id_comp f).symm)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem idAlg_obj_forget {B : SmallCat} (X : EMAlgebra (idMonad B)) :
    (idAlg B).obj X.carrier = X := by
  cases X with | mk c act u s =>
  have hact : act = B.id c := (B.comp_id act).symm.trans u
  subst hact
  rfl

theorem idAlg_left_inv (B : SmallCat) :
    CatFunctor.comp (idAlg B) (emForget (idMonad B)) =
      CatFunctor.id (emAlgCat (idMonad B)) := by
  apply functor_ext
  · intro X
    exact idAlg_obj_forget X
  · intro X Y f
    cases X with | mk c1 a1 u1 s1 =>
    cases Y with | mk c2 a2 u2 s2 =>
    have h1 : a1 = B.id c1 := (B.comp_id a1).symm.trans u1
    have h2 : a2 = B.id c2 := (B.comp_id a2).symm.trans u2
    subst h1
    subst h2
    cases f with | mk h hc =>
    exact HEq.rfl

theorem part3 : (∀ {A B : SmallCat} {j : CatFunctor A B},
      IsDense j →
      ∃ (R : CodensityKan j) (M : SmallMonad B),
        R.T = CatFunctor.id B ∧ M.T = CatFunctor.id B ∧
        Nonempty (CatIso (emAlgCat M) B)) := by
  intro A B j h
  exact ⟨⟨CatFunctor.id B, NatTrans.id j, h⟩, idMonad B, rfl, rfl,
    ⟨⟨emForget (idMonad B), idAlg B, idAlg_left_inv B, rfl⟩⟩⟩

/- Part 6: the collapse functor. -/

theorem algU_obj (X Y : EMAlgebra (idMonad unitCat)) : X = Y := by
  cases X
  cases Y
  rfl

theorem algU_hom (X Y : EMAlgebra (idMonad unitCat)) (f g : EMAlgHom X Y) : f = g := by
  cases f
  cases g
  rfl

theorem part6 : (IsDense collapseFunctor ∧
      ∃ (M : SmallMonad unitCat),
        M.T = CatFunctor.id unitCat ∧
        Nonempty (CatIso (emAlgCat M) unitCat) ∧
        IsEmpty (CatIso (emAlgCat M) arrowCat)) := by
  refine ⟨?_, idMonad unitCat, rfl, ?_, ?_⟩
  · intro F β
    refine ⟨⟨fun _ => (), fun _ => rfl⟩, ?_, ?_⟩
    · exact natTrans_ext _ _ (fun _ => rfl)
    · intro α' _
      exact natTrans_ext _ _ (fun _ => rfl)
  · exact iso_unit_of_trivial (emAlgCat (idMonad unitCat))
      (EMAlgebra.mk () () rfl rfl : EMAlgebra (idMonad unitCat)) algU_obj algU_hom
  · refine ⟨fun e => ?_⟩
    have h1 : e.invFun.obj false = e.invFun.obj true := algU_obj _ _
    have h2 : (CatFunctor.comp e.toFun e.invFun).obj false =
        (CatFunctor.comp e.toFun e.invFun).obj true := congrArg e.toFun.obj h1
    rw [e.right_inv] at h2
    exact absurd (show false = true from h2) (by decide)

/- Part 5: the inclusion of the terminal category at `true`. -/

/-- The constant endofunctor of the walking arrow at `true`. -/
def constTrue : CatFunctor arrowCat arrowCat where
  obj _ := true
  map _ := PLift.up (Or.inr rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant functor at `true` is the right Kan extension of the inclusion along itself. -/
def constTrueKan : CodensityKan trueInclFunctor where
  T := constTrue
  counit := ⟨fun _ => PLift.up (Or.inr rfl), fun _ => rfl⟩
  univ := by
    intro F β
    refine ⟨⟨fun _ => PLift.up (Or.inr rfl), fun _ => arrow_hom_eq _ _⟩, ?_, ?_⟩
    · exact natTrans_ext _ _ (fun _ => arrow_hom_eq _ _)
    · intro α' _
      exact natTrans_ext _ _ (fun _ => arrow_hom_eq _ _)

/-- The monad structure on the constant functor at `true`. -/
def constTrueMonad : SmallMonad arrowCat where
  T := constTrue
  eta := ⟨fun _ => PLift.up (Or.inr rfl), fun _ => arrow_hom_eq _ _⟩
  mu := ⟨fun _ => PLift.up (Or.inr rfl), fun _ => arrow_hom_eq _ _⟩
  left_unit _ := arrow_hom_eq _ _
  right_unit _ := arrow_hom_eq _ _
  assoc _ := arrow_hom_eq _ _

theorem algT_carrier (X : EMAlgebra constTrueMonad) : X.carrier = true := by
  cases X with | mk c a u s =>
  cases a with | up h =>
  cases h with
  | inl h => exact absurd (show true = false from h) (by decide)
  | inr h => exact h

theorem algT_obj (X Y : EMAlgebra constTrueMonad) : X = Y := by
  have hX := algT_carrier X
  have hY := algT_carrier Y
  cases X with | mk c1 a1 u1 s1 =>
  cases Y with | mk c2 a2 u2 s2 =>
  have h1 : c1 = true := hX
  have h2 : c2 = true := hY
  subst h1
  subst h2
  have h3 : a1 = a2 := arrow_hom_eq a1 a2
  subst h3
  rfl

theorem algT_hom (X Y : EMAlgebra constTrueMonad) (f g : EMAlgHom X Y) : f = g := by
  cases f with | mk h1 c1 =>
  cases g with | mk h2 c2 =>
  have h3 : h1 = h2 := arrow_hom_eq h1 h2
  subst h3
  rfl

theorem part5 : (∃ (R : CodensityKan trueInclFunctor) (M : SmallMonad arrowCat),
      M.T = R.T ∧ M.T ≠ CatFunctor.id arrowCat ∧
      Nonempty (CatIso (emAlgCat M) unitCat)) := by
  refine ⟨constTrueKan, constTrueMonad, rfl, ?_, ?_⟩
  · intro h
    have h2 := congrArg (fun G => G.obj false) h
    exact absurd (show true = false from h2) (by decide)
  · exact iso_unit_of_trivial (emAlgCat constTrueMonad)
      (EMAlgebra.mk true (PLift.up (Or.inr rfl)) (arrow_hom_eq _ _) (arrow_hom_eq _ _) :
        EMAlgebra constTrueMonad) algT_obj algT_hom

end LabC

namespace LabA

/-- The six parts: the canonical codensity monad with its terminal property, the adjunction rule,
the density rule, the continuation functor on the booleans, and the two witnesses. -/
theorem result : type_of% @OMA.S_mo_315180.main :=
  ⟨@LabA.part1, @LabB.part2, @LabC.part3, LabB.part4, LabC.part5, LabC.part6⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_315180.main := LabA.result
