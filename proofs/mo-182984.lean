import OMAStatements.S_mo_182984

namespace OMA.P_mo_182984

open OMA.S_mo_182984

/-! ## Section A.1: Groupoid & Functor Helpers -/

theorem grpd_inv_id (A : Grpd) (x : A.Obj) : A.inv (A.id x) = A.id x := by
  rw [← A.comp_id (A.inv (A.id x)), A.inv_comp]

theorem grpd_inv_inv (A : Grpd) {x y : A.Obj} (f : A.Hom x y) : A.inv (A.inv f) = f := by
  calc A.inv (A.inv f)
      = A.comp (A.inv (A.inv f)) (A.id x) := (A.comp_id _).symm
    _ = A.comp (A.inv (A.inv f)) (A.comp (A.inv f) f) := by rw [A.inv_comp]
    _ = A.comp (A.comp (A.inv (A.inv f)) (A.inv f)) f := A.comp_assoc _ _ _
    _ = A.comp (A.id y) f := by rw [A.inv_comp]
    _ = f := A.id_comp _

theorem grpd_inv_comp (A : Grpd) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    A.inv (A.comp g f) = A.comp (A.inv f) (A.inv g) := by
  calc A.inv (A.comp g f)
      = A.comp (A.inv (A.comp g f)) (A.id z) := (A.comp_id _).symm
    _ = A.comp (A.inv (A.comp g f)) (A.comp g (A.inv g)) := by rw [A.comp_inv]
    _ = A.comp (A.inv (A.comp g f)) (A.comp (A.comp g (A.id y)) (A.inv g)) := by rw [A.comp_id]
    _ = A.comp (A.inv (A.comp g f)) (A.comp (A.comp g (A.comp f (A.inv f))) (A.inv g)) := by rw [A.comp_inv]
    _ = A.comp (A.inv (A.comp g f)) (A.comp (A.comp (A.comp g f) (A.inv f)) (A.inv g)) := by
          congr 1; congr 1; exact A.comp_assoc _ _ _
    _ = A.comp (A.comp (A.inv (A.comp g f)) (A.comp (A.comp g f) (A.inv f))) (A.inv g) := A.comp_assoc _ _ _
    _ = A.comp (A.comp (A.comp (A.inv (A.comp g f)) (A.comp g f)) (A.inv f)) (A.inv g) := by
          congr 1; exact A.comp_assoc _ _ _
    _ = A.comp (A.comp (A.id x) (A.inv f)) (A.inv g) := by rw [A.inv_comp]
    _ = A.comp (A.inv f) (A.inv g) := by rw [A.id_comp]

theorem grpd_comp_left_cancel (A : Grpd) {x y z : A.Obj} (g : A.Hom y z) {f1 f2 : A.Hom x y}
    (h : A.comp g f1 = A.comp g f2) : f1 = f2 := by
  calc f1 = A.comp (A.id y) f1 := (A.id_comp _).symm
    _ = A.comp (A.comp (A.inv g) g) f1 := by rw [A.inv_comp]
    _ = A.comp (A.inv g) (A.comp g f1) := (A.comp_assoc _ _ _).symm
    _ = A.comp (A.inv g) (A.comp g f2) := by rw [h]
    _ = A.comp (A.comp (A.inv g) g) f2 := A.comp_assoc _ _ _
    _ = A.comp (A.id y) f2 := by rw [A.inv_comp]
    _ = f2 := A.id_comp _

theorem grpd_comp_right_cancel (A : Grpd) {x y z : A.Obj} {g1 g2 : A.Hom y z} (f : A.Hom x y)
    (h : A.comp g1 f = A.comp g2 f) : g1 = g2 := by
  calc g1 = A.comp g1 (A.id y) := (A.comp_id _).symm
    _ = A.comp g1 (A.comp f (A.inv f)) := by rw [A.comp_inv]
    _ = A.comp (A.comp g1 f) (A.inv f) := A.comp_assoc _ _ _
    _ = A.comp (A.comp g2 f) (A.inv f) := by rw [h]
    _ = A.comp g2 (A.comp f (A.inv f)) := (A.comp_assoc _ _ _).symm
    _ = A.comp g2 (A.id y) := by rw [A.comp_inv]
    _ = g2 := A.comp_id _

theorem grpd_eqToHom_refl (A : Grpd) (x : A.Obj) : Grpd.eqToHom (rfl : x = x) = A.id x := rfl

theorem grpd_eqToHom_self (A : Grpd) {x : A.Obj} (h : x = x) : Grpd.eqToHom h = A.id x := rfl

theorem grpd_eqToHom_comp_right (A : Grpd) {a b c d : A.Obj} (h2 : c = d) (h1 : b = c) (f : A.Hom a b) :
    A.comp (Grpd.eqToHom h2) (A.comp (Grpd.eqToHom h1) f) = A.comp (Grpd.eqToHom (h1.trans h2)) f := by
  cases h1; cases h2; rw [grpd_eqToHom_refl, A.id_comp, A.id_comp]

theorem grpd_eqToHom_trans (A : Grpd) {a b c : A.Obj} (h2 : b = c) (h1 : a = b) :
    A.comp (Grpd.eqToHom h2) (Grpd.eqToHom h1) = Grpd.eqToHom (h1.trans h2) := by
  cases h1; cases h2; exact A.id_comp _

theorem grpd_eqToHom_inv (A : Grpd) {a b : A.Obj} (h : a = b) :
    A.inv (Grpd.eqToHom h) = Grpd.eqToHom h.symm := by
  cases h; exact grpd_inv_id A _

theorem functor_onHom_inv {A B : Grpd} (F : GrpdFunctor A B) {x y : A.Obj} (f : A.Hom x y) :
    F.onHom (A.inv f) = B.inv (F.onHom f) := by
  apply grpd_comp_right_cancel B (F.onHom f)
  rw [← F.onComp, A.inv_comp, F.onId, B.inv_comp]

theorem functor_onHom_eqToHom {A B : Grpd} (F : GrpdFunctor A B) {x y : A.Obj} (h : x = y) :
    F.onHom (Grpd.eqToHom h) = Grpd.eqToHom (congrArg F.onObj h) := by
  cases h; exact F.onId _

/-! ## Section A.2: Groupoid Equivalences (2-of-3, Natural Iso, IsoComma) -/

theorem equiv_id (A : Grpd) : IsGrpdEquiv (GrpdFunctor.id A) :=
  ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩, fun y => ⟨y, ⟨A.id y⟩⟩⟩

theorem equiv_comp {A B C : Grpd} {G : GrpdFunctor B C} {F : GrpdFunctor A B}
    (hG : IsGrpdEquiv G) (hF : IsGrpdEquiv F) : IsGrpdEquiv (G.comp F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f1 f2 h
    exact hF.1 _ _ (hG.1 _ _ h)
  · intro x y g
    rcases hG.2.1 g with ⟨g', hg'⟩
    rcases hF.2.1 g' with ⟨f, hf⟩
    exact ⟨f, by dsimp only [GrpdFunctor.comp]; rw [hf, hg']⟩
  · intro z
    rcases hG.2.2 z with ⟨y, ⟨β⟩⟩
    rcases hF.2.2 y with ⟨x, ⟨α⟩⟩
    exact ⟨x, ⟨C.comp β (G.onHom α)⟩⟩

theorem equiv_of_comp_left {A B C : Grpd} {G : GrpdFunctor B C} {F : GrpdFunctor A B}
    (hF : IsGrpdEquiv F) (hGF : IsGrpdEquiv (G.comp F)) : IsGrpdEquiv G := by
  refine ⟨?_, ?_, ?_⟩
  · intro b1 b2 g1 g2 hg
    rcases hF.2.2 b1 with ⟨a1, ⟨p1⟩⟩
    rcases hF.2.2 b2 with ⟨a2, ⟨p2⟩⟩
    rcases hF.2.1 (B.comp (B.inv p2) (B.comp g1 p1)) with ⟨f1, hf1⟩
    rcases hF.2.1 (B.comp (B.inv p2) (B.comp g2 p1)) with ⟨f2, hf2⟩
    have hGF_eq : (G.comp F).onHom f1 = (G.comp F).onHom f2 := by
      dsimp only [GrpdFunctor.comp]
      rw [hf1, hf2, G.onComp, G.onComp, G.onComp, G.onComp, hg]
    have hf_eq : f1 = f2 := hGF.1 _ _ hGF_eq
    have h1 : B.comp (B.inv p2) (B.comp g1 p1) = B.comp (B.inv p2) (B.comp g2 p1) := by
      rw [← hf1, ← hf2, hf_eq]
    exact grpd_comp_right_cancel B p1 (grpd_comp_left_cancel B (B.inv p2) h1)
  · intro b1 b2 k
    rcases hF.2.2 b1 with ⟨a1, ⟨p1⟩⟩
    rcases hF.2.2 b2 with ⟨a2, ⟨p2⟩⟩
    let k' : C.Hom ((G.comp F).onObj a1) ((G.comp F).onObj a2) :=
      C.comp (G.onHom (B.inv p2)) (C.comp k (G.onHom p1))
    rcases hGF.2.1 k' with ⟨f, hf⟩
    refine ⟨B.comp p2 (B.comp (F.onHom f) (B.inv p1)), ?_⟩
    rw [G.onComp, G.onComp]
    change C.comp (G.onHom p2) (C.comp ((G.comp F).onHom f) (G.onHom (B.inv p1))) = k
    rw [hf]
    dsimp only [k']
    rw [functor_onHom_inv G, functor_onHom_inv G]
    calc C.comp (G.onHom p2) (C.comp (C.comp (C.inv (G.onHom p2)) (C.comp k (G.onHom p1))) (C.inv (G.onHom p1)))
        = C.comp (C.comp (G.onHom p2) (C.comp (C.inv (G.onHom p2)) (C.comp k (G.onHom p1)))) (C.inv (G.onHom p1)) :=
            C.comp_assoc _ _ _
      _ = C.comp (C.comp (C.comp (G.onHom p2) (C.inv (G.onHom p2))) (C.comp k (G.onHom p1))) (C.inv (G.onHom p1)) := by
            congr 1; exact C.comp_assoc _ _ _
      _ = C.comp (C.comp k (G.onHom p1)) (C.inv (G.onHom p1)) := by rw [C.comp_inv, C.id_comp]
      _ = C.comp k (C.comp (G.onHom p1) (C.inv (G.onHom p1))) := (C.comp_assoc _ _ _).symm
      _ = k := by rw [C.comp_inv, C.comp_id]
  · intro c
    rcases hGF.2.2 c with ⟨a, ⟨γ⟩⟩
    exact ⟨F.onObj a, ⟨γ⟩⟩

theorem equiv_of_comp_right {A B C : Grpd} {G : GrpdFunctor B C} {F : GrpdFunctor A B}
    (hG : IsGrpdEquiv G) (hGF : IsGrpdEquiv (G.comp F)) : IsGrpdEquiv F := by
  refine ⟨?_, ?_, ?_⟩
  · intro a1 a2 f1 f2 hf
    apply hGF.1
    dsimp only [GrpdFunctor.comp]
    rw [hf]
  · intro a1 a2 g
    rcases hGF.2.1 (G.onHom g) with ⟨f, hf⟩
    exact ⟨f, hG.1 _ _ hf⟩
  · intro b
    rcases hGF.2.2 (G.onObj b) with ⟨a, ⟨γ⟩⟩
    rcases hG.2.1 γ with ⟨β, _⟩
    exact ⟨a, ⟨β⟩⟩

/-- Natural isomorphism between two groupoid functors. -/
structure GrpdNatIso {A B : Grpd} (F G : GrpdFunctor A B) where
  hom : ∀ x : A.Obj, B.Hom (F.onObj x) (G.onObj x)
  natural : ∀ {x y : A.Obj} (f : A.Hom x y),
    B.comp (hom y) (F.onHom f) = B.comp (G.onHom f) (hom x)

theorem equiv_of_natIso {A B : Grpd} {F G : GrpdFunctor A B}
    (η : GrpdNatIso F G) (hF : IsGrpdEquiv F) : IsGrpdEquiv G := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f1 f2 h
    apply hF.1
    apply grpd_comp_left_cancel B (η.hom y)
    rw [η.natural, η.natural, h]
  · intro x y g
    let g' : B.Hom (F.onObj x) (F.onObj y) := B.comp (B.inv (η.hom y)) (B.comp g (η.hom x))
    rcases hF.2.1 g' with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    apply grpd_comp_right_cancel B (η.hom x)
    rw [← η.natural, hf]
    dsimp only [g']
    rw [B.comp_assoc, B.comp_inv, B.id_comp]
  · intro b
    rcases hF.2.2 b with ⟨a, ⟨α⟩⟩
    exact ⟨a, ⟨B.comp α (B.inv (η.hom a))⟩⟩

def GrpdNatIso.symm {A B : Grpd} {F G : GrpdFunctor A B} (η : GrpdNatIso F G) :
    GrpdNatIso G F where
  hom := fun x => B.inv (η.hom x)
  natural := fun {x y} f => by
    apply grpd_comp_left_cancel B (η.hom y)
    rw [B.comp_assoc, B.comp_inv, B.id_comp]
    apply grpd_comp_right_cancel B (η.hom x)
    rw [← B.comp_assoc, ← B.comp_assoc, B.inv_comp, B.comp_id]
    exact (η.natural f).symm

theorem equiv_iff_of_natIso {A B : Grpd} {F G : GrpdFunctor A B}
    (η : GrpdNatIso F G) : IsGrpdEquiv F ↔ IsGrpdEquiv G :=
  ⟨equiv_of_natIso η, equiv_of_natIso η.symm⟩

/-- Induced functor between iso-comma groupoids from a strictly commuting square of functors. -/
def isoCommaMap {A B C A' B' C' : Grpd}
    {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {u' : GrpdFunctor A' C'} {v' : GrpdFunctor B' C'}
    (fA : GrpdFunctor A A') (fB : GrpdFunctor B B') (fC : GrpdFunctor C C')
    (hu : GrpdFunctor.comp u' fA = GrpdFunctor.comp fC u)
    (hv : GrpdFunctor.comp v' fB = GrpdFunctor.comp fC v) :
    GrpdFunctor (isoComma u v) (isoComma u' v') where
  onObj := fun p =>
    { a := fA.onObj p.a
      b := fB.onObj p.b
      γ := C'.comp (Grpd.eqToHom (show fC.onObj (v.onObj p.b) = v'.onObj (fB.onObj p.b) from
            (congrFun (congrArg GrpdFunctor.onObj hv) p.b).symm))
          (C'.comp (fC.onHom p.γ)
            (Grpd.eqToHom (show u'.onObj (fA.onObj p.a) = fC.onObj (u.onObj p.a) from
              congrFun (congrArg GrpdFunctor.onObj hu) p.a))) }
  onHom := fun {p q} f =>
    { α := fA.onHom f.α
      β := fB.onHom f.β
      comm := by
        have hnatU : C'.comp (Grpd.eqToHom (show u'.onObj (fA.onObj q.a) = fC.onObj (u.onObj q.a) from
              congrFun (congrArg GrpdFunctor.onObj hu) q.a))
            (u'.onHom (fA.onHom f.α)) =
            C'.comp (fC.onHom (u.onHom f.α))
              (Grpd.eqToHom (show u'.onObj (fA.onObj p.a) = fC.onObj (u.onObj p.a) from
                congrFun (congrArg GrpdFunctor.onObj hu) p.a)) := by
          change C'.comp (Grpd.eqToHom (show (u'.comp fA).onObj q.a = (fC.comp u).onObj q.a from
                congrFun (congrArg GrpdFunctor.onObj hu) q.a)) ((u'.comp fA).onHom f.α) =
              C'.comp ((fC.comp u).onHom f.α)
                (Grpd.eqToHom (show (u'.comp fA).onObj p.a = (fC.comp u).onObj p.a from
                  congrFun (congrArg GrpdFunctor.onObj hu) p.a))
          generalize u'.comp fA = G1 at hu ⊢
          generalize fC.comp u = G2 at hu ⊢
          cases hu
          simp [Grpd.eqToHom, C'.id_comp, C'.comp_id]
        have hnatV : C'.comp (v'.onHom (fB.onHom f.β))
            (Grpd.eqToHom (show fC.onObj (v.onObj p.b) = v'.onObj (fB.onObj p.b) from
              (congrFun (congrArg GrpdFunctor.onObj hv) p.b).symm)) =
            C'.comp (Grpd.eqToHom (show fC.onObj (v.onObj q.b) = v'.onObj (fB.onObj q.b) from
              (congrFun (congrArg GrpdFunctor.onObj hv) q.b).symm))
              (fC.onHom (v.onHom f.β)) := by
          change C'.comp ((v'.comp fB).onHom f.β)
            (Grpd.eqToHom (show (fC.comp v).onObj p.b = (v'.comp fB).onObj p.b from
              (congrFun (congrArg GrpdFunctor.onObj hv) p.b).symm)) =
            C'.comp (Grpd.eqToHom (show (fC.comp v).onObj q.b = (v'.comp fB).onObj q.b from
              (congrFun (congrArg GrpdFunctor.onObj hv) q.b).symm))
              ((fC.comp v).onHom f.β)
          generalize v'.comp fB = G1 at hv ⊢
          generalize fC.comp v = G2 at hv ⊢
          cases hv
          simp [Grpd.eqToHom, C'.id_comp, C'.comp_id]
        have hcommC : C'.comp (fC.onHom (v.onHom f.β)) (fC.onHom p.γ) =
            C'.comp (fC.onHom q.γ) (fC.onHom (u.onHom f.α)) := by
          rw [← fC.onComp, ← fC.onComp, f.comm]
        dsimp only
        calc C'.comp (v'.onHom (fB.onHom f.β))
              (C'.comp (Grpd.eqToHom _) (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _)))
            = C'.comp (C'.comp (v'.onHom (fB.onHom f.β)) (Grpd.eqToHom _))
                (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _)) := C'.comp_assoc _ _ _
          _ = C'.comp (C'.comp (Grpd.eqToHom _) (fC.onHom (v.onHom f.β)))
                (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _)) := by rw [hnatV]
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (fC.onHom (v.onHom f.β)) (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _))) :=
                (C'.comp_assoc _ _ _).symm
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (C'.comp (fC.onHom (v.onHom f.β)) (fC.onHom p.γ)) (Grpd.eqToHom _)) := by
                congr 1; exact C'.comp_assoc _ _ _
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (C'.comp (fC.onHom q.γ) (fC.onHom (u.onHom f.α))) (Grpd.eqToHom _)) := by
                rw [hcommC]
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (fC.onHom q.γ) (C'.comp (fC.onHom (u.onHom f.α)) (Grpd.eqToHom _))) := by
                congr 1; exact (C'.comp_assoc _ _ _).symm
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (fC.onHom q.γ) (C'.comp (Grpd.eqToHom _) (u'.onHom (fA.onHom f.α)))) := by
                rw [← hnatU]
          _ = C'.comp (Grpd.eqToHom _)
                (C'.comp (C'.comp (fC.onHom q.γ) (Grpd.eqToHom _)) (u'.onHom (fA.onHom f.α))) := by
                congr 1; exact C'.comp_assoc _ _ _
          _ = C'.comp (C'.comp (Grpd.eqToHom _) (C'.comp (fC.onHom q.γ) (Grpd.eqToHom _)))
                (u'.onHom (fA.onHom f.α)) := C'.comp_assoc _ _ _ }
  onId := fun p => by congr 1; exact fA.onId p.a; exact fB.onId p.b
  onComp := fun g f => by congr 1; exact fA.onComp g.α f.α; exact fB.onComp g.β f.β

theorem isoCommaMap_isGrpdEquiv {A B C A' B' C' : Grpd}
    {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {u' : GrpdFunctor A' C'} {v' : GrpdFunctor B' C'}
    (fA : GrpdFunctor A A') (fB : GrpdFunctor B B') (fC : GrpdFunctor C C')
    (hu : GrpdFunctor.comp u' fA = GrpdFunctor.comp fC u)
    (hv : GrpdFunctor.comp v' fB = GrpdFunctor.comp fC v)
    (hA : IsGrpdEquiv fA) (hB : IsGrpdEquiv fB) (hC : IsGrpdEquiv fC) :
    IsGrpdEquiv (isoCommaMap fA fB fC hu hv) := by
  have hnatU : ∀ {a1 a2 : A.Obj} (α : A.Hom a1 a2),
      C'.comp (Grpd.eqToHom (show u'.onObj (fA.onObj a2) = fC.onObj (u.onObj a2) from
            congrFun (congrArg GrpdFunctor.onObj hu) a2))
          (u'.onHom (fA.onHom α)) =
      C'.comp (fC.onHom (u.onHom α))
        (Grpd.eqToHom (show u'.onObj (fA.onObj a1) = fC.onObj (u.onObj a1) from
          congrFun (congrArg GrpdFunctor.onObj hu) a1)) := by
    intro a1 a2 α
    change C'.comp (Grpd.eqToHom (show (u'.comp fA).onObj a2 = (fC.comp u).onObj a2 from
          congrFun (congrArg GrpdFunctor.onObj hu) a2)) ((u'.comp fA).onHom α) =
        C'.comp ((fC.comp u).onHom α)
          (Grpd.eqToHom (show (u'.comp fA).onObj a1 = (fC.comp u).onObj a1 from
            congrFun (congrArg GrpdFunctor.onObj hu) a1))
    generalize u'.comp fA = G1 at hu ⊢
    generalize fC.comp u = G2 at hu ⊢
    cases hu
    simp [Grpd.eqToHom, C'.id_comp, C'.comp_id]
  have hnatV : ∀ {b1 b2 : B.Obj} (β : B.Hom b1 b2),
      C'.comp (v'.onHom (fB.onHom β))
          (Grpd.eqToHom (show fC.onObj (v.onObj b1) = v'.onObj (fB.onObj b1) from
            (congrFun (congrArg GrpdFunctor.onObj hv) b1).symm)) =
      C'.comp (Grpd.eqToHom (show fC.onObj (v.onObj b2) = v'.onObj (fB.onObj b2) from
            (congrFun (congrArg GrpdFunctor.onObj hv) b2).symm))
        (fC.onHom (v.onHom β)) := by
    intro b1 b2 β
    change C'.comp ((v'.comp fB).onHom β)
        (Grpd.eqToHom (show (fC.comp v).onObj b1 = (v'.comp fB).onObj b1 from
          (congrFun (congrArg GrpdFunctor.onObj hv) b1).symm)) =
      C'.comp (Grpd.eqToHom (show (fC.comp v).onObj b2 = (v'.comp fB).onObj b2 from
          (congrFun (congrArg GrpdFunctor.onObj hv) b2).symm))
        ((fC.comp v).onHom β)
    generalize v'.comp fB = G1 at hv ⊢
    generalize fC.comp v = G2 at hv ⊢
    cases hv
    simp [Grpd.eqToHom, C'.id_comp, C'.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · intro p q f1 f2 h
    have hα : fA.onHom f1.α = fA.onHom f2.α := congrArg IsoCommaHom.α h
    have hβ : fB.onHom f1.β = fB.onHom f2.β := congrArg IsoCommaHom.β h
    cases f1; cases f2; congr 1
    · exact hA.1 _ _ hα
    · exact hB.1 _ _ hβ
  · intro p q g
    rcases hA.2.1 g.α with ⟨α, hα⟩
    rcases hB.2.1 g.β with ⟨β, hβ⟩
    have hcomm : C.comp (v.onHom β) p.γ = C.comp q.γ (u.onHom α) := by
      apply hC.1
      rw [fC.onComp, fC.onComp]
      have hg := g.comm
      dsimp only [isoCommaMap] at hg
      rw [← hα, ← hβ] at hg
      have hL : C'.comp (Grpd.eqToHom (show fC.onObj (v.onObj q.b) = v'.onObj (fB.onObj q.b) from
            (congrFun (congrArg GrpdFunctor.onObj hv) q.b).symm))
          (C'.comp (C'.comp (fC.onHom (v.onHom β)) (fC.onHom p.γ))
            (Grpd.eqToHom (show u'.onObj (fA.onObj p.a) = fC.onObj (u.onObj p.a) from
              congrFun (congrArg GrpdFunctor.onObj hu) p.a))) =
          C'.comp (Grpd.eqToHom (show fC.onObj (v.onObj q.b) = v'.onObj (fB.onObj q.b) from
            (congrFun (congrArg GrpdFunctor.onObj hv) q.b).symm))
          (C'.comp (C'.comp (fC.onHom q.γ) (fC.onHom (u.onHom α)))
            (Grpd.eqToHom (show u'.onObj (fA.onObj p.a) = fC.onObj (u.onObj p.a) from
              congrFun (congrArg GrpdFunctor.onObj hu) p.a))) := by
        calc _ = C'.comp (C'.comp (Grpd.eqToHom _) (fC.onHom (v.onHom β)))
                  (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _)) := by
                  rw [← C'.comp_assoc, C'.comp_assoc (Grpd.eqToHom _)]
          _ = C'.comp (C'.comp (v'.onHom (fB.onHom β)) (Grpd.eqToHom _))
                  (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _)) := by rw [← hnatV β]
          _ = C'.comp (v'.onHom (fB.onHom β))
                  (C'.comp (Grpd.eqToHom _) (C'.comp (fC.onHom p.γ) (Grpd.eqToHom _))) :=
                  (C'.comp_assoc _ _ _).symm
          _ = C'.comp (C'.comp (Grpd.eqToHom _) (C'.comp (fC.onHom q.γ) (Grpd.eqToHom _)))
                  (u'.onHom (fA.onHom α)) := hg
          _ = C'.comp (Grpd.eqToHom _)
                  (C'.comp (C'.comp (fC.onHom q.γ) (Grpd.eqToHom _)) (u'.onHom (fA.onHom α))) :=
                  (C'.comp_assoc _ _ _).symm
          _ = C'.comp (Grpd.eqToHom _)
                  (C'.comp (fC.onHom q.γ) (C'.comp (Grpd.eqToHom _) (u'.onHom (fA.onHom α)))) := by
                  congr 1; exact (C'.comp_assoc _ _ _).symm
          _ = C'.comp (Grpd.eqToHom _)
                  (C'.comp (fC.onHom q.γ) (C'.comp (fC.onHom (u.onHom α)) (Grpd.eqToHom _))) := by
                  rw [hnatU α]
          _ = C'.comp (Grpd.eqToHom _)
                  (C'.comp (C'.comp (fC.onHom q.γ) (fC.onHom (u.onHom α))) (Grpd.eqToHom _)) := by
                  congr 1; exact C'.comp_assoc _ _ _
      exact grpd_comp_right_cancel C' _ (grpd_comp_left_cancel C' _ hL)
    refine ⟨{ α := α, β := β, comm := hcomm }, ?_⟩
    cases g; dsimp only [isoCommaMap]; congr 1
  · intro q
    rcases hA.2.2 q.a with ⟨a, ⟨pA⟩⟩
    rcases hB.2.2 q.b with ⟨b, ⟨pB⟩⟩
    let eU : C'.Hom (u'.onObj (fA.onObj a)) (fC.onObj (u.onObj a)) :=
      Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hu) a)
    let eV : C'.Hom (fC.onObj (v.onObj b)) (v'.onObj (fB.onObj b)) :=
      Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hv) b).symm
    let γ' : C'.Hom (fC.onObj (u.onObj a)) (fC.onObj (v.onObj b)) :=
      C'.comp (C'.inv eV)
        (C'.comp (C'.inv (v'.onHom pB))
          (C'.comp q.γ
            (C'.comp (u'.onHom pA) (C'.inv eU))))
    rcases hC.2.1 γ' with ⟨γ, hγ⟩
    refine ⟨{ a := a, b := b, γ := γ }, ⟨{ α := pA, β := pB, comm := ?_ }⟩⟩
    dsimp only [isoCommaMap]
    change C'.comp (v'.onHom pB) (C'.comp eV (C'.comp (fC.onHom γ) eU)) =
      C'.comp q.γ (u'.onHom pA)
    rw [hγ]
    dsimp only [γ']
    calc C'.comp (v'.onHom pB)
          (C'.comp eV
            (C'.comp
              (C'.comp (C'.inv eV)
                (C'.comp (C'.inv (v'.onHom pB))
                  (C'.comp q.γ (C'.comp (u'.onHom pA) (C'.inv eU))))) eU))
        = C'.comp (v'.onHom pB)
            (C'.comp (C'.comp eV (C'.inv eV))
              (C'.comp (C'.comp (C'.inv (v'.onHom pB))
                (C'.comp q.γ (C'.comp (u'.onHom pA) (C'.inv eU)))) eU)) := by
              congr 1
              rw [← C'.comp_assoc (C'.inv eV), C'.comp_assoc eV]
      _ = C'.comp (v'.onHom pB)
            (C'.comp (C'.comp (C'.inv (v'.onHom pB))
              (C'.comp q.γ (C'.comp (u'.onHom pA) (C'.inv eU)))) eU) := by
              rw [C'.comp_inv, C'.id_comp]
      _ = C'.comp (C'.comp (C'.comp (v'.onHom pB) (C'.inv (v'.onHom pB)))
              (C'.comp q.γ (C'.comp (u'.onHom pA) (C'.inv eU)))) eU := by
              rw [C'.comp_assoc, C'.comp_assoc]
      _ = C'.comp (C'.comp q.γ (C'.comp (u'.onHom pA) (C'.inv eU))) eU := by
              rw [C'.comp_inv, C'.id_comp]
      _ = C'.comp q.γ (C'.comp (u'.onHom pA) (C'.comp (C'.inv eU) eU)) := by
              rw [← C'.comp_assoc, ← C'.comp_assoc]
      _ = C'.comp q.γ (u'.onHom pA) := by
              rw [C'.inv_comp, C'.comp_id]

/-! ## Section A.3: Simplicial Identity Helpers, HomFiberRel & H1CompRel Congruence -/

theorem simp_d20_obj (X : SimpGrpd) (σ : (X.obj 2).Obj) :
    X.d0.onObj (X.d2_2.onObj σ) = X.d1.onObj (X.d0_2.onObj σ) := by
  have h : GrpdFunctor.comp X.d0 X.d2_2 = GrpdFunctor.comp X.d1 X.d0_2 := by
    rw [SimpGrpd.d0, SimpGrpd.d2_2, SimpGrpd.d1, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]; rfl
  exact congrFun (congrArg GrpdFunctor.onObj h) σ

theorem simp_d21_obj (X : SimpGrpd) (σ : (X.obj 2).Obj) :
    X.d1.onObj (X.d2_2.onObj σ) = X.d1.onObj (X.d1_2.onObj σ) := by
  have h : GrpdFunctor.comp X.d1 X.d2_2 = GrpdFunctor.comp X.d1 X.d1_2 := by
    rw [SimpGrpd.d1, SimpGrpd.d2_2, SimpGrpd.d1_2, ← X.map_comp, ← X.map_comp]; rfl
  exact congrFun (congrArg GrpdFunctor.onObj h) σ

theorem simp_d01_obj (X : SimpGrpd) (σ : (X.obj 2).Obj) :
    X.d0.onObj (X.d1_2.onObj σ) = X.d0.onObj (X.d0_2.onObj σ) := by
  have h : GrpdFunctor.comp X.d0 X.d1_2 = GrpdFunctor.comp X.d0 X.d0_2 := by
    rw [SimpGrpd.d0, SimpGrpd.d1_2, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]; rfl
  exact congrFun (congrArg GrpdFunctor.onObj h) σ

theorem simp_d1_s0 (X : SimpGrpd) : GrpdFunctor.comp X.d1 X.s0 = GrpdFunctor.id (X.obj 0) := by
  rw [SimpGrpd.d1, SimpGrpd.s0, ← X.map_comp]
  have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ1_1 = MonoFin.id 0 := by
    dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
    exact Fin.ext (by simp [MonoFin.constZero])
  rw [hm, X.map_id]

theorem simp_d0_s0 (X : SimpGrpd) : GrpdFunctor.comp X.d0 X.s0 = GrpdFunctor.id (X.obj 0) := by
  rw [SimpGrpd.d0, SimpGrpd.s0, ← X.map_comp]
  have hm : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ0_1 = MonoFin.id 0 := by
    dsimp only [MonoFin.comp, MonoFin.id]; congr 1; funext i
    exact Fin.ext (by simp [MonoFin.constZero])
  rw [hm, X.map_id]

theorem simp_d1_s0_obj (X : SimpGrpd) (x : (X.obj 0).Obj) : X.d1.onObj (X.s0.onObj x) = x :=
  congrFun (congrArg GrpdFunctor.onObj (simp_d1_s0 X)) x

theorem simp_d0_s0_obj (X : SimpGrpd) (x : (X.obj 0).Obj) : X.d0.onObj (X.s0.onObj x) = x :=
  congrFun (congrArg GrpdFunctor.onObj (simp_d0_s0 X)) x

theorem simp_d1_s0_nat (X : SimpGrpd) {x y : (X.obj 0).Obj} (φ : (X.obj 0).Hom x y) :
    (X.obj 0).comp (Grpd.eqToHom (simp_d1_s0_obj X y)) (X.d1.onHom (X.s0.onHom φ)) =
    (X.obj 0).comp φ (Grpd.eqToHom (simp_d1_s0_obj X x)) := by
  have h := simp_d1_s0 X
  change (X.obj 0).comp (Grpd.eqToHom (show (X.d1.comp X.s0).onObj y = (GrpdFunctor.id (X.obj 0)).onObj y from
        congrFun (congrArg GrpdFunctor.onObj h) y)) ((X.d1.comp X.s0).onHom φ) =
      (X.obj 0).comp ((GrpdFunctor.id (X.obj 0)).onHom φ)
        (Grpd.eqToHom (show (X.d1.comp X.s0).onObj x = (GrpdFunctor.id (X.obj 0)).onObj x from
          congrFun (congrArg GrpdFunctor.onObj h) x))
  generalize X.d1.comp X.s0 = G1 at h ⊢
  cases h
  simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id]

theorem simp_d0_s0_nat (X : SimpGrpd) {x y : (X.obj 0).Obj} (φ : (X.obj 0).Hom x y) :
    (X.obj 0).comp (Grpd.eqToHom (simp_d0_s0_obj X y)) (X.d0.onHom (X.s0.onHom φ)) =
    (X.obj 0).comp φ (Grpd.eqToHom (simp_d0_s0_obj X x)) := by
  have h := simp_d0_s0 X
  change (X.obj 0).comp (Grpd.eqToHom (show (X.d0.comp X.s0).onObj y = (GrpdFunctor.id (X.obj 0)).onObj y from
        congrFun (congrArg GrpdFunctor.onObj h) y)) ((X.d0.comp X.s0).onHom φ) =
      (X.obj 0).comp ((GrpdFunctor.id (X.obj 0)).onHom φ)
        (Grpd.eqToHom (show (X.d0.comp X.s0).onObj x = (GrpdFunctor.id (X.obj 0)).onObj x from
          congrFun (congrArg GrpdFunctor.onObj h) x))
  generalize X.d0.comp X.s0 = G1 at h ⊢
  cases h
  simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id]

theorem simp_d20_nat (X : SimpGrpd) {σ1 σ2 : (X.obj 2).Obj} (τ : (X.obj 2).Hom σ1 σ2) :
    (X.obj 0).comp (X.d1.onHom (X.d0_2.onHom τ)) (Grpd.eqToHom (simp_d20_obj X σ1)) =
    (X.obj 0).comp (Grpd.eqToHom (simp_d20_obj X σ2)) (X.d0.onHom (X.d2_2.onHom τ)) := by
  have h : GrpdFunctor.comp X.d0 X.d2_2 = GrpdFunctor.comp X.d1 X.d0_2 := by
    rw [SimpGrpd.d0, SimpGrpd.d2_2, SimpGrpd.d1, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]; rfl
  change (X.obj 0).comp ((X.d1.comp X.d0_2).onHom τ)
      (Grpd.eqToHom (show (X.d0.comp X.d2_2).onObj σ1 = (X.d1.comp X.d0_2).onObj σ1 from
        congrFun (congrArg GrpdFunctor.onObj h) σ1)) =
    (X.obj 0).comp (Grpd.eqToHom (show (X.d0.comp X.d2_2).onObj σ2 = (X.d1.comp X.d0_2).onObj σ2 from
        congrFun (congrArg GrpdFunctor.onObj h) σ2))
      ((X.d0.comp X.d2_2).onHom τ)
  generalize X.d0.comp X.d2_2 = G1 at h ⊢
  generalize X.d1.comp X.d0_2 = G2 at h ⊢
  cases h
  simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id]

theorem simp_d21_nat (X : SimpGrpd) {σ1 σ2 : (X.obj 2).Obj} (τ : (X.obj 2).Hom σ1 σ2) :
    (X.obj 0).comp (Grpd.eqToHom (simp_d21_obj X σ2)) (X.d1.onHom (X.d2_2.onHom τ)) =
    (X.obj 0).comp (X.d1.onHom (X.d1_2.onHom τ)) (Grpd.eqToHom (simp_d21_obj X σ1)) := by
  have h : GrpdFunctor.comp X.d1 X.d2_2 = GrpdFunctor.comp X.d1 X.d1_2 := by
    rw [SimpGrpd.d1, SimpGrpd.d2_2, SimpGrpd.d1_2, ← X.map_comp, ← X.map_comp]; rfl
  change (X.obj 0).comp (Grpd.eqToHom (show (X.d1.comp X.d2_2).onObj σ2 = (X.d1.comp X.d1_2).onObj σ2 from
        congrFun (congrArg GrpdFunctor.onObj h) σ2)) ((X.d1.comp X.d2_2).onHom τ) =
    (X.obj 0).comp ((X.d1.comp X.d1_2).onHom τ)
      (Grpd.eqToHom (show (X.d1.comp X.d2_2).onObj σ1 = (X.d1.comp X.d1_2).onObj σ1 from
        congrFun (congrArg GrpdFunctor.onObj h) σ1))
  generalize X.d1.comp X.d2_2 = G1 at h ⊢
  generalize X.d1.comp X.d1_2 = G2 at h ⊢
  cases h
  simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id]

theorem simp_d01_nat (X : SimpGrpd) {σ1 σ2 : (X.obj 2).Obj} (τ : (X.obj 2).Hom σ1 σ2) :
    (X.obj 0).comp (Grpd.eqToHom (simp_d01_obj X σ2)) (X.d0.onHom (X.d1_2.onHom τ)) =
    (X.obj 0).comp (X.d0.onHom (X.d0_2.onHom τ)) (Grpd.eqToHom (simp_d01_obj X σ1)) := by
  have h : GrpdFunctor.comp X.d0 X.d1_2 = GrpdFunctor.comp X.d0 X.d0_2 := by
    rw [SimpGrpd.d0, SimpGrpd.d1_2, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]; rfl
  change (X.obj 0).comp (Grpd.eqToHom (show (X.d0.comp X.d1_2).onObj σ2 = (X.d0.comp X.d0_2).onObj σ2 from
        congrFun (congrArg GrpdFunctor.onObj h) σ2)) ((X.d0.comp X.d1_2).onHom τ) =
    (X.obj 0).comp ((X.d0.comp X.d0_2).onHom τ)
      (Grpd.eqToHom (show (X.d0.comp X.d1_2).onObj σ1 = (X.d0.comp X.d0_2).onObj σ1 from
        congrFun (congrArg GrpdFunctor.onObj h) σ1))
  generalize X.d0.comp X.d1_2 = G1 at h ⊢
  generalize X.d0.comp X.d0_2 = G2 at h ⊢
  cases h
  simp [Grpd.eqToHom, (X.obj 0).id_comp, (X.obj 0).comp_id]

theorem homFiberRel_refl {X : SimpGrpd} {x y : (X.obj 0).Obj} (f : HomFiberObj X x y) :
    HomFiberRel X f f :=
  ⟨(X.obj 1).id f.f, by rw [X.d1.onId, (X.obj 0).id_comp], by rw [X.d0.onId, (X.obj 0).comp_id]⟩

theorem homFiberRel_symm {X : SimpGrpd} {x y : (X.obj 0).Obj} {f g : HomFiberObj X x y}
    (h : HomFiberRel X f g) : HomFiberRel X g f := by
  rcases h with ⟨φ, h1, h0⟩
  refine ⟨(X.obj 1).inv φ, ?_, ?_⟩
  · rw [functor_onHom_inv X.d1]
    apply grpd_comp_left_cancel (X.obj 0) (X.d1.onHom φ)
    rw [(X.obj 0).comp_assoc, (X.obj 0).comp_inv, (X.obj 0).id_comp, h1]
  · rw [functor_onHom_inv X.d0]
    apply grpd_comp_right_cancel (X.obj 0) (X.d0.onHom φ)
    rw [← (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).comp_id, ← h0]

theorem homFiberRel_trans {X : SimpGrpd} {x y : (X.obj 0).Obj} {f g h : HomFiberObj X x y}
    (h1 : HomFiberRel X f g) (h2 : HomFiberRel X g h) : HomFiberRel X f h := by
  rcases h1 with ⟨φ1, h1s, h1t⟩
  rcases h2 with ⟨φ2, h2s, h2t⟩
  refine ⟨(X.obj 1).comp φ2 φ1, ?_, ?_⟩
  · rw [X.d1.onComp, ← (X.obj 0).comp_assoc, h1s, h2s]
  · rw [X.d0.onComp, (X.obj 0).comp_assoc, h2t, h1t]

theorem h1CompRel_respects_rel {X : SimpGrpd} {x y z : (X.obj 0).Obj}
    {g g' : HomFiberObj X y z} {f f' : HomFiberObj X x y} {h h' : HomFiberObj X x z}
    (hg : HomFiberRel X g g') (hf : HomFiberRel X f f') (hh : HomFiberRel X h h')
    (hc : H1CompRel X g f h) : H1CompRel X g' f' h' := by
  rcases hg with ⟨φg, hgs, hgt⟩
  rcases hf with ⟨φf, hfs, hft⟩
  rcases hh with ⟨φh, hhs, hht⟩
  rcases hc with ⟨σ, α, β, γ, px, py, pz, e1, e2, e3, e4, e5, e6⟩
  refine ⟨σ, (X.obj 1).comp φf α, (X.obj 1).comp φg β, (X.obj 1).comp φh γ, px, py, pz,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [X.d1.onComp, ← (X.obj 0).comp_assoc, e1, hfs]
  · rw [X.d0.onComp, (X.obj 0).comp_assoc, hft, e2]
  · rw [X.d1.onComp, ← (X.obj 0).comp_assoc, e3, hgs]
  · rw [X.d0.onComp, (X.obj 0).comp_assoc, hgt, e4]
  · rw [X.d1.onComp, ← (X.obj 0).comp_assoc, e5, hhs]
  · rw [X.d0.onComp, (X.obj 0).comp_assoc, hht, e6]

/-! ## Section A.4: Part 4 — Homotopy Category `h_1 X` Well-Definedness -/

/-- Totality of composition in `h_1 X` for any Segal space `X`. -/
theorem h1_comp_total {X : SimpGrpd} (hX : IsSegal X)
    {x y z : (X.obj 0).Obj} (g : HomFiberObj X y z) (f : HomFiberObj X x y) :
    ∃ h : HomFiberObj X x z, H1CompRel X g f h := by
  let tgt : (segalTarget X 2).Obj :=
    { a := f.f, b := g.f, γ := (X.obj 0).comp g.src f.tgt }
  rcases (hX 2).2.2 tgt with ⟨σ, ⟨iso⟩⟩
  let α : (X.obj 1).Hom (X.d2_2.onObj σ) f.f := iso.α
  let β : (X.obj 1).Hom (X.d0_2.onObj σ) g.f := iso.β
  have hcomm : (X.obj 0).comp (X.d1.onHom β) (Grpd.eqToHom (simp_d20_obj X σ)) =
      (X.obj 0).comp ((X.obj 0).comp g.src f.tgt) (X.d0.onHom α) := iso.comm
  let px : (X.obj 0).Hom x (X.d1.onObj (X.d2_2.onObj σ)) :=
    (X.obj 0).comp ((X.obj 0).inv (X.d1.onHom α)) f.src
  let py : (X.obj 0).Hom (X.d0.onObj (X.d2_2.onObj σ)) y :=
    (X.obj 0).comp f.tgt (X.d0.onHom α)
  let pz : (X.obj 0).Hom (X.d0.onObj (X.d0_2.onObj σ)) z :=
    (X.obj 0).comp g.tgt (X.d0.onHom β)
  let h : HomFiberObj X x z :=
    { f := X.d1_2.onObj σ
      src := (X.obj 0).comp (Grpd.eqToHom (simp_d21_obj X σ)) px
      tgt := (X.obj 0).comp pz (Grpd.eqToHom (simp_d01_obj X σ)) }
  refine ⟨h, σ, α, β, (X.obj 1).id (X.d1_2.onObj σ), px, py, pz, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · dsimp only [px]
    rw [(X.obj 0).comp_assoc, (X.obj 0).comp_inv, (X.obj 0).id_comp]
  · dsimp only [py]
    rw [(X.obj 0).comp_assoc]
    apply grpd_comp_right_cancel (X.obj 0) ((X.obj 0).comp f.tgt (X.d0.onHom α))
    rw [← (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).comp_id]
    calc (X.obj 0).comp (X.d1.onHom β) (Grpd.eqToHom (simp_d20_obj X σ))
        = (X.obj 0).comp ((X.obj 0).comp g.src f.tgt) (X.d0.onHom α) := hcomm
      _ = (X.obj 0).comp g.src ((X.obj 0).comp f.tgt (X.d0.onHom α)) := ((X.obj 0).comp_assoc _ _ _).symm
  · dsimp only [h]; rw [X.d1.onId, (X.obj 0).id_comp]
  · dsimp only [h]; rw [X.d0.onId, (X.obj 0).comp_id]

/-- Functionality of composition in `h_1 X` (up to `HomFiberRel`) for any Segal space `X`. -/
theorem h1_comp_func_rel {X : SimpGrpd} (hX : IsSegal X)
    {x y z : (X.obj 0).Obj}
    {g g' : HomFiberObj X y z} {f f' : HomFiberObj X x y} {h h' : HomFiberObj X x z}
    (hg : HomFiberRel X g g') (hf : HomFiberRel X f f')
    (hc : H1CompRel X g f h) (hc' : H1CompRel X g' f' h') :
    HomFiberRel X h h' := by
  have hc1 : H1CompRel X g' f' h :=
    h1CompRel_respects_rel hg hf (homFiberRel_refl h) hc
  rcases hc1 with ⟨σ, α, β, γ, px, py, pz, e1, e2, e3, e4, e5, e6⟩
  rcases hc' with ⟨σ', α', β', γ', px', py', pz', e1', e2', e3', e4', e5', e6'⟩
  let uα : (X.obj 1).Hom (X.d2_2.onObj σ) (X.d2_2.onObj σ') :=
    (X.obj 1).comp ((X.obj 1).inv α') α
  let uβ : (X.obj 1).Hom (X.d0_2.onObj σ) (X.d0_2.onObj σ') :=
    (X.obj 1).comp ((X.obj 1).inv β') β
  have hu_comm : (X.obj 0).comp (X.d1.onHom uβ) (Grpd.eqToHom (simp_d20_obj X σ)) =
      (X.obj 0).comp (Grpd.eqToHom (simp_d20_obj X σ')) (X.d0.onHom uα) := by
    have hpy : (X.obj 0).comp py' (X.d0.onHom uα) = py := by
      dsimp only [uα]
      rw [X.d0.onComp, functor_onHom_inv X.d0, (X.obj 0).comp_assoc, ← e2',
        ← (X.obj 0).comp_assoc f'.tgt, (X.obj 0).comp_inv, (X.obj 0).comp_id, e2]
    have hβeq : (X.obj 0).comp (X.d1.onHom β)
        ((X.obj 0).comp (Grpd.eqToHom (simp_d20_obj X σ)) ((X.obj 0).inv py)) =
        (X.obj 0).comp (X.d1.onHom β')
          ((X.obj 0).comp (Grpd.eqToHom (simp_d20_obj X σ')) ((X.obj 0).inv py')) := e3.trans e3'.symm
    dsimp only [uβ]
    rw [X.d1.onComp, functor_onHom_inv X.d1]
    apply grpd_comp_left_cancel (X.obj 0) (X.d1.onHom β')
    rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, (X.obj 0).comp_inv, (X.obj 0).id_comp]
    apply grpd_comp_right_cancel (X.obj 0) ((X.obj 0).inv py)
    rw [← (X.obj 0).comp_assoc, hβeq]
    rw [← (X.obj 0).comp_assoc (X.d1.onHom β'), ← (X.obj 0).comp_assoc (Grpd.eqToHom _)]
    apply congrArg ((X.obj 0).comp (X.d1.onHom β'))
    apply congrArg ((X.obj 0).comp (Grpd.eqToHom (simp_d20_obj X σ')))
    apply grpd_comp_right_cancel (X.obj 0) py
    rw [← (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).comp_id]
    rw [← hpy, (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).id_comp]
  let iso2 : (segalTarget X 2).Hom ((segalMap X 2).onObj σ) ((segalMap X 2).onObj σ') :=
    { α := uα, β := uβ, comm := hu_comm }
  rcases (hX 2).2.1 iso2 with ⟨τ, hτ⟩
  have hτ2 : X.d2_2.onHom τ = uα := congrArg IsoCommaHom.α hτ
  have hτ0 : X.d0_2.onHom τ = uβ := congrArg IsoCommaHom.β hτ
  have hpx : (X.obj 0).comp (X.d1.onHom (X.d2_2.onHom τ)) px = px' := by
    rw [hτ2]; dsimp only [uα]
    rw [X.d1.onComp, functor_onHom_inv X.d1, ← (X.obj 0).comp_assoc, e1, ← e1',
      (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).id_comp]
  have hpz : (X.obj 0).comp pz' (X.d0.onHom (X.d0_2.onHom τ)) = pz := by
    rw [hτ0]; dsimp only [uβ]
    rw [X.d0.onComp, functor_onHom_inv X.d0, (X.obj 0).comp_assoc, ← e4',
      ← (X.obj 0).comp_assoc g'.tgt, (X.obj 0).comp_inv, (X.obj 0).comp_id, e4]
  refine ⟨(X.obj 1).comp γ' ((X.obj 1).comp (X.d1_2.onHom τ) ((X.obj 1).inv γ)), ?_, ?_⟩
  · rw [X.d1.onComp, X.d1.onComp, functor_onHom_inv X.d1]
    rw [← (X.obj 0).comp_assoc, ← (X.obj 0).comp_assoc, ← e5]
    rw [(X.obj 0).comp_assoc ((X.obj 0).inv (X.d1.onHom γ)), (X.obj 0).inv_comp, (X.obj 0).id_comp]
    rw [(X.obj 0).comp_assoc (X.d1.onHom (X.d1_2.onHom τ)), ← simp_d21_nat X τ]
    rw [← (X.obj 0).comp_assoc, hpx, e5']
  · rw [X.d0.onComp, X.d0.onComp, functor_onHom_inv X.d0]
    rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, e6']
    rw [← (X.obj 0).comp_assoc pz', simp_d01_nat X τ, (X.obj 0).comp_assoc pz', hpz]
    rw [← e6, ← (X.obj 0).comp_assoc, (X.obj 0).comp_inv, (X.obj 0).comp_id]

theorem monoFin_ext {m n : Nat} {a b : MonoFin m n} (h : ∀ i, a.fn i = b.fn i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

/-- Degeneracy `s_1 : [2] → [1]` mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ 1`. -/
def monoS1_1 : MonoFin 2 1 where
  fn := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val = 0
    · simp [hi]
    · have hj : j.val ≠ 0 := by omega
      simp [hi, hj]

/-- Degeneracy `s_0 : [2] → [1]` mapping `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`. -/
def monoS0_1 : MonoFin 2 1 where
  fn := fun i => if i.val = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  mono := fun {i j} hij => by
    by_cases hj : j.val = 2
    · simp [hj]; by_cases hi : i.val = 2 <;> simp [hi]
    · have hi : i.val ≠ 2 := by omega
      simp [hi, hj]

/-- Left and right unit laws in `h_1 X` (holds for any simplicial groupoid `X`). -/
theorem h1_comp_units (X : SimpGrpd) {x y : (X.obj 0).Obj} (f : HomFiberObj X x y) :
    H1CompRel X (idFiber X y) f f ∧ H1CompRel X f (idFiber X x) f := by
  constructor
  · -- Left unit: σ = s1_1(f)
    let σ := (X.map monoS1_1).onObj f.f
    have hd2 : GrpdFunctor.comp X.d2_2 (X.map monoS1_1) = GrpdFunctor.id (X.obj 1) := by
      rw [SimpGrpd.d2_2, ← X.map_comp]
      have hm : MonoFin.comp monoS1_1 MonoFin.δ2_2 = MonoFin.id 1 := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm, X.map_id]
    have hd1 : GrpdFunctor.comp X.d1_2 (X.map monoS1_1) = GrpdFunctor.id (X.obj 1) := by
      rw [SimpGrpd.d1_2, ← X.map_comp]
      have hm : MonoFin.comp monoS1_1 MonoFin.δ1_2 = MonoFin.id 1 := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm, X.map_id]
    have hd0 : GrpdFunctor.comp X.d0_2 (X.map monoS1_1) = GrpdFunctor.comp X.s0 X.d0 := by
      rw [SimpGrpd.d0_2, SimpGrpd.s0, SimpGrpd.d0, ← X.map_comp, ← X.map_comp]
      have hm : MonoFin.comp monoS1_1 MonoFin.δ0_2 = MonoFin.comp MonoFin.δ0_1 (MonoFin.constZero 1) := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm]
    have hα_obj : X.d2_2.onObj σ = f.f := congrFun (congrArg GrpdFunctor.onObj hd2) f.f
    have hγ_obj : X.d1_2.onObj σ = f.f := congrFun (congrArg GrpdFunctor.onObj hd1) f.f
    have hβ_obj : X.d0_2.onObj σ = X.s0.onObj (X.d0.onObj f.f) := congrFun (congrArg GrpdFunctor.onObj hd0) f.f
    let α : (X.obj 1).Hom (X.d2_2.onObj σ) f.f := Grpd.eqToHom hα_obj
    let β : (X.obj 1).Hom (X.d0_2.onObj σ) (X.s0.onObj y) :=
      (X.obj 1).comp (X.s0.onHom f.tgt) (Grpd.eqToHom hβ_obj)
    let γ : (X.obj 1).Hom (X.d1_2.onObj σ) f.f := Grpd.eqToHom hγ_obj
    let px : (X.obj 0).Hom x (X.d1.onObj (X.d2_2.onObj σ)) :=
      (X.obj 0).comp (Grpd.eqToHom (congrArg X.d1.onObj hα_obj).symm) f.src
    let py : (X.obj 0).Hom (X.d0.onObj (X.d2_2.onObj σ)) y :=
      (X.obj 0).comp f.tgt (Grpd.eqToHom (congrArg X.d0.onObj hα_obj))
    let pz : (X.obj 0).Hom (X.d0.onObj (X.d0_2.onObj σ)) y :=
      (X.obj 0).comp f.tgt
        (Grpd.eqToHom ((congrArg X.d0.onObj hβ_obj).trans (simp_d0_s0_obj X (X.d0.onObj f.f))))
    refine ⟨σ, α, β, γ, px, py, pz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [α, px]
      rw [functor_onHom_eqToHom, (X.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).id_comp]
    · dsimp only [α, py]
      rw [functor_onHom_eqToHom]
    · dsimp only [β, py, idFiber]
      rw [X.d1.onComp, functor_onHom_eqToHom, grpd_inv_comp, grpd_eqToHom_inv]
      rw [← (X.obj 0).comp_assoc, (X.obj 0).comp_assoc (Grpd.eqToHom _),
        grpd_eqToHom_trans]
      apply grpd_comp_left_cancel (X.obj 0) (Grpd.eqToHom (simp_d1_s0_obj X y))
      rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, simp_d1_s0_nat X f.tgt]
      simp only [← (X.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_comp_right,
        grpd_eqToHom_self, (X.obj 0).id_comp, (X.obj 0).comp_inv]
    · dsimp only [β, pz, idFiber]
      rw [X.d0.onComp, functor_onHom_eqToHom, (X.obj 0).comp_assoc, simp_d0_s0_nat X f.tgt]
      rw [← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
    · dsimp only [γ, px]
      rw [functor_onHom_eqToHom, (X.obj 0).comp_assoc, (X.obj 0).comp_assoc, grpd_eqToHom_trans,
        grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).id_comp]
    · dsimp only [γ, pz]
      rw [functor_onHom_eqToHom, ← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
  · -- Right unit: σ = s0_1(f)
    let σ := (X.map monoS0_1).onObj f.f
    have hd2 : GrpdFunctor.comp X.d2_2 (X.map monoS0_1) = GrpdFunctor.comp X.s0 X.d1 := by
      rw [SimpGrpd.d2_2, SimpGrpd.s0, SimpGrpd.d1, ← X.map_comp, ← X.map_comp]
      have hm : MonoFin.comp monoS0_1 MonoFin.δ2_2 = MonoFin.comp MonoFin.δ1_1 (MonoFin.constZero 1) := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm]
    have hd1 : GrpdFunctor.comp X.d1_2 (X.map monoS0_1) = GrpdFunctor.id (X.obj 1) := by
      rw [SimpGrpd.d1_2, ← X.map_comp]
      have hm : MonoFin.comp monoS0_1 MonoFin.δ1_2 = MonoFin.id 1 := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm, X.map_id]
    have hd0 : GrpdFunctor.comp X.d0_2 (X.map monoS0_1) = GrpdFunctor.id (X.obj 1) := by
      rw [SimpGrpd.d0_2, ← X.map_comp]
      have hm : MonoFin.comp monoS0_1 MonoFin.δ0_2 = MonoFin.id 1 := by
        apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [hm, X.map_id]
    have hα_obj : X.d2_2.onObj σ = X.s0.onObj (X.d1.onObj f.f) := congrFun (congrArg GrpdFunctor.onObj hd2) f.f
    have hγ_obj : X.d1_2.onObj σ = f.f := congrFun (congrArg GrpdFunctor.onObj hd1) f.f
    have hβ_obj : X.d0_2.onObj σ = f.f := congrFun (congrArg GrpdFunctor.onObj hd0) f.f
    let α : (X.obj 1).Hom (X.d2_2.onObj σ) (X.s0.onObj x) :=
      (X.obj 1).comp (X.s0.onHom ((X.obj 0).inv f.src)) (Grpd.eqToHom hα_obj)
    let β : (X.obj 1).Hom (X.d0_2.onObj σ) f.f := Grpd.eqToHom hβ_obj
    let γ : (X.obj 1).Hom (X.d1_2.onObj σ) f.f := Grpd.eqToHom hγ_obj
    let px : (X.obj 0).Hom x (X.d1.onObj (X.d2_2.onObj σ)) :=
      (X.obj 0).comp
        (Grpd.eqToHom ((congrArg X.d1.onObj hα_obj).trans (simp_d1_s0_obj X (X.d1.onObj f.f))).symm)
        f.src
    let py : (X.obj 0).Hom (X.d0.onObj (X.d2_2.onObj σ)) x :=
      (X.obj 0).comp ((X.obj 0).inv f.src)
        (Grpd.eqToHom ((congrArg X.d0.onObj hα_obj).trans (simp_d0_s0_obj X (X.d1.onObj f.f))))
    let pz : (X.obj 0).Hom (X.d0.onObj (X.d0_2.onObj σ)) y :=
      (X.obj 0).comp f.tgt (Grpd.eqToHom (congrArg X.d0.onObj hβ_obj))
    refine ⟨σ, α, β, γ, px, py, pz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [α, px, idFiber]
      rw [X.d1.onComp, functor_onHom_eqToHom, ← (X.obj 0).comp_assoc,
        (X.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
      apply grpd_comp_left_cancel (X.obj 0) (Grpd.eqToHom (simp_d1_s0_obj X x))
      rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, simp_d1_s0_nat X ((X.obj 0).inv f.src)]
      rw [← (X.obj 0).comp_assoc ((X.obj 0).inv f.src),
        grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).comp_id,
        (X.obj 0).inv_comp, grpd_eqToHom_trans, grpd_eqToHom_refl]
    · dsimp only [α, py, idFiber]
      rw [X.d0.onComp, functor_onHom_eqToHom, (X.obj 0).comp_assoc, simp_d0_s0_nat X ((X.obj 0).inv f.src)]
      rw [← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
    · dsimp only [β, py]
      rw [functor_onHom_eqToHom, grpd_inv_comp, grpd_inv_inv, grpd_eqToHom_inv]
      simp only [(X.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).id_comp]
    · dsimp only [β, pz]
      rw [functor_onHom_eqToHom]
    · dsimp only [γ, px]
      rw [functor_onHom_eqToHom, (X.obj 0).comp_assoc, (X.obj 0).comp_assoc, grpd_eqToHom_trans,
        grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).id_comp]
    · dsimp only [γ, pz]
      rw [functor_onHom_eqToHom, ← (X.obj 0).comp_assoc, grpd_eqToHom_trans]

/-- Helper faces `δ_i : [2] → [3]` for associativity in `h_1 X`. -/
def monoD3_3 : MonoFin 2 3 where
  fn := fun i => ⟨i.val, by omega⟩
  mono := fun h => h

def monoD2_3 : MonoFin 2 3 where
  fn := fun i => if i.val < 2 then ⟨i.val, by omega⟩ else ⟨3, by omega⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [hi, hj] <;> omega

def monoD1_3 : MonoFin 2 3 where
  fn := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩
  mono := fun {i j} hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj] <;> omega

def monoD0_3 : MonoFin 2 3 where
  fn := fun i => ⟨i.val + 1, by omega⟩
  mono := fun h => Nat.add_le_add_right h 1

/-- Helper: from a 2-simplex `σ` with compatible edge isos `a : d2_2 σ ≅ e1.f`, `b : d0_2 σ ≅ e2.f`,
    build the composite `HomFiberObj` on `d1_2 σ` witnessing `H1CompRel X e2 e1`. -/
def mkCompFiber {X : SimpGrpd} {u v t : (X.obj 0).Obj}
    (e2 : HomFiberObj X v t) (e1 : HomFiberObj X u v)
    (σ : (X.obj 2).Obj)
    (a : (X.obj 1).Hom (X.d2_2.onObj σ) e1.f)
    (b : (X.obj 1).Hom (X.d0_2.onObj σ) e2.f) : HomFiberObj X u t where
  f := X.d1_2.onObj σ
  src := (X.obj 0).comp (Grpd.eqToHom (simp_d21_obj X σ))
    ((X.obj 0).comp ((X.obj 0).inv (X.d1.onHom a)) e1.src)
  tgt := (X.obj 0).comp ((X.obj 0).comp e2.tgt (X.d0.onHom b))
    (Grpd.eqToHom (simp_d01_obj X σ))

theorem mkCompFiber_rel {X : SimpGrpd} {u v t : (X.obj 0).Obj}
    (e2 : HomFiberObj X v t) (e1 : HomFiberObj X u v)
    (σ : (X.obj 2).Obj)
    (a : (X.obj 1).Hom (X.d2_2.onObj σ) e1.f)
    (b : (X.obj 1).Hom (X.d0_2.onObj σ) e2.f)
    (hcm : (X.obj 0).comp (X.d1.onHom b) (Grpd.eqToHom (simp_d20_obj X σ)) =
      (X.obj 0).comp ((X.obj 0).comp e2.src e1.tgt) (X.d0.onHom a)) :
    H1CompRel X e2 e1 (mkCompFiber e2 e1 σ a b) := by
  let px := (X.obj 0).comp ((X.obj 0).inv (X.d1.onHom a)) e1.src
  let py := (X.obj 0).comp e1.tgt (X.d0.onHom a)
  let pz := (X.obj 0).comp e2.tgt (X.d0.onHom b)
  refine ⟨σ, a, b, (X.obj 1).id _, px, py, pz, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · dsimp only [px]; rw [(X.obj 0).comp_assoc, (X.obj 0).comp_inv, (X.obj 0).id_comp]
  · dsimp only [py]
    rw [(X.obj 0).comp_assoc]
    apply grpd_comp_right_cancel (X.obj 0) ((X.obj 0).comp e1.tgt (X.d0.onHom a))
    rw [← (X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).comp_id, hcm, (X.obj 0).comp_assoc]
  · dsimp only [mkCompFiber]; rw [X.d1.onId, (X.obj 0).id_comp]
  · dsimp only [mkCompFiber]; rw [X.d0.onId, (X.obj 0).comp_id]

/-- Associativity of composition in `h_1 X` for any Segal space `X`. -/
theorem h1_comp_assoc {X : SimpGrpd} (hX : IsSegal X)
    {w x y z : (X.obj 0).Obj}
    (k : HomFiberObj X y z) (g : HomFiberObj X x y) (f : HomFiberObj X w x)
    (gf : HomFiberObj X w y) (kg : HomFiberObj X x z)
    (k_gf kg_f : HomFiberObj X w z)
    (h_gf : H1CompRel X g f gf) (h_kg : H1CompRel X k g kg)
    (h_k_gf : H1CompRel X k gf k_gf) (h_kg_f : H1CompRel X kg f kg_f) :
    (Quot.mk (HomFiberRel X) k_gf : H1Hom X w z) = Quot.mk (HomFiberRel X) kg_f := by
  let chain2 : (segalTarget X 2).Obj :=
    { a := f.f, b := g.f, γ := (X.obj 0).comp g.src f.tgt }
  let chain3 : (segalTarget X 3).Obj :=
    { a := chain2, b := k.f, γ := (X.obj 0).comp k.src g.tgt }
  rcases (hX 3).2.2 chain3 with ⟨Θ, ⟨iso3⟩⟩
  -- Note: `((segalMap X 3).onObj Θ)` has:
  --   .a.a = X.d2_2 (X.map (initSeg 2) Θ) = X.d2_2 (X.map monoD3_3 Θ)
  --   .a.b = X.d0_2 (X.map (initSeg 2) Θ) = X.d0_2 (X.map monoD3_3 Θ)
  --   .b   = X.map (lastEdge 2) Θ         = X.d0_2 (X.map monoD0_3 Θ)
  have hinit2 : MonoFin.initSeg 2 = monoD3_3 := rfl
  have hlast2 : MonoFin.lastEdge 2 = MonoFin.comp monoD0_3 MonoFin.δ0_2 := by
    apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hlast2_obj : (X.map (MonoFin.lastEdge 2)).onObj Θ = X.d0_2.onObj ((X.map monoD0_3).onObj Θ) := by
    change (X.map (MonoFin.lastEdge 2)).onObj Θ = (X.d0_2.comp (X.map monoD0_3)).onObj Θ
    rw [SimpGrpd.d0_2, ← X.map_comp, hlast2]
  let α01 : (X.obj 1).Hom (X.d2_2.onObj ((X.map monoD3_3).onObj Θ)) f.f := iso3.α.α
  let α12 : (X.obj 1).Hom (X.d0_2.onObj ((X.map monoD3_3).onObj Θ)) g.f := iso3.α.β
  let α23 : (X.obj 1).Hom (X.d0_2.onObj ((X.map monoD0_3).onObj Θ)) k.f :=
    (X.obj 1).comp iso3.β (Grpd.eqToHom hlast2_obj.symm)
  -- Simplicial face equalities on Θ
  have hd3_d2 : X.d2_2.onObj ((X.map monoD3_3).onObj Θ) =
      X.d2_2.onObj ((X.map monoD2_3).onObj Θ) := by
    change (X.d2_2.comp (X.map monoD3_3)).onObj Θ = (X.d2_2.comp (X.map monoD2_3)).onObj Θ
    rw [SimpGrpd.d2_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD3_3 MonoFin.δ2_2 = MonoFin.comp monoD2_3 MonoFin.δ2_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  have hd3_d0 : X.d0_2.onObj ((X.map monoD3_3).onObj Θ) =
      X.d2_2.onObj ((X.map monoD0_3).onObj Θ) := by
    change (X.d0_2.comp (X.map monoD3_3)).onObj Θ = (X.d2_2.comp (X.map monoD0_3)).onObj Θ
    rw [SimpGrpd.d0_2, SimpGrpd.d2_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD3_3 MonoFin.δ0_2 = MonoFin.comp monoD0_3 MonoFin.δ2_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  have hd0_d0 : X.d0_2.onObj ((X.map monoD0_3).onObj Θ) =
      X.d0_2.onObj ((X.map monoD1_3).onObj Θ) := by
    change (X.d0_2.comp (X.map monoD0_3)).onObj Θ = (X.d0_2.comp (X.map monoD1_3)).onObj Θ
    rw [SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD0_3 MonoFin.δ0_2 = MonoFin.comp monoD1_3 MonoFin.δ0_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  have hd3_d1 : X.d1_2.onObj ((X.map monoD3_3).onObj Θ) =
      X.d2_2.onObj ((X.map monoD1_3).onObj Θ) := by
    change (X.d1_2.comp (X.map monoD3_3)).onObj Θ = (X.d2_2.comp (X.map monoD1_3)).onObj Θ
    rw [SimpGrpd.d1_2, SimpGrpd.d2_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD3_3 MonoFin.δ1_2 = MonoFin.comp monoD1_3 MonoFin.δ2_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  have hd0_d1 : X.d1_2.onObj ((X.map monoD0_3).onObj Θ) =
      X.d0_2.onObj ((X.map monoD2_3).onObj Θ) := by
    change (X.d1_2.comp (X.map monoD0_3)).onObj Θ = (X.d0_2.comp (X.map monoD2_3)).onObj Θ
    rw [SimpGrpd.d1_2, SimpGrpd.d0_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD0_3 MonoFin.δ1_2 = MonoFin.comp monoD2_3 MonoFin.δ0_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  have hd1_d1 : X.d1_2.onObj ((X.map monoD1_3).onObj Θ) =
      X.d1_2.onObj ((X.map monoD2_3).onObj Θ) := by
    change (X.d1_2.comp (X.map monoD1_3)).onObj Θ = (X.d1_2.comp (X.map monoD2_3)).onObj Θ
    rw [SimpGrpd.d1_2, ← X.map_comp, ← X.map_comp]
    have hm : MonoFin.comp monoD1_3 MonoFin.δ1_2 = MonoFin.comp monoD2_3 MonoFin.δ1_2 := by
      apply monoFin_ext; intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hm]
  -- Unpack iso3.α.comm and iso3.comm cleanly
  have hcomm_d3 : (X.obj 0).comp (X.d1.onHom α12)
      (Grpd.eqToHom (simp_d20_obj X ((X.map monoD3_3).onObj Θ))) =
      (X.obj 0).comp ((X.obj 0).comp g.src f.tgt) (X.d0.onHom α01) := iso3.α.comm
  have hcomm_3 : (X.obj 0).comp (X.d1.onHom α23)
      (Grpd.eqToHom (show X.d0.onObj (X.d0_2.onObj ((X.map monoD3_3).onObj Θ)) =
          X.d1.onObj (X.d0_2.onObj ((X.map monoD0_3).onObj Θ)) from
        (congrArg X.d0.onObj hd3_d0).trans (simp_d20_obj X ((X.map monoD0_3).onObj Θ)))) =
      (X.obj 0).comp ((X.obj 0).comp k.src g.tgt) (X.d0.onHom α12) := by
    have hc := iso3.comm
    dsimp only [α23]
    rw [X.d1.onComp, ← (X.obj 0).comp_assoc]
    exact (congrArg (fun t => (X.obj 0).comp (X.d1.onHom iso3.β) t)
      ((congrArg (fun t => (X.obj 0).comp t _) (functor_onHom_eqToHom X.d1 hlast2_obj.symm)).trans
        (grpd_eqToHom_trans (X.obj 0) _ _))).trans hc
  -- 1. e02 from d3_3 Θ
  let e02 := mkCompFiber g f ((X.map monoD3_3).onObj Θ) α01 α12
  have he02_rel : H1CompRel X g f e02 := mkCompFiber_rel g f _ α01 α12 hcomm_d3
  -- 2. e13 from d0_3 Θ
  let α12' : (X.obj 1).Hom (X.d2_2.onObj ((X.map monoD0_3).onObj Θ)) g.f :=
    (X.obj 1).comp α12 (Grpd.eqToHom hd3_d0.symm)
  have hcomm_d0 : (X.obj 0).comp (X.d1.onHom α23)
      (Grpd.eqToHom (simp_d20_obj X ((X.map monoD0_3).onObj Θ))) =
      (X.obj 0).comp ((X.obj 0).comp k.src g.tgt) (X.d0.onHom α12') := by
    dsimp only [α12']
    rw [X.d0.onComp, functor_onHom_eqToHom, (X.obj 0).comp_assoc, ← hcomm_3,
      ← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
  let e13 := mkCompFiber k g ((X.map monoD0_3).onObj Θ) α12' α23
  have he13_rel : H1CompRel X k g e13 := mkCompFiber_rel k g _ α12' α23 hcomm_d0
  -- 3. e03_L from d1_3 Θ
  let a02 : (X.obj 1).Hom (X.d2_2.onObj ((X.map monoD1_3).onObj Θ)) e02.f :=
    Grpd.eqToHom hd3_d1.symm
  let b23 : (X.obj 1).Hom (X.d0_2.onObj ((X.map monoD1_3).onObj Θ)) k.f :=
    (X.obj 1).comp α23 (Grpd.eqToHom hd0_d0.symm)
  have hcomm_d1 : (X.obj 0).comp (X.d1.onHom b23)
      (Grpd.eqToHom (simp_d20_obj X ((X.map monoD1_3).onObj Θ))) =
      (X.obj 0).comp ((X.obj 0).comp k.src e02.tgt) (X.d0.onHom a02) := by
    dsimp only [a02, b23, e02, mkCompFiber]
    rw [X.d1.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom,
      ← (X.obj 0).comp_assoc (X.d1.onHom α23), grpd_eqToHom_trans]
    simp only [← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
    rw [(X.obj 0).comp_assoc k.src g.tgt, (X.obj 0).comp_assoc ((X.obj 0).comp k.src g.tgt) (X.d0.onHom α12),
      ← hcomm_3, ← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
  let e03_L := mkCompFiber k e02 ((X.map monoD1_3).onObj Θ) a02 b23
  have he03L_rel : H1CompRel X k e02 e03_L := mkCompFiber_rel k e02 _ a02 b23 hcomm_d1
  -- 4. e03_R from d2_3 Θ
  let a01 : (X.obj 1).Hom (X.d2_2.onObj ((X.map monoD2_3).onObj Θ)) f.f :=
    (X.obj 1).comp α01 (Grpd.eqToHom hd3_d2.symm)
  let b13 : (X.obj 1).Hom (X.d0_2.onObj ((X.map monoD2_3).onObj Θ)) e13.f :=
    Grpd.eqToHom hd0_d1.symm
  have hcomm_d2 : (X.obj 0).comp (X.d1.onHom b13)
      (Grpd.eqToHom (simp_d20_obj X ((X.map monoD2_3).onObj Θ))) =
      (X.obj 0).comp ((X.obj 0).comp e13.src f.tgt) (X.d0.onHom a01) := by
    dsimp only [a01, b13, e13, mkCompFiber, α12']
    rw [functor_onHom_eqToHom, X.d0.onComp, functor_onHom_eqToHom, grpd_eqToHom_trans]
    rw [X.d1.onComp, functor_onHom_eqToHom, grpd_inv_comp, grpd_eqToHom_inv]
    simp only [← (X.obj 0).comp_assoc]
    rw [(X.obj 0).comp_assoc g.src f.tgt,
      (X.obj 0).comp_assoc ((X.obj 0).comp g.src f.tgt) (X.d0.onHom α01),
      ← hcomm_d3]
    simp only [(X.obj 0).comp_assoc, (X.obj 0).inv_comp, (X.obj 0).id_comp, grpd_eqToHom_trans]
  let e03_R := mkCompFiber e13 f ((X.map monoD2_3).onObj Θ) a01 b13
  have he03R_rel : H1CompRel X e13 f e03_R := mkCompFiber_rel e13 f _ a01 b13 hcomm_d2
  -- 5. Show HomFiberRel X e03_L e03_R
  have hLR : HomFiberRel X e03_L e03_R := by
    refine ⟨Grpd.eqToHom hd1_d1, ?_, ?_⟩
    · dsimp only [e03_L, e03_R, e02, mkCompFiber, a02, a01]
      rw [functor_onHom_eqToHom, functor_onHom_eqToHom, grpd_eqToHom_inv,
        X.d1.onComp, functor_onHom_eqToHom, grpd_inv_comp, grpd_eqToHom_inv]
      rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, (X.obj 0).comp_assoc,
        (X.obj 0).comp_assoc, (X.obj 0).comp_assoc,
        grpd_eqToHom_trans, grpd_eqToHom_trans, grpd_eqToHom_trans,
        (X.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    · dsimp only [e03_L, e03_R, e13, mkCompFiber, b23, b13]
      simp only [functor_onHom_eqToHom, X.d0.onComp, ← (X.obj 0).comp_assoc, grpd_eqToHom_trans]
  have h_gf_rel : HomFiberRel X gf e02 :=
    h1_comp_func_rel hX (homFiberRel_refl g) (homFiberRel_refl f) h_gf he02_rel
  have h_kg_rel : HomFiberRel X kg e13 :=
    h1_comp_func_rel hX (homFiberRel_refl k) (homFiberRel_refl g) h_kg he13_rel
  have h1 : HomFiberRel X k_gf e03_L :=
    h1_comp_func_rel hX (homFiberRel_refl k) h_gf_rel h_k_gf he03L_rel
  have h2 : HomFiberRel X kg_f e03_R :=
    h1_comp_func_rel hX h_kg_rel (homFiberRel_refl f) h_kg_f he03R_rel
  exact Quot.sound (homFiberRel_trans h1 (homFiberRel_trans hLR (homFiberRel_symm h2)))

/-- Part 4 of `OMA.S_mo_182984.main`: `h_1 X` is a well-defined category for every Segal space `X`. -/
theorem part4 (X : SimpGrpd) (hX : IsSegal X) :
    (∀ {x y z : (X.obj 0).Obj} (g : HomFiberObj X y z) (f : HomFiberObj X x y),
      ∃ h : HomFiberObj X x z, H1CompRel X g f h) ∧
    (∀ {x y z : (X.obj 0).Obj}
      {g g' : HomFiberObj X y z} {f f' : HomFiberObj X x y}
      {h h' : HomFiberObj X x z},
      HomFiberRel X g g' → HomFiberRel X f f' →
      H1CompRel X g f h → H1CompRel X g' f' h' →
      (Quot.mk (HomFiberRel X) h : H1Hom X x z) = Quot.mk (HomFiberRel X) h') ∧
    (∀ {x y : (X.obj 0).Obj} (f : HomFiberObj X x y),
      H1CompRel X (idFiber X y) f f ∧ H1CompRel X f (idFiber X x) f) ∧
    (∀ {w x y z : (X.obj 0).Obj}
      (k : HomFiberObj X y z) (g : HomFiberObj X x y) (f : HomFiberObj X w x)
      (gf : HomFiberObj X w y) (kg : HomFiberObj X x z)
      (k_gf kg_f : HomFiberObj X w z),
      H1CompRel X g f gf → H1CompRel X k g kg →
      H1CompRel X k gf k_gf → H1CompRel X kg f kg_f →
      (Quot.mk (HomFiberRel X) k_gf : H1Hom X w z) = Quot.mk (HomFiberRel X) kg_f) :=
  ⟨fun g f => h1_comp_total hX g f,
   fun hg hf hc hc' => Quot.sound (h1_comp_func_rel hX hg hf hc hc'),
   fun f => h1_comp_units X f,
   fun k g f gf kg k_gf kg_f h1 h2 h3 h4 => h1_comp_assoc hX k g f gf kg k_gf kg_f h1 h2 h3 h4⟩

/-! ## Section A.5: Simplicial Groupoid Maps, `IsH1Inv` Repleteness & Equiv Invariance -/

/-- A strict morphism of simplicial groupoids `F : X → Y`. -/
structure SimpGrpdMap (X Y : SimpGrpd) where
  level : ∀ k : Nat, GrpdFunctor (X.obj k) (Y.obj k)
  nat : ∀ {a b : Nat} (f : MonoFin a b),
    GrpdFunctor.comp (Y.map f) (level b) = GrpdFunctor.comp (level a) (X.map f)

theorem SimpGrpdMap.nat_obj {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {a b : Nat} (m : MonoFin a b) (u : (X.obj b).Obj) :
    (Y.map m).onObj ((F.level b).onObj u) = (F.level a).onObj ((X.map m).onObj u) :=
  congrFun (congrArg GrpdFunctor.onObj (F.nat m)) u

theorem SimpGrpdMap.nat_hom {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {a b : Nat} (m : MonoFin a b) {u v : (X.obj b).Obj} (φ : (X.obj b).Hom u v) :
    (Y.obj a).comp (Grpd.eqToHom (F.nat_obj m v)) ((Y.map m).onHom ((F.level b).onHom φ)) =
    (Y.obj a).comp ((F.level a).onHom ((X.map m).onHom φ)) (Grpd.eqToHom (F.nat_obj m u)) := by
  have hn := F.nat m
  change (Y.obj a).comp (Grpd.eqToHom (show ((Y.map m).comp (F.level b)).onObj v = ((F.level a).comp (X.map m)).onObj v from
        congrFun (congrArg GrpdFunctor.onObj hn) v)) (((Y.map m).comp (F.level b)).onHom φ) =
      (Y.obj a).comp (((F.level a).comp (X.map m)).onHom φ)
        (Grpd.eqToHom (show ((Y.map m).comp (F.level b)).onObj u = ((F.level a).comp (X.map m)).onObj u from
          congrFun (congrArg GrpdFunctor.onObj hn) u))
  generalize (Y.map m).comp (F.level b) = G1 at hn ⊢
  generalize (F.level a).comp (X.map m) = G2 at hn ⊢
  cases hn
  simp [Grpd.eqToHom, (Y.obj a).id_comp, (Y.obj a).comp_id]

theorem SimpGrpdMap.nat_d1 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 1).Obj) :
    Y.d1.onObj ((F.level 1).onObj u) = (F.level 0).onObj (X.d1.onObj u) :=
  F.nat_obj MonoFin.δ1_1 u

theorem SimpGrpdMap.nat_d0 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 1).Obj) :
    Y.d0.onObj ((F.level 1).onObj u) = (F.level 0).onObj (X.d0.onObj u) :=
  F.nat_obj MonoFin.δ0_1 u

theorem SimpGrpdMap.nat_s0 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 0).Obj) :
    Y.s0.onObj ((F.level 0).onObj u) = (F.level 1).onObj (X.s0.onObj u) :=
  F.nat_obj (MonoFin.constZero 1) u

theorem SimpGrpdMap.nat_d2_2 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 2).Obj) :
    Y.d2_2.onObj ((F.level 2).onObj u) = (F.level 1).onObj (X.d2_2.onObj u) :=
  F.nat_obj MonoFin.δ2_2 u

theorem SimpGrpdMap.nat_d1_2 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 2).Obj) :
    Y.d1_2.onObj ((F.level 2).onObj u) = (F.level 1).onObj (X.d1_2.onObj u) :=
  F.nat_obj MonoFin.δ1_2 u

theorem SimpGrpdMap.nat_d0_2 {X Y : SimpGrpd} (F : SimpGrpdMap X Y) (u : (X.obj 2).Obj) :
    Y.d0_2.onObj ((F.level 2).onObj u) = (F.level 1).onObj (X.d0_2.onObj u) :=
  F.nat_obj MonoFin.δ0_2 u

theorem SimpGrpdMap.nat_d1_hom {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {u v : (X.obj 1).Obj} (φ : (X.obj 1).Hom u v) :
    (Y.obj 0).comp (Grpd.eqToHom (F.nat_d1 v)) (Y.d1.onHom ((F.level 1).onHom φ)) =
    (Y.obj 0).comp ((F.level 0).onHom (X.d1.onHom φ)) (Grpd.eqToHom (F.nat_d1 u)) :=
  F.nat_hom MonoFin.δ1_1 φ

theorem SimpGrpdMap.nat_d0_hom {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {u v : (X.obj 1).Obj} (φ : (X.obj 1).Hom u v) :
    (Y.obj 0).comp (Grpd.eqToHom (F.nat_d0 v)) (Y.d0.onHom ((F.level 1).onHom φ)) =
    (Y.obj 0).comp ((F.level 0).onHom (X.d0.onHom φ)) (Grpd.eqToHom (F.nat_d0 u)) :=
  F.nat_hom MonoFin.δ0_1 φ

theorem SimpGrpdMap.nat_s0_hom {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {u v : (X.obj 0).Obj} (φ : (X.obj 0).Hom u v) :
    (Y.obj 1).comp (Grpd.eqToHom (F.nat_s0 v)) (Y.s0.onHom ((F.level 0).onHom φ)) =
    (Y.obj 1).comp ((F.level 1).onHom (X.s0.onHom φ)) (Grpd.eqToHom (F.nat_s0 u)) :=
  F.nat_hom (MonoFin.constZero 1) φ

def SimpGrpdMap.onFiber {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {x y : (X.obj 0).Obj} (f : HomFiberObj X x y) :
    HomFiberObj Y ((F.level 0).onObj x) ((F.level 0).onObj y) where
  f := (F.level 1).onObj f.f
  src := (Y.obj 0).comp (Grpd.eqToHom (F.nat_d1 f.f).symm) ((F.level 0).onHom f.src)
  tgt := (Y.obj 0).comp ((F.level 0).onHom f.tgt) (Grpd.eqToHom (F.nat_d0 f.f))

/-- Transport `H1CompRel` along endpoint equalities `x = x'`, `y = y'`, `z = z'`. -/
theorem h1CompRel_cast_endpoints {X : SimpGrpd}
    {x y z x' y' z' : (X.obj 0).Obj}
    (hx : x = x') (hy : y = y') (hz : z = z')
    {g : HomFiberObj X y z} {f : HomFiberObj X x y} {h : HomFiberObj X x z}
    {g' : HomFiberObj X y' z'} {f' : HomFiberObj X x' y'} {h' : HomFiberObj X x' z'}
    (hrel_g : ∃ φ : (X.obj 1).Hom g.f g'.f,
      (X.obj 0).comp (X.d1.onHom φ) g.src = (X.obj 0).comp g'.src (Grpd.eqToHom hy) ∧
      (X.obj 0).comp g'.tgt (X.d0.onHom φ) = (X.obj 0).comp (Grpd.eqToHom hz) g.tgt)
    (hrel_f : ∃ φ : (X.obj 1).Hom f.f f'.f,
      (X.obj 0).comp (X.d1.onHom φ) f.src = (X.obj 0).comp f'.src (Grpd.eqToHom hx) ∧
      (X.obj 0).comp f'.tgt (X.d0.onHom φ) = (X.obj 0).comp (Grpd.eqToHom hy) f.tgt)
    (hrel_h : ∃ φ : (X.obj 1).Hom h.f h'.f,
      (X.obj 0).comp (X.d1.onHom φ) h.src = (X.obj 0).comp h'.src (Grpd.eqToHom hx) ∧
      (X.obj 0).comp h'.tgt (X.d0.onHom φ) = (X.obj 0).comp (Grpd.eqToHom hz) h.tgt)
    (hc : H1CompRel X g f h) : H1CompRel X g' f' h' := by
  cases hx; cases hy; cases hz
  have h1 : HomFiberRel X g g' := by
    rcases hrel_g with ⟨φ, a, b⟩
    exact ⟨φ, by rw [a, grpd_eqToHom_refl, (X.obj 0).comp_id], by rw [b, grpd_eqToHom_refl, (X.obj 0).id_comp]⟩
  have h2 : HomFiberRel X f f' := by
    rcases hrel_f with ⟨φ, a, b⟩
    exact ⟨φ, by rw [a, grpd_eqToHom_refl, (X.obj 0).comp_id], by rw [b, grpd_eqToHom_refl, (X.obj 0).id_comp]⟩
  have h3 : HomFiberRel X h h' := by
    rcases hrel_h with ⟨φ, a, b⟩
    exact ⟨φ, by rw [a, grpd_eqToHom_refl, (X.obj 0).comp_id], by rw [b, grpd_eqToHom_refl, (X.obj 0).id_comp]⟩
  exact h1CompRel_respects_rel h1 h2 h3 hc

theorem SimpGrpdMap.preserves_H1CompRel {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {x y z : (X.obj 0).Obj}
    {g : HomFiberObj X y z} {f : HomFiberObj X x y} {h : HomFiberObj X x z}
    (hc : H1CompRel X g f h) :
    H1CompRel Y (F.onFiber g) (F.onFiber f) (F.onFiber h) := by
  rcases hc with ⟨σ, α, β, γ, px, py, pz, e1, e2, e3, e4, e5, e6⟩
  let σY := (F.level 2).onObj σ
  let αY : (Y.obj 1).Hom (Y.d2_2.onObj σY) ((F.level 1).onObj f.f) :=
    (Y.obj 1).comp ((F.level 1).onHom α) (Grpd.eqToHom (F.nat_d2_2 σ))
  let βY : (Y.obj 1).Hom (Y.d0_2.onObj σY) ((F.level 1).onObj g.f) :=
    (Y.obj 1).comp ((F.level 1).onHom β) (Grpd.eqToHom (F.nat_d0_2 σ))
  let γY : (Y.obj 1).Hom (Y.d1_2.onObj σY) ((F.level 1).onObj h.f) :=
    (Y.obj 1).comp ((F.level 1).onHom γ) (Grpd.eqToHom (F.nat_d1_2 σ))
  let pxY : (Y.obj 0).Hom ((F.level 0).onObj x) (Y.d1.onObj (Y.d2_2.onObj σY)) :=
    (Y.obj 0).comp
      (Grpd.eqToHom ((F.nat_d1 (X.d2_2.onObj σ)).symm.trans
        (congrArg Y.d1.onObj (F.nat_d2_2 σ).symm)))
      ((F.level 0).onHom px)
  let pyY : (Y.obj 0).Hom (Y.d0.onObj (Y.d2_2.onObj σY)) ((F.level 0).onObj y) :=
    (Y.obj 0).comp ((F.level 0).onHom py)
      (Grpd.eqToHom ((congrArg Y.d0.onObj (F.nat_d2_2 σ)).trans
        (F.nat_d0 (X.d2_2.onObj σ))))
  let pzY : (Y.obj 0).Hom (Y.d0.onObj (Y.d0_2.onObj σY)) ((F.level 0).onObj z) :=
    (Y.obj 0).comp ((F.level 0).onHom pz)
      (Grpd.eqToHom ((congrArg Y.d0.onObj (F.nat_d0_2 σ)).trans
        (F.nat_d0 (X.d0_2.onObj σ))))
  refine ⟨σY, αY, βY, γY, pxY, pyY, pzY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [αY, pxY, SimpGrpdMap.onFiber]
    rw [Y.d1.onComp, functor_onHom_eqToHom, ← (Y.obj 0).comp_assoc,
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 f.f))
    rw [(Y.obj 0).comp_assoc, (Y.obj 0).comp_assoc, F.nat_d1_hom α]
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom _),
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).comp_id,
      ← (F.level 0).onComp, e1]
    rw [grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).id_comp]
  · dsimp only [αY, pyY, SimpGrpdMap.onFiber]
    rw [Y.d0.onComp, functor_onHom_eqToHom, (Y.obj 0).comp_assoc,
      ← (Y.obj 0).comp_assoc ((F.level 0).onHom f.tgt), F.nat_d0_hom α]
    rw [(Y.obj 0).comp_assoc, ← (F.level 0).onComp, e2, ← (Y.obj 0).comp_assoc, grpd_eqToHom_trans]
  · dsimp only [βY, pyY, SimpGrpdMap.onFiber]
    rw [Y.d1.onComp, functor_onHom_eqToHom, grpd_inv_comp, grpd_eqToHom_inv,
      ← (Y.obj 0).comp_assoc, (Y.obj 0).comp_assoc (Grpd.eqToHom _),
      grpd_eqToHom_trans, (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 g.f))
    rw [(Y.obj 0).comp_assoc, (Y.obj 0).comp_assoc, F.nat_d1_hom β]
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom _),
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    rw [← functor_onHom_eqToHom (F.level 0) (simp_d20_obj X σ), ← functor_onHom_inv (F.level 0),
      ← (Y.obj 0).comp_assoc ((F.level 0).onHom (X.d1.onHom β)),
      ← (F.level 0).onComp, ← (F.level 0).onComp, e3]
    simp only [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp]
  · dsimp only [βY, pzY, SimpGrpdMap.onFiber]
    rw [Y.d0.onComp, functor_onHom_eqToHom, (Y.obj 0).comp_assoc,
      ← (Y.obj 0).comp_assoc ((F.level 0).onHom g.tgt), F.nat_d0_hom β]
    rw [(Y.obj 0).comp_assoc, ← (F.level 0).onComp, e4, ← (Y.obj 0).comp_assoc, grpd_eqToHom_trans]
  · dsimp only [γY, pxY, SimpGrpdMap.onFiber]
    rw [Y.d1.onComp, functor_onHom_eqToHom, ← (Y.obj 0).comp_assoc,
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans,
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 h.f))
    rw [(Y.obj 0).comp_assoc, (Y.obj 0).comp_assoc, F.nat_d1_hom γ]
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom _),
      (Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans]
    rw [← functor_onHom_eqToHom (F.level 0) (simp_d21_obj X σ),
      ← (Y.obj 0).comp_assoc ((F.level 0).onHom (X.d1.onHom γ)),
      ← (F.level 0).onComp, ← (F.level 0).onComp, e5]
    simp only [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp]
  · dsimp only [γY, pzY, SimpGrpdMap.onFiber]
    rw [Y.d0.onComp, functor_onHom_eqToHom, (Y.obj 0).comp_assoc,
      ← (Y.obj 0).comp_assoc ((F.level 0).onHom h.tgt), F.nat_d0_hom γ]
    rw [(Y.obj 0).comp_assoc, ← (F.level 0).onComp, e6, (F.level 0).onComp,
      functor_onHom_eqToHom (F.level 0), ← (Y.obj 0).comp_assoc, ← (Y.obj 0).comp_assoc,
      grpd_eqToHom_trans, grpd_eqToHom_trans, ← (Y.obj 0).comp_assoc, grpd_eqToHom_trans]

/-- Any morphism of simplicial groupoids preserves `IsH1Inv`. -/
theorem SimpGrpdMap.preserves_IsH1Inv {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    {f : (X.obj 1).Obj} (hf : IsH1Inv X f) : IsH1Inv Y ((F.level 1).onObj f) := by
  rcases hf with ⟨g, hL, hR⟩
  have heq1 : (F.level 0).onObj (X.d1.onObj f) = Y.d1.onObj ((F.level 1).onObj f) :=
    (F.nat_d1 f).symm
  have heq0 : (F.level 0).onObj (X.d0.onObj f) = Y.d0.onObj ((F.level 1).onObj f) :=
    (F.nat_d0 f).symm
  let gY : HomFiberObj Y (Y.d0.onObj ((F.level 1).onObj f)) (Y.d1.onObj ((F.level 1).onObj f)) :=
    { f := (F.onFiber g).f
      src := (Y.obj 0).comp (F.onFiber g).src (Grpd.eqToHom heq0.symm)
      tgt := (Y.obj 0).comp (Grpd.eqToHom heq1) (F.onFiber g).tgt }
  have hrel_g : ∃ φ : (Y.obj 1).Hom (F.onFiber g).f gY.f,
      (Y.obj 0).comp (Y.d1.onHom φ) (F.onFiber g).src = (Y.obj 0).comp gY.src (Grpd.eqToHom heq0) ∧
      (Y.obj 0).comp gY.tgt (Y.d0.onHom φ) = (Y.obj 0).comp (Grpd.eqToHom heq1) (F.onFiber g).tgt :=
    ⟨(Y.obj 1).id _, by
      dsimp only [gY]
      rw [Y.d1.onId, (Y.obj 0).id_comp, ← (Y.obj 0).comp_assoc, grpd_eqToHom_trans,
        grpd_eqToHom_refl, (Y.obj 0).comp_id],
      by dsimp only [gY]; rw [Y.d0.onId, (Y.obj 0).comp_id]⟩
  have hrel_f : ∃ φ : (Y.obj 1).Hom (F.onFiber (selfFiber X f)).f (selfFiber Y ((F.level 1).onObj f)).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (F.onFiber (selfFiber X f)).src =
        (Y.obj 0).comp (selfFiber Y ((F.level 1).onObj f)).src (Grpd.eqToHom heq1) ∧
      (Y.obj 0).comp (selfFiber Y ((F.level 1).onObj f)).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq0) (F.onFiber (selfFiber X f)).tgt :=
    ⟨(Y.obj 1).id _, by
      dsimp only [SimpGrpdMap.onFiber, selfFiber]
      rw [Y.d1.onId, (Y.obj 0).id_comp, (F.level 0).onId, (Y.obj 0).comp_id, (Y.obj 0).id_comp],
      by
      dsimp only [SimpGrpdMap.onFiber, selfFiber]
      rw [Y.d0.onId, (Y.obj 0).comp_id, (F.level 0).onId, (Y.obj 0).id_comp,
        grpd_eqToHom_trans, grpd_eqToHom_refl]⟩
  have hrel_id1 : ∃ φ : (Y.obj 1).Hom (F.onFiber (idFiber X (X.d1.onObj f))).f
      (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (F.onFiber (idFiber X (X.d1.onObj f))).src =
        (Y.obj 0).comp (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).src (Grpd.eqToHom heq1) ∧
      (Y.obj 0).comp (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq1) (F.onFiber (idFiber X (X.d1.onObj f))).tgt :=
    ⟨Grpd.eqToHom ((F.nat_s0 (X.d1.onObj f)).symm.trans (congrArg Y.s0.onObj heq1)),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp t _) (functor_onHom_eqToHom Y.d1 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans]),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp _ t) (functor_onHom_eqToHom Y.d0 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans])⟩
  have hrel_id0 : ∃ φ : (Y.obj 1).Hom (F.onFiber (idFiber X (X.d0.onObj f))).f
      (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (F.onFiber (idFiber X (X.d0.onObj f))).src =
        (Y.obj 0).comp (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).src (Grpd.eqToHom heq0) ∧
      (Y.obj 0).comp (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq0) (F.onFiber (idFiber X (X.d0.onObj f))).tgt :=
    ⟨Grpd.eqToHom ((F.nat_s0 (X.d0.onObj f)).symm.trans (congrArg Y.s0.onObj heq0)),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp t _) (functor_onHom_eqToHom Y.d1 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans]),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp _ t) (functor_onHom_eqToHom Y.d0 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans])⟩
  exact ⟨gY,
    h1CompRel_cast_endpoints heq1 heq0 heq1 hrel_g hrel_f hrel_id1 (F.preserves_H1CompRel hL),
    h1CompRel_cast_endpoints heq0 heq1 heq0 hrel_f hrel_g hrel_id0 (F.preserves_H1CompRel hR)⟩

/-- Repleteness of `IsH1Inv`: if `f ≅ f'` in `X_1` and `IsH1Inv X f`, then `IsH1Inv X f'`. -/
theorem isH1Inv_of_iso {X : SimpGrpd} {f f' : (X.obj 1).Obj}
    (φ : (X.obj 1).Hom f f') (hf : IsH1Inv X f) : IsH1Inv X f' := by
  rcases hf with ⟨g, hL, hR⟩
  let g' : HomFiberObj X (X.d0.onObj f') (X.d1.onObj f') :=
    { f := g.f
      src := (X.obj 0).comp g.src ((X.obj 0).inv (X.d0.onHom φ))
      tgt := (X.obj 0).comp (X.d1.onHom φ) g.tgt }
  refine ⟨g', ?_, ?_⟩
  · rcases hL with ⟨σ, α, β, γ, px, py, pz, e1, e2, e3, e4, e5, e6⟩
    dsimp only [selfFiber, idFiber] at α γ e1 e2 e5 e6
    refine ⟨σ, (X.obj 1).comp φ α, β,
      (X.obj 1).comp (X.s0.onHom (X.d1.onHom φ)) γ,
      (X.obj 0).comp px ((X.obj 0).inv (X.d1.onHom φ)),
      (X.obj 0).comp (X.d0.onHom φ) py,
      (X.obj 0).comp (X.d1.onHom φ) pz,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [selfFiber]
      rw [X.d1.onComp, ← (X.obj 0).comp_assoc, (X.obj 0).comp_assoc (X.d1.onHom α), e1,
        (X.obj 0).id_comp, (X.obj 0).comp_inv]
    · dsimp only [selfFiber]
      rw [(X.obj 0).id_comp] at e2
      rw [(X.obj 0).id_comp, X.d0.onComp, e2]
    · dsimp only [g']
      rw [grpd_inv_comp, (X.obj 0).comp_assoc (Grpd.eqToHom _),
        (X.obj 0).comp_assoc (X.d1.onHom β), e3]
    · dsimp only [g']; rw [← (X.obj 0).comp_assoc, e4]
    · dsimp only [idFiber]
      rw [X.d1.onComp, ← (X.obj 0).comp_assoc, (X.obj 0).comp_assoc (Grpd.eqToHom _),
        (X.obj 0).comp_assoc (X.d1.onHom γ), e5]
      apply grpd_comp_left_cancel (X.obj 0) (Grpd.eqToHom (simp_d1_s0_obj X (X.d1.onObj f')))
      rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, simp_d1_s0_nat X (X.d1.onHom φ)]
      rw [← (X.obj 0).comp_assoc (X.d1.onHom φ),
        grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).comp_id, (X.obj 0).comp_inv,
        grpd_eqToHom_trans, grpd_eqToHom_refl]
    · dsimp only [idFiber]
      rw [X.d0.onComp, (X.obj 0).comp_assoc, simp_d0_s0_nat X (X.d1.onHom φ),
        ← (X.obj 0).comp_assoc, e6, (X.obj 0).comp_assoc]
  · rcases hR with ⟨σ, α, β, γ, px, py, pz, e1, e2, e3, e4, e5, e6⟩
    dsimp only [selfFiber, idFiber] at β γ e3 e4 e5 e6
    refine ⟨σ, α, (X.obj 1).comp φ β,
      (X.obj 1).comp (X.s0.onHom (X.d0.onHom φ)) γ,
      (X.obj 0).comp px ((X.obj 0).inv (X.d0.onHom φ)),
      (X.obj 0).comp (X.d1.onHom φ) py,
      (X.obj 0).comp (X.d0.onHom φ) pz,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [g']; rw [(X.obj 0).comp_assoc, e1]
    · dsimp only [g']; rw [← (X.obj 0).comp_assoc, e2]
    · dsimp only [selfFiber]
      rw [X.d1.onComp, grpd_inv_comp, (X.obj 0).comp_assoc (Grpd.eqToHom _),
        ← (X.obj 0).comp_assoc (X.d1.onHom φ), (X.obj 0).comp_assoc (X.d1.onHom β), e3,
        (X.obj 0).id_comp, (X.obj 0).comp_inv]
    · dsimp only [selfFiber]
      rw [(X.obj 0).id_comp] at e4
      rw [(X.obj 0).id_comp, X.d0.onComp, e4]
    · dsimp only [idFiber]
      rw [X.d1.onComp, ← (X.obj 0).comp_assoc, (X.obj 0).comp_assoc (Grpd.eqToHom _),
        (X.obj 0).comp_assoc (X.d1.onHom γ), e5]
      apply grpd_comp_left_cancel (X.obj 0) (Grpd.eqToHom (simp_d1_s0_obj X (X.d0.onObj f')))
      rw [(X.obj 0).comp_assoc, (X.obj 0).comp_assoc, simp_d1_s0_nat X (X.d0.onHom φ)]
      rw [← (X.obj 0).comp_assoc (X.d0.onHom φ),
        grpd_eqToHom_trans, grpd_eqToHom_refl, (X.obj 0).comp_id, (X.obj 0).comp_inv,
        grpd_eqToHom_trans, grpd_eqToHom_refl]
    · dsimp only [idFiber]
      rw [X.d0.onComp, (X.obj 0).comp_assoc, simp_d0_s0_nat X (X.d0.onHom φ),
        ← (X.obj 0).comp_assoc, e6, (X.obj 0).comp_assoc]

/-- Any simplicial map `F : X → Y` restricts to a functor `F_1^inv : (X_1)^inv → (Y_1)^inv`. -/
def SimpGrpdMap.onInv {X Y : SimpGrpd} (F : SimpGrpdMap X Y) :
    GrpdFunctor (invSubgrpd X) (invSubgrpd Y) where
  onObj := fun u => ⟨(F.level 1).onObj u.val, F.preserves_IsH1Inv u.property⟩
  onHom := fun φ => (F.level 1).onHom φ
  onId := fun u => (F.level 1).onId u.val
  onComp := fun g f => (F.level 1).onComp g f

/-- If `F : X → Y` is an equivalence at levels 0, 1, 2, then `F` reflects `H1CompRel`. -/
theorem SimpGrpdMap.reflects_H1CompRel {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    (h0 : IsGrpdEquiv (F.level 0)) (h1 : IsGrpdEquiv (F.level 1)) (h2 : IsGrpdEquiv (F.level 2))
    {x y z : (X.obj 0).Obj}
    {g : HomFiberObj X y z} {f : HomFiberObj X x y} {h : HomFiberObj X x z}
    (hc : H1CompRel Y (F.onFiber g) (F.onFiber f) (F.onFiber h)) :
    H1CompRel X g f h := by
  rcases hc with ⟨σY, αY, βY, γY, pxY, pyY, pzY, e1, e2, e3, e4, e5, e6⟩
  dsimp only [SimpGrpdMap.onFiber] at αY βY γY pxY pyY pzY e1 e2 e3 e4 e5 e6
  rcases h2.2.2 σY with ⟨σ, ⟨pσ⟩⟩
  let αY' : (Y.obj 1).Hom ((F.level 1).onObj (X.d2_2.onObj σ)) ((F.level 1).onObj f.f) :=
    (Y.obj 1).comp αY ((Y.obj 1).comp (Y.d2_2.onHom pσ) (Grpd.eqToHom (F.nat_d2_2 σ).symm))
  let βY' : (Y.obj 1).Hom ((F.level 1).onObj (X.d0_2.onObj σ)) ((F.level 1).onObj g.f) :=
    (Y.obj 1).comp βY ((Y.obj 1).comp (Y.d0_2.onHom pσ) (Grpd.eqToHom (F.nat_d0_2 σ).symm))
  let γY' : (Y.obj 1).Hom ((F.level 1).onObj (X.d1_2.onObj σ)) ((F.level 1).onObj h.f) :=
    (Y.obj 1).comp γY ((Y.obj 1).comp (Y.d1_2.onHom pσ) (Grpd.eqToHom (F.nat_d1_2 σ).symm))
  rcases h1.2.1 αY' with ⟨α, hα⟩
  rcases h1.2.1 βY' with ⟨β, hβ⟩
  rcases h1.2.1 γY' with ⟨γ, hγ⟩
  let pxY' : (Y.obj 0).Hom ((F.level 0).onObj x) ((F.level 0).onObj (X.d1.onObj (X.d2_2.onObj σ))) :=
    (Y.obj 0).comp (Grpd.eqToHom (F.nat_d1 (X.d2_2.onObj σ)))
      ((Y.obj 0).comp (Y.d1.onHom (Grpd.eqToHom (F.nat_d2_2 σ)))
        ((Y.obj 0).comp (Y.d1.onHom (Y.d2_2.onHom ((Y.obj 2).inv pσ))) pxY))
  let pyY' : (Y.obj 0).Hom ((F.level 0).onObj (X.d0.onObj (X.d2_2.onObj σ))) ((F.level 0).onObj y) :=
    (Y.obj 0).comp pyY
      ((Y.obj 0).comp (Y.d0.onHom (Y.d2_2.onHom pσ))
        ((Y.obj 0).comp (Y.d0.onHom (Grpd.eqToHom (F.nat_d2_2 σ).symm))
          (Grpd.eqToHom (F.nat_d0 (X.d2_2.onObj σ)).symm)))
  let pzY' : (Y.obj 0).Hom ((F.level 0).onObj (X.d0.onObj (X.d0_2.onObj σ))) ((F.level 0).onObj z) :=
    (Y.obj 0).comp pzY
      ((Y.obj 0).comp (Y.d0.onHom (Y.d0_2.onHom pσ))
        ((Y.obj 0).comp (Y.d0.onHom (Grpd.eqToHom (F.nat_d0_2 σ).symm))
          (Grpd.eqToHom (F.nat_d0 (X.d0_2.onObj σ)).symm)))
  rcases h0.2.1 pxY' with ⟨px, hpx⟩
  rcases h0.2.1 pyY' with ⟨py, hpy⟩
  rcases h0.2.1 pzY' with ⟨pz, hpz⟩
  have hkey1 : ∀ {u v : (X.obj 1).Obj} (φ : (X.obj 1).Hom u v),
      (Y.obj 0).comp (Grpd.eqToHom (F.nat_d1 v).symm) ((F.level 0).onHom (X.d1.onHom φ)) =
      (Y.obj 0).comp (Y.d1.onHom ((F.level 1).onHom φ)) (Grpd.eqToHom (F.nat_d1 u).symm) := by
    intro u v φ
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 v))
    rw [(Y.obj 0).comp_assoc (Grpd.eqToHom (F.nat_d1 v)), grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).id_comp]
    rw [(Y.obj 0).comp_assoc (Grpd.eqToHom (F.nat_d1 v)), F.nat_d1_hom φ, ← (Y.obj 0).comp_assoc,
      grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).comp_id]
  refine ⟨σ, α, β, γ, px, py, pz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply h0.1; rw [(F.level 0).onComp, hpx]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 f.f).symm)
    rw [(Y.obj 0).comp_assoc, hkey1 α, hα]
    dsimp only [αY', pxY']
    rw [Y.d1.onComp, Y.d1.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom]
    simp only [← (Y.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_comp_right,
      grpd_eqToHom_self, (Y.obj 0).id_comp]
    rw [(Y.obj 0).comp_assoc (Y.d1.onHom (Y.d2_2.onHom pσ)), ← Y.d1.onComp, ← Y.d2_2.onComp,
      (Y.obj 2).comp_inv, Y.d2_2.onId, Y.d1.onId, (Y.obj 0).id_comp]
    exact e1
  · apply h0.1; rw [(F.level 0).onComp, hpy]
    dsimp only [pyY']
    apply grpd_comp_right_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d0 (X.d2_2.onObj σ)))
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom f.tgt), ← F.nat_d0_hom α,
      (Y.obj 0).comp_assoc ((F.level 0).onHom f.tgt), hα]
    dsimp only [αY']
    rw [Y.d0.onComp, Y.d0.onComp]
    simp only [functor_onHom_eqToHom, (Y.obj 0).comp_assoc, e2]
    rw [← (Y.obj 0).comp_assoc ((Y.obj 0).comp pyY _), grpd_eqToHom_trans, ← (Y.obj 0).comp_assoc ((Y.obj 0).comp pyY _), grpd_eqToHom_trans]
  · apply h0.1; rw [(F.level 0).onComp, (F.level 0).onComp, functor_onHom_inv (F.level 0),
      functor_onHom_eqToHom (F.level 0), hpy]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 g.f).symm)
    rw [(Y.obj 0).comp_assoc, hkey1 β, hβ]
    dsimp only [βY', pyY']
    rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, grpd_eqToHom_inv,
      functor_onHom_eqToHom Y.d0, grpd_eqToHom_inv]
    rw [Y.d1.onComp, Y.d1.onComp, functor_onHom_eqToHom Y.d1]
    simp only [← (Y.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_comp_right]
    rw [(Y.obj 0).comp_assoc (Y.d1.onHom (Y.d0_2.onHom pσ)), simp_d20_nat Y pσ]
    simp only [← (Y.obj 0).comp_assoc]
    rw [(Y.obj 0).comp_assoc (Y.d0.onHom (Y.d2_2.onHom pσ)), (Y.obj 0).comp_inv, (Y.obj 0).id_comp]
    exact e3
  · apply h0.1; rw [(F.level 0).onComp, hpz]
    dsimp only [pzY']
    apply grpd_comp_right_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d0 (X.d0_2.onObj σ)))
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom g.tgt), ← F.nat_d0_hom β,
      (Y.obj 0).comp_assoc ((F.level 0).onHom g.tgt), hβ]
    dsimp only [βY']
    rw [Y.d0.onComp, Y.d0.onComp]
    simp only [functor_onHom_eqToHom, (Y.obj 0).comp_assoc, e4]
    rw [← (Y.obj 0).comp_assoc ((Y.obj 0).comp pzY _), grpd_eqToHom_trans, ← (Y.obj 0).comp_assoc ((Y.obj 0).comp pzY _), grpd_eqToHom_trans]
  · apply h0.1; rw [(F.level 0).onComp, (F.level 0).onComp, functor_onHom_eqToHom (F.level 0), hpx]
    apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d1 h.f).symm)
    rw [(Y.obj 0).comp_assoc, hkey1 γ, hγ]
    dsimp only [γY', pxY']
    rw [Y.d1.onComp, Y.d1.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom]
    simp only [← (Y.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_comp_right]
    rw [(Y.obj 0).comp_assoc (Y.d1.onHom (Y.d1_2.onHom pσ)), ← simp_d21_nat Y pσ]
    simp only [← (Y.obj 0).comp_assoc]
    rw [(Y.obj 0).comp_assoc (Y.d1.onHom (Y.d2_2.onHom pσ)), ← Y.d1.onComp, ← Y.d2_2.onComp,
      (Y.obj 2).comp_inv, Y.d2_2.onId, Y.d1.onId, (Y.obj 0).id_comp]
    exact e5
  · apply h0.1; rw [(F.level 0).onComp, (F.level 0).onComp, functor_onHom_eqToHom (F.level 0), hpz]
    dsimp only [pzY']
    apply grpd_comp_right_cancel (Y.obj 0) (Grpd.eqToHom (F.nat_d0 (X.d1_2.onObj σ)))
    rw [← (Y.obj 0).comp_assoc ((F.level 0).onHom h.tgt), ← F.nat_d0_hom γ,
      (Y.obj 0).comp_assoc ((F.level 0).onHom h.tgt), hγ]
    dsimp only [γY']
    rw [Y.d0.onComp, Y.d0.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom]
    rw [(Y.obj 0).comp_assoc, (Y.obj 0).comp_assoc, e6]
    simp only [← (Y.obj 0).comp_assoc, grpd_eqToHom_trans]
    apply congrArg ((Y.obj 0).comp pzY)
    rw [(Y.obj 0).comp_assoc (Grpd.eqToHom _), simp_d01_nat Y pσ]
    simp only [← (Y.obj 0).comp_assoc, grpd_eqToHom_trans]

theorem SimpGrpdMap.reflects_IsH1Inv {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    (h0 : IsGrpdEquiv (F.level 0)) (h1 : IsGrpdEquiv (F.level 1)) (h2 : IsGrpdEquiv (F.level 2))
    {f : (X.obj 1).Obj} (hfY : IsH1Inv Y ((F.level 1).onObj f)) : IsH1Inv X f := by
  rcases hfY with ⟨gY, hLY, hRY⟩
  rcases h1.2.2 gY.f with ⟨g1, ⟨pg⟩⟩
  have heq1 : Y.d1.onObj ((F.level 1).onObj f) = (F.level 0).onObj (X.d1.onObj f) :=
    F.nat_d1 f
  have heq0 : Y.d0.onObj ((F.level 1).onObj f) = (F.level 0).onObj (X.d0.onObj f) :=
    F.nat_d0 f
  let gSrcY : (Y.obj 0).Hom ((F.level 0).onObj (X.d0.onObj f)) ((F.level 0).onObj (X.d1.onObj g1)) :=
    (Y.obj 0).comp (Grpd.eqToHom (F.nat_d1 g1))
      ((Y.obj 0).comp (Y.d1.onHom ((Y.obj 1).inv pg))
        ((Y.obj 0).comp gY.src (Grpd.eqToHom heq0.symm)))
  let gTgtY : (Y.obj 0).Hom ((F.level 0).onObj (X.d0.onObj g1)) ((F.level 0).onObj (X.d1.onObj f)) :=
    (Y.obj 0).comp (Grpd.eqToHom heq1)
      ((Y.obj 0).comp gY.tgt
        ((Y.obj 0).comp (Y.d0.onHom pg)
          (Grpd.eqToHom (F.nat_d0 g1).symm)))
  rcases h0.2.1 gSrcY with ⟨gSrc, hgSrc⟩
  rcases h0.2.1 gTgtY with ⟨gTgt, hgTgt⟩
  let g : HomFiberObj X (X.d0.onObj f) (X.d1.onObj f) := { f := g1, src := gSrc, tgt := gTgt }
  have hrel_g : ∃ φ : (Y.obj 1).Hom gY.f (F.onFiber g).f,
      (Y.obj 0).comp (Y.d1.onHom φ) gY.src = (Y.obj 0).comp (F.onFiber g).src (Grpd.eqToHom heq0) ∧
      (Y.obj 0).comp (F.onFiber g).tgt (Y.d0.onHom φ) = (Y.obj 0).comp (Grpd.eqToHom heq1) gY.tgt :=
    ⟨(Y.obj 1).inv pg,
      by
        dsimp only [SimpGrpdMap.onFiber, g]
        rw [hgSrc]; dsimp only [gSrcY]
        rw [(Y.obj 0).comp_assoc (Grpd.eqToHom _), grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).id_comp,
          ← (Y.obj 0).comp_assoc, ← (Y.obj 0).comp_assoc, grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).comp_id],
      by
        dsimp only [SimpGrpdMap.onFiber, g]
        rw [hgTgt]; dsimp only [gTgtY]
        rw [← (Y.obj 0).comp_assoc (Grpd.eqToHom _), ← (Y.obj 0).comp_assoc gY.tgt,
          ← (Y.obj 0).comp_assoc (Y.d0.onHom pg),
          grpd_eqToHom_trans, grpd_eqToHom_refl, (Y.obj 0).comp_id,
          ← (Y.obj 0).comp_assoc (Grpd.eqToHom heq1), ← (Y.obj 0).comp_assoc gY.tgt,
          ← Y.d0.onComp, (Y.obj 1).comp_inv, Y.d0.onId, (Y.obj 0).comp_id]⟩
  have hrel_f : ∃ φ : (Y.obj 1).Hom (selfFiber Y ((F.level 1).onObj f)).f (F.onFiber (selfFiber X f)).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (selfFiber Y ((F.level 1).onObj f)).src =
        (Y.obj 0).comp (F.onFiber (selfFiber X f)).src (Grpd.eqToHom heq1) ∧
      (Y.obj 0).comp (F.onFiber (selfFiber X f)).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq0) (selfFiber Y ((F.level 1).onObj f)).tgt :=
    ⟨(Y.obj 1).id _,
      by
        dsimp only [SimpGrpdMap.onFiber, selfFiber]
        rw [Y.d1.onId, (Y.obj 0).id_comp, (F.level 0).onId, (Y.obj 0).comp_id,
          grpd_eqToHom_trans, grpd_eqToHom_refl],
      by
        dsimp only [SimpGrpdMap.onFiber, selfFiber]
        rw [Y.d0.onId, (Y.obj 0).comp_id, (F.level 0).onId, (Y.obj 0).id_comp, (Y.obj 0).comp_id]⟩
  have hrel_id1 : ∃ φ : (Y.obj 1).Hom (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).f
      (F.onFiber (idFiber X (X.d1.onObj f))).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).src =
        (Y.obj 0).comp (F.onFiber (idFiber X (X.d1.onObj f))).src (Grpd.eqToHom heq1) ∧
      (Y.obj 0).comp (F.onFiber (idFiber X (X.d1.onObj f))).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq1) (idFiber Y (Y.d1.onObj ((F.level 1).onObj f))).tgt :=
    ⟨Grpd.eqToHom ((congrArg Y.s0.onObj heq1).trans (F.nat_s0 (X.d1.onObj f))),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp t _) (functor_onHom_eqToHom Y.d1 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans]),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp _ t) (functor_onHom_eqToHom Y.d0 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans])⟩
  have hrel_id0 : ∃ φ : (Y.obj 1).Hom (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).f
      (F.onFiber (idFiber X (X.d0.onObj f))).f,
      (Y.obj 0).comp (Y.d1.onHom φ) (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).src =
        (Y.obj 0).comp (F.onFiber (idFiber X (X.d0.onObj f))).src (Grpd.eqToHom heq0) ∧
      (Y.obj 0).comp (F.onFiber (idFiber X (X.d0.onObj f))).tgt (Y.d0.onHom φ) =
        (Y.obj 0).comp (Grpd.eqToHom heq0) (idFiber Y (Y.d0.onObj ((F.level 1).onObj f))).tgt :=
    ⟨Grpd.eqToHom ((congrArg Y.s0.onObj heq0).trans (F.nat_s0 (X.d0.onObj f))),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp t _) (functor_onHom_eqToHom Y.d1 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans]),
      by
        dsimp only [SimpGrpdMap.onFiber, idFiber]
        exact (congrArg (fun t => (Y.obj 0).comp _ t) (functor_onHom_eqToHom Y.d0 _)).trans
          (by simp only [functor_onHom_eqToHom, grpd_eqToHom_trans])⟩
  exact ⟨g,
    F.reflects_H1CompRel h0 h1 h2 (h1CompRel_cast_endpoints heq1 heq0 heq1 hrel_g hrel_f hrel_id1 hLY),
    F.reflects_H1CompRel h0 h1 h2 (h1CompRel_cast_endpoints heq0 heq1 heq0 hrel_f hrel_g hrel_id0 hRY)⟩

/-- Completeness is invariant under any simplicial map that is an equivalence at levels 0, 1, 2. -/
theorem SimpGrpdMap.isComplete_iff {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    (h0 : IsGrpdEquiv (F.level 0)) (h1 : IsGrpdEquiv (F.level 1)) (h2 : IsGrpdEquiv (F.level 2)) :
    IsComplete X ↔ IsComplete Y := by
  have hInv : IsGrpdEquiv F.onInv := by
    refine ⟨fun φ1 φ2 h => h1.1 _ _ h, fun ψ => h1.2.1 ψ, ?_⟩
    intro v
    rcases h1.2.2 v.val with ⟨f, ⟨φ⟩⟩
    have hf : IsH1Inv X f := F.reflects_IsH1Inv h0 h1 h2 (isH1Inv_of_iso ((Y.obj 1).inv φ) v.property)
    exact ⟨⟨f, hf⟩, ⟨φ⟩⟩
  let η : GrpdNatIso (GrpdFunctor.comp (s0ToInv Y) (F.level 0)) (GrpdFunctor.comp F.onInv (s0ToInv X)) :=
    { hom := fun x => @Grpd.eqToHom (Y.obj 1) _ _ (F.nat_s0 x)
      natural := fun {x y} φ => F.nat_s0_hom φ }
  constructor
  · intro hX
    have hcomp : IsGrpdEquiv (GrpdFunctor.comp F.onInv (s0ToInv X)) := equiv_comp hInv hX
    have hcomp' : IsGrpdEquiv (GrpdFunctor.comp (s0ToInv Y) (F.level 0)) :=
      (equiv_iff_of_natIso η).mpr hcomp
    exact equiv_of_comp_left h0 hcomp'
  · intro hY
    have hcomp : IsGrpdEquiv (GrpdFunctor.comp (s0ToInv Y) (F.level 0)) := equiv_comp hY h0
    have hcomp' : IsGrpdEquiv (GrpdFunctor.comp F.onInv (s0ToInv X)) :=
      (equiv_iff_of_natIso η).mp hcomp
    exact equiv_of_comp_right hInv hcomp'


/-! ## Section B.1: Iso-Comma Simplicial Groupoid & Pullback Stability of Completeness -/

/-- Extensionality for morphisms in an iso-comma groupoid. -/
theorem isoCommaHom_ext {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {p q : (isoComma u v).Obj} {f g : (isoComma u v).Hom p q}
    (hα : f.α = g.α) (hβ : f.β = g.β) : f = g := by
  cases f; cases g; dsimp only at hα hβ; subst hα; subst hβ; rfl

/-- First projection functor `isoComma u v → A`. -/
def isoCommaFst {A B C : Grpd} (u : GrpdFunctor A C) (v : GrpdFunctor B C) :
    GrpdFunctor (isoComma u v) A where
  onObj := fun p => p.a
  onHom := fun f => f.α
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- Second projection functor `isoComma u v → B`. -/
def isoCommaSnd {A B C : Grpd} (u : GrpdFunctor A C) (v : GrpdFunctor B C) :
    GrpdFunctor (isoComma u v) B where
  onObj := fun p => p.b
  onHom := fun f => f.β
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- First component of `eqToHom` in an iso-comma groupoid. -/
theorem isoComma_eqToHom_α {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {x y : (isoComma u v).Obj} (h : x = y) :
    (isoCommaFst u v).onHom (Grpd.eqToHom h) = Grpd.eqToHom (congrArg (isoCommaFst u v).onObj h) := by
  cases h; rfl

/-- Second component of `eqToHom` in an iso-comma groupoid. -/
theorem isoComma_eqToHom_β {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {x y : (isoComma u v).Obj} (h : x = y) :
    (isoCommaSnd u v).onHom (Grpd.eqToHom h) = Grpd.eqToHom (congrArg (isoCommaSnd u v).onObj h) := by
  cases h; rfl

/-- Action on morphisms of equal groupoid functors commutes with `eqToHom`. -/
theorem grpdFunctor_eq_hom {A B : Grpd} {F G : GrpdFunctor A B} (h : F = G)
    {x y : A.Obj} (φ : A.Hom x y) :
    B.comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj h) y)) (F.onHom φ) =
    B.comp (G.onHom φ) (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj h) x)) := by
  cases h; simp only [grpd_eqToHom_self, B.id_comp, B.comp_id]

/-- Value of `MonoFin.cast` on indices. -/
theorem monoFin_cast_fn {a b a' b' : Nat} (ha : a = a') (hb : b = b') (f : MonoFin a b)
    (i : Fin (a' + 1)) :
    ((MonoFin.cast ha hb f).fn i).val = (f.fn (i.cast (by rw [ha]))).val := by
  subst ha; subst hb; rfl

/-- The identity functor on any groupoid is an equivalence. -/
theorem id_isGrpdEquiv (A : Grpd) : IsGrpdEquiv (GrpdFunctor.id A) :=
  ⟨fun _ _ h => h, fun g => ⟨g, rfl⟩, fun x => ⟨x, ⟨A.id x⟩⟩⟩

/-- Functor extensionality for groupoid functors with equal object maps. -/
theorem grpdFunctor_ext {A B : Grpd} {F G : GrpdFunctor A B}
    (hObj : ∀ x, F.onObj x = G.onObj x)
    (hHom : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (Grpd.eqToHom (hObj y)) (F.onHom f) = B.comp (G.onHom f) (Grpd.eqToHom (hObj x))) :
    F = G := by
  cases F with
  | mk FObj FHom FId FComp =>
    cases G with
    | mk GObj GHom GId GComp =>
      dsimp only at hObj hHom
      have hFun : FObj = GObj := funext hObj
      subst hFun
      have hHomEq : @FHom = @GHom := by
        funext x y f
        have h := hHom f
        rw [grpd_eqToHom_self, grpd_eqToHom_self, B.id_comp, B.comp_id] at h
        exact h
      subst hHomEq
      rfl


/-- Value of `MonoFin.cast` on `MonoFin.id`. -/
theorem monoFin_cast_id_fn {a b c : Nat} (ha : a = b) (hb : a = c) (i : Fin (b + 1)) :
    ((MonoFin.cast ha hb (MonoFin.id a)).fn i).val = i.val := by
  subst ha; subst hb; rfl

/-- Two iso-comma objects whose gluing maps are `eqToHom` are equal whenever their `a` and `b` fields are equal. -/
theorem isoCommaObj_eq_of_eqToHom {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {a1 a2 : A.Obj} {b1 b2 : B.Obj}
    (ha : a1 = a2) (hb : b1 = b2)
    (h1 : u.onObj a1 = v.onObj b1) (h2 : u.onObj a2 = v.onObj b2) :
    ({ a := a1, b := b1, γ := Grpd.eqToHom h1 } : IsoCommaObj u v) =
    { a := a2, b := b2, γ := Grpd.eqToHom h2 } := by
  subst ha; subst hb; rfl

/-- Sandwiching a morphism with self-`eqToHom`s is trivial. -/
theorem grpd_eqToHom_sandwich {G : Grpd} {x y : G.Obj} (hx : x = x) (hy : y = y) (f : G.Hom x y) :
    G.comp (Grpd.eqToHom hy) f = G.comp f (Grpd.eqToHom hx) := by
  rw [grpd_eqToHom_self, grpd_eqToHom_self, G.id_comp, G.comp_id]

/-- Sandwiching with `eqToHom` in `invSubgrpd C` agrees with `C.obj 1`. -/
theorem invSubgrpd_eqToHom_sandwich {C : SimpGrpd}
    {x1 x2 y1 y2 : (invSubgrpd C).Obj}
    (hx : x1 = x2) (hy : y1 = y2)
    (hx' : x1.val = x2.val) (hy' : y1.val = y2.val)
    (f : (invSubgrpd C).Hom x2 y1) :
    @Eq ((invSubgrpd C).Hom x1 y2)
      ((C.obj 1).comp (Grpd.eqToHom hy') ((C.obj 1).comp f (Grpd.eqToHom hx')))
      ((invSubgrpd C).comp (Grpd.eqToHom hy) ((invSubgrpd C).comp f (Grpd.eqToHom hx))) := by
  cases hx; cases hy; rfl

/-- Any two composites of casted identity maps in `MonoFin` with the same domain and codomain are equal. -/
theorem monoFin_cast_id_comp_id {a1 a2 a3 a4 b1 b2 b3 b4 : Nat}
    (h1 : a1 = b2) (h2 : a1 = b3) (h3 : a2 = b1) (h4 : a2 = b2)
    (h5 : a3 = b4) (h6 : a3 = b3) (h7 : a4 = b1) (h8 : a4 = b4) :
    MonoFin.comp (MonoFin.cast h1 h2 (MonoFin.id a1)) (MonoFin.cast h3 h4 (MonoFin.id a2)) =
    MonoFin.comp (MonoFin.cast h5 h6 (MonoFin.id a3)) (MonoFin.cast h7 h8 (MonoFin.id a4)) := by
  subst h1; subst h2; subst h3; subst h5; subst h7; subst h6; subst h8; rfl

/-- Commuting `MonoFin.cast` of a morphism with `MonoFin.cast` of `MonoFin.id`. -/
theorem monoFin_cast_id_comm {a b a1 b1 a2 b2 c1 c2 : Nat}
    (h1 : a = a1) (h2 : b = b1) (h3 : a = a2) (h4 : b = b2)
    (hc1 : c1 = a1) (hc2 : c1 = a2) (hd1 : c2 = b1) (hd2 : c2 = b2)
    (f : MonoFin a b) :
    MonoFin.comp (MonoFin.cast h3 h4 f) (MonoFin.cast hc1 hc2 (MonoFin.id c1)) =
    MonoFin.comp (MonoFin.cast hd1 hd2 (MonoFin.id c2)) (MonoFin.cast h1 h2 f) := by
  subst h1; subst h2; subst h3; subst h4; subst hc1; subst hd1; rfl

/-- Action of `isoCommaMap` on an object whose gluing map is `eqToHom`, followed by object equalities. -/
theorem isoCommaMap_onObj_eqToHom {A B C A' B' C' : Grpd}
    {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {u' : GrpdFunctor A' C'} {v' : GrpdFunctor B' C'}
    (fA : GrpdFunctor A A') (fB : GrpdFunctor B B') (fC : GrpdFunctor C C')
    (hu : GrpdFunctor.comp u' fA = GrpdFunctor.comp fC u)
    (hv : GrpdFunctor.comp v' fB = GrpdFunctor.comp fC v)
    {a : A.Obj} {b : B.Obj} (hγ : u.onObj a = v.onObj b)
    {a' : A'.Obj} {b' : B'.Obj} (ha : fA.onObj a = a') (hb : fB.onObj b = b')
    (hγ' : u'.onObj a' = v'.onObj b') :
    (isoCommaMap fA fB fC hu hv).onObj { a := a, b := b, γ := Grpd.eqToHom hγ } =
    { a := a', b := b', γ := Grpd.eqToHom hγ' } := by
  dsimp only [isoCommaMap]
  rw [functor_onHom_eqToHom fC, grpd_eqToHom_trans, grpd_eqToHom_trans]
  exact isoCommaObj_eq_of_eqToHom ha hb _ _

theorem grpdFunctor_ext_isoComma {X A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {F G : GrpdFunctor X (isoComma u v)}
    (hObj : ∀ x, F.onObj x = G.onObj x)
    (hα : ∀ {x y : X.Obj} (f : X.Hom x y),
      A.comp (Grpd.eqToHom (congrArg (isoCommaFst u v).onObj (hObj y))) ((isoCommaFst u v).onHom (F.onHom f)) =
      A.comp ((isoCommaFst u v).onHom (G.onHom f)) (Grpd.eqToHom (congrArg (isoCommaFst u v).onObj (hObj x))))
    (hβ : ∀ {x y : X.Obj} (f : X.Hom x y),
      B.comp (Grpd.eqToHom (congrArg (isoCommaSnd u v).onObj (hObj y))) ((isoCommaSnd u v).onHom (F.onHom f)) =
      B.comp ((isoCommaSnd u v).onHom (G.onHom f)) (Grpd.eqToHom (congrArg (isoCommaSnd u v).onObj (hObj x)))) :
    F = G := by
  apply grpdFunctor_ext hObj
  intro x y f
  apply isoCommaHom_ext
  · have h1 := isoComma_eqToHom_α (hObj y)
    have h2 := isoComma_eqToHom_α (hObj x)
    exact Eq.trans (congrArg (fun g => A.comp g ((isoCommaFst u v).onHom (F.onHom f))) h1)
      (Eq.trans (hα f) (congrArg (fun g => A.comp ((isoCommaFst u v).onHom (G.onHom f)) g) h2.symm))
  · have h1 := isoComma_eqToHom_β (hObj y)
    have h2 := isoComma_eqToHom_β (hObj x)
    exact Eq.trans (congrArg (fun g => B.comp g ((isoCommaSnd u v).onHom (F.onHom f))) h1)
      (Eq.trans (hβ f) (congrArg (fun g => B.comp ((isoCommaSnd u v).onHom (G.onHom f)) g) h2.symm))

theorem isoCommaMap_id {A B C : Grpd} {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    (fA : GrpdFunctor A A) (fB : GrpdFunctor B B) (fC : GrpdFunctor C C)
    (hA : fA = GrpdFunctor.id A) (hB : fB = GrpdFunctor.id B) (hC : fC = GrpdFunctor.id C)
    (hu : GrpdFunctor.comp u fA = GrpdFunctor.comp fC u)
    (hv : GrpdFunctor.comp v fB = GrpdFunctor.comp fC v) :
    isoCommaMap fA fB fC hu hv = GrpdFunctor.id (isoComma u v) := by
  subst hA; subst hB; subst hC
  have hObj : ∀ p : (isoComma u v).Obj, (isoCommaMap (GrpdFunctor.id A) (GrpdFunctor.id B)
      (GrpdFunctor.id C) hu hv).onObj p = p := by
    intro p; cases p with
    | mk pa pb pγ =>
      dsimp only [isoCommaMap, GrpdFunctor.id]
      apply congrArg (IsoCommaObj.mk pa pb)
      simp only [grpd_eqToHom_self, C.id_comp, C.comp_id]
  apply grpdFunctor_ext_isoComma hObj
  · intro p q φ; exact grpd_eqToHom_sandwich _ _ φ.α
  · intro p q φ; exact grpd_eqToHom_sandwich _ _ φ.β

theorem isoCommaMap_comp {A B C A1 B1 C1 A2 B2 C2 : Grpd}
    {u : GrpdFunctor A C} {v : GrpdFunctor B C}
    {u1 : GrpdFunctor A1 C1} {v1 : GrpdFunctor B1 C1}
    {u2 : GrpdFunctor A2 C2} {v2 : GrpdFunctor B2 C2}
    (gA : GrpdFunctor A1 A2) (gB : GrpdFunctor B1 B2) (gC : GrpdFunctor C1 C2)
    (fA : GrpdFunctor A A1) (fB : GrpdFunctor B B1) (fC : GrpdFunctor C C1)
    (hA : GrpdFunctor A A2) (hB : GrpdFunctor B B2) (hC : GrpdFunctor C C2)
    (eA : hA = GrpdFunctor.comp gA fA) (eB : hB = GrpdFunctor.comp gB fB) (eC : hC = GrpdFunctor.comp gC fC)
    (hu1 : GrpdFunctor.comp u1 fA = GrpdFunctor.comp fC u)
    (hv1 : GrpdFunctor.comp v1 fB = GrpdFunctor.comp fC v)
    (hu2 : GrpdFunctor.comp u2 gA = GrpdFunctor.comp gC u1)
    (hv2 : GrpdFunctor.comp v2 gB = GrpdFunctor.comp gC v1)
    (hu3 : GrpdFunctor.comp u2 hA = GrpdFunctor.comp hC u)
    (hv3 : GrpdFunctor.comp v2 hB = GrpdFunctor.comp hC v) :
    isoCommaMap hA hB hC hu3 hv3 =
      GrpdFunctor.comp (isoCommaMap gA gB gC hu2 hv2) (isoCommaMap fA fB fC hu1 hv1) := by
  subst eA; subst eB; subst eC
  have hObj : ∀ p : (isoComma u v).Obj,
      (isoCommaMap (gA.comp fA) (gB.comp fB) (gC.comp fC) hu3 hv3).onObj p =
      ((isoCommaMap gA gB gC hu2 hv2).comp (isoCommaMap fA fB fC hu1 hv1)).onObj p := by
    intro p
    dsimp only [isoCommaMap, GrpdFunctor.comp]
    apply congrArg (IsoCommaObj.mk _ _)
    rw [gC.onComp, gC.onComp, functor_onHom_eqToHom gC, functor_onHom_eqToHom gC]
    simp only [C2.comp_assoc, grpd_eqToHom_trans]
    rw [← C2.comp_assoc (C2.comp (Grpd.eqToHom _) (gC.onHom (fC.onHom p.γ))), grpd_eqToHom_trans]
  apply grpdFunctor_ext_isoComma hObj
  · intro p q φ; exact grpd_eqToHom_sandwich _ _ (gA.onHom (fA.onHom φ.α))
  · intro p q φ; exact grpd_eqToHom_sandwich _ _ (gB.onHom (fB.onHom φ.β))

/-- Iso-comma (homotopy pullback) of two morphisms of simplicial groupoids `u : A → C`, `v : B → C`. -/
def isoCommaSimpGrpd {A B C : SimpGrpd} (u : SimpGrpdMap A C) (v : SimpGrpdMap B C) : SimpGrpd where
  obj := fun k => isoComma (u.level k) (v.level k)
  map := fun f => isoCommaMap (A.map f) (B.map f) (C.map f) (u.nat f).symm (v.nat f).symm
  map_id := fun k => isoCommaMap_id _ _ _ (A.map_id k) (B.map_id k) (C.map_id k) _ _
  map_comp := fun g f =>
    isoCommaMap_comp (A.map f) (B.map f) (C.map f) (A.map g) (B.map g) (C.map g)
      (A.map (MonoFin.comp g f)) (B.map (MonoFin.comp g f)) (C.map (MonoFin.comp g f))
      (A.map_comp g f) (B.map_comp g f) (C.map_comp g f) _ _ _ _ _ _

/-- First projection `isoCommaSimpGrpd u v → A`. -/
def isoCommaSimpGrpd_fst {A B C : SimpGrpd} (u : SimpGrpdMap A C) (v : SimpGrpdMap B C) :
    SimpGrpdMap (isoCommaSimpGrpd u v) A where
  level := fun k => isoCommaFst (u.level k) (v.level k)
  nat := fun _ => rfl

/-- Second projection `isoCommaSimpGrpd u v → B`. -/
def isoCommaSimpGrpd_snd {A B C : SimpGrpd} (u : SimpGrpdMap A C) (v : SimpGrpdMap B C) :
    SimpGrpdMap (isoCommaSimpGrpd u v) B where
  level := fun k => isoCommaSnd (u.level k) (v.level k)
  nat := fun _ => rfl

/-- **Pullback stability of completeness**: the homotopy pullback of complete simplicial groupoids is complete. -/
theorem isComplete_isoComma {A B C : SimpGrpd} (u : SimpGrpdMap A C) (v : SimpGrpdMap B C)
    (hA : IsComplete A) (hB : IsComplete B) (hC : IsComplete C) :
    IsComplete (isoCommaSimpGrpd u v) := by
  let P := isoCommaSimpGrpd u v
  let fst := isoCommaSimpGrpd_fst u v
  let snd := isoCommaSimpGrpd_snd u v
  have hu : GrpdFunctor.comp u.onInv (s0ToInv A) = GrpdFunctor.comp (s0ToInv C) (u.level 0) := by
    have hraw : GrpdFunctor.comp (u.level 1) A.s0 = GrpdFunctor.comp C.s0 (u.level 0) :=
      (u.nat (MonoFin.constZero 1)).symm
    have hObj : ∀ x : (A.obj 0).Obj,
        (u.onInv.comp (s0ToInv A)).onObj x = ((s0ToInv C).comp (u.level 0)).onObj x :=
      fun x => Subtype.ext (congrFun (congrArg GrpdFunctor.onObj hraw) x)
    apply grpdFunctor_ext hObj
    intro x y φ
    have hsub : ∀ {p q : (invSubgrpd C).Obj} (h : p = q),
        (@Grpd.eqToHom (invSubgrpd C) p q h : (C.obj 1).Hom p.val q.val) = Grpd.eqToHom (congrArg Subtype.val h) := by
      intro p q h; cases h; rfl
    change (C.obj 1).comp (@Grpd.eqToHom (invSubgrpd C) _ _ (hObj y)) ((u.level 1).onHom (A.s0.onHom φ)) =
      (C.obj 1).comp (C.s0.onHom ((u.level 0).onHom φ)) (@Grpd.eqToHom (invSubgrpd C) _ _ (hObj x))
    rw [hsub, hsub]
    exact grpdFunctor_eq_hom hraw φ
  have hv : GrpdFunctor.comp v.onInv (s0ToInv B) = GrpdFunctor.comp (s0ToInv C) (v.level 0) := by
    have hraw : GrpdFunctor.comp (v.level 1) B.s0 = GrpdFunctor.comp C.s0 (v.level 0) :=
      (v.nat (MonoFin.constZero 1)).symm
    have hObj : ∀ x : (B.obj 0).Obj,
        (v.onInv.comp (s0ToInv B)).onObj x = ((s0ToInv C).comp (v.level 0)).onObj x :=
      fun x => Subtype.ext (congrFun (congrArg GrpdFunctor.onObj hraw) x)
    apply grpdFunctor_ext hObj
    intro x y φ
    have hsub : ∀ {p q : (invSubgrpd C).Obj} (h : p = q),
        (@Grpd.eqToHom (invSubgrpd C) p q h : (C.obj 1).Hom p.val q.val) = Grpd.eqToHom (congrArg Subtype.val h) := by
      intro p q h; cases h; rfl
    change (C.obj 1).comp (@Grpd.eqToHom (invSubgrpd C) _ _ (hObj y)) ((v.level 1).onHom (B.s0.onHom φ)) =
      (C.obj 1).comp (C.s0.onHom ((v.level 0).onHom φ)) (@Grpd.eqToHom (invSubgrpd C) _ _ (hObj x))
    rw [hsub, hsub]
    exact grpdFunctor_eq_hom hraw φ
  let M := isoCommaMap (s0ToInv A) (s0ToInv B) (s0ToInv C) hu hv
  have hM : IsGrpdEquiv M := isoCommaMap_isGrpdEquiv (s0ToInv A) (s0ToInv B) (s0ToInv C) hu hv hA hB hC
  let incl : GrpdFunctor (invSubgrpd P) (isoComma u.onInv v.onInv) :=
    { onObj := fun p =>
        { a := ⟨p.val.a, fst.preserves_IsH1Inv p.property⟩
          b := ⟨p.val.b, snd.preserves_IsH1Inv p.property⟩
          γ := p.val.γ }
      onHom := fun φ => { α := φ.α, β := φ.β, comm := φ.comm }
      onId := fun _ => rfl
      onComp := fun _ _ => rfl }
  have hcomp : GrpdFunctor.comp incl (s0ToInv P) = M := by
    have hObj : ∀ p : (P.obj 0).Obj, (incl.comp (s0ToInv P)).onObj p = M.onObj p := by
      intro p; cases p with
      | mk pa pb pγ =>
        dsimp only [GrpdFunctor.comp, incl, s0ToInv, M, isoCommaMap, P, isoCommaSimpGrpd, SimpGrpd.s0]
        apply congrArg (IsoCommaObj.mk _ _)
        exact invSubgrpd_eqToHom_sandwich
          (x1 := u.onInv.onObj ((s0ToInv A).onObj pa))
          (x2 := (s0ToInv C).onObj ((u.level 0).onObj pa))
          (y1 := (s0ToInv C).onObj ((v.level 0).onObj pb))
          (y2 := v.onInv.onObj ((s0ToInv B).onObj pb))
          _ _ _ _ ((s0ToInv C).onHom pγ)
    apply grpdFunctor_ext_isoComma (X := isoComma (u.level 0) (v.level 0)) hObj
    · intro p q φ; exact grpd_eqToHom_sandwich (G := invSubgrpd A) _ _ ((s0ToInv A).onHom φ.α)
    · intro p q φ; exact grpd_eqToHom_sandwich (G := invSubgrpd B) _ _ ((s0ToInv B).onHom φ.β)
  have hIncl : IsGrpdEquiv incl := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q φ1 φ2 h
      apply isoCommaHom_ext
      · exact congrArg (isoCommaFst u.onInv v.onInv).onHom h
      · exact congrArg (isoCommaSnd u.onInv v.onInv).onHom h
    · intro p q ψ
      exact ⟨{ α := ψ.α, β := ψ.β, comm := ψ.comm }, rfl⟩
    · intro q
      rcases hM.2.2 q with ⟨p, ⟨γ⟩⟩
      rw [← hcomp] at γ
      exact ⟨(s0ToInv P).onObj p, ⟨γ⟩⟩
  rw [← hcomp] at hM
  exact equiv_of_comp_right hIncl hM

/-! ## Section B.2: Inductive Segal Step & Part 1 (`{0, 1}` Binary Reduction) -/

/-- The single-step Segal map `Y_{j+2} → Y_{j+1} ×^h_{Y_0} Y_1`. -/
def segalStep (Y : SimpGrpd) (j : Nat) :
    GrpdFunctor (Y.obj (j + 2))
      (isoComma (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))) Y.d1) where
  onObj := fun σ =>
    { a := (Y.map (MonoFin.initSeg (j + 1))).onObj σ
      b := (Y.map (MonoFin.lastEdge (j + 1))).onObj σ
      γ := Grpd.eqToHom (by
        change (GrpdFunctor.comp (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))))
            (Y.map (MonoFin.initSeg (j + 1)))).onObj σ =
          (GrpdFunctor.comp Y.d1 (Y.map (MonoFin.lastEdge (j + 1)))).onObj σ
        rw [SimpGrpd.d1, ← Y.map_comp, ← Y.map_comp]
        have hm : MonoFin.comp (MonoFin.initSeg (j + 1)) (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))) =
            MonoFin.comp (MonoFin.lastEdge (j + 1)) MonoFin.δ1_1 := by
          apply monoFin_ext; intro i
          exact Fin.ext (by simp [MonoFin.comp, MonoFin.initSeg, MonoFin.vertex, MonoFin.lastEdge, MonoFin.δ1_1])
        rw [hm]) }
  onHom := fun {σ τ} φ =>
    { α := (Y.map (MonoFin.initSeg (j + 1))).onHom φ
      β := (Y.map (MonoFin.lastEdge (j + 1))).onHom φ
      comm := by
        have hfun : GrpdFunctor.comp (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))))
            (Y.map (MonoFin.initSeg (j + 1))) =
            GrpdFunctor.comp Y.d1 (Y.map (MonoFin.lastEdge (j + 1))) := by
          rw [SimpGrpd.d1, ← Y.map_comp, ← Y.map_comp]
          have hm : MonoFin.comp (MonoFin.initSeg (j + 1)) (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))) =
              MonoFin.comp (MonoFin.lastEdge (j + 1)) MonoFin.δ1_1 := by
            apply monoFin_ext; intro i
            exact Fin.ext (by simp [MonoFin.comp, MonoFin.initSeg, MonoFin.vertex, MonoFin.lastEdge, MonoFin.δ1_1])
          rw [hm]
        exact (grpdFunctor_eq_hom hfun φ).symm }
  onId := fun σ => by
    apply isoCommaHom_ext
    · exact (Y.map (MonoFin.initSeg (j + 1))).onId σ
    · exact (Y.map (MonoFin.lastEdge (j + 1))).onId σ
  onComp := fun g f => by
    apply isoCommaHom_ext
    · exact (Y.map (MonoFin.initSeg (j + 1))).onComp g f
    · exact (Y.map (MonoFin.lastEdge (j + 1))).onComp g f

/-- The last-vertex projection `segalTarget Y (j + 1) → Y_0` commutes strictly with `segalMap Y (j + 1)`. -/
theorem segalTargetPair_snd_comp_segalMap (Y : SimpGrpd) (j : Nat) :
    GrpdFunctor.comp (segalTargetPair Y j).snd (segalMap Y (j + 1)) =
    Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))) := by
  cases j with
  | zero =>
    change GrpdFunctor.comp Y.d0 (GrpdFunctor.id (Y.obj 1)) = Y.map (MonoFin.vertex (⟨1, by omega⟩ : Fin 2))
    rw [SimpGrpd.d0]
    have hcomp_id : GrpdFunctor.comp (Y.map MonoFin.δ0_1) (GrpdFunctor.id (Y.obj 1)) = Y.map MonoFin.δ0_1 := rfl
    rw [hcomp_id]
    congr 1
  | succ k =>
    change GrpdFunctor.comp Y.d0 (Y.map (MonoFin.lastEdge (k + 1))) =
      Y.map (MonoFin.vertex (⟨k + 2, by omega⟩ : Fin (k + 3)))
    rw [SimpGrpd.d0, ← Y.map_comp]
    congr 1

/-- For any Segal space `Y` and any `j : Nat`, `segalStep Y j` is an equivalence of groupoids. -/
theorem segalStep_isGrpdEquiv {Y : SimpGrpd} (hY : IsSegal Y) (j : Nat) :
    IsGrpdEquiv (segalStep Y j) := by
  have h1 : IsGrpdEquiv (segalMap Y (j + 1)) := by
    cases j with
    | zero => exact id_isGrpdEquiv (Y.obj 1)
    | succ k => exact hY (k + 2)
  have h2 : IsGrpdEquiv (segalMap Y (j + 2)) := hY (j + 2)
  let M : GrpdFunctor
      (isoComma (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))) Y.d1)
      (segalTarget Y (j + 2)) :=
    isoCommaMap (v := Y.d1) (v' := Y.d1)
      (segalMap Y (j + 1)) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
      (segalTargetPair_snd_comp_segalMap Y j) rfl
  have hM : IsGrpdEquiv M :=
    isoCommaMap_isGrpdEquiv (v := Y.d1) (v' := Y.d1)
      (segalMap Y (j + 1)) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
      (segalTargetPair_snd_comp_segalMap Y j) rfl
      h1 (id_isGrpdEquiv (Y.obj 1)) (id_isGrpdEquiv (Y.obj 0))
  have hcomp : GrpdFunctor.comp M (segalStep Y j) = segalMap Y (j + 2) := by
    have hObj : ∀ σ : (Y.obj (j + 2)).Obj, (M.comp (segalStep Y j)).onObj σ = (segalMap Y (j + 2)).onObj σ := by
      intro σ
      dsimp only [GrpdFunctor.comp, M, isoCommaMap, segalStep, segalMap, GrpdFunctor.id]
      apply congrArg (IsoCommaObj.mk _ _)
      simp only [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp]
      rfl
    apply grpdFunctor_ext_isoComma (u := (segalTargetPair Y j).snd) (v := Y.d1) hObj
    · intro σ τ φ; exact grpd_eqToHom_sandwich (G := segalTarget Y (j + 1)) _ _
        ((segalMap Y (j + 1)).onHom ((Y.map (MonoFin.initSeg (j + 1))).onHom φ))
    · intro σ τ φ; exact grpd_eqToHom_sandwich (G := Y.obj 1) _ _
        ((Y.map (MonoFin.lastEdge (j + 1))).onHom φ)
  rw [← hcomp] at h2
  exact equiv_of_comp_right hM h2

/-- A simplicial map between slices induced by applying a fixed morphism `φ : MonoFin a b`
    in a coordinate `r ≠ m` of an `n`-uple simplicial groupoid `X`. -/
def nSimpCoordMap {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hrm : r ≠ m)
    (idx : Fin n → Nat) {a b : Nat} (φ : MonoFin a b) :
    SimpGrpdMap (X.slice m (updateIdx idx r b)) (X.slice m (updateIdx idx r a)) where
  level := fun k =>
    X.map (α := updateIdx (updateIdx idx r a) m k) (β := updateIdx (updateIdx idx r b) m k) (fun s =>
      if hs : s = r then
        MonoFin.cast
          (by simp [updateIdx, hs, hrm])
          (by simp [updateIdx, hs, hrm])
          φ
      else
        MonoFin.cast rfl (by simp [updateIdx, hs]) (MonoFin.id _))
  nat := fun {p q} f => by
    dsimp only [NSimpGrpd.slice]
    rw [← X.map_comp, ← X.map_comp]
    congr 1; funext s
    by_cases hsr : s = r
    · subst hsr
      have hsm : s ≠ m := hrm
      rw [dif_pos rfl, dif_neg hsm, dif_neg hsm, dif_pos rfl]
      exact monoFin_cast_id_comm _ _ _ _ _ _ _ _ φ
    · by_cases hsm : s = m
      · subst hsm
        rw [dif_neg hsr, dif_pos rfl, dif_pos rfl, dif_neg hsr]
        exact (monoFin_cast_id_comm _ _ _ _ _ _ _ _ f).symm
      · rw [dif_neg hsr, dif_neg hsm, dif_neg hsm, dif_neg hsr]
        exact monoFin_cast_id_comp_id _ _ _ _ _ _ _ _

/-- Helper: `updateIdx (updateIdx idx r c) m k = updateIdx (updateIdx idx m k) r c` when `r ≠ m`. -/
theorem updateIdx_comm {n : Nat} (idx : Fin n → Nat) {r m : Fin n} (hrm : r ≠ m) (c k : Nat) :
    updateIdx (updateIdx idx r c) m k = updateIdx (updateIdx idx m k) r c := by
  funext s
  by_cases hsm : s = m
  · subst hsm; simp [updateIdx, hrm.symm]
  · by_cases hsr : s = r
    · subst hsr; simp [updateIdx, hsm]
    · simp [updateIdx, hsm, hsr]

/-- Transport of `IsGrpdEquiv` along `updateIdx_comm` for the `r`-th Segal step. -/
theorem segalStep_transport {n : Nat} (X : NSimpGrpd n) (r : Fin n) (idx0 : Fin n → Nat) (j : Nat)
    (hSeg : IsGrpdEquiv (segalStep (X.slice r idx0) j))
    {α0 α1 α2 α3 : Fin n → Nat}
    (e0 : α0 = updateIdx idx0 r 0) (e1 : α1 = updateIdx idx0 r 1)
    (e2 : α2 = updateIdx idx0 r (j + 1)) (e3 : α3 = updateIdx idx0 r (j + 2))
    (fu : ∀ s, MonoFin (α0 s) (α2 s))
    (fv : ∀ s, MonoFin (α0 s) (α1 s))
    (fpA : ∀ s, MonoFin (α2 s) (α3 s))
    (fpB : ∀ s, MonoFin (α1 s) (α3 s))
    (hsq : GrpdFunctor.comp (X.map fu) (X.map fpA) = GrpdFunctor.comp (X.map fv) (X.map fpB))
    (hfu : ∀ s (i : Fin (α0 s + 1)), ((fu s).fn i).val = if s = r then j + 1 else i.val)
    (hfv : ∀ s (i : Fin (α0 s + 1)), ((fv s).fn i).val = if s = r then 0 else i.val)
    (hfpA : ∀ s (i : Fin (α2 s + 1)), ((fpA s).fn i).val = i.val)
    (hfpB : ∀ s (i : Fin (α1 s + 1)), ((fpB s).fn i).val = if s = r then j + 1 + i.val else i.val) :
    IsGrpdEquiv ({
      onObj := fun σ =>
        { a := (X.map fpA).onObj σ
          b := (X.map fpB).onObj σ
          γ := Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hsq) σ) }
      onHom := fun {σ τ} φ =>
        { α := (X.map fpA).onHom φ
          β := (X.map fpB).onHom φ
          comm := (grpdFunctor_eq_hom hsq φ).symm }
      onId := fun σ => by apply isoCommaHom_ext; exact (X.map fpA).onId σ; exact (X.map fpB).onId σ
      onComp := fun g f => by apply isoCommaHom_ext; exact (X.map fpA).onComp g f; exact (X.map fpB).onComp g f
    } : GrpdFunctor (X.obj α3) (isoComma (X.map fu) (X.map fv))) := by
  subst e0; subst e1; subst e2; subst e3
  have efu : fu = (fun s => if hs : s = r then
      MonoFin.cast (if_pos hs).symm (if_pos hs).symm (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))
    else MonoFin.cast (if_neg hs).symm (if_neg hs).symm (MonoFin.id (idx0 s))) := by
    funext s; apply monoFin_ext; intro i; apply Fin.ext
    rw [hfu s i]; dsimp only [updateIdx] at i ⊢
    by_cases hs : s = r
    · rw [if_pos hs, dif_pos hs, monoFin_cast_fn]; rfl
    · rw [if_neg hs, dif_neg hs, monoFin_cast_id_fn]
  have efv : fv = (fun s => if hs : s = r then
      MonoFin.cast (if_pos hs).symm (if_pos hs).symm MonoFin.δ1_1
    else MonoFin.cast (if_neg hs).symm (if_neg hs).symm (MonoFin.id (idx0 s))) := by
    funext s; apply monoFin_ext; intro i; apply Fin.ext
    rw [hfv s i]; dsimp only [updateIdx] at i ⊢
    by_cases hs : s = r
    · rw [if_pos hs, dif_pos hs, monoFin_cast_fn]; rfl
    · rw [if_neg hs, dif_neg hs, monoFin_cast_id_fn]
  have efpA : fpA = (fun s => if hs : s = r then
      MonoFin.cast (if_pos hs).symm (if_pos hs).symm (MonoFin.initSeg (j + 1))
    else MonoFin.cast (if_neg hs).symm (if_neg hs).symm (MonoFin.id (idx0 s))) := by
    funext s; apply monoFin_ext; intro i; apply Fin.ext
    rw [hfpA s i]; dsimp only [updateIdx] at i ⊢
    by_cases hs : s = r
    · rw [dif_pos hs, monoFin_cast_fn]; rfl
    · rw [dif_neg hs, monoFin_cast_id_fn]
  have efpB : fpB = (fun s => if hs : s = r then
      MonoFin.cast (if_pos hs).symm (if_pos hs).symm (MonoFin.lastEdge (j + 1))
    else MonoFin.cast (if_neg hs).symm (if_neg hs).symm (MonoFin.id (idx0 s))) := by
    funext s; apply monoFin_ext; intro i; apply Fin.ext
    rw [hfpB s i]; dsimp only [updateIdx] at i ⊢
    by_cases hs : s = r
    · rw [if_pos hs, dif_pos hs, monoFin_cast_fn]
      dsimp only [MonoFin.lastEdge]
      have hi : i.val < 2 := by
        have hlt := i.isLt; simp only [hs, ↓reduceIte] at hlt; exact hlt
      split <;> rename_i hzero
      · simp only [Fin.val_cast] at hzero; simp only [hzero]
      · simp only [Fin.val_cast] at hzero; simp only; omega
    · rw [if_neg hs, dif_neg hs, monoFin_cast_id_fn]
  subst efu; subst efv; subst efpA; subst efpB
  exact hSeg

/-- Excess measure `∑_{r ≠ m} (idx r - 1)` for strong induction in Part 1. -/
def excessTerm {n : Nat} (m : Fin n) (idx : Fin n → Nat) (r : Fin n) : Nat :=
  if r = m then 0 else idx r - 1

def excessAux {n : Nat} (m : Fin n) (idx : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => excessAux m idx k (Nat.le_of_succ_le hk) + excessTerm m idx ⟨k, hk⟩

def excess {n : Nat} (m : Fin n) (idx : Fin n → Nat) : Nat :=
  excessAux m idx n (Nat.le_refl n)

theorem excessAux_zero_iff {n : Nat} (m : Fin n) (idx : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      excessAux m idx k hk = 0 ↔ ∀ (r : Fin n), r.val < k → r ≠ m → idx r = 0 ∨ idx r = 1
  | 0, _ => by
      constructor
      · intro _ r hr; omega
      · intro _; rfl
  | k + 1, hk => by
      dsimp only [excessAux]
      rw [Nat.add_eq_zero_iff, excessAux_zero_iff m idx k (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨hprev, hlast⟩ r hr hrm
        by_cases hlt : r.val < k
        · exact hprev r hlt hrm
        · have heq : r = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          subst heq
          dsimp only [excessTerm] at hlast
          rw [if_neg hrm] at hlast
          omega
      · intro hall
        refine ⟨fun r hr hrm => hall r (by omega) hrm, ?_⟩
        dsimp only [excessTerm]
        by_cases hkm : (⟨k, hk⟩ : Fin n) = m
        · rw [if_pos hkm]
        · rw [if_neg hkm]
          have h := hall ⟨k, hk⟩ (by dsimp only; omega) hkm
          omega

theorem exists_ge_two_of_excess_pos {n : Nat} (m : Fin n) (idx : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      0 < excessAux m idx k hk → ∃ r : Fin n, r.val < k ∧ r ≠ m ∧ 2 ≤ idx r
  | 0, _, h => by dsimp only [excessAux] at h; omega
  | k + 1, hk, h => by
      dsimp only [excessAux] at h
      by_cases hlast : 0 < excessTerm m idx ⟨k, hk⟩
      · refine ⟨⟨k, hk⟩, by dsimp only; omega, ?_, ?_⟩
        · intro heq; dsimp only [excessTerm] at hlast; rw [if_pos heq] at hlast; omega
        · dsimp only [excessTerm] at hlast
          by_cases heq : (⟨k, hk⟩ : Fin n) = m
          · rw [if_pos heq] at hlast; omega
          · rw [if_neg heq] at hlast; omega
      · have hprev : 0 < excessAux m idx k (Nat.le_of_succ_le hk) := by omega
        rcases exists_ge_two_of_excess_pos m idx k (Nat.le_of_succ_le hk) hprev with ⟨r, hr, hrm, hge⟩
        exact ⟨r, by omega, hrm, hge⟩

theorem excessAux_update_lt {n : Nat} (m r : Fin n) (hrm : r ≠ m) (idx : Fin n → Nat)
    (c : Nat) (hc : c < idx r) (hge : 2 ≤ idx r) :
    ∀ (k : Nat) (hk : k ≤ n),
      (r.val < k → excessAux m (updateIdx idx r c) k hk < excessAux m idx k hk) ∧
      (¬ r.val < k → excessAux m (updateIdx idx r c) k hk = excessAux m idx k hk)
  | 0, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, hk => by
      have ih := excessAux_update_lt m r hrm idx c hc hge k (Nat.le_of_succ_le hk)
      dsimp only [excessAux]
      constructor
      · intro hrk
        by_cases hlt : r.val < k
        · have hterm : excessTerm m (updateIdx idx r c) ⟨k, hk⟩ = excessTerm m idx ⟨k, hk⟩ := by
            have hne : (⟨k, hk⟩ : Fin n) ≠ r := fun heq => by
              have hval := congrArg Fin.val heq; dsimp only at hval; omega
            simp [excessTerm, updateIdx, hne]
          rw [hterm]
          exact Nat.add_lt_add_right (ih.1 hlt) _
        · have heq : r = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          have hprev := ih.2 hlt
          rw [hprev, ← heq]
          have hterm : excessTerm m (updateIdx idx r c) r < excessTerm m idx r := by
            simp only [excessTerm, updateIdx, if_neg hrm, ↓reduceIte]
            omega
          exact Nat.add_lt_add_left hterm _
      · intro hnot
        have hprev := ih.2 (by omega)
        have hne : (⟨k, hk⟩ : Fin n) ≠ r := fun heq => by
          have hval := congrArg Fin.val heq; dsimp only at hval; omega
        have hterm : excessTerm m (updateIdx idx r c) ⟨k, hk⟩ = excessTerm m idx ⟨k, hk⟩ := by
          simp [excessTerm, updateIdx, hne]
        rw [hprev, hterm]

/-- **Part 1 (Expectation 1)**: In an `n`-uple Segal space, completeness holds in all indices
    iff it holds whenever all fixed indices are `0` or `1`. -/
theorem part1_binary_reduction {n : Nat} (X : NSimpGrpd n) (hX : IsNUpleSegal X) :
    IsCompleteNUple X ↔
      ∀ (m : Fin n) (idx : Fin n → Nat),
        (∀ r : Fin n, r ≠ m → idx r = 0 ∨ idx r = 1) →
        IsComplete (X.slice m idx) := by
  constructor
  · intro hAll m idx _; exact hAll m idx
  · intro hBin m idx
    suffices hStrong : ∀ (N : Nat) (idx : Fin n → Nat), excess m idx ≤ N → IsComplete (X.slice m idx) from
      hStrong (excess m idx) idx (Nat.le_refl _)
    intro N
    induction N with
    | zero =>
      intro idx hle
      have h0 : excess m idx = 0 := Nat.le_zero.mp hle
      have h01 : ∀ r : Fin n, r ≠ m → idx r = 0 ∨ idx r = 1 := fun r hrm =>
        (excessAux_zero_iff m idx n (Nat.le_refl n)).mp h0 r r.isLt hrm
      exact hBin m idx h01
    | succ N ih =>
      intro idx hle
      by_cases h0 : excess m idx = 0
      · exact ih idx (by omega)
      · have hpos : 0 < excessAux m idx n (Nat.le_refl n) := Nat.pos_of_ne_zero h0
        rcases exists_ge_two_of_excess_pos m idx n (Nat.le_refl n) hpos with ⟨r, _, hrm, hge⟩
        obtain ⟨j, hj⟩ : ∃ j, idx r = j + 2 := ⟨idx r - 2, by omega⟩
        let idxA := updateIdx idx r (j + 1)
        let idxB := updateIdx idx r 1
        let idxC := updateIdx idx r 0
        have hA : IsComplete (X.slice m idxA) := ih idxA (by
          have hlt := (excessAux_update_lt m r hrm idx (j + 1) (by omega) hge n (Nat.le_refl n)).1 r.isLt
          dsimp only [excess, idxA] at hle ⊢; omega)
        have hB : IsComplete (X.slice m idxB) := ih idxB (by
          have hlt := (excessAux_update_lt m r hrm idx 1 (by omega) hge n (Nat.le_refl n)).1 r.isLt
          dsimp only [excess, idxB] at hle ⊢; omega)
        have hC : IsComplete (X.slice m idxC) := ih idxC (by
          have hlt := (excessAux_update_lt m r hrm idx 0 (by omega) hge n (Nat.le_refl n)).1 r.isLt
          dsimp only [excess, idxC] at hle ⊢; omega)
        have hIdxEq : updateIdx idx r (j + 2) = idx := by
          funext s; by_cases hs : s = r
          · subst hs; simp [updateIdx, hj]
          · simp [updateIdx, hs]
        let u : SimpGrpdMap (X.slice m idxA) (X.slice m idxC) :=
          nSimpCoordMap X m r hrm idx (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))
        let v : SimpGrpdMap (X.slice m idxB) (X.slice m idxC) :=
          nSimpCoordMap X m r hrm idx MonoFin.δ1_1
        have hP : IsComplete (isoCommaSimpGrpd u v) := isComplete_isoComma u v hA hB hC
        let pA : SimpGrpdMap (X.slice m (updateIdx idx r (j + 2))) (X.slice m idxA) :=
          nSimpCoordMap X m r hrm idx (MonoFin.initSeg (j + 1))
        let pB : SimpGrpdMap (X.slice m (updateIdx idx r (j + 2))) (X.slice m idxB) :=
          nSimpCoordMap X m r hrm idx (MonoFin.lastEdge (j + 1))
        have hSquare : ∀ k : Nat,
            GrpdFunctor.comp (u.level k) (pA.level k) = GrpdFunctor.comp (v.level k) (pB.level k) := by
          intro k
          change GrpdFunctor.comp (X.map _) (X.map _) = GrpdFunctor.comp (X.map _) (X.map _)
          rw [← X.map_comp, ← X.map_comp]
          congr 1; funext s
          by_cases hsr : s = r
          · subst hsr
            apply monoFin_ext; intro i; apply Fin.ext
            simp only [MonoFin.comp, dite_true, monoFin_cast_fn, MonoFin.initSeg, MonoFin.vertex,
              MonoFin.lastEdge, MonoFin.δ1_1, Fin.val_cast, ↓reduceIte]
          · apply monoFin_ext; intro i; apply Fin.ext
            simp only [MonoFin.comp, dite_false, hsr, monoFin_cast_fn, MonoFin.id, Fin.val_cast]
        let F : SimpGrpdMap (X.slice m (updateIdx idx r (j + 2))) (isoCommaSimpGrpd u v) :=
          { level := fun k =>
              { onObj := fun σ =>
                  { a := (pA.level k).onObj σ
                    b := (pB.level k).onObj σ
                    γ := Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj (hSquare k)) σ) }
                onHom := fun {σ τ} φ =>
                  { α := (pA.level k).onHom φ
                    β := (pB.level k).onHom φ
                    comm := (grpdFunctor_eq_hom (hSquare k) φ).symm }
                onId := fun σ => by
                  apply isoCommaHom_ext
                  · exact (pA.level k).onId σ
                  · exact (pB.level k).onId σ
                onComp := fun g f => by
                  apply isoCommaHom_ext
                  · exact (pA.level k).onComp g f
                  · exact (pB.level k).onComp g f }
            nat := fun {p q} f => by
              have hObj : ∀ σ : ((X.slice m (updateIdx idx r (j + 2))).obj q).Obj,
                  ((isoCommaSimpGrpd u v).map f).onObj
                    ({ a := (pA.level q).onObj σ
                       b := (pB.level q).onObj σ
                       γ := Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj (hSquare q)) σ) } :
                       (isoComma (u.level q) (v.level q)).Obj) =
                  { a := (pA.level p).onObj (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ)
                    b := (pB.level p).onObj (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ)
                    γ := Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj (hSquare p))
                      (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ)) } := by
                intro σ
                have ha : ((X.slice m idxA).map f).onObj ((pA.level q).onObj σ) =
                    (pA.level p).onObj (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ) :=
                  pA.nat_obj f σ
                have hb : ((X.slice m idxB).map f).onObj ((pB.level q).onObj σ) =
                    (pB.level p).onObj (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ) :=
                  pB.nat_obj f σ
                exact isoCommaMap_onObj_eqToHom ((X.slice m idxA).map f) ((X.slice m idxB).map f)
                  ((X.slice m idxC).map f) (u.nat f).symm (v.nat f).symm
                  (congrFun (congrArg GrpdFunctor.onObj (hSquare q)) σ) ha hb
                  (congrFun (congrArg GrpdFunctor.onObj (hSquare p))
                    (((X.slice m (updateIdx idx r (j + 2))).map f).onObj σ))
              apply grpdFunctor_ext_isoComma (u := u.level p) (v := v.level p) hObj
              · intro σ τ φ; exact pA.nat_hom f φ
              · intro σ τ φ; exact pB.nat_hom f φ }
        have hF_equiv : ∀ k : Nat, IsGrpdEquiv (F.level k) := by
          intro k
          exact segalStep_transport X r (updateIdx idx m k) j
            (segalStep_isGrpdEquiv (hX r (updateIdx idx m k)) j)
            (updateIdx_comm idx hrm 0 k) (updateIdx_comm idx hrm 1 k)
            (updateIdx_comm idx hrm (j + 1) k) (updateIdx_comm idx hrm (j + 2) k)
            _ _ _ _ (hSquare k)
            (fun s i => by by_cases hs : s = r <;> simp [hs, monoFin_cast_fn, MonoFin.vertex, MonoFin.id])
            (fun s i => by by_cases hs : s = r <;> simp [hs, monoFin_cast_fn, MonoFin.δ1_1, MonoFin.vertex, MonoFin.id])
            (fun s i => by by_cases hs : s = r <;> simp [hs, monoFin_cast_fn, MonoFin.initSeg, MonoFin.id])
            (fun s i => by
              by_cases hs : s = r
              · simp only [hs, ↓reduceDIte, ↓reduceIte, monoFin_cast_fn, MonoFin.lastEdge]
                have hi : i.val < 2 := by
                  have hlt := i.isLt; simp only [updateIdx, hs, hrm, ↓reduceIte] at hlt; exact hlt
                split <;> rename_i hzero
                · simp only [Fin.val_cast] at hzero; simp only [hzero]
                · simp only [Fin.val_cast] at hzero; simp only; omega
              · simp [hs, monoFin_cast_fn, MonoFin.id])
        have hComp2 : IsComplete (X.slice m (updateIdx idx r (j + 2))) :=
          (F.isComplete_iff (hF_equiv 0) (hF_equiv 1) (hF_equiv 2)).mpr hP
        rwa [hIdxEq] at hComp2


/-! ## Section B.2: Reduction to the `n` Canonical Slices (Part 2) -/

/-! ### Step 1: Completeness from `s0` Equivalence and Zero-Before Slices -/

theorem isComplete_of_s0_equiv_p2 (Y : SimpGrpd) (hs0 : IsGrpdEquiv Y.s0) : IsComplete Y := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f1 f2 h
    exact hs0.1 f1 f2 h
  · intro x y g
    exact hs0.2.1 g
  · intro y
    obtain ⟨x, ⟨e⟩⟩ := hs0.2.2 y.val
    exact ⟨x, ⟨e⟩⟩

private theorem isGrpdEquiv_map_cast_cod {n : Nat} (X : NSimpGrpd n)
    {α β1 β2 : Fin n → Nat} (hβ : β1 = β2)
    (f : ∀ s : Fin n, MonoFin (α s) (β2 s))
    (hf : IsGrpdEquiv (X.map f)) :
    IsGrpdEquiv (X.map (fun s => MonoFin.cast rfl (congrFun hβ.symm s) (f s))) := by
  subst hβ
  have hEq : (fun s => MonoFin.cast rfl (congrFun (Eq.refl β1).symm s) (f s)) = f := by
    funext s; apply monoFin_ext; intro i; apply Fin.ext; erw [monoFin_cast_fn]
  rw [hEq]
  exact hf

theorem s0_isGrpdEquiv_of_zero_before {n : Nat} (X : NSimpGrpd n) (hEss : IsEssConst X)
    (m r : Fin n) (idx : Fin n → Nat) (hrm : r.val < m.val) (hr0 : idx r = 0) :
    IsGrpdEquiv (X.slice m idx).s0 := by
  have hrne : r ≠ m := fun h => by rw [h] at hrm; omega
  have hr0_0 : updateIdx idx m 0 r = 0 := by simp [updateIdx, hrne, hr0]
  have hr0_1 : updateIdx idx m 1 r = 0 := by simp [updateIdx, hrne, hr0]
  have hzt : zeroTail (updateIdx idx m 0) r = zeroTail (updateIdx idx m 1) r := by
    funext s
    dsimp only [zeroTail, updateIdx]
    by_cases hsr : s.val < r.val
    · have hsm : s ≠ m := fun h => by rw [h] at hsr; omega
      simp [hsr, hsm]
    · simp [hsr]
  have he0 := hEss r (updateIdx idx m 0) hr0_0
  have he1 := hEss r (updateIdx idx m 1) hr0_1
  let f0 : ∀ s : Fin n, MonoFin (updateIdx idx m 0 s) (zeroTail (updateIdx idx m 0) r s) :=
    fun s =>
      if h : s.val < r.val then
        MonoFin.cast rfl (if_pos h).symm (MonoFin.id (updateIdx idx m 0 s))
      else
        MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (updateIdx idx m 0 s))
  let f1 : ∀ s : Fin n, MonoFin (updateIdx idx m 1 s) (zeroTail (updateIdx idx m 1) r s) :=
    fun s =>
      if h : s.val < r.val then
        MonoFin.cast rfl (if_pos h).symm (MonoFin.id (updateIdx idx m 1 s))
      else
        MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (updateIdx idx m 1 s))
  let f1' : ∀ s : Fin n, MonoFin (updateIdx idx m 1 s) (zeroTail (updateIdx idx m 0) r s) :=
    fun s => MonoFin.cast rfl (congrFun hzt.symm s) (f1 s)
  have he1' : IsGrpdEquiv (X.map f1') := isGrpdEquiv_map_cast_cod X hzt f1 he1
  have hcomp : GrpdFunctor.comp (X.slice m idx).s0 (X.map f0) = X.map f1' := by
    dsimp only [NSimpGrpd.slice, SimpGrpd.s0]
    rw [← X.map_comp]
    congr 1
    funext s
    apply monoFin_ext; intro i
    apply Fin.ext
    by_cases hsr : s.val < r.val
    · have hsm : s ≠ m := fun h => by rw [h] at hsr; omega
      dsimp only [MonoFin.comp, f0, f1', f1]
      rw [dif_pos hsr, dif_neg hsm]
      erw [monoFin_cast_fn, monoFin_cast_id_fn, monoFin_cast_fn, dif_pos hsr, monoFin_cast_id_fn]
      rfl
    · dsimp only [MonoFin.comp, f0, f1', f1]
      rw [dif_neg hsr]
      erw [monoFin_cast_fn, monoFin_cast_fn]
      dsimp only [MonoFin.constZero, Fin.val_cast]
      erw [dif_neg hsr, monoFin_cast_fn]
  exact equiv_of_comp_left he0 (by rw [hcomp]; exact he1')

theorem isComplete_of_zero_before {n : Nat} (X : NSimpGrpd n) (hEss : IsEssConst X)
    (m r : Fin n) (idx : Fin n → Nat) (hrm : r.val < m.val) (hr0 : idx r = 0) :
    IsComplete (X.slice m idx) :=
  isComplete_of_s0_equiv_p2 (X.slice m idx) (s0_isGrpdEquiv_of_zero_before X hEss m r idx hrm hr0)

/-! ### Step 2: General Category Inverse Trick in `h_1(Y)` -/

theorem homFiberRel_of_quot_eq {Y : SimpGrpd} {x y : (Y.obj 0).Obj}
    {u v : HomFiberObj Y x y}
    (h : (Quot.mk (HomFiberRel Y) u : H1Hom Y x y) = Quot.mk (HomFiberRel Y) v) :
    HomFiberRel Y u v := by
  let P : H1Hom Y x y → Prop :=
    Quot.lift (fun w => HomFiberRel Y u w) (fun a b hab =>
      propext ⟨fun hua => homFiberRel_trans hua hab,
               fun hub => homFiberRel_trans hub (homFiberRel_symm hab)⟩)
  have hu : P (Quot.mk (HomFiberRel Y) u) := homFiberRel_refl u
  rw [h] at hu
  exact hu

theorem h1CompRel_transport_endpoints {Y : SimpGrpd}
    {x y z x' y' z' : (Y.obj 0).Obj}
    (ex : (Y.obj 0).Hom x' x) (ey : (Y.obj 0).Hom y y') (ez : (Y.obj 0).Hom z z')
    {g : HomFiberObj Y y z} {f : HomFiberObj Y x y} {h : HomFiberObj Y x z}
    (hcomp : H1CompRel Y g f h) :
    H1CompRel Y
      ⟨g.f, (Y.obj 0).comp g.src ((Y.obj 0).inv ey), (Y.obj 0).comp ez g.tgt⟩
      ⟨f.f, (Y.obj 0).comp f.src ex, (Y.obj 0).comp ey f.tgt⟩
      ⟨h.f, (Y.obj 0).comp h.src ex, (Y.obj 0).comp ez h.tgt⟩ := by
  obtain ⟨σ, α, β, γ, px, py, pz, h1, h2, h3, h4, h5, h6⟩ := hcomp
  refine ⟨σ, α, β, γ, (Y.obj 0).comp px ex, (Y.obj 0).comp ey py, (Y.obj 0).comp ez pz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [(Y.obj 0).comp_assoc, h1]
  · dsimp only; rw [← (Y.obj 0).comp_assoc, h2]
  · dsimp only; rw [grpd_inv_comp, (Y.obj 0).comp_assoc (Grpd.eqToHom _), (Y.obj 0).comp_assoc (Y.d1.onHom β), h3]
  · dsimp only; rw [← (Y.obj 0).comp_assoc, h4]
  · dsimp only; rw [(Y.obj 0).comp_assoc (Grpd.eqToHom _), (Y.obj 0).comp_assoc (Y.d1.onHom γ), h5]
  · dsimp only; rw [← (Y.obj 0).comp_assoc, h6, (Y.obj 0).comp_assoc]

theorem isH1Inv_fiber_inv (Y : SimpGrpd) {x y : (Y.obj 0).Obj}
    (c : HomFiberObj Y x y) (hc : IsH1Inv Y c.f) :
    ∃ d : HomFiberObj Y y x,
      H1CompRel Y d c (idFiber Y x) ∧ H1CompRel Y c d (idFiber Y y) := by
  obtain ⟨g, hL, hR⟩ := hc
  let d : HomFiberObj Y y x :=
    ⟨g.f, (Y.obj 0).comp g.src ((Y.obj 0).inv c.tgt), (Y.obj 0).comp ((Y.obj 0).inv c.src) g.tgt⟩
  have hL' : H1CompRel Y d c (idFiber Y x) := by
    have h1 := h1CompRel_transport_endpoints c.src c.tgt ((Y.obj 0).inv c.src) hL
    refine h1CompRel_respects_rel ?_ ?_ ?_ h1
    · exact homFiberRel_refl d
    · refine ⟨(Y.obj 1).id c.f, ?_, ?_⟩
      · simp [selfFiber, (Y.obj 0).id_comp, Y.d1.onId]
      · simp [selfFiber, (Y.obj 0).comp_id, Y.d0.onId]
    · refine ⟨Y.s0.onHom ((Y.obj 0).inv c.src), ?_, ?_⟩
      · dsimp only [idFiber]
        apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (simp_d1_s0_obj Y x))
        rw [(Y.obj 0).comp_assoc, simp_d1_s0_nat Y ((Y.obj 0).inv c.src)]
        rw [← (Y.obj 0).comp_assoc ((Y.obj 0).inv c.src), (Y.obj 0).comp_assoc (Grpd.eqToHom _)]
        rw [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp, (Y.obj 0).inv_comp]
        rw [grpd_eqToHom_trans, grpd_eqToHom_self]
      · dsimp only [idFiber]
        rw [simp_d0_s0_nat Y ((Y.obj 0).inv c.src)]
  have hR' : H1CompRel Y c d (idFiber Y y) := by
    have h1 := h1CompRel_transport_endpoints ((Y.obj 0).inv c.tgt) ((Y.obj 0).inv c.src) c.tgt hR
    refine h1CompRel_respects_rel ?_ ?_ ?_ h1
    · refine ⟨(Y.obj 1).id c.f, ?_, ?_⟩
      · simp [selfFiber, grpd_inv_inv, (Y.obj 0).id_comp, Y.d1.onId]
      · simp [selfFiber, (Y.obj 0).comp_id, Y.d0.onId]
    · exact homFiberRel_refl d
    · refine ⟨Y.s0.onHom c.tgt, ?_, ?_⟩
      · dsimp only [idFiber]
        apply grpd_comp_left_cancel (Y.obj 0) (Grpd.eqToHom (simp_d1_s0_obj Y y))
        rw [(Y.obj 0).comp_assoc, simp_d1_s0_nat Y c.tgt]
        rw [← (Y.obj 0).comp_assoc c.tgt, (Y.obj 0).comp_assoc (Grpd.eqToHom _)]
        rw [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp, (Y.obj 0).comp_inv]
        rw [grpd_eqToHom_trans, grpd_eqToHom_self]
      · dsimp only [idFiber]
        rw [simp_d0_s0_nat Y c.tgt]
  exact ⟨d, hL', hR'⟩

theorem isH1Inv_of_left_right_inv (Y : SimpGrpd) (hY : IsSegal Y)
    (a : (Y.obj 1).Obj)
    {z : (Y.obj 0).Obj} (b : HomFiberObj Y (Y.d0.onObj a) z)
    (c : HomFiberObj Y (Y.d1.onObj a) z)
    (hba : H1CompRel Y b (selfFiber Y a) c) (hc : IsH1Inv Y c.f)
    {w : (Y.obj 0).Obj} (b' : HomFiberObj Y w (Y.d1.onObj a))
    (c' : HomFiberObj Y w (Y.d0.onObj a))
    (hab' : H1CompRel Y (selfFiber Y a) b' c') (hc' : IsH1Inv Y c'.f) :
    IsH1Inv Y a := by
  obtain ⟨cInv, hcInvL, _⟩ := isH1Inv_fiber_inv Y c hc
  obtain ⟨c'Inv, _, hc'InvR⟩ := isH1Inv_fiber_inv Y c' hc'
  obtain ⟨l, hl⟩ := h1_comp_total hY cInv b
  obtain ⟨r, hr⟩ := h1_comp_total hY b' c'Inv
  obtain ⟨la, hla⟩ := h1_comp_total hY l (selfFiber Y a)
  have hla_eq := h1_comp_assoc hY cInv b (selfFiber Y a) c l (idFiber Y (Y.d1.onObj a)) la hba hl hcInvL hla
  have hla_rel : HomFiberRel Y (idFiber Y (Y.d1.onObj a)) la := homFiberRel_of_quot_eq hla_eq
  have hla_id : H1CompRel Y l (selfFiber Y a) (idFiber Y (Y.d1.onObj a)) :=
    h1CompRel_respects_rel (homFiberRel_refl l) (homFiberRel_refl _) (homFiberRel_symm hla_rel) hla
  obtain ⟨ar, har⟩ := h1_comp_total hY (selfFiber Y a) r
  have har_eq := h1_comp_assoc hY (selfFiber Y a) b' c'Inv r c' ar (idFiber Y (Y.d0.onObj a)) hr hab' har hc'InvR
  have har_rel : HomFiberRel Y ar (idFiber Y (Y.d0.onObj a)) := homFiberRel_of_quot_eq har_eq
  have har_id : H1CompRel Y (selfFiber Y a) r (idFiber Y (Y.d0.onObj a)) :=
    h1CompRel_respects_rel (homFiberRel_refl _) (homFiberRel_refl r) har_rel har
  have hunit_l := (h1_comp_units Y l).2
  have hunit_r := (h1_comp_units Y r).1
  have hlr_eq := h1_comp_assoc hY l (selfFiber Y a) r (idFiber Y (Y.d0.onObj a)) (idFiber Y (Y.d1.onObj a)) l r har_id hla_id hunit_l hunit_r
  have hlr : HomFiberRel Y l r := homFiberRel_of_quot_eq hlr_eq
  have hal_id : H1CompRel Y (selfFiber Y a) l (idFiber Y (Y.d0.onObj a)) :=
    h1CompRel_respects_rel (homFiberRel_refl _) (homFiberRel_symm hlr) (homFiberRel_refl _) har_id
  exact ⟨l, hla_id, hal_id⟩

/-! ### Step 3: 2-Fold Eckmann–Hilton Completeness Transfer -/

/-- Pair index `(a, b) : Fin 2 → Nat`. -/
def pairIdx (a b : Nat) : Fin 2 → Nat :=
  fun r => if r.val = 0 then a else b

/-- Functorial action of `Z : NSimpGrpd 2` on a pair of monotone maps `(f, g)`. -/
def n2Map (Z : NSimpGrpd 2) {a b c d : Nat} (f : MonoFin a c) (g : MonoFin b d) :
    GrpdFunctor (Z.obj (pairIdx c d)) (Z.obj (pairIdx a b)) :=
  Z.map (fun r =>
    if h : r.val = 0 then
      MonoFin.cast (if_pos h).symm (if_pos h).symm f
    else
      MonoFin.cast (if_neg h).symm (if_neg h).symm g)

theorem n2Map_id (Z : NSimpGrpd 2) (a b : Nat) :
    n2Map Z (MonoFin.id a) (MonoFin.id b) = GrpdFunctor.id (Z.obj (pairIdx a b)) := by
  dsimp only [n2Map]
  rw [← Z.map_id (pairIdx a b)]
  congr 1; funext r
  apply monoFin_ext; intro i; apply Fin.ext
  by_cases h : r.val = 0
  · rw [dif_pos h]; erw [monoFin_cast_id_fn]; rfl
  · rw [dif_neg h]; erw [monoFin_cast_id_fn]; rfl

private theorem monoFin_cast_comp_eq {a b c a' b' c' : Nat}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : MonoFin b c) (f : MonoFin a b) :
    MonoFin.cast ha hc (MonoFin.comp g f) =
    MonoFin.comp (MonoFin.cast hb hc g) (MonoFin.cast ha hb f) := by
  subst ha; subst hb; subst hc; rfl

private theorem monoFin_cast_val_eq {a b a' b' : Nat} (ha : a = a') (hb : b = b')
    (f : MonoFin a b) (i : Fin (a' + 1)) (j : Fin (a + 1)) (hij : i.val = j.val) :
    ((MonoFin.cast ha hb f).fn i).val = (f.fn j).val := by
  subst ha; subst hb; exact congrArg (fun k => (f.fn k).val) (Fin.ext hij)

private theorem monoFin_comp_cast_id {a b c d : Nat}
    (hab : b = a) (hcd : d = c) (f : MonoFin a c) (g : MonoFin b d)
    (hfg : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)), i.val = j.val → (f.fn i).val = (g.fn j).val) :
    MonoFin.comp (MonoFin.cast hcd rfl (MonoFin.id d)) f =
    MonoFin.comp g (MonoFin.cast hab rfl (MonoFin.id b)) := by
  subst hab; subst hcd
  apply monoFin_ext; intro i; exact Fin.ext (hfg i i rfl)

theorem n2Map_comp (Z : NSimpGrpd 2) {a1 b1 a2 b2 a3 b3 : Nat}
    (f2 : MonoFin a2 a3) (g2 : MonoFin b2 b3)
    (f1 : MonoFin a1 a2) (g1 : MonoFin b1 b2) :
    n2Map Z (MonoFin.comp f2 f1) (MonoFin.comp g2 g1) =
    GrpdFunctor.comp (n2Map Z f1 g1) (n2Map Z f2 g2) := by
  dsimp only [n2Map]
  rw [← Z.map_comp]
  congr 1; funext r
  by_cases h : r.val = 0
  · rw [dif_pos h, dif_pos h, dif_pos h]
    exact monoFin_cast_comp_eq _ _ _ f2 f1
  · rw [dif_neg h, dif_neg h, dif_neg h]
    exact monoFin_cast_comp_eq _ _ _ g2 g1

/-- Horizontal slice `Z_{•, b}` using `pairIdx`. -/
abbrev horizSlice (Z : NSimpGrpd 2) (b : Nat) : SimpGrpd where
  obj := fun a => Z.obj (pairIdx a b)
  map := fun f => n2Map Z f (MonoFin.id b)
  map_id := fun a => n2Map_id Z a b
  map_comp := fun g f => by
    have hid : MonoFin.comp (MonoFin.id b) (MonoFin.id b) = MonoFin.id b := by
      apply monoFin_ext; intro i; rfl
    have h := n2Map_comp Z g (MonoFin.id b) f (MonoFin.id b)
    rw [hid] at h; exact h

/-- Vertical slice `Z_{a, •}` using `pairIdx`. -/
abbrev vertSlice (Z : NSimpGrpd 2) (a : Nat) : SimpGrpd where
  obj := fun b => Z.obj (pairIdx a b)
  map := fun g => n2Map Z (MonoFin.id a) g
  map_id := fun b => n2Map_id Z a b
  map_comp := fun g f => by
    have hid : MonoFin.comp (MonoFin.id a) (MonoFin.id a) = MonoFin.id a := by
      apply monoFin_ext; intro i; rfl
    have h := n2Map_comp Z (MonoFin.id a) g (MonoFin.id a) f
    rw [hid] at h; exact h

/-- Natural map `Z_{•, c} → Z_{•, b}` induced by `g : MonoFin b c`. -/
def horizMap (Z : NSimpGrpd 2) {b c : Nat} (g : MonoFin b c) :
    SimpGrpdMap (horizSlice Z c) (horizSlice Z b) where
  level := fun a => n2Map Z (MonoFin.id a) g
  nat := fun {a1 a2} f => by
    dsimp only [horizSlice]
    rw [← n2Map_comp, ← n2Map_comp]
    have h1 : MonoFin.comp f (MonoFin.id a1) = f := by apply monoFin_ext; intro i; rfl
    have h2 : MonoFin.comp (MonoFin.id a2) f = f := by apply monoFin_ext; intro i; rfl
    have h3 : MonoFin.comp (MonoFin.id c) g = g := by apply monoFin_ext; intro i; rfl
    have h4 : MonoFin.comp g (MonoFin.id b) = g := by apply monoFin_ext; intro i; rfl
    rw [h1, h2, h3, h4]

/-- Vertical map `Z_{c, •} → Z_{a, •}` induced by `f : MonoFin a c`. -/
def vertMap (Z : NSimpGrpd 2) {a c : Nat} (f : MonoFin a c) :
    SimpGrpdMap (vertSlice Z c) (vertSlice Z a) where
  level := fun b => n2Map Z f (MonoFin.id b)
  nat := fun {b1 b2} g => by
    dsimp only [vertSlice]
    rw [← n2Map_comp, ← n2Map_comp]
    have h1 : MonoFin.comp (MonoFin.id c) f = f := by apply monoFin_ext; intro i; rfl
    have h2 : MonoFin.comp f (MonoFin.id a) = f := by apply monoFin_ext; intro i; rfl
    have h3 : MonoFin.comp g (MonoFin.id b1) = g := by apply monoFin_ext; intro i; rfl
    have h4 : MonoFin.comp (MonoFin.id b2) g = g := by apply monoFin_ext; intro i; rfl
    rw [h1, h2, h3, h4]

/-- Extract a 2-uple simplicial groupoid from `X : NSimpGrpd n` along two distinct coordinates `m, r`. -/
def sub2Simp {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hmr : m ≠ r) (idx : Fin n → Nat) :
    NSimpGrpd 2 where
  obj := fun α => X.obj (updateIdx (updateIdx idx m (α 0)) r (α 1))
  map := fun {α β} f =>
    X.map (fun s =>
      if hr : s = r then
        MonoFin.cast (by simp [updateIdx, hr]) (by simp [updateIdx, hr]) (f 1)
      else if hm : s = m then
        MonoFin.cast (by simp [updateIdx, hm, hmr]) (by simp [updateIdx, hm, hmr]) (f 0)
      else
        MonoFin.cast (by simp [updateIdx, hr, hm]) (by simp [updateIdx, hr, hm]) (MonoFin.id (idx s)))
  map_id := fun α => by
    rw [← X.map_id]
    congr 1; funext s; apply monoFin_ext; intro i; apply Fin.ext
    by_cases hr : s = r
    · rw [dif_pos hr]; erw [monoFin_cast_id_fn]; rfl
    · rw [dif_neg hr]
      by_cases hm : s = m
      · rw [dif_pos hm]; erw [monoFin_cast_id_fn]; rfl
      · rw [dif_neg hm]; erw [monoFin_cast_id_fn]; rfl
  map_comp := fun {α β γ} g f => by
    rw [← X.map_comp]
    congr 1; funext s
    by_cases hr : s = r
    · rw [dif_pos hr, dif_pos hr, dif_pos hr]
      exact monoFin_cast_comp_eq _ _ _ (g 1) (f 1)
    · rw [dif_neg hr, dif_neg hr, dif_neg hr]
      by_cases hm : s = m
      · rw [dif_pos hm, dif_pos hm, dif_pos hm]
        exact monoFin_cast_comp_eq _ _ _ (g 0) (f 0)
      · rw [dif_neg hm, dif_neg hm, dif_neg hm]
        have hid : MonoFin.comp (MonoFin.id (idx s)) (MonoFin.id (idx s)) = MonoFin.id (idx s) := by
          apply monoFin_ext; intro i; rfl
        rw [← hid]
        exact monoFin_cast_comp_eq _ _ _ (MonoFin.id (idx s)) (MonoFin.id (idx s))

/-- Levelwise isomorphism between `horizSlice (sub2Simp X m r hmr idx) b` and `X.slice m (updateIdx idx r b)`. -/
def horizSub2Map {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hmr : m ≠ r)
    (idx : Fin n → Nat) (b : Nat) :
    SimpGrpdMap (horizSlice (sub2Simp X m r hmr idx) b) (X.slice m (updateIdx idx r b)) where
  level := fun a =>
    X.map (fun s =>
      MonoFin.cast (by
        dsimp only [updateIdx, pairIdx]
        by_cases hr : s = r
        · subst hr; simp [hmr.symm]
        · by_cases hm : s = m
          · simp [hm, hmr]
          · simp [hr, hm]) rfl (MonoFin.id (updateIdx (updateIdx idx m a) r b s)))
  nat := fun {a1 a2} f => by
    dsimp only [horizSlice, sub2Simp, n2Map, NSimpGrpd.slice]
    rw [← X.map_comp, ← X.map_comp]
    congr 1; funext s
    refine monoFin_comp_cast_id _ _ _ _ (fun i j hij => ?_)
    by_cases hr : s = r
    · have hsm : s ≠ m := fun h => hmr (h.symm.trans hr)
      rw [dif_neg hsm, dif_pos hr]
      have hi : i.val < updateIdx idx r b s + 1 := by
        have h := i.isLt; simp only [updateIdx, hsm, ↓reduceIte] at h; exact h
      have hj : j.val < b + 1 := by
        have h := j.isLt; simp only [updateIdx, pairIdx, hr, ↓reduceIte] at h; exact h
      refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
      refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
      rw [dif_neg (by decide : ¬ (1 : Fin 2).val = 0)]
      refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ ⟨j.val, hj⟩ ⟨j.val, hj⟩ rfl).symm
      exact hij
    · by_cases hm : s = m
      · rw [dif_pos hm, dif_neg hr, dif_pos hm]
        have hi : i.val < a1 + 1 := by
          have h := i.isLt; simp only [updateIdx, hm, ↓reduceIte] at h; exact h
        have hj : j.val < a1 + 1 := by omega
        refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
        refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
        rw [dif_pos (by decide : (0 : Fin 2).val = 0)]
        exact (monoFin_cast_val_eq _ _ _ ⟨j.val, hj⟩ ⟨i.val, hi⟩ hij.symm).symm
      · rw [dif_neg hm, dif_neg hr, dif_neg hm]
        have hi : i.val < updateIdx idx r b s + 1 := by
          have h := i.isLt; simp only [updateIdx, hm, ↓reduceIte] at h; exact h
        have hj : j.val < idx s + 1 := by
          have h := j.isLt; simp only [updateIdx, hr, hm, ↓reduceIte] at h; exact h
        refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
        refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
        exact hij

theorem horizSub2Map_isGrpdEquiv {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hmr : m ≠ r)
    (idx : Fin n → Nat) (b a : Nat) :
    IsGrpdEquiv ((horizSub2Map X m r hmr idx b).level a) := by
  have heq : updateIdx (updateIdx idx m a) r b = updateIdx (updateIdx idx r b) m a := by
    funext s; dsimp only [updateIdx]
    by_cases hr : s = r
    · subst hr; simp [hmr.symm]
    · by_cases hm : s = m
      · simp [hm, hmr]
      · simp [hr, hm]
  have hgen : ∀ (α β : Fin n → Nat) (h : α = β),
      IsGrpdEquiv (X.map (fun s => MonoFin.cast (congrFun h s) rfl (MonoFin.id (α s)))) := by
    intro α β h; subst h
    have hid : (fun s => MonoFin.cast (congrFun (Eq.refl α) s) rfl (MonoFin.id (α s))) =
        fun s => MonoFin.id (α s) := by
      funext s; apply monoFin_ext; intro i; apply Fin.ext; erw [monoFin_cast_id_fn]
    rw [hid, X.map_id]; exact equiv_id _
  exact hgen _ _ heq

/-- Levelwise isomorphism between `vertSlice (sub2Simp X m r hmr idx) a` and `X.slice r (updateIdx idx m a)`. -/
def vertSub2Map {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hmr : m ≠ r)
    (idx : Fin n → Nat) (a : Nat) :
    SimpGrpdMap (vertSlice (sub2Simp X m r hmr idx) a) (X.slice r (updateIdx idx m a)) where
  level := fun b =>
    X.map (fun s =>
      MonoFin.cast (by
        rfl) rfl (MonoFin.id (updateIdx (updateIdx idx m a) r b s)))
  nat := fun {b1 b2} g => by
    dsimp only [vertSlice, sub2Simp, n2Map, NSimpGrpd.slice]
    rw [← X.map_comp, ← X.map_comp]
    congr 1; funext s
    refine monoFin_comp_cast_id _ _ _ _ (fun i j hij => ?_)
    by_cases hr : s = r
    · rw [dif_pos hr, dif_pos hr]
      have hi : i.val < b1 + 1 := by
        have h := i.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
      have hj : j.val < b1 + 1 := by omega
      refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
      refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
      rw [dif_neg (by decide : ¬ (1 : Fin 2).val = 0)]
      exact (monoFin_cast_val_eq _ _ _ ⟨j.val, hj⟩ ⟨i.val, hi⟩ hij.symm).symm
    · rw [dif_neg hr, dif_neg hr]
      by_cases hm : s = m
      · rw [dif_pos hm]
        have hi : i.val < updateIdx idx m a s + 1 := by
          have h := i.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
        have hj : j.val < a + 1 := by
          have h := j.isLt; simp only [updateIdx, pairIdx, hm, hmr, Fin.val_zero, ↓reduceIte] at h; exact h
        refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
        refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
        rw [dif_pos (by decide : (0 : Fin 2).val = 0)]
        refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ ⟨j.val, hj⟩ ⟨j.val, hj⟩ rfl).symm
        exact hij
      · rw [dif_neg hm]
        have hi : i.val < updateIdx idx m a s + 1 := by
          have h := i.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
        have hj : j.val < idx s + 1 := by
          have h := j.isLt; simp only [updateIdx, hr, hm, ↓reduceIte] at h; exact h
        refine (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans ?_
        refine Eq.trans ?_ (monoFin_cast_val_eq _ _ _ j ⟨j.val, hj⟩ rfl).symm
        exact hij

theorem vertSub2Map_isGrpdEquiv {n : Nat} (X : NSimpGrpd n) (m r : Fin n) (hmr : m ≠ r)
    (idx : Fin n → Nat) (a b : Nat) :
    IsGrpdEquiv ((vertSub2Map X m r hmr idx a).level b) := by
  have hid : (vertSub2Map X m r hmr idx a).level b = X.map (fun s => MonoFin.id _) := by
    dsimp only [vertSub2Map]
    congr 1
  rw [hid, X.map_id]; exact equiv_id _

/-- Any `SimpGrpdMap` whose levelwise maps are groupoid equivalences transfers `IsSegal`. -/
theorem segal_of_simpEquiv {X Y : SimpGrpd} (F : SimpGrpdMap X Y)
    (hF : ∀ k, IsGrpdEquiv (F.level k)) (hY : IsSegal Y) : IsSegal X := by
  intro j
  cases j with
  | zero => exact equiv_id _
  | succ k =>
    have hTarget : ∀ m,
        ∃ (Tm : GrpdFunctor (segalTargetPair X m).1 (segalTargetPair Y m).1),
          IsGrpdEquiv Tm ∧
          GrpdFunctor.comp (segalTargetPair Y m).2 Tm =
            GrpdFunctor.comp (F.level 0) (segalTargetPair X m).2 ∧
          GrpdFunctor.comp Tm (segalMapPos X m).1 =
            GrpdFunctor.comp (segalMapPos Y m).1 (F.level (m + 1)) := by
      intro m
      induction m with
      | zero =>
        exact ⟨F.level 1, hF 1, F.nat MonoFin.δ0_1, rfl⟩
      | succ m ih =>
        obtain ⟨Tm, hTm, hProj, hComm⟩ := ih
        let Tm' : GrpdFunctor (segalTargetPair X (m + 1)).1 (segalTargetPair Y (m + 1)).1 :=
          isoCommaMap Tm (F.level 1) (F.level 0) hProj (F.nat MonoFin.δ1_1)
        have hTm' : IsGrpdEquiv Tm' :=
          isoCommaMap_isGrpdEquiv Tm (F.level 1) (F.level 0) hProj (F.nat MonoFin.δ1_1) hTm (hF 1) (hF 0)
        refine ⟨Tm', hTm', ?_, ?_⟩
        · dsimp only [segalTargetPair, Tm']
          have hnat := F.nat MonoFin.δ0_1
          apply grpdFunctor_ext (fun (x : (segalTargetPair X (m + 1)).1.Obj) =>
            congrFun (congrArg GrpdFunctor.onObj hnat) x.b)
          intro x y f
          have hhom := grpdFunctor_eq_hom hnat f.β
          exact hhom
        · have h1 : GrpdFunctor.comp Tm (GrpdFunctor.comp (segalMapPos X m).1 (X.map (MonoFin.initSeg (m + 1)))) =
              GrpdFunctor.comp (segalMapPos Y m).1 (GrpdFunctor.comp (Y.map (MonoFin.initSeg (m + 1))) (F.level (m + 2))) := by
            change GrpdFunctor.comp (GrpdFunctor.comp Tm (segalMapPos X m).1) (X.map (MonoFin.initSeg (m + 1))) = _
            rw [hComm]
            change GrpdFunctor.comp (segalMapPos Y m).1 (GrpdFunctor.comp (F.level (m + 1)) (X.map (MonoFin.initSeg (m + 1)))) = _
            rw [F.nat (MonoFin.initSeg (m + 1))]
          have h2 : GrpdFunctor.comp (F.level 1) (X.map (MonoFin.lastEdge (m + 1))) =
              GrpdFunctor.comp (Y.map (MonoFin.lastEdge (m + 1))) (F.level (m + 2)) :=
            (F.nat (MonoFin.lastEdge (m + 1))).symm
          have hObj : ∀ x, (GrpdFunctor.comp Tm' (segalMapPos X (m + 1)).1).onObj x =
              (GrpdFunctor.comp (segalMapPos Y (m + 1)).1 (F.level (m + 2))).onObj x := fun x => by
            dsimp only [segalMapPos, Tm', isoCommaMap, GrpdFunctor.comp]
            have ha := congrFun (congrArg GrpdFunctor.onObj h1) x
            have hb := congrFun (congrArg GrpdFunctor.onObj h2) x
            dsimp only [GrpdFunctor.comp] at ha hb
            have hγ : ∀ {a1 a2 : (segalTargetPair Y m).1.Obj} {b1 b2 : (Y.obj 1).Obj}
                (ha' : a1 = a2) (hb' : b1 = b2)
                (γ1 : (Y.obj 0).Hom ((segalTargetPair Y m).2.onObj a1) (Y.d1.onObj b1))
                (γ2 : (Y.obj 0).Hom ((segalTargetPair Y m).2.onObj a2) (Y.d1.onObj b2)),
                (Y.obj 0).comp (Grpd.eqToHom (congrArg Y.d1.onObj hb')) γ1 =
                  (Y.obj 0).comp γ2 (Grpd.eqToHom (congrArg (segalTargetPair Y m).2.onObj ha')) →
                IsoCommaObj.mk (u := (segalTargetPair Y m).2) (v := Y.d1) a1 b1 γ1 =
                  IsoCommaObj.mk a2 b2 γ2 := by
              intro a1 a2 b1 b2 ha' hb' γ1 γ2 h
              subst ha'; subst hb'
              simp only [grpd_eqToHom_self, (Y.obj 0).id_comp, (Y.obj 0).comp_id] at h
              rw [h]
            exact hγ ha hb _ _ (by
              erw [functor_onHom_eqToHom, grpd_eqToHom_trans, grpd_eqToHom_trans,
                grpd_eqToHom_trans, grpd_eqToHom_trans])
          apply grpdFunctor_ext_isoComma hObj
          · intro x y f
            have hhom := grpdFunctor_eq_hom h1 f
            simpa [segalMapPos, Tm', isoCommaFst, isoCommaMap, GrpdFunctor.comp] using hhom
          · intro x y f
            have hhom := grpdFunctor_eq_hom h2 f
            simpa [segalMapPos, Tm', isoCommaSnd, isoCommaMap, GrpdFunctor.comp] using hhom
    obtain ⟨Tk, hTk, _, hComm⟩ := hTarget k
    have hRHS : IsGrpdEquiv (GrpdFunctor.comp (segalMapPos Y k).1 (F.level (k + 1))) :=
      equiv_comp (hY (k + 1)) (hF (k + 1))
    rw [← hComm] at hRHS
    exact equiv_of_comp_right hTk hRHS

/-- Helper: transporting an equation `F = G` of functors into a morphism identity with `eqToHom`. -/
private theorem grpdFunctor_eq_hom' {A B : Grpd} {F G : GrpdFunctor A B} (h : F = G)
    {x y : A.Obj} (φ : A.Hom x y) :
    F.onHom φ = B.comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj h) y).symm)
      (B.comp (G.onHom φ) (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj h) x))) := by
  cases h; simp only [grpd_eqToHom_self, B.id_comp, B.comp_id]

/-- Core 2-fold Eckmann–Hilton lemma: from a horizontal composition `β ∘_h α = id` in `H1`,
    build a vertical 2-simplex `σ ∈ V1.obj 2` composing `α` (at `d2_2`) and `β.f` (at `d0_2`)
    whose composite `V1.d1_2 σ` is vertically invertible (`IsH1Inv V1`). -/
private theorem grpd_comp_inv_left (A : Grpd) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x z) :
    A.comp g (A.comp (A.inv g) f) = f := by
  rw [A.comp_assoc, A.comp_inv, A.id_comp]

private theorem grpd_inv_comp_left (A : Grpd) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    A.comp (A.inv g) (A.comp g f) = f := by
  rw [A.comp_assoc, A.inv_comp, A.id_comp]

private theorem grpd_sandwich_eq (G : Grpd) {a1 a2 b1 b2 c1 c2 d : G.Obj}
    {x : G.Hom a1 b1} {y : G.Hom a2 b2}
    {h_r : a2 = a1} {h_l : b2 = b1}
    (hxy : G.comp x (Grpd.eqToHom h_r) = G.comp (Grpd.eqToHom h_l) y)
    (h1 : b1 = c1) (h2 : c2 = a1) (h3 : d = c2) (h4 : b2 = c1) (h5 : d = a2) :
    G.comp (G.comp (Grpd.eqToHom h1) (G.comp x (Grpd.eqToHom h2))) (Grpd.eqToHom h3) =
      G.comp (Grpd.eqToHom h4) (G.comp y (Grpd.eqToHom h5)) := by
  subst h_r; subst h_l; subst h1; subst h2; subst h3
  simp only [grpd_eqToHom_self, G.id_comp, G.comp_id] at hxy ⊢
  exact hxy

private theorem grpd_hgamma_eval_close (G : Grpd)
    {x1 x2 x3 x4 x5 x6 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : G.Obj}
    (fq : G.Hom x3 x2) (u1 : G.Hom x10 x9) (u2 : G.Hom x10 x11) (u3 : G.Hom x12 x11)
    (fp : G.Hom x14 x13)
    (h1 : x1 = x9) (h2 : x2 = x1) (h3 : x4 = x3) (h4 : x5 = x4) (h5 : x6 = x5) (h6 : x3 = x6)
    (h8 : x9 = x2) (h9 : x13 = x12) (h10 : x15 = x14) (h11 : x16 = x15)
    (h12 : x17 = x16) (h13 : x13 = x18) (h14 : x17 = x14) (h15 : x12 = x18) :
    G.comp (Grpd.eqToHom h1)
      (G.comp (Grpd.eqToHom h2)
        (G.comp fq
          (G.comp (Grpd.eqToHom h3)
            (G.comp (Grpd.eqToHom h4)
              (G.comp (Grpd.eqToHom h5)
                (G.comp (Grpd.eqToHom h6)
                  (G.comp (G.inv fq)
                    (G.comp (Grpd.eqToHom h8)
                      (G.comp u1
                        (G.comp (G.inv u2)
                          (G.comp u3
                            (G.comp (Grpd.eqToHom h9)
                              (G.comp fp
                                (G.comp (Grpd.eqToHom h10)
                                  (G.comp (Grpd.eqToHom h11)
                                    (G.comp (Grpd.eqToHom h12)
                                      (G.comp (G.inv (G.comp (Grpd.eqToHom h13) (G.comp fp (Grpd.eqToHom h14))))
                                        (Grpd.eqToHom h15)))))))))))))))))) =
    G.comp u1 (G.comp (G.inv u2) u3) := by
  subst_vars
  simp only [grpd_eqToHom_self, G.id_comp, G.comp_id, grpd_comp_inv_left, G.comp_inv]

private theorem grpd_hv0d0_phi0_close (G : Grpd)
    {x0 x1 x2 x4 x5 x6 x7 x8 x9 : G.Obj}
    (f : G.Hom x5 x4)
    (h1 : x1 = x0) (h2 : x2 = x1) (h3 : x4 = x2)
    (h5 : x6 = x5) (h6 : x7 = x6) (h7 : x8 = x7) (h8 : x9 = x8)
    (h9 : x4 = x0) (h10 : x9 = x5) :
    G.comp (Grpd.eqToHom h1)
      (G.comp
        (G.comp
          (G.comp (Grpd.eqToHom h2)
            (G.comp (Grpd.eqToHom h3)
              (G.comp f
                (G.comp (Grpd.eqToHom h5) (Grpd.eqToHom h6)))))
          (Grpd.eqToHom h7))
        (Grpd.eqToHom h8)) =
    G.comp (Grpd.eqToHom h9) (G.comp f (Grpd.eqToHom h10)) := by
  subst h1 h2 h3 h5 h6 h7 h8
  simp only [grpd_eqToHom_self, G.id_comp, G.comp_id]

private theorem grpd_hpy_simp_close (G : Grpd)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : G.Obj}
    (u : G.Hom x3 x2) (f : G.Hom x6 x5) (g : G.Hom x12 x11) (γ : G.Hom x11 x5)
    (h_mid : x12 = x6) (hψ : G.comp f (Grpd.eqToHom h_mid) = G.comp γ g)
    (h1 : x1 = x0) (h2 : x2 = x1) (h3 : x4 = x3) (h4 : x5 = x4)
    (h5 : x7 = x6) (h6 : x8 = x7) (h7 : x9 = x8)
    (h8 : x10 = x14) (h9 : x11 = x10) (h10 : x13 = x12) (h11 : x9 = x13)
    (h12 : x15 = x0) (h13 : x2 = x15) (h14 : x5 = x3) (h15 : x14 = x11) :
    G.comp (Grpd.eqToHom h1)
      (G.comp
        (G.comp
          (G.comp (Grpd.eqToHom h2)
            (G.comp u
              (G.comp (Grpd.eqToHom h3)
                (G.comp (Grpd.eqToHom h4)
                  (G.comp f (G.comp (Grpd.eqToHom h5) (Grpd.eqToHom h6)))))))
          (Grpd.eqToHom h7))
        (G.inv
          (G.comp (Grpd.eqToHom h8)
            (G.comp (Grpd.eqToHom h9)
              (G.comp g (G.comp (Grpd.eqToHom h10) (Grpd.eqToHom h11))))))) =
    G.comp (Grpd.eqToHom h12)
      (G.comp (Grpd.eqToHom h13)
        (G.comp u
          (G.comp (Grpd.eqToHom h14)
            (G.comp γ (Grpd.eqToHom h15))))) := by
  subst_vars
  simp only [grpd_eqToHom_self, G.id_comp, G.comp_id] at hψ ⊢
  rw [← G.comp_assoc, hψ, ← G.comp_assoc, G.comp_inv, G.comp_id]

private theorem grpd_hv0d0_phi2_close (G : Grpd)
    {x0 x1 x2 x3 x4 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 : G.Obj}
    (e1 : G.Hom x3 x2) (e0 : G.Hom x6 x7) (βsrc : G.Hom x8 x7)
    (φ2' : G.Hom x11 x8) (ψ0' : G.Hom x19 x18)
    (h1 : x1 = x0) (h2 : x3 = x1) (h3 : x4 = x2) (h4 : x2 = x4)
    (h5 : x6 = x3) (h6 : x10 = x8) (h7 : x8 = x10) (h8 : x12 = x11)
    (h9 : x13 = x0) (h10 : x14 = x13) (h11 : x6 = x14) (h12 : x15 = x7)
    (h13 : x16 = x15) (h14 : x18 = x16) (h16 : x20 = x19)
    (h17 : x21 = x20) (h18 : x12 = x21)
    (heq : G.comp (Grpd.eqToHom h1)
      (G.comp
        (G.comp
          (G.comp (Grpd.eqToHom h2) (G.comp (G.inv e1) (Grpd.eqToHom h3)))
          (G.comp (Grpd.eqToHom h4)
            (G.comp e1
              (G.comp (Grpd.eqToHom h5)
                (G.comp (G.inv e0)
                  (G.comp βsrc (Grpd.eqToHom h6)))))))
        (G.comp (Grpd.eqToHom h7) (G.comp φ2' (Grpd.eqToHom h8)))) =
      G.comp (Grpd.eqToHom h9)
        (G.comp
          (G.comp (Grpd.eqToHom h10)
            (G.comp
              (G.comp (Grpd.eqToHom h11) (G.comp (G.inv e0) (Grpd.eqToHom h12)))
              (G.comp (Grpd.eqToHom h13)
                (G.comp
                  (G.comp (Grpd.eqToHom h14) (G.comp ψ0' (Grpd.eqToHom h16)))
                  (Grpd.eqToHom h17)))))
          (Grpd.eqToHom h18)))
    (hL : x18 = x7) (hR : x11 = x19) :
    G.comp βsrc φ2' = G.comp (Grpd.eqToHom hL) (G.comp ψ0' (Grpd.eqToHom hR)) := by
  subst_vars
  simp only [grpd_eqToHom_self, G.id_comp, G.comp_id, ← G.comp_assoc, grpd_inv_comp_left] at heq ⊢
  exact grpd_comp_left_cancel G (G.inv e0) heq
theorem exists_vert_comp_inv (Z : NSimpGrpd 2)
    (hH1 : IsSegal (horizSlice Z 1))
    (hV1 : IsSegal (vertSlice Z 1))
    (hV2 : IsSegal (vertSlice Z 2))
    (hV0 : IsGrpdEquiv (vertSlice Z 0).s0)
    (hH0 : IsComplete (horizSlice Z 0))
    (α : ((horizSlice Z 1).obj 1).Obj)
    (β : HomFiberObj (horizSlice Z 1) ((horizSlice Z 1).d0.onObj α) ((horizSlice Z 1).d1.onObj α))
    (hα : IsH1Inv (horizSlice Z 1) α)
    (hβ : IsH1Inv (horizSlice Z 1) β.f)
    (hcomp : H1CompRel (horizSlice Z 1) β (selfFiber (horizSlice Z 1) α)
      (idFiber (horizSlice Z 1) ((horizSlice Z 1).d1.onObj α))) :
    ∃ (σ : ((vertSlice Z 1).obj 2).Obj)
      (_φ2 : ((vertSlice Z 1).obj 1).Hom ((vertSlice Z 1).d2_2.onObj σ) α)
      (_φ0 : ((vertSlice Z 1).obj 1).Hom ((vertSlice Z 1).d0_2.onObj σ) β.f),
      IsH1Inv (vertSlice Z 1) ((vertSlice Z 1).d1_2.onObj σ) := by
  let H0 := horizSlice Z 0
  let H1 := horizSlice Z 1
  let V0 := vertSlice Z 0
  let V1 := vertSlice Z 1
  let V2 := vertSlice Z 2
  let G0 := Z.obj (pairIdx 0 0)
  let dv0 : SimpGrpdMap H1 H0 := horizMap Z MonoFin.δ0_1
  let dv1 : SimpGrpdMap H1 H0 := horizMap Z MonoFin.δ1_1
  let sv : SimpGrpdMap H0 H1 := horizMap Z (MonoFin.constZero 1)
  have hV0d0 : IsGrpdEquiv V0.d0 :=
    equiv_of_comp_left hV0 (by rw [simp_d0_s0 V0]; exact equiv_id _)
  -- Lift dv0(α) and dv1(β.f) through H0.s0
  have hdv0α : IsH1Inv H0 ((dv0.level 1).onObj α) := dv0.preserves_IsH1Inv hα
  have hdv1β : IsH1Inv H0 ((dv1.level 1).onObj β.f) := dv1.preserves_IsH1Inv hβ
  obtain ⟨a, ⟨p⟩⟩ := hH0.2.2 ⟨(dv0.level 1).onObj α, hdv0α⟩
  obtain ⟨b, ⟨q⟩⟩ := hH0.2.2 ⟨(dv1.level 1).onObj β.f, hdv1β⟩
  obtain ⟨v0, ⟨εβ⟩⟩ := hV0.2.2 (H1.d1.onObj β.f)
  let v : (H0.obj 0).Obj := v0
  -- Key functor equalities into G0
  have h_d0d0 : GrpdFunctor.comp H0.d0 V1.d0 = GrpdFunctor.comp V0.d0 H1.d0 := dv0.nat MonoFin.δ0_1
  have h_d1d0 : GrpdFunctor.comp H0.d1 V1.d0 = GrpdFunctor.comp V0.d0 H1.d1 := dv0.nat MonoFin.δ1_1
  have h_d0d1 : GrpdFunctor.comp H0.d0 V1.d1 = GrpdFunctor.comp V0.d1 H1.d0 := dv1.nat MonoFin.δ0_1
  have h_d1d1 : GrpdFunctor.comp H0.d1 V1.d1 = GrpdFunctor.comp V0.d1 H1.d1 := dv1.nat MonoFin.δ1_1
  have hα0_eq : H0.d0.onObj ((dv0.level 1).onObj α) = V0.d0.onObj (H1.d0.onObj α) :=
    dv0.nat_d0 α
  have hβ1_eq : H0.d1.onObj ((dv1.level 1).onObj β.f) = V0.d1.onObj (H1.d1.onObj β.f) :=
    dv1.nat_d1 β.f
  let p0 : G0.Hom a (V0.d0.onObj (H1.d0.onObj α)) :=
    G0.comp (Grpd.eqToHom hα0_eq)
      (G0.comp (H0.d0.onHom p) (Grpd.eqToHom (simp_d0_s0_obj H0 a).symm))
  let q1 : G0.Hom b (V0.d1.onObj (H1.d1.onObj β.f)) :=
    G0.comp (Grpd.eqToHom hβ1_eq)
      (G0.comp (H0.d1.onHom q) (Grpd.eqToHom (simp_d1_s0_obj H0 b).symm))
  let εβ0 : G0.Hom v (V0.d0.onObj (H1.d1.onObj β.f)) :=
    G0.comp (V0.d0.onHom εβ) (Grpd.eqToHom (simp_d0_s0_obj V0 v).symm)
  let εβ1 : G0.Hom v (V0.d1.onObj (H1.d1.onObj β.f)) :=
    G0.comp (V0.d1.onHom εβ) (Grpd.eqToHom (simp_d1_s0_obj V0 v).symm)
  let κ : G0.Hom a b :=
    G0.comp (G0.inv q1)
      (G0.comp εβ1 (G0.comp (G0.inv εβ0) (G0.comp (V0.d0.onHom β.src) p0)))
  -- Build gluing iso γ_mid : V2.d0 (H1.map monoS1_1 α) → V2.d1 (H1.map monoS0_1 β.f) in Z(2,0)
  have hS1_s0 : GrpdFunctor.comp (H0.map monoS1_1) H0.s0 = H0.map (MonoFin.constZero 2) := by
    dsimp only [SimpGrpd.s0]; rw [← H0.map_comp]; congr 1
  have hS0_s0 : GrpdFunctor.comp (H0.map monoS0_1) H0.s0 = H0.map (MonoFin.constZero 2) := by
    dsimp only [SimpGrpd.s0]; rw [← H0.map_comp]; congr 1
  have hV2d0_S1 : V2.d0.onObj ((H1.map monoS1_1).onObj α) = (H0.map monoS1_1).onObj ((dv0.level 1).onObj α) :=
    (dv0.nat_obj monoS1_1 α).symm
  have hV2d1_S0 : V2.d1.onObj ((H1.map monoS0_1).onObj β.f) = (H0.map monoS0_1).onObj ((dv1.level 1).onObj β.f) :=
    (dv1.nat_obj monoS0_1 β.f).symm
  let γ_mid : (V2.obj 0).Hom (V2.d0.onObj ((H1.map monoS1_1).onObj α))
      (V2.d1.onObj ((H1.map monoS0_1).onObj β.f)) :=
    (V2.obj 0).comp (Grpd.eqToHom hV2d1_S0.symm)
      ((V2.obj 0).comp ((H0.map monoS0_1).onHom q)
        ((V2.obj 0).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS0_s0) b).symm)
          ((V2.obj 0).comp ((H0.map (MonoFin.constZero 2)).onHom κ)
            ((V2.obj 0).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS1_s0) a))
              ((V2.obj 0).comp ((V2.obj 0).inv ((H0.map monoS1_1).onHom p))
                (Grpd.eqToHom hV2d0_S1))))))
  -- Lift along V2's Segal equivalence Z(2,2) ≃ Z(2,1) ×^h_{Z(2,0)} Z(2,1)
  let target : (segalTarget V2 2).Obj :=
    { a := (H1.map monoS1_1).onObj α
      b := (H1.map monoS0_1).onObj β.f
      γ := γ_mid }
  obtain ⟨Θ, ⟨isoΘ⟩⟩ := (hV2 2).2.2 target
  have hinit2 : MonoFin.initSeg 1 = MonoFin.δ2_2 := by
    apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  have hlast2 : MonoFin.lastEdge 1 = MonoFin.δ0_2 := by
    apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  have hΘa : ((segalMap V2 2).onObj Θ).a = V2.d2_2.onObj Θ := by
    dsimp only [segalMap, segalMapPos, GrpdFunctor.comp, GrpdFunctor.id, SimpGrpd.d2_2]
    rw [hinit2]
  have hΘb : ((segalMap V2 2).onObj Θ).b = V2.d0_2.onObj Θ := by
    dsimp only [segalMap, segalMapPos, SimpGrpd.d0_2]
    rw [hlast2]
  let ψ2 : (V2.obj 1).Hom (V2.d2_2.onObj Θ) ((H1.map monoS1_1).onObj α) :=
    (V2.obj 1).comp isoΘ.α (Grpd.eqToHom hΘa.symm)
  let ψ0 : (V2.obj 1).Hom (V2.d0_2.onObj Θ) ((H1.map monoS0_1).onObj β.f) :=
    (V2.obj 1).comp isoΘ.β (Grpd.eqToHom hΘb.symm)
  have hψ_comm : (V2.obj 0).comp (V2.d1.onHom ψ0) (Grpd.eqToHom (simp_d20_obj V2 Θ)) =
      (V2.obj 0).comp γ_mid (V2.d0.onHom ψ2) := by
    have hc := isoΘ.comm
    dsimp only [segalMap, segalMapPos, target, GrpdFunctor.comp, GrpdFunctor.id] at hc
    dsimp only [ψ2, ψ0]
    erw [V2.d1.onComp, V2.d0.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom]
    rw [← (V2.obj 0).comp_assoc (V2.d1.onHom isoΘ.β), grpd_eqToHom_trans]
    rw [(V2.obj 0).comp_assoc γ_mid]
    have hstep := congrArg (fun u => (V2.obj 0).comp u (Grpd.eqToHom (congrArg V2.d0.onObj hΘa.symm))) hc
    dsimp only at hstep
    erw [← (V2.obj 0).comp_assoc (V2.d1.onHom isoΘ.β), grpd_eqToHom_trans] at hstep
    exact hstep
  -- Define the three columns and middle row
  let col2 : (V1.obj 2).Obj := ((vertMap Z MonoFin.δ2_2).level 2).onObj Θ
  let col1 : (V1.obj 2).Obj := ((vertMap Z MonoFin.δ1_2).level 2).onObj Θ
  let col0 : (V1.obj 2).Obj := ((vertMap Z MonoFin.δ0_2).level 2).onObj Θ
  let midRow : (H1.obj 2).Obj := V2.d1_2.onObj Θ
  have hcol2_d2 : V1.d2_2.onObj col2 = H1.d2_2.onObj (V2.d2_2.onObj Θ) :=
    (vertMap Z MonoFin.δ2_2).nat_obj MonoFin.δ2_2 Θ
  have hcol2_d0 : V1.d0_2.onObj col2 = H1.d2_2.onObj (V2.d0_2.onObj Θ) :=
    (vertMap Z MonoFin.δ2_2).nat_obj MonoFin.δ0_2 Θ
  have hcol2_d1 : V1.d1_2.onObj col2 = H1.d2_2.onObj midRow :=
    (vertMap Z MonoFin.δ2_2).nat_obj MonoFin.δ1_2 Θ
  have hcol1_d2 : V1.d2_2.onObj col1 = H1.d1_2.onObj (V2.d2_2.onObj Θ) :=
    (vertMap Z MonoFin.δ1_2).nat_obj MonoFin.δ2_2 Θ
  have hcol1_d0 : V1.d0_2.onObj col1 = H1.d1_2.onObj (V2.d0_2.onObj Θ) :=
    (vertMap Z MonoFin.δ1_2).nat_obj MonoFin.δ0_2 Θ
  have hcol1_d1 : V1.d1_2.onObj col1 = H1.d1_2.onObj midRow :=
    (vertMap Z MonoFin.δ1_2).nat_obj MonoFin.δ1_2 Θ
  have hcol0_d2 : V1.d2_2.onObj col0 = H1.d0_2.onObj (V2.d2_2.onObj Θ) :=
    (vertMap Z MonoFin.δ0_2).nat_obj MonoFin.δ2_2 Θ
  have hcol0_d0 : V1.d0_2.onObj col0 = H1.d0_2.onObj (V2.d0_2.onObj Θ) :=
    (vertMap Z MonoFin.δ0_2).nat_obj MonoFin.δ0_2 Θ
  have hcol0_d1 : V1.d1_2.onObj col0 = H1.d0_2.onObj midRow :=
    (vertMap Z MonoFin.δ0_2).nat_obj MonoFin.δ1_2 Θ
  -- Simplicial identities for H1.map monoS1_1 and H1.map monoS0_1
  have hS1_d2 : GrpdFunctor.comp H1.d2_2 (H1.map monoS1_1) = GrpdFunctor.id (H1.obj 1) := by
    dsimp only [SimpGrpd.d2_2]; rw [← H1.map_comp]
    have hm : MonoFin.comp monoS1_1 MonoFin.δ2_2 = MonoFin.id 1 := by
      apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hm, H1.map_id]
  have hS1_d1 : GrpdFunctor.comp H1.d1_2 (H1.map monoS1_1) = GrpdFunctor.id (H1.obj 1) := by
    dsimp only [SimpGrpd.d1_2]; rw [← H1.map_comp]
    have hm : MonoFin.comp monoS1_1 MonoFin.δ1_2 = MonoFin.id 1 := by
      apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hm, H1.map_id]
  have hS1_d0 : GrpdFunctor.comp H1.d0_2 (H1.map monoS1_1) = GrpdFunctor.comp H1.s0 H1.d0 := by
    dsimp only [SimpGrpd.d0_2, SimpGrpd.s0, SimpGrpd.d0]; rw [← H1.map_comp, ← H1.map_comp]
    congr 1; apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  have hS0_d2 : GrpdFunctor.comp H1.d2_2 (H1.map monoS0_1) = GrpdFunctor.comp H1.s0 H1.d1 := by
    dsimp only [SimpGrpd.d2_2, SimpGrpd.s0, SimpGrpd.d1]; rw [← H1.map_comp, ← H1.map_comp]
    congr 1; apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  have hS0_d1 : GrpdFunctor.comp H1.d1_2 (H1.map monoS0_1) = GrpdFunctor.id (H1.obj 1) := by
    dsimp only [SimpGrpd.d1_2]; rw [← H1.map_comp]
    have hm : MonoFin.comp monoS0_1 MonoFin.δ1_2 = MonoFin.id 1 := by
      apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hm, H1.map_id]
  have hS0_d0 : GrpdFunctor.comp H1.d0_2 (H1.map monoS0_1) = GrpdFunctor.id (H1.obj 1) := by
    dsimp only [SimpGrpd.d0_2]; rw [← H1.map_comp]
    have hm : MonoFin.comp monoS0_1 MonoFin.δ0_2 = MonoFin.id 1 := by
      apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hm, H1.map_id]
  let φ2_col1 : (V1.obj 1).Hom (V1.d2_2.onObj col1) α :=
    (V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS1_d1) α))
      ((V1.obj 1).comp (H1.d1_2.onHom ψ2) (Grpd.eqToHom hcol1_d2))
  let φ0_col1 : (V1.obj 1).Hom (V1.d0_2.onObj col1) β.f :=
    (V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS0_d1) β.f))
      ((V1.obj 1).comp (H1.d1_2.onHom ψ0) (Grpd.eqToHom hcol1_d0))
  refine ⟨col1, φ2_col1, φ0_col1, ?_⟩
  -- Step A: Left column col2 produces φ2 : H1.d2_2 midRow → α
  let c2_bot : (V1.obj 1).Hom (V1.d2_2.onObj col2) α :=
    (V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS1_d2) α))
      ((V1.obj 1).comp (H1.d2_2.onHom ψ2) (Grpd.eqToHom hcol2_d2))
  let c2_top : (V1.obj 1).Hom (V1.d0_2.onObj col2) (V1.s0.onObj (H0.s0.onObj v)) :=
    (V1.obj 1).comp (Grpd.eqToHom (sv.nat_s0 v))
      ((V1.obj 1).comp (H1.s0.onHom ((H1.obj 0).inv εβ))
        ((V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS0_d2) β.f))
          ((V1.obj 1).comp (H1.d2_2.onHom ψ0) (Grpd.eqToHom hcol2_d0))))
  let py_left : (V1.obj 0).Hom (V1.d0.onObj (V1.d2_2.onObj col2)) (H0.s0.onObj v) :=
    (V1.obj 0).comp (Grpd.eqToHom (simp_d1_s0_obj V1 (H0.s0.onObj v)))
      ((V1.obj 0).comp (V1.d1.onHom c2_top) (Grpd.eqToHom (simp_d20_obj V1 col2)))
  let α_fib_left : HomFiberObj V1 (V1.d1.onObj α) (H0.s0.onObj v) :=
    ⟨α, (V1.obj 0).id (V1.d1.onObj α),
     (V1.obj 0).comp py_left ((V1.obj 0).inv (V1.d0.onHom c2_bot))⟩
  let h_fib_left : HomFiberObj V1 (V1.d1.onObj α) (H0.s0.onObj v) :=
    ⟨H1.d2_2.onObj midRow,
     (V1.obj 0).comp (V1.d1.onHom (Grpd.eqToHom hcol2_d1))
       ((V1.obj 0).comp (Grpd.eqToHom (simp_d21_obj V1 col2))
         ((V1.obj 0).inv (V1.d1.onHom c2_bot))),
     (V1.obj 0).comp (Grpd.eqToHom (simp_d0_s0_obj V1 (H0.s0.onObj v)))
       ((V1.obj 0).comp (V1.d0.onHom c2_top)
         ((V1.obj 0).comp (Grpd.eqToHom (simp_d01_obj V1 col2))
           (V1.d0.onHom (Grpd.eqToHom hcol2_d1.symm))))⟩
  have hcomp_left : H1CompRel V1 (idFiber V1 (H0.s0.onObj v)) α_fib_left h_fib_left := by
    refine ⟨col2, c2_bot, c2_top, Grpd.eqToHom hcol2_d1,
      (V1.obj 0).inv (V1.d1.onHom c2_bot), py_left,
      (V1.obj 0).comp (Grpd.eqToHom (simp_d0_s0_obj V1 (H0.s0.onObj v))) (V1.d0.onHom c2_top),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (V1.obj 0).comp_inv _
    · dsimp only [α_fib_left]; erw [← (V1.obj 0).comp_assoc, (V1.obj 0).inv_comp, (V1.obj 0).comp_id]
    · dsimp only [idFiber, py_left]
      erw [grpd_inv_comp, grpd_inv_comp, grpd_eqToHom_inv, grpd_eqToHom_inv]
      erw [(V1.obj 0).comp_assoc (Grpd.eqToHom _), (V1.obj 0).comp_assoc (Grpd.eqToHom _)]
      erw [grpd_eqToHom_trans, grpd_eqToHom_self, (V1.obj 0).id_comp]
      erw [(V1.obj 0).comp_assoc (V1.d1.onHom c2_top), (V1.obj 0).comp_inv, (V1.obj 0).id_comp]
    · rfl
    · rfl
    · dsimp only [h_fib_left]
      erw [← (V1.obj 0).comp_assoc, ← (V1.obj 0).comp_assoc, ← (V1.obj 0).comp_assoc]
      erw [← V1.d0.onComp, grpd_eqToHom_trans, grpd_eqToHom_self, V1.d0.onId, (V1.obj 0).comp_id]
      erw [(V1.obj 0).comp_assoc]
  have hrel_left : HomFiberRel V1 h_fib_left α_fib_left :=
    h1_comp_func_rel hV1 (homFiberRel_refl _) (homFiberRel_refl _) hcomp_left (h1_comp_units V1 α_fib_left).1
  obtain ⟨φ2, _, hφ2_tgt⟩ := hrel_left
  -- Step B: Right column col0 produces φ0 : H1.d0_2 midRow → β.f
  obtain ⟨u0, ⟨εα⟩⟩ := hV0.2.2 (H1.d0.onObj α)
  let u : (H0.obj 0).Obj := u0
  let c0_bot : (V1.obj 1).Hom (V1.d2_2.onObj col0) (V1.s0.onObj (H0.s0.onObj u)) :=
    (V1.obj 1).comp (Grpd.eqToHom (sv.nat_s0 u))
      ((V1.obj 1).comp (H1.s0.onHom ((H1.obj 0).inv εα))
        ((V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS1_d0) α))
          ((V1.obj 1).comp (H1.d0_2.onHom ψ2) (Grpd.eqToHom hcol0_d2))))
  let c0_top : (V1.obj 1).Hom (V1.d0_2.onObj col0) β.f :=
    (V1.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hS0_d0) β.f))
      ((V1.obj 1).comp (H1.d0_2.onHom ψ0) (Grpd.eqToHom hcol0_d0))
  let py_right : (V1.obj 0).Hom (V1.d0.onObj (V1.d2_2.onObj col0)) (H0.s0.onObj u) :=
    (V1.obj 0).comp (Grpd.eqToHom (simp_d0_s0_obj V1 (H0.s0.onObj u))) (V1.d0.onHom c0_bot)
  let β_fib_right : HomFiberObj V1 (H0.s0.onObj u) (V1.d0.onObj β.f) :=
    ⟨β.f, (V1.obj 0).comp (V1.d1.onHom c0_top)
          ((V1.obj 0).comp (Grpd.eqToHom (simp_d20_obj V1 col0)) ((V1.obj 0).inv py_right)),
     (V1.obj 0).id (V1.d0.onObj β.f)⟩
  let h_fib_right : HomFiberObj V1 (H0.s0.onObj u) (V1.d0.onObj β.f) :=
    ⟨H1.d0_2.onObj midRow,
     (V1.obj 0).comp (V1.d1.onHom (Grpd.eqToHom hcol0_d1))
       ((V1.obj 0).comp (Grpd.eqToHom (simp_d21_obj V1 col0))
         ((V1.obj 0).comp ((V1.obj 0).inv (V1.d1.onHom c0_bot))
           (Grpd.eqToHom (simp_d1_s0_obj V1 (H0.s0.onObj u)).symm))),
     (V1.obj 0).comp (V1.d0.onHom c0_top)
       ((V1.obj 0).comp (Grpd.eqToHom (simp_d01_obj V1 col0))
         (V1.d0.onHom (Grpd.eqToHom hcol0_d1.symm)))⟩
  have hcomp_right : H1CompRel V1 β_fib_right (idFiber V1 (H0.s0.onObj u)) h_fib_right := by
    refine ⟨col0, c0_bot, c0_top, Grpd.eqToHom hcol0_d1,
      (V1.obj 0).comp ((V1.obj 0).inv (V1.d1.onHom c0_bot))
        (Grpd.eqToHom (simp_d1_s0_obj V1 (H0.s0.onObj u)).symm),
      py_right, V1.d0.onHom c0_top, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · erw [(V1.obj 0).comp_assoc, (V1.obj 0).comp_inv, (V1.obj 0).id_comp]; rfl
    · rfl
    · rfl
    · exact (V1.obj 0).id_comp _
    · rfl
    · dsimp only [h_fib_right]
      erw [← (V1.obj 0).comp_assoc, ← (V1.obj 0).comp_assoc, ← V1.d0.onComp]
      erw [grpd_eqToHom_trans, grpd_eqToHom_self, V1.d0.onId, (V1.obj 0).comp_id]
  have hrel_right : HomFiberRel V1 h_fib_right β_fib_right :=
    h1_comp_func_rel hV1 (homFiberRel_refl _) (homFiberRel_refl _) hcomp_right (h1_comp_units V1 β_fib_right).2
  obtain ⟨φ0, _, hφ0_tgt⟩ := hrel_right
  -- Step C: Show V0.d0 maps the middle-vertex iso of midRow to V0.d0(β.src), hence by faithfulness it equals β.src
  have hmid_eq : (H1.obj 0).comp (H1.d1.onHom φ0)
      ((H1.obj 0).comp (Grpd.eqToHom (simp_d20_obj H1 midRow))
        ((H1.obj 0).inv (H1.d0.onHom φ2))) = β.src := by
    apply hV0d0.1
    -- Helper: simplify H0.d0 (H0.d2_2 γ_mid)
    have hH0_d2_S1 : GrpdFunctor.comp H0.d2_2 (H0.map monoS1_1) = GrpdFunctor.id (H0.obj 1) := by
      dsimp only [SimpGrpd.d2_2]; rw [← H0.map_comp]
      have hm : MonoFin.comp monoS1_1 MonoFin.δ2_2 = MonoFin.id 1 := by
        apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hm, H0.map_id]
    have hH0_d2_S0 : GrpdFunctor.comp H0.d2_2 (H0.map monoS0_1) = GrpdFunctor.comp H0.s0 H0.d1 := by
      dsimp only [SimpGrpd.d2_2, SimpGrpd.s0, SimpGrpd.d1]; rw [← H0.map_comp, ← H0.map_comp]
      congr 1; apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    have hH0_d0_d2_c2 : GrpdFunctor.comp H0.d0 (GrpdFunctor.comp H0.d2_2 (H0.map (MonoFin.constZero 2))) =
        GrpdFunctor.id G0 := by
      dsimp only [SimpGrpd.d0, SimpGrpd.d2_2]; rw [← H0.map_comp, ← H0.map_comp]
      have hm : MonoFin.comp (MonoFin.comp (MonoFin.constZero 2) MonoFin.δ2_2) MonoFin.δ0_1 = MonoFin.id 0 := by
        apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl
      rw [hm]; exact H0.map_id 0
    have hH0_d0_d2_S0 : GrpdFunctor.comp H0.d0 (GrpdFunctor.comp H0.d2_2 (H0.map monoS0_1)) = H0.d1 := by
      rw [hH0_d2_S0]
      change GrpdFunctor.comp (GrpdFunctor.comp H0.d0 H0.s0) H0.d1 = H0.d1
      rw [simp_d0_s0 H0]; rfl
    have hH0_d0_d2_S1 : GrpdFunctor.comp H0.d0 (GrpdFunctor.comp H0.d2_2 (H0.map monoS1_1)) = H0.d0 := by
      rw [hH0_d2_S1]; rfl
    -- Compute (H0.d0 ∘ H0.d2_2)(γ_mid) in G0!
    have hγ_eval : G0.comp (Grpd.eqToHom (show H0.d0.onObj (H0.d2_2.onObj (V2.d1.onObj ((H1.map monoS0_1).onObj β.f))) =
          V0.d1.onObj (H1.d1.onObj β.f) from
          (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d1_S0)).trans
            ((congrFun (congrArg GrpdFunctor.onObj hH0_d0_d2_S0) _).trans hβ1_eq)))
        (G0.comp (H0.d0.onHom (H0.d2_2.onHom γ_mid))
          (Grpd.eqToHom (show V0.d0.onObj (H1.d0.onObj α) =
            H0.d0.onObj (H0.d2_2.onObj (V2.d0.onObj ((H1.map monoS1_1).onObj α))) from
            hα0_eq.symm.trans ((congrFun (congrArg GrpdFunctor.onObj hH0_d0_d2_S1) _).symm.trans
              (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d0_S1.symm)))))) =
        G0.comp εβ1 (G0.comp (G0.inv εβ0) (V0.d0.onHom β.src)) := by
      have hq' := grpdFunctor_eq_hom' hH0_d0_d2_S0 q
      have hk' := grpdFunctor_eq_hom' hH0_d0_d2_c2 κ
      have hp' := grpdFunctor_eq_hom' hH0_d0_d2_S1 p
      have hpinv : H0.d0.onHom (H0.d2_2.onHom ((V2.obj 0).inv ((H0.map monoS1_1).onHom p))) =
          G0.inv (H0.d0.onHom (H0.d2_2.onHom ((H0.map monoS1_1).onHom p))) := by
        rw [functor_onHom_inv, functor_onHom_inv]
      have hγ_split : H0.d0.onHom (H0.d2_2.onHom γ_mid) =
          G0.comp (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d1_S0.symm)))
            (G0.comp (H0.d0.onHom (H0.d2_2.onHom ((H0.map monoS0_1).onHom q)))
              (G0.comp (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_s0) b).symm)))
                (G0.comp (H0.d0.onHom (H0.d2_2.onHom ((H0.map (MonoFin.constZero 2)).onHom κ)))
                  (G0.comp (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj (congrFun (congrArg GrpdFunctor.onObj hS1_s0) a))))
                    (G0.comp (G0.inv (H0.d0.onHom (H0.d2_2.onHom ((H0.map monoS1_1).onHom p))))
                      (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d0_S1)))))))) := by
        dsimp only [γ_mid, H0, V2, G0]
        simp only [GrpdFunctor.onComp, functor_onHom_eqToHom]
        erw [functor_onHom_eqToHom, functor_onHom_eqToHom, hpinv]
        rfl
      rw [hγ_split]
      dsimp only [GrpdFunctor.comp, GrpdFunctor.id, H0, V0, V2, G0] at hq' hk' hp' ⊢
      erw [hq', hk', hp']
      dsimp only [κ, q1, p0, H0, V0, V2, G0]
      erw [grpd_inv_comp, grpd_inv_comp, grpd_eqToHom_inv, grpd_eqToHom_inv]
      simp only [← Grpd.comp_assoc, grpd_eqToHom_comp_right, grpd_eqToHom_trans]
      exact grpd_hgamma_eval_close (Z.obj (pairIdx 0 0)) ((horizSlice Z 0).d1.onHom q)
        εβ1 εβ0 ((vertSlice Z 0).d0.onHom β.src) ((horizSlice Z 0).d0.onHom p)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _
    -- Now relate H0.d0 (V1.d0 φ2) and H0.d1 (V1.d0 φ0) to V0.d0 (H1.d0 (H1.d2_2 ψ0))!
    -- From hφ0_tgt: V1.d0 φ0 = V1.d0 c0_top ∘ eqToHom
    dsimp only [α_fib_left, h_fib_left, β_fib_right, h_fib_right] at hφ2_tgt hφ0_tgt
    rw [(V1.obj 0).id_comp] at hφ0_tgt
    have h0_φ2 := congrArg H0.d0.onHom hφ2_tgt
    have h1_φ0 := congrArg H0.d1.onHom hφ0_tgt
    -- Step C1: From h1_φ0, express V0.d0 (H1.d1 φ0) in terms of V0.d0 (H1.d1 (H1.d0_2 ψ0))
    have h_v0d0_φ0 : V0.d0.onHom (H1.d1.onHom φ0) =
        G0.comp (Grpd.eqToHom (congrArg V0.d0.onObj (congrArg H1.d1.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d0) β.f))))
          (G0.comp (V0.d0.onHom (H1.d1.onHom (H1.d0_2.onHom ψ0)))
            (Grpd.eqToHom (show V0.d0.onObj (H1.d1.onObj (H1.d0_2.onObj midRow)) =
                V0.d0.onObj (H1.d1.onObj (H1.d0_2.onObj (V2.d0_2.onObj Θ))) from by
              have h1 := congrArg V0.d0.onObj (congrArg H1.d1.onObj hcol0_d1.symm)
              have h2 := congrArg H0.d1.onObj (simp_d01_obj V1 col0)
              have h3 := congrArg V0.d0.onObj (congrArg H1.d1.onObj hcol0_d0)
              exact (dv0.nat_d1 _).symm.trans ((congrArg H0.d1.onObj (congrArg V1.d0.onObj hcol0_d1.symm)).trans
                (h2.trans ((congrArg H0.d1.onObj (congrArg V1.d0.onObj hcol0_d0)).trans (dv0.nat_d1 _))))))) := by
      have hnat0 := grpdFunctor_eq_hom' h_d1d0.symm φ0
      dsimp only [GrpdFunctor.comp] at hnat0
      rw [hnat0, h1_φ0]
      have hnat_ψ0 := grpdFunctor_eq_hom' h_d1d0 (H1.d0_2.onHom ψ0)
      have hc0_split : H0.d1.onHom (V1.d0.onHom c0_top) =
          G0.comp (Grpd.eqToHom (congrArg H0.d1.onObj (congrArg V1.d0.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d0) β.f))))
            (G0.comp (H0.d1.onHom (V1.d0.onHom (H1.d0_2.onHom ψ0)))
              (Grpd.eqToHom (congrArg H0.d1.onObj (congrArg V1.d0.onObj hcol0_d0)))) := by
        dsimp only [c0_top, H0, H1, V1, G0]
        erw [GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp,
          functor_onHom_eqToHom, functor_onHom_eqToHom, functor_onHom_eqToHom, functor_onHom_eqToHom]
        rfl
      dsimp only [GrpdFunctor.comp, H0, H1, V0, V1, G0] at hnat_ψ0 hc0_split ⊢
      simp only [GrpdFunctor.onComp, functor_onHom_eqToHom]
      rw [hc0_split, hnat_ψ0]
      simp only [← Grpd.comp_assoc, grpd_eqToHom_trans]
      exact grpd_hv0d0_phi0_close (Z.obj (pairIdx 0 0))
        ((vertSlice Z 0).d0.onHom ((horizSlice Z 1).d1.onHom ((horizSlice Z 1).d0_2.onHom ψ0)))
        _ _ _ _ _ _ _ _ _
    -- Step C2: Simplify H0.d0 (py_left ∘ (V1.d0 c2_bot)⁻¹) using hψ_comm and hγ_eval!
    have h_v0d0_φ2_eq : G0.comp (V0.d0.onHom β.src) (V0.d0.onHom (H1.d0.onHom φ2)) =
        G0.comp (Grpd.eqToHom ((congrArg V0.d0.onObj (congrArg H1.d0.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d2) β.f))).trans
            (congrArg V0.d0.onObj (simp_d0_s0_obj H1 (H1.d1.onObj β.f)))))
          (G0.comp (V0.d0.onHom (H1.d0.onHom (H1.d2_2.onHom ψ0)))
            (Grpd.eqToHom (show V0.d0.onObj (H1.d0.onObj (H1.d2_2.onObj midRow)) =
                V0.d0.onObj (H1.d0.onObj (H1.d2_2.onObj (V2.d0_2.onObj Θ))) from by
              exact (dv0.nat_d0 _).symm.trans ((congrArg H0.d0.onObj (congrArg V1.d0.onObj hcol2_d1.symm)).trans
                ((congrArg H0.d0.onObj (simp_d01_obj V1 col2)).trans
                  ((congrArg H0.d0.onObj (congrArg V1.d0.onObj hcol2_d0)).trans (dv0.nat_d0 _))))))) := by
      -- First simplify py_left ∘ (V1.d0 c2_bot)⁻¹ in V1.obj 0 via hψ_comm!
      have h_v1d1_d2 : GrpdFunctor.comp V1.d1 H1.d2_2 = GrpdFunctor.comp H0.d2_2 V2.d1 :=
        (dv1.nat MonoFin.δ2_2).symm
      have h_v1d0_d2 : GrpdFunctor.comp V1.d0 H1.d2_2 = GrpdFunctor.comp H0.d2_2 V2.d0 :=
        (dv0.nat MonoFin.δ2_2).symm
      have hpy_simp : (V1.obj 0).comp py_left ((V1.obj 0).inv (V1.d0.onHom c2_bot)) =
          (V1.obj 0).comp (Grpd.eqToHom (simp_d1_s0_obj V1 (H0.s0.onObj v)))
            ((V1.obj 0).comp (V1.d1.onHom (Grpd.eqToHom (sv.nat_s0 v)))
              ((V1.obj 0).comp (V1.d1.onHom (H1.s0.onHom ((H1.obj 0).inv εβ)))
                ((V1.obj 0).comp (Grpd.eqToHom (show H0.d2_2.onObj (V2.d1.onObj ((H1.map monoS0_1).onObj β.f)) =
                    V1.d1.onObj (H1.s0.onObj (H1.d1.onObj β.f)) from
                    (congrFun (congrArg GrpdFunctor.onObj h_v1d1_d2) _).symm.trans
                      (congrArg V1.d1.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d2) β.f))))
                  ((V1.obj 0).comp (H0.d2_2.onHom γ_mid)
                    (Grpd.eqToHom (show V1.d0.onObj α = H0.d2_2.onObj (V2.d0.onObj ((H1.map monoS1_1).onObj α)) from
                      (congrArg V1.d0.onObj (congrFun (congrArg GrpdFunctor.onObj hS1_d2) α)).symm.trans
                        (congrFun (congrArg GrpdFunctor.onObj h_v1d0_d2) _))))))) := by
        have h1 := grpdFunctor_eq_hom' h_v1d1_d2 ψ0
        have h2 := grpdFunctor_eq_hom' h_v1d0_d2 ψ2
        have hψ_d2 := congrArg H0.d2_2.onHom hψ_comm
        have hc2t_d1 : V1.d1.onHom c2_top =
            (V1.obj 0).comp (Grpd.eqToHom (congrArg V1.d1.onObj (sv.nat_s0 v)))
              ((V1.obj 0).comp (V1.d1.onHom (H1.s0.onHom ((H1.obj 0).inv εβ)))
                ((V1.obj 0).comp (Grpd.eqToHom (congrArg V1.d1.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d2) β.f)))
                  ((V1.obj 0).comp (V1.d1.onHom (H1.d2_2.onHom ψ0))
                    (Grpd.eqToHom (congrArg V1.d1.onObj hcol2_d0))))) := by
          dsimp only [c2_top, H0, H1, V1]
          erw [GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp,
            functor_onHom_eqToHom, functor_onHom_eqToHom, functor_onHom_eqToHom]
          rfl
        have hc2b_d0 : V1.d0.onHom c2_bot =
            (V1.obj 0).comp (Grpd.eqToHom (congrArg V1.d0.onObj (congrFun (congrArg GrpdFunctor.onObj hS1_d2) α)))
              ((V1.obj 0).comp (V1.d0.onHom (H1.d2_2.onHom ψ2))
                (Grpd.eqToHom (congrArg V1.d0.onObj hcol2_d2))) := by
          dsimp only [c2_bot, H0, H1, V1]
          erw [GrpdFunctor.onComp, GrpdFunctor.onComp, functor_onHom_eqToHom, functor_onHom_eqToHom]
          rfl
        dsimp only [GrpdFunctor.comp, H0, H1, V1, V2] at h1 h2 hc2t_d1 hc2b_d0 hψ_d2 ⊢
        dsimp only [py_left, H0, H1, V1, V2]
        rw [hc2t_d1, hc2b_d0]
        simp only [GrpdFunctor.onComp, functor_onHom_eqToHom] at hψ_d2
        erw [h1, h2]
        simp only [← Grpd.comp_assoc]
        erw [functor_onHom_eqToHom]
        exact grpd_hpy_simp_close (Z.obj (pairIdx 1 0))
          ((vertSlice Z 1).d1.onHom ((horizSlice Z 1).s0.onHom ((Z.obj (pairIdx 0 1)).inv εβ)))
          ((horizSlice Z 0).d2_2.onHom ((vertSlice Z 2).d1.onHom ψ0))
          ((horizSlice Z 0).d2_2.onHom ((vertSlice Z 2).d0.onHom ψ2))
          ((horizSlice Z 0).d2_2.onHom γ_mid)
          _ hψ_d2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      -- Now apply H0.d0 to hφ2_tgt with hpy_simp substituted!
      rw [hpy_simp] at hφ2_tgt
      have h0_φ2' := congrArg H0.d0.onHom hφ2_tgt
      -- Evaluate H0.d0 on both sides of hφ2_tgt, then cancel (εβ0)⁻¹ on the left!
      have h_d0_s0_H1 : GrpdFunctor.comp H0.d0 (GrpdFunctor.comp V1.d1 H1.s0) = V0.d1 := by
        change GrpdFunctor.comp (GrpdFunctor.comp H0.d0 V1.d1) H1.s0 = V0.d1
        rw [h_d0d1]
        have hs := simp_d0_s0 H1
        have hcomp : GrpdFunctor.comp V0.d1 (GrpdFunctor.comp H1.d0 H1.s0) =
            GrpdFunctor.comp V0.d1 (GrpdFunctor.id (H1.obj 0)) := congrArg (GrpdFunctor.comp V0.d1) hs
        exact hcomp
      have h_d0_v0_H1 : GrpdFunctor.comp H0.d0 (GrpdFunctor.comp V1.d0 H1.s0) = V0.d0 := by
        change GrpdFunctor.comp (GrpdFunctor.comp H0.d0 V1.d0) H1.s0 = V0.d0
        rw [h_d0d0]
        have hs := simp_d0_s0 H1
        have hcomp : GrpdFunctor.comp V0.d0 (GrpdFunctor.comp H1.d0 H1.s0) =
            GrpdFunctor.comp V0.d0 (GrpdFunctor.id (H1.obj 0)) := congrArg (GrpdFunctor.comp V0.d0) hs
        exact hcomp
      have hc2t_d0 : H0.d0.onHom (V1.d0.onHom c2_top) =
          G0.comp (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg V1.d0.onObj (sv.nat_s0 v))))
            (G0.comp (H0.d0.onHom (V1.d0.onHom (H1.s0.onHom ((H1.obj 0).inv εβ))))
              (G0.comp (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg V1.d0.onObj (congrFun (congrArg GrpdFunctor.onObj hS0_d2) β.f))))
                (G0.comp (H0.d0.onHom (V1.d0.onHom (H1.d2_2.onHom ψ0)))
                  (Grpd.eqToHom (congrArg H0.d0.onObj (congrArg V1.d0.onObj hcol2_d0)))))) := by
        dsimp only [c2_top, H0, H1, V1, G0]
        erw [GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp,
          GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp, GrpdFunctor.onComp,
          functor_onHom_eqToHom, functor_onHom_eqToHom, functor_onHom_eqToHom,
          functor_onHom_eqToHom, functor_onHom_eqToHom, functor_onHom_eqToHom]
        rfl
      dsimp only [H0, H1, V0, V1, G0] at h0_φ2' hc2t_d0
      simp only [GrpdFunctor.onComp, functor_onHom_eqToHom] at h0_φ2'
      rw [hc2t_d0] at h0_φ2'
      have hε1_nat := grpdFunctor_eq_hom' h_d0_s0_H1 ((H1.obj 0).inv εβ)
      have hε0_nat := grpdFunctor_eq_hom' h_d0_v0_H1 ((H1.obj 0).inv εβ)
      have hφ2_nat := grpdFunctor_eq_hom' h_d0d0 φ2
      have hψ0_nat := grpdFunctor_eq_hom' h_d0d0 (H1.d2_2.onHom ψ0)
      dsimp only [GrpdFunctor.comp, H0, H1, V0, V1, G0] at hε1_nat hε0_nat hφ2_nat hψ0_nat
      erw [hε1_nat, hε0_nat, hφ2_nat, hψ0_nat] at h0_φ2'
      -- Substitute hγ_eval into LHS of h0_φ2'
      have hγ_eval' : H0.d0.onHom (H0.d2_2.onHom γ_mid) =
          G0.comp (Grpd.eqToHom (show V0.d1.onObj (H1.d1.onObj β.f) =
              H0.d0.onObj (H0.d2_2.onObj (V2.d1.onObj ((H1.map monoS0_1).onObj β.f))) from
              ((congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d1_S0)).trans
                ((congrFun (congrArg GrpdFunctor.onObj hH0_d0_d2_S0) _).trans hβ1_eq)).symm))
            (G0.comp εβ1 (G0.comp (G0.inv εβ0) (G0.comp (V0.d0.onHom β.src)
              (Grpd.eqToHom (show H0.d0.onObj (H0.d2_2.onObj (V2.d0.onObj ((H1.map monoS1_1).onObj α))) =
                V0.d0.onObj (H1.d0.onObj α) from
                (hα0_eq.symm.trans ((congrFun (congrArg GrpdFunctor.onObj hH0_d0_d2_S1) _).symm.trans
                  (congrArg H0.d0.onObj (congrArg H0.d2_2.onObj hV2d0_S1.symm)))).symm))))) := by
        apply grpd_comp_left_cancel G0 (Grpd.eqToHom _)
        apply grpd_comp_right_cancel G0 (Grpd.eqToHom _)
        rw [← G0.comp_assoc, hγ_eval]
        simp only [← G0.comp_assoc, grpd_eqToHom_comp_right, grpd_eqToHom_trans, grpd_eqToHom_self,
          G0.id_comp, G0.comp_id]
      dsimp only [H0, H1, V0, V1, V2, G0] at hγ_eval'
      rw [hγ_eval'] at h0_φ2'
      dsimp only [εβ1, εβ0, H0, H1, V0, V1, V2, G0] at h0_φ2'
      erw [functor_onHom_eqToHom, functor_onHom_eqToHom] at h0_φ2'
      simp only [functor_onHom_inv, grpd_inv_comp, grpd_eqToHom_inv, ← Grpd.comp_assoc,
        grpd_eqToHom_comp_right, grpd_eqToHom_trans] at h0_φ2'
      exact grpd_hv0d0_phi2_close (Z.obj (pairIdx 0 0))
        ((vertSlice Z 0).d1.onHom εβ) ((vertSlice Z 0).d0.onHom εβ)
        ((vertSlice Z 0).d0.onHom β.src)
        ((vertSlice Z 0).d0.onHom ((horizSlice Z 1).d0.onHom φ2))
        ((vertSlice Z 0).d0.onHom ((horizSlice Z 1).d0.onHom ((horizSlice Z 1).d2_2.onHom ψ0)))
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0_φ2' _ _
    -- Step C3: Equate the RHS of h_v0d0_φ0 and h_v0d0_φ2_eq via simp_d20_nat H1 ψ0!
    erw [V0.d0.onComp, V0.d0.onComp, functor_onHom_eqToHom, functor_onHom_inv]
    apply grpd_comp_right_cancel G0 (V0.d0.onHom (H1.d0.onHom φ2))
    erw [← G0.comp_assoc, ← G0.comp_assoc, G0.inv_comp, G0.comp_id]
    rw [h_v0d0_φ0, h_v0d0_φ2_eq]
    have hψ0_d20 : G0.comp (V0.d0.onHom (H1.d1.onHom (H1.d0_2.onHom ψ0)))
          (Grpd.eqToHom (congrArg V0.d0.onObj (simp_d20_obj H1 (V2.d0_2.onObj Θ)))) =
        G0.comp (Grpd.eqToHom (congrArg V0.d0.onObj (simp_d20_obj H1 ((H1.map monoS0_1).onObj β.f))))
          (V0.d0.onHom (H1.d0.onHom (H1.d2_2.onHom ψ0))) := by
      have h := congrArg V0.d0.onHom (simp_d20_nat H1 ψ0)
      dsimp only [H0, H1, V0, V1, V2, G0] at h ⊢
      simp only [GrpdFunctor.onComp, functor_onHom_eqToHom] at h
      exact h
    exact grpd_sandwich_eq G0 hψ0_d20 _ _ _ _ _
  -- Step D: midRow witnesses H1CompRel H1 β (selfFiber H1 α) mid_fib!
  let mid_fib : HomFiberObj H1 (H1.d1.onObj α) (H1.d1.onObj α) :=
    ⟨H1.d1_2.onObj midRow,
     (H1.obj 0).comp (Grpd.eqToHom (simp_d21_obj H1 midRow)) ((H1.obj 0).inv (H1.d1.onHom φ2)),
     (H1.obj 0).comp β.tgt ((H1.obj 0).comp (H1.d0.onHom φ0) (Grpd.eqToHom (simp_d01_obj H1 midRow)))⟩
  have hmid_comp : H1CompRel H1 β (selfFiber H1 α) mid_fib := by
    refine ⟨midRow, φ2, φ0, (H1.obj 1).id (H1.d1_2.onObj midRow),
      (H1.obj 0).inv (H1.d1.onHom φ2), H1.d0.onHom φ2, (H1.obj 0).comp β.tgt (H1.d0.onHom φ0),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (H1.obj 0).comp_inv _
    · exact (H1.obj 0).id_comp _
    · exact hmid_eq
    · rfl
    · dsimp only [mid_fib]; rw [H1.d1.onId, (H1.obj 0).id_comp]
    · dsimp only [mid_fib]; rw [H1.d0.onId, (H1.obj 0).comp_id, (H1.obj 0).comp_assoc]
  have hmid_rel : HomFiberRel H1 mid_fib (idFiber H1 (H1.d1.onObj α)) :=
    h1_comp_func_rel hH1 (homFiberRel_refl _) (homFiberRel_refl _) hmid_comp hcomp
  obtain ⟨ξ, _, _⟩ := hmid_rel
  obtain ⟨a', ⟨εa'⟩⟩ := hV0.2.2 (H1.d1.onObj α)
  have hiso_v1 : (V1.obj 1).Hom (V1.s0.onObj (H0.s0.onObj a')) (V1.d1_2.onObj col1) :=
    (V1.obj 1).comp (Grpd.eqToHom hcol1_d1.symm)
      ((V1.obj 1).comp ((V1.obj 1).inv ξ)
        ((V1.obj 1).comp (H1.s0.onHom εa') (Grpd.eqToHom (sv.nat_s0 a').symm)))
  exact isH1Inv_of_iso hiso_v1 ((s0ToInv V1).onObj (H0.s0.onObj a')).property

/-- 2-Fold Eckmann–Hilton completeness step: in a 2-uple Segal space `Z` with
    `IsGrpdEquiv V0.s0`, `IsComplete H0`, and `IsComplete V1`, we have `IsComplete H1`. -/
theorem isComplete_2fold_step (Z : NSimpGrpd 2)
    (hH1 : IsSegal (horizSlice Z 1))
    (hV1 : IsSegal (vertSlice Z 1))
    (hV2 : IsSegal (vertSlice Z 2))
    (hV0 : IsGrpdEquiv (vertSlice Z 0).s0)
    (hH0 : IsComplete (horizSlice Z 0))
    (hV1c : IsComplete (vertSlice Z 1)) :
    IsComplete (horizSlice Z 1) := by
  let H0 := horizSlice Z 0
  let H1 := horizSlice Z 1
  let V0 := vertSlice Z 0
  let V1 := vertSlice Z 1
  let sv : SimpGrpdMap H0 H1 := horizMap Z (MonoFin.constZero 1)
  let dv1 : SimpGrpdMap H1 H0 := horizMap Z MonoFin.δ1_1
  -- Show sv.onInv is an equivalence of groupoids!
  have hsv_inv : IsGrpdEquiv sv.onInv := by
    refine ⟨fun {x y} f1 f2 h => hV1c.1 f1 f2 h, fun {x y} g => hV1c.2.1 g, ?_⟩
    intro ⟨α, hα⟩
    -- First show IsH1Inv V1 α using exists_vert_comp_inv twice + isH1Inv_of_left_right_inv!
    have hαV : IsH1Inv V1 α := by
      have ⟨β, hL, hR⟩ := hα
      -- β.f is also H1-invertible (with α as its inverse)!
      have hβ_inv : IsH1Inv H1 β.f := by
        let α_fib : HomFiberObj H1 (H1.d0.onObj β.f) (H1.d1.onObj β.f) :=
          ⟨α, β.tgt, β.src⟩
        have h1 := h1CompRel_transport_endpoints ((H1.obj 0).inv β.src) ((H1.obj 0).inv β.tgt) β.src hR
        have h2 := h1CompRel_transport_endpoints β.tgt β.src ((H1.obj 0).inv β.tgt) hL
        have hαL : H1CompRel H1 α_fib (selfFiber H1 β.f) (idFiber H1 (H1.d1.onObj β.f)) := by
          refine h1CompRel_respects_rel ?_ ?_ ?_ h1
          · refine ⟨(H1.obj 1).id α, ?_, ?_⟩
            · simp [selfFiber, α_fib, grpd_inv_inv, (H1.obj 0).id_comp, H1.d1.onId]
            · simp [selfFiber, α_fib, (H1.obj 0).comp_id, H1.d0.onId]
          · refine ⟨(H1.obj 1).id β.f, ?_, ?_⟩
            · simp [selfFiber, (H1.obj 0).comp_inv, (H1.obj 0).id_comp, H1.d1.onId]
            · simp [selfFiber, (H1.obj 0).inv_comp, (H1.obj 0).comp_id, H1.d0.onId]
          · refine ⟨H1.s0.onHom β.src, ?_, ?_⟩
            · dsimp only [idFiber]
              apply grpd_comp_left_cancel (H1.obj 0) (Grpd.eqToHom (simp_d1_s0_obj H1 (H1.d1.onObj β.f)))
              rw [(H1.obj 0).comp_assoc, simp_d1_s0_nat H1 β.src]
              rw [← (H1.obj 0).comp_assoc β.src, (H1.obj 0).comp_assoc (Grpd.eqToHom _)]
              rw [grpd_eqToHom_trans, grpd_eqToHom_self, (H1.obj 0).id_comp, (H1.obj 0).comp_inv]
              rw [grpd_eqToHom_trans, grpd_eqToHom_self]
            · dsimp only [idFiber]
              rw [simp_d0_s0_nat H1 β.src]
        have hαR : H1CompRel H1 (selfFiber H1 β.f) α_fib (idFiber H1 (H1.d0.onObj β.f)) := by
          refine h1CompRel_respects_rel ?_ ?_ ?_ h2
          · refine ⟨(H1.obj 1).id β.f, ?_, ?_⟩
            · simp [selfFiber, (H1.obj 0).comp_inv, (H1.obj 0).id_comp, H1.d1.onId]
            · simp [selfFiber, (H1.obj 0).inv_comp, (H1.obj 0).comp_id, H1.d0.onId]
          · refine ⟨(H1.obj 1).id α, ?_, ?_⟩
            · simp [selfFiber, α_fib, (H1.obj 0).id_comp, H1.d1.onId]
            · simp [selfFiber, α_fib, (H1.obj 0).comp_id, H1.d0.onId]
          · refine ⟨H1.s0.onHom ((H1.obj 0).inv β.tgt), ?_, ?_⟩
            · dsimp only [idFiber]
              apply grpd_comp_left_cancel (H1.obj 0) (Grpd.eqToHom (simp_d1_s0_obj H1 (H1.d0.onObj β.f)))
              rw [(H1.obj 0).comp_assoc, simp_d1_s0_nat H1 ((H1.obj 0).inv β.tgt)]
              rw [← (H1.obj 0).comp_assoc ((H1.obj 0).inv β.tgt), (H1.obj 0).comp_assoc (Grpd.eqToHom _)]
              rw [grpd_eqToHom_trans, grpd_eqToHom_self, (H1.obj 0).id_comp, (H1.obj 0).inv_comp]
              rw [grpd_eqToHom_trans, grpd_eqToHom_self]
            · dsimp only [idFiber]
              rw [simp_d0_s0_nat H1 ((H1.obj 0).inv β.tgt)]
        exact ⟨α_fib, hαL, hαR⟩
      -- Left vertical inverse of α: call exists_vert_comp_inv on (α, β)
      obtain ⟨σL, φ2L, φ0L, hσL_inv⟩ := exists_vert_comp_inv Z hH1 hV1 hV2 hV0 hH0 α β hα hβ_inv hL
      let bL : HomFiberObj V1 (V1.d0.onObj α) (V1.d0.onObj β.f) :=
        ⟨β.f, (V1.obj 0).comp (V1.d1.onHom φ0L)
          ((V1.obj 0).comp (Grpd.eqToHom (simp_d20_obj V1 σL)) ((V1.obj 0).inv (V1.d0.onHom φ2L))),
         (V1.obj 0).id (V1.d0.onObj β.f)⟩
      let cL : HomFiberObj V1 (V1.d1.onObj α) (V1.d0.onObj β.f) :=
        ⟨V1.d1_2.onObj σL,
         (V1.obj 0).comp (Grpd.eqToHom (simp_d21_obj V1 σL)) ((V1.obj 0).inv (V1.d1.onHom φ2L)),
         (V1.obj 0).comp (V1.d0.onHom φ0L) (Grpd.eqToHom (simp_d01_obj V1 σL))⟩
      have hba : H1CompRel V1 bL (selfFiber V1 α) cL := by
        refine ⟨σL, φ2L, φ0L, (V1.obj 1).id (V1.d1_2.onObj σL),
          (V1.obj 0).inv (V1.d1.onHom φ2L), V1.d0.onHom φ2L, V1.d0.onHom φ0L, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (V1.obj 0).comp_inv _
        · exact (V1.obj 0).id_comp _
        · rfl
        · exact (V1.obj 0).id_comp _
        · dsimp only [cL]; rw [V1.d1.onId, (V1.obj 0).id_comp]
        · dsimp only [cL]; rw [V1.d0.onId, (V1.obj 0).comp_id]
      -- Right vertical inverse of α: call exists_vert_comp_inv on (β.f, α_fib)
      let α_fib : HomFiberObj H1 (H1.d0.onObj β.f) (H1.d1.onObj β.f) := ⟨α, β.tgt, β.src⟩
      have hα_comp : H1CompRel H1 α_fib (selfFiber H1 β.f) (idFiber H1 (H1.d1.onObj β.f)) := by
        have h1 := h1CompRel_transport_endpoints ((H1.obj 0).inv β.src) ((H1.obj 0).inv β.tgt) β.src hR
        refine h1CompRel_respects_rel ?_ ?_ ?_ h1
        · refine ⟨(H1.obj 1).id α, ?_, ?_⟩
          · simp [selfFiber, α_fib, grpd_inv_inv, (H1.obj 0).id_comp, H1.d1.onId]
          · simp [selfFiber, α_fib, (H1.obj 0).comp_id, H1.d0.onId]
        · refine ⟨(H1.obj 1).id β.f, ?_, ?_⟩
          · simp [selfFiber, (H1.obj 0).comp_inv, (H1.obj 0).id_comp, H1.d1.onId]
          · simp [selfFiber, (H1.obj 0).inv_comp, (H1.obj 0).comp_id, H1.d0.onId]
        · refine ⟨H1.s0.onHom β.src, ?_, ?_⟩
          · dsimp only [idFiber]
            apply grpd_comp_left_cancel (H1.obj 0) (Grpd.eqToHom (simp_d1_s0_obj H1 (H1.d1.onObj β.f)))
            rw [(H1.obj 0).comp_assoc, simp_d1_s0_nat H1 β.src]
            rw [← (H1.obj 0).comp_assoc β.src, (H1.obj 0).comp_assoc (Grpd.eqToHom _)]
            rw [grpd_eqToHom_trans, grpd_eqToHom_self, (H1.obj 0).id_comp, (H1.obj 0).comp_inv]
            rw [grpd_eqToHom_trans, grpd_eqToHom_self]
          · dsimp only [idFiber]
            rw [simp_d0_s0_nat H1 β.src]
      obtain ⟨σR, φ2R, φ0R, hσR_inv⟩ := exists_vert_comp_inv Z hH1 hV1 hV2 hV0 hH0 β.f α_fib hβ_inv hα hα_comp
      let bR : HomFiberObj V1 (V1.d1.onObj β.f) (V1.d1.onObj α) :=
        ⟨β.f, (V1.obj 0).id (V1.d1.onObj β.f),
         (V1.obj 0).comp (V1.d1.onHom φ0R)
           ((V1.obj 0).comp (Grpd.eqToHom (simp_d20_obj V1 σR)) ((V1.obj 0).inv (V1.d0.onHom φ2R)))⟩
      let cR : HomFiberObj V1 (V1.d1.onObj β.f) (V1.d0.onObj α) :=
        ⟨V1.d1_2.onObj σR,
         (V1.obj 0).comp (Grpd.eqToHom (simp_d21_obj V1 σR)) ((V1.obj 0).inv (V1.d1.onHom φ2R)),
         (V1.obj 0).comp (V1.d0.onHom φ0R) (Grpd.eqToHom (simp_d01_obj V1 σR))⟩
      have hab' : H1CompRel V1 (selfFiber V1 α) bR cR := by
        refine ⟨σR, φ2R, φ0R, (V1.obj 1).id (V1.d1_2.onObj σR),
          (V1.obj 0).inv (V1.d1.onHom φ2R),
          (V1.obj 0).comp (V1.d1.onHom φ0R) (Grpd.eqToHom (simp_d20_obj V1 σR)),
          V1.d0.onHom φ0R, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (V1.obj 0).comp_inv _
        · dsimp only [bR]
          rw [← (V1.obj 0).comp_assoc, ← (V1.obj 0).comp_assoc, (V1.obj 0).inv_comp, (V1.obj 0).comp_id]
        · dsimp only [selfFiber]
          rw [(V1.obj 0).comp_assoc, (V1.obj 0).comp_inv]
        · exact (V1.obj 0).id_comp _
        · dsimp only [cR]; rw [V1.d1.onId, (V1.obj 0).id_comp]
        · dsimp only [cR]; rw [V1.d0.onId, (V1.obj 0).comp_id]
      exact isH1Inv_of_left_right_inv V1 hV1 α bL cL hba hσL_inv bR cR hab' hσR_inv
    -- Lift α through V1.s0
    obtain ⟨f, ⟨e⟩⟩ := hV1c.2.2 ⟨α, hαV⟩
    have hdv1_sv : GrpdFunctor.comp (dv1.level 1) (sv.level 1) = GrpdFunctor.id (H0.obj 1) := by
      dsimp only [dv1, sv, horizMap, H0, H1, horizSlice]
      rw [← n2Map_comp]
      have hm1 : MonoFin.comp (MonoFin.id 1) (MonoFin.id 1) = MonoFin.id 1 := by apply monoFin_ext; intro i; rfl
      have hm2 : MonoFin.comp (MonoFin.constZero 1) MonoFin.δ1_1 = MonoFin.id 0 := by
        apply monoFin_ext; intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl
      rw [hm1, hm2, n2Map_id]
    have hf_iso : (H0.obj 1).Hom ((dv1.level 1).onObj α) f :=
      (H0.obj 1).comp (Grpd.eqToHom (congrFun (congrArg GrpdFunctor.onObj hdv1_sv) f))
        ((dv1.level 1).onHom ((V1.obj 1).inv e))
    have hf_inv : IsH1Inv H0 f := isH1Inv_of_iso hf_iso (dv1.preserves_IsH1Inv hα)
    exact ⟨⟨f, hf_inv⟩, ⟨e⟩⟩
  let η : GrpdNatIso (GrpdFunctor.comp (s0ToInv H1) (sv.level 0)) (GrpdFunctor.comp sv.onInv (s0ToInv H0)) :=
    { hom := fun x => @Grpd.eqToHom (H1.obj 1) _ _ (sv.nat_s0 x)
      natural := fun {x y} φ => sv.nat_s0_hom φ }
  have hcomp : IsGrpdEquiv (GrpdFunctor.comp sv.onInv (s0ToInv H0)) := equiv_comp hsv_inv hH0
  have hcomp' : IsGrpdEquiv (GrpdFunctor.comp (s0ToInv H1) (sv.level 0)) :=
    (equiv_iff_of_natIso η).mpr hcomp
  exact equiv_of_comp_left hV0 hcomp'

/-! ### Step 4: Counting `1`s After Coordinate `m` & `part2_canonical_reduction` -/

def onesAfterAux {n : Nat} (m : Fin n) (idx : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      onesAfterAux m idx k (Nat.le_of_succ_le hk) +
        if m.val < k ∧ idx ⟨k, hk⟩ = 1 then 1 else 0

def onesAfter {n : Nat} (m : Fin n) (idx : Fin n → Nat) : Nat :=
  onesAfterAux m idx n (Nat.le_refl n)

theorem onesAfterAux_zero_iff {n : Nat} (m : Fin n) (idx : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      onesAfterAux m idx k hk = 0 ↔
        ∀ (r : Fin n), r.val < k → m.val < r.val → idx r ≠ 1
  | 0, _ => ⟨fun _ r hr => by omega, fun _ => rfl⟩
  | k + 1, hk => by
    constructor
    · intro h r hr hmr
      dsimp only [onesAfterAux] at h
      have h1 : onesAfterAux m idx k (Nat.le_of_succ_le hk) = 0 := by omega
      have h2 : (if m.val < k ∧ idx ⟨k, hk⟩ = 1 then 1 else 0) = 0 := by omega
      by_cases hrk : r.val < k
      · exact (onesAfterAux_zero_iff m idx k (Nat.le_of_succ_le hk)).mp h1 r hrk hmr
      · have hrval : r.val = k := by omega
        have hreq : r = ⟨k, hk⟩ := Fin.ext hrval
        subst hreq
        intro hEq
        simp [hmr, hEq] at h2
    · intro h
      dsimp only [onesAfterAux]
      have h1 : onesAfterAux m idx k (Nat.le_of_succ_le hk) = 0 :=
        (onesAfterAux_zero_iff m idx k (Nat.le_of_succ_le hk)).mpr
          (fun r hr hmr => h r (Nat.lt_succ_of_lt hr) hmr)
      have h2 : ¬ (m.val < k ∧ idx ⟨k, hk⟩ = 1) := by
        intro ⟨hmr, hEq⟩
        exact h ⟨k, hk⟩ (Nat.lt_succ_self k) hmr hEq
      simp [h1, h2]

theorem exists_one_after_of_pos {n : Nat} (m : Fin n) (idx : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      0 < onesAfterAux m idx k hk →
      ∃ (r : Fin n), r.val < k ∧ m.val < r.val ∧ idx r = 1
  | 0, _, h => by dsimp only [onesAfterAux] at h; omega
  | k + 1, hk, h => by
    dsimp only [onesAfterAux] at h
    by_cases hterm : m.val < k ∧ idx ⟨k, hk⟩ = 1
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hterm.1, hterm.2⟩
    · simp only [hterm, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨r, hr, hmr, h1⟩ := exists_one_after_of_pos m idx k (Nat.le_of_succ_le hk) h
      exact ⟨r, Nat.lt_succ_of_lt hr, hmr, h1⟩

theorem onesAfterAux_update_zero {n : Nat} (m r : Fin n) (hmr : m.val < r.val)
    (idx : Fin n → Nat) (hr1 : idx r = 1) :
    ∀ (k : Nat) (hk : k ≤ n),
      onesAfterAux m (updateIdx idx r 0) k hk + (if r.val < k then 1 else 0) =
      onesAfterAux m idx k hk
  | 0, _ => by dsimp only [onesAfterAux]; rfl
  | k + 1, hk => by
    dsimp only [onesAfterAux]
    have ih := onesAfterAux_update_zero m r hmr idx hr1 k (Nat.le_of_succ_le hk)
    cases Nat.decEq r.val k with
    | isTrue hrk =>
      have hreq : (⟨k, hk⟩ : Fin n) = r := Fin.ext hrk.symm
      have h1 : r.val < k + 1 := by omega
      have h2 : ¬ (r.val < k) := by omega
      have h3 : updateIdx idx r 0 ⟨k, hk⟩ = 0 := by
        dsimp only [updateIdx]; rw [if_pos hreq]
      have h4 : idx ⟨k, hk⟩ = 1 := by rw [hreq]; exact hr1
      have h5 : m.val < k := by omega
      rw [if_pos h1, h3, h4]
      rw [if_neg h2, Nat.add_zero] at ih
      rw [if_neg (fun h => Nat.zero_ne_one h.2), if_pos ⟨h5, rfl⟩, Nat.add_zero, ih]
    | isFalse hrk =>
      have hne : (⟨k, hk⟩ : Fin n) ≠ r := fun h => hrk (congrArg Fin.val h).symm
      have hupd : updateIdx idx r 0 ⟨k, hk⟩ = idx ⟨k, hk⟩ := by
        dsimp only [updateIdx]; rw [if_neg hne]
      rw [hupd]
      cases Nat.decLt r.val k with
      | isTrue hlt =>
        have hlt' : r.val < k + 1 := Nat.lt_succ_of_lt hlt
        rw [if_pos hlt']
        rw [if_pos hlt] at ih
        rw [Nat.add_right_comm, ih]
      | isFalse hlt =>
        have hlt' : ¬ (r.val < k + 1) := by omega
        rw [if_neg hlt', Nat.add_zero]
        rw [if_neg hlt, Nat.add_zero] at ih
        rw [ih]

/-- Two slices along coordinate `m` whose indices agree off `m` are strictly equal `SimpGrpd`s. -/
theorem slice_eq_of_eq_off_m {n : Nat} (X : NSimpGrpd n) (m : Fin n)
    {idx1 idx2 : Fin n → Nat} (h : ∀ r : Fin n, r ≠ m → idx1 r = idx2 r) :
    IsComplete (X.slice m idx1) ↔ IsComplete (X.slice m idx2) := by
  have hupd : ∀ k : Nat, updateIdx idx1 m k = updateIdx idx2 m k := by
    intro k; funext r; dsimp only [updateIdx]
    by_cases hr : r = m
    · simp [hr]
    · simp [hr, h r hr]
  let F : SimpGrpdMap (X.slice m idx1) (X.slice m idx2) :=
    { level := fun k => X.map (fun r => MonoFin.cast (congrFun (hupd k) r) rfl (MonoFin.id (updateIdx idx1 m k r)))
      nat := fun {a b} f => by
        dsimp only [NSimpGrpd.slice]
        rw [← X.map_comp, ← X.map_comp]
        congr 1; funext r
        refine monoFin_comp_cast_id _ _ _ _ (fun i j hij => ?_)
        by_cases hr : r = m
        · rw [dif_pos hr, dif_pos hr]
          have hi : i.val < a + 1 := by
            have h := i.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
          exact (monoFin_cast_val_eq _ _ _ i ⟨i.val, hi⟩ rfl).trans
            (monoFin_cast_val_eq _ _ _ j ⟨i.val, hi⟩ hij.symm).symm
        · rw [dif_neg hr, dif_neg hr]
          have hi : i.val < idx2 r + 1 := by
            have h := i.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
          have hj : j.val < idx1 r + 1 := by
            have h := j.isLt; simp only [updateIdx, hr, ↓reduceIte] at h; exact h
          exact (monoFin_cast_val_eq _ _ (MonoFin.id (idx2 r)) i ⟨i.val, hi⟩ rfl).trans
            (hij.trans (monoFin_cast_val_eq _ _ (MonoFin.id (idx1 r)) j ⟨j.val, hj⟩ rfl).symm) }
  have hF : ∀ k, IsGrpdEquiv (F.level k) := fun k => by
    have hgen : ∀ (α β : Fin n → Nat) (he : α = β),
        IsGrpdEquiv (X.map (fun r => MonoFin.cast (congrFun he r) rfl (MonoFin.id (α r)))) := by
      intro α β he; subst he
      have hid : (fun r => MonoFin.cast (congrFun (Eq.refl α) r) rfl (MonoFin.id (α r))) =
          fun r => MonoFin.id (α r) := by
        funext r; apply monoFin_ext; intro i; apply Fin.ext; erw [monoFin_cast_id_fn]
      rw [hid, X.map_id]; exact equiv_id _
    exact hgen _ _ (hupd k)
  exact F.isComplete_iff (hF 0) (hF 1) (hF 2)

/-- Decidable check for whether some coordinate `r < m` has `idx r = 0`. -/
private theorem hasZeroBefore {n : Nat} (idx : Fin n → Nat) : (k : Nat) → k ≤ n →
    (∃ r : Fin n, r.val < k ∧ idx r = 0) ∨ (∀ r : Fin n, r.val < k → idx r ≠ 0)
  | 0, _ => Or.inr (fun r hr => by omega)
  | k + 1, hk =>
    match hasZeroBefore idx k (Nat.le_of_succ_le hk) with
    | Or.inl ⟨r, hr, h0⟩ => Or.inl ⟨r, Nat.lt_succ_of_lt hr, h0⟩
    | Or.inr hall =>
      if h0 : idx ⟨k, hk⟩ = 0 then
        Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, h0⟩
      else
        Or.inr (fun r hr => by
          by_cases hrk : r.val < k
          · exact hall r hrk
          · have hrval : r.val = k := by omega
            have hreq : r = ⟨k, hk⟩ := Fin.ext hrval
            rw [hreq]; exact h0)

/-- Part 2: In an `n`-fold Segal space `X`, completeness of all `n` canonical slices
    implies completeness of every 1-dimensional slice `X.slice m idx`. -/
theorem part2_canonical_reduction {n : Nat} (X : NSimpGrpd n) (hX : IsNFoldSegal X) :
    (∀ m : Fin n, IsComplete (X.slice m (canonicalIdx m))) →
    ∀ (m : Fin n) (idx : Fin n → Nat), IsComplete (X.slice m idx) := by
  intro hCanon
  apply (part1_binary_reduction X hX.1).mpr
  -- Downward induction on m via d := n - 1 - m.val
  have hDown : ∀ (d : Nat) (m : Fin n), n - 1 - m.val ≤ d →
      ∀ (idx : Fin n → Nat), (∀ r : Fin n, r ≠ m → idx r ≤ 1) →
      IsComplete (X.slice m idx) := by
    intro d
    induction d with
    | zero =>
      intro m hmd idx hbin
      match hasZeroBefore idx m.val (Nat.le_of_lt m.isLt) with
      | Or.inl ⟨r, hrm, hr0⟩ => exact isComplete_of_zero_before X hX.2 m r idx hrm hr0
      | Or.inr hnozero =>
        have hoff : ∀ r : Fin n, r ≠ m → idx r = canonicalIdx m r := by
          intro r hrm
          dsimp only [canonicalIdx]
          by_cases hlt : r.val < m.val
          · have hne0 := hnozero r hlt
            have hle1 := hbin r hrm
            rw [if_pos hlt]; omega
          · exfalso
            have : r.val ≠ m.val := fun h => hrm (Fin.ext h)
            omega
        exact (slice_eq_of_eq_off_m X m hoff).mpr (hCanon m)
    | succ d ih_down =>
      intro m hmd idx hbin
      -- Induct on onesAfter m idx
      have hInner : ∀ (c : Nat) (idx : Fin n → Nat),
          onesAfter m idx = c →
          (∀ r : Fin n, r ≠ m → idx r ≤ 1) →
          IsComplete (X.slice m idx) := by
        intro c
        induction c with
        | zero =>
          intro idx hc hbin'
          match hasZeroBefore idx m.val (Nat.le_of_lt m.isLt) with
          | Or.inl ⟨r, hrm, hr0⟩ => exact isComplete_of_zero_before X hX.2 m r idx hrm hr0
          | Or.inr hnozero =>
            have hno1 := (onesAfterAux_zero_iff m idx n (Nat.le_refl n)).mp hc
            have hoff : ∀ r : Fin n, r ≠ m → idx r = canonicalIdx m r := by
              intro r hrm
              dsimp only [canonicalIdx]
              have hle1 := hbin' r hrm
              by_cases hlt : r.val < m.val
              · have hne0 := hnozero r hlt
                rw [if_pos hlt]; omega
              · have hgt : m.val < r.val := by
                  have : r.val ≠ m.val := fun h => hrm (Fin.ext h)
                  omega
                have hne1 := hno1 r r.isLt hgt
                rw [if_neg hlt]; omega
            exact (slice_eq_of_eq_off_m X m hoff).mpr (hCanon m)
        | succ c ih_c =>
          intro idx hc hbin'
          have hpos : 0 < onesAfterAux m idx n (Nat.le_refl n) := by
            change 0 < onesAfter m idx; omega
          obtain ⟨r, _, hmr, hr1⟩ := exists_one_after_of_pos m idx n (Nat.le_refl n) hpos
          have hmr_ne : m ≠ r := fun h => by rw [h] at hmr; omega
          let Z : NSimpGrpd 2 := sub2Simp X m r hmr_ne idx
          -- Transfer Segal conditions to Z's slices
          have hH1_seg : IsSegal (horizSlice Z 1) :=
            segal_of_simpEquiv (horizSub2Map X m r hmr_ne idx 1)
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 1) (hX.1 m (updateIdx idx r 1))
          have hV1_seg : IsSegal (vertSlice Z 1) :=
            segal_of_simpEquiv (vertSub2Map X m r hmr_ne idx 1)
              (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 1) (hX.1 r (updateIdx idx m 1))
          have hV2_seg : IsSegal (vertSlice Z 2) :=
            segal_of_simpEquiv (vertSub2Map X m r hmr_ne idx 2)
              (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 2) (hX.1 r (updateIdx idx m 2))
          -- V0.s0 is an equivalence because m < r and (updateIdx idx m 0) m = 0!
          have hV0_s0_X : IsGrpdEquiv (X.slice r (updateIdx idx m 0)).s0 :=
            s0_isGrpdEquiv_of_zero_before X hX.2 r m (updateIdx idx m 0) hmr (by simp [updateIdx])
          have hV0_s0 : IsGrpdEquiv (vertSlice Z 0).s0 := by
            let F0 := vertSub2Map X m r hmr_ne idx 0
            have hnat := F0.nat (MonoFin.constZero 1)
            have hRHS : IsGrpdEquiv (GrpdFunctor.comp (X.slice r (updateIdx idx m 0)).s0 (F0.level 0)) :=
              equiv_comp hV0_s0_X (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 0 0)
            dsimp only [SimpGrpd.s0] at hRHS ⊢
            rw [hnat] at hRHS
            exact equiv_of_comp_right (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 0 1) hRHS
          -- H0 is complete by inner IH (onesAfter decreased by 1!)
          have hH0_X : IsComplete (X.slice m (updateIdx idx r 0)) := by
            apply ih_c (updateIdx idx r 0)
            · have hdec := onesAfterAux_update_zero m r hmr idx hr1 n (Nat.le_refl n)
              simp only [r.isLt, ↓reduceIte] at hdec
              change onesAfter m (updateIdx idx r 0) + 1 = onesAfter m idx at hdec
              omega
            · intro s hsm
              dsimp only [updateIdx]
              by_cases hsr : s = r
              · simp [hsr]
              · simp [hsr]; exact hbin' s hsm
          have hH0_c : IsComplete (horizSlice Z 0) :=
            ((horizSub2Map X m r hmr_ne idx 0).isComplete_iff
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 0 0)
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 0 1)
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 0 2)).mpr hH0_X
          -- V1 is complete by outer downward IH (n - 1 - r.val ≤ d!)
          have hV1_X : IsComplete (X.slice r (updateIdx idx m 1)) := by
            apply ih_down r (by omega) (updateIdx idx m 1)
            intro s hsr
            dsimp only [updateIdx]
            by_cases hsm : s = m
            · simp [hsm]
            · simp [hsm]; exact hbin' s hsm
          have hV1_c : IsComplete (vertSlice Z 1) :=
            ((vertSub2Map X m r hmr_ne idx 1).isComplete_iff
              (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 1 0)
              (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 1 1)
              (vertSub2Map_isGrpdEquiv X m r hmr_ne idx 1 2)).mpr hV1_X
          -- Apply 2-fold Eckmann–Hilton step!
          have hH1_c : IsComplete (horizSlice Z 1) :=
            isComplete_2fold_step Z hH1_seg hV1_seg hV2_seg hV0_s0 hH0_c hV1_c
          have hH1_X : IsComplete (X.slice m (updateIdx idx r 1)) :=
            ((horizSub2Map X m r hmr_ne idx 1).isComplete_iff
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 1 0)
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 1 1)
              (horizSub2Map_isGrpdEquiv X m r hmr_ne idx 1 2)).mp hH1_c
          have hEq_idx : updateIdx idx r 1 = idx := by
            funext s; dsimp only [updateIdx]; by_cases hsr : s = r
            · subst hsr; simp [hr1]
            · simp [hsr]
          rw [hEq_idx] at hH1_X
          exact hH1_X
      exact hInner (onesAfter m idx) idx rfl hbin
  exact fun m idx hbin =>
    hDown (n - 1 - m.val) m (Nat.le_refl _) idx (fun r hr => by rcases hbin r hr with h | h <;> omega)


/-! ## Section C: Minimality Counterexamples (Part 3) -/

/-- Discrete groupoid on a type `T` (only equality morphisms). -/
def discGrpd (T : Type) : Grpd where
  Obj := T
  Hom := fun x y => PLift (x = y)
  id := fun _ => ⟨rfl⟩
  comp := fun h2 h1 => ⟨h1.down.trans h2.down⟩
  inv := fun h => ⟨h.down.symm⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Functor between discrete groupoids induced by a function `f : S → T`. -/
def discFunctor {S T : Type} (f : S → T) : GrpdFunctor (discGrpd S) (discGrpd T) where
  onObj := f
  onHom := fun h => ⟨congrArg f h.down⟩
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- A functor between discrete groupoids with a two-sided inverse function is an equivalence. -/
theorem discFunctor_isGrpdEquiv {S T : Type} (f : S → T) (g : T → S)
    (hl : ∀ s, g (f s) = s) (hr : ∀ t, f (g t) = t) :
    IsGrpdEquiv (discFunctor f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ u v _; cases u; cases v; rfl
  · intro x y h
    have hxy : x = y := by rw [← hl x, ← hl y]; exact congrArg g h.down
    exact ⟨⟨hxy⟩, rfl⟩
  · intro t
    exact ⟨g t, ⟨⟨hr t⟩⟩⟩

/-- Converse of `segalStep_isGrpdEquiv`: if every single-step Segal map is an equivalence, `Y` is Segal. -/
theorem isSegal_of_segalStep {Y : SimpGrpd} (hStep : ∀ j : Nat, IsGrpdEquiv (segalStep Y j)) :
    IsSegal Y := by
  intro k
  match k with
  | 0 => exact id_isGrpdEquiv (Y.obj 0)
  | 1 => exact id_isGrpdEquiv (Y.obj 1)
  | j + 2 =>
  induction j with
  | zero =>
    have hM : IsGrpdEquiv (isoCommaMap (v := Y.d1) (v' := Y.d1)
        (segalMap Y 1) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
        (segalTargetPair_snd_comp_segalMap Y 0) rfl) :=
      isoCommaMap_isGrpdEquiv (v := Y.d1) (v' := Y.d1)
        (segalMap Y 1) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
        (segalTargetPair_snd_comp_segalMap Y 0) rfl
        (id_isGrpdEquiv (Y.obj 1)) (id_isGrpdEquiv (Y.obj 1)) (id_isGrpdEquiv (Y.obj 0))
    let M := isoCommaMap (v := Y.d1) (v' := Y.d1)
      (segalMap Y 1) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
      (segalTargetPair_snd_comp_segalMap Y 0) rfl
    have hcomp : GrpdFunctor.comp M (segalStep Y 0) = segalMap Y 2 := by
      have hObj : ∀ σ : (Y.obj 2).Obj, (M.comp (segalStep Y 0)).onObj σ = (segalMap Y 2).onObj σ := by
        intro σ
        dsimp only [GrpdFunctor.comp, M, isoCommaMap, segalStep, segalMap, GrpdFunctor.id]
        apply congrArg (IsoCommaObj.mk _ _)
        simp only [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp]
        rfl
      apply grpdFunctor_ext_isoComma (u := (segalTargetPair Y 0).snd) (v := Y.d1) hObj
      · intro σ τ φ; exact grpd_eqToHom_sandwich (G := segalTarget Y 1) _ _
          ((segalMap Y 1).onHom ((Y.map (MonoFin.initSeg 1)).onHom φ))
      · intro σ τ φ; exact grpd_eqToHom_sandwich (G := Y.obj 1) _ _
          ((Y.map (MonoFin.lastEdge 1)).onHom φ)
    rw [← hcomp]
    exact equiv_comp hM (hStep 0)
  | succ j ih =>
    have h1 : IsGrpdEquiv (segalMap Y (j + 2)) := ih
    let M := isoCommaMap (v := Y.d1) (v' := Y.d1)
      (segalMap Y (j + 2)) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
      (segalTargetPair_snd_comp_segalMap Y (j + 1)) rfl
    have hM : IsGrpdEquiv M :=
      isoCommaMap_isGrpdEquiv (v := Y.d1) (v' := Y.d1)
        (segalMap Y (j + 2)) (GrpdFunctor.id (Y.obj 1)) (GrpdFunctor.id (Y.obj 0))
        (segalTargetPair_snd_comp_segalMap Y (j + 1)) rfl
        h1 (id_isGrpdEquiv (Y.obj 1)) (id_isGrpdEquiv (Y.obj 0))
    have hcomp : GrpdFunctor.comp M (segalStep Y (j + 1)) = segalMap Y (j + 3) := by
      have hObj : ∀ σ : (Y.obj (j + 3)).Obj,
          (M.comp (segalStep Y (j + 1))).onObj σ = (segalMap Y (j + 3)).onObj σ := by
        intro σ
        dsimp only [GrpdFunctor.comp, M, isoCommaMap, segalStep, segalMap, GrpdFunctor.id]
        apply congrArg (IsoCommaObj.mk _ _)
        simp only [grpd_eqToHom_trans, grpd_eqToHom_self, (Y.obj 0).id_comp]
        rfl
      apply grpdFunctor_ext_isoComma (u := (segalTargetPair Y (j + 1)).snd) (v := Y.d1) hObj
      · intro σ τ φ; exact grpd_eqToHom_sandwich (G := segalTarget Y (j + 2)) _ _
          ((segalMap Y (j + 2)).onHom ((Y.map (MonoFin.initSeg (j + 2))).onHom φ))
      · intro σ τ φ; exact grpd_eqToHom_sandwich (G := Y.obj 1) _ _
          ((Y.map (MonoFin.lastEdge (j + 2))).onHom φ)
    rw [← hcomp]
    exact equiv_comp hM (hStep (j + 1))

/-- For a discrete simplicial groupoid, `segalStep Y j` is an equivalence iff matching pairs glue uniquely. -/
theorem segalStep_isGrpdEquiv_of_disc {Y : SimpGrpd} {j : Nat}
    {T0 T1 T2 T3 : Type}
    (h0 : Y.obj 0 = discGrpd T0) (h1 : Y.obj 1 = discGrpd T1)
    (h2 : Y.obj (j + 1) = discGrpd T2) (h3 : Y.obj (j + 2) = discGrpd T3)
    (hUnique : ∀ σ τ : (Y.obj (j + 2)).Obj,
      (Y.map (MonoFin.initSeg (j + 1))).onObj σ = (Y.map (MonoFin.initSeg (j + 1))).onObj τ →
      (Y.map (MonoFin.lastEdge (j + 1))).onObj σ = (Y.map (MonoFin.lastEdge (j + 1))).onObj τ →
      σ = τ)
    (hGlue : ∀ (a : (Y.obj (j + 1)).Obj) (b : (Y.obj 1).Obj),
      (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))).onObj a = Y.d1.onObj b →
      ∃ σ : (Y.obj (j + 2)).Obj,
        (Y.map (MonoFin.initSeg (j + 1))).onObj σ = a ∧
        (Y.map (MonoFin.lastEdge (j + 1))).onObj σ = b) :
    IsGrpdEquiv (segalStep Y j) := by
  have discSub : ∀ {G : Grpd} {T : Type}, G = discGrpd T → ∀ {x y : G.Obj} (f g : G.Hom x y), f = g := by
    intro G T hG x y f g; subst hG; cases f; cases g; rfl
  have discEq : ∀ {G : Grpd} {T : Type}, G = discGrpd T → ∀ {x y : G.Obj}, G.Hom x y → x = y := by
    intro G T hG x y f; subst hG; exact f.down
  have hSub0 : ∀ {x y : (Y.obj 0).Obj} (f g : (Y.obj 0).Hom x y), f = g := discSub h0
  have hSub1 : ∀ {x y : (Y.obj 1).Obj} (f g : (Y.obj 1).Hom x y), f = g := discSub h1
  have hSub2 : ∀ {x y : (Y.obj (j + 1)).Obj} (f g : (Y.obj (j + 1)).Hom x y), f = g := discSub h2
  have hSub3 : ∀ {x y : (Y.obj (j + 2)).Obj} (f g : (Y.obj (j + 2)).Hom x y), f = g := discSub h3
  have hEq0 : ∀ {x y : (Y.obj 0).Obj}, (Y.obj 0).Hom x y → x = y := discEq h0
  have hEq1 : ∀ {x y : (Y.obj 1).Obj}, (Y.obj 1).Hom x y → x = y := discEq h1
  have hEq2 : ∀ {x y : (Y.obj (j + 1)).Obj}, (Y.obj (j + 1)).Hom x y → x = y := discEq h2
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ f g _; exact hSub3 f g
  · intro σ τ ψ
    have ha : (Y.map (MonoFin.initSeg (j + 1))).onObj σ = (Y.map (MonoFin.initSeg (j + 1))).onObj τ :=
      hEq2 ψ.α
    have hb : (Y.map (MonoFin.lastEdge (j + 1))).onObj σ = (Y.map (MonoFin.lastEdge (j + 1))).onObj τ :=
      hEq1 ψ.β
    have hστ : σ = τ := hUnique σ τ ha hb
    refine ⟨Grpd.eqToHom hστ, ?_⟩
    apply isoCommaHom_ext
    · exact hSub2 _ _
    · exact hSub1 _ _
  · intro p
    have hγ : (Y.map (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2)))).onObj p.a = Y.d1.onObj p.b :=
      hEq0 p.γ
    rcases hGlue p.a p.b hγ with ⟨σ, ha, hb⟩
    refine ⟨σ, ⟨{ α := Grpd.eqToHom ha, β := Grpd.eqToHom hb, comm := ?_ }⟩⟩
    exact hSub0 _ _

/-- Pointwise addition on `Nat × Nat`. -/
def pairAdd (p q : Nat × Nat) : Nat × Nat := (p.1 + q.1, p.2 + q.2)

theorem pairAdd_zero_left (p : Nat × Nat) : pairAdd (0, 0) p = p := by
  cases p; simp [pairAdd]

theorem pairAdd_zero_right (p : Nat × Nat) : pairAdd p (0, 0) = p := by
  cases p; simp [pairAdd]

theorem pairAdd_assoc (p q r : Nat × Nat) :
    pairAdd (pairAdd p q) r = pairAdd p (pairAdd q r) := by
  cases p; cases q; cases r; simp [pairAdd, Nat.add_assoc]

/-- Sum of `h 0, h 1, ..., h (d - 1)` in `Nat × Nat`. -/
def natSum : Nat → (Nat → Nat × Nat) → Nat × Nat
  | 0, _ => (0, 0)
  | d + 1, h => pairAdd (natSum d h) (h d)

/-- Sum of `h a, h (a + 1), ..., h (b - 1)` in `Nat × Nat`. -/
def natRangeSum (a b : Nat) (h : Nat → Nat × Nat) : Nat × Nat :=
  natSum (b - a) (fun d => h (a + d))

theorem natSum_congr {d : Nat} {h1 h2 : Nat → Nat × Nat} (heq : ∀ i, i < d → h1 i = h2 i) :
    natSum d h1 = natSum d h2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [natSum]
    rw [ih (fun i hi => heq i (by omega)), heq d (by omega)]

theorem natSum_zero {d : Nat} {h : Nat → Nat × Nat} (hz : ∀ i, i < d → h i = (0, 0)) :
    natSum d h = (0, 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [natSum]
    rw [ih (fun i hi => hz i (by omega)), hz d (by omega), pairAdd_zero_left]

theorem natSum_add (d : Nat) (h1 h2 : Nat → Nat × Nat) :
    natSum d (fun i => pairAdd (h1 i) (h2 i)) = pairAdd (natSum d h1) (natSum d h2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [natSum]
    rw [ih]
    cases natSum d h1; cases natSum d h2; cases h1 d; cases h2 d
    simp only [pairAdd, Prod.mk.injEq]; constructor <;> omega

theorem natRangeSum_congr {a b : Nat} {h1 h2 : Nat → Nat × Nat}
    (heq : ∀ v, a ≤ v → v < b → h1 v = h2 v) :
    natRangeSum a b h1 = natRangeSum a b h2 :=
  natSum_congr (fun d hd => heq (a + d) (by omega) (by omega))

theorem natRangeSum_empty {a b : Nat} (hle : b ≤ a) (h : Nat → Nat × Nat) :
    natRangeSum a b h = (0, 0) := by
  dsimp only [natRangeSum]
  have hsub : b - a = 0 := by omega
  rw [hsub]; rfl

theorem natRangeSum_single (a : Nat) (h : Nat → Nat × Nat) :
    natRangeSum a (a + 1) h = h a := by
  dsimp only [natRangeSum]
  have hsub : a + 1 - a = 1 := by omega
  rw [hsub]; dsimp only [natSum]; rw [pairAdd_zero_left, Nat.add_zero]

theorem natRangeSum_split {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (h : Nat → Nat × Nat) :
    pairAdd (natRangeSum a b h) (natRangeSum b c h) = natRangeSum a c h := by
  obtain ⟨k, rfl⟩ : ∃ k, c = b + k := ⟨c - b, by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero, natRangeSum_empty (Nat.le_refl b), pairAdd_zero_right]
  | succ k ih =>
    have h1 : b + (k + 1) - b = (b + k - b) + 1 := by omega
    have h2 : b + (k + 1) - a = (b + k - a) + 1 := by omega
    dsimp only [natRangeSum] at ih ⊢
    rw [h1, h2]
    dsimp only [natSum]
    rw [← pairAdd_assoc, ih (by omega)]
    have heq : b + (b + k - b) = a + (b + k - a) := by omega
    rw [heq]

theorem natRangeSum_bind {a b : Nat} (hab : a ≤ b) (φ : Nat → Nat)
    (hmono : ∀ i, a ≤ i → i < b → φ i ≤ φ (i + 1)) (h : Nat → Nat × Nat) :
    natRangeSum a b (fun i => natRangeSum (φ i) (φ (i + 1)) h) =
    natRangeSum (φ a) (φ b) h := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k with
  | zero =>
    rw [Nat.add_zero, natRangeSum_empty (Nat.le_refl a), natRangeSum_empty (Nat.le_refl (φ a))]
  | succ k ih =>
    have hle_ak : φ a ≤ φ (a + k) := by
      clear ih
      induction k with
      | zero => exact Nat.le_refl _
      | succ k' ih' =>
        exact Nat.le_trans (ih' (fun i hi1 hi2 => hmono i hi1 (by omega)))
          (hmono (a + k') (by omega) (by omega))
    have hstep : φ (a + k) ≤ φ (a + k + 1) := hmono (a + k) (by omega) (by omega)
    have hsplit := natRangeSum_split (a := a) (b := a + k) (c := a + k + 1) (by omega) (by omega)
      (fun i => natRangeSum (φ i) (φ (i + 1)) h)
    rw [← Nat.add_assoc, ← hsplit, ih (fun i hi1 hi2 => hmono i hi1 (by omega)), natRangeSum_single]
    exact natRangeSum_split hle_ak hstep h

theorem natRangeSum_add (a b : Nat) (h1 h2 : Nat → Nat × Nat) :
    natRangeSum a b (fun v => pairAdd (h1 v) (h2 v)) =
    pairAdd (natRangeSum a b h1) (natRangeSum a b h2) :=
  natSum_add (b - a) (fun d => h1 (a + d)) (fun d => h2 (a + d))

theorem natRangeSum_comm (a1 b1 a2 b2 : Nat) (h : Nat → Nat → Nat × Nat) :
    natRangeSum a1 b1 (fun u => natRangeSum a2 b2 (fun v => h u v)) =
    natRangeSum a2 b2 (fun v => natRangeSum a1 b1 (fun u => h u v)) := by
  dsimp only [natRangeSum]
  generalize b1 - a1 = d1
  induction d1 with
  | zero =>
    dsimp only [natSum]
    symm
    exact natSum_zero (fun _ _ => rfl)
  | succ d1 ih =>
    dsimp only [natSum]
    rw [ih, ← natSum_add]

theorem natRangeSum_sum_invariant {a b : Nat} (h1 h2 : Nat → Nat × Nat)
    (hinv : ∀ v, a ≤ v → v < b → (h1 v).1 + (h1 v).2 = (h2 v).1 + (h2 v).2) :
    (natRangeSum a b h1).1 + (natRangeSum a b h1).2 =
    (natRangeSum a b h2).1 + (natRangeSum a b h2).2 := by
  dsimp only [natRangeSum]
  have hgen : ∀ (d : Nat), (∀ i, i < d → (h1 (a + i)).1 + (h1 (a + i)).2 = (h2 (a + i)).1 + (h2 (a + i)).2) →
      (natSum d (fun i => h1 (a + i))).1 + (natSum d (fun i => h1 (a + i))).2 =
      (natSum d (fun i => h2 (a + i))).1 + (natSum d (fun i => h2 (a + i))).2 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hi
      dsimp only [natSum, pairAdd]
      have hprev := ih (fun i hlt => hi i (by omega))
      have hlast := hi d (by omega)
      omega
  exact hgen (b - a) (fun i hi => hinv (a + i) (by omega) (by omega))

/-- Append a natural number to a tuple `Fin k → Nat`. -/
def snocNat {k : Nat} (t : Fin k → Nat) (v : Nat) : Fin (k + 1) → Nat :=
  fun i => if h : i.val < k then t ⟨i.val, h⟩ else v

/-- Iterated box sum over `∏_{i < k} [lo i, hi i)` in `Nat × Nat`. -/
def boxSum : (k : Nat) → (Fin k → Nat) → (Fin k → Nat) → ((Fin k → Nat) → Nat × Nat) → Nat × Nat
  | 0, _, _, g => g (fun i => Fin.elim0 i)
  | k + 1, lo, hi, g =>
    natRangeSum (lo ⟨k, Nat.lt_succ_self k⟩) (hi ⟨k, Nat.lt_succ_self k⟩) (fun v =>
      boxSum k (fun i => lo i.castSucc) (fun i => hi i.castSucc) (fun t => g (snocNat t v)))

theorem boxSum_congr : ∀ {k : Nat} {lo hi : Fin k → Nat} {g1 g2 : (Fin k → Nat) → Nat × Nat},
    (∀ t : Fin k → Nat, (∀ i : Fin k, lo i ≤ t i ∧ t i < hi i) → g1 t = g2 t) →
    boxSum k lo hi g1 = boxSum k lo hi g2
  | 0, _, _, _, _, heq => heq (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | k + 1, lo, hi, g1, g2, heq => by
    dsimp only [boxSum]
    apply natRangeSum_congr
    intro v hv1 hv2
    apply boxSum_congr
    intro t ht
    apply heq (snocNat t v)
    intro i
    dsimp only [snocNat]
    by_cases hlt : i.val < k
    · rw [dif_pos hlt]
      exact ht ⟨i.val, hlt⟩
    · rw [dif_neg hlt]
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi_eq]; exact ⟨hv1, hv2⟩

theorem boxSum_single : ∀ {k : Nat} (lo : Fin k → Nat) (g : (Fin k → Nat) → Nat × Nat),
    boxSum k lo (fun i => lo i + 1) g = g lo
  | 0, lo, g => by
    dsimp only [boxSum]
    congr 1; funext i; exact Fin.elim0 i
  | k + 1, lo, g => by
    dsimp only [boxSum]
    rw [natRangeSum_single]
    rw [boxSum_single (fun i => lo i.castSucc)]
    congr 1; funext i
    dsimp only [snocNat]
    by_cases hlt : i.val < k
    · rw [dif_pos hlt]; rfl
    · rw [dif_neg hlt]
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi_eq]

theorem boxSum_sum_invariant : ∀ {k : Nat} {lo hi : Fin k → Nat} {g1 g2 : (Fin k → Nat) → Nat × Nat},
    (∀ t : Fin k → Nat, (∀ i : Fin k, lo i ≤ t i ∧ t i < hi i) →
      (g1 t).1 + (g1 t).2 = (g2 t).1 + (g2 t).2) →
    (boxSum k lo hi g1).1 + (boxSum k lo hi g1).2 =
    (boxSum k lo hi g2).1 + (boxSum k lo hi g2).2
  | 0, _, _, _, _, hinv => hinv (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | k + 1, lo, hi, g1, g2, hinv => by
    dsimp only [boxSum]
    apply natRangeSum_sum_invariant
    intro v hv1 hv2
    apply boxSum_sum_invariant
    intro t ht
    apply hinv (snocNat t v)
    intro i
    dsimp only [snocNat]
    by_cases hlt : i.val < k
    · rw [dif_pos hlt]; exact ht ⟨i.val, hlt⟩
    · rw [dif_neg hlt]
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi_eq]; exact ⟨hv1, hv2⟩

theorem boxSum_comm_range : ∀ {k : Nat} (a b : Nat) (lo hi : Fin k → Nat)
    (g : Nat → (Fin k → Nat) → Nat × Nat),
    boxSum k lo hi (fun t => natRangeSum a b (fun v => g v t)) =
    natRangeSum a b (fun v => boxSum k lo hi (fun t => g v t))
  | 0, _, _, _, _, _ => rfl
  | k + 1, a, b, lo, hi, g => by
    dsimp only [boxSum]
    rw [← natRangeSum_comm]
    apply natRangeSum_congr
    intro u _ _
    exact boxSum_comm_range a b _ _ (fun v t => g v (snocNat t u))

theorem boxSum_bind : ∀ {k : Nat} (lo hi : Fin k → Nat) (φ : Fin k → Nat → Nat),
    (∀ (i : Fin k) (v : Nat), lo i ≤ v → v < hi i → φ i v ≤ φ i (v + 1)) →
    (∀ i : Fin k, lo i ≤ hi i) →
    ∀ (g : (Fin k → Nat) → Nat × Nat),
    boxSum k lo hi (fun t => boxSum k (fun i => φ i (t i)) (fun i => φ i (t i + 1)) g) =
    boxSum k (fun i => φ i (lo i)) (fun i => φ i (hi i)) g
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, lo, hi, φ, hmono, hle, g => by
    dsimp only [boxSum]
    have hstep1 : ∀ u,
        boxSum k (fun i => lo i.castSucc) (fun i => hi i.castSucc)
          (fun t => natRangeSum (φ ⟨k, Nat.lt_succ_self k⟩ (snocNat t u ⟨k, Nat.lt_succ_self k⟩))
            (φ ⟨k, Nat.lt_succ_self k⟩ (snocNat t u ⟨k, Nat.lt_succ_self k⟩ + 1))
            (fun v => boxSum k (fun i => φ i.castSucc (snocNat t u i.castSucc))
              (fun i => φ i.castSucc (snocNat t u i.castSucc + 1)) (fun s => g (snocNat s v)))) =
        natRangeSum (φ ⟨k, Nat.lt_succ_self k⟩ u) (φ ⟨k, Nat.lt_succ_self k⟩ (u + 1))
          (fun v => boxSum k (fun i => φ i.castSucc (lo i.castSucc))
            (fun i => φ i.castSucc (hi i.castSucc)) (fun s => g (snocNat s v))) := by
      intro u
      have hcongr : boxSum k (fun i => lo i.castSucc) (fun i => hi i.castSucc)
          (fun t => natRangeSum (φ ⟨k, Nat.lt_succ_self k⟩ (snocNat t u ⟨k, Nat.lt_succ_self k⟩))
            (φ ⟨k, Nat.lt_succ_self k⟩ (snocNat t u ⟨k, Nat.lt_succ_self k⟩ + 1))
            (fun v => boxSum k (fun i => φ i.castSucc (snocNat t u i.castSucc))
              (fun i => φ i.castSucc (snocNat t u i.castSucc + 1)) (fun s => g (snocNat s v)))) =
          boxSum k (fun i => lo i.castSucc) (fun i => hi i.castSucc)
          (fun t => natRangeSum (φ ⟨k, Nat.lt_succ_self k⟩ u) (φ ⟨k, Nat.lt_succ_self k⟩ (u + 1))
            (fun v => boxSum k (fun i => φ i.castSucc (t i))
              (fun i => φ i.castSucc (t i + 1)) (fun s => g (snocNat s v)))) := by
        apply boxSum_congr
        intro t _
        have hsnoc_k : snocNat t u ⟨k, Nat.lt_succ_self k⟩ = u := by
          dsimp only [snocNat]; rw [dif_neg (Nat.lt_irrefl k)]
        rw [hsnoc_k]
        apply natRangeSum_congr
        intro v _ _
        have hsnoc_i : ∀ i : Fin k, snocNat t u i.castSucc = t i := by
          intro i; dsimp only [snocNat, Fin.castSucc, Fin.castAdd, Fin.castLE]; rw [dif_pos i.isLt]
        simp only [hsnoc_i]
      rw [hcongr, boxSum_comm_range]
      apply natRangeSum_congr
      intro v _ _
      exact boxSum_bind (fun i => lo i.castSucc) (fun i => hi i.castSucc)
        (fun i => φ i.castSucc)
        (fun i w hw1 hw2 => hmono i.castSucc w hw1 hw2)
        (fun i => hle i.castSucc)
        (fun s => g (snocNat s v))
    rw [natRangeSum_congr (fun u _ _ => hstep1 u)]
    exact natRangeSum_bind (hle ⟨k, Nat.lt_succ_self k⟩) (φ ⟨k, Nat.lt_succ_self k⟩)
      (fun u hu1 hu2 => hmono ⟨k, Nat.lt_succ_self k⟩ u hu1 hu2) _

/-- A chain of length `k` in the constant-sum groupoid on `Nat × Nat`. -/
def ConstSumChain (k : Nat) : Type :=
  { seq : Fin (k + 1) → Nat × Nat //
    ∀ i j : Fin (k + 1), (seq i).1 + (seq i).2 = (seq j).1 + (seq j).2 }

/-- Coordinates strictly before `m` in `Fin n`. -/
def BeforeIdx {n : Nat} (m : Fin n) (α : Fin n → Nat) : Type :=
  (i : Fin m.val) → Fin (α ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)

/-- Objects of the minimality counterexample `B^m(N(A))` at multi-index `α`. -/
def MinObj {n : Nat} (m : Fin n) (α : Fin n → Nat) : Type :=
  BeforeIdx m α → ConstSumChain (α m)

/-- Helper to evaluate `x : MinObj m β` on an arbitrary tuple `Fin m.val → Nat` (defaulting to `(0, 0)` out of bounds). -/
def evalMinObj {n : Nat} {m : Fin n} {β : Fin n → Nat} (x : MinObj m β)
    (q : Fin (β m + 1)) (s : Fin m.val → Nat) : Nat × Nat :=
  if h : ∀ i : Fin m.val, s i < β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ then
    (x (fun i => ⟨s i, h i⟩)).val q
  else
    (0, 0)

/-- The action of a multi-simplicial map `f` on `MinObj m β → MinObj m α`. -/
def minMapFn {n : Nat} (m : Fin n) {α β : Fin n → Nat}
    (f : ∀ r : Fin n, MonoFin (α r) (β r)) (x : MinObj m β) : MinObj m α :=
  fun t =>
    let lo : Fin m.val → Nat := fun i =>
      ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val
    let hi : Fin m.val → Nat := fun i =>
      ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val
    ⟨fun p => boxSum m.val lo hi (evalMinObj x ((f m).fn p)),
     fun p1 p2 => boxSum_sum_invariant (fun s hs => by
       have hlt : ∀ i : Fin m.val, s i < β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
         intro i
         have h2 := (hs i).2
         have hlt_hi : hi i ≤ β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ :=
           Nat.le_of_lt_succ ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn _).isLt
         omega
       dsimp only [evalMinObj]
       rw [dif_pos hlt, dif_pos hlt]
       exact (x (fun i => ⟨s i, hlt i⟩)).property ((f m).fn p1) ((f m).fn p2))⟩

theorem minMapFn_id {n : Nat} (m : Fin n) (α : Fin n → Nat) (x : MinObj m α) :
    minMapFn m (fun r => MonoFin.id (α r)) x = x := by
  funext t
  apply Subtype.ext; funext p
  dsimp only [minMapFn, MonoFin.id]
  have hsingle := boxSum_single (fun i : Fin m.val => (t i).val) (evalMinObj x p)
  rw [hsingle]
  dsimp only [evalMinObj]
  rw [dif_pos (fun i => (t i).isLt)]

theorem minMapFn_comp {n : Nat} (m : Fin n) {α β γ : Fin n → Nat}
    (g : ∀ r, MonoFin (β r) (γ r)) (f : ∀ r, MonoFin (α r) (β r)) (x : MinObj m γ) :
    minMapFn m (fun r => MonoFin.comp (g r) (f r)) x =
    minMapFn m f (minMapFn m g x) := by
  funext t
  apply Subtype.ext; funext p
  dsimp only [minMapFn, MonoFin.comp]
  let φ : Fin m.val → Nat → Nat := fun i v =>
    if hv : v < β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ + 1 then
      ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨v, hv⟩).val
    else
      γ ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩
  let lo : Fin m.val → Nat := fun i =>
    ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val
  let hi : Fin m.val → Nat := fun i =>
    ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val
  have hle : ∀ i : Fin m.val, lo i ≤ hi i := fun i =>
    (f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).mono (Nat.le_succ _)
  have hmono : ∀ (i : Fin m.val) (v : Nat), lo i ≤ v → v < hi i → φ i v ≤ φ i (v + 1) := by
    intro i v _ hv2
    have hhi_le : hi i ≤ β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ :=
      Nat.le_of_lt_succ ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn _).isLt
    dsimp only [φ]
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact (g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).mono (Nat.le_succ v)
  have hbind := boxSum_bind lo hi φ hmono hle (evalMinObj x ((g m).fn ((f m).fn p)))
  have hlhs : boxSum m.val (fun i => φ i (lo i)) (fun i => φ i (hi i))
        (evalMinObj x ((g m).fn ((f m).fn p))) =
      boxSum m.val
        (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn
          ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩)).val)
        (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn
          ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩)).val)
        (evalMinObj x ((g m).fn ((f m).fn p))) := by
    have h1 : (fun i => φ i (lo i)) = (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn
        ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩)).val) := by
      funext i; dsimp only [φ, lo]
      rw [dif_pos ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn _).isLt]
    have h2 : (fun i => φ i (hi i)) = (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn
        ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩)).val) := by
      funext i; dsimp only [φ, hi]
      rw [dif_pos ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn _).isLt]
    rw [h1, h2]
  rw [← hlhs, ← hbind]
  apply boxSum_congr
  intro s hs
  have hlt : ∀ i : Fin m.val, s i < β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
    intro i
    have hhi_le : hi i ≤ β ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ :=
      Nat.le_of_lt_succ ((f ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn _).isLt
    have := (hs i).2; omega
  dsimp only [evalMinObj]
  rw [dif_pos hlt]
  have hlo : (fun i => φ i (s i)) =
      (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨s i, Nat.lt_succ_of_lt (hlt i)⟩).val) := by
    funext i; dsimp only [φ]; rw [dif_pos (Nat.lt_succ_of_lt (hlt i))]
  have hhi : (fun i => φ i (s i + 1)) =
      (fun i => ((g ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩).fn ⟨s i + 1, Nat.succ_lt_succ (hlt i)⟩).val) := by
    funext i; dsimp only [φ]; rw [dif_pos (Nat.succ_lt_succ (hlt i))]
  rw [hlo, hhi]; rfl

/-- The `n`-uple simplicial groupoid `B^m(N(A))` for Part 3 minimality. -/
def minCounterexample {n : Nat} (m : Fin n) : NSimpGrpd n where
  obj := fun α => discGrpd (MinObj m α)
  map := fun f => discFunctor (minMapFn m f)
  map_id := fun α => by
    apply grpdFunctor_ext (minMapFn_id m α)
    intro _ _ _; rfl
  map_comp := fun g f => by
    apply grpdFunctor_ext (minMapFn_comp m g f)
    intro _ _ _; rfl

private theorem minSlice_apply_eq_m {n : Nat} (r : Fin n) (idx : Fin n → Nat)
    {c d : Nat} (φ : MonoFin c d)
    (x : MinObj r (updateIdx idx r d))
    (t : BeforeIdx r (updateIdx idx r c))
    (p : Fin (updateIdx idx r c r + 1)) :
    ((((minCounterexample r).slice r idx).map φ).onObj x t).val p =
    (x (fun i => ⟨(t i).val, by
      have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩)).val
      ⟨(φ.fn ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1⟩).val,
        by simp only [updateIdx, ↓reduceIte]; exact (φ.fn _).isLt⟩ := by
  dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
  have hlo : (fun i : Fin r.val =>
      (((if h : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) = r then
          MonoFin.cast (if_pos h).symm (if_pos h).symm φ
        else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩))) :
        MonoFin (updateIdx idx r c ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)
          (updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)).fn
        ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun i => (t i).val := by
    funext i
    have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [dif_neg hne]; erw [monoFin_cast_id_fn]
  have hhi : (fun i : Fin r.val =>
      (((if h : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) = r then
          MonoFin.cast (if_pos h).symm (if_pos h).symm φ
        else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩))) :
        MonoFin (updateIdx idx r c ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)
          (updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)).fn
        ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun i => (t i).val + 1 := by
    funext i
    have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [dif_neg hne]; erw [monoFin_cast_id_fn]
  have hfm : (((if h : r = r then MonoFin.cast (if_pos h).symm (if_pos h).symm φ
      else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx r))) :
      MonoFin (updateIdx idx r c r) (updateIdx idx r d r)).fn p).val =
      (φ.fn ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1⟩).val := by
    rw [dif_pos rfl]; erw [monoFin_cast_fn]; rfl
  have hlt_all : ∀ i : Fin r.val, (t i).val < updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ := by
    intro i
    have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1
  erw [hlo, hhi, boxSum_single]
  dsimp only [evalMinObj]; rw [dif_pos hlt_all]
  exact congrArg (x _).val (Fin.ext hfm)

private theorem minSlice_apply_gt_m {n : Nat} (m r : Fin n) (idx : Fin n → Nat)
    (hgt : m.val < r.val) {c d : Nat} (φ : MonoFin c d)
    (x : MinObj m (updateIdx idx r d))
    (t : BeforeIdx m (updateIdx idx r c))
    (p : Fin (updateIdx idx r c m + 1)) :
    ((((minCounterexample m).slice r idx).map φ).onObj x t).val p =
    (x (fun i => ⟨(t i).val, by
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩)).val
      ⟨p.val, by
        have hmne : m ≠ r := fun h => by rw [h] at hgt; omega
        have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩ := by
  have hmne : m ≠ r := fun h => by rw [h] at hgt; omega
  dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
  have hlo : (fun i : Fin m.val =>
      (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
          MonoFin.cast (if_pos h).symm (if_pos h).symm φ
        else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
        MonoFin (updateIdx idx r c ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
          (updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
        ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun i => (t i).val := by
    funext i
    have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [dif_neg hne]; erw [monoFin_cast_id_fn]
  have hhi : (fun i : Fin m.val =>
      (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
          MonoFin.cast (if_pos h).symm (if_pos h).symm φ
        else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
        MonoFin (updateIdx idx r c ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
          (updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
        ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun i => (t i).val + 1 := by
    funext i
    have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [dif_neg hne]; erw [monoFin_cast_id_fn]
  have hfm : (((if h : m = r then MonoFin.cast (if_pos h).symm (if_pos h).symm φ
      else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx m))) :
      MonoFin (updateIdx idx r c m) (updateIdx idx r d m)).fn p).val = p.val := by
    rw [dif_neg hmne]; erw [monoFin_cast_id_fn]
  have hlt_all : ∀ i : Fin m.val, (t i).val < updateIdx idx r d ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
    intro i
    have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1
  erw [hlo, hhi, boxSum_single]
  dsimp only [evalMinObj]; rw [dif_pos hlt_all]
  exact congrArg (x _).val (Fin.ext hfm)

/-- `minCounterexample m` is an `n`-uple Segal space. -/
theorem minCounterexample_isNUpleSegal {n : Nat} (m : Fin n) :
    IsNUpleSegal (minCounterexample m) := by
  intro r idx
  apply isSegal_of_segalStep
  intro j
  apply segalStep_isGrpdEquiv_of_disc (T0 := MinObj m (updateIdx idx r 0))
    (T1 := MinObj m (updateIdx idx r 1))
    (T2 := MinObj m (updateIdx idx r (j + 1)))
    (T3 := MinObj m (updateIdx idx r (j + 2))) rfl rfl rfl rfl
  · -- Uniqueness
    intro σ τ hinit hlast
    by_cases hrm : r.val < m.val
    · funext t
      by_cases hlast_r : (t ⟨r.val, hrm⟩).val < j + 1
      · let t' : BeforeIdx m (updateIdx idx r (j + 1)) := fun i =>
          if hi : i.val = r.val then
            ⟨(t i).val, by
              have hEq_fin : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              have hEq : updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ = j + 1 := by
                simp [updateIdx, hEq_fin]
              rw [hEq]; have : i = ⟨r.val, hrm⟩ := Fin.ext hi; rw [this]; exact hlast_r⟩
          else
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              have h1 := (t i).isLt
              simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
        have hmne : m ≠ r := fun heq => by rw [heq] at hrm; omega
        apply Subtype.ext; funext p
        let p' : Fin (updateIdx idx r (j + 1) m + 1) :=
          ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩
        have hEval := congrFun (congrArg Subtype.val (congrFun hinit t')) p'
        have hEq_gen : ∀ (x : MinObj m (updateIdx idx r (j + 2))),
            ((((minCounterexample m).slice r idx).map (MonoFin.initSeg (j + 1))).onObj x t').val p' = (x t).val p := by
          intro x
          dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
          have hlo : (fun i : Fin m.val =>
              (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                  MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
                else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
                MonoFin (updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                  (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
                ⟨(t' i).val, Nat.lt_succ_of_lt (t' i).isLt⟩).val) = fun i => (t i).val := by
            funext i
            by_cases hi : i.val = r.val
            · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              rw [dif_pos hEq]; erw [monoFin_cast_fn]
              dsimp only [MonoFin.initSeg, t', Fin.val_cast]; rw [dif_pos hi]
            · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              rw [dif_neg hne]; erw [monoFin_cast_id_fn]; dsimp only [t']; rw [dif_neg hi]
          have hhi : (fun i : Fin m.val =>
              (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                  MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
                else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
                MonoFin (updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                  (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
                ⟨(t' i).val + 1, Nat.succ_lt_succ (t' i).isLt⟩).val) = fun i => (t i).val + 1 := by
            funext i
            by_cases hi : i.val = r.val
            · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              rw [dif_pos hEq]; erw [monoFin_cast_fn]
              dsimp only [MonoFin.initSeg, t', Fin.val_cast]; rw [dif_pos hi]
            · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              rw [dif_neg hne]; erw [monoFin_cast_id_fn]; dsimp only [t']; rw [dif_neg hi]
          have hfm : (((if h : m = r then MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx m))) :
              MonoFin (updateIdx idx r (j + 1) m) (updateIdx idx r (j + 2) m)).fn p').val = p.val := by
            rw [dif_neg hmne]; erw [monoFin_cast_id_fn]
          erw [hlo, hhi, boxSum_single]
          dsimp only [evalMinObj]; rw [dif_pos (fun i => (t i).isLt)]
          exact congrArg (x t).val (Fin.ext hfm)
        rw [hEq_gen σ, hEq_gen τ] at hEval
        exact hEval
      · have htr : (t ⟨r.val, hrm⟩).val = j + 1 := by
          have hlt := (t ⟨r.val, hrm⟩).isLt
          have hEq : updateIdx idx r (j + 2) r = j + 2 := by simp [updateIdx]
          have hlt' : (t ⟨r.val, hrm⟩).val < j + 2 := by simpa [hEq] using hlt
          omega
        let t' : BeforeIdx m (updateIdx idx r 1) := fun i =>
          if hi : i.val = r.val then
            ⟨0, by
              have hEq_fin : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              have hEq : updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ = 1 := by
                simp [updateIdx, hEq_fin]
              rw [hEq]; omega⟩
          else
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              have h1 := (t i).isLt
              simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
        have hmne : m ≠ r := fun heq => by rw [heq] at hrm; omega
        apply Subtype.ext; funext p
        let p' : Fin (updateIdx idx r 1 m + 1) :=
          ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩
        have hEval := congrFun (congrArg Subtype.val (congrFun hlast t')) p'
        have hEq_gen : ∀ (x : MinObj m (updateIdx idx r (j + 2))),
            ((((minCounterexample m).slice r idx).map (MonoFin.lastEdge (j + 1))).onObj x t').val p' = (x t).val p := by
          intro x
          dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
          have hlo : (fun i : Fin m.val =>
              (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                  MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
                else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
                MonoFin (updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                  (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
                ⟨(t' i).val, Nat.lt_succ_of_lt (t' i).isLt⟩).val) = fun i => (t i).val := by
            funext i
            by_cases hi : i.val = r.val
            · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              have ht'i : (t' i).val = 0 := by dsimp only [t']; rw [dif_pos hi]
              have hi_eq : i = ⟨r.val, hrm⟩ := Fin.ext hi
              rw [dif_pos hEq]; erw [monoFin_cast_fn]
              dsimp only [MonoFin.lastEdge, Fin.val_cast]
              simp only [ht'i, ↓reduceIte]; rw [hi_eq, htr]
            · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              rw [dif_neg hne]; erw [monoFin_cast_id_fn]; dsimp only [t']; rw [dif_neg hi]
          have hhi : (fun i : Fin m.val =>
              (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                  MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
                else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
                MonoFin (updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                  (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
                ⟨(t' i).val + 1, Nat.succ_lt_succ (t' i).isLt⟩).val) = fun i => (t i).val + 1 := by
            funext i
            by_cases hi : i.val = r.val
            · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
              have ht'i : (t' i).val = 0 := by dsimp only [t']; rw [dif_pos hi]
              have hi_eq : i = ⟨r.val, hrm⟩ := Fin.ext hi
              rw [dif_pos hEq]; erw [monoFin_cast_fn]
              dsimp only [MonoFin.lastEdge, Fin.val_cast]
              simp only [ht'i, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; rw [hi_eq, htr]
            · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
              rw [dif_neg hne]; erw [monoFin_cast_id_fn]; dsimp only [t']; rw [dif_neg hi]
          have hfm : (((if h : m = r then MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx m))) :
              MonoFin (updateIdx idx r 1 m) (updateIdx idx r (j + 2) m)).fn p').val = p.val := by
            rw [dif_neg hmne]; erw [monoFin_cast_id_fn]
          erw [hlo, hhi, boxSum_single]
          dsimp only [evalMinObj]; rw [dif_pos (fun i => (t i).isLt)]
          exact congrArg (x t).val (Fin.ext hfm)
        rw [hEq_gen σ, hEq_gen τ] at hEval
        exact hEval
    · by_cases hreq : r = m
      · subst hreq
        funext t; apply Subtype.ext; funext p
        by_cases hp : p.val < j + 2
        · let t' : BeforeIdx r (updateIdx idx r (j + 1)) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          let p' : Fin (updateIdx idx r (j + 1) r + 1) := ⟨p.val, by simp [updateIdx]; omega⟩
          have hEval := congrFun (congrArg Subtype.val (congrFun hinit t')) p'
          rw [minSlice_apply_eq_m r idx (MonoFin.initSeg (j + 1)) σ t' p',
              minSlice_apply_eq_m r idx (MonoFin.initSeg (j + 1)) τ t' p'] at hEval
          exact hEval
        · have hp_eq : p.val = j + 2 := by
            have hlt := p.isLt; simp only [updateIdx, ↓reduceIte] at hlt; omega
          let t' : BeforeIdx r (updateIdx idx r 1) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          let p' : Fin (updateIdx idx r 1 r + 1) := ⟨1, by simp [updateIdx]⟩
          have hEval := congrFun (congrArg Subtype.val (congrFun hlast t')) p'
          rw [minSlice_apply_eq_m r idx (MonoFin.lastEdge (j + 1)) σ t' p',
              minSlice_apply_eq_m r idx (MonoFin.lastEdge (j + 1)) τ t' p'] at hEval
          have hpeq : (⟨((MonoFin.lastEdge (j + 1)).fn ⟨p'.val, by have h1 := p'.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1⟩).val,
              by simp only [updateIdx, ↓reduceIte]; exact ((MonoFin.lastEdge (j + 1)).fn _).isLt⟩ :
              Fin (updateIdx idx r (j + 2) r + 1)) = p := by
            apply Fin.ext; dsimp only [MonoFin.lastEdge, p']
            simp only [Nat.one_ne_zero, ↓reduceIte, hp_eq]
          rw [hpeq] at hEval
          exact hEval
      · have hgt : m.val < r.val := by
          have : r.val ≠ m.val := fun h => hreq (Fin.ext h)
          omega
        have hmne : m ≠ r := fun h => hreq h.symm
        funext t; apply Subtype.ext; funext p
        let t' : BeforeIdx m (updateIdx idx r (j + 1)) := fun i =>
          ⟨(t i).val, by
            have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
        let p' : Fin (updateIdx idx r (j + 1) m + 1) :=
          ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩
        have hEval := congrFun (congrArg Subtype.val (congrFun hinit t')) p'
        rw [minSlice_apply_gt_m m r idx hgt (MonoFin.initSeg (j + 1)) σ t' p',
            minSlice_apply_gt_m m r idx hgt (MonoFin.initSeg (j + 1)) τ t' p'] at hEval
        exact hEval
  · -- Existence (gluing)
    intro a b hmatch
    by_cases hrm : r.val < m.val
    · have hmne : m ≠ r := fun heq => by rw [heq] at hrm; omega
      let σ : MinObj m (updateIdx idx r (j + 2)) := fun t =>
        if hlt : (t ⟨r.val, hrm⟩).val < j + 1 then
          let tA : BeforeIdx m (updateIdx idx r (j + 1)) := fun i =>
            if hi : i.val = r.val then
              ⟨(t i).val, by
                have hEq_fin : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
                have hEq : updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ = j + 1 := by
                  simp [updateIdx, hEq_fin]
                rw [hEq]; have : i = ⟨r.val, hrm⟩ := Fin.ext hi; rw [this]; exact hlt⟩
            else
              ⟨(t i).val, by
                have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
                have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          ⟨fun p => (a tA).val ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩,
           fun p1 p2 => (a tA).property _ _⟩
        else
          let tB : BeforeIdx m (updateIdx idx r 1) := fun i =>
            if hi : i.val = r.val then
              ⟨0, by
                have hEq_fin : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
                have hEq : updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ = 1 := by
                  simp [updateIdx, hEq_fin]
                rw [hEq]; omega⟩
            else
              ⟨(t i).val, by
                have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
                have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          ⟨fun p => (b tB).val ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩,
           fun p1 p2 => (b tB).property _ _⟩
      refine ⟨σ, ?_, ?_⟩
      · funext t; apply Subtype.ext; funext p
        dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
        have hlo : (fun i : Fin m.val =>
            (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
              MonoFin (updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
              ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun i => (t i).val := by
          funext i
          by_cases hi : i.val = r.val
          · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; rfl
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            rw [dif_neg hne]; erw [monoFin_cast_id_fn]
        have hhi : (fun i : Fin m.val =>
            (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
              MonoFin (updateIdx idx r (j + 1) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
              ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun i => (t i).val + 1 := by
          funext i
          by_cases hi : i.val = r.val
          · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; rfl
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            rw [dif_neg hne]; erw [monoFin_cast_id_fn]
        have hfm : (((if h : m = r then MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.initSeg (j + 1))
            else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx m))) :
            MonoFin (updateIdx idx r (j + 1) m) (updateIdx idx r (j + 2) m)).fn p).val = p.val := by
          rw [dif_neg hmne]; erw [monoFin_cast_id_fn]
        have hlt_all : ∀ i : Fin m.val, (t i).val < updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
          intro i
          by_cases hi : i.val = r.val
          · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            have h1 := (t i).isLt; simp only [updateIdx, hEq, ↓reduceIte] at h1 ⊢; omega
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1
        erw [hlo, hhi, boxSum_single]
        dsimp only [evalMinObj]; rw [dif_pos hlt_all]
        have htr : (t ⟨r.val, hrm⟩).val < j + 1 := by
          have h1 := (t ⟨r.val, hrm⟩).isLt
          have hEq : updateIdx idx r (j + 1) r = j + 1 := by simp [updateIdx]
          simpa [hEq] using h1
        dsimp only [σ]; erw [dif_pos htr]
        have htA' : (fun i : Fin m.val =>
            if hi : i.val = r.val then ⟨(t i).val, (t i).isLt⟩ else ⟨(t i).val, (t i).isLt⟩) = t := by
          funext i; by_cases hi : i.val = r.val <;> apply Fin.ext <;> simp [hi]
        rw [htA']
        exact congrArg (a t).val (Fin.ext hfm)
      · funext t; apply Subtype.ext; funext p
        dsimp only [NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
        have hlo : (fun i : Fin m.val =>
            (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
              MonoFin (updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
              ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) =
            fun i => if i.val = r.val then j + 1 else (t i).val := by
          funext i
          by_cases hi : i.val = r.val
          · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            have ht0 : (t i).val = 0 := by
              have h1 := (t i).isLt; simp only [updateIdx, hEq, ↓reduceIte] at h1; omega
            rw [dif_pos hEq, if_pos hi]; erw [monoFin_cast_fn]
            dsimp only [MonoFin.lastEdge, Fin.val_cast]; simp only [ht0, ↓reduceIte]
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            rw [dif_neg hne, if_neg hi]; erw [monoFin_cast_id_fn]
        have hhi : (fun i : Fin m.val =>
            (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r then
                MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
              MonoFin (updateIdx idx r 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
                (updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
              ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) =
            fun i => (if i.val = r.val then j + 1 else (t i).val) + 1 := by
          funext i
          by_cases hi : i.val = r.val
          · have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            rw [dif_pos hEq, if_pos hi]; erw [monoFin_cast_fn]
            dsimp only [MonoFin.lastEdge, Fin.val_cast]
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            rw [dif_neg hne, if_neg hi]; erw [monoFin_cast_id_fn]
        have hfm : (((if h : m = r then MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.lastEdge (j + 1))
            else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (idx m))) :
            MonoFin (updateIdx idx r 1 m) (updateIdx idx r (j + 2) m)).fn p).val = p.val := by
          rw [dif_neg hmne]; erw [monoFin_cast_id_fn]
        have hlt_all : ∀ i : Fin m.val,
            (if i.val = r.val then j + 1 else (t i).val) < updateIdx idx r (j + 2) ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
          intro i
          by_cases hi : i.val = r.val
          · simp only [hi, ↓reduceIte, updateIdx]; omega
          · have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun heq => hi (congrArg Fin.val heq)
            have h1 := (t i).isLt; simp only [hi, ↓reduceIte, updateIdx, hne] at h1 ⊢; exact h1
        erw [hlo, hhi, boxSum_single]
        dsimp only [evalMinObj]; rw [dif_pos hlt_all]
        have htr : ¬ ((if r.val = r.val then j + 1 else (t ⟨r.val, hrm⟩).val) < j + 1) := by
          simp only [↓reduceIte]; omega
        dsimp only [σ]; erw [dif_neg htr]
        have htB : (fun i : Fin m.val =>
            if hi : i.val = r.val then
              ⟨0, by
                have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
                simp only [updateIdx, hEq, ↓reduceIte]; omega⟩
            else
              ⟨if i.val = r.val then j + 1 else (t i).val, by simp only [hi, ↓reduceIte]; exact (t i).isLt⟩) = t := by
          funext i; apply Fin.ext
          by_cases hi : i.val = r.val
          · simp only [hi, ↓reduceDIte]
            have hEq : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = r := Fin.ext hi
            have h1 := (t i).isLt; simp only [updateIdx, hEq, ↓reduceIte] at h1; omega
          · simp only [hi, ↓reduceDIte, ↓reduceIte]
        rw [htB]
        exact congrArg (b t).val (Fin.ext hfm)
    · by_cases hreq : r = m
      · subst hreq
        have hmatch_pt : ∀ (t : BeforeIdx r (updateIdx idx r (j + 2))),
            let tA : BeforeIdx r (updateIdx idx r (j + 1)) := fun i =>
              ⟨(t i).val, by
                have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                  have := congrArg Fin.val h; dsimp only at this; omega
                have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
            let tB : BeforeIdx r (updateIdx idx r 1) := fun i =>
              ⟨(t i).val, by
                have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                  have := congrArg Fin.val h; dsimp only at this; omega
                have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
            (a tA).val ⟨j + 1, by simp [updateIdx]⟩ = (b tB).val ⟨0, by simp [updateIdx]⟩ := by
          intro t
          let t0 : BeforeIdx r (updateIdx idx r 0) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          have h0 := congrFun (congrArg Subtype.val (congrFun hmatch t0)) ⟨0, by simp [updateIdx]⟩
          dsimp only [SimpGrpd.d1] at h0
          rw [minSlice_apply_eq_m r idx (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))) a t0 ⟨0, by simp [updateIdx]⟩,
              minSlice_apply_eq_m r idx MonoFin.δ1_1 b t0 ⟨0, by simp [updateIdx]⟩] at h0
          exact h0
        let σ : MinObj r (updateIdx idx r (j + 2)) := fun t =>
          let tA : BeforeIdx r (updateIdx idx r (j + 1)) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          let tB : BeforeIdx r (updateIdx idx r 1) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          ⟨fun p =>
            if hp : p.val < j + 2 then
              (a tA).val ⟨p.val, by simp [updateIdx]; omega⟩
            else
              (b tB).val ⟨1, by simp [updateIdx]⟩,
           fun p1 p2 => by
             have hinvA := (a tA).property
             have hinvB := (b tB).property
             have hm := hmatch_pt t
             have hm_sum : ((a tA).val ⟨j + 1, by simp [updateIdx]⟩).1 +
                 ((a tA).val ⟨j + 1, by simp [updateIdx]⟩).2 =
                 ((b tB).val ⟨0, by simp [updateIdx]⟩).1 + ((b tB).val ⟨0, by simp [updateIdx]⟩).2 := by
               rw [hm]
             dsimp only
             by_cases h1 : p1.val < j + 2 <;> by_cases h2 : p2.val < j + 2
             · rw [dif_pos h1, dif_pos h2]; exact hinvA _ _
             · rw [dif_pos h1, dif_neg h2]
               have := hinvA ⟨p1.val, by simp [updateIdx]; omega⟩ ⟨j + 1, by simp [updateIdx]⟩
               have := hinvB ⟨0, by simp [updateIdx]⟩ ⟨1, by simp [updateIdx]⟩
               omega
             · rw [dif_neg h1, dif_pos h2]
               have := hinvA ⟨p2.val, by simp [updateIdx]; omega⟩ ⟨j + 1, by simp [updateIdx]⟩
               have := hinvB ⟨0, by simp [updateIdx]⟩ ⟨1, by simp [updateIdx]⟩
               omega
             · rw [dif_neg h1, dif_neg h2]⟩
        refine ⟨σ, ?_, ?_⟩
        · funext t; apply Subtype.ext; funext p
          rw [minSlice_apply_eq_m r idx (MonoFin.initSeg (j + 1)) σ t p]
          have hplt : p.val < j + 2 := by
            have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
          dsimp only [σ, MonoFin.initSeg]; rw [dif_pos hplt]
        · funext t; apply Subtype.ext; funext p
          rw [minSlice_apply_eq_m r idx (MonoFin.lastEdge (j + 1)) σ t p]
          have hp2 : p.val < 2 := by
            have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
          dsimp only [σ, MonoFin.lastEdge]
          by_cases hp0 : p.val = 0
          · simp only [hp0, ↓reduceIte]
            rw [dif_pos (by omega)]
            have hm := hmatch_pt (fun i => ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt r.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩)
            dsimp only at hm
            rw [hm]
            exact congrArg (b t).val (Fin.ext hp0.symm)
          · have hp1 : p.val = 1 := by omega
            simp only [hp0, ↓reduceIte]
            rw [dif_neg (by omega)]
            exact congrArg (b t).val (Fin.ext hp1.symm)
      · have hgt : m.val < r.val := by
          have : r.val ≠ m.val := fun h => hreq (Fin.ext h)
          omega
        have hmne : m ≠ r := fun h => hreq h.symm
        let σ : MinObj m (updateIdx idx r (j + 2)) := fun t =>
          let tA : BeforeIdx m (updateIdx idx r (j + 1)) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          ⟨fun p => (a tA).val ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩,
           fun p1 p2 => (a tA).property _ _⟩
        refine ⟨σ, ?_, ?_⟩
        · funext t; apply Subtype.ext; funext p
          rw [minSlice_apply_gt_m m r idx hgt (MonoFin.initSeg (j + 1)) σ t p]
        · funext t; apply Subtype.ext; funext p
          rw [minSlice_apply_gt_m m r idx hgt (MonoFin.lastEdge (j + 1)) σ t p]
          let t0 : BeforeIdx m (updateIdx idx r 0) := fun i =>
            ⟨(t i).val, by
              have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h1 := (t i).isLt; simp only [updateIdx, hne, ↓reduceIte] at h1 ⊢; exact h1⟩
          let p0 : Fin (updateIdx idx r 0 m + 1) :=
            ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, hmne, ↓reduceIte] at h1 ⊢; exact h1⟩
          have h0 := congrFun (congrArg Subtype.val (congrFun hmatch t0)) p0
          dsimp only [SimpGrpd.d1] at h0
          rw [minSlice_apply_gt_m m r idx hgt (MonoFin.vertex (⟨j + 1, by omega⟩ : Fin (j + 2))) a t0 p0,
              minSlice_apply_gt_m m r idx hgt MonoFin.δ1_1 b t0 p0] at h0
          exact h0


/-- `minCounterexample m` satisfies essential constancy `IsEssConst`. -/
theorem minCounterexample_isEssConst {n : Nat} (m : Fin n) :
    IsEssConst (minCounterexample m) := by
  intro r idx hr0
  dsimp only [minCounterexample]
  by_cases hrm : r.val < m.val
  · -- Both domain and codomain are singletons (Fin 0 is empty at coordinate r < m).
    have hdom_empty : BeforeIdx m (zeroTail idx r) → False := fun t => by
      have hlt := (t ⟨r.val, hrm⟩).isLt
      simp only [zeroTail, Nat.lt_irrefl, ↓reduceIte] at hlt
      omega
    have hcod_empty : BeforeIdx m idx → False := fun t => by
      have hlt : (t ⟨r.val, hrm⟩).val < idx ⟨r.val, Nat.lt_trans hrm m.isLt⟩ := (t ⟨r.val, hrm⟩).isLt
      have hEq : idx ⟨r.val, Nat.lt_trans hrm m.isLt⟩ = 0 := by
        have : (⟨r.val, Nat.lt_trans hrm m.isLt⟩ : Fin n) = r := Fin.ext rfl
        rw [this]; exact hr0
      omega
    exact discFunctor_isGrpdEquiv _ (fun _ t => False.elim (hdom_empty t))
      (fun x => funext fun t => False.elim (hdom_empty t))
      (fun y => funext fun t => False.elim (hcod_empty t))
  · -- For all s < m, s < r so zeroTail idx r s = idx s; for s = m, either m < r or m = r (so idx m = 0 = zeroTail idx r m).
    have hlt_m : ∀ i : Fin m.val, zeroTail idx r ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ =
        idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
      intro i; dsimp only [zeroTail]; rw [if_pos (by omega)]
    have hm_eq : zeroTail idx r m = idx m := by
      by_cases hlt : m.val < r.val
      · dsimp only [zeroTail]; rw [if_pos hlt]
      · have hmeq : m = r := Fin.ext (by omega)
        subst hmeq; dsimp only [zeroTail]; rw [if_neg (Nat.lt_irrefl _), hr0]
    let invFn : MinObj m idx → MinObj m (zeroTail idx r) := fun y t =>
      ⟨fun p => (y (fun i => ⟨(t i).val, by rw [← hlt_m i]; exact (t i).isLt⟩)).val
          ⟨p.val, by rw [← hm_eq]; exact p.isLt⟩,
       fun p1 p2 => (y _).property _ _⟩
    have hact : ∀ (x : MinObj m (zeroTail idx r)) (t : BeforeIdx m idx) (p : Fin (idx m + 1)),
        (minMapFn m (fun s => if h : s.val < r.val then
          MonoFin.cast rfl (if_pos h).symm (MonoFin.id (idx s))
        else MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (idx s))) x t).val p =
        (x (fun i => ⟨(t i).val, by rw [hlt_m i]; exact (t i).isLt⟩)).val
          ⟨p.val, by rw [hm_eq]; exact p.isLt⟩ := by
      intro x t p
      dsimp only [minMapFn]
      have hlo : (fun i : Fin m.val =>
          (((if h : i.val < r.val then
              MonoFin.cast rfl (if_pos h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))
            else MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
            MonoFin (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩) (zeroTail idx r ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
            ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun i => (t i).val := by
        funext i
        have hlt_ir : i.val < r.val := by omega
        rw [dif_pos hlt_ir]; erw [monoFin_cast_id_fn]
      have hhi : (fun i : Fin m.val =>
          (((if h : i.val < r.val then
              MonoFin.cast rfl (if_pos h).symm (MonoFin.id (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))
            else MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
            MonoFin (idx ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩) (zeroTail idx r ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
            ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun i => (t i).val + 1 := by
        funext i
        have hlt_ir : i.val < r.val := by omega
        rw [dif_pos hlt_ir]; erw [monoFin_cast_id_fn]
      erw [hlo, hhi, boxSum_single]
      have hlt_all : ∀ i : Fin m.val, (t i).val < zeroTail idx r ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
        intro i; rw [hlt_m i]; exact (t i).isLt
      dsimp only [evalMinObj]; erw [dif_pos hlt_all]
      have hfm : (((if h : m.val < r.val then MonoFin.cast rfl (if_pos h).symm (MonoFin.id (idx m))
          else MonoFin.cast rfl (if_neg h).symm (MonoFin.constZero (idx m))) :
          MonoFin (idx m) (zeroTail idx r m)).fn p).val = p.val := by
        by_cases hlt : m.val < r.val
        · rw [dif_pos hlt]; erw [monoFin_cast_id_fn]
        · have hmeq : m = r := Fin.ext (by omega)
          have hp0 : p.val = 0 := by
            have h1 : p.val < idx m + 1 := p.isLt
            have h0 : idx m = 0 := by rw [hmeq]; exact hr0
            omega
          rw [dif_neg hlt]; erw [monoFin_cast_fn]
          dsimp only [MonoFin.constZero]; omega
      exact congrArg (x (fun i => ⟨(t i).val, hlt_all i⟩)).val (Fin.ext hfm)
    exact discFunctor_isGrpdEquiv _ invFn
      (fun x => by funext t; apply Subtype.ext; funext p; exact hact x _ _)
      (fun y => by funext t; apply Subtype.ext; funext p; exact hact (invFn y) t p)

/-- Helper: if `Y.s0` is an equivalence of groupoids, then `Y` is complete. -/
theorem isComplete_of_s0_equiv {Y : SimpGrpd} (hs0 : IsGrpdEquiv Y.s0) : IsComplete Y := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f g h; exact hs0.1 f g h
  · intro x y g; exact hs0.2.1 g
  · intro u
    rcases hs0.2.2 u.val with ⟨x, ⟨γ⟩⟩
    exact ⟨x, ⟨γ⟩⟩

/-- For every `k ≠ m`, the `k`-th canonical slice of `minCounterexample m` is complete. -/
theorem minCounterexample_complete_ne {n : Nat} (m k : Fin n) (hkm : k ≠ m) :
    IsComplete ((minCounterexample m).slice k (canonicalIdx k)) := by
  let Y := (minCounterexample m).slice k (canonicalIdx k)
  by_cases hgt : m.val < k.val
  · -- k > m: s0 is a bijection
    apply isComplete_of_s0_equiv
    have hlt_m : ∀ i : Fin m.val, updateIdx (canonicalIdx k) k 0 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ =
        updateIdx (canonicalIdx k) k 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
      intro i
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [updateIdx, hne]
    have hm_eq : updateIdx (canonicalIdx k) k 0 m = updateIdx (canonicalIdx k) k 1 m := by
      simp [updateIdx, hkm.symm]
    let invFn : MinObj m (updateIdx (canonicalIdx k) k 1) → MinObj m (updateIdx (canonicalIdx k) k 0) :=
      fun y t => ⟨fun p => (y (fun i => ⟨(t i).val, by rw [← hlt_m i]; exact (t i).isLt⟩)).val
          ⟨p.val, by rw [← hm_eq]; exact p.isLt⟩, fun _ _ => (y _).property _ _⟩
    have hact : ∀ (x : MinObj m (updateIdx (canonicalIdx k) k 0))
        (t : BeforeIdx m (updateIdx (canonicalIdx k) k 1)) (p : Fin (updateIdx (canonicalIdx k) k 1 m + 1)),
        (Y.s0.onObj x t).val p =
        (x (fun i => ⟨(t i).val, by rw [hlt_m i]; exact (t i).isLt⟩)).val ⟨p.val, by rw [hm_eq]; exact p.isLt⟩ := by
      intro x t p
      dsimp only [Y, SimpGrpd.s0, NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
      have hlo : (fun i : Fin m.val =>
          (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = k then
              MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.constZero 1)
            else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
            MonoFin (updateIdx (canonicalIdx k) k 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
              (updateIdx (canonicalIdx k) k 0 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
            ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun i => (t i).val := by
        funext i
        have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [dif_neg hne]; erw [monoFin_cast_id_fn]
      have hhi : (fun i : Fin m.val =>
          (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = k then
              MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.constZero 1)
            else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
            MonoFin (updateIdx (canonicalIdx k) k 1 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
              (updateIdx (canonicalIdx k) k 0 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
            ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun i => (t i).val + 1 := by
        funext i
        have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [dif_neg hne]; erw [monoFin_cast_id_fn]
      rw [hlo, hhi, boxSum_single]
      have hlt_all : ∀ i : Fin m.val, (t i).val < updateIdx (canonicalIdx k) k 0 ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
        intro i; rw [hlt_m i]; exact (t i).isLt
      dsimp only [evalMinObj]; rw [dif_pos hlt_all]
      have hfm : (((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm (MonoFin.constZero 1)
          else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
          MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 0 m)).fn p).val = p.val := by
        rw [dif_neg hkm.symm]; erw [monoFin_cast_id_fn]
      exact congrArg (x (fun i => ⟨(t i).val, by rw [hlt_m i]; exact (t i).isLt⟩)).val (Fin.ext hfm)
    exact discFunctor_isGrpdEquiv _ invFn
      (fun x => by funext t; apply Subtype.ext; funext p; exact hact x _ _)
      (fun y => by funext t; apply Subtype.ext; funext p; exact hact (invFn y) t p)
  · -- k < m
    have hkm_lt : k.val < m.val := by
      have hne : k.val ≠ m.val := fun h => hkm (Fin.ext h)
      omega
    by_cases hgap : k.val + 1 < m.val
    · -- There is coordinate k+1 strictly between k and m where canonicalIdx k is 0; both Y_0 and Y_1 are singletons!
      apply isComplete_of_s0_equiv
      have hdom_empty : BeforeIdx m (updateIdx (canonicalIdx k) k 0) → False := fun t => by
        have hlt := (t ⟨k.val, hkm_lt⟩).isLt
        have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
        simp only [updateIdx, hEq, ↓reduceIte] at hlt; omega
      have hcod_empty : BeforeIdx m (updateIdx (canonicalIdx k) k 1) → False := fun t => by
        have hlt : (t ⟨k.val + 1, hgap⟩).val < updateIdx (canonicalIdx k) k 1 ⟨k.val + 1, Nat.lt_trans hgap m.isLt⟩ :=
          (t ⟨k.val + 1, hgap⟩).isLt
        have hne : (⟨k.val + 1, Nat.lt_trans hgap m.isLt⟩ : Fin n) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hzero : updateIdx (canonicalIdx k) k 1 ⟨k.val + 1, Nat.lt_trans hgap m.isLt⟩ = 0 := by
          simp only [updateIdx, hne, ↓reduceIte, canonicalIdx]
          rw [if_neg (by omega)]
        omega
      exact discFunctor_isGrpdEquiv _ (fun _ t => False.elim (hdom_empty t))
        (fun x => funext fun t => False.elim (hdom_empty t))
        (fun y => funext fun t => False.elim (hcod_empty t))
    · -- k.val + 1 = m.val: Y_0 is singleton, Y_1 ≃ Nat × Nat with monoid addition, so (Y_1)^inv = {(0, 0)}!
      have hkm_succ : k.val + 1 = m.val := by omega
      have h0_empty : BeforeIdx m (updateIdx (canonicalIdx k) k 0) → False := fun t => by
        have hlt := (t ⟨k.val, hkm_lt⟩).isLt
        have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
        simp only [updateIdx, hEq, ↓reduceIte] at hlt; omega
      let x0 : (Y.obj 0).Obj := fun t => False.elim (h0_empty t)
      have hx0_uniq : ∀ x : (Y.obj 0).Obj, x = x0 := fun x => funext fun t => False.elim (h0_empty t)
      -- Every f in Y_1 that is H1-invertible must equal Y.s0.onObj x0 (which is constantly (0, 0)).
      have hs0_zero : ∀ (t : BeforeIdx m (updateIdx (canonicalIdx k) k 1))
          (p : Fin (updateIdx (canonicalIdx k) k 1 m + 1)),
          (Y.s0.onObj x0 t).val p = (0, 0) := by
        intro t p
        dsimp only [Y, SimpGrpd.s0, NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
        have hk_last : k.val = m.val - 1 := by omega
        -- Use boxSum over m.val = k.val + 1: the top coordinate k has lo = hi = 0!
        have hm_eq : m.val = k.val + 1 := hkm_succ.symm
        have hbox0 : ∀ {d : Nat} (hd : d = k.val + 1) (lo' hi' : Fin d → Nat)
            (g : (Fin d → Nat) → Nat × Nat),
            hi' ⟨k.val, by omega⟩ ≤ lo' ⟨k.val, by omega⟩ → boxSum d lo' hi' g = (0, 0) := by
          intro d hd lo' hi' g hle
          subst hd
          dsimp only [boxSum]
          exact natRangeSum_empty hle _
        apply hbox0 hm_eq
        dsimp only
        have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
        rw [dif_pos hEq]; erw [monoFin_cast_fn, monoFin_cast_fn]
        exact Nat.le_refl 0
      have hinv_eq_s0 : ∀ (f : (Y.obj 1).Obj), IsH1Inv Y f → f = Y.s0.onObj x0 := by
        intro f hf
        rcases hf with ⟨g, ⟨σ, hσ2, hσ0, hσ1, _⟩, _⟩
        -- Since Y is discrete, hσ2, hσ0, hσ1 give strict equalities:
        -- Y.d2_2 σ = f, Y.d0_2 σ = g.f, Y.d1_2 σ = Y.s0.onObj x0!
        have hd2 : Y.d2_2.onObj σ = f := hσ2.down
        have hd1 : Y.d1_2.onObj σ = Y.s0.onObj x0 := by
          have h1 : Y.d1_2.onObj σ = Y.s0.onObj (Y.d1.onObj f) := hσ1.down
          rw [h1, hx0_uniq (Y.d1.onObj f)]
        funext t; apply Subtype.ext; funext p
        rw [hs0_zero t p]
        -- Compute (Y.d1_2.onObj σ t).val p = pairAdd ((Y.d2_2.onObj σ t).val p) ((Y.d0_2.onObj σ t).val p)!
        have h1_val : (Y.d1_2.onObj σ t).val p = (0, 0) := by rw [hd1, hs0_zero]
        -- Evaluate Y.d1_2 and Y.d2_2 on σ at (t, p):
        have hd1_eval : (Y.d1_2.onObj σ t).val p =
            pairAdd ((Y.d2_2.onObj σ t).val p) ((Y.d0_2.onObj σ t).val p) := by
          dsimp only [Y, SimpGrpd.d1_2, SimpGrpd.d2_2, SimpGrpd.d0_2, NSimpGrpd.slice,
            minCounterexample, discFunctor, minMapFn]
          -- For every i : Fin m.val, either i < k (where t i = 0, lo = 0, hi = 1) or i = k (where d1_2 gives [0,2), d2_2 gives [0,1), d0_2 gives [1,2)).
          have hm_eq : m.val = k.val + 1 := hkm_succ.symm
          have hbox_split : ∀ {d : Nat} (hd : d = k.val + 1)
              (lo1 hi1 lo2 hi2 lo0 hi0 : Fin d → Nat) (g : (Fin d → Nat) → Nat × Nat),
              (∀ i : Fin d, i.val < k.val → lo1 i = lo2 i ∧ hi1 i = hi2 i ∧ lo1 i = lo0 i ∧ hi1 i = hi0 i) →
              lo1 ⟨k.val, by omega⟩ = 0 → hi1 ⟨k.val, by omega⟩ = 2 →
              lo2 ⟨k.val, by omega⟩ = 0 → hi2 ⟨k.val, by omega⟩ = 1 →
              lo0 ⟨k.val, by omega⟩ = 1 → hi0 ⟨k.val, by omega⟩ = 2 →
              boxSum d lo1 hi1 g = pairAdd (boxSum d lo2 hi2 g) (boxSum d lo0 hi0 g) := by
            intro d hd lo1 hi1 lo2 hi2 lo0 hi0 g hlt h1l h1h h2l h2h h0l h0h
            subst hd
            dsimp only [boxSum]
            rw [h1l, h1h, h2l, h2h, h0l, h0h]
            have h2_eq : (fun i : Fin k.val => lo2 i.castSucc) = (fun i => lo1 i.castSucc) :=
              funext fun i => (hlt i.castSucc i.isLt).1.symm
            have h2h_eq : (fun i : Fin k.val => hi2 i.castSucc) = (fun i => hi1 i.castSucc) :=
              funext fun i => (hlt i.castSucc i.isLt).2.1.symm
            have h0_eq : (fun i : Fin k.val => lo0 i.castSucc) = (fun i => lo1 i.castSucc) :=
              funext fun i => (hlt i.castSucc i.isLt).2.2.1.symm
            have h0h_eq : (fun i : Fin k.val => hi0 i.castSucc) = (fun i => hi1 i.castSucc) :=
              funext fun i => (hlt i.castSucc i.isLt).2.2.2.symm
            rw [h2_eq, h2h_eq, h0_eq, h0h_eq]
            exact (natRangeSum_split (a := 0) (b := 1) (c := 2) (by omega) (by omega) _).symm
          have hfm1 : (((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ1_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p).val = p.val := by
            rw [dif_neg hkm.symm]; erw [monoFin_cast_id_fn]
          have hfm2 : (((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ2_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p).val = p.val := by
            rw [dif_neg hkm.symm]; erw [monoFin_cast_id_fn]
          have hfm0 : (((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ0_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p).val = p.val := by
            rw [dif_neg hkm.symm]; erw [monoFin_cast_id_fn]
          have hq2 : ((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ2_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p =
              ((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ1_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p :=
            Fin.ext (by rw [hfm2, hfm1])
          have hq0 : ((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ0_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p =
              ((if h : m = k then MonoFin.cast (if_pos h).symm (if_pos h).symm MonoFin.δ1_2
              else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx k m))) :
              MonoFin (updateIdx (canonicalIdx k) k 1 m) (updateIdx (canonicalIdx k) k 2 m)).fn p :=
            Fin.ext (by rw [hfm0, hfm1])
          erw [hq2, hq0]
          have htk0 : (t ⟨k.val, hkm_lt⟩).val = 0 := by
            have h1 := (t ⟨k.val, hkm_lt⟩).isLt
            have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            simp only [updateIdx, hEq, ↓reduceIte] at h1; omega
          apply hbox_split hm_eq
          · intro i hik
            have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dif_neg hne]
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ1_2, Fin.val_cast]; simp only [htk0, ↓reduceIte]
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ1_2, Fin.val_cast]
            simp only [htk0, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ2_2, MonoFin.initSeg, Fin.val_cast]; exact htk0
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ2_2, MonoFin.initSeg, Fin.val_cast]; rw [htk0]
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ0_2, MonoFin.lastEdge, Fin.val_cast]
            simp only [htk0, ↓reduceIte]
          · have hEq : (⟨k.val, Nat.lt_trans hkm_lt m.isLt⟩ : Fin n) = k := Fin.ext rfl
            rw [dif_pos hEq]; erw [monoFin_cast_fn]; dsimp only [MonoFin.δ0_2, MonoFin.lastEdge, Fin.val_cast]
            simp only [htk0, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
        rw [hd1_eval, hd2] at h1_val
        have hfst := congrArg Prod.fst h1_val
        have hsnd := congrArg Prod.snd h1_val
        dsimp only [pairAdd] at hfst hsnd
        exact Prod.ext (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ u v _; cases u; cases v; rfl
      · intro x y _
        exact ⟨⟨(hx0_uniq x).trans (hx0_uniq y).symm⟩, rfl⟩
      · intro u
        refine ⟨x0, ⟨⟨(hinv_eq_s0 u.val u.property).symm⟩⟩⟩

/-- The `m`-th canonical slice of `minCounterexample m` is NOT complete. -/
theorem minCounterexample_not_complete_self {n : Nat} (m : Fin n) :
    ¬ IsComplete ((minCounterexample m).slice m (canonicalIdx m)) := by
  let Y := (minCounterexample m).slice m (canonicalIdx m)
  intro hComp
  -- Construct the non-degenerate invertible 1-simplex e : (1, 0) → (0, 1).
  let e : (Y.obj 1).Obj := fun _ =>
    ⟨fun p => if p.val = 0 then (1, 0) else (0, 1),
     fun p1 p2 => by dsimp only; split <;> split <;> simp⟩
  let e' : (Y.obj 1).Obj := fun _ =>
    ⟨fun p => if p.val = 0 then (0, 1) else (1, 0),
     fun p1 p2 => by dsimp only; split <;> split <;> simp⟩
  -- Helper: any map φ : MonoFin a b in Y just precomposes the chain with φ!
  have hYmap : ∀ {a b : Nat} (φ : MonoFin a b) (x : (Y.obj b).Obj)
      (t : BeforeIdx m (updateIdx (canonicalIdx m) m a)) (p : Fin (updateIdx (canonicalIdx m) m a m + 1)),
      ((Y.map φ).onObj x t).val p =
      (x (fun i => ⟨0, by
        have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [updateIdx, hne, ↓reduceIte, canonicalIdx, i.isLt]; omega⟩)).val
        ⟨(φ.fn ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1⟩).val,
         by simp only [updateIdx, ↓reduceIte]; exact (φ.fn _).isLt⟩ := by
    intro a b φ x t p
    dsimp only [Y, NSimpGrpd.slice, minCounterexample, discFunctor, minMapFn]
    have ht0 : ∀ i : Fin m.val, (t i).val = 0 := by
      intro i
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h1 := (t i).isLt
      simp only [updateIdx, hne, ↓reduceIte, canonicalIdx, i.isLt] at h1; omega
    have hlo : (fun i : Fin m.val =>
        (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = m then
            MonoFin.cast (if_pos h).symm (if_pos h).symm φ
          else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx m ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
          MonoFin (updateIdx (canonicalIdx m) m a ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
            (updateIdx (canonicalIdx m) m b ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
          ⟨(t i).val, Nat.lt_succ_of_lt (t i).isLt⟩).val) = fun _ => 0 := by
      funext i
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [dif_neg hne]; erw [monoFin_cast_id_fn]; exact ht0 i
    have hhi : (fun i : Fin m.val =>
        (((if h : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) = m then
            MonoFin.cast (if_pos h).symm (if_pos h).symm φ
          else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx m ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩))) :
          MonoFin (updateIdx (canonicalIdx m) m a ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)
            (updateIdx (canonicalIdx m) m b ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩)).fn
          ⟨(t i).val + 1, Nat.succ_lt_succ (t i).isLt⟩).val) = fun _ => 0 + 1 := by
      funext i
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [dif_neg hne]; erw [monoFin_cast_id_fn]; dsimp only; rw [ht0 i]
    rw [hlo, hhi, boxSum_single]
    have hlt_all : ∀ i : Fin m.val, 0 < updateIdx (canonicalIdx m) m b ⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ := by
      intro i
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [updateIdx, hne, ↓reduceIte, canonicalIdx, i.isLt]; omega
    dsimp only [evalMinObj]; rw [dif_pos hlt_all]
    have hfm : (((if h : m = m then MonoFin.cast (if_pos h).symm (if_pos h).symm φ
        else MonoFin.cast (if_neg h).symm (if_neg h).symm (MonoFin.id (canonicalIdx m m))) :
        MonoFin (updateIdx (canonicalIdx m) m a m) (updateIdx (canonicalIdx m) m b m)).fn p).val =
        (φ.fn ⟨p.val, by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1⟩).val := by
      rw [dif_pos rfl]; erw [monoFin_cast_fn]; rfl
    exact congrArg (x (fun i => ⟨0, hlt_all i⟩)).val (Fin.ext hfm)
  -- Prove IsH1Inv Y e.
  have he_inv : IsH1Inv Y e := by
    have hd0e : Y.d0.onObj e = Y.d1.onObj e' := by
      funext t; apply Subtype.ext; funext p
      rw [SimpGrpd.d0, SimpGrpd.d1, hYmap, hYmap]; rfl
    have hd1e : Y.d0.onObj e' = Y.d1.onObj e := by
      funext t; apply Subtype.ext; funext p
      rw [SimpGrpd.d0, SimpGrpd.d1, hYmap, hYmap]; rfl
    let g : HomFiberObj Y (Y.d0.onObj e) (Y.d1.onObj e) :=
      { f := e', src := Grpd.eqToHom hd0e, tgt := Grpd.eqToHom hd1e }
    have hCompDisc : ∀ {x y z : (Y.obj 0).Obj} (f1 : HomFiberObj Y x y) (f2 : HomFiberObj Y y z)
        (f3 : HomFiberObj Y x z) (σ : (Y.obj 2).Obj),
        Y.d2_2.onObj σ = f1.f → Y.d0_2.onObj σ = f2.f → Y.d1_2.onObj σ = f3.f →
        H1CompRel Y f2 f1 f3 := by
      intro x y z f1 f2 f3 σ h2 h0 h1
      have hSub0 : ∀ {u v : (Y.obj 0).Obj} (a b : (Y.obj 0).Hom u v), a = b := fun a b => by
        cases a; cases b; rfl
      refine ⟨σ, ⟨h2⟩, ⟨h0⟩, ⟨h1⟩,
        (Y.obj 0).comp ((Y.obj 0).inv (Y.d1.onHom ⟨h2⟩)) f1.src,
        (Y.obj 0).comp f1.tgt (Y.d0.onHom ⟨h2⟩),
        (Y.obj 0).comp f2.tgt (Y.d0.onHom ⟨h0⟩),
        hSub0 _ _, hSub0 _ _, hSub0 _ _, hSub0 _ _, hSub0 _ _, hSub0 _ _⟩
    refine ⟨g, ?_, ?_⟩
    · let σ1 : (Y.obj 2).Obj := fun _ =>
        ⟨fun p => if p.val = 1 then (0, 1) else (1, 0),
         fun p1 p2 => by dsimp only; split <;> split <;> simp⟩
      apply hCompDisc (selfFiber Y e) g (idFiber Y (Y.d1.onObj e)) σ1
      · funext t; apply Subtype.ext; funext p
        rw [SimpGrpd.d2_2, hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ1, selfFiber, e, MonoFin.δ2_2, MonoFin.initSeg]
        by_cases h0 : p.val = 0
        · simp [h0]
        · have h1 : p.val = 1 := by omega
          simp [h1]
      · funext t; apply Subtype.ext; funext p
        rw [SimpGrpd.d0_2, hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ1, g, e', MonoFin.δ0_2, MonoFin.lastEdge]
        by_cases h0 : p.val = 0
        · simp [h0]
        · have h1 : p.val = 1 := by omega
          simp [h1]
      · funext t; apply Subtype.ext; funext p
        dsimp only [idFiber]
        rw [SimpGrpd.d1_2, SimpGrpd.s0, SimpGrpd.d1, hYmap, hYmap]; erw [hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ1, e, MonoFin.δ1_2, MonoFin.constZero, MonoFin.δ1_1, MonoFin.vertex]
        by_cases h0 : p.val = 0 <;> simp [h0]
    · let σ2 : (Y.obj 2).Obj := fun _ =>
        ⟨fun p => if p.val = 1 then (1, 0) else (0, 1),
         fun p1 p2 => by dsimp only; split <;> split <;> simp⟩
      apply hCompDisc g (selfFiber Y e) (idFiber Y (Y.d0.onObj e)) σ2
      · funext t; apply Subtype.ext; funext p
        rw [SimpGrpd.d2_2, hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ2, g, e', MonoFin.δ2_2, MonoFin.initSeg]
        by_cases h0 : p.val = 0
        · simp [h0]
        · have h1 : p.val = 1 := by omega
          simp [h1]
      · funext t; apply Subtype.ext; funext p
        rw [SimpGrpd.d0_2, hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ2, selfFiber, e, MonoFin.δ0_2, MonoFin.lastEdge]
        by_cases h0 : p.val = 0
        · simp [h0]
        · have h1 : p.val = 1 := by omega
          simp [h1]
      · funext t; apply Subtype.ext; funext p
        dsimp only [idFiber]
        rw [SimpGrpd.d1_2, SimpGrpd.s0, SimpGrpd.d0, hYmap, hYmap]; erw [hYmap]
        have hp2 : p.val < 2 := by have h1 := p.isLt; simp only [updateIdx, ↓reduceIte] at h1; exact h1
        dsimp only [σ2, e, MonoFin.δ1_2, MonoFin.constZero, MonoFin.δ0_1, MonoFin.vertex]
        by_cases h0 : p.val = 0 <;> simp [h0]
  -- By completeness, e is isomorphic (hence equal, since Y_1 is discrete) to Y.s0.onObj x for some x.
  rcases hComp.2.2 ⟨e, he_inv⟩ with ⟨x, ⟨γ⟩⟩
  have heq : Y.s0.onObj x = e := γ.down
  let t1 : BeforeIdx m (updateIdx (canonicalIdx m) m 1) := fun i =>
    ⟨0, by
      have hne : (⟨i.val, Nat.lt_trans i.isLt m.isLt⟩ : Fin n) ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [updateIdx, hne, ↓reduceIte, canonicalIdx, i.isLt]; omega⟩
  have h0 := congrFun (congrArg Subtype.val (congrFun heq t1)) ⟨0, by simp [updateIdx]⟩
  have h1 := congrFun (congrArg Subtype.val (congrFun heq t1)) ⟨1, by simp [updateIdx]⟩
  rw [SimpGrpd.s0, hYmap] at h0 h1
  dsimp only [e, MonoFin.constZero] at h0 h1
  simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
  have hcontra : (1, 0) = (0, 1) := h0.symm.trans h1
  exact Nat.one_ne_zero (congrArg Prod.fst hcontra)

/-- **Part 3 (Minimality)**: No proper subset of the `n` canonical slices suffices. -/
theorem part3_minimality (n : Nat) (m : Fin n) :
    ∃ X : NSimpGrpd n,
      IsNFoldSegal X ∧
      (∀ k : Fin n, k ≠ m → IsComplete (X.slice k (canonicalIdx k))) ∧
      ¬ IsComplete (X.slice m (canonicalIdx m)) :=
  ⟨minCounterexample m,
   ⟨minCounterexample_isNUpleSegal m, minCounterexample_isEssConst m⟩,
   fun k hkm => minCounterexample_complete_ne m k hkm,
   minCounterexample_not_complete_self m⟩

end OMA.P_mo_182984

theorem OMA.solution : type_of% @OMA.S_mo_182984.main :=
  ⟨fun _ X hX => OMA.P_mo_182984.part1_binary_reduction X hX,
   fun _ X hX =>
     ⟨fun hC m => hC m (OMA.S_mo_182984.canonicalIdx m),
      OMA.P_mo_182984.part2_canonical_reduction X hX⟩,
   OMA.P_mo_182984.part3_minimality,
   OMA.P_mo_182984.part4⟩
