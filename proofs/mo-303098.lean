import OMAStatements.S_mo_303098

namespace OMA.P_mo_303098

open OMA.S_mo_303098

/-! ## Section 1: PullbackCat helpers and Part (1) `IsIntVKIndexedCoprod` -/

section Helpers

variable {C : PullbackCat}

theorem SliceHom.ext {c : C.Obj} {X Y : SliceObj C c} {f g : SliceHom X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem DescHom.ext {c : C.Obj} {G : InternalGroupoid C c} {D₁ D₂ : DescObj G}
    {f g : DescHom D₁ D₂} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem SliceHom.id_comp {c : C.Obj} {X Y : SliceObj C c} (f : SliceHom X Y) :
    SliceHom.comp (SliceHom.id Y) f = f :=
  SliceHom.ext (C.id_comp f.hom)

theorem SliceHom.comp_id {c : C.Obj} {X Y : SliceObj C c} (f : SliceHom X Y) :
    SliceHom.comp f (SliceHom.id X) = f :=
  SliceHom.ext (C.comp_id f.hom)

theorem SliceHom.comp_assoc {c : C.Obj} {W X Y Z : SliceObj C c}
    (h : SliceHom Y Z) (g : SliceHom X Y) (f : SliceHom W X) :
    SliceHom.comp (SliceHom.comp h g) f = SliceHom.comp h (SliceHom.comp g f) :=
  SliceHom.ext (C.comp_assoc h.hom g.hom f.hom)

def SliceIso.refl {c : C.Obj} (X : SliceObj C c) : SliceIso X X where
  toHom := SliceHom.id X
  invHom := SliceHom.id X
  inv_to := SliceHom.id_comp _
  to_inv := SliceHom.id_comp _

def SliceIso.symm {c : C.Obj} {X Y : SliceObj C c} (e : SliceIso X Y) : SliceIso Y X where
  toHom := e.invHom
  invHom := e.toHom
  inv_to := e.to_inv
  to_inv := e.inv_to

def SliceIso.trans {c : C.Obj} {X Y Z : SliceObj C c}
    (e₁ : SliceIso X Y) (e₂ : SliceIso Y Z) : SliceIso X Z where
  toHom := SliceHom.comp e₂.toHom e₁.toHom
  invHom := SliceHom.comp e₁.invHom e₂.invHom
  inv_to := by
    rw [SliceHom.comp_assoc, ← SliceHom.comp_assoc e₂.invHom, e₂.inv_to, SliceHom.id_comp, e₁.inv_to]
  to_inv := by
    rw [SliceHom.comp_assoc, ← SliceHom.comp_assoc e₁.toHom, e₁.to_inv, SliceHom.id_comp, e₂.to_inv]

theorem pbHom_id {a b : C.Obj} (f : C.Hom a b) (Y : SliceObj C b) :
    pbHom f (SliceHom.id Y) = SliceHom.id (pbObj f Y) := by
  apply SliceHom.ext
  dsimp only [pbHom, SliceHom.id]
  refine (C.pbLift_uniq Y.hom f (C.pbFst Y.hom f) (C.pbSnd Y.hom f) (C.pbComm _ _) _
    (by exact (C.pbLift_fst _ _ _ _ _).trans (C.id_comp _)) (C.pbLift_snd _ _ _ _ _)).trans
    (C.pbLift_uniq Y.hom f (C.pbFst Y.hom f) (C.pbSnd Y.hom f) (C.pbComm _ _) _
      (C.comp_id _) (C.comp_id _)).symm

theorem pbHom_comp {a b : C.Obj} (f : C.Hom a b) {Y₁ Y₂ Y₃ : SliceObj C b}
    (v : SliceHom Y₂ Y₃) (u : SliceHom Y₁ Y₂) :
    pbHom f (SliceHom.comp v u) = SliceHom.comp (pbHom f v) (pbHom f u) := by
  apply SliceHom.ext
  dsimp only [pbHom, SliceHom.comp]
  symm
  apply C.pbLift_uniq
  · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc]
  · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]

def pbIso {a b : C.Obj} (f : C.Hom a b) {Y₁ Y₂ : SliceObj C b} (e : SliceIso Y₁ Y₂) :
    SliceIso (pbObj f Y₁) (pbObj f Y₂) where
  toHom := pbHom f e.toHom
  invHom := pbHom f e.invHom
  inv_to := by rw [← pbHom_comp, e.inv_to, pbHom_id]
  to_inv := by rw [← pbHom_comp, e.to_inv, pbHom_id]

/-- Pullback along `C.id c` is naturally isomorphic to the identity functor on `C / c`. -/
def pbIdIso {c : C.Obj} (Y : SliceObj C c) : SliceIso (pbObj (C.id c) Y) Y where
  toHom := ⟨C.pbFst Y.hom (C.id c), by rw [C.pbComm, C.id_comp]⟩
  invHom := ⟨C.pbLift Y.hom (C.id c) (C.id Y.dom) Y.hom (by rw [C.comp_id, C.id_comp]),
    C.pbLift_snd _ _ _ _ _⟩
  inv_to := by
    apply SliceHom.ext
    dsimp only [SliceHom.comp, SliceHom.id]
    refine (C.pbLift_uniq Y.hom (C.id c) (C.pbFst Y.hom (C.id c)) (C.pbSnd Y.hom (C.id c)) (C.pbComm _ _) _
      (by rw [← C.comp_assoc, C.pbLift_fst, C.id_comp])
      (by rw [← C.comp_assoc, C.pbLift_snd, C.pbComm, C.id_comp])).trans
      (C.pbLift_uniq Y.hom (C.id c) _ _ _ _ (C.comp_id _) (C.comp_id _)).symm
  to_inv := by
    apply SliceHom.ext
    dsimp only [SliceHom.comp, SliceHom.id]
    exact C.pbLift_fst _ _ _ _ _

/-- Pullback pasting isomorphism: `pbObj g (pbObj f Y) ≅ pbObj (C.comp f g) Y`. -/
def pbCompIso {a b c : C.Obj} (f : C.Hom b c) (g : C.Hom a b) (Y : SliceObj C c) :
    SliceIso (pbObj g (pbObj f Y)) (pbObj (C.comp f g) Y) where
  toHom :=
    ⟨C.pbLift Y.hom (C.comp f g)
      (C.comp (C.pbFst Y.hom f) (C.pbFst (C.pbSnd Y.hom f) g))
      (C.pbSnd (C.pbSnd Y.hom f) g)
      (by rw [← C.comp_assoc, C.pbComm, C.comp_assoc, C.pbComm, ← C.comp_assoc]),
     C.pbLift_snd _ _ _ _ _⟩
  invHom :=
    ⟨C.pbLift (C.pbSnd Y.hom f) g
      (C.pbLift Y.hom f
        (C.pbFst Y.hom (C.comp f g))
        (C.comp g (C.pbSnd Y.hom (C.comp f g)))
        (by rw [← C.comp_assoc, C.pbComm]))
      (C.pbSnd Y.hom (C.comp f g))
      (by rw [C.pbLift_snd]),
     C.pbLift_snd _ _ _ _ _⟩
  inv_to := by
    apply SliceHom.ext
    dsimp only [SliceHom.comp, SliceHom.id]
    refine (C.pbLift_uniq (C.pbSnd Y.hom f) g
      (C.pbFst (C.pbSnd Y.hom f) g) (C.pbSnd (C.pbSnd Y.hom f) g) (C.pbComm _ _) _ ?_ ?_).trans
      (C.pbLift_uniq (C.pbSnd Y.hom f) g _ _ _ _ (C.comp_id _) (C.comp_id _)).symm
    · rw [← C.comp_assoc, C.pbLift_fst]
      refine (C.pbLift_uniq Y.hom f
        (C.comp (C.pbFst Y.hom f) (C.pbFst (C.pbSnd Y.hom f) g))
        (C.comp (C.pbSnd Y.hom f) (C.pbFst (C.pbSnd Y.hom f) g))
        (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm]) _ ?_ ?_).trans
        (C.pbLift_uniq Y.hom f _ _ _ _ rfl rfl).symm
      · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
      · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.pbComm]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  to_inv := by
    apply SliceHom.ext
    dsimp only [SliceHom.comp, SliceHom.id]
    refine (C.pbLift_uniq Y.hom (C.comp f g)
      (C.pbFst Y.hom (C.comp f g)) (C.pbSnd Y.hom (C.comp f g)) (C.pbComm _ _) _ ?_ ?_).trans
      (C.pbLift_uniq Y.hom (C.comp f g) _ _ _ _ (C.comp_id _) (C.comp_id _)).symm
    · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]

/-- Part (1): Every `C`-indexed coproduct `Sigma_p X` is internally van Kampen in every pullback category. -/
theorem part1_indexedCoprod (C : PullbackCat) (c I : C.Obj) (p : C.Hom I c) (X : SliceObj C I) :
    IsIntVKIndexedCoprod p X := by
  intro e
  let G : SliceObj C (C.pb X.hom (C.pbFst p e.hom)) →
      SliceObj C (C.pb (C.comp p X.hom) e.hom) := fun Z =>
    ⟨Z.dom,
     C.pbLift (C.comp p X.hom) e.hom
       (C.comp (C.pbFst X.hom (C.pbFst p e.hom)) Z.hom)
       (C.comp (C.pbSnd p e.hom) (C.comp (C.pbSnd X.hom (C.pbFst p e.hom)) Z.hom))
       (by
         rw [C.comp_assoc, ← C.comp_assoc X.hom, C.pbComm, C.comp_assoc,
           ← C.comp_assoc p, C.pbComm, C.comp_assoc])⟩
  have hGF : ∀ Y, G (indexedCoprodCompare p X e Y) = Y := by
    intro Y
    cases Y with | mk yd yh =>
    dsimp only [G, indexedCoprodCompare]
    congr 1
    refine (C.pbLift_uniq (C.comp p X.hom) e.hom
      (C.comp (C.pbFst (C.comp p X.hom) e.hom) yh)
      (C.comp (C.pbSnd (C.comp p X.hom) e.hom) yh)
      (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm]) _ ?_ ?_).trans
      (C.pbLift_uniq (C.comp p X.hom) e.hom _ _ _ _ rfl rfl).symm
    · rw [C.pbLift_fst, C.pbLift_fst]
    · rw [C.pbLift_snd, C.pbLift_snd, C.pbLift_snd]
  have hFG : ∀ Z, indexedCoprodCompare p X e (G Z) = Z := by
    intro Z
    cases Z with | mk zd zh =>
    dsimp only [G, indexedCoprodCompare]
    congr 1
    refine (C.pbLift_uniq X.hom (C.pbFst p e.hom)
      (C.comp (C.pbFst X.hom (C.pbFst p e.hom)) zh)
      (C.comp (C.pbSnd X.hom (C.pbFst p e.hom)) zh)
      (by rw [← C.comp_assoc, ← C.comp_assoc, C.pbComm]) _ ?_ ?_).trans
      (C.pbLift_uniq X.hom (C.pbFst p e.hom) _ _ _ _ rfl rfl).symm
    · rw [C.pbLift_fst, C.pbLift_fst]
    · rw [C.pbLift_snd]
      refine (C.pbLift_uniq p e.hom
        (C.comp (C.pbFst p e.hom) (C.comp (C.pbSnd X.hom (C.pbFst p e.hom)) zh))
        (C.comp (C.pbSnd p e.hom) (C.comp (C.pbSnd X.hom (C.pbFst p e.hom)) zh))
        (by rw [← C.comp_assoc, C.pbComm, C.comp_assoc]) _ ?_ ?_).trans
        (C.pbLift_uniq p e.hom _ _ _ _ rfl rfl).symm
      · rw [C.pbLift_fst, C.pbLift_fst, ← C.comp_assoc, C.pbComm, C.comp_assoc]
      · rw [C.pbLift_snd, C.pbLift_snd]
  let Gmap : ∀ {Z₁ Z₂ : SliceObj C (C.pb X.hom (C.pbFst p e.hom))},
      SliceHom Z₁ Z₂ → SliceHom (G Z₁) (G Z₂) := fun u =>
    ⟨u.hom, by
      dsimp only [G]
      refine (C.pbLift_uniq (C.comp p X.hom) e.hom _ _ _ _ ?_ ?_).trans rfl
      · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, u.comm]
      · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.comp_assoc, u.comm]⟩
  refine ⟨G, Gmap, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y; rw [hGF Y]; exact ⟨SliceIso.refl Y⟩
  · intro Z; rw [hFG Z]; exact ⟨SliceIso.refl Z⟩
  · intro Z; exact SliceHom.ext rfl
  · intro Z₁ Z₂ Z₃ w u; exact SliceHom.ext rfl
  · intro Y₁ Y₂ v
    refine ⟨⟨v.hom, ?_⟩, rfl, fun u' hu' => SliceHom.ext hu'⟩
    have hGF_hom : ∀ (Y : SliceObj C (C.pb (C.comp p X.hom) e.hom)),
        (G (indexedCoprodCompare p X e Y)).hom = Y.hom := by
      intro Y
      have h := hGF Y
      cases Y
      injection h
    have hc : C.comp (G (indexedCoprodCompare p X e Y₂)).hom v.hom =
        (G (indexedCoprodCompare p X e Y₁)).hom := (Gmap v).comm
    rw [hGF_hom Y₁, hGF_hom Y₂] at hc
    exact hc

/-! ## Section 2: Part (2) Internal -> External and Base-Change Stability -/

/-- Transport `IsExtVKBinCoprod` across a pair of commuting squares whose vertical sides are isomorphisms. -/
theorem extVKBinCoprod_of_iso {c c' : C.Obj}
    {X₁ X₂ Q : SliceObj C c} {i₁ : SliceHom X₁ Q} {i₂ : SliceHom X₂ Q}
    {X₁' X₂' Q' : SliceObj C c'} {i₁' : SliceHom X₁' Q'} {i₂' : SliceHom X₂' Q'}
    (eQ : C.Hom Q'.dom Q.dom) (eQinv : C.Hom Q.dom Q'.dom)
    (heQ1 : C.comp eQinv eQ = C.id Q'.dom) (heQ2 : C.comp eQ eQinv = C.id Q.dom)
    (e1 : C.Hom X₁'.dom X₁.dom) (e1inv : C.Hom X₁.dom X₁'.dom)
    (he11 : C.comp e1inv e1 = C.id X₁'.dom) (he12 : C.comp e1 e1inv = C.id X₁.dom)
    (e2 : C.Hom X₂'.dom X₂.dom) (e2inv : C.Hom X₂.dom X₂'.dom)
    (he21 : C.comp e2inv e2 = C.id X₂'.dom) (he22 : C.comp e2 e2inv = C.id X₂.dom)
    (hc1 : C.comp i₁.hom e1 = C.comp eQ i₁'.hom)
    (hc2 : C.comp i₂.hom e2 = C.comp eQ i₂'.hom)
    (h : IsExtVKBinCoprod i₁' i₂') :
    IsExtVKBinCoprod i₁ i₂ := by
  have hc1' : C.comp i₁'.hom e1inv = C.comp eQinv i₁.hom := by
    calc C.comp i₁'.hom e1inv
        = C.comp (C.id Q'.dom) (C.comp i₁'.hom e1inv) := (C.id_comp _).symm
      _ = C.comp (C.comp eQinv eQ) (C.comp i₁'.hom e1inv) := by rw [heQ1]
      _ = C.comp eQinv (C.comp (C.comp eQ i₁'.hom) e1inv) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eQinv (C.comp (C.comp i₁.hom e1) e1inv) := by rw [← hc1]
      _ = C.comp eQinv (C.comp i₁.hom (C.comp e1 e1inv)) := by rw [C.comp_assoc]
      _ = C.comp eQinv i₁.hom := by rw [he12, C.comp_id]
  have hc2' : C.comp i₂'.hom e2inv = C.comp eQinv i₂.hom := by
    calc C.comp i₂'.hom e2inv
        = C.comp (C.id Q'.dom) (C.comp i₂'.hom e2inv) := (C.id_comp _).symm
      _ = C.comp (C.comp eQinv eQ) (C.comp i₂'.hom e2inv) := by rw [heQ1]
      _ = C.comp eQinv (C.comp (C.comp eQ i₂'.hom) e2inv) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eQinv (C.comp (C.comp i₂.hom e2) e2inv) := by rw [← hc2]
      _ = C.comp eQinv (C.comp i₂.hom (C.comp e2 e2inv)) := by rw [C.comp_assoc]
      _ = C.comp eQinv i₂.hom := by rw [he22, C.comp_id]
  -- Helper: reindex slice object along an iso
  let reidx : ∀ {a b : C.Obj} (f : C.Hom a b) (finv : C.Hom b a),
      SliceObj C a → SliceObj C b := fun f _ Y => ⟨Y.dom, C.comp f Y.hom⟩
  -- Pullback of reidx along a commuting iso square
  let pbReidxIso : ∀ {a b a' b' : C.Obj}
      (j : C.Hom a b) (j' : C.Hom a' b')
      (fa : C.Hom a' a) (fainv : C.Hom a a')
      (fb : C.Hom b' b) (fbinv : C.Hom b b')
      (_ : C.comp fainv fa = C.id a') (_ : C.comp fa fainv = C.id a)
      (_ : C.comp fbinv fb = C.id b') (_ : C.comp fb fbinv = C.id b)
      (_ : C.comp j fa = C.comp fb j')
      (Y : SliceObj C b'),
      SliceIso (pbObj j (reidx fb fbinv Y)) (reidx fa fainv (pbObj j' Y)) :=
    fun j j' fa fainv fb fbinv hfa1 hfa2 hfb1 hfb2 hcomm Y =>
      have hcomm' : C.comp j' fainv = C.comp fbinv j := by
        calc C.comp j' fainv
            = C.comp (C.id _) (C.comp j' fainv) := (C.id_comp _).symm
          _ = C.comp (C.comp fbinv fb) (C.comp j' fainv) := by rw [hfb1]
          _ = C.comp fbinv (C.comp (C.comp fb j') fainv) := by rw [C.comp_assoc, C.comp_assoc]
          _ = C.comp fbinv (C.comp (C.comp j fa) fainv) := by rw [← hcomm]
          _ = C.comp fbinv (C.comp j (C.comp fa fainv)) := by rw [C.comp_assoc]
          _ = C.comp fbinv j := by rw [hfa2, C.comp_id]
      { toHom :=
          ⟨C.pbLift Y.hom j'
            (C.pbFst (C.comp fb Y.hom) j)
            (C.comp fainv (C.pbSnd (C.comp fb Y.hom) j))
            (by
              calc C.comp Y.hom (C.pbFst (C.comp fb Y.hom) j)
                  = C.comp (C.id _) (C.comp Y.hom (C.pbFst (C.comp fb Y.hom) j)) := (C.id_comp _).symm
                _ = C.comp (C.comp fbinv fb) (C.comp Y.hom (C.pbFst (C.comp fb Y.hom) j)) := by rw [hfb1]
                _ = C.comp fbinv (C.comp (C.comp fb Y.hom) (C.pbFst (C.comp fb Y.hom) j)) := by rw [C.comp_assoc, C.comp_assoc]
                _ = C.comp fbinv (C.comp j (C.pbSnd (C.comp fb Y.hom) j)) := by rw [C.pbComm]
                _ = C.comp (C.comp fbinv j) (C.pbSnd (C.comp fb Y.hom) j) := (C.comp_assoc _ _ _).symm
                _ = C.comp (C.comp j' fainv) (C.pbSnd (C.comp fb Y.hom) j) := by rw [hcomm']
                _ = C.comp j' (C.comp fainv (C.pbSnd (C.comp fb Y.hom) j)) := C.comp_assoc _ _ _),
           by dsimp only [reidx]; rw [C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa2, C.id_comp]⟩
        invHom :=
          ⟨C.pbLift (C.comp fb Y.hom) j
            (C.pbFst Y.hom j')
            (C.comp fa (C.pbSnd Y.hom j'))
            (by rw [C.comp_assoc, C.pbComm, ← C.comp_assoc, ← hcomm, C.comp_assoc]),
           C.pbLift_snd _ _ _ _ _⟩
        inv_to := by
          apply SliceHom.ext
          dsimp only [SliceHom.comp, SliceHom.id]
          refine (C.pbLift_uniq (C.comp fb Y.hom) j
            (C.pbFst (C.comp fb Y.hom) j) (C.pbSnd (C.comp fb Y.hom) j) (C.pbComm _ _) _
            (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst])
            (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa2, C.id_comp])).trans
            (C.pbLift_uniq (C.comp fb Y.hom) j _ _ _ _ (C.comp_id _) (C.comp_id _)).symm
        to_inv := by
          apply SliceHom.ext
          dsimp only [SliceHom.comp, SliceHom.id]
          refine (C.pbLift_uniq Y.hom j'
            (C.pbFst Y.hom j') (C.pbSnd Y.hom j') (C.pbComm _ _) _
            (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst])
            (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa1, C.id_comp])).trans
            (C.pbLift_uniq Y.hom j' _ _ _ _ (C.comp_id _) (C.comp_id _)).symm }
  constructor
  · intro Y₁ Y₂
    obtain ⟨Y', ⟨iso1⟩, ⟨iso2⟩⟩ := h.1 (reidx e1inv e1 Y₁) (reidx e2inv e2 Y₂)
    refine ⟨reidx eQ eQinv Y', ⟨?_⟩, ⟨?_⟩⟩
    · refine SliceIso.trans (pbReidxIso i₁.hom i₁'.hom e1 e1inv eQ eQinv he11 he12 heQ1 heQ2 hc1 Y') ?_
      exact
        { toHom := ⟨iso1.toHom.hom, by
            have h1 := iso1.toHom.comm
            dsimp only [reidx] at h1 ⊢
            calc C.comp Y₁.hom iso1.toHom.hom
                = C.comp (C.comp e1 e1inv) (C.comp Y₁.hom iso1.toHom.hom) := by rw [he12, C.id_comp]
              _ = C.comp e1 (C.comp (C.comp e1inv Y₁.hom) iso1.toHom.hom) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp e1 (C.pbSnd Y'.hom i₁'.hom) := by rw [h1]⟩
          invHom := ⟨iso1.invHom.hom, by
            have h1 := iso1.invHom.comm
            dsimp only [reidx] at h1 ⊢
            rw [C.comp_assoc, h1, ← C.comp_assoc, he12, C.id_comp]⟩
          inv_to := by
            have hi : C.comp iso1.invHom.hom iso1.toHom.hom = C.id _ := congrArg SliceHom.hom iso1.inv_to
            exact SliceHom.ext hi
          to_inv := by
            have hi : C.comp iso1.toHom.hom iso1.invHom.hom = C.id _ := congrArg SliceHom.hom iso1.to_inv
            exact SliceHom.ext hi }
    · refine SliceIso.trans (pbReidxIso i₂.hom i₂'.hom e2 e2inv eQ eQinv he21 he22 heQ1 heQ2 hc2 Y') ?_
      exact
        { toHom := ⟨iso2.toHom.hom, by
            have h2 := iso2.toHom.comm
            dsimp only [reidx] at h2 ⊢
            calc C.comp Y₂.hom iso2.toHom.hom
                = C.comp (C.comp e2 e2inv) (C.comp Y₂.hom iso2.toHom.hom) := by rw [he22, C.id_comp]
              _ = C.comp e2 (C.comp (C.comp e2inv Y₂.hom) iso2.toHom.hom) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp e2 (C.pbSnd Y'.hom i₂'.hom) := by rw [h2]⟩
          invHom := ⟨iso2.invHom.hom, by
            have h2 := iso2.invHom.comm
            dsimp only [reidx] at h2 ⊢
            rw [C.comp_assoc, h2, ← C.comp_assoc, he22, C.id_comp]⟩
          inv_to := by
            have hi : C.comp iso2.invHom.hom iso2.toHom.hom = C.id _ := congrArg SliceHom.hom iso2.inv_to
            exact SliceHom.ext hi
          to_inv := by
            have hi : C.comp iso2.toHom.hom iso2.invHom.hom = C.id _ := congrArg SliceHom.hom iso2.to_inv
            exact SliceHom.ext hi }
  · intro Y Y' u₁ u₂
    let Yb := reidx eQinv eQ Y
    let Yb' := reidx eQinv eQ Y'
    -- Compare pbObj i₁' Yb with reidx e1inv e1 (pbObj i₁ Y)
    let iso1Y := pbReidxIso i₁'.hom i₁.hom e1inv e1 eQinv eQ he12 he11 heQ2 heQ1 hc1' Y
    let iso1Y' := pbReidxIso i₁'.hom i₁.hom e1inv e1 eQinv eQ he12 he11 heQ2 heQ1 hc1' Y'
    let iso2Y := pbReidxIso i₂'.hom i₂.hom e2inv e2 eQinv eQ he22 he21 heQ2 heQ1 hc2' Y
    let iso2Y' := pbReidxIso i₂'.hom i₂.hom e2inv e2 eQinv eQ he22 he21 heQ2 heQ1 hc2' Y'
    let u₁' : SliceHom (pbObj i₁'.hom Yb) (pbObj i₁'.hom Yb') :=
      SliceHom.comp iso1Y'.invHom
        (SliceHom.comp ⟨u₁.hom, by dsimp only [reidx]; rw [C.comp_assoc, u₁.comm]⟩ iso1Y.toHom)
    let u₂' : SliceHom (pbObj i₂'.hom Yb) (pbObj i₂'.hom Yb') :=
      SliceHom.comp iso2Y'.invHom
        (SliceHom.comp ⟨u₂.hom, by dsimp only [reidx]; rw [C.comp_assoc, u₂.comm]⟩ iso2Y.toHom)
    obtain ⟨ub, ⟨hub1, hub2⟩, hub_uniq⟩ := h.2 Yb Yb' u₁' u₂'
    have hcomm_u : C.comp Y'.hom ub.hom = Y.hom := by
      have hc := ub.comm
      dsimp only [Yb, Yb', reidx] at hc
      calc C.comp Y'.hom ub.hom
          = C.comp (C.id _) (C.comp Y'.hom ub.hom) := (C.id_comp _).symm
        _ = C.comp (C.comp eQ eQinv) (C.comp Y'.hom ub.hom) := by rw [heQ2]
        _ = C.comp eQ (C.comp (C.comp eQinv Y'.hom) ub.hom) := by rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp eQ (C.comp eQinv Y.hom) := by rw [hc]
        _ = C.comp (C.comp eQ eQinv) Y.hom := (C.comp_assoc _ _ _).symm
        _ = Y.hom := by rw [heQ2, C.id_comp]
    let u : SliceHom Y Y' := ⟨ub.hom, hcomm_u⟩
    -- Naturality: iso1Y' ∘ pbHom i₁' (reidx_map v) = reidx_map (pbHom i₁ v) ∘ iso1Y
    have hnat : ∀ (v : SliceHom Y Y') (vb : SliceHom Yb Yb'), v.hom = vb.hom →
        (pbHom i₁.hom v = u₁ ↔ pbHom i₁'.hom vb = u₁') ∧
        (pbHom i₂.hom v = u₂ ↔ pbHom i₂'.hom vb = u₂') := by
      intro v vb hv
      have hsq1 : SliceHom.comp iso1Y'.toHom (pbHom i₁'.hom vb) =
          SliceHom.comp (⟨(pbHom i₁.hom v).hom, by dsimp only [reidx]; rw [C.comp_assoc, (pbHom i₁.hom v).comm]⟩ :
            SliceHom (reidx e1inv e1 (pbObj i₁.hom Y)) (reidx e1inv e1 (pbObj i₁.hom Y'))) iso1Y.toHom := by
        apply SliceHom.ext
        dsimp only [SliceHom.comp, iso1Y, iso1Y', pbReidxIso, pbHom, Yb, Yb', reidx]
        refine (C.pbLift_uniq Y'.hom i₁.hom
          (C.comp v.hom (C.pbFst (C.comp eQinv Y.hom) i₁'.hom))
          (C.comp e1 (C.pbSnd (C.comp eQinv Y.hom) i₁'.hom))
          (by
            rw [← C.comp_assoc, v.comm]
            calc C.comp Y.hom (C.pbFst (C.comp eQinv Y.hom) i₁'.hom)
                = C.comp (C.comp eQ eQinv) (C.comp Y.hom (C.pbFst (C.comp eQinv Y.hom) i₁'.hom)) := by rw [heQ2, C.id_comp]
              _ = C.comp eQ (C.comp (C.comp eQinv Y.hom) (C.pbFst (C.comp eQinv Y.hom) i₁'.hom)) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp eQ (C.comp i₁'.hom (C.pbSnd (C.comp eQinv Y.hom) i₁'.hom)) := by rw [C.pbComm]
              _ = C.comp (C.comp eQ i₁'.hom) (C.pbSnd (C.comp eQinv Y.hom) i₁'.hom) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp i₁.hom e1) (C.pbSnd (C.comp eQinv Y.hom) i₁'.hom) := by rw [← hc1]
              _ = C.comp i₁.hom (C.comp e1 (C.pbSnd (C.comp eQinv Y.hom) i₁'.hom)) := C.comp_assoc _ _ _) _
          (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst, ← hv])
          (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd])).trans
          (C.pbLift_uniq Y'.hom i₁.hom _ _ _ _
            (by rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst])
            (by rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])).symm
      have hsq2 : SliceHom.comp iso2Y'.toHom (pbHom i₂'.hom vb) =
          SliceHom.comp (⟨(pbHom i₂.hom v).hom, by dsimp only [reidx]; rw [C.comp_assoc, (pbHom i₂.hom v).comm]⟩ :
            SliceHom (reidx e2inv e2 (pbObj i₂.hom Y)) (reidx e2inv e2 (pbObj i₂.hom Y'))) iso2Y.toHom := by
        apply SliceHom.ext
        dsimp only [SliceHom.comp, iso2Y, iso2Y', pbReidxIso, pbHom, Yb, Yb', reidx]
        refine (C.pbLift_uniq Y'.hom i₂.hom
          (C.comp v.hom (C.pbFst (C.comp eQinv Y.hom) i₂'.hom))
          (C.comp e2 (C.pbSnd (C.comp eQinv Y.hom) i₂'.hom))
          (by
            rw [← C.comp_assoc, v.comm]
            calc C.comp Y.hom (C.pbFst (C.comp eQinv Y.hom) i₂'.hom)
                = C.comp (C.comp eQ eQinv) (C.comp Y.hom (C.pbFst (C.comp eQinv Y.hom) i₂'.hom)) := by rw [heQ2, C.id_comp]
              _ = C.comp eQ (C.comp (C.comp eQinv Y.hom) (C.pbFst (C.comp eQinv Y.hom) i₂'.hom)) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp eQ (C.comp i₂'.hom (C.pbSnd (C.comp eQinv Y.hom) i₂'.hom)) := by rw [C.pbComm]
              _ = C.comp (C.comp eQ i₂'.hom) (C.pbSnd (C.comp eQinv Y.hom) i₂'.hom) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp i₂.hom e2) (C.pbSnd (C.comp eQinv Y.hom) i₂'.hom) := by rw [← hc2]
              _ = C.comp i₂.hom (C.comp e2 (C.pbSnd (C.comp eQinv Y.hom) i₂'.hom)) := C.comp_assoc _ _ _) _
          (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst, ← hv])
          (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd])).trans
          (C.pbLift_uniq Y'.hom i₂.hom _ _ _ _
            (by rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst])
            (by rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])).symm
      constructor
      · constructor
        · intro h1
          calc pbHom i₁'.hom vb
              = SliceHom.comp (SliceHom.id _) (pbHom i₁'.hom vb) := (SliceHom.id_comp _).symm
            _ = SliceHom.comp (SliceHom.comp iso1Y'.invHom iso1Y'.toHom) (pbHom i₁'.hom vb) := by rw [iso1Y'.inv_to]
            _ = SliceHom.comp iso1Y'.invHom (SliceHom.comp iso1Y'.toHom (pbHom i₁'.hom vb)) := SliceHom.comp_assoc _ _ _
            _ = SliceHom.comp iso1Y'.invHom (SliceHom.comp ⟨(pbHom i₁.hom v).hom, _⟩ iso1Y.toHom) := by rw [hsq1]
            _ = u₁' := by simp only [u₁', h1]
        · intro h1
          have h1' : SliceHom.comp (⟨(pbHom i₁.hom v).hom, by dsimp only [reidx]; rw [C.comp_assoc, (pbHom i₁.hom v).comm]⟩ :
              SliceHom (reidx e1inv e1 (pbObj i₁.hom Y)) (reidx e1inv e1 (pbObj i₁.hom Y'))) iso1Y.toHom =
              SliceHom.comp (⟨u₁.hom, by dsimp only [reidx]; rw [C.comp_assoc, u₁.comm]⟩ :
              SliceHom (reidx e1inv e1 (pbObj i₁.hom Y)) (reidx e1inv e1 (pbObj i₁.hom Y'))) iso1Y.toHom := by
            calc _ = SliceHom.comp iso1Y'.toHom (pbHom i₁'.hom vb) := hsq1.symm
              _ = SliceHom.comp iso1Y'.toHom u₁' := by rw [h1]
              _ = SliceHom.comp (SliceHom.comp iso1Y'.toHom iso1Y'.invHom) _ := (SliceHom.comp_assoc _ _ _).symm
              _ = _ := by rw [iso1Y'.to_inv, SliceHom.id_comp]
          have h1'' := congrArg (fun f => SliceHom.comp f iso1Y.invHom) h1'
          rw [SliceHom.comp_assoc, SliceHom.comp_assoc, iso1Y.to_inv, SliceHom.comp_id, SliceHom.comp_id] at h1''
          have h1''' := congrArg SliceHom.hom h1''
          exact SliceHom.ext h1'''
      · constructor
        · intro h2
          calc pbHom i₂'.hom vb
              = SliceHom.comp (SliceHom.id _) (pbHom i₂'.hom vb) := (SliceHom.id_comp _).symm
            _ = SliceHom.comp (SliceHom.comp iso2Y'.invHom iso2Y'.toHom) (pbHom i₂'.hom vb) := by rw [iso2Y'.inv_to]
            _ = SliceHom.comp iso2Y'.invHom (SliceHom.comp iso2Y'.toHom (pbHom i₂'.hom vb)) := SliceHom.comp_assoc _ _ _
            _ = SliceHom.comp iso2Y'.invHom (SliceHom.comp ⟨(pbHom i₂.hom v).hom, _⟩ iso2Y.toHom) := by rw [hsq2]
            _ = u₂' := by simp only [u₂', h2]
        · intro h2
          have h2' : SliceHom.comp (⟨(pbHom i₂.hom v).hom, by dsimp only [reidx]; rw [C.comp_assoc, (pbHom i₂.hom v).comm]⟩ :
              SliceHom (reidx e2inv e2 (pbObj i₂.hom Y)) (reidx e2inv e2 (pbObj i₂.hom Y'))) iso2Y.toHom =
              SliceHom.comp (⟨u₂.hom, by dsimp only [reidx]; rw [C.comp_assoc, u₂.comm]⟩ :
              SliceHom (reidx e2inv e2 (pbObj i₂.hom Y)) (reidx e2inv e2 (pbObj i₂.hom Y'))) iso2Y.toHom := by
            calc _ = SliceHom.comp iso2Y'.toHom (pbHom i₂'.hom vb) := hsq2.symm
              _ = SliceHom.comp iso2Y'.toHom u₂' := by rw [h2]
              _ = SliceHom.comp (SliceHom.comp iso2Y'.toHom iso2Y'.invHom) _ := (SliceHom.comp_assoc _ _ _).symm
              _ = _ := by rw [iso2Y'.to_inv, SliceHom.id_comp]
          have h2'' := congrArg (fun f => SliceHom.comp f iso2Y.invHom) h2'
          rw [SliceHom.comp_assoc, SliceHom.comp_assoc, iso2Y.to_inv, SliceHom.comp_id, SliceHom.comp_id] at h2''
          have h2''' := congrArg SliceHom.hom h2''
          exact SliceHom.ext h2'''
    refine ⟨u, ⟨(hnat u ub rfl).1.mpr hub1, (hnat u ub rfl).2.mpr hub2⟩, ?_⟩
    intro u' hu1 hu2
    let ub' : SliceHom Yb Yb' := ⟨u'.hom, by dsimp only [Yb, Yb', reidx]; rw [C.comp_assoc, u'.comm]⟩
    have heq := hub_uniq ub' ((hnat u' ub' rfl).1.mp hu1) ((hnat u' ub' rfl).2.mp hu2)
    have heq' : ub'.hom = ub.hom := congrArg SliceHom.hom heq
    exact SliceHom.ext heq'

/-- Part (2a): `IsIntVKBinCoprod` implies `IsExtVKBinCoprod` and is stable under base change. -/
theorem part2_binCoprod (C : PullbackCat) (c : C.Obj) (X₁ X₂ Q : SliceObj C c)
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) (h : IsIntVKBinCoprod i₁ i₂) :
    IsExtVKBinCoprod i₁ i₂ ∧
    ∀ (e : SliceObj C c), IsIntVKBinCoprod (pbHom e.hom i₁) (pbHom e.hom i₂) := by
  constructor
  · have hid := h ⟨c, C.id c⟩
    exact extVKBinCoprod_of_iso
      (pbIdIso Q).toHom.hom (pbIdIso Q).invHom.hom
      (congrArg SliceHom.hom (pbIdIso Q).inv_to) (congrArg SliceHom.hom (pbIdIso Q).to_inv)
      (pbIdIso X₁).toHom.hom (pbIdIso X₁).invHom.hom
      (congrArg SliceHom.hom (pbIdIso X₁).inv_to) (congrArg SliceHom.hom (pbIdIso X₁).to_inv)
      (pbIdIso X₂).toHom.hom (pbIdIso X₂).invHom.hom
      (congrArg SliceHom.hom (pbIdIso X₂).inv_to) (congrArg SliceHom.hom (pbIdIso X₂).to_inv)
      (by dsimp only [pbIdIso, pbHom]; rw [C.pbLift_fst])
      (by dsimp only [pbIdIso, pbHom]; rw [C.pbLift_fst])
      hid
  · intro e e'
    have hcomp := h ⟨e'.dom, C.comp e.hom e'.hom⟩
    exact extVKBinCoprod_of_iso
      (pbCompIso e.hom e'.hom Q).invHom.hom (pbCompIso e.hom e'.hom Q).toHom.hom
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom Q).to_inv)
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom Q).inv_to)
      (pbCompIso e.hom e'.hom X₁).invHom.hom (pbCompIso e.hom e'.hom X₁).toHom.hom
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom X₁).to_inv)
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom X₁).inv_to)
      (pbCompIso e.hom e'.hom X₂).invHom.hom (pbCompIso e.hom e'.hom X₂).toHom.hom
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom X₂).to_inv)
      (congrArg SliceHom.hom (pbCompIso e.hom e'.hom X₂).inv_to)
      (by
        dsimp only [pbCompIso, pbHom]
        refine (C.pbLift_uniq (C.pbSnd Q.hom e.hom) e'.hom
          (C.pbLift Q.hom e.hom
            (C.comp i₁.hom (C.pbFst X₁.hom (C.comp e.hom e'.hom)))
            (C.comp e'.hom (C.pbSnd X₁.hom (C.comp e.hom e'.hom)))
            (by rw [← C.comp_assoc, i₁.comm, C.pbComm, C.comp_assoc]))
          (C.pbSnd X₁.hom (C.comp e.hom e'.hom))
          (by rw [C.pbLift_snd]) _ ?_ ?_).trans
          (C.pbLift_uniq (C.pbSnd Q.hom e.hom) e'.hom _ _ _ _ ?_ ?_).symm
        · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
          apply C.pbLift_uniq
          · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
          · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_fst]
          apply C.pbLift_uniq
          · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
          · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])
      (by
        dsimp only [pbCompIso, pbHom]
        refine (C.pbLift_uniq (C.pbSnd Q.hom e.hom) e'.hom
          (C.pbLift Q.hom e.hom
            (C.comp i₂.hom (C.pbFst X₂.hom (C.comp e.hom e'.hom)))
            (C.comp e'.hom (C.pbSnd X₂.hom (C.comp e.hom e'.hom)))
            (by rw [← C.comp_assoc, i₂.comm, C.pbComm, C.comp_assoc]))
          (C.pbSnd X₂.hom (C.comp e.hom e'.hom))
          (by rw [C.pbLift_snd]) _ ?_ ?_).trans
          (C.pbLift_uniq (C.pbSnd Q.hom e.hom) e'.hom _ _ _ _ ?_ ?_).symm
        · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
          apply C.pbLift_uniq
          · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
          · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_fst]
          apply C.pbLift_uniq
          · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
          · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
        · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])
      hcomp

/-- Pullback of a reindexed slice object along a commuting square of isomorphisms. -/
def pbReidxIso {a b a' b' : C.Obj}
    (j : C.Hom a b) (j' : C.Hom a' b')
    (fa : C.Hom a' a) (fainv : C.Hom a a')
    (fb : C.Hom b' b) (fbinv : C.Hom b b')
    (hfa1 : C.comp fainv fa = C.id a') (hfa2 : C.comp fa fainv = C.id a)
    (hfb1 : C.comp fbinv fb = C.id b') (_hfb2 : C.comp fb fbinv = C.id b)
    (hcomm : C.comp j fa = C.comp fb j')
    (Y : SliceObj C b') :
    SliceIso (pbObj j ⟨Y.dom, C.comp fb Y.hom⟩) ⟨(pbObj j' Y).dom, C.comp fa (pbObj j' Y).hom⟩ :=
  have hcomm' : C.comp j' fainv = C.comp fbinv j := by
    calc C.comp j' fainv
        = C.comp (C.id _) (C.comp j' fainv) := (C.id_comp _).symm
      _ = C.comp (C.comp fbinv fb) (C.comp j' fainv) := by rw [hfb1]
      _ = C.comp fbinv (C.comp (C.comp fb j') fainv) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp fbinv (C.comp (C.comp j fa) fainv) := by rw [← hcomm]
      _ = C.comp fbinv (C.comp j (C.comp fa fainv)) := by rw [C.comp_assoc]
      _ = C.comp fbinv j := by rw [hfa2, C.comp_id]
  { toHom :=
      ⟨C.pbLift Y.hom j'
        (C.pbFst (C.comp fb Y.hom) j)
        (C.comp fainv (C.pbSnd (C.comp fb Y.hom) j))
        (by
          calc C.comp Y.hom (C.pbFst (C.comp fb Y.hom) j)
              = C.comp (C.comp fbinv fb) (C.comp Y.hom (C.pbFst (C.comp fb Y.hom) j)) := by rw [hfb1, C.id_comp]
            _ = C.comp fbinv (C.comp (C.comp fb Y.hom) (C.pbFst (C.comp fb Y.hom) j)) := by rw [C.comp_assoc, C.comp_assoc]
            _ = C.comp fbinv (C.comp j (C.pbSnd (C.comp fb Y.hom) j)) := by rw [C.pbComm]
            _ = C.comp (C.comp fbinv j) (C.pbSnd (C.comp fb Y.hom) j) := (C.comp_assoc _ _ _).symm
            _ = C.comp (C.comp j' fainv) (C.pbSnd (C.comp fb Y.hom) j) := by rw [hcomm']
            _ = C.comp j' (C.comp fainv (C.pbSnd (C.comp fb Y.hom) j)) := C.comp_assoc _ _ _),
       by rw [C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa2, C.id_comp]⟩
    invHom :=
      ⟨C.pbLift (C.comp fb Y.hom) j
        (C.pbFst Y.hom j')
        (C.comp fa (C.pbSnd Y.hom j'))
        (by rw [C.comp_assoc, C.pbComm, ← C.comp_assoc, ← hcomm, C.comp_assoc]),
       C.pbLift_snd _ _ _ _ _⟩
    inv_to := by
      apply SliceHom.ext
      dsimp only [SliceHom.comp, SliceHom.id]
      refine (C.pbLift_uniq (C.comp fb Y.hom) j
        (C.pbFst (C.comp fb Y.hom) j) (C.pbSnd (C.comp fb Y.hom) j) (C.pbComm _ _) _
        (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst])
        (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa2, C.id_comp])).trans
        (C.pbLift_uniq (C.comp fb Y.hom) j _ _ _ _ (C.comp_id _) (C.comp_id _)).symm
    to_inv := by
      apply SliceHom.ext
      dsimp only [SliceHom.comp, SliceHom.id]
      refine (C.pbLift_uniq Y.hom j'
        (C.pbFst Y.hom j') (C.pbSnd Y.hom j') (C.pbComm _ _) _
        (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst])
        (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hfa1, C.id_comp])).trans
        (C.pbLift_uniq Y.hom j' _ _ _ _ (C.comp_id _) (C.comp_id _)).symm }

/-- Part (2b): `IsIntVKGroupoidQuot` implies `IsExtVKGroupoidQuot`. -/
theorem part2_groupoidQuot (C : PullbackCat) (c : C.Obj) (G : InternalGroupoid C c)
    (Q : SliceObj C c) (q : SliceHom G.G0 Q)
    (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt)
    (h : IsIntVKGroupoidQuot G q hcoeq) :
    IsExtVKGroupoidQuot G q hcoeq := by
  let ec : SliceObj C c := ⟨c, C.id c⟩
  have hid := h ec
  let G' := pbGroupoid G ec
  let q' : SliceHom G'.G0 (pbObj ec.hom Q) := pbHom ec.hom q
  let eQ : SliceIso (pbObj ec.hom Q) Q := pbIdIso Q
  let e0 : SliceIso G'.G0 G.G0 := pbIdIso G.G0
  let e1 : SliceIso G'.G1 G.G1 := pbIdIso G.G1
  have heQ1 : C.comp eQ.invHom.hom eQ.toHom.hom = C.id _ := congrArg SliceHom.hom eQ.inv_to
  have heQ2 : C.comp eQ.toHom.hom eQ.invHom.hom = C.id _ := congrArg SliceHom.hom eQ.to_inv
  have he01 : C.comp e0.invHom.hom e0.toHom.hom = C.id _ := congrArg SliceHom.hom e0.inv_to
  have he02 : C.comp e0.toHom.hom e0.invHom.hom = C.id _ := congrArg SliceHom.hom e0.to_inv
  have he11 : C.comp e1.invHom.hom e1.toHom.hom = C.id _ := congrArg SliceHom.hom e1.inv_to
  have he12 : C.comp e1.toHom.hom e1.invHom.hom = C.id _ := congrArg SliceHom.hom e1.to_inv
  have hcq : C.comp q.hom e0.toHom.hom = C.comp eQ.toHom.hom q'.hom := by
    dsimp only [e0, eQ, q', pbIdIso, pbHom, G', pbGroupoid, ec]; exact (C.pbLift_fst _ _ _ _ _).symm
  have hcs : C.comp G.src.hom e1.toHom.hom = C.comp e0.toHom.hom G'.src.hom := by
    dsimp only [e0, e1, G', pbGroupoid, pbIdIso, pbHom]; rw [C.pbLift_fst]
  have hct : C.comp G.tgt.hom e1.toHom.hom = C.comp e0.toHom.hom G'.tgt.hom := by
    dsimp only [e0, e1, G', pbGroupoid, pbIdIso, pbHom]; rw [C.pbLift_fst]
  have hcr : C.comp G.refl.hom e0.toHom.hom = C.comp e1.toHom.hom G'.refl.hom := by
    dsimp only [e0, e1, G', pbGroupoid, pbIdIso, pbHom]; rw [C.pbLift_fst]
  have hcs' : C.comp G'.src.hom e1.invHom.hom = C.comp e0.invHom.hom G.src.hom := by
    calc C.comp G'.src.hom e1.invHom.hom
        = C.comp (C.comp e0.invHom.hom e0.toHom.hom) (C.comp G'.src.hom e1.invHom.hom) := by rw [he01, C.id_comp]
      _ = C.comp e0.invHom.hom (C.comp (C.comp e0.toHom.hom G'.src.hom) e1.invHom.hom) := by rw [C.comp_assoc, ← C.comp_assoc e0.toHom.hom]
      _ = C.comp e0.invHom.hom (C.comp (C.comp G.src.hom e1.toHom.hom) e1.invHom.hom) := by rw [← hcs]
      _ = C.comp e0.invHom.hom G.src.hom := by rw [C.comp_assoc, he12, C.comp_id]
  have hct' : C.comp G'.tgt.hom e1.invHom.hom = C.comp e0.invHom.hom G.tgt.hom := by
    calc C.comp G'.tgt.hom e1.invHom.hom
        = C.comp (C.comp e0.invHom.hom e0.toHom.hom) (C.comp G'.tgt.hom e1.invHom.hom) := by rw [he01, C.id_comp]
      _ = C.comp e0.invHom.hom (C.comp (C.comp e0.toHom.hom G'.tgt.hom) e1.invHom.hom) := by rw [C.comp_assoc, ← C.comp_assoc e0.toHom.hom]
      _ = C.comp e0.invHom.hom (C.comp (C.comp G.tgt.hom e1.toHom.hom) e1.invHom.hom) := by rw [← hct]
      _ = C.comp e0.invHom.hom G.tgt.hom := by rw [C.comp_assoc, he12, C.comp_id]
  have hcq' : C.comp q'.hom e0.invHom.hom = C.comp eQ.invHom.hom q.hom := by
    calc C.comp q'.hom e0.invHom.hom
        = C.comp (C.comp eQ.invHom.hom eQ.toHom.hom) (C.comp q'.hom e0.invHom.hom) := by rw [heQ1, C.id_comp]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp eQ.toHom.hom q'.hom) e0.invHom.hom) := by rw [C.comp_assoc, ← C.comp_assoc eQ.toHom.hom]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp q.hom e0.toHom.hom) e0.invHom.hom) := by rw [← hcq]
      _ = C.comp eQ.invHom.hom q.hom := by rw [C.comp_assoc, he02, C.comp_id]
  have hcoeq' : SliceHom.comp q' G'.src = SliceHom.comp q' G'.tgt := by
    apply SliceHom.ext; dsimp only [SliceHom.comp]
    have hq : C.comp q.hom G.src.hom = C.comp q.hom G.tgt.hom := congrArg SliceHom.hom hcoeq
    calc C.comp q'.hom G'.src.hom
        = C.comp (C.comp eQ.invHom.hom eQ.toHom.hom) (C.comp q'.hom G'.src.hom) := by rw [heQ1, C.id_comp]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp eQ.toHom.hom q'.hom) G'.src.hom) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp q.hom e0.toHom.hom) G'.src.hom) := by rw [← hcq]
      _ = C.comp eQ.invHom.hom (C.comp q.hom (C.comp G.src.hom e1.toHom.hom)) := by rw [C.comp_assoc, ← hcs]
      _ = C.comp eQ.invHom.hom (C.comp q.hom (C.comp G.tgt.hom e1.toHom.hom)) := by rw [← C.comp_assoc q.hom, hq, C.comp_assoc]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp q.hom e0.toHom.hom) G'.tgt.hom) := by rw [hct, C.comp_assoc]
      _ = C.comp eQ.invHom.hom (C.comp (C.comp eQ.toHom.hom q'.hom) G'.tgt.hom) := by rw [hcq]
      _ = C.comp (C.comp eQ.invHom.hom eQ.toHom.hom) (C.comp q'.hom G'.tgt.hom) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp q'.hom G'.tgt.hom := by rw [heQ1, C.id_comp]
  constructor
  · intro D
    -- Transport D : DescObj G to D' : DescObj G'
    let obj' : SliceObj C G'.G0.dom := ⟨D.obj.dom, C.comp e0.invHom.hom D.obj.hom⟩
    let isoS := pbReidxIso G'.src.hom G.src.hom e1.invHom.hom e1.toHom.hom
      e0.invHom.hom e0.toHom.hom he12 he11 he02 he01 hcs' D.obj
    let isoT := pbReidxIso G'.tgt.hom G.tgt.hom e1.invHom.hom e1.toHom.hom
      e0.invHom.hom e0.toHom.hom he12 he11 he02 he01 hct' D.obj
    let thTo : SliceHom (pbObj G'.src.hom obj') (pbObj G'.tgt.hom obj') :=
      SliceHom.comp isoT.invHom
        (SliceHom.comp ⟨D.theta.toHom.hom, by dsimp only; rw [C.comp_assoc, D.theta.toHom.comm]⟩ isoS.toHom)
    let thInv : SliceHom (pbObj G'.tgt.hom obj') (pbObj G'.src.hom obj') :=
      SliceHom.comp isoS.invHom
        (SliceHom.comp ⟨D.theta.invHom.hom, by dsimp only; rw [C.comp_assoc, D.theta.invHom.comm]⟩ isoT.toHom)
    have hth_inv_to : SliceHom.comp thInv thTo = SliceHom.id _ := by
      apply SliceHom.ext
      dsimp only [thInv, thTo, SliceHom.comp, SliceHom.id]
      have hT : C.comp isoT.toHom.hom isoT.invHom.hom = C.id _ := congrArg SliceHom.hom isoT.to_inv
      have hD : C.comp D.theta.invHom.hom D.theta.toHom.hom = C.id _ := congrArg SliceHom.hom D.theta.inv_to
      have hS : C.comp isoS.invHom.hom isoS.toHom.hom = C.id _ := congrArg SliceHom.hom isoS.inv_to
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc isoT.toHom.hom, hT, C.id_comp,
        ← C.comp_assoc D.theta.invHom.hom, hD, C.id_comp, hS]
    have hth_to_inv : SliceHom.comp thTo thInv = SliceHom.id _ := by
      apply SliceHom.ext
      dsimp only [thInv, thTo, SliceHom.comp, SliceHom.id]
      have hS : C.comp isoS.toHom.hom isoS.invHom.hom = C.id _ := congrArg SliceHom.hom isoS.to_inv
      have hD : C.comp D.theta.toHom.hom D.theta.invHom.hom = C.id _ := congrArg SliceHom.hom D.theta.to_inv
      have hT : C.comp isoT.invHom.hom isoT.toHom.hom = C.id _ := congrArg SliceHom.hom isoT.inv_to
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc isoS.toHom.hom, hS, C.id_comp,
        ← C.comp_assoc D.theta.toHom.hom, hD, C.id_comp, hT]
    have hact : ∀ {W : C.Obj} (y : C.Hom W D.obj.dom) (g' : C.Hom W G'.G1.dom)
        (hyg' : C.comp obj'.hom y = C.comp G'.src.hom g'),
        C.comp (C.pbFst obj'.hom G'.tgt.hom)
          (C.comp thTo.hom (C.pbLift obj'.hom G'.src.hom y g' hyg')) =
          C.comp (C.pbFst D.obj.hom G.tgt.hom)
            (C.comp D.theta.toHom.hom
              (C.pbLift D.obj.hom G.src.hom y (C.comp e1.toHom.hom g')
                (by
                  calc C.comp D.obj.hom y
                      = C.comp (C.comp e0.toHom.hom e0.invHom.hom) (C.comp D.obj.hom y) := by rw [he02, C.id_comp]
                    _ = C.comp e0.toHom.hom (C.comp obj'.hom y) := by dsimp only [obj']; rw [C.comp_assoc, ← C.comp_assoc e0.invHom.hom]
                    _ = C.comp e0.toHom.hom (C.comp G'.src.hom g') := by rw [hyg']
                    _ = C.comp (C.comp e0.toHom.hom G'.src.hom) g' := (C.comp_assoc _ _ _).symm
                    _ = C.comp (C.comp G.src.hom e1.toHom.hom) g' := by rw [hcs]
                    _ = C.comp G.src.hom (C.comp e1.toHom.hom g') := C.comp_assoc _ _ _))) := by
      intro W y g' hyg'
      dsimp only [thTo, isoT, isoS, pbReidxIso, SliceHom.comp, obj']
      rw [C.comp_assoc, ← C.comp_assoc (C.pbFst (C.comp e0.invHom.hom D.obj.hom) G'.tgt.hom), C.pbLift_fst, C.comp_assoc]
      congr 1; congr 1
      apply C.pbLift_uniq
      · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
      · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
    let D' : DescObj G' :=
      { obj := obj'
        theta := ⟨thTo, thInv, hth_inv_to, hth_to_inv⟩
        unit_cond := by
          have h0 := hact (C.id obj'.dom) (C.comp G'.refl.hom obj'.hom)
            (by
              have hs : C.comp G'.src.hom G'.refl.hom = C.id G'.G0.dom := congrArg SliceHom.hom G'.src_refl
              rw [C.comp_id, ← C.comp_assoc, hs, C.id_comp])
          have hr : C.comp e1.toHom.hom (C.comp G'.refl.hom obj'.hom) = C.comp G.refl.hom D.obj.hom := by
            calc C.comp e1.toHom.hom (C.comp G'.refl.hom (C.comp e0.invHom.hom D.obj.hom))
                = C.comp (C.comp e1.toHom.hom G'.refl.hom) (C.comp e0.invHom.hom D.obj.hom) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp G.refl.hom e0.toHom.hom) (C.comp e0.invHom.hom D.obj.hom) := by rw [hcr]
              _ = C.comp G.refl.hom (C.comp (C.comp e0.toHom.hom e0.invHom.hom) D.obj.hom) := by rw [C.comp_assoc, ← C.comp_assoc e0.toHom.hom]
              _ = C.comp G.refl.hom D.obj.hom := by rw [he02, C.id_comp]
          have hlift : C.pbLift D.obj.hom G.src.hom (C.id obj'.dom) (C.comp e1.toHom.hom (C.comp G'.refl.hom obj'.hom))
                (by
                  have hs : C.comp G.src.hom G.refl.hom = C.id G.G0.dom := congrArg SliceHom.hom G.src_refl
                  rw [hr, C.comp_id, ← C.comp_assoc, hs, C.id_comp]) =
              C.pbLift D.obj.hom G.src.hom (C.id D.obj.dom) (C.comp G.refl.hom D.obj.hom)
                (by
                  have hs : C.comp G.src.hom G.refl.hom = C.id G.G0.dom := congrArg SliceHom.hom G.src_refl
                  rw [C.comp_id, ← C.comp_assoc, hs, C.id_comp]) := by
            apply C.pbLift_uniq
            · exact C.pbLift_fst _ _ _ _ _
            · exact (C.pbLift_snd _ _ _ _ _).trans hr
          exact h0.trans ((congrArg (fun k => C.comp (C.pbFst D.obj.hom G.tgt.hom) (C.comp D.theta.toHom.hom k)) hlift).trans D.unit_cond)
        cocycle_cond := by
          intro W a b hba y hya
          dsimp only
          have hba' : C.comp G.tgt.hom (C.comp e1.toHom.hom a) = C.comp G.src.hom (C.comp e1.toHom.hom b) := by
            rw [← C.comp_assoc, hct, C.comp_assoc, hba, ← C.comp_assoc, ← hcs, C.comp_assoc]
          have hya' : C.comp D.obj.hom y = C.comp G.src.hom (C.comp e1.toHom.hom a) := by
            calc C.comp D.obj.hom y
                = C.comp (C.comp e0.toHom.hom e0.invHom.hom) (C.comp D.obj.hom y) := by rw [he02, C.id_comp]
              _ = C.comp e0.toHom.hom (C.comp obj'.hom y) := by dsimp only [obj']; rw [C.comp_assoc, ← C.comp_assoc e0.invHom.hom]
              _ = C.comp e0.toHom.hom (C.comp G'.src.hom a) := by rw [hya]
              _ = C.comp (C.comp e0.toHom.hom G'.src.hom) a := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp G.src.hom e1.toHom.hom) a := by rw [hcs]
              _ = C.comp G.src.hom (C.comp e1.toHom.hom a) := C.comp_assoc _ _ _
          have ha1 := hact y a hya
          have hb1 := hact (C.comp (C.pbFst obj'.hom G'.tgt.hom) (C.comp thTo.hom (C.pbLift obj'.hom G'.src.hom y a hya))) b
            (by rw [← C.comp_assoc, C.pbComm, C.comp_assoc, ← C.comp_assoc (C.pbSnd obj'.hom G'.tgt.hom), thTo.comm, C.pbLift_snd, hba])
          have hab1 := hact y (C.comp G'.trans (C.pbLift G'.tgt.hom G'.src.hom a b hba))
            (by rw [← C.comp_assoc G'.src.hom, G'.src_trans, C.comp_assoc G'.src.hom, C.pbLift_fst, hya])
          have htr : C.comp e1.toHom.hom (C.comp G'.trans (C.pbLift G'.tgt.hom G'.src.hom a b hba)) =
              C.comp G.trans (C.pbLift G.tgt.hom G.src.hom (C.comp e1.toHom.hom a) (C.comp e1.toHom.hom b) hba') := by
            have he1t : C.comp e1.toHom.hom G'.trans =
                C.comp G.trans (C.pbLift G.tgt.hom G.src.hom
                  (C.comp e1.toHom.hom (C.pbFst G'.tgt.hom G'.src.hom))
                  (C.comp e1.toHom.hom (C.pbSnd G'.tgt.hom G'.src.hom))
                  (by rw [← C.comp_assoc, hct, C.comp_assoc, C.pbComm, ← C.comp_assoc, ← hcs, C.comp_assoc])) :=
              C.pbLift_fst _ _ _ _ _
            rw [← C.comp_assoc, he1t, C.comp_assoc]
            congr 1
            apply C.pbLift_uniq
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd]
          have hcc := D.cocycle_cond (C.comp e1.toHom.hom a) (C.comp e1.toHom.hom b) hba' y hya'
          dsimp only at hcc
          refine hb1.trans ((congrArg (fun k => C.comp (C.pbFst D.obj.hom G.tgt.hom) (C.comp D.theta.toHom.hom k)) ?_).trans
            (hcc.trans ((congrArg (fun k => C.comp (C.pbFst D.obj.hom G.tgt.hom) (C.comp D.theta.toHom.hom k)) ?_).symm.trans hab1.symm)))
          · apply C.pbLift_uniq
            · exact (C.pbLift_fst _ _ _ _ _).trans ha1
            · exact C.pbLift_snd _ _ _ _ _
          · apply C.pbLift_uniq
            · exact C.pbLift_fst _ _ _ _ _
            · exact (C.pbLift_snd _ _ _ _ _).trans htr }
    obtain ⟨Z', ⟨iso'⟩⟩ := hid.1 D'
    let Z : SliceObj C Q.dom := ⟨Z'.dom, C.comp eQ.toHom.hom Z'.hom⟩
    let isoQ := pbReidxIso q.hom q'.hom e0.toHom.hom e0.invHom.hom
      eQ.toHom.hom eQ.invHom.hom he01 he02 heQ1 heQ2 hcq Z'
    -- Build DescIso (descPullbackObj G q hcoeq Z) D
    have hto_comm : C.comp D.obj.hom (C.comp iso'.toHom.hom.hom isoQ.toHom.hom) = (pbObj q.hom Z).hom := by
      have h1 : C.comp (C.comp e0.invHom.hom D.obj.hom) iso'.toHom.hom.hom = C.pbSnd Z'.hom q'.hom :=
        iso'.toHom.hom.comm
      have h2 : C.comp e0.toHom.hom (C.comp (C.pbSnd Z'.hom q'.hom) isoQ.toHom.hom) = C.pbSnd Z.hom q.hom := by
        rw [← C.comp_assoc]; exact isoQ.toHom.comm
      calc C.comp D.obj.hom (C.comp iso'.toHom.hom.hom isoQ.toHom.hom)
          = C.comp (C.comp e0.toHom.hom e0.invHom.hom) (C.comp D.obj.hom (C.comp iso'.toHom.hom.hom isoQ.toHom.hom)) := by rw [he02, C.id_comp]
        _ = C.comp e0.toHom.hom (C.comp e0.invHom.hom (C.comp D.obj.hom (C.comp iso'.toHom.hom.hom isoQ.toHom.hom))) := C.comp_assoc _ _ _
        _ = C.comp e0.toHom.hom (C.comp (C.comp e0.invHom.hom D.obj.hom) (C.comp iso'.toHom.hom.hom isoQ.toHom.hom)) := by rw [← C.comp_assoc e0.invHom.hom]
        _ = C.comp e0.toHom.hom (C.comp (C.comp (C.comp e0.invHom.hom D.obj.hom) iso'.toHom.hom.hom) isoQ.toHom.hom) := congrArg (C.comp e0.toHom.hom) (C.comp_assoc _ _ _).symm
        _ = C.comp e0.toHom.hom (C.comp (C.pbSnd Z'.hom q'.hom) isoQ.toHom.hom) := congrArg (fun k => C.comp e0.toHom.hom (C.comp k isoQ.toHom.hom)) h1
        _ = C.pbSnd Z.hom q.hom := h2
    have hinv_comm : C.comp (pbObj q.hom Z).hom (C.comp isoQ.invHom.hom iso'.invHom.hom.hom) = D.obj.hom := by
      have h1 : C.comp (C.pbSnd Z'.hom q'.hom) iso'.invHom.hom.hom = C.comp e0.invHom.hom D.obj.hom :=
        iso'.invHom.hom.comm
      have h2 : C.comp (C.pbSnd Z.hom q.hom) isoQ.invHom.hom = C.comp e0.toHom.hom (C.pbSnd Z'.hom q'.hom) :=
        isoQ.invHom.comm
      calc C.comp (C.pbSnd Z.hom q.hom) (C.comp isoQ.invHom.hom iso'.invHom.hom.hom)
          = C.comp (C.comp (C.pbSnd Z.hom q.hom) isoQ.invHom.hom) iso'.invHom.hom.hom := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.comp e0.toHom.hom (C.pbSnd Z'.hom q'.hom)) iso'.invHom.hom.hom := by rw [h2]
        _ = C.comp e0.toHom.hom (C.comp (C.pbSnd Z'.hom q'.hom) iso'.invHom.hom.hom) := C.comp_assoc _ _ _
        _ = C.comp e0.toHom.hom (C.comp e0.invHom.hom D.obj.hom) := by rw [h1]
        _ = C.comp (C.comp e0.toHom.hom e0.invHom.hom) D.obj.hom := (C.comp_assoc _ _ _).symm
        _ = D.obj.hom := by rw [he02, C.id_comp]
    let toF : SliceHom (pbObj q.hom Z) D.obj := ⟨C.comp iso'.toHom.hom.hom isoQ.toHom.hom, hto_comm⟩
    let invF : SliceHom D.obj (pbObj q.hom Z) := ⟨C.comp isoQ.invHom.hom iso'.invHom.hom.hom, hinv_comm⟩
    have hinv_to : SliceHom.comp invF toF = SliceHom.id _ := by
      apply SliceHom.ext
      dsimp only [invF, toF, SliceHom.comp, SliceHom.id]
      have h1 : C.comp iso'.invHom.hom.hom iso'.toHom.hom.hom = C.id _ := congrArg SliceHom.hom iso'.inv_to
      have h2 : C.comp isoQ.invHom.hom isoQ.toHom.hom = C.id _ := congrArg SliceHom.hom isoQ.inv_to
      calc C.comp (C.comp isoQ.invHom.hom iso'.invHom.hom.hom) (C.comp iso'.toHom.hom.hom isoQ.toHom.hom)
          = C.comp isoQ.invHom.hom (C.comp iso'.invHom.hom.hom (C.comp iso'.toHom.hom.hom isoQ.toHom.hom)) := C.comp_assoc _ _ _
        _ = C.comp isoQ.invHom.hom (C.comp (C.comp iso'.invHom.hom.hom iso'.toHom.hom.hom) isoQ.toHom.hom) := congrArg (C.comp isoQ.invHom.hom) (C.comp_assoc _ _ _).symm
        _ = C.comp isoQ.invHom.hom isoQ.toHom.hom := congrArg (C.comp isoQ.invHom.hom) ((congrArg (fun k => C.comp k isoQ.toHom.hom) h1).trans (C.id_comp _))
        _ = C.id _ := h2
    have hto_inv : SliceHom.comp toF invF = SliceHom.id _ := by
      apply SliceHom.ext
      dsimp only [invF, toF, SliceHom.comp, SliceHom.id]
      have h1 : C.comp isoQ.toHom.hom isoQ.invHom.hom = C.id _ := congrArg SliceHom.hom isoQ.to_inv
      have h2 : C.comp iso'.toHom.hom.hom iso'.invHom.hom.hom = C.id _ := congrArg SliceHom.hom iso'.to_inv
      calc C.comp (C.comp iso'.toHom.hom.hom isoQ.toHom.hom) (C.comp isoQ.invHom.hom iso'.invHom.hom.hom)
          = C.comp iso'.toHom.hom.hom (C.comp isoQ.toHom.hom (C.comp isoQ.invHom.hom iso'.invHom.hom.hom)) := C.comp_assoc _ _ _
        _ = C.comp iso'.toHom.hom.hom (C.comp (C.comp isoQ.toHom.hom isoQ.invHom.hom) iso'.invHom.hom.hom) := congrArg (C.comp iso'.toHom.hom.hom) (C.comp_assoc _ _ _).symm
        _ = C.comp iso'.toHom.hom.hom iso'.invHom.hom.hom := congrArg (C.comp iso'.toHom.hom.hom) ((congrArg (fun k => C.comp k iso'.invHom.hom.hom) h1).trans (C.id_comp _))
        _ = C.id _ := h2
    have hto_desc : SliceHom.comp D.theta.toHom (pbHom G.src.hom toF) =
        SliceHom.comp (pbHom G.tgt.hom toF) (descPullbackObj G q hcoeq Z).theta.toHom := by
      apply SliceHom.ext
      have hcomm' : C.comp D'.theta.toHom.hom (pbHom G'.src.hom iso'.toHom.hom).hom =
          C.comp (pbHom G'.tgt.hom iso'.toHom.hom).hom (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom :=
        congrArg SliceHom.hom iso'.toHom.comm
      -- Check equality via pbLift_uniq into pbObj G.tgt.hom D.obj
      refine (C.pbLift_uniq D.obj.hom G.tgt.hom
        (C.comp (C.pbFst D.obj.hom G.tgt.hom) (C.comp (pbHom G.tgt.hom toF).hom (descPullbackObj G q hcoeq Z).theta.toHom.hom))
        (C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom)
        (by
          have hc1 : C.comp (C.pbSnd D.obj.hom G.tgt.hom) (pbHom G.tgt.hom toF).hom = C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom :=
            (pbHom G.tgt.hom toF).comm
          have hc2 : C.comp (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom) (descPullbackObj G q hcoeq Z).theta.toHom.hom =
              C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom :=
            (descPullbackObj G q hcoeq Z).theta.toHom.comm
          exact ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.comp k _) (C.pbComm _ _)).trans ((C.comp_assoc _ _ _).trans (congrArg (C.comp G.tgt.hom) (((C.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.comp k _) hc1).trans hc2))))))) ) _ ?_ ?_).trans
        (C.pbLift_uniq D.obj.hom G.tgt.hom _ _ _ _ rfl
          (by
            have hc1 : C.comp (C.pbSnd D.obj.hom G.tgt.hom) (pbHom G.tgt.hom toF).hom = C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom :=
              (pbHom G.tgt.hom toF).comm
            have hc2 : C.comp (C.pbSnd (C.pbSnd Z.hom q.hom) G.tgt.hom) (descPullbackObj G q hcoeq Z).theta.toHom.hom =
                C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom :=
              (descPullbackObj G q hcoeq Z).theta.toHom.comm
            exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun k => C.comp k _) hc1).trans hc2))).symm
      · -- First projection: use hact and hcomm'
        dsimp only [SliceHom.comp]
        -- Rewrite LHS using hact on (iso'.toHom.hom ∘ isoQ.toHom ∘ pbFst) and (e1.invHom ∘ pbSnd)
        let y0 := C.comp toF.hom (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom)
        let g0 := C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom
        have hlift1 : (pbHom G.src.hom toF).hom =
            C.pbLift D.obj.hom G.src.hom y0 (C.comp e1.toHom.hom (C.comp e1.invHom.hom g0))
              (by dsimp only [y0, g0]; rw [← C.comp_assoc e1.toHom.hom, he12, C.id_comp, ← C.comp_assoc, toF.comm, C.pbComm]) := by
          dsimp only [pbHom, y0, g0]
          apply C.pbLift_uniq
          · exact C.pbLift_fst _ _ _ _ _
          · rw [C.pbLift_snd, ← C.comp_assoc, he12, C.id_comp]
        have hact0 := hact y0 (C.comp e1.invHom.hom g0)
          (by dsimp only [obj', y0, g0]; rw [C.comp_assoc, ← C.comp_assoc D.obj.hom, toF.comm, C.pbComm, ← C.comp_assoc, ← hcs', C.comp_assoc])
        refine (congrArg (fun k => C.comp (C.pbFst D.obj.hom G.tgt.hom) (C.comp D.theta.toHom.hom k)) hlift1).trans (hact0.symm.trans ?_)
        -- Now evaluate LHS via hcomm'
        let w0 : C.Hom (C.pb (C.pbSnd Z.hom q.hom) G.src.hom) (C.pb (C.pbSnd Z'.hom q'.hom) G'.src.hom) :=
          C.pbLift (C.pbSnd Z'.hom q'.hom) G'.src.hom
            (C.comp isoQ.toHom.hom (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom))
            (C.comp e1.invHom.hom g0)
            (by
              dsimp only [g0]
              have hq0 : C.comp (C.pbSnd Z'.hom q'.hom) isoQ.toHom.hom =
                  C.comp e0.invHom.hom (C.pbSnd Z.hom q.hom) := by
                dsimp only [isoQ, pbReidxIso]; exact C.pbLift_snd _ _ _ _ _
              rw [← C.comp_assoc, hq0, C.comp_assoc, C.pbComm, ← C.comp_assoc, ← hcs', C.comp_assoc])
        have hlift2 : C.pbLift obj'.hom G'.src.hom y0 (C.comp e1.invHom.hom g0)
            (by
              dsimp only [obj', y0, g0]
              rw [C.comp_assoc, ← C.comp_assoc D.obj.hom, toF.comm, C.pbComm, ← C.comp_assoc, ← hcs', C.comp_assoc]) =
            C.comp (pbHom G'.src.hom iso'.toHom.hom).hom w0 := by
          dsimp only [pbHom, y0, toF, w0]
          symm
          apply C.pbLift_uniq
          · exact (C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k _) (C.pbLift_fst _ _ _ _ _)).trans
                ((C.comp_assoc _ _ _).trans
                  ((congrArg (C.comp iso'.toHom.hom.hom) (C.pbLift_fst _ _ _ _ _)).trans
                    (C.comp_assoc _ _ _).symm)))
          · exact (C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k _) (C.pbLift_snd _ _ _ _ _)).trans
                (C.pbLift_snd _ _ _ _ _))
        refine (congrArg (fun k => C.comp (C.pbFst obj'.hom G'.tgt.hom) (C.comp thTo.hom k)) hlift2).trans ?_
        refine (congrArg (C.comp (C.pbFst obj'.hom G'.tgt.hom)) ((C.comp_assoc _ _ _).symm.trans
          (congrArg (fun k => C.comp k w0) hcomm'))).trans ?_
        have hpf : C.comp (C.pbFst obj'.hom G'.tgt.hom) (pbHom G'.tgt.hom iso'.toHom.hom).hom =
            C.comp iso'.toHom.hom.hom (C.pbFst (C.pbSnd Z'.hom q'.hom) G'.tgt.hom) := C.pbLift_fst _ _ _ _ _
        have hpfR : C.comp (C.pbFst D.obj.hom G.tgt.hom) (pbHom G.tgt.hom toF).hom =
            C.comp toF.hom (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom) := C.pbLift_fst _ _ _ _ _
        have hL_eq : C.comp (C.pbFst obj'.hom G'.tgt.hom)
            (C.comp (C.comp (pbHom G'.tgt.hom iso'.toHom.hom).hom (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom) w0) =
            C.comp iso'.toHom.hom.hom
              (C.comp (C.pbFst (C.pbSnd Z'.hom q'.hom) G'.tgt.hom)
                (C.comp (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom w0)) :=
          (congrArg (C.comp (C.pbFst obj'.hom G'.tgt.hom)) (C.comp_assoc _ _ w0)).trans
            ((C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k (C.comp (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom w0)) hpf).trans
                (C.comp_assoc _ _ _)))
        have hR_eq : C.comp (C.pbFst D.obj.hom G.tgt.hom)
            (C.comp (pbHom G.tgt.hom toF).hom (descPullbackObj G q hcoeq Z).theta.toHom.hom) =
            C.comp iso'.toHom.hom.hom
              (C.comp isoQ.toHom.hom (C.comp (C.pbFst (C.pbSnd Z.hom q.hom) G.tgt.hom) (descPullbackObj G q hcoeq Z).theta.toHom.hom)) :=
          (C.comp_assoc _ _ _).symm.trans
            ((congrArg (fun k => C.comp k (descPullbackObj G q hcoeq Z).theta.toHom.hom) hpfR).trans
              ((C.comp_assoc _ _ _).trans (C.comp_assoc _ _ _)))
        refine hL_eq.trans (Eq.trans ?_ hR_eq.symm)
        refine congrArg (C.comp iso'.toHom.hom.hom) ?_
        -- Show both sides equal pbLift Z'.hom q'.hom ...
        refine (C.pbLift_uniq Z'.hom q'.hom
          (C.comp (C.pbFst Z.hom q.hom) (C.pbFst (C.pbSnd Z.hom q.hom) G.src.hom))
          (C.comp G'.tgt.hom (C.comp e1.invHom.hom g0))
          (by
            dsimp only [g0, Z]
            have hq : C.comp q.hom G.src.hom = C.comp q.hom G.tgt.hom := congrArg SliceHom.hom hcoeq
            calc C.comp Z'.hom (C.comp (C.pbFst (C.comp eQ.toHom.hom Z'.hom) q.hom) (C.pbFst (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))
                = C.comp (C.comp eQ.invHom.hom eQ.toHom.hom) (C.comp Z'.hom (C.comp (C.pbFst (C.comp eQ.toHom.hom Z'.hom) q.hom) (C.pbFst (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))) := by rw [heQ1, C.id_comp]
              _ = C.comp eQ.invHom.hom (C.comp (C.comp eQ.toHom.hom Z'.hom) (C.comp (C.pbFst (C.comp eQ.toHom.hom Z'.hom) q.hom) (C.pbFst (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp eQ.invHom.hom (C.comp q.hom (C.comp G.src.hom (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))) := by
                  rw [← C.comp_assoc (C.comp eQ.toHom.hom Z'.hom), C.pbComm, C.comp_assoc, C.pbComm]
              _ = C.comp eQ.invHom.hom (C.comp q.hom (C.comp G.tgt.hom (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))) := by
                  rw [← C.comp_assoc q.hom, hq, C.comp_assoc]
              _ = C.comp (C.comp eQ.invHom.hom q.hom) (C.comp G.tgt.hom (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom)) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp q'.hom e0.invHom.hom) (C.comp G.tgt.hom (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom)) := by rw [← hcq']
              _ = C.comp q'.hom (C.comp (C.comp e0.invHom.hom G.tgt.hom) (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom)) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp q'.hom (C.comp G'.tgt.hom (C.comp e1.invHom.hom (C.pbSnd (C.pbSnd (C.comp eQ.toHom.hom Z'.hom) q.hom) G.src.hom))) := by rw [← hct', C.comp_assoc]) _
          ?_ ?_).trans
          (C.pbLift_uniq Z'.hom q'.hom _ _ _ _ ?_ ?_).symm
        · have hs2 : C.comp (C.pbFst Z'.hom q'.hom) (C.comp (C.pbFst (C.pbSnd Z'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom) =
              C.comp (C.pbFst Z'.hom q'.hom) (C.pbFst (C.pbSnd Z'.hom q'.hom) G'.src.hom) :=
            (congrArg (C.comp (C.pbFst Z'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans (C.pbLift_fst _ _ _ _ _)
          refine ((congrArg (C.comp (C.pbFst Z'.hom q'.hom)) (C.comp_assoc _ _ w0).symm).trans
            ((C.comp_assoc _ _ w0).symm.trans (congrArg (fun k => C.comp k w0) hs2))).trans ?_
          exact (C.comp_assoc _ _ _).trans
            ((congrArg (C.comp (C.pbFst Z'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans
              ((C.comp_assoc _ _ _).symm.trans
                (congrArg (fun k => C.comp k _) (C.pbLift_fst _ _ _ _ _))))
        · have hs2 : C.comp (C.pbSnd Z'.hom q'.hom) (C.comp (C.pbFst (C.pbSnd Z'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z').theta.toHom.hom) =
              C.comp G'.tgt.hom (C.pbSnd (C.pbSnd Z'.hom q'.hom) G'.src.hom) :=
            (congrArg (C.comp (C.pbSnd Z'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans (C.pbLift_snd _ _ _ _ _)
          refine ((congrArg (C.comp (C.pbSnd Z'.hom q'.hom)) (C.comp_assoc _ _ w0).symm).trans
            ((C.comp_assoc _ _ w0).symm.trans (congrArg (fun k => C.comp k w0) hs2))).trans ?_
          dsimp only [w0]
          rw [C.comp_assoc, C.pbLift_snd]
        · dsimp only [descPullbackObj, isoQ, pbReidxIso, Z]
          rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst, C.pbLift_fst]
        · dsimp only [descPullbackObj, isoQ, pbReidxIso, g0, Z]
          rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_fst, C.pbLift_snd, ← C.comp_assoc, ← hct', C.comp_assoc]
      · dsimp only [SliceHom.comp, descPullbackObj]
        rw [← C.comp_assoc]
        have hc1 : C.comp (C.pbSnd D.obj.hom G.tgt.hom) D.theta.toHom.hom = C.pbSnd D.obj.hom G.src.hom :=
          D.theta.toHom.comm
        have hc2 : C.comp (C.pbSnd D.obj.hom G.src.hom) (pbHom G.src.hom toF).hom = C.pbSnd (C.pbSnd Z.hom q.hom) G.src.hom :=
          (pbHom G.src.hom toF).comm
        rw [hc1, hc2]
    have hinv_desc : SliceHom.comp (descPullbackObj G q hcoeq Z).theta.toHom (pbHom G.src.hom invF) =
        SliceHom.comp (pbHom G.tgt.hom invF) D.theta.toHom := by
      -- Follows automatically from hto_desc since toF and invF are inverses!
      have h1 := congrArg (fun f => SliceHom.comp (SliceHom.comp (pbHom G.tgt.hom invF) f) (pbHom G.src.hom invF)) hto_desc
      have hL : SliceHom.comp (SliceHom.comp (pbHom G.tgt.hom invF) (SliceHom.comp D.theta.toHom (pbHom G.src.hom toF))) (pbHom G.src.hom invF) =
          SliceHom.comp (pbHom G.tgt.hom invF) D.theta.toHom := by
        rw [SliceHom.comp_assoc (pbHom G.tgt.hom invF), SliceHom.comp_assoc D.theta.toHom,
          ← pbHom_comp, hto_inv, pbHom_id, SliceHom.comp_id]
      have hR : SliceHom.comp (SliceHom.comp (pbHom G.tgt.hom invF) (SliceHom.comp (pbHom G.tgt.hom toF) (descPullbackObj G q hcoeq Z).theta.toHom)) (pbHom G.src.hom invF) =
          SliceHom.comp (descPullbackObj G q hcoeq Z).theta.toHom (pbHom G.src.hom invF) := by
        erw [← SliceHom.comp_assoc (pbHom G.tgt.hom invF) (pbHom G.tgt.hom toF),
          ← pbHom_comp, hinv_to, pbHom_id, SliceHom.id_comp]; rfl
      exact hR.symm.trans (h1.symm.trans hL)
    exact ⟨Z, ⟨⟨⟨toF, hto_desc⟩, ⟨invF, hinv_desc⟩, hinv_to, hto_inv⟩⟩⟩
  · intro Z₁ Z₂ d
    let Z₁' : SliceObj C (pbObj (C.id c) Q).dom := ⟨Z₁.dom, C.comp eQ.invHom.hom Z₁.hom⟩
    let Z₂' : SliceObj C (pbObj (C.id c) Q).dom := ⟨Z₂.dom, C.comp eQ.invHom.hom Z₂.hom⟩
    let iso1 := pbReidxIso q'.hom q.hom e0.invHom.hom e0.toHom.hom
      eQ.invHom.hom eQ.toHom.hom he02 he01 heQ2 heQ1 hcq' Z₁
    let iso2 := pbReidxIso q'.hom q.hom e0.invHom.hom e0.toHom.hom
      eQ.invHom.hom eQ.toHom.hom he02 he01 heQ2 heQ1 hcq' Z₂
    let d'hom : SliceHom (pbObj q'.hom Z₁') (pbObj q'.hom Z₂') :=
      SliceHom.comp iso2.invHom
        (SliceHom.comp ⟨d.hom.hom, by change C.comp (C.comp e0.invHom.hom (descPullbackObj G q hcoeq Z₂).obj.hom) d.hom.hom = _; exact (C.comp_assoc _ _ _).trans (congrArg (C.comp e0.invHom.hom) d.hom.comm)⟩ iso1.toHom)
    have hd'_comm : SliceHom.comp (descPullbackObj G' q' hcoeq' Z₂').theta.toHom (pbHom G'.src.hom d'hom) =
        SliceHom.comp (pbHom G'.tgt.hom d'hom) (descPullbackObj G' q' hcoeq' Z₁').theta.toHom := by
      apply SliceHom.ext
      -- Both sides map into pbObj G'.tgt.hom (pbObj q'.hom Z₂'); check via pbLift_uniq
      have hd_c : C.comp (descPullbackObj G q hcoeq Z₂).theta.toHom.hom (pbHom G.src.hom d.hom).hom =
          C.comp (pbHom G.tgt.hom d.hom).hom (descPullbackObj G q hcoeq Z₁).theta.toHom.hom :=
        congrArg SliceHom.hom d.comm
      -- Compute projections of both sides directly
      let p1 := C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom
      let p2 := C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom
      have hiso2_fst : C.comp (C.pbFst Z₂'.hom q'.hom) iso2.invHom.hom = C.pbFst Z₂.hom q.hom :=
        C.pbLift_fst _ _ _ _ _
      have hL1 : C.comp (C.pbFst Z₂'.hom q'.hom)
          (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom)
            (C.comp (descPullbackObj G' q' hcoeq' Z₂').theta.toHom.hom (pbHom G'.src.hom d'hom).hom)) =
          C.comp (C.pbFst Z₂.hom q.hom) (C.comp d.hom.hom (C.comp iso1.toHom.hom p1)) := by
        have ht2 : C.comp (C.pbFst Z₂'.hom q'.hom)
            (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₂').theta.toHom.hom) =
            C.comp (C.pbFst Z₂'.hom q'.hom) (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.src.hom) :=
          (congrArg (C.comp (C.pbFst Z₂'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans (C.pbLift_fst _ _ _ _ _)
        calc _ = C.comp (C.comp (C.pbFst Z₂'.hom q'.hom)
                  (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₂').theta.toHom.hom))
                  (pbHom G'.src.hom d'hom).hom :=
                (congrArg (C.comp (C.pbFst Z₂'.hom q'.hom)) (C.comp_assoc _ _ _).symm).trans (C.comp_assoc _ _ _).symm
          _ = C.comp (C.pbFst Z₂'.hom q'.hom) (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.src.hom) (pbHom G'.src.hom d'hom).hom) :=
                (congrArg (fun k => C.comp k (pbHom G'.src.hom d'hom).hom) ht2).trans (C.comp_assoc _ _ _)
          _ = C.comp (C.pbFst Z₂'.hom q'.hom) (C.comp d'hom.hom p1) :=
              congrArg (C.comp (C.pbFst Z₂'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)
          _ = C.comp (C.comp (C.pbFst Z₂'.hom q'.hom) iso2.invHom.hom) (C.comp d.hom.hom (C.comp iso1.toHom.hom p1)) :=
              (congrArg (C.comp (C.pbFst Z₂'.hom q'.hom))
                ((C.comp_assoc _ _ _).trans (congrArg (C.comp iso2.invHom.hom) (C.comp_assoc _ _ _)))).trans
                (C.comp_assoc _ _ _).symm
          _ = _ := congrArg (fun k => C.comp k _) hiso2_fst
      have hR1 : C.comp (C.pbFst Z₂'.hom q'.hom)
          (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom)
            (C.comp (pbHom G'.tgt.hom d'hom).hom (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom)) =
          C.comp (C.pbFst Z₂.hom q.hom) (C.comp d.hom.hom (C.comp iso1.toHom.hom p1)) := by
        have hstep1 : C.comp (C.pbFst Z₂'.hom q'.hom)
            (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom)
              (C.comp (pbHom G'.tgt.hom d'hom).hom (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom)) =
            C.comp (C.pbFst Z₂.hom q.hom)
              (C.comp d.hom.hom
                (C.comp iso1.toHom.hom
                  (C.comp (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom))) := by
          have hp : C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (pbHom G'.tgt.hom d'hom).hom =
              C.comp d'hom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.tgt.hom) := C.pbLift_fst _ _ _ _ _
          calc _ = C.comp (C.pbFst Z₂'.hom q'.hom)
                    (C.comp (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (pbHom G'.tgt.hom d'hom).hom)
                      (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom) :=
                  congrArg (C.comp (C.pbFst Z₂'.hom q'.hom)) (C.comp_assoc _ _ _).symm
            _ = C.comp (C.pbFst Z₂'.hom q'.hom)
                  (C.comp d'hom.hom (C.comp (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom)) :=
                  congrArg (C.comp (C.pbFst Z₂'.hom q'.hom))
                    ((congrArg (fun k => C.comp k _) hp).trans (C.comp_assoc _ _ _))
            _ = C.comp (C.comp (C.pbFst Z₂'.hom q'.hom) iso2.invHom.hom)
                  (C.comp d.hom.hom (C.comp iso1.toHom.hom (C.comp (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom))) :=
                  (congrArg (C.comp (C.pbFst Z₂'.hom q'.hom))
                    ((C.comp_assoc _ _ _).trans (congrArg (C.comp iso2.invHom.hom) (C.comp_assoc _ _ _)))).trans
                    (C.comp_assoc _ _ _).symm
            _ = _ := congrArg (fun k => C.comp k _) hiso2_fst
        refine hstep1.trans ?_
        have hiso1_fst : C.comp (C.pbFst Z₁.hom q.hom) iso1.toHom.hom = C.pbFst Z₁'.hom q'.hom := C.pbLift_fst _ _ _ _ _
        have hiso1_snd : C.comp (C.pbSnd Z₁.hom q.hom) iso1.toHom.hom = C.comp e0.toHom.hom (C.pbSnd Z₁'.hom q'.hom) := C.pbLift_snd _ _ _ _ _
        have hZ1_tgt : C.comp Z₁.hom (C.comp (C.pbFst Z₁'.hom q'.hom) (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) =
            C.comp q.hom (C.comp e0.toHom.hom (C.comp G'.tgt.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))) := by
          have hq' : C.comp q'.hom G'.src.hom = C.comp q'.hom G'.tgt.hom := congrArg SliceHom.hom hcoeq'
          calc C.comp Z₁.hom (C.comp (C.pbFst Z₁'.hom q'.hom) p1)
              = C.comp (C.comp eQ.toHom.hom eQ.invHom.hom) (C.comp Z₁.hom (C.comp (C.pbFst Z₁'.hom q'.hom) p1)) := by rw [heQ2, C.id_comp]
            _ = C.comp eQ.toHom.hom (C.comp Z₁'.hom (C.comp (C.pbFst Z₁'.hom q'.hom) p1)) := by dsimp only [Z₁']; rw [C.comp_assoc, C.comp_assoc]
            _ = C.comp eQ.toHom.hom (C.comp q'.hom (C.comp G'.src.hom p2)) := by rw [← C.comp_assoc Z₁'.hom, C.pbComm, C.comp_assoc, C.pbComm]
            _ = C.comp eQ.toHom.hom (C.comp q'.hom (C.comp G'.tgt.hom p2)) := by rw [← C.comp_assoc q'.hom, hq', C.comp_assoc]
            _ = C.comp (C.comp eQ.toHom.hom q'.hom) (C.comp G'.tgt.hom p2) := (C.comp_assoc _ _ _).symm
            _ = C.comp (C.comp q.hom e0.toHom.hom) (C.comp G'.tgt.hom p2) := by rw [← hcq]
            _ = C.comp q.hom (C.comp e0.toHom.hom (C.comp G'.tgt.hom p2)) := C.comp_assoc _ _ _
        have hZ1_src : C.comp (C.pbSnd Z₁.hom q.hom) (C.comp iso1.toHom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) =
            C.comp G.src.hom (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) := by
          rw [← C.comp_assoc, hiso1_snd, C.comp_assoc, C.pbComm, ← C.comp_assoc, ← hcs, C.comp_assoc]
        have hlift_d : C.pbLift (C.pbSnd Z₁.hom q.hom) G.tgt.hom
            (C.pbLift Z₁.hom q.hom
              (C.comp (C.pbFst Z₁'.hom q'.hom) (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
              (C.comp e0.toHom.hom (C.comp G'.tgt.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))) hZ1_tgt)
            (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
            (by rw [C.pbLift_snd, ← C.comp_assoc, ← hct, C.comp_assoc]) =
            C.comp (descPullbackObj G q hcoeq Z₁).theta.toHom.hom
              (C.pbLift (C.pbSnd Z₁.hom q.hom) G.src.hom
                (C.comp iso1.toHom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
                (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) hZ1_src) := by
          dsimp only [descPullbackObj]
          symm
          apply C.pbLift_uniq
          · rw [← C.comp_assoc, C.pbLift_fst]
            apply C.pbLift_uniq
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, hiso1_fst]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, hct, C.comp_assoc]
          · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        have hstep := congrArg (fun k => C.comp (C.pbFst Z₂.hom q.hom) (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom) (C.comp k (C.pbLift (C.pbSnd Z₁.hom q.hom) G.src.hom (C.comp iso1.toHom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) hZ1_src)))) hd_c
        -- Evaluate both sides of hstep
        have hstepL : C.comp (C.pbFst Z₂.hom q.hom)
            (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom)
              (C.comp (C.comp (descPullbackObj G q hcoeq Z₂).theta.toHom.hom (pbHom G.src.hom d.hom).hom)
                (C.pbLift (C.pbSnd Z₁.hom q.hom) G.src.hom
                  (C.comp iso1.toHom.hom
                    (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
                  (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) hZ1_src))) =
            C.comp (C.pbFst Z₂.hom q.hom)
              (C.comp d.hom.hom (C.comp iso1.toHom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))) := by
          have ht2G : C.comp (C.pbFst Z₂.hom q.hom)
              (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom) (descPullbackObj G q hcoeq Z₂).theta.toHom.hom) =
              C.comp (C.pbFst Z₂.hom q.hom) (C.pbFst (C.pbSnd Z₂.hom q.hom) G.src.hom) :=
            (congrArg (C.comp (C.pbFst Z₂.hom q.hom)) (C.pbLift_fst _ _ _ _ _)).trans (C.pbLift_fst _ _ _ _ _)
          let v0 := C.pbLift (C.pbSnd Z₁.hom q.hom) G.src.hom
              (C.comp iso1.toHom.hom (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
              (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) hZ1_src
          have h1 : C.comp (C.pbFst Z₂.hom q.hom)
              (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom)
                (C.comp (C.comp (descPullbackObj G q hcoeq Z₂).theta.toHom.hom (pbHom G.src.hom d.hom).hom) v0)) =
              C.comp (C.pbFst Z₂.hom q.hom)
                (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.src.hom) (C.comp (pbHom G.src.hom d.hom).hom v0)) :=
            (congrArg (C.comp (C.pbFst Z₂.hom q.hom))
              ((congrArg (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom)) (C.comp_assoc _ _ _)).trans
                (C.comp_assoc _ _ _).symm)).trans
              ((C.comp_assoc _ _ _).symm.trans
                ((congrArg (fun k => C.comp k _) ht2G).trans (C.comp_assoc _ _ _)))
          refine h1.trans ?_
          exact congrArg (C.comp (C.pbFst Z₂.hom q.hom))
            ((C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k _) (C.pbLift_fst _ _ _ _ _)).trans
                ((C.comp_assoc _ _ _).trans
                  (congrArg (C.comp d.hom.hom) (C.pbLift_fst _ _ _ _ _)))))
        have hstepR : C.comp (C.pbFst Z₂.hom q.hom)
            (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom)
              (C.comp (C.comp (pbHom G.tgt.hom d.hom).hom (descPullbackObj G q hcoeq Z₁).theta.toHom.hom)
                (C.pbLift (C.pbSnd Z₁.hom q.hom) G.src.hom
                  (C.comp iso1.toHom.hom
                    (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
                  (C.comp e1.toHom.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom)) hZ1_src))) =
            C.comp (C.pbFst Z₂.hom q.hom)
              (C.comp d.hom.hom
                (C.pbLift Z₁.hom q.hom
                  (C.comp (C.pbFst Z₁'.hom q'.hom) (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
                  (C.comp e0.toHom.hom (C.comp G'.tgt.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))) hZ1_tgt)) := by
          exact congrArg (C.comp (C.pbFst Z₂.hom q.hom))
            ((congrArg (C.comp (C.pbFst (C.pbSnd Z₂.hom q.hom) G.tgt.hom)) (C.comp_assoc _ _ _)).trans
              ((C.comp_assoc _ _ _).symm.trans
                ((congrArg (fun k => C.comp k _) (C.pbLift_fst _ _ _ _ _)).trans
                  ((C.comp_assoc _ _ _).trans
                    (congrArg (C.comp d.hom.hom)
                      ((congrArg (C.comp (C.pbFst (C.pbSnd Z₁.hom q.hom) G.tgt.hom)) hlift_d.symm).trans
                        (C.pbLift_fst _ _ _ _ _)))))))
        have hpb := hstepR.symm.trans (hstep.symm.trans hstepL)
        have hlift_mid : C.comp iso1.toHom.hom
            (C.comp (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.tgt.hom) (descPullbackObj G' q' hcoeq' Z₁').theta.toHom.hom) =
            C.pbLift Z₁.hom q.hom
              (C.comp (C.pbFst Z₁'.hom q'.hom) (C.pbFst (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))
              (C.comp e0.toHom.hom (C.comp G'.tgt.hom (C.pbSnd (C.pbSnd Z₁'.hom q'.hom) G'.src.hom))) hZ1_tgt := by
          apply C.pbLift_uniq
          · exact (C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k _) (C.pbLift_fst _ _ _ _ _)).trans
                ((congrArg (C.comp (C.pbFst Z₁'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans
                  (C.pbLift_fst _ _ _ _ _)))
          · exact (C.comp_assoc _ _ _).symm.trans
              ((congrArg (fun k => C.comp k _) (C.pbLift_snd _ _ _ _ _)).trans
                ((C.comp_assoc _ _ _).trans
                  (congrArg (C.comp e0.toHom.hom)
                    ((congrArg (C.comp (C.pbSnd Z₁'.hom q'.hom)) (C.pbLift_fst _ _ _ _ _)).trans
                      (C.pbLift_snd _ _ _ _ _)))))
        exact (congrArg (fun k => C.comp (C.pbFst Z₂.hom q.hom) (C.comp d.hom.hom k)) hlift_mid).trans hpb
      refine (C.pbLift_uniq (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom
        (C.pbLift Z₂'.hom q'.hom
          (C.comp (C.pbFst Z₂.hom q.hom) (C.comp d.hom.hom (C.comp iso1.toHom.hom p1)))
          (C.comp G'.tgt.hom p2)
          (by
            have hcL := C.pbComm Z₂'.hom q'.hom
            calc C.comp Z₂'.hom (C.comp (C.pbFst Z₂.hom q.hom) (C.comp d.hom.hom (C.comp iso1.toHom.hom p1)))
                = C.comp Z₂'.hom (C.comp (C.pbFst Z₂'.hom q'.hom) (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (C.comp (descPullbackObj G' q' hcoeq' Z₂').theta.toHom.hom (pbHom G'.src.hom d'hom).hom))) := by rw [hL1]
              _ = C.comp q'.hom (C.comp (C.pbSnd Z₂'.hom q'.hom) (C.comp (C.pbFst (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom) (C.comp (descPullbackObj G' q' hcoeq' Z₂').theta.toHom.hom (pbHom G'.src.hom d'hom).hom))) := by
                  rw [← C.comp_assoc, hcL, C.comp_assoc]
              _ = C.comp q'.hom (C.comp G'.tgt.hom p2) := by
                  dsimp only [SliceHom.comp, descPullbackObj, pbHom, p2]
                  rw [← C.comp_assoc (C.pbSnd Z₂'.hom q'.hom), C.pbComm, C.comp_assoc,
                    ← C.comp_assoc (C.pbSnd (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom), C.pbLift_snd, C.pbLift_snd]))
        p2
        (by rw [C.pbLift_snd]) _ ?_ ?_).trans
        (C.pbLift_uniq (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom _ _ _ _ ?_ ?_).symm
      · apply C.pbLift_uniq
        · exact hL1
        · dsimp only [SliceHom.comp, descPullbackObj, pbHom, p2]
          rw [← C.comp_assoc (C.pbSnd Z₂'.hom q'.hom), C.pbComm, C.comp_assoc,
            ← C.comp_assoc (C.pbSnd (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom), C.pbLift_snd, C.pbLift_snd]
      · dsimp only [SliceHom.comp, descPullbackObj, pbHom, p2]
        rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
      · apply C.pbLift_uniq
        · exact hR1
        · dsimp only [SliceHom.comp, descPullbackObj, pbHom, p2]
          rw [← C.comp_assoc (C.pbSnd Z₂'.hom q'.hom), C.pbComm, C.comp_assoc,
            ← C.comp_assoc (C.pbSnd (C.pbSnd Z₂'.hom q'.hom) G'.tgt.hom), C.pbLift_snd, C.pbLift_snd]
      · dsimp only [SliceHom.comp, descPullbackObj, pbHom, p2]
        rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
    let d' : DescHom (descPullbackObj G' q' hcoeq' Z₁') (descPullbackObj G' q' hcoeq' Z₂') := ⟨d'hom, hd'_comm⟩
    obtain ⟨u', hu', hu'_uniq⟩ := hid.2 Z₁' Z₂' d'
    have hu_comm : C.comp Z₂.hom u'.hom = Z₁.hom := by
      have hc := u'.comm
      dsimp only [Z₁', Z₂'] at hc
      calc C.comp Z₂.hom u'.hom
          = C.comp (C.comp eQ.toHom.hom eQ.invHom.hom) (C.comp Z₂.hom u'.hom) := by rw [heQ2, C.id_comp]
        _ = C.comp eQ.toHom.hom (C.comp (C.comp eQ.invHom.hom Z₂.hom) u'.hom) := by rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp eQ.toHom.hom (C.comp eQ.invHom.hom Z₁.hom) := by rw [hc]
        _ = Z₁.hom := by rw [← C.comp_assoc, heQ2, C.id_comp]
    let u : SliceHom Z₁ Z₂ := ⟨u'.hom, hu_comm⟩
    have hnat : ∀ (v : SliceHom Z₁ Z₂) (v' : SliceHom Z₁' Z₂'), v.hom = v'.hom →
        (descPullbackHom G q hcoeq v = d ↔ descPullbackHom G' q' _ v' = d') := by
      intro v v' hv
      have hsq : SliceHom.comp iso2.toHom (pbHom q'.hom v') =
          SliceHom.comp (⟨(pbHom q.hom v).hom, by rw [C.comp_assoc, (pbHom q.hom v).comm]⟩ :
            SliceHom ⟨(pbObj q.hom Z₁).dom, C.comp e0.invHom.hom (pbObj q.hom Z₁).hom⟩
                     ⟨(pbObj q.hom Z₂).dom, C.comp e0.invHom.hom (pbObj q.hom Z₂).hom⟩) iso1.toHom := by
        apply SliceHom.ext
        dsimp only [SliceHom.comp, iso1, iso2, pbReidxIso, pbHom, Z₁', Z₂']
        refine (C.pbLift_uniq Z₂.hom q.hom
          (C.comp v.hom (C.pbFst (C.comp eQ.invHom.hom Z₁.hom) q'.hom))
          (C.comp e0.toHom.hom (C.pbSnd (C.comp eQ.invHom.hom Z₁.hom) q'.hom))
          (by
            rw [← C.comp_assoc, v.comm]
            calc C.comp Z₁.hom (C.pbFst (C.comp eQ.invHom.hom Z₁.hom) q'.hom)
                = C.comp (C.comp eQ.toHom.hom eQ.invHom.hom) (C.comp Z₁.hom (C.pbFst (C.comp eQ.invHom.hom Z₁.hom) q'.hom)) := by rw [heQ2, C.id_comp]
              _ = C.comp eQ.toHom.hom (C.comp (C.comp eQ.invHom.hom Z₁.hom) (C.pbFst (C.comp eQ.invHom.hom Z₁.hom) q'.hom)) := by rw [C.comp_assoc, C.comp_assoc]
              _ = C.comp eQ.toHom.hom (C.comp q'.hom (C.pbSnd (C.comp eQ.invHom.hom Z₁.hom) q'.hom)) := by rw [C.pbComm]
              _ = C.comp (C.comp eQ.toHom.hom q'.hom) (C.pbSnd (C.comp eQ.invHom.hom Z₁.hom) q'.hom) := (C.comp_assoc _ _ _).symm
              _ = C.comp (C.comp q.hom e0.toHom.hom) (C.pbSnd (C.comp eQ.invHom.hom Z₁.hom) q'.hom) := by rw [← hcq]
              _ = C.comp q.hom (C.comp e0.toHom.hom (C.pbSnd (C.comp eQ.invHom.hom Z₁.hom) q'.hom)) := C.comp_assoc _ _ _) _
          (by rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst, ← hv])
          (by rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd])).trans
          (C.pbLift_uniq Z₂.hom q.hom _ _ _ _
            (by rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst])
            (by rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd])).symm
      constructor
      · intro h1
        apply DescHom.ext
        dsimp only [descPullbackHom, d', d'hom]
        have h1' : pbHom q.hom v = d.hom := congrArg DescHom.hom h1
        calc pbHom q'.hom v'
            = SliceHom.comp (SliceHom.comp iso2.invHom iso2.toHom) (pbHom q'.hom v') := by rw [iso2.inv_to, SliceHom.id_comp]
          _ = SliceHom.comp iso2.invHom (SliceHom.comp iso2.toHom (pbHom q'.hom v')) := SliceHom.comp_assoc _ _ _
          _ = SliceHom.comp iso2.invHom (SliceHom.comp ⟨(pbHom q.hom v).hom, _⟩ iso1.toHom) := by rw [hsq]
          _ = _ := by simp only [h1']
      · intro h1
        apply DescHom.ext
        dsimp only [descPullbackHom]
        have h1' : pbHom q'.hom v' = d'hom := congrArg DescHom.hom h1
        have h2 : SliceHom.comp (⟨(pbHom q.hom v).hom, by rw [C.comp_assoc, (pbHom q.hom v).comm]⟩ :
            SliceHom ⟨(pbObj q.hom Z₁).dom, C.comp e0.invHom.hom (pbObj q.hom Z₁).hom⟩
                     ⟨(pbObj q.hom Z₂).dom, C.comp e0.invHom.hom (pbObj q.hom Z₂).hom⟩) iso1.toHom =
            SliceHom.comp (⟨d.hom.hom, by change C.comp (C.comp e0.invHom.hom (descPullbackObj G q hcoeq Z₂).obj.hom) d.hom.hom = _; exact (C.comp_assoc _ _ _).trans (congrArg (C.comp e0.invHom.hom) d.hom.comm)⟩ :
            SliceHom ⟨(pbObj q.hom Z₁).dom, C.comp e0.invHom.hom (pbObj q.hom Z₁).hom⟩
                     ⟨(pbObj q.hom Z₂).dom, C.comp e0.invHom.hom (pbObj q.hom Z₂).hom⟩) iso1.toHom := by
          calc _ = SliceHom.comp iso2.toHom (pbHom q'.hom v') := hsq.symm
            _ = SliceHom.comp iso2.toHom d'hom := by rw [h1']
            _ = SliceHom.comp (SliceHom.comp iso2.toHom iso2.invHom) _ := (SliceHom.comp_assoc _ _ _).symm
            _ = _ := by rw [iso2.to_inv, SliceHom.id_comp]
        have h3 := congrArg (fun f => SliceHom.comp f iso1.invHom) h2
        rw [SliceHom.comp_assoc, SliceHom.comp_assoc, iso1.to_inv, SliceHom.comp_id, SliceHom.comp_id] at h3
        have h4 : (pbHom q.hom v).hom = d.hom.hom := congrArg (fun k => k.hom) h3
        exact SliceHom.ext h4
    refine ⟨u, (hnat u u' rfl).mpr hu', ?_⟩
    intro v hv
    let v' : SliceHom Z₁' Z₂' := ⟨v.hom, by dsimp only [Z₁', Z₂']; rw [C.comp_assoc, v.comm]⟩
    have heq : v' = u' := hu'_uniq v' ((hnat v v' rfl).mp hv)
    have heq' : v'.hom = u'.hom := congrArg SliceHom.hom heq
    exact SliceHom.ext heq'

end Helpers


-- ============================================================================
-- Section 3: Set (positive LCCC witness + 1-categorical groupoid failure)
-- ============================================================================

section SetModel

/-- The category of small types (`Type 0`) with canonical fiber-product pullbacks. -/
def setCat : PullbackCat where
  Obj := Type
  Hom A B := A → B
  id _ := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  pb {a b _} f g := { p : a × b // f p.1 = g p.2 }
  pbFst _ _ := fun p => p.1.1
  pbSnd _ _ := fun p => p.1.2
  pbComm _ _ := funext fun p => p.2
  pbLift _ _ h k hcomm := fun w => ⟨(h w, k w), congrFun hcomm w⟩
  pbLift_fst _ _ _ _ _ := rfl
  pbLift_snd _ _ _ _ _ := rfl
  pbLift_uniq _ _ _ _ _ _ hm1 hm2 := funext fun w =>
    Subtype.ext (Prod.ext (congrFun hm1 w) (congrFun hm2 w))

theorem setCat_isLCCC : IsLCCC setCat := by
  intro A B f
  refine ⟨{
    piObj := fun X =>
      ⟨Σ b : B, ∀ a : A, b = f a → { x : X.dom // X.hom x = a }, Sigma.fst⟩
    toAdj := fun Y X h =>
      ⟨fun y => ⟨Y.hom y, fun a ha =>
        ⟨h.hom ⟨(y, a), ha⟩,
          congrFun h.comm ⟨(y, a), ha⟩⟩⟩, rfl⟩
    fromAdj := fun Y X k =>
      ⟨fun p => ((k.hom p.1.1).2 p.1.2 ((congrFun k.comm p.1.1).trans p.2)).1,
        funext fun p => ((k.hom p.1.1).2 p.1.2 ((congrFun k.comm p.1.1).trans p.2)).2⟩
    from_to := fun Y X h => by
      apply SliceHom.ext
      funext p
      rfl
    to_from := fun Y X k => by
      apply SliceHom.ext
      funext y
      have hk : Y.hom y = (k.hom y).1 := (congrFun k.comm y).symm
      have hsigma : ∀ {b1 b2 : B} (hb : b1 = b2)
          (g1 : ∀ a : A, b1 = f a → { x : X.dom // X.hom x = a })
          (g2 : ∀ a : A, b2 = f a → { x : X.dom // X.hom x = a }),
          (∀ a h1 h2, (g1 a h1).1 = (g2 a h2).1) →
          (⟨b1, g1⟩ : Σ b : B, ∀ a : A, b = f a → { x : X.dom // X.hom x = a }) = ⟨b2, g2⟩ := by
        rintro b _ rfl g1 g2 heq; congr 1; funext a ha; exact Subtype.ext (heq a ha ha)
      exact hsigma hk _ (k.hom y).2 (fun a _ _ => rfl)
    nat_to := fun {Y₁ Y₂} u X h => by
      apply SliceHom.ext
      funext y
      have hu : Y₂.hom (u.hom y) = Y₁.hom y := congrFun u.comm y
      have hsigma : ∀ {b1 b2 : B} (hb : b1 = b2)
          (g1 : ∀ a : A, b1 = f a → { x : X.dom // X.hom x = a })
          (g2 : ∀ a : A, b2 = f a → { x : X.dom // X.hom x = a }),
          (∀ a h1 h2, (g1 a h1).1 = (g2 a h2).1) →
          (⟨b1, g1⟩ : Σ b : B, ∀ a : A, b = f a → { x : X.dom // X.hom x = a }) = ⟨b2, g2⟩ := by
        rintro b _ rfl g1 g2 heq; congr 1; funext a ha; exact Subtype.ext (heq a ha ha)
      exact hsigma hu _ _ (fun a _ _ => rfl)
  }⟩

/-- Canonical binary coproduct `A ⊕ B` in `setCat / c` is externally van Kampen. -/
theorem setCat_sum_extVK {c : Type} (A B : SliceObj setCat c) :
    IsExtVKBinCoprod
      (⟨Sum.inl, rfl⟩ : SliceHom A ⟨A.dom ⊕ B.dom, Sum.elim A.hom B.hom⟩)
      (⟨Sum.inr, rfl⟩ : SliceHom B ⟨A.dom ⊕ B.dom, Sum.elim A.hom B.hom⟩) := by
  constructor
  · intro Y₁ Y₂
    refine ⟨⟨Y₁.dom ⊕ Y₂.dom, Sum.elim (fun y => Sum.inl (Y₁.hom y)) (fun y => Sum.inr (Y₂.hom y))⟩,
      ⟨{ toHom := ⟨fun p => (match p with
            | ⟨(Sum.inl y, _), _⟩ => y
            | ⟨(Sum.inr _, _), h⟩ => nomatch h),
          funext fun p => by
            rcases p with ⟨⟨y | y, a⟩, h⟩
            · exact Sum.inl.inj h
            · cases h⟩
         invHom := ⟨fun y => ⟨(Sum.inl y, Y₁.hom y), rfl⟩, rfl⟩
         inv_to := by
           apply SliceHom.ext; funext p
           rcases p with ⟨⟨y | y, a⟩, h⟩
           · have ha : Y₁.hom y = a := Sum.inl.inj h
             subst ha; rfl
           · cases h
         to_inv := by apply SliceHom.ext; funext y; rfl }⟩,
      ⟨{ toHom := ⟨fun p => (match p with
            | ⟨(Sum.inr y, _), _⟩ => y
            | ⟨(Sum.inl _, _), h⟩ => nomatch h),
          funext fun p => by
            rcases p with ⟨⟨y | y, b⟩, h⟩
            · cases h
            · exact Sum.inr.inj h⟩
         invHom := ⟨fun y => ⟨(Sum.inr y, Y₂.hom y), rfl⟩, rfl⟩
         inv_to := by
           apply SliceHom.ext; funext p
           rcases p with ⟨⟨y | y, b⟩, h⟩
           · cases h
           · have hb : Y₂.hom y = b := Sum.inr.inj h
             subst hb; rfl
         to_inv := by apply SliceHom.ext; funext y; rfl }⟩⟩
  · intro Y Y' u₁ u₂
    let uFun : Y.dom → Y'.dom := fun y =>
      match hy : Y.hom y with
      | Sum.inl a => (u₁.hom ⟨(y, a), hy⟩).1.1
      | Sum.inr b => (u₂.hom ⟨(y, b), hy⟩).1.1
    have hu_inl : ∀ (y : Y.dom) (a : A.dom) (hy : Y.hom y = Sum.inl a),
        uFun y = (u₁.hom ⟨(y, a), hy⟩).1.1 := by
      intro y a hy
      dsimp only [uFun]
      split
      · rename_i a' ha'
        have ha : a' = a := Sum.inl.inj (ha'.symm.trans hy)
        subst ha; rfl
      · rename_i b' hb'
        cases (hb'.symm.trans hy)
    have hu_inr : ∀ (y : Y.dom) (b : B.dom) (hy : Y.hom y = Sum.inr b),
        uFun y = (u₂.hom ⟨(y, b), hy⟩).1.1 := by
      intro y b hy
      dsimp only [uFun]
      split
      · rename_i a' ha'
        cases (ha'.symm.trans hy)
      · rename_i b' hb'
        have hb : b' = b := Sum.inr.inj (hb'.symm.trans hy)
        subst hb; rfl
    let u : SliceHom Y Y' :=
      ⟨uFun, funext fun y => by
         cases hy : Y.hom y with
         | inl a =>
           change Y'.hom (uFun y) = Sum.inl a
           rw [hu_inl y a hy]
           have h1 := (u₁.hom ⟨(y, a), hy⟩).2
           have h2 : (u₁.hom ⟨(y, a), hy⟩).1.2 = a := congrFun u₁.comm ⟨(y, a), hy⟩
           exact h1.trans (congrArg Sum.inl h2)
         | inr b =>
           change Y'.hom (uFun y) = Sum.inr b
           rw [hu_inr y b hy]
           have h1 := (u₂.hom ⟨(y, b), hy⟩).2
           have h2 : (u₂.hom ⟨(y, b), hy⟩).1.2 = b := congrFun u₂.comm ⟨(y, b), hy⟩
           exact h1.trans (congrArg Sum.inr h2)⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · apply SliceHom.ext; funext p
      rcases p with ⟨⟨y, a⟩, hy⟩
      apply Subtype.ext; apply Prod.ext
      · exact hu_inl y a hy
      · exact (congrFun u₁.comm ⟨(y, a), hy⟩).symm
    · apply SliceHom.ext; funext p
      rcases p with ⟨⟨y, b⟩, hy⟩
      apply Subtype.ext; apply Prod.ext
      · exact hu_inr y b hy
      · exact (congrFun u₂.comm ⟨(y, b), hy⟩).symm
    · intro u' hu1 hu2
      apply SliceHom.ext; funext y
      cases hy : Y.hom y with
      | inl a =>
        have h := congrArg (fun k => (k.hom ⟨(y, a), hy⟩).1.1) hu1
        exact h.trans (hu_inl y a hy).symm
      | inr b =>
        have h := congrArg (fun k => (k.hom ⟨(y, b), hy⟩).1.1) hu2
        exact h.trans (hu_inr y b hy).symm

theorem setCat_binCoprod_intVK (c : setCat.Obj) (X₁ X₂ Q : SliceObj setCat c)
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) (hcop : IsBinCoprod X₁ X₂ Q i₁ i₂) :
    IsIntVKBinCoprod i₁ i₂ := by
  let S : SliceObj setCat c := ⟨X₁.dom ⊕ X₂.dom, Sum.elim X₁.hom X₂.hom⟩
  let j₁ : SliceHom X₁ S := ⟨Sum.inl, rfl⟩
  let j₂ : SliceHom X₂ S := ⟨Sum.inr, rfl⟩
  let toQ : SliceHom S Q :=
    ⟨Sum.elim i₁.hom i₂.hom, funext fun s => by
      cases s with
      | inl x => exact congrFun i₁.comm x
      | inr x => exact congrFun i₂.comm x⟩
  obtain ⟨fromQ, ⟨hf1, hf2⟩, _⟩ := hcop.universal S j₁ j₂
  have hto_from : SliceHom.comp toQ fromQ = SliceHom.id Q := by
    obtain ⟨_, _, huniq⟩ := hcop.universal Q i₁ i₂
    have h1 : SliceHom.comp (SliceHom.comp toQ fromQ) i₁ = i₁ := by
      apply SliceHom.ext; funext x
      have := congrFun (congrArg SliceHom.hom hf1) x
      dsimp only [SliceHom.comp, setCat] at this ⊢
      rw [this]; rfl
    have h2 : SliceHom.comp (SliceHom.comp toQ fromQ) i₂ = i₂ := by
      apply SliceHom.ext; funext x
      have := congrFun (congrArg SliceHom.hom hf2) x
      dsimp only [SliceHom.comp, setCat] at this ⊢
      rw [this]; rfl
    exact (huniq _ h1 h2).trans (huniq (SliceHom.id Q) rfl rfl).symm
  intro e
  let A := pbObj e.hom X₁
  let B := pbObj e.hom X₂
  let AB : SliceObj setCat e.dom := ⟨A.dom ⊕ B.dom, Sum.elim A.hom B.hom⟩
  let eQ : setCat.Hom AB.dom (pbObj e.hom Q).dom := fun s =>
    match s with
    | Sum.inl p => ⟨(i₁.hom p.1.1, p.1.2), (congrFun i₁.comm p.1.1).trans p.2⟩
    | Sum.inr p => ⟨(i₂.hom p.1.1, p.1.2), (congrFun i₂.comm p.1.1).trans p.2⟩
  let eQinv : setCat.Hom (pbObj e.hom Q).dom AB.dom := fun p =>
    match h : fromQ.hom p.1.1 with
    | Sum.inl x => Sum.inl ⟨(x, p.1.2), by
        have hc : S.hom (fromQ.hom p.1.1) = Q.hom p.1.1 := congrFun fromQ.comm p.1.1
        rw [h] at hc; exact hc.trans p.2⟩
    | Sum.inr x => Sum.inr ⟨(x, p.1.2), by
        have hc : S.hom (fromQ.hom p.1.1) = Q.hom p.1.1 := congrFun fromQ.comm p.1.1
        rw [h] at hc; exact hc.trans p.2⟩
  refine extVKBinCoprod_of_iso (Q' := AB)
    (i₁' := (⟨Sum.inl, rfl⟩ : SliceHom A AB))
    (i₂' := (⟨Sum.inr, rfl⟩ : SliceHom B AB))
    eQ eQinv ?_ ?_
    (fun x => x) (fun x => x) rfl rfl
    (fun x => x) (fun x => x) rfl rfl
    rfl rfl (setCat_sum_extVK A B)
  · funext s
    cases s with
    | inl p =>
      dsimp only [setCat, eQ, eQinv]
      have h : fromQ.hom (i₁.hom p.1.1) = Sum.inl p.1.1 := congrFun (congrArg SliceHom.hom hf1) p.1.1
      split
      · rename_i x hx
        have := Sum.inl.inj (hx.symm.trans h); subst this; rfl
      · rename_i x hx; cases (hx.symm.trans h)
    | inr p =>
      dsimp only [setCat, eQ, eQinv]
      have h : fromQ.hom (i₂.hom p.1.1) = Sum.inr p.1.1 := congrFun (congrArg SliceHom.hom hf2) p.1.1
      split
      · rename_i x hx; cases (hx.symm.trans h)
      · rename_i x hx
        have := Sum.inr.inj (hx.symm.trans h); subst this; rfl
  · funext p
    have htf : toQ.hom (fromQ.hom p.1.1) = p.1.1 := congrFun (congrArg SliceHom.hom hto_from) p.1.1
    have hmain : ∀ (s : X₁.dom ⊕ X₂.dom) (hs : fromQ.hom p.1.1 = s),
        eQ (eQinv p) = p := by
      intro s hs
      cases s with
      | inl x =>
        have heqi : eQinv p = Sum.inl ⟨(x, p.1.2), by
            have hc : S.hom (fromQ.hom p.1.1) = Q.hom p.1.1 := congrFun fromQ.comm p.1.1
            rw [hs] at hc; exact hc.trans p.2⟩ := by
          dsimp only [eQinv]; split
          · rename_i x' hx'; have := Sum.inl.inj (hx'.symm.trans hs); subst this; rfl
          · rename_i x' hx'; cases (hx'.symm.trans hs)
        rw [heqi]
        rw [hs] at htf
        exact Subtype.ext (Prod.ext htf rfl)
      | inr x =>
        have heqi : eQinv p = Sum.inr ⟨(x, p.1.2), by
            have hc : S.hom (fromQ.hom p.1.1) = Q.hom p.1.1 := congrFun fromQ.comm p.1.1
            rw [hs] at hc; exact hc.trans p.2⟩ := by
          dsimp only [eQinv]; split
          · rename_i x' hx'; cases (hx'.symm.trans hs)
          · rename_i x' hx'; have := Sum.inr.inj (hx'.symm.trans hs); subst this; rfl
        rw [heqi]
        rw [hs] at htf
        exact Subtype.ext (Prod.ext htf rfl)
    exact hmain (fromQ.hom p.1.1) rfl

/-- Helper: in `setCat`, a coequalizer `q : G0 -> Q` of an internal equivalence relation `G`
is surjective and has `G` as its kernel pair. -/
theorem setCat_coeq_surj_and_ker {c : setCat.Obj} (G : InternalGroupoid setCat c)
    (Q : SliceObj setCat c) (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q) :
    (∀ z : Q.dom, ∃ x : G.G0.dom, q.hom x = z) ∧
    (∀ x₁ x₂ : G.G0.dom, q.hom x₁ = q.hom x₂ →
      ∃ r : G.G1.dom, G.src.hom r = x₁ ∧ G.tgt.hom r = x₂) := by
  have hsurj : ∀ z : Q.dom, ∃ x : G.G0.dom, q.hom x = z := by
    let R : (Q.dom ⊕ Q.dom) → (Q.dom ⊕ Q.dom) → Prop :=
      fun s₁ s₂ => ∃ x : G.G0.dom,
        (s₁ = Sum.inl (q.hom x) ∧ s₂ = Sum.inr (q.hom x))
    let T : SliceObj setCat c :=
      ⟨Quot R, Quot.lift (Sum.elim Q.hom Q.hom) (by
        intro s₁ s₂ ⟨x, h1, h2⟩; subst h1; subst h2; rfl)⟩
    let v₁ : SliceHom Q T := ⟨fun z => Quot.mk R (Sum.inl z), rfl⟩
    let v₂ : SliceHom Q T := ⟨fun z => Quot.mk R (Sum.inr z), rfl⟩
    have hv12 : SliceHom.comp v₁ q = SliceHom.comp v₂ q := by
      apply SliceHom.ext; funext x
      exact Quot.sound ⟨x, rfl, rfl⟩
    have hcoeq_u : SliceHom.comp (SliceHom.comp v₁ q) G.src = SliceHom.comp (SliceHom.comp v₁ q) G.tgt := by
      apply SliceHom.ext; funext r
      exact congrArg v₁.hom (congrFun (congrArg SliceHom.hom hq.coeq) r)
    obtain ⟨v, _, hvuniq⟩ := hq.universal T (SliceHom.comp v₁ q) hcoeq_u
    have heq : v₁ = v₂ := (hvuniq v₁ rfl).trans (hvuniq v₂ hv12.symm).symm
    intro z
    have hqz : Quot.mk R (Sum.inl z) = Quot.mk R (Sum.inr z) :=
      congrFun (congrArg SliceHom.hom heq) z
    refine Classical.byContradiction fun hno => ?_
    let f : (Q.dom ⊕ Q.dom) → Prop := fun s =>
      match s with
      | Sum.inl w => w = z
      | Sum.inr _ => False
    have hf : ∀ s₁ s₂, R s₁ s₂ → f s₁ = f s₂ := by
      intro s₁ s₂ ⟨x, h1, h2⟩; subst h1; subst h2
      apply propext
      constructor
      · intro hx; exact False.elim (hno ⟨x, hx⟩)
      · intro hf0; exact False.elim hf0
    have hres : f (Sum.inl z) = f (Sum.inr z) := congrArg (Quot.lift f hf) hqz
    have htrue : f (Sum.inl z) := rfl
    rw [hres] at htrue
    exact htrue
  have hker : ∀ x₁ x₂ : G.G0.dom, q.hom x₁ = q.hom x₂ →
      ∃ r : G.G1.dom, G.src.hom r = x₁ ∧ G.tgt.hom r = x₂ := by
    let E : G.G0.dom → G.G0.dom → Prop := fun x₁ x₂ =>
      ∃ r : G.G1.dom, G.src.hom r = x₁ ∧ G.tgt.hom r = x₂
    have hE_refl : ∀ x, E x x := fun x =>
      ⟨G.refl.hom x, congrFun (congrArg SliceHom.hom G.src_refl) x,
        congrFun (congrArg SliceHom.hom G.tgt_refl) x⟩
    have hE_symm : ∀ x y, E x y → E y x := fun x y ⟨r, hs, ht⟩ =>
      ⟨G.symm.hom r,
        (congrFun (congrArg SliceHom.hom G.src_symm) r).trans ht,
        (congrFun (congrArg SliceHom.hom G.tgt_symm) r).trans hs⟩
    have hE_trans : ∀ x y z, E x y → E y z → E x z := fun x y z ⟨r1, hs1, ht1⟩ ⟨r2, hs2, ht2⟩ =>
      ⟨G.trans ⟨(r1, r2), ht1.trans hs2.symm⟩,
        (congrFun G.src_trans ⟨(r1, r2), ht1.trans hs2.symm⟩).trans hs1,
        (congrFun G.tgt_trans ⟨(r1, r2), ht1.trans hs2.symm⟩).trans ht2⟩
    let T : SliceObj setCat c :=
      ⟨Quot E, Quot.lift G.G0.hom (by
        intro x₁ x₂ ⟨r, hs, ht⟩
        have h1 : G.G0.hom (G.src.hom r) = G.G1.hom r := congrFun G.src.comm r
        have h2 : G.G0.hom (G.tgt.hom r) = G.G1.hom r := congrFun G.tgt.comm r
        rw [← hs, ← ht]; exact h1.trans h2.symm)⟩
    let u : SliceHom G.G0 T := ⟨Quot.mk E, rfl⟩
    have hu : SliceHom.comp u G.src = SliceHom.comp u G.tgt := by
      apply SliceHom.ext; funext r
      exact Quot.sound ⟨r, rfl, rfl⟩
    obtain ⟨v, hv, _⟩ := hq.universal T u hu
    intro x₁ x₂ hqeq
    have hmk : Quot.mk E x₁ = Quot.mk E x₂ := by
      have h1 : v.hom (q.hom x₁) = Quot.mk E x₁ := congrFun (congrArg SliceHom.hom hv) x₁
      have h2 : v.hom (q.hom x₂) = Quot.mk E x₂ := congrFun (congrArg SliceHom.hom hv) x₂
      rw [← h1, ← h2, hqeq]
    have hlift : ∀ y₁ y₂, E y₁ y₂ → E x₁ y₁ = E x₁ y₂ := fun y₁ y₂ hy =>
      propext ⟨fun h => hE_trans x₁ y₁ y₂ h hy, fun h => hE_trans x₁ y₂ y₁ h (hE_symm y₁ y₂ hy)⟩
    have hres : E x₁ x₁ = E x₁ x₂ := congrArg (Quot.lift (E x₁) hlift) hmk
    have h1 : E x₁ x₁ := hE_refl x₁
    rw [hres] at h1
    exact h1
  exact ⟨hsurj, hker⟩

/-- Helper: in `setCat`, any surjective slice map `q : G0 -> Q` whose kernel pair is an
internal equivalence relation `G` is externally van Kampen. -/
theorem setCat_equivRel_extVK {c : setCat.Obj} (G : InternalGroupoid setCat c)
    (Q : SliceObj setCat c) (q : SliceHom G.G0 Q)
    (hcoeq : SliceHom.comp q G.src = SliceHom.comp q G.tgt)
    (heqrel : IsEquivRel G)
    (hsurj : ∀ z : Q.dom, ∃ x : G.G0.dom, q.hom x = z)
    (hker : ∀ x₁ x₂ : G.G0.dom, q.hom x₁ = q.hom x₂ →
      ∃ r : G.G1.dom, G.src.hom r = x₁ ∧ G.tgt.hom r = x₂) :
    IsExtVKGroupoidQuot G q hcoeq := by
  have huniq_rel : ∀ r₁ r₂ : G.G1.dom,
      G.src.hom r₁ = G.src.hom r₂ → G.tgt.hom r₁ = G.tgt.hom r₂ → r₁ = r₂ := by
    intro r₁ r₂ hs ht
    have h := heqrel (W := Unit) (fun _ => r₁) (fun _ => r₂)
      (funext fun _ => hs) (funext fun _ => ht)
    exact congrFun h ()
  have htheta_eq : ∀ (D : DescObj G) (y : D.obj.dom) {r₁ r₂ : G.G1.dom}
      (hr : r₁ = r₂) (h1 : D.obj.hom y = G.src.hom r₁) (h2 : D.obj.hom y = G.src.hom r₂),
      (D.theta.toHom.hom ⟨(y, r₁), h1⟩).1.1 = (D.theta.toHom.hom ⟨(y, r₂), h2⟩).1.1 := by
    intro D y r₁ r₂ hr h1 h2
    subst hr; rfl
  have htheta_src : ∀ (D : DescObj G) (y : D.obj.dom) (r : G.G1.dom)
      (hy : D.obj.hom y = G.src.hom r),
      D.obj.hom (D.theta.toHom.hom ⟨(y, r), hy⟩).1.1 = G.tgt.hom r := by
    intro D y r hy
    have h1 := (D.theta.toHom.hom ⟨(y, r), hy⟩).2
    have h2 : (D.theta.toHom.hom ⟨(y, r), hy⟩).1.2 = r :=
      congrFun D.theta.toHom.comm ⟨(y, r), hy⟩
    exact h1.trans (congrArg G.tgt.hom h2)
  have htheta_refl : ∀ (D : DescObj G) (y : D.obj.dom),
      (D.theta.toHom.hom ⟨(y, G.refl.hom (D.obj.hom y)),
        (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y)).symm⟩).1.1 = y := by
    intro D y
    exact congrFun D.unit_cond y
  have htheta_comp : ∀ (D : DescObj G) (y : D.obj.dom) (a b : G.G1.dom)
      (hba : G.tgt.hom a = G.src.hom b) (hya : D.obj.hom y = G.src.hom a),
      (D.theta.toHom.hom
        ⟨((D.theta.toHom.hom ⟨(y, a), hya⟩).1.1, b),
          (htheta_src D y a hya).trans hba⟩).1.1 =
      (D.theta.toHom.hom
        ⟨(y, G.trans ⟨(a, b), hba⟩),
          hya.trans (congrFun G.src_trans ⟨(a, b), hba⟩).symm⟩).1.1 := by
    intro D y a b hba hya
    have hc := D.cocycle_cond (W := Unit) (fun _ => a) (fun _ => b)
      (funext fun _ => hba) (fun _ => y) (funext fun _ => hya)
    exact congrFun hc ()
  constructor
  · intro D
    let S : D.obj.dom → D.obj.dom → Prop := fun y₁ y₂ =>
      ∃ (r : G.G1.dom) (hy : D.obj.hom y₁ = G.src.hom r),
        (D.theta.toHom.hom ⟨(y₁, r), hy⟩).1.1 = y₂
    have hS_refl : ∀ y, S y y := fun y =>
      ⟨G.refl.hom (D.obj.hom y),
        (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y)).symm,
        htheta_refl D y⟩
    have hS_trans : ∀ y₁ y₂ y₃, S y₁ y₂ → S y₂ y₃ → S y₁ y₃ := by
      intro y₁ y₂ y₃ ⟨a, hya, ha⟩ ⟨b, hyb, hb⟩
      have hba : G.tgt.hom a = G.src.hom b := by
        rw [← htheta_src D y₁ a hya, ha, hyb]
      refine ⟨G.trans ⟨(a, b), hba⟩,
        hya.trans (congrFun G.src_trans ⟨(a, b), hba⟩).symm, ?_⟩
      rw [← htheta_comp D y₁ a b hba hya]
      cases ha
      exact hb
    have hS_symm : ∀ y₁ y₂, S y₁ y₂ → S y₂ y₁ := by
      intro y₁ y₂ ⟨a, hya, ha⟩
      let b := G.symm.hom a
      have hba : G.tgt.hom a = G.src.hom b :=
        (congrFun (congrArg SliceHom.hom G.src_symm) a).symm
      have hyb : D.obj.hom y₂ = G.src.hom b := by
        rw [← ha, htheta_src D y₁ a hya, hba]
      refine ⟨b, hyb, ?_⟩
      have hab_eq : G.trans ⟨(a, b), hba⟩ = G.refl.hom (D.obj.hom y₁) := by
        apply huniq_rel
        · exact (congrFun G.src_trans ⟨(a, b), hba⟩).trans
            (hya.symm.trans (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y₁)).symm)
        · exact (congrFun G.tgt_trans ⟨(a, b), hba⟩).trans
            ((congrFun (congrArg SliceHom.hom G.tgt_symm) a).trans
              (hya.symm.trans (congrFun (congrArg SliceHom.hom G.tgt_refl) (D.obj.hom y₁)).symm))
      have h1 := htheta_comp D y₁ a b hba hya
      have h2 := (htheta_eq D y₁ hab_eq
        (hya.trans (congrFun G.src_trans ⟨(a, b), hba⟩).symm)
        (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y₁)).symm).trans
        (htheta_refl D y₁)
      cases ha
      exact h1.trans h2
    have hS_q : ∀ y₁ y₂, S y₁ y₂ → q.hom (D.obj.hom y₁) = q.hom (D.obj.hom y₂) := by
      intro y₁ y₂ ⟨r, hy, hr⟩
      rw [hy, ← hr, htheta_src D y₁ r hy]
      exact congrFun (congrArg SliceHom.hom hcoeq) r
    have hQuot_S : ∀ y₁ y₂, Quot.mk S y₁ = Quot.mk S y₂ → S y₁ y₂ := by
      intro y₁ y₂ hmk
      have hlift : ∀ z₁ z₂, S z₁ z₂ → S y₁ z₁ = S y₁ z₂ := fun z₁ z₂ hz =>
        propext ⟨fun h => hS_trans y₁ z₁ z₂ h hz, fun h => hS_trans y₁ z₂ z₁ h (hS_symm z₁ z₂ hz)⟩
      have hres : S y₁ y₁ = S y₁ y₂ := congrArg (Quot.lift (S y₁) hlift) hmk
      have h1 : S y₁ y₁ := hS_refl y₁
      rw [hres] at h1
      exact h1
    have hS_inj : ∀ y₁ y₂, S y₁ y₂ → D.obj.hom y₁ = D.obj.hom y₂ → y₁ = y₂ := by
      intro y₁ y₂ ⟨r, hy, hr⟩ hdom
      have hr_eq : r = G.refl.hom (D.obj.hom y₁) := by
        apply huniq_rel
        · exact hy.symm.trans (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y₁)).symm
        · exact (htheta_src D y₁ r hy).symm.trans
            (hr.symm ▸ hdom.symm.trans (congrFun (congrArg SliceHom.hom G.tgt_refl) (D.obj.hom y₁)).symm)
      rw [← hr]
      exact (htheta_eq D y₁ hr_eq hy
        (congrFun (congrArg SliceHom.hom G.src_refl) (D.obj.hom y₁)).symm).trans
        (htheta_refl D y₁) |>.symm
    let Z : SliceObj setCat Q.dom :=
      ⟨Quot S, Quot.lift (fun y => q.hom (D.obj.hom y)) hS_q⟩
    let invH : SliceHom D.obj (pbObj q.hom Z) :=
      ⟨fun y => ⟨(Quot.mk S y, D.obj.hom y), rfl⟩, rfl⟩
    have hex : ∀ p : (pbObj q.hom Z).dom, ∃ y : D.obj.dom,
        Quot.mk S y = p.1.1 ∧ D.obj.hom y = p.1.2 := by
      intro p
      rcases p with ⟨⟨z, x⟩, hzx⟩
      rcases Quot.exists_rep z with ⟨y₀, hy₀⟩
      have hqeq : q.hom (D.obj.hom y₀) = q.hom x := by
        have : Z.hom (Quot.mk S y₀) = q.hom x := by rw [hy₀]; exact hzx
        exact this
      obtain ⟨r, hs, ht⟩ := hker (D.obj.hom y₀) x hqeq
      let y := (D.theta.toHom.hom ⟨(y₀, r), hs.symm⟩).1.1
      refine ⟨y, ?_, ?_⟩
      · exact (Quot.sound ⟨r, hs.symm, rfl⟩).symm.trans hy₀
      · exact (htheta_src D y₀ r hs.symm).trans ht
    let toH : SliceHom (pbObj q.hom Z) D.obj :=
      ⟨fun p => Classical.choose (hex p),
       funext fun p => (Classical.choose_spec (hex p)).2⟩
    have hinv_to : SliceHom.comp invH toH = SliceHom.id (pbObj q.hom Z) := by
      apply SliceHom.ext; funext p
      have hspec := Classical.choose_spec (hex p)
      exact Subtype.ext (Prod.ext hspec.1 hspec.2)
    have hto_inv : SliceHom.comp toH invH = SliceHom.id D.obj := by
      apply SliceHom.ext; funext y
      have hspec := Classical.choose_spec (hex (invH.hom y))
      exact hS_inj _ y (hQuot_S _ y hspec.1) hspec.2
    have hinv_comm : SliceHom.comp (descPullbackObj G q hcoeq Z).theta.toHom (pbHom G.src.hom invH) =
        SliceHom.comp (pbHom G.tgt.hom invH) D.theta.toHom := by
      apply SliceHom.ext; funext p
      rcases p with ⟨⟨y, r⟩, hy⟩
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · exact Quot.sound ⟨r, hy, rfl⟩
        · exact (htheta_src D y r hy).symm
      · exact (congrFun D.theta.toHom.comm ⟨(y, r), hy⟩).symm
    have hto_comm : SliceHom.comp D.theta.toHom (pbHom G.src.hom toH) =
        SliceHom.comp (pbHom G.tgt.hom toH) (descPullbackObj G q hcoeq Z).theta.toHom := by
      apply SliceHom.ext; funext p
      rcases p with ⟨⟨qpair, r⟩, hqr⟩
      have hqr' : D.obj.hom (toH.hom qpair) = G.src.hom r :=
        ((Classical.choose_spec (hex qpair)).2).trans hqr
      have h1 : (D.theta.toHom.hom ⟨(toH.hom qpair, r), hqr'⟩).1.1 =
          toH.hom ((descPullbackObj G q hcoeq Z).theta.toHom.hom ⟨(qpair, r), hqr⟩).1.1 := by
        apply hS_inj
        · have hspec1 := Classical.choose_spec (hex qpair)
          have hspec2 := Classical.choose_spec
            (hex ((descPullbackObj G q hcoeq Z).theta.toHom.hom ⟨(qpair, r), hqr⟩).1.1)
          apply hQuot_S
          calc Quot.mk S (D.theta.toHom.hom ⟨(toH.hom qpair, r), hqr'⟩).1.1
              = Quot.mk S (toH.hom qpair) := (Quot.sound ⟨r, hqr', rfl⟩).symm
            _ = qpair.1.1 := hspec1.1
            _ = Quot.mk S (toH.hom ((descPullbackObj G q hcoeq Z).theta.toHom.hom ⟨(qpair, r), hqr⟩).1.1) :=
                hspec2.1.symm
        · have hspec2 := Classical.choose_spec
            (hex ((descPullbackObj G q hcoeq Z).theta.toHom.hom ⟨(qpair, r), hqr⟩).1.1)
          exact (htheta_src D (toH.hom qpair) r hqr').trans hspec2.2.symm
      apply Subtype.ext; apply Prod.ext
      · exact h1
      · exact congrFun D.theta.toHom.comm ⟨(toH.hom qpair, r), hqr'⟩
    refine ⟨Z, ⟨{
      toHom := ⟨toH, hto_comm⟩
      invHom := ⟨invH, hinv_comm⟩
      inv_to := hinv_to
      to_inv := hto_inv
    }⟩⟩
  · intro Z₁ Z₂ d
    let uFun : Z₁.dom → Z₂.dom := fun z =>
      let x := Classical.choose (hsurj (Z₁.hom z))
      let hx := Classical.choose_spec (hsurj (Z₁.hom z))
      (d.hom.hom ⟨(z, x), hx.symm⟩).1.1
    have hd_indep : ∀ (z : Z₁.dom) (x₁ x₂ : G.G0.dom)
        (h1 : Z₁.hom z = q.hom x₁) (h2 : Z₁.hom z = q.hom x₂),
        (d.hom.hom ⟨(z, x₁), h1⟩).1.1 = (d.hom.hom ⟨(z, x₂), h2⟩).1.1 := by
      intro z x₁ x₂ h1 h2
      obtain ⟨r, hs, ht⟩ := hker x₁ x₂ (h1.symm.trans h2)
      have hc := congrFun (congrArg SliceHom.hom d.comm) ⟨(⟨(z, x₁), h1⟩, r), hs.symm⟩
      have hc1 := congrArg (fun p => p.1.1.1.1) hc
      dsimp only [SliceHom.comp, descPullbackObj, pbHom, pbObj, setCat] at hc1
      have hpair : (⟨(z, G.tgt.hom r),
          (h1.trans (congrArg q.hom hs.symm)).trans
            (congrFun (congrArg SliceHom.hom hcoeq) r)⟩ : (pbObj q.hom Z₁).dom) =
          ⟨(z, x₂), h2⟩ := Subtype.ext (Prod.ext rfl ht)
      rw [hpair] at hc1
      exact hc1
    let u : SliceHom Z₁ Z₂ :=
      ⟨uFun, funext fun z => by
        dsimp only [uFun]
        let x := Classical.choose (hsurj (Z₁.hom z))
        let hx := Classical.choose_spec (hsurj (Z₁.hom z))
        have h1 := (d.hom.hom ⟨(z, x), hx.symm⟩).2
        have h2 : (d.hom.hom ⟨(z, x), hx.symm⟩).1.2 = x :=
          congrFun d.hom.comm ⟨(z, x), hx.symm⟩
        exact h1.trans ((congrArg q.hom h2).trans hx)⟩
    refine ⟨u, ?_, ?_⟩
    · apply DescHom.ext; apply SliceHom.ext; funext p
      rcases p with ⟨⟨z, x⟩, hzx⟩
      apply Subtype.ext; apply Prod.ext
      · exact hd_indep z _ x (Classical.choose_spec (hsurj (Z₁.hom z))).symm hzx
      · exact (congrFun d.hom.comm ⟨(z, x), hzx⟩).symm
    · intro u' hu'
      apply SliceHom.ext; funext z
      let x := Classical.choose (hsurj (Z₁.hom z))
      let hx := Classical.choose_spec (hsurj (Z₁.hom z))
      have h := congrFun (congrArg (fun k => k.hom.hom) hu') ⟨(z, x), hx.symm⟩
      exact congrArg (fun p => p.1.1) h

theorem setCat_equivRel_intVK (c : setCat.Obj) (G : InternalGroupoid setCat c)
    (Q : SliceObj setCat c) (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q)
    (heqrel : IsEquivRel G) :
    IsIntVKGroupoidQuot G q hq.coeq := by
  obtain ⟨hsurj, hker⟩ := setCat_coeq_surj_and_ker G Q q hq
  intro e
  refine setCat_equivRel_extVK (pbGroupoid G e) (pbObj e.hom Q) (pbHom e.hom q) _ ?_ ?_ ?_
  · intro W a b hs ht
    apply funext; intro w
    have h1 : G.src.hom (a w).1.1 = G.src.hom (b w).1.1 := congrArg (fun k => (k w).1.1) hs
    have h2 : G.tgt.hom (a w).1.1 = G.tgt.hom (b w).1.1 := congrArg (fun k => (k w).1.1) ht
    have h3 : (a w).1.2 = (b w).1.2 := congrArg (fun k => (k w).1.2) hs
    have hmain := heqrel (W := Unit) (fun _ => (a w).1.1) (fun _ => (b w).1.1)
      (funext fun _ => h1) (funext fun _ => h2)
    exact Subtype.ext (Prod.ext (congrFun hmain ()) h3)
  · intro p
    rcases p with ⟨⟨z, y⟩, hzy⟩
    obtain ⟨x, hx⟩ := hsurj z
    refine ⟨⟨(x, y), ?_⟩, Subtype.ext (Prod.ext hx rfl)⟩
    have hc : Q.hom (q.hom x) = G.G0.hom x := congrFun q.comm x
    rw [hx] at hc
    exact hc.symm.trans hzy
  · intro p₁ p₂ hqeq
    rcases p₁ with ⟨⟨x₁, y₁⟩, h1⟩
    rcases p₂ with ⟨⟨x₂, y₂⟩, h2⟩
    have hqx : q.hom x₁ = q.hom x₂ := congrArg (fun p => p.1.1) hqeq
    have hy : y₁ = y₂ := congrArg (fun p => p.1.2) hqeq
    subst hy
    obtain ⟨r, hs, ht⟩ := hker x₁ x₂ hqx
    have hr : G.G1.hom r = e.hom y₁ := by
      have hc : G.G0.hom (G.src.hom r) = G.G1.hom r := congrFun G.src.comm r
      rw [hs] at hc
      exact hc.symm.trans h1
    exact ⟨⟨(r, y₁), hr⟩, Subtype.ext (Prod.ext hs rfl), Subtype.ext (Prod.ext ht rfl)⟩

/-- In `setCat`, a non-equivalence-relation internal groupoid (`B(Z/2)` over `Unit`)
has a coequalizer that fails to be internally van Kampen. -/
theorem setCat_groupoid_not_intVK :
    ∃ (c : setCat.Obj) (G : InternalGroupoid setCat c) (Q : SliceObj setCat c)
      (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q),
      ¬ IsIntVKGroupoidQuot G q hq.coeq := by
  let c : setCat.Obj := Unit
  let G0 : SliceObj setCat c := ⟨Unit, fun _ => ()⟩
  let G1 : SliceObj setCat c := ⟨Bool, fun _ => ()⟩
  let G : InternalGroupoid setCat c :=
    { G0 := G0
      G1 := G1
      src := ⟨fun _ => (), rfl⟩
      tgt := ⟨fun _ => (), rfl⟩
      refl := ⟨fun _ => false, rfl⟩
      symm := ⟨fun b => b, rfl⟩
      trans := fun p => xor p.1.1 p.1.2
      src_refl := rfl
      tgt_refl := rfl
      src_symm := rfl
      tgt_symm := rfl
      src_trans := rfl
      tgt_trans := rfl }
  let Q : SliceObj setCat c := G0
  let q : SliceHom G.G0 Q := SliceHom.id G0
  have hq : IsCoequalizer G Q q :=
    { coeq := rfl
      universal := fun T u _ => ⟨u, rfl, fun _ hv => hv⟩ }
  refine ⟨c, G, Q, q, hq, ?_⟩
  intro hint
  have hext := part2_groupoidQuot setCat c G Q q hq.coeq hint
  let D : DescObj G :=
    { obj := ⟨Bool, fun _ => ()⟩
      theta :=
        { toHom := ⟨fun p => ⟨(xor p.1.1 p.1.2, p.1.2), rfl⟩, rfl⟩
          invHom := ⟨fun p => ⟨(xor p.1.1 p.1.2, p.1.2), rfl⟩, rfl⟩
          inv_to := by
            apply SliceHom.ext; funext p
            rcases p with ⟨⟨b, g⟩, h⟩
            apply Subtype.ext; apply Prod.ext
            · cases b <;> cases g <;> rfl
            · rfl
          to_inv := by
            apply SliceHom.ext; funext p
            rcases p with ⟨⟨b, g⟩, h⟩
            apply Subtype.ext; apply Prod.ext
            · cases b <;> cases g <;> rfl
            · rfl }
      unit_cond := funext fun b => by
        change xor b false = b
        cases b <;> rfl
      cocycle_cond := fun {_} a b _ y _ => funext fun w => by
        change xor (xor (y w) (a w)) (b w) = xor (y w) (xor (a w) (b w))
        generalize y w = y0; generalize a w = a0; generalize b w = b0
        cases y0 <;> cases a0 <;> cases b0 <;> rfl }
  obtain ⟨Z, ⟨iso⟩⟩ := hext.1 D
  let p0 : (pbObj q.hom Z).dom := iso.invHom.hom.hom false
  have hcomm := congrFun (congrArg SliceHom.hom iso.toHom.comm) ⟨(p0, true), rfl⟩
  have h1 : xor (iso.toHom.hom.hom p0) true =
      iso.toHom.hom.hom ((descPullbackObj G q hq.coeq Z).theta.toHom.hom ⟨(p0, true), rfl⟩).1.1 :=
    congrArg (fun p => p.1.1) hcomm
  have hp0_eq : ((descPullbackObj G q hq.coeq Z).theta.toHom.hom ⟨(p0, true), rfl⟩).1.1 = p0 :=
    Subtype.ext (Prod.ext rfl rfl)
  rw [hp0_eq] at h1
  have htoinv : iso.toHom.hom.hom p0 = false :=
    congrFun (congrArg SliceHom.hom iso.to_inv) false
  rw [htoinv] at h1
  exact Bool.noConfusion h1

end SetModel

-- ============================================================================
-- Section 4: Posetal LCCC (2-element Boolean algebra) — Part (4a)
-- ============================================================================

section BoolAlgModel

/-- The 2-element Boolean algebra `{false ≤ true}` as a `PullbackCat`. -/
def boolAlgCat : PullbackCat where
  Obj := ULift Bool
  Hom a b := PLift (a.down = false ∨ b.down = true)
  id a := ⟨by cases a.down <;> simp⟩
  comp {a b c} g f := ⟨by
    cases ha : a.down
    · left; rfl
    · cases hb : b.down
      · rcases f.down with hf | hf <;> simp [ha, hb] at hf
      · rcases g.down with hg | hg
        · rw [hb] at hg; exact False.elim (Bool.noConfusion hg)
        · right; exact hg⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  pb {a b _} _ _ := ⟨a.down && b.down⟩
  pbFst {a b _} _ _ := ⟨by cases a.down <;> cases b.down <;> simp⟩
  pbSnd {a b _} _ _ := ⟨by cases a.down <;> cases b.down <;> simp⟩
  pbComm _ _ := rfl
  pbLift {a b _ w} _ _ h k _ := ⟨by
    cases hw : w.down
    · left; rfl
    · right
      rcases h.down with hh | hh
      · rw [hw] at hh; exact False.elim (Bool.noConfusion hh)
      · rcases k.down with hk | hk
        · rw [hw] at hk; exact False.elim (Bool.noConfusion hk)
        · rw [hh, hk]; rfl⟩
  pbLift_fst _ _ _ _ _ := rfl
  pbLift_snd _ _ _ _ _ := rfl
  pbLift_uniq _ _ _ _ _ _ _ _ := rfl

theorem boolAlgCat_isLCCC : IsLCCC boolAlgCat := by
  intro a b f
  refine ⟨{
    piObj := fun X =>
      ⟨⟨(!a.down || X.dom.down) && b.down⟩,
        ⟨by cases a.down <;> cases X.dom.down <;> cases b.down <;> simp⟩⟩
    toAdj := fun Y X h =>
      ⟨⟨by
        cases hy : Y.dom.down
        · left; rfl
        · right
          have hyb : b.down = true := by
            rcases Y.hom.down with h1 | h1
            · rw [hy] at h1; exact False.elim (Bool.noConfusion h1)
            · exact h1
          cases ha : a.down
          · change ((!false || X.dom.down) && b.down) = true
            rw [hyb]; rfl
          · have hax : X.dom.down = true := by
              rcases h.hom.down with h1 | h1
              · change (Y.dom.down && a.down) = false at h1
                rw [hy, ha] at h1
                exact False.elim (Bool.noConfusion h1)
              · exact h1
            change ((!true || X.dom.down) && b.down) = true
            rw [hax, hyb]; rfl⟩, rfl⟩
    fromAdj := fun Y X k =>
      ⟨⟨by
        cases ha : a.down
        · left; change (Y.dom.down && a.down) = false; rw [ha]; cases Y.dom.down <;> rfl
        · cases hy : Y.dom.down
          · left; change (Y.dom.down && a.down) = false; rw [hy]; rfl
          · right
            rcases k.hom.down with hk | hk
            · rw [hy] at hk; exact False.elim (Bool.noConfusion hk)
            · change ((!a.down || X.dom.down) && b.down) = true at hk
              rw [ha] at hk
              cases hx : X.dom.down
              · rw [hx] at hk; exact False.elim (Bool.noConfusion hk)
              · rfl⟩, rfl⟩
    from_to := fun _ _ _ => SliceHom.ext rfl
    to_from := fun _ _ _ => SliceHom.ext rfl
    nat_to := fun _ _ _ => SliceHom.ext rfl
  }⟩

theorem boolAlgCat_coprod_not_intVK :
    ∃ (c : boolAlgCat.Obj) (X₁ X₂ Q : SliceObj boolAlgCat c)
      (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q),
      IsBinCoprod X₁ X₂ Q i₁ i₂ ∧ ¬ IsIntVKBinCoprod i₁ i₂ := by
  let t : boolAlgCat.Obj := ⟨true⟩
  let f : boolAlgCat.Obj := ⟨false⟩
  let X : SliceObj boolAlgCat t := ⟨t, ⟨Or.inr rfl⟩⟩
  let i : SliceHom X X := SliceHom.id X
  refine ⟨t, X, X, X, i, i, ?_, ?_⟩
  · exact ⟨fun T u₁ _ => ⟨u₁, ⟨SliceHom.ext rfl, SliceHom.ext rfl⟩,
      fun u' _ _ => SliceHom.ext (by cases u'.hom; cases u₁.hom; rfl)⟩⟩
  · intro hint
    have hext := (part2_binCoprod boolAlgCat t X X X i i hint).1
    let Y₁ : SliceObj boolAlgCat t := ⟨f, ⟨Or.inl rfl⟩⟩
    let Y₂ : SliceObj boolAlgCat t := ⟨t, ⟨Or.inr rfl⟩⟩
    obtain ⟨Y, ⟨iso1⟩, ⟨iso2⟩⟩ := hext.1 Y₁ Y₂
    have h2 : (pbObj i.hom Y).dom.down = true := by
      rcases iso2.invHom.hom.down with h | h
      · exact False.elim (Bool.noConfusion h)
      · exact h
    have h1 : Y₁.dom.down = true := by
      rcases iso1.toHom.hom.down with h | h
      · rw [h2] at h; exact False.elim (Bool.noConfusion h)
      · exact h
    exact Bool.noConfusion h1

end BoolAlgModel

-- ============================================================================
-- Section 5: Extensive quasitopos LCCC `Sub(Set)` — Part (4b)
-- ============================================================================

section SubSetModel

/-- Objects of `Sub(Set)` (the extensive quasitopos of subobjects in `Set`, i.e.,
sets equipped with a predicate / subset). -/
def SubSetObj := Σ X : Type, X → Prop

/-- Morphisms in `Sub(Set)` are functions preserving the predicate. -/
def SubSetHom (A B : SubSetObj) := { f : A.1 → B.1 // ∀ x, A.2 x → B.2 (f x) }

/-- The category `Sub(Set)` as a `PullbackCat`. -/
def subSetCat : PullbackCat where
  Obj := SubSetObj
  Hom := SubSetHom
  id _ := ⟨fun x => x, fun _ hx => hx⟩
  comp g f := ⟨fun x => g.1 (f.1 x), fun x hx => g.2 _ (f.2 x hx)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  pb {a b _} f g := ⟨{ p : a.1 × b.1 // f.1 p.1 = g.1 p.2 }, fun p => a.2 p.1.1 ∧ b.2 p.1.2⟩
  pbFst _ _ := ⟨fun p => p.1.1, fun _ hp => hp.1⟩
  pbSnd _ _ := ⟨fun p => p.1.2, fun _ hp => hp.2⟩
  pbComm _ _ := Subtype.ext (funext fun p => p.2)
  pbLift _ _ h k hcomm :=
    ⟨fun w => ⟨(h.1 w, k.1 w), congrFun (congrArg Subtype.val hcomm) w⟩,
      fun w hw => ⟨h.2 w hw, k.2 w hw⟩⟩
  pbLift_fst _ _ _ _ _ := rfl
  pbLift_snd _ _ _ _ _ := rfl
  pbLift_uniq _ _ _ _ _ _ hm1 hm2 := Subtype.ext (funext fun w =>
    Subtype.ext (Prod.ext
      (congrFun (congrArg Subtype.val hm1) w)
      (congrFun (congrArg Subtype.val hm2) w)))

theorem subSetCat_isLCCC : IsLCCC subSetCat := by
  intro A B f
  refine ⟨{
    piObj := fun X =>
      ⟨⟨Σ b : B.1, ∀ a : A.1, b = f.1 a → { x : X.dom.1 // X.hom.1 x = a },
        fun s => B.2 s.1 ∧ ∀ (a : A.1) (h : s.1 = f.1 a), A.2 a → X.dom.2 (s.2 a h).1⟩,
       ⟨Sigma.fst, fun _ hs => hs.1⟩⟩
    toAdj := fun Y X h =>
      ⟨⟨fun y => ⟨Y.hom.1 y, fun a ha =>
          ⟨h.hom.1 ⟨(y, a), ha⟩,
            congrFun (congrArg Subtype.val h.comm) ⟨(y, a), ha⟩⟩⟩,
        fun y hy => ⟨Y.hom.2 y hy, fun a ha hAa => h.hom.2 ⟨(y, a), ha⟩ ⟨hy, hAa⟩⟩⟩,
       Subtype.ext rfl⟩
    fromAdj := fun Y X k =>
      ⟨⟨fun p => ((k.hom.1 p.1.1).2 p.1.2
          ((congrFun (congrArg Subtype.val k.comm) p.1.1).trans p.2)).1,
        fun p hp => (k.hom.2 p.1.1 hp.1).2 p.1.2 _ hp.2⟩,
       Subtype.ext (funext fun p => ((k.hom.1 p.1.1).2 p.1.2
         ((congrFun (congrArg Subtype.val k.comm) p.1.1).trans p.2)).2)⟩
    from_to := fun Y X h => by
      apply SliceHom.ext; apply Subtype.ext; funext p; rfl
    to_from := fun Y X k => by
      apply SliceHom.ext; apply Subtype.ext; funext y
      have hk : Y.hom.1 y = (k.hom.1 y).1 := (congrFun (congrArg Subtype.val k.comm) y).symm
      have hsigma : ∀ {b1 b2 : B.1} (hb : b1 = b2)
          (g1 : ∀ a : A.1, b1 = f.1 a → { x : X.dom.1 // X.hom.1 x = a })
          (g2 : ∀ a : A.1, b2 = f.1 a → { x : X.dom.1 // X.hom.1 x = a }),
          (∀ a h1 h2, (g1 a h1).1 = (g2 a h2).1) →
          (⟨b1, g1⟩ : Σ b : B.1, ∀ a : A.1, b = f.1 a → { x : X.dom.1 // X.hom.1 x = a }) = ⟨b2, g2⟩ := by
        rintro b _ rfl g1 g2 heq; congr 1; funext a ha; exact Subtype.ext (heq a ha ha)
      exact hsigma hk _ (k.hom.1 y).2 (fun a _ _ => rfl)
    nat_to := fun {Y₁ Y₂} u X h => by
      apply SliceHom.ext; apply Subtype.ext; funext y
      have hu : Y₂.hom.1 (u.hom.1 y) = Y₁.hom.1 y := congrFun (congrArg Subtype.val u.comm) y
      have hsigma : ∀ {b1 b2 : B.1} (hb : b1 = b2)
          (g1 : ∀ a : A.1, b1 = f.1 a → { x : X.dom.1 // X.hom.1 x = a })
          (g2 : ∀ a : A.1, b2 = f.1 a → { x : X.dom.1 // X.hom.1 x = a }),
          (∀ a h1 h2, (g1 a h1).1 = (g2 a h2).1) →
          (⟨b1, g1⟩ : Σ b : B.1, ∀ a : A.1, b = f.1 a → { x : X.dom.1 // X.hom.1 x = a }) = ⟨b2, g2⟩ := by
        rintro b _ rfl g1 g2 heq; congr 1; funext a ha; exact Subtype.ext (heq a ha ha)
      exact hsigma hu _ _ (fun a _ _ => rfl)
  }⟩

/-- Canonical binary coproduct `A ⊕ B` in `subSetCat / c` is externally van Kampen. -/
theorem subSetCat_sum_extVK {c : subSetCat.Obj} (A B : SliceObj subSetCat c) :
    IsExtVKBinCoprod
      (⟨⟨Sum.inl, fun _ hx => hx⟩, Subtype.ext rfl⟩ :
        SliceHom A ⟨⟨A.dom.1 ⊕ B.dom.1, Sum.elim A.dom.2 B.dom.2⟩,
          ⟨Sum.elim A.hom.1 B.hom.1, fun s hs => by cases s with
            | inl x => exact A.hom.2 x hs
            | inr x => exact B.hom.2 x hs⟩⟩)
      (⟨⟨Sum.inr, fun _ hx => hx⟩, Subtype.ext rfl⟩ :
        SliceHom B ⟨⟨A.dom.1 ⊕ B.dom.1, Sum.elim A.dom.2 B.dom.2⟩,
          ⟨Sum.elim A.hom.1 B.hom.1, fun s hs => by cases s with
            | inl x => exact A.hom.2 x hs
            | inr x => exact B.hom.2 x hs⟩⟩) := by
  constructor
  · intro Y₁ Y₂
    let Y : SliceObj subSetCat ⟨A.dom.1 ⊕ B.dom.1, Sum.elim A.dom.2 B.dom.2⟩ :=
      ⟨⟨Y₁.dom.1 ⊕ Y₂.dom.1, Sum.elim Y₁.dom.2 Y₂.dom.2⟩,
       ⟨Sum.elim (fun y => Sum.inl (Y₁.hom.1 y)) (fun y => Sum.inr (Y₂.hom.1 y)),
        fun s hs => by cases s with
          | inl y => exact Y₁.hom.2 y hs
          | inr y => exact Y₂.hom.2 y hs⟩⟩
    refine ⟨Y,
      ⟨{ toHom := ⟨⟨fun p => (match p with
            | ⟨(Sum.inl y, _), _⟩ => y
            | ⟨(Sum.inr _, _), h⟩ => nomatch h),
          fun p hp => by
            rcases p with ⟨⟨y | y, a⟩, h⟩
            · exact hp.1
            · cases h⟩,
          Subtype.ext (funext fun p => by
            rcases p with ⟨⟨y | y, a⟩, h⟩
            · exact Sum.inl.inj h
            · cases h)⟩
         invHom := ⟨⟨fun y => ⟨(Sum.inl y, Y₁.hom.1 y), rfl⟩,
          fun y hy => ⟨hy, Y₁.hom.2 y hy⟩⟩, Subtype.ext rfl⟩
         inv_to := by
           apply SliceHom.ext; apply Subtype.ext; funext p
           rcases p with ⟨⟨y | y, a⟩, h⟩
           · have ha : Y₁.hom.1 y = a := Sum.inl.inj h
             subst ha; rfl
           · cases h
         to_inv := by apply SliceHom.ext; apply Subtype.ext; funext y; rfl }⟩,
      ⟨{ toHom := ⟨⟨fun p => (match p with
            | ⟨(Sum.inr y, _), _⟩ => y
            | ⟨(Sum.inl _, _), h⟩ => nomatch h),
          fun p hp => by
            rcases p with ⟨⟨y | y, b⟩, h⟩
            · cases h
            · exact hp.1⟩,
          Subtype.ext (funext fun p => by
            rcases p with ⟨⟨y | y, b⟩, h⟩
            · cases h
            · exact Sum.inr.inj h)⟩
         invHom := ⟨⟨fun y => ⟨(Sum.inr y, Y₂.hom.1 y), rfl⟩,
          fun y hy => ⟨hy, Y₂.hom.2 y hy⟩⟩, Subtype.ext rfl⟩
         inv_to := by
           apply SliceHom.ext; apply Subtype.ext; funext p
           rcases p with ⟨⟨y | y, b⟩, h⟩
           · cases h
           · have hb : Y₂.hom.1 y = b := Sum.inr.inj h
             subst hb; rfl
         to_inv := by apply SliceHom.ext; apply Subtype.ext; funext y; rfl }⟩⟩
  · intro Y Y' u₁ u₂
    let uFun : Y.dom.1 → Y'.dom.1 := fun y =>
      match hy : Y.hom.1 y with
      | Sum.inl a => (u₁.hom.1 ⟨(y, a), hy⟩).1.1
      | Sum.inr b => (u₂.hom.1 ⟨(y, b), hy⟩).1.1
    have hu_inl : ∀ (y : Y.dom.1) (a : A.dom.1) (hy : Y.hom.1 y = Sum.inl a),
        uFun y = (u₁.hom.1 ⟨(y, a), hy⟩).1.1 := by
      intro y a hy
      dsimp only [uFun]
      split
      · rename_i a' ha'
        have ha : a' = a := Sum.inl.inj (ha'.symm.trans hy)
        subst ha; rfl
      · rename_i b' hb'; cases (hb'.symm.trans hy)
    have hu_inr : ∀ (y : Y.dom.1) (b : B.dom.1) (hy : Y.hom.1 y = Sum.inr b),
        uFun y = (u₂.hom.1 ⟨(y, b), hy⟩).1.1 := by
      intro y b hy
      dsimp only [uFun]
      split
      · rename_i a' ha'; cases (ha'.symm.trans hy)
      · rename_i b' hb'
        have hb : b' = b := Sum.inr.inj (hb'.symm.trans hy)
        subst hb; rfl
    let u : SliceHom Y Y' :=
      ⟨⟨uFun, fun y hyY => by
          cases hy : Y.hom.1 y with
          | inl a =>
            rw [hu_inl y a hy]
            have hAa : A.dom.2 a := by
              have h := Y.hom.2 y hyY; rw [hy] at h; exact h
            exact (u₁.hom.2 ⟨(y, a), hy⟩ ⟨hyY, hAa⟩).1
          | inr b =>
            rw [hu_inr y b hy]
            have hBb : B.dom.2 b := by
              have h := Y.hom.2 y hyY; rw [hy] at h; exact h
            exact (u₂.hom.2 ⟨(y, b), hy⟩ ⟨hyY, hBb⟩).1⟩,
       Subtype.ext (funext fun y => by
         cases hy : Y.hom.1 y with
         | inl a =>
           change Y'.hom.1 (uFun y) = Sum.inl a
           rw [hu_inl y a hy]
           have h1 := (u₁.hom.1 ⟨(y, a), hy⟩).2
           have h2 : (u₁.hom.1 ⟨(y, a), hy⟩).1.2 = a :=
             congrFun (congrArg Subtype.val u₁.comm) ⟨(y, a), hy⟩
           exact h1.trans (congrArg Sum.inl h2)
         | inr b =>
           change Y'.hom.1 (uFun y) = Sum.inr b
           rw [hu_inr y b hy]
           have h1 := (u₂.hom.1 ⟨(y, b), hy⟩).2
           have h2 : (u₂.hom.1 ⟨(y, b), hy⟩).1.2 = b :=
             congrFun (congrArg Subtype.val u₂.comm) ⟨(y, b), hy⟩
           exact h1.trans (congrArg Sum.inr h2))⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · apply SliceHom.ext; apply Subtype.ext; funext p
      rcases p with ⟨⟨y, a⟩, hy⟩
      apply Subtype.ext; apply Prod.ext
      · exact hu_inl y a hy
      · exact (congrFun (congrArg Subtype.val u₁.comm) ⟨(y, a), hy⟩).symm
    · apply SliceHom.ext; apply Subtype.ext; funext p
      rcases p with ⟨⟨y, b⟩, hy⟩
      apply Subtype.ext; apply Prod.ext
      · exact hu_inr y b hy
      · exact (congrFun (congrArg Subtype.val u₂.comm) ⟨(y, b), hy⟩).symm
    · intro u' hu1 hu2
      apply SliceHom.ext; apply Subtype.ext; funext y
      cases hy : Y.hom.1 y with
      | inl a =>
        have h := congrArg (fun k => (k.hom.1 ⟨(y, a), hy⟩).1.1) hu1
        exact h.trans (hu_inl y a hy).symm
      | inr b =>
        have h := congrArg (fun k => (k.hom.1 ⟨(y, b), hy⟩).1.1) hu2
        exact h.trans (hu_inr y b hy).symm

theorem subSetCat_binCoprod_intVK (c : subSetCat.Obj) (X₁ X₂ Q : SliceObj subSetCat c)
    (i₁ : SliceHom X₁ Q) (i₂ : SliceHom X₂ Q) (hcop : IsBinCoprod X₁ X₂ Q i₁ i₂) :
    IsIntVKBinCoprod i₁ i₂ := by
  let S : SliceObj subSetCat c :=
    ⟨⟨X₁.dom.1 ⊕ X₂.dom.1, Sum.elim X₁.dom.2 X₂.dom.2⟩,
     ⟨Sum.elim X₁.hom.1 X₂.hom.1, fun s hs => by cases s with
       | inl x => exact X₁.hom.2 x hs
       | inr x => exact X₂.hom.2 x hs⟩⟩
  let j₁ : SliceHom X₁ S := ⟨⟨Sum.inl, fun _ hx => hx⟩, Subtype.ext rfl⟩
  let j₂ : SliceHom X₂ S := ⟨⟨Sum.inr, fun _ hx => hx⟩, Subtype.ext rfl⟩
  let toQ : SliceHom S Q :=
    ⟨⟨Sum.elim i₁.hom.1 i₂.hom.1, fun s hs => by cases s with
      | inl x => exact i₁.hom.2 x hs
      | inr x => exact i₂.hom.2 x hs⟩,
     Subtype.ext (funext fun s => by cases s with
      | inl x => exact congrFun (congrArg Subtype.val i₁.comm) x
      | inr x => exact congrFun (congrArg Subtype.val i₂.comm) x)⟩
  obtain ⟨fromQ, ⟨hf1, hf2⟩, _⟩ := hcop.universal S j₁ j₂
  have hto_from : SliceHom.comp toQ fromQ = SliceHom.id Q := by
    obtain ⟨_, _, huniq⟩ := hcop.universal Q i₁ i₂
    have h1 : SliceHom.comp (SliceHom.comp toQ fromQ) i₁ = i₁ := by
      apply SliceHom.ext; apply Subtype.ext; funext x
      have := congrFun (congrArg (fun k => k.hom.1) hf1) x
      dsimp only [SliceHom.comp, subSetCat] at this ⊢
      rw [this]; rfl
    have h2 : SliceHom.comp (SliceHom.comp toQ fromQ) i₂ = i₂ := by
      apply SliceHom.ext; apply Subtype.ext; funext x
      have := congrFun (congrArg (fun k => k.hom.1) hf2) x
      dsimp only [SliceHom.comp, subSetCat] at this ⊢
      rw [this]; rfl
    exact (huniq _ h1 h2).trans (huniq (SliceHom.id Q) rfl rfl).symm
  intro e
  let A := pbObj e.hom X₁
  let B := pbObj e.hom X₂
  let AB : SliceObj subSetCat e.dom :=
    ⟨⟨A.dom.1 ⊕ B.dom.1, Sum.elim A.dom.2 B.dom.2⟩,
     ⟨Sum.elim A.hom.1 B.hom.1, fun s hs => by cases s with
       | inl p => exact A.hom.2 p hs
       | inr p => exact B.hom.2 p hs⟩⟩
  let eQ : subSetCat.Hom AB.dom (pbObj e.hom Q).dom :=
    ⟨fun s => match s with
      | Sum.inl p => ⟨(i₁.hom.1 p.1.1, p.1.2), (congrFun (congrArg Subtype.val i₁.comm) p.1.1).trans p.2⟩
      | Sum.inr p => ⟨(i₂.hom.1 p.1.1, p.1.2), (congrFun (congrArg Subtype.val i₂.comm) p.1.1).trans p.2⟩,
     fun s hs => by cases s with
      | inl p => exact ⟨i₁.hom.2 p.1.1 hs.1, hs.2⟩
      | inr p => exact ⟨i₂.hom.2 p.1.1 hs.1, hs.2⟩⟩
  let eQinvFun : (pbObj e.hom Q).dom.1 → AB.dom.1 := fun p =>
    match h : fromQ.hom.1 p.1.1 with
    | Sum.inl x => Sum.inl ⟨(x, p.1.2), by
        have hc : S.hom.1 (fromQ.hom.1 p.1.1) = Q.hom.1 p.1.1 :=
          congrFun (congrArg Subtype.val fromQ.comm) p.1.1
        rw [h] at hc; exact hc.trans p.2⟩
    | Sum.inr x => Sum.inr ⟨(x, p.1.2), by
        have hc : S.hom.1 (fromQ.hom.1 p.1.1) = Q.hom.1 p.1.1 :=
          congrFun (congrArg Subtype.val fromQ.comm) p.1.1
        rw [h] at hc; exact hc.trans p.2⟩
  let eQinv : subSetCat.Hom (pbObj e.hom Q).dom AB.dom :=
    ⟨eQinvFun, fun p hp => by
      have hS := fromQ.hom.2 p.1.1 hp.1
      dsimp only [eQinvFun]
      split
      · rename_i x hx
        rw [hx] at hS; exact ⟨hS, hp.2⟩
      · rename_i x hx
        rw [hx] at hS; exact ⟨hS, hp.2⟩⟩
  refine extVKBinCoprod_of_iso (Q' := AB)
    (i₁' := (⟨⟨Sum.inl, fun _ hx => hx⟩, Subtype.ext rfl⟩ : SliceHom A AB))
    (i₂' := (⟨⟨Sum.inr, fun _ hx => hx⟩, Subtype.ext rfl⟩ : SliceHom B AB))
    eQ eQinv ?_ ?_
    (subSetCat.id _) (subSetCat.id _) rfl rfl
    (subSetCat.id _) (subSetCat.id _) rfl rfl
    rfl rfl (subSetCat_sum_extVK A B)
  · apply Subtype.ext; funext s
    cases s with
    | inl p =>
      dsimp only [subSetCat, eQ, eQinv, eQinvFun]
      have h : fromQ.hom.1 (i₁.hom.1 p.1.1) = Sum.inl p.1.1 :=
        congrFun (congrArg (fun k => k.hom.1) hf1) p.1.1
      split
      · rename_i x hx
        have := Sum.inl.inj (hx.symm.trans h); subst this; rfl
      · rename_i x hx; cases (hx.symm.trans h)
    | inr p =>
      dsimp only [subSetCat, eQ, eQinv, eQinvFun]
      have h : fromQ.hom.1 (i₂.hom.1 p.1.1) = Sum.inr p.1.1 :=
        congrFun (congrArg (fun k => k.hom.1) hf2) p.1.1
      split
      · rename_i x hx; cases (hx.symm.trans h)
      · rename_i x hx
        have := Sum.inr.inj (hx.symm.trans h); subst this; rfl
  · apply Subtype.ext; funext p
    have htf : toQ.hom.1 (fromQ.hom.1 p.1.1) = p.1.1 :=
      congrFun (congrArg (fun k => k.hom.1) hto_from) p.1.1
    have hmain : ∀ (s : X₁.dom.1 ⊕ X₂.dom.1) (hs : fromQ.hom.1 p.1.1 = s),
        eQ.1 (eQinvFun p) = p := by
      intro s hs
      cases s with
      | inl x =>
        have heqi : eQinvFun p = Sum.inl ⟨(x, p.1.2), by
            have hc : S.hom.1 (fromQ.hom.1 p.1.1) = Q.hom.1 p.1.1 :=
              congrFun (congrArg Subtype.val fromQ.comm) p.1.1
            rw [hs] at hc; exact hc.trans p.2⟩ := by
          dsimp only [eQinvFun]; split
          · rename_i x' hx'; have := Sum.inl.inj (hx'.symm.trans hs); subst this; rfl
          · rename_i x' hx'; cases (hx'.symm.trans hs)
        rw [heqi]
        rw [hs] at htf
        exact Subtype.ext (Prod.ext htf rfl)
      | inr x =>
        have heqi : eQinvFun p = Sum.inr ⟨(x, p.1.2), by
            have hc : S.hom.1 (fromQ.hom.1 p.1.1) = Q.hom.1 p.1.1 :=
              congrFun (congrArg Subtype.val fromQ.comm) p.1.1
            rw [hs] at hc; exact hc.trans p.2⟩ := by
          dsimp only [eQinvFun]; split
          · rename_i x' hx'; cases (hx'.symm.trans hs)
          · rename_i x' hx'; have := Sum.inr.inj (hx'.symm.trans hs); subst this; rfl
        rw [heqi]
        rw [hs] at htf
        exact Subtype.ext (Prod.ext htf rfl)
    exact hmain (fromQ.hom.1 p.1.1) rfl

/-- In `subSetCat`, an internal equivalence relation `G` on `(Bool, True)` with
`G1 = (Bool × Bool, fun p => p.1 = p.2)` has coequalizer `(Unit, True)` which
fails to be internally van Kampen. -/
theorem subSetCat_equivRel_not_intVK :
    ∃ (c : subSetCat.Obj) (G : InternalGroupoid subSetCat c) (Q : SliceObj subSetCat c)
      (q : SliceHom G.G0 Q) (hq : IsCoequalizer G Q q),
      IsEquivRel G ∧ ¬ IsIntVKGroupoidQuot G q hq.coeq := by
  let c : subSetCat.Obj := ⟨Unit, fun _ => True⟩
  let G0 : SliceObj subSetCat c := ⟨⟨Bool, fun _ => True⟩, ⟨fun _ => (), fun _ _ => trivial⟩⟩
  let G1 : SliceObj subSetCat c :=
    ⟨⟨Bool × Bool, fun p => p.1 = p.2⟩, ⟨fun _ => (), fun _ _ => trivial⟩⟩
  let G : InternalGroupoid subSetCat c :=
    { G0 := G0
      G1 := G1
      src := ⟨⟨Prod.fst, fun _ _ => trivial⟩, Subtype.ext rfl⟩
      tgt := ⟨⟨Prod.snd, fun _ _ => trivial⟩, Subtype.ext rfl⟩
      refl := ⟨⟨fun b => (b, b), fun _ _ => rfl⟩, Subtype.ext rfl⟩
      symm := ⟨⟨fun p => (p.2, p.1), fun _ h => h.symm⟩, Subtype.ext rfl⟩
      trans := ⟨fun p => (p.1.1.1, p.1.2.2), fun p ⟨h1, h2⟩ => h1.trans (p.2.trans h2)⟩
      src_refl := SliceHom.ext (Subtype.ext rfl)
      tgt_refl := SliceHom.ext (Subtype.ext rfl)
      src_symm := SliceHom.ext (Subtype.ext rfl)
      tgt_symm := SliceHom.ext (Subtype.ext rfl)
      src_trans := Subtype.ext rfl
      tgt_trans := Subtype.ext rfl }
  let Q : SliceObj subSetCat c := ⟨c, ⟨fun _ => (), fun _ _ => trivial⟩⟩
  let q : SliceHom G.G0 Q := ⟨⟨fun _ => (), fun _ _ => trivial⟩, Subtype.ext rfl⟩
  have hq : IsCoequalizer G Q q :=
    { coeq := SliceHom.ext (Subtype.ext rfl)
      universal := fun T u hu => by
        have htf : u.hom.1 false = u.hom.1 true :=
          congrFun (congrArg (fun k => k.hom.1) hu) (false, true)
        refine ⟨⟨⟨fun _ => u.hom.1 true, fun _ _ => u.hom.2 true trivial⟩,
            Subtype.ext (funext fun _ => congrFun (congrArg Subtype.val u.comm) true)⟩,
          ?_, ?_⟩
        · apply SliceHom.ext; apply Subtype.ext; funext b
          cases b
          · exact htf.symm
          · rfl
        · intro v' hv'
          apply SliceHom.ext; apply Subtype.ext; funext u0
          cases u0
          exact congrFun (congrArg (fun k => k.hom.1) hv') true }
  have heqrel : IsEquivRel G := by
    intro W a b hs ht
    apply Subtype.ext; funext w
    exact Prod.ext
      (congrFun (congrArg Subtype.val hs) w)
      (congrFun (congrArg Subtype.val ht) w)
  refine ⟨c, G, Q, q, hq, heqrel, ?_⟩
  intro hint
  have hext := part2_groupoidQuot subSetCat c G Q q hq.coeq hint
  let D : DescObj G :=
    { obj := ⟨⟨Bool, fun b => b = true⟩, ⟨fun b => b, fun _ _ => trivial⟩⟩
      theta :=
        { toHom := ⟨⟨fun p => ⟨(p.1.2.2, p.1.2), rfl⟩,
            fun p ⟨h1, h2⟩ => ⟨h2.symm.trans (p.2.symm.trans h1), h2⟩⟩, Subtype.ext rfl⟩
          invHom := ⟨⟨fun p => ⟨(p.1.2.1, p.1.2), rfl⟩,
            fun p ⟨h1, h2⟩ => ⟨h2.trans (p.2.symm.trans h1), h2⟩⟩, Subtype.ext rfl⟩
          inv_to := by
            apply SliceHom.ext; apply Subtype.ext; funext p
            exact Subtype.ext (Prod.ext p.2.symm rfl)
          to_inv := by
            apply SliceHom.ext; apply Subtype.ext; funext p
            exact Subtype.ext (Prod.ext p.2.symm rfl) }
      unit_cond := Subtype.ext rfl
      cocycle_cond := fun {_} _ _ _ _ _ => Subtype.ext rfl }
  obtain ⟨Z, ⟨iso⟩⟩ := hext.1 D
  let p_true := iso.invHom.hom.hom.1 true
  have hZ : Z.dom.2 p_true.1.1 := (iso.invHom.hom.hom.2 true rfl).1
  let p_false : (pbObj q.hom Z).dom.1 := ⟨(p_true.1.1, false), rfl⟩
  have hp_false : (pbObj q.hom Z).dom.2 p_false := ⟨hZ, trivial⟩
  have hval_true : iso.toHom.hom.hom.1 p_false = true := iso.toHom.hom.hom.2 p_false hp_false
  have hval_false : iso.toHom.hom.hom.1 p_false = false :=
    congrFun (congrArg Subtype.val iso.toHom.hom.comm) p_false
  exact Bool.noConfusion (hval_true.symm.trans hval_false)

end SubSetModel


end OMA.P_mo_303098

theorem OMA.solution : type_of% @OMA.S_mo_303098.main :=
  ⟨OMA.P_mo_303098.part1_indexedCoprod,
   OMA.P_mo_303098.part2_binCoprod,
   OMA.P_mo_303098.part2_groupoidQuot,
   ⟨OMA.P_mo_303098.setCat,
    OMA.P_mo_303098.setCat_isLCCC,
    OMA.P_mo_303098.setCat_binCoprod_intVK,
    OMA.P_mo_303098.setCat_equivRel_intVK,
    OMA.P_mo_303098.setCat_groupoid_not_intVK⟩,
   ⟨OMA.P_mo_303098.boolAlgCat,
    OMA.P_mo_303098.boolAlgCat_isLCCC,
    OMA.P_mo_303098.boolAlgCat_coprod_not_intVK⟩,
   ⟨OMA.P_mo_303098.subSetCat,
    OMA.P_mo_303098.subSetCat_isLCCC,
    OMA.P_mo_303098.subSetCat_binCoprod_intVK,
    OMA.P_mo_303098.subSetCat_equivRel_not_intVK⟩⟩
