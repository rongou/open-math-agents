import OMAStatements.S_mo_429412

namespace OMA.S_mo_429412

universe u

/-! ## Proof Implementation -/

section Proofs

/-! ### Helper Lemmas on `SimpMap` and `NerveSimplex` -/

private lemma SimpMap.ext {m n : Nat} {f g : SimpMap m n} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact h i

private lemma NerveSimplex.ext {I : SmallCat.{u}} {p : Nat} {c₁ c₂ : NerveSimplex I p}
    (ho : c₁.obj = c₂.obj)
    (hh : ∀ (i j : Fin (p + 1)) (hij : i ≤ j),
      HEq (c₁.hom hij) (c₂.hom hij)) : c₁ = c₂ := by
  cases c₁
  cases c₂
  dsimp only at ho hh
  subst ho
  congr
  funext i j hij
  exact eq_of_heq (hh i j hij)

private lemma BarBisimplex.ext_same_chain {I : SmallCat.{u}} {W : Weight I} {X : Diagram I}
    {p q : Nat} {c : NerveSimplex I p} {w₁ w₂ : W.obj (c.obj (NerveSimplex.last p))}
    {x₁ x₂ : (X.obj (c.obj (NerveSimplex.first p))).obj q}
    (hw : w₁ = w₂) (hx : x₁ = x₂) :
    (⟨c, w₁, x₁⟩ : BarBisimplex W X p q) = ⟨c, w₂, x₂⟩ := by
  subst hw
  subst hx
  rfl

private lemma BarBisimplex.ext_heq {I : SmallCat.{u}} {W : Weight I} {X : Diagram I}
    {p q : Nat} {b₁ b₂ : BarBisimplex W X p q}
    (hc : b₁.chain = b₂.chain) (hw : HEq b₁.weight b₂.weight) (hx : HEq b₁.elem b₂.elem) :
    b₁ = b₂ := by
  cases b₁
  cases b₂
  dsimp only at hc hw hx
  subst hc
  cases eq_of_heq hw
  cases eq_of_heq hx
  rfl

private def constChain (I : SmallCat.{u}) (c : I.Obj) (p : Nat) : NerveSimplex I p where
  obj := fun _ => c
  hom := fun _ => I.id c
  hom_id := fun _ _ => rfl
  hom_comp := fun _ _ => I.id_comp (I.id c)

private def constHomotopy {K L : SimpSet.{u}} (f : SimpHom K L) : SimpHomotopy f f where
  hom :=
    { app := fun n p => f.app n p.1
      nat := fun φ p => f.nat φ p.1 }
  at0 := fun _ _ => rfl
  at1 := fun _ _ => rfl

/-! ### Proof of Pillar 1: `BarWeightResolutionTheorem` -/

private def weightBarSec {I : SmallCat.{u}} (W : Weight I) (c : I.Obj) :
    SimpHom (constSimpSet (W.obj c)) (weightBarRes W c) where
  app := fun p w => ⟨constChain I c p, w, I.id c⟩
  nat := fun {m n} φ w => by
    dsimp only [constSimpSet, weightBarRes, barDiag, barVertMap, barHorizMap, repDiagram]
    apply BarBisimplex.ext_same_chain
    · exact (W.map_id c w).symm
    · exact (I.id_comp (I.id c)).symm

private def extraDegObj {I : SmallCat.{u}} (c : I.Obj) {p : Nat}
    (ch : NerveSimplex I p) (θ : SimpMap p 1) (i : Fin (p + 1)) : I.Obj :=
  if (θ.fn i).val = 0 then c else ch.obj i

private def extraDegHom {I : SmallCat.{u}} {c : I.Obj} {p : Nat}
    (ch : NerveSimplex I p) (x : I.Hom c (ch.obj (NerveSimplex.first p)))
    (θ : SimpMap p 1) {i j : Fin (p + 1)} (hij : i ≤ j) :
    I.Hom (extraDegObj c ch θ i) (extraDegObj c ch θ j) :=
  if hi : (θ.fn i).val = 0 then
    if hj : (θ.fn j).val = 0 then
      cast (by simp only [extraDegObj, hi, hj, ↓reduceIte]) (I.id c)
    else
      cast (by simp only [extraDegObj, hi, hj, ↓reduceIte])
        (I.comp (ch.hom (Nat.zero_le j.val)) x)
  else
    if hj : (θ.fn j).val = 0 then
      False.elim (hi (Nat.le_zero.mp (hj ▸ θ.mono hij)))
    else
      cast (by simp only [extraDegObj, hi, hj, ↓reduceIte]) (ch.hom hij)

private lemma cast_comp_cast {I : SmallCat.{u}} {a a' b b' c c' : I.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : I.Hom b c) (f : I.Hom a b) :
    I.comp (cast (by rw [hb, hc]) g) (cast (by rw [ha, hb]) f) =
    cast (by rw [ha, hc]) (I.comp g f) := by
  subst ha
  subst hb
  subst hc
  rfl

private lemma cast_id_eq {I : SmallCat.{u}} {a a' : I.Obj} (ha : a = a') :
    cast (by rw [ha]) (I.id a) = I.id a' := by
  subst ha
  rfl

private def extraDegChain {I : SmallCat.{u}} {c : I.Obj} {p : Nat}
    (ch : NerveSimplex I p) (x : I.Hom c (ch.obj (NerveSimplex.first p)))
    (θ : SimpMap p 1) : NerveSimplex I p where
  obj := extraDegObj c ch θ
  hom := fun hij => extraDegHom ch x θ hij
  hom_id := fun i h => by
    unfold extraDegHom
    rcases Decidable.em ((θ.fn i).val = 0) with hi | hi
    · simp only [hi, ↓reduceDIte]
      have ho : c = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
      exact cast_id_eq ho
    · simp only [hi, ↓reduceDIte]
      rw [ch.hom_id]
      have ho : ch.obj i = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
      exact cast_id_eq ho
  hom_comp := fun {i j k} hij hjk => by
    unfold extraDegHom
    rcases Decidable.em ((θ.fn i).val = 0) with hi | hi
    · rcases Decidable.em ((θ.fn j).val = 0) with hj | hj
      · rcases Decidable.em ((θ.fn k).val = 0) with hk | hk
        · simp only [hi, hj, hk, ↓reduceDIte]
          have hoi : c = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
          have hoj : c = extraDegObj c ch θ j := by simp only [extraDegObj, hj, ↓reduceIte]
          have hok : c = extraDegObj c ch θ k := by simp only [extraDegObj, hk, ↓reduceIte]
          rw [cast_comp_cast hoi hoj hok, I.id_comp]
        · simp only [hi, hj, hk, ↓reduceDIte]
          have hoi : c = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
          have hoj : c = extraDegObj c ch θ j := by simp only [extraDegObj, hj, ↓reduceIte]
          have hok : ch.obj k = extraDegObj c ch θ k := by simp only [extraDegObj, hk, ↓reduceIte]
          rw [cast_comp_cast hoi hoj hok, I.comp_id]
      · rcases Decidable.em ((θ.fn k).val = 0) with hk | hk
        · exact False.elim (hj (Nat.le_zero.mp (hk ▸ θ.mono hjk)))
        · simp only [hi, hj, hk, ↓reduceDIte]
          have hoi : c = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
          have hoj : ch.obj j = extraDegObj c ch θ j := by simp only [extraDegObj, hj, ↓reduceIte]
          have hok : ch.obj k = extraDegObj c ch θ k := by simp only [extraDegObj, hk, ↓reduceIte]
          rw [cast_comp_cast hoi hoj hok, ← I.comp_assoc, ch.hom_comp]
    · rcases Decidable.em ((θ.fn j).val = 0) with hj | hj
      · exact False.elim (hi (Nat.le_zero.mp (hj ▸ θ.mono hij)))
      · rcases Decidable.em ((θ.fn k).val = 0) with hk | hk
        · exact False.elim (hj (Nat.le_zero.mp (hk ▸ θ.mono hjk)))
        · simp only [hi, hj, hk, ↓reduceDIte]
          have hoi : ch.obj i = extraDegObj c ch θ i := by simp only [extraDegObj, hi, ↓reduceIte]
          have hoj : ch.obj j = extraDegObj c ch θ j := by simp only [extraDegObj, hj, ↓reduceIte]
          have hok : ch.obj k = extraDegObj c ch θ k := by simp only [extraDegObj, hk, ↓reduceIte]
          rw [cast_comp_cast hoi hoj hok, ch.hom_comp]

private def extraDegWeight {I : SmallCat.{u}} (W : Weight I) {c : I.Obj} {p : Nat}
    (ch : NerveSimplex I p) (w : W.obj (ch.obj (NerveSimplex.last p)))
    (x : I.Hom c (ch.obj (NerveSimplex.first p))) (θ : SimpMap p 1) :
    W.obj (extraDegObj c ch θ (NerveSimplex.last p)) :=
  if hl : (θ.fn (NerveSimplex.last p)).val = 0 then
    cast (by simp only [extraDegObj, hl, ↓reduceIte])
      (W.map (I.comp (ch.hom (Nat.zero_le p)) x) w)
  else
    cast (by simp only [extraDegObj, hl, ↓reduceIte]) w

private def extraDegElem {I : SmallCat.{u}} {c : I.Obj} {p : Nat}
    (ch : NerveSimplex I p) (x : I.Hom c (ch.obj (NerveSimplex.first p)))
    (θ : SimpMap p 1) :
    I.Hom c (extraDegObj c ch θ (NerveSimplex.first p)) :=
  if hf : (θ.fn (NerveSimplex.first p)).val = 0 then
    cast (by simp only [extraDegObj, hf, ↓reduceIte]) (I.id c)
  else
    cast (by simp only [extraDegObj, hf, ↓reduceIte]) x

private lemma weight_map_cast {I : SmallCat.{u}} (W : Weight I) {a a' b b' : I.Obj}
    (ha : a = a') (hb : b = b') (f : I.Hom a b) (w : W.obj b) :
    W.map (cast (by rw [ha, hb]) f) (cast (by rw [hb]) w) =
    cast (by rw [ha]) (W.map f w) := by
  subst ha
  subst hb
  rfl

private def weightBarExtraDegHomotopy {I : SmallCat.{u}} (W : Weight I) (c : I.Obj) :
    SimpHomotopy (SimpHom.comp (weightBarSec W c) (weightBarAug W c))
      (SimpHom.id (weightBarRes W c)) where
  hom :=
    { app := fun p pair =>
        ⟨extraDegChain pair.1.chain pair.1.elem pair.2,
         extraDegWeight W pair.1.chain pair.1.weight pair.1.elem pair.2,
         extraDegElem pair.1.chain pair.1.elem pair.2⟩
      nat := fun {m n} φ pair => by
        rcases pair with ⟨⟨ch, w, x⟩, θ⟩
        let x' : I.Hom c (ch.obj (NerveSimplex.first n)) := x
        change (⟨extraDegChain (ch.reindex φ)
                  (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
                  (SimpMap.comp θ φ),
                 extraDegWeight W (ch.reindex φ)
                  (W.map (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt)) w)
                  (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
                  (SimpMap.comp θ φ),
                 extraDegElem (ch.reindex φ)
                  (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
                  (SimpMap.comp θ φ)⟩ : BarBisimplex W (repDiagram I c) m m) =
               ⟨(extraDegChain ch x' θ).reindex φ,
                W.map ((extraDegChain ch x' θ).hom
                  (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))
                  (extraDegWeight W ch w x' θ),
                I.comp ((extraDegChain ch x' θ).hom
                  (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))
                  (extraDegElem ch x' θ)⟩
        have hch :
            extraDegChain (ch.reindex φ)
              (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
              (SimpMap.comp θ φ) =
            (extraDegChain ch x' θ).reindex φ := by
          apply NerveSimplex.ext
          · rfl
          · intro i j hij
            refine heq_of_eq ?_
            dsimp only [extraDegChain, NerveSimplex.reindex, extraDegHom, SimpMap.comp]
            rcases Decidable.em ((θ.fn (φ.fn i)).val = 0) with hi | hi
            · rcases Decidable.em ((θ.fn (φ.fn j)).val = 0) with hj | hj
              · simp only [hi, hj, ↓reduceDIte]
                rfl
              · simp only [hi, hj, ↓reduceDIte]
                congr 1
                rw [← I.comp_assoc, ch.hom_comp]
            · rcases Decidable.em ((θ.fn (φ.fn j)).val = 0) with hj | hj
              · exact False.elim (hi (Nat.le_zero.mp (hj ▸ θ.mono (φ.mono hij))))
              · simp only [hi, hj, ↓reduceDIte]
                rfl
        have hw :
            extraDegWeight W (ch.reindex φ)
              (W.map (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt)) w)
              (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
              (SimpMap.comp θ φ) =
            W.map ((extraDegChain ch x' θ).hom
              (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))
              (extraDegWeight W ch w x' θ) := by
          dsimp only [extraDegWeight, extraDegChain, extraDegHom, SimpMap.comp, NerveSimplex.reindex]
          rcases Decidable.em ((θ.fn (φ.fn (NerveSimplex.last m))).val = 0) with hlm | hlm
          · rcases Decidable.em ((θ.fn (NerveSimplex.last n)).val = 0) with hln | hln
            · simp only [hlm, hln, ↓reduceDIte]
              have ha : c = extraDegObj c ch θ (φ.fn (NerveSimplex.last m)) := by
                simp only [extraDegObj, hlm, ↓reduceIte]
              have hb : c = extraDegObj c ch θ (NerveSimplex.last n) := by
                simp only [extraDegObj, hln, ↓reduceIte]
              rw [weight_map_cast W ha hb, W.map_id]
              congr 1
              rw [← W.map_comp]
              have hc : I.comp (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))
                  (I.comp (ch.hom (φ.mono (Nat.zero_le m)))
                    (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))) =
                  ch.hom (i := NerveSimplex.first n) (j := NerveSimplex.last n) (Nat.zero_le n) := by
                rw [ch.hom_comp, ch.hom_comp]
              rw [← I.comp_assoc, ← I.comp_assoc, I.comp_assoc (ch.hom _), hc]
            · simp only [hlm, hln, ↓reduceDIte]
              have ha : c = extraDegObj c ch θ (φ.fn (NerveSimplex.last m)) := by
                simp only [extraDegObj, hlm, ↓reduceIte]
              have hb : ch.obj (NerveSimplex.last n) = extraDegObj c ch θ (NerveSimplex.last n) := by
                simp only [extraDegObj, hln, ↓reduceIte]
              rw [weight_map_cast W ha hb]
              congr 1
              rw [← W.map_comp]
              have hc : I.comp (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))
                  (I.comp (ch.hom (φ.mono (Nat.zero_le m)))
                    (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))) =
                  ch.hom (i := NerveSimplex.first n) (j := NerveSimplex.last n) (Nat.zero_le n) := by
                rw [ch.hom_comp, ch.hom_comp]
              rw [← I.comp_assoc, ← I.comp_assoc, I.comp_assoc (ch.hom _), hc]
          · rcases Decidable.em ((θ.fn (NerveSimplex.last n)).val = 0) with hln | hln
            · exact False.elim (hlm (Nat.le_zero.mp (hln ▸ θ.mono
                (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))))
            · simp only [hlm, hln, ↓reduceDIte]
              have ha : ch.obj (φ.fn (NerveSimplex.last m)) =
                  extraDegObj c ch θ (φ.fn (NerveSimplex.last m)) := by
                simp only [extraDegObj, hlm, ↓reduceIte]
              have hb : ch.obj (NerveSimplex.last n) = extraDegObj c ch θ (NerveSimplex.last n) := by
                simp only [extraDegObj, hln, ↓reduceIte]
              rw [weight_map_cast W ha hb]
              rfl
        have hx :
            extraDegElem (ch.reindex φ)
              (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x')
              (SimpMap.comp θ φ) =
            I.comp ((extraDegChain ch x' θ).hom
              (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))
              (extraDegElem ch x' θ) := by
          dsimp only [extraDegElem, extraDegChain, extraDegHom, SimpMap.comp, NerveSimplex.reindex]
          rcases Decidable.em ((θ.fn (φ.fn (NerveSimplex.first m))).val = 0) with hfm | hfm
          · have hfn : (θ.fn (NerveSimplex.first n)).val = 0 :=
              Nat.le_zero.mp (hfm ▸ θ.mono (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))
            simp only [hfm, hfn, ↓reduceDIte]
            have hb : c = extraDegObj c ch θ (NerveSimplex.first n) := by
              simp only [extraDegObj, hfn, ↓reduceIte]
            have hc : c = extraDegObj c ch θ (φ.fn (NerveSimplex.first m)) := by
              simp only [extraDegObj, hfm, ↓reduceIte]
            rw [cast_comp_cast rfl hb hc, I.id_comp]
            rfl
          · rcases Decidable.em ((θ.fn (NerveSimplex.first n)).val = 0) with hfn | hfn
            · simp only [hfm, hfn, ↓reduceDIte]
              have hb : c = extraDegObj c ch θ (NerveSimplex.first n) := by
                simp only [extraDegObj, hfn, ↓reduceIte]
              have hc : ch.obj (φ.fn (NerveSimplex.first m)) =
                  extraDegObj c ch θ (φ.fn (NerveSimplex.first m)) := by
                simp only [extraDegObj, hfm, ↓reduceIte]
              rw [cast_comp_cast rfl hb hc, I.comp_id]
              rfl
            · simp only [hfm, hfn, ↓reduceDIte]
              have hb : ch.obj (NerveSimplex.first n) = extraDegObj c ch θ (NerveSimplex.first n) := by
                simp only [extraDegObj, hfn, ↓reduceIte]
              have hc : ch.obj (φ.fn (NerveSimplex.first m)) =
                  extraDegObj c ch θ (φ.fn (NerveSimplex.first m)) := by
                simp only [extraDegObj, hfm, ↓reduceIte]
              rw [cast_comp_cast rfl hb hc]
              rfl
        exact BarBisimplex.ext_heq hch (heq_of_eq hw) (heq_of_eq hx) }
  at0 := fun p b => by
    rcases b with ⟨ch, w, x⟩
    let x' : I.Hom c (ch.obj (NerveSimplex.first p)) := x
    change (⟨extraDegChain ch x' (SimpMap.i0 p),
             extraDegWeight W ch w x' (SimpMap.i0 p),
             extraDegElem ch x' (SimpMap.i0 p)⟩ : BarBisimplex W (repDiagram I c) p p) =
           ⟨constChain I c p, W.map (I.comp (ch.hom (Nat.zero_le p)) x') w, I.id c⟩
    have hch : extraDegChain ch x' (SimpMap.i0 p) = constChain I c p := by
      apply NerveSimplex.ext
      · funext i
        rfl
      · intro i j hij
        refine heq_of_eq ?_
        rfl
    have hw : extraDegWeight W ch w x' (SimpMap.i0 p) =
        W.map (I.comp (ch.hom (Nat.zero_le p)) x') w := rfl
    have hx : extraDegElem ch x' (SimpMap.i0 p) = I.id c := rfl
    exact BarBisimplex.ext_heq hch (heq_of_eq hw) (heq_of_eq hx)
  at1 := fun p b => by
    rcases b with ⟨ch, w, x⟩
    let x' : I.Hom c (ch.obj (NerveSimplex.first p)) := x
    change (⟨extraDegChain ch x' (SimpMap.i1 p),
             extraDegWeight W ch w x' (SimpMap.i1 p),
             extraDegElem ch x' (SimpMap.i1 p)⟩ : BarBisimplex W (repDiagram I c) p p) =
           ⟨ch, w, x'⟩
    have hch : extraDegChain ch x' (SimpMap.i1 p) = ch := by
      apply NerveSimplex.ext
      · funext i
        rfl
      · intro i j hij
        refine heq_of_eq ?_
        rfl
    have hw : extraDegWeight W ch w x' (SimpMap.i1 p) = w := rfl
    have hx : extraDegElem ch x' (SimpMap.i1 p) = x' := rfl
    exact BarBisimplex.ext_heq hch (heq_of_eq hw) (heq_of_eq hx)

private theorem barWeightResolution_proof : BarWeightResolutionTheorem.{u} := by
  intro I W c
  refine ⟨weightBarSec W c, ?_, ⟨weightBarExtraDegHomotopy W c⟩, ?_⟩
  · intro p w
    dsimp only [weightBarAug, weightBarSec, constChain]
    rw [I.id_comp, W.map_id]
  · refine ⟨{
      toFun := weightBarAug W c
      invFun := weightBarSec W c
      leftHomotopy := weightBarExtraDegHomotopy W c
      rightHomotopy :=
        { hom :=
            { app := fun _ pair => pair.1
              nat := fun _ _ => rfl }
          at0 := fun _ w => by
            let w' : W.obj c := w
            exact (Eq.trans (congrArg (fun f => W.map f w') (I.id_comp (I.id c))) (W.map_id c w')).symm
          at1 := fun _ _ => rfl } }, rfl⟩

/-! ### Proof of Pillar 2: `BarAsWeightedColimitTheorem` -/

private def edgeChain {I : SmallCat.{u}} {a b : I.Obj} (f : I.Hom a b) : NerveSimplex I 1 where
  obj := fun i => if i.val = 0 then a else b
  hom := fun {i j} hij =>
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => I.id a
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => I.id b
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 h)
  hom_id := fun i _ => by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  hom_comp := fun {i j k} hij hjk => by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 => exact I.id_comp (I.id a)
    | 0, 0, 1 => exact I.comp_id f
    | 0, 1, 1 => exact I.id_comp f
    | 1, 1, 1 => exact I.id_comp (I.id b)
    | 1, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 hij)
    | _, 1, 0 => exact False.elim (Nat.not_succ_le_zero 0 hjk)
    | _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
    | _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
    | _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)

private lemma chain0_eq_const {I : SmallCat.{u}} (ch : NerveSimplex I 0) :
    ch = constChain I (ch.obj (NerveSimplex.first 0)) 0 := by
  apply NerveSimplex.ext
  · funext i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rfl
  · intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hi0
    subst hj0
    exact heq_of_eq (ch.hom_id (NerveSimplex.first 0) hij)

private theorem barAsWeightedColimit_proof : BarAsWeightedColimitTheorem.{u} := by
  intro I W X
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun p q =>
      { toFun := Quot.lift
          (fun t => ⟨t.2.1.chain, t.2.1.weight, (X.map t.2.1.elem).app q t.2.2⟩)
          (fun _ _ h => by
            cases h with
            | step f b x =>
              dsimp only [weightBarResLevel]
              apply BarBisimplex.ext_same_chain rfl
              exact (X.map_comp b.elem f q x).symm)
        invFun := fun b =>
          Quot.mk _ ⟨b.chain.obj (NerveSimplex.first p), ⟨b.chain, b.weight, I.id _⟩, b.elem⟩
        left_inv := fun t => by
          induction t using Quot.ind with
          | _ s =>
            rcases s with ⟨c, ⟨ch, w, e⟩, x⟩
            dsimp only
            have hstep := Quot.sound
              (WeightedColimRel.step (W := weightBarResLevel W p)
                (Fobj := fun d => (X.obj d).obj q) (Fmap := fun _ _ g => (X.map g).app q)
                e (⟨ch, w, I.id (ch.obj (NerveSimplex.first p))⟩ : (weightBarResLevel W p).obj _) x)
            refine Eq.trans hstep ?_
            exact congrArg (Quot.mk _)
              (congrArg (fun (u : I.Hom c (ch.obj (NerveSimplex.first p))) =>
                (⟨c, (⟨ch, w, u⟩ : (weightBarResLevel W p).obj c), x⟩ :
                  Σ d : I.Obj, (weightBarResLevel W p).obj d × (X.obj d).obj q))
                (I.id_comp e))
        right_inv := fun b => by
          rcases b with ⟨ch, w, x⟩
          dsimp only
          apply BarBisimplex.ext_same_chain rfl
          exact X.map_id _ q x }, ?_, ?_, ?_⟩
    · intro p q c b x
      rfl
    · intro m n q φ c b x
      rcases b with ⟨ch, w, e⟩
      dsimp only [barHorizMap, weightBarRes, barDiag, barVertMap, repDiagram]
      apply BarBisimplex.ext_same_chain rfl
      exact (X.map_comp _ _ q x).symm
    · intro p m n ψ c b x
      rcases b with ⟨ch, w, e⟩
      dsimp only [barVertMap]
      apply BarBisimplex.ext_same_chain rfl
      exact ((X.map e).nat ψ x).symm
  · intro q b
    rcases b with ⟨ch, w, x⟩
    dsimp only [barAugToColim, barHorizMap, SimpMap.d0, SimpMap.d1, SimpMap.i0, SimpMap.i1,
      SimpMap.const, NerveSimplex.reindex]
    have h1 : ch.hom (i := ⟨1, Nat.lt_succ_self 1⟩) (j := ⟨1, Nat.lt_succ_self 1⟩) (Nat.le_refl 1) =
        I.id (ch.obj ⟨1, Nat.lt_succ_self 1⟩) := ch.hom_id _ _
    have h0 : ch.hom (i := ⟨0, Nat.zero_lt_succ 1⟩) (j := ⟨0, Nat.zero_lt_succ 1⟩) (Nat.le_refl 0) =
        I.id (ch.obj ⟨0, Nat.zero_lt_succ 1⟩) := ch.hom_id _ _
    rw [h1, h0, W.map_id, X.map_id]
    exact Quot.sound (WeightedColimRel.step (W := W)
      (Fobj := fun d => (X.obj d).obj q) (Fmap := fun _ _ g => (X.map g).app q)
      (ch.hom (i := ⟨0, Nat.zero_lt_succ 1⟩) (j := ⟨1, Nat.lt_succ_self 1⟩) (Nat.zero_le 1)) w x)
  · intro q Z f hf
    let g : (weightedColim W X).obj q → Z :=
      Quot.lift
        (fun t => f ⟨constChain I t.1 0, t.2.1, t.2.2⟩)
        (fun _ _ h => by
          cases h with
          | @step a b k w x =>
            dsimp only
            have hEq := hf ⟨edgeChain k, w, x⟩
            have hlhs :
                barHorizMap W X SimpMap.d0 q ⟨edgeChain k, w, x⟩ =
                ⟨constChain I b 0, w, (X.map k).app q x⟩ :=
              BarBisimplex.ext_heq (chain0_eq_const _) (heq_of_eq (W.map_id b w)) HEq.rfl
            have hrhs :
                barHorizMap W X SimpMap.d1 q ⟨edgeChain k, w, x⟩ =
                ⟨constChain I a 0, W.map k w, x⟩ :=
              BarBisimplex.ext_heq (chain0_eq_const _) HEq.rfl (heq_of_eq (X.map_id a q x))
            exact Eq.trans (congrArg f hlhs.symm) (Eq.trans hEq (congrArg f hrhs)))
    refine ⟨g, ?_, ?_⟩
    · intro b
      rcases b with ⟨ch, w, x⟩
      exact congrArg f (BarBisimplex.ext_heq (chain0_eq_const ch).symm HEq.rfl HEq.rfl)
    · intro g' hg'
      funext t
      induction t using Quot.ind with
      | _ s =>
        exact hg' ⟨constChain I s.1 0, s.2.1, s.2.2⟩

/-! ### Proof of Pillar 3: `PointwiseHomotopyInvarianceTheorem` -/

private theorem pointwiseHomotopyInvariance_proof : PointwiseHomotopyInvarianceTheorem.{u} := by
  intro I W X Y α
  constructor
  · intro e he p
    let inv : SimpHom (barLevel W Y p) (barLevel W X p) :=
      { app := fun q b =>
          ⟨b.chain, b.weight, (e (b.chain.obj (NerveSimplex.first p))).invFun.app q b.elem⟩
        nat := fun ψ b => by
          dsimp only [barLevel, barVertMap]
          apply BarBisimplex.ext_same_chain rfl
          exact (e (b.chain.obj (NerveSimplex.first p))).invFun.nat ψ b.elem }
    refine ⟨{
      toFun := barLevelMap W α p
      invFun := inv
      leftHomotopy :=
        { hom :=
            { app := fun q pair =>
                ⟨pair.1.chain, pair.1.weight,
                 (e (pair.1.chain.obj (NerveSimplex.first p))).leftHomotopy.hom.app q
                   (pair.1.elem, pair.2)⟩
              nat := fun ψ pair => by
                dsimp only [simpCylinder, barLevel, barVertMap]
                apply BarBisimplex.ext_same_chain rfl
                exact (e (pair.1.chain.obj (NerveSimplex.first p))).leftHomotopy.hom.nat ψ
                  (pair.1.elem, pair.2) }
          at0 := fun q b => by
            dsimp only [SimpHom.comp, inv, barLevelMap]
            apply BarBisimplex.ext_same_chain rfl
            have h0 := (e (b.chain.obj (NerveSimplex.first p))).leftHomotopy.at0 q b.elem
            exact Eq.trans h0
              (congrArg (fun (g : SimpHom _ _) => (e (b.chain.obj (NerveSimplex.first p))).invFun.app q (g.app q b.elem))
                (he (b.chain.obj (NerveSimplex.first p))))
          at1 := fun q b => by
            dsimp only [SimpHom.id]
            apply BarBisimplex.ext_same_chain rfl
            exact (e (b.chain.obj (NerveSimplex.first p))).leftHomotopy.at1 q b.elem }
      rightHomotopy :=
        { hom :=
            { app := fun q pair =>
                ⟨pair.1.chain, pair.1.weight,
                 (e (pair.1.chain.obj (NerveSimplex.first p))).rightHomotopy.hom.app q
                   (pair.1.elem, pair.2)⟩
              nat := fun ψ pair => by
                dsimp only [simpCylinder, barLevel, barVertMap]
                apply BarBisimplex.ext_same_chain rfl
                exact (e (pair.1.chain.obj (NerveSimplex.first p))).rightHomotopy.hom.nat ψ
                  (pair.1.elem, pair.2) }
          at0 := fun q b => by
            dsimp only [SimpHom.comp, inv, barLevelMap]
            apply BarBisimplex.ext_same_chain rfl
            have h0 := (e (b.chain.obj (NerveSimplex.first p))).rightHomotopy.at0 q b.elem
            exact Eq.trans h0
              (congrArg (fun (g : SimpHom _ _) => g.app q ((e (b.chain.obj (NerveSimplex.first p))).invFun.app q b.elem))
                (he (b.chain.obj (NerveSimplex.first p))))
          at1 := fun q b => by
            dsimp only [SimpHom.id]
            apply BarBisimplex.ext_same_chain rfl
            exact (e (b.chain.obj (NerveSimplex.first p))).rightHomotopy.at1 q b.elem } }, rfl⟩
  · rintro ⟨β, ⟨H, hH⟩, ⟨K, hK⟩⟩
    refine ⟨{
      toFun := barDiagMap W α
      invFun := barDiagMap W β
      leftHomotopy :=
        { hom :=
            { app := fun p pair =>
                ⟨pair.1.chain, pair.1.weight,
                 (H (pair.1.chain.obj (NerveSimplex.first p))).hom.app p (pair.1.elem, pair.2)⟩
              nat := fun φ pair => by
                rcases pair with ⟨⟨ch, w, x⟩, θ⟩
                dsimp only [simpCylinder, barDiag, barVertMap, barHorizMap]
                apply BarBisimplex.ext_same_chain rfl
                have hnat := (H ((ch.reindex φ).obj (NerveSimplex.first _))).hom.nat φ
                  ((X.map (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first _)).val))).app _ x, θ)
                exact Eq.trans hnat (congrArg ((X.obj _).map φ) (hH _ _ x θ)) }
          at0 := fun p b => by
            dsimp only [SimpHom.comp, barDiagMap]
            apply BarBisimplex.ext_same_chain rfl
            exact (H (b.chain.obj (NerveSimplex.first p))).at0 p b.elem
          at1 := fun p b => by
            dsimp only [SimpHom.id]
            apply BarBisimplex.ext_same_chain rfl
            exact (H (b.chain.obj (NerveSimplex.first p))).at1 p b.elem }
      rightHomotopy :=
        { hom :=
            { app := fun p pair =>
                ⟨pair.1.chain, pair.1.weight,
                 (K (pair.1.chain.obj (NerveSimplex.first p))).hom.app p (pair.1.elem, pair.2)⟩
              nat := fun φ pair => by
                rcases pair with ⟨⟨ch, w, y⟩, θ⟩
                dsimp only [simpCylinder, barDiag, barVertMap, barHorizMap]
                apply BarBisimplex.ext_same_chain rfl
                have hnat := (K ((ch.reindex φ).obj (NerveSimplex.first _))).hom.nat φ
                  ((Y.map (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first _)).val))).app _ y, θ)
                exact Eq.trans hnat (congrArg ((Y.obj _).map φ) (hK _ _ y θ)) }
          at0 := fun p b => by
            dsimp only [SimpHom.comp, barDiagMap]
            apply BarBisimplex.ext_same_chain rfl
            exact (K (b.chain.obj (NerveSimplex.first p))).at0 p b.elem
          at1 := fun p b => by
            dsimp only [SimpHom.id]
            apply BarBisimplex.ext_same_chain rfl
            exact (K (b.chain.obj (NerveSimplex.first p))).at1 p b.elem } }, rfl⟩

/-! ### Proof of Pillar 4: `HomotopyColimitSeparationWitness` -/

private def simplex1Min {n : Nat} (σ θ : SimpMap n 1) : SimpMap n 1 where
  fn := fun i =>
    if (σ.fn i).val = 0 then ⟨0, Nat.zero_lt_succ 1⟩ else θ.fn i
  mono := fun {i j} hij => by
    rcases Decidable.em ((σ.fn i).val = 0) with hi | hi
    · simp only [hi, ↓reduceIte]
      exact Nat.zero_le _
    · have hj : (σ.fn j).val ≠ 0 := fun h => hi (Nat.le_zero.mp (h ▸ σ.mono hij))
      simp only [hi, hj, ↓reduceIte]
      exact θ.mono hij

private def simplex1CollapseEquiv :
    SimpHomotopyEquiv (stdSimplex.{0} 1) (constSimpSet Unit) where
  toFun := simplex1ToPoint
  invFun :=
    { app := fun n _ => ULift.up (SimpMap.i0 n)
      nat := fun _ _ => rfl }
  leftHomotopy :=
    { hom :=
        { app := fun _ pair => ULift.up (simplex1Min pair.1.down pair.2)
          nat := fun _ _ => rfl }
      at0 := fun n x => by
        dsimp only [SimpHom.comp, simplex1ToPoint, stdSimplex]
        congr 1
        apply SimpMap.ext
        intro i
        dsimp only [simplex1Min, SimpMap.i0]
        split <;> rfl
      at1 := fun n x => by
        dsimp only [SimpHom.id]
        rcases x with ⟨σ⟩
        congr 1
        apply SimpMap.ext
        intro i
        dsimp only [simplex1Min, SimpMap.i1]
        rcases Decidable.em ((σ.fn i).val = 0) with h | h
        · simp only [h, ↓reduceIte]
          exact Fin.ext h.symm
        · simp only [h, ↓reduceIte]
          have hlt : (σ.fn i).val < 2 := (σ.fn i).isLt
          have h1 : (σ.fn i).val = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero h)
          exact Fin.ext h1.symm }
  rightHomotopy := constHomotopy (SimpHom.id (constSimpSet Unit))

private def spanCollapseEquivFamily (x : SpanObj) :
    SimpHomotopyEquiv (spanDiagX.obj x) (spanDiagY.obj x) :=
  match x with
  | .a =>
    { toFun := SimpHom.id boundarySimplex1
      invFun := SimpHom.id boundarySimplex1
      leftHomotopy := constHomotopy (SimpHom.id boundarySimplex1)
      rightHomotopy := constHomotopy (SimpHom.id boundarySimplex1) }
  | .b => simplex1CollapseEquiv
  | .c => simplex1CollapseEquiv

/-! #### Classifying Simplicial Set `B(ℤ/2ℤ)` and Homotopy Invariance of Cocycle Monodromy -/

private structure BG2Simplex (n : Nat) where
  val : Fin (n + 1) → Fin (n + 1) → Bool
  diag_false : ∀ i, val i i = false
  cocycle : ∀ i j k, val i k = xor (val i j) (val j k)

private def BG2 : SimpSet.{0} where
  obj := BG2Simplex
  map := fun φ s =>
    { val := fun i j => s.val (φ.fn i) (φ.fn j)
      diag_false := fun i => s.diag_false (φ.fn i)
      cocycle := fun i j k => s.cocycle (φ.fn i) (φ.fn j) (φ.fn k) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private def simpS0 : SimpMap 1 0 where
  fn := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun _ => Nat.le_refl 0

private def prismTau1 : SimpMap 2 1 where
  fn := fun i => if i.val ≤ 1 then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def prismMu1 : SimpMap 2 1 where
  fn := fun i => if i.val = 0 then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def prismTau2 : SimpMap 2 1 where
  fn := fun i => if i.val = 0 then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def prismMu2 : SimpMap 2 1 where
  fn := fun i => if i.val ≤ 1 then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def edge01 : SimpMap 1 2 where
  fn := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def edge12 : SimpMap 1 2 where
  fn := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private def edge02 : SimpMap 1 2 where
  fn := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  mono := fun {i j} hij => by
    revert i j hij
    decide

private lemma bg2_homotopy_edge {K : SimpSet.{0}} {f g : SimpHom K BG2}
    (H : SimpHomotopy f g) :
    ∃ h : K.obj 0 → Bool, ∀ e : K.obj 1,
      xor (h (K.map SimpMap.d1 e)) ((g.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) =
      xor ((f.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) (h (K.map SimpMap.d0 e)) := by
  let h : K.obj 0 → Bool := fun v =>
    (H.hom.app 1 (K.map simpS0 v, SimpMap.id 1)).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩
  refine ⟨h, fun e => ?_⟩
  have hc1 := (H.hom.app 2 (K.map prismTau1 e, prismMu1)).cocycle
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
  have hc2 := (H.hom.app 2 (K.map prismTau2 e, prismMu2)).cocycle
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
  have h_nat1_01 :
      (H.hom.app 2 (K.map prismTau1 e, prismMu1)).val ⟨0, by decide⟩ ⟨1, by decide⟩ =
      h (K.map SimpMap.d1 e) := by
    have hn := H.hom.nat edge01 (K.map prismTau1 e, prismMu1)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge01 (K.map prismTau1 e) = K.map simpS0 (K.map SimpMap.d1 e) := by
      rw [← K.map_comp, ← K.map_comp]
      congr 1
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    have h2 : SimpMap.comp prismMu1 edge01 = SimpMap.id 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2]
  have h_nat1_12 :
      (H.hom.app 2 (K.map prismTau1 e, prismMu1)).val ⟨1, by decide⟩ ⟨2, by decide⟩ =
      (g.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
    have hn := H.hom.nat edge12 (K.map prismTau1 e, prismMu1)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge12 (K.map prismTau1 e) = e := by
      rw [← K.map_comp]
      have hid : SimpMap.comp prismTau1 edge12 = SimpMap.id 1 := by
        apply SimpMap.ext
        intro i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hid, K.map_id]
    have h2 : SimpMap.comp prismMu1 edge12 = SimpMap.i1 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2, H.at1]
  have h_nat1_02 :
      (H.hom.app 2 (K.map prismTau1 e, prismMu1)).val ⟨0, by decide⟩ ⟨2, by decide⟩ =
      (H.hom.app 1 (e, SimpMap.id 1)).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
    have hn := H.hom.nat edge02 (K.map prismTau1 e, prismMu1)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge02 (K.map prismTau1 e) = e := by
      rw [← K.map_comp]
      have hid : SimpMap.comp prismTau1 edge02 = SimpMap.id 1 := by
        apply SimpMap.ext
        intro i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hid, K.map_id]
    have h2 : SimpMap.comp prismMu1 edge02 = SimpMap.id 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2]
  have h_nat2_01 :
      (H.hom.app 2 (K.map prismTau2 e, prismMu2)).val ⟨0, by decide⟩ ⟨1, by decide⟩ =
      (f.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
    have hn := H.hom.nat edge01 (K.map prismTau2 e, prismMu2)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge01 (K.map prismTau2 e) = e := by
      rw [← K.map_comp]
      have hid : SimpMap.comp prismTau2 edge01 = SimpMap.id 1 := by
        apply SimpMap.ext
        intro i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hid, K.map_id]
    have h2 : SimpMap.comp prismMu2 edge01 = SimpMap.i0 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2, H.at0]
  have h_nat2_12 :
      (H.hom.app 2 (K.map prismTau2 e, prismMu2)).val ⟨1, by decide⟩ ⟨2, by decide⟩ =
      h (K.map SimpMap.d0 e) := by
    have hn := H.hom.nat edge12 (K.map prismTau2 e, prismMu2)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge12 (K.map prismTau2 e) = K.map simpS0 (K.map SimpMap.d0 e) := by
      rw [← K.map_comp, ← K.map_comp]
      congr 1
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    have h2 : SimpMap.comp prismMu2 edge12 = SimpMap.id 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2]
  have h_nat2_02 :
      (H.hom.app 2 (K.map prismTau2 e, prismMu2)).val ⟨0, by decide⟩ ⟨2, by decide⟩ =
      (H.hom.app 1 (e, SimpMap.id 1)).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
    have hn := H.hom.nat edge02 (K.map prismTau2 e, prismMu2)
    have hval := congrArg (fun s => s.val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) hn
    refine Eq.trans hval.symm ?_
    dsimp only [simpCylinder]
    have h1 : K.map edge02 (K.map prismTau2 e) = e := by
      rw [← K.map_comp]
      have hid : SimpMap.comp prismTau2 edge02 = SimpMap.id 1 := by
        apply SimpMap.ext
        intro i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hid, K.map_id]
    have h2 : SimpMap.comp prismMu2 edge02 = SimpMap.id 1 := by
      apply SimpMap.ext
      intro i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h1, h2]
  rw [h_nat1_01, h_nat1_12, h_nat1_02] at hc1
  rw [h_nat2_01, h_nat2_12, h_nat2_02] at hc2
  exact hc1.symm.trans hc2

private lemma bg2_homotopy_either_edge {K : SimpSet.{0}} {f g : SimpHom K BG2}
    (hfg : Nonempty (SimpHomotopy f g) ∨ Nonempty (SimpHomotopy g f)) :
    ∃ h : K.obj 0 → Bool, ∀ e : K.obj 1,
      xor (h (K.map SimpMap.d1 e)) ((g.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) =
      xor ((f.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) (h (K.map SimpMap.d0 e)) := by
  rcases hfg with hH | hH
  · rcases hH with ⟨H⟩
    exact bg2_homotopy_edge H
  · rcases hH with ⟨H⟩
    rcases bg2_homotopy_edge H with ⟨h, hh⟩
    refine ⟨h, fun e => ?_⟩
    have he := hh e
    revert he
    generalize h (K.map SimpMap.d1 e) = a
    generalize h (K.map SimpMap.d0 e) = b
    generalize (f.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = x
    generalize (g.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = y
    cases a <;> cases b <;> cases x <;> cases y <;> decide

private def spanYBaseVertex : (weightedColim unitWeight spanDiagY).obj 0 :=
  Quot.mk _ ⟨(SpanObj.b : spanCat.Obj), (), ()⟩

private lemma weightedColim_spanDiagY_all_deg1 (e : (weightedColim unitWeight spanDiagY).obj 1) :
    e = (weightedColim unitWeight spanDiagY).map simpS0 spanYBaseVertex := by
  induction e using Quot.ind with
  | _ s =>
    rcases s with ⟨obj, ⟨⟩, x⟩
    match obj with
    | .a =>
      exact (Quot.sound (WeightedColimRel.step (W := unitWeight)
        (Fobj := fun d => (spanDiagY.obj d).obj 1) (Fmap := fun _ _ g => (spanDiagY.map g).app 1)
        SpanHom.ab () x)).symm
    | .b =>
      cases x
      rfl
    | .c =>
      cases x
      have h1 :
          (Quot.mk _ ⟨SpanObj.c, (), ()⟩ : (weightedColim unitWeight spanDiagY).obj 1) =
          Quot.mk _ ⟨SpanObj.a, (), false⟩ :=
        Quot.sound (WeightedColimRel.step (W := unitWeight)
          (Fobj := fun d => (spanDiagY.obj d).obj 1) (Fmap := fun _ _ g => (spanDiagY.map g).app 1)
          SpanHom.ac () false)
      have h2 :
          (Quot.mk _ ⟨SpanObj.b, (), ()⟩ : (weightedColim unitWeight spanDiagY).obj 1) =
          Quot.mk _ ⟨SpanObj.a, (), false⟩ :=
        Quot.sound (WeightedColimRel.step (W := unitWeight)
          (Fobj := fun d => (spanDiagY.obj d).obj 1) (Fmap := fun _ _ g => (spanDiagY.map g).app 1)
          SpanHom.ab () false)
      exact h1.trans h2.symm

private lemma bg2_on_weightedColim_spanDiagY_trivial
    (u : SimpHom (weightedColim unitWeight spanDiagY) BG2)
    (e : (weightedColim unitWeight spanDiagY).obj 1) :
    (u.app 1 e).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := by
  have he := weightedColim_spanDiagY_all_deg1 e
  rw [he, u.nat]
  exact (u.app 0 spanYBaseVertex).diag_false ⟨0, Nat.zero_lt_succ 0⟩

private def compHomotopyLeft {K L M : SimpSet.{0}} {f g : SimpHom K L}
    (c : SimpHom L M) (H : SimpHomotopy f g) :
    SimpHomotopy (SimpHom.comp c f) (SimpHom.comp c g) where
  hom := SimpHom.comp c H.hom
  at0 := fun n x => by
    dsimp only [SimpHom.comp]
    rw [H.at0]
  at1 := fun n x => by
    dsimp only [SimpHom.comp]
    rw [H.at1]

private def cocycleSpanX : SimpHom (weightedColim unitWeight spanDiagX) BG2 where
  app := fun n =>
    Quot.lift
      (fun t =>
        match t.1, t.2.2 with
        | .a, _ =>
          { val := fun _ _ => false
            diag_false := fun _ => rfl
            cocycle := fun _ _ _ => rfl }
        | .b, ULift.up σ =>
          { val := fun i j => xor ((σ.fn i).val == 1) ((σ.fn j).val == 1)
            diag_false := fun i => by cases ((σ.fn i).val == 1) <;> rfl
            cocycle := fun i j k => by
              cases ((σ.fn i).val == 1) <;> cases ((σ.fn j).val == 1) <;> cases ((σ.fn k).val == 1) <;> rfl }
        | .c, _ =>
          { val := fun _ _ => false
            diag_false := fun _ => rfl
            cocycle := fun _ _ _ => rfl })
      (fun _ _ h => by
        cases h with
        | step f w x =>
          cases f with
          | id _ => rfl
          | ab =>
            dsimp only [spanDiagX, boundaryToSimplex1]
            cases x <;> rfl
          | ac => rfl)
  nat := fun φ t => by
    induction t using Quot.ind with
    | _ s =>
      rcases s with ⟨obj, ⟨⟩, x⟩
      match obj with
      | .a => rfl
      | .b =>
        rcases x with ⟨σ⟩
        rfl
      | .c => rfl

private lemma not_equiv_spanX_spanY :
    ¬ HasSimpHomotopyEquiv (weightedColim unitWeight spanDiagX) (weightedColim unitWeight spanDiagY) := by
  rintro ⟨f, g, hgf, _⟩
  have hcb :
      Nonempty (SimpHomotopy (SimpHom.comp cocycleSpanX (SimpHom.comp g f)) cocycleSpanX) ∨
      Nonempty (SimpHomotopy cocycleSpanX (SimpHom.comp cocycleSpanX (SimpHom.comp g f))) := by
    rcases hgf with hH | hH
    · rcases hH with ⟨H⟩
      exact Or.inl ⟨compHomotopyLeft cocycleSpanX H⟩
    · rcases hH with ⟨H⟩
      exact Or.inr ⟨compHomotopyLeft cocycleSpanX H⟩
  rcases bg2_homotopy_either_edge hcb with ⟨h, hh⟩
  let e1 : (weightedColim unitWeight spanDiagX).obj 1 :=
    Quot.mk _ ⟨SpanObj.b, (), ULift.up (SimpMap.id 1)⟩
  let e2 : (weightedColim unitWeight spanDiagX).obj 1 :=
    Quot.mk _ ⟨SpanObj.c, (), ULift.up (SimpMap.id 1)⟩
  have hd1 :
      (weightedColim unitWeight spanDiagX).map SimpMap.d1 e1 =
      (weightedColim unitWeight spanDiagX).map SimpMap.d1 e2 := by
    have h1 :
        (weightedColim unitWeight spanDiagX).map SimpMap.d1 e1 =
        Quot.mk _ ⟨SpanObj.a, (), false⟩ :=
      Quot.sound (WeightedColimRel.step (W := unitWeight)
        (Fobj := fun d => (spanDiagX.obj d).obj 0) (Fmap := fun _ _ k => (spanDiagX.map k).app 0)
        SpanHom.ab () false)
    have h2 :
        (weightedColim unitWeight spanDiagX).map SimpMap.d1 e2 =
        Quot.mk _ ⟨SpanObj.a, (), false⟩ :=
      Quot.sound (WeightedColimRel.step (W := unitWeight)
        (Fobj := fun d => (spanDiagX.obj d).obj 0) (Fmap := fun _ _ k => (spanDiagX.map k).app 0)
        SpanHom.ac () false)
    exact h1.trans h2.symm
  have hd0 :
      (weightedColim unitWeight spanDiagX).map SimpMap.d0 e1 =
      (weightedColim unitWeight spanDiagX).map SimpMap.d0 e2 := by
    have h1 :
        (weightedColim unitWeight spanDiagX).map SimpMap.d0 e1 =
        Quot.mk _ ⟨SpanObj.a, (), true⟩ :=
      Quot.sound (WeightedColimRel.step (W := unitWeight)
        (Fobj := fun d => (spanDiagX.obj d).obj 0) (Fmap := fun _ _ k => (spanDiagX.map k).app 0)
        SpanHom.ab () true)
    have h2 :
        (weightedColim unitWeight spanDiagX).map SimpMap.d0 e2 =
        Quot.mk _ ⟨SpanObj.a, (), true⟩ :=
      Quot.sound (WeightedColimRel.step (W := unitWeight)
        (Fobj := fun d => (spanDiagX.obj d).obj 0) (Fmap := fun _ _ k => (spanDiagX.map k).app 0)
        SpanHom.ac () true)
    exact h1.trans h2.symm
  have he1 := hh e1
  have he2 := hh e2
  have htriv1 :
      ((SimpHom.comp cocycleSpanX (SimpHom.comp g f)).app 1 e1).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleSpanX g) (f.app 1 e1)
  have htriv2 :
      ((SimpHom.comp cocycleSpanX (SimpHom.comp g f)).app 1 e2).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleSpanX g) (f.app 1 e2)
  have hv1 : (cocycleSpanX.app 1 e1).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = true := rfl
  have hv2 : (cocycleSpanX.app 1 e2).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := rfl
  rw [htriv1, hv1, hd1, hd0] at he1
  rw [htriv2, hv2] at he2
  revert he1 he2
  generalize h ((weightedColim unitWeight spanDiagX).map SimpMap.d1 e2) = a
  generalize h ((weightedColim unitWeight spanDiagX).map SimpMap.d0 e2) = b
  cases a <;> cases b <;> decide

private def isSpanB : SpanObj → Bool
  | .b => true
  | _ => false

private lemma spanHom_from_b {x : SpanObj} (f : SpanHom .b x) : x = .b := by
  cases f
  rfl

private lemma spanHom_from_c {x : SpanObj} (f : SpanHom .c x) : x = .c := by
  cases f
  rfl

private def spanDiagYIsTrue {n : Nat} : ∀ (o : SpanObj), (spanDiagY.obj o).obj n → Bool
  | .a, b => b
  | .b, _ => false
  | .c, _ => false

private def cocycleBarYVal {n : Nat} (b : BarBisimplex unitWeight spanDiagY n n)
    (i j : Fin (n + 1)) : Bool :=
  if spanDiagYIsTrue (b.chain.obj (NerveSimplex.first n)) b.elem then
    xor (isSpanB (b.chain.obj i)) (isSpanB (b.chain.obj j))
  else
    false

private lemma spanDiagY_cocycle_nat {m n : Nat} (φ : SimpMap m n)
    {o1 o2 : SpanObj} (f : SpanHom o1 o2) (x : (spanDiagY.obj o1).obj n)
    (ch : NerveSimplex spanCat n)
    (hb : o2 = ch.obj (φ.fn (NerveSimplex.first m)))
    (i j : Fin (m + 1)) :
    (if spanDiagYIsTrue o2 ((spanDiagY.obj o2).map φ ((spanDiagY.map f).app n x)) then
      xor (isSpanB (ch.obj (φ.fn i))) (isSpanB (ch.obj (φ.fn j)))
     else false) =
    (if spanDiagYIsTrue o1 x then
      xor (isSpanB (ch.obj (φ.fn i))) (isSpanB (ch.obj (φ.fn j)))
     else false) := by
  cases f with
  | id =>
    cases o1 <;> rfl
  | ab =>
    have hfi : SpanHom .b (ch.obj (φ.fn i)) :=
      cast (by rw [← hb]; rfl) (ch.hom (i := φ.fn (NerveSimplex.first m)) (j := φ.fn i) (φ.mono (Nat.zero_le i.val)))
    have hfj : SpanHom .b (ch.obj (φ.fn j)) :=
      cast (by rw [← hb]; rfl) (ch.hom (i := φ.fn (NerveSimplex.first m)) (j := φ.fn j) (φ.mono (Nat.zero_le j.val)))
    have hbi : ch.obj (φ.fn i) = .b := spanHom_from_b hfi
    have hbj : ch.obj (φ.fn j) = .b := spanHom_from_b hfj
    dsimp only [spanDiagYIsTrue]
    rw [hbi, hbj]
    cases x <;> rfl
  | ac =>
    have hfi : SpanHom .c (ch.obj (φ.fn i)) :=
      cast (by rw [← hb]; rfl) (ch.hom (i := φ.fn (NerveSimplex.first m)) (j := φ.fn i) (φ.mono (Nat.zero_le i.val)))
    have hfj : SpanHom .c (ch.obj (φ.fn j)) :=
      cast (by rw [← hb]; rfl) (ch.hom (i := φ.fn (NerveSimplex.first m)) (j := φ.fn j) (φ.mono (Nat.zero_le j.val)))
    have hci : ch.obj (φ.fn i) = .c := spanHom_from_c hfi
    have hcj : ch.obj (φ.fn j) = .c := spanHom_from_c hfj
    dsimp only [spanDiagYIsTrue]
    rw [hci, hcj]
    cases x <;> rfl

private def cocycleBarY : SimpHom (barDiag unitWeight spanDiagY) BG2 where
  app := fun n b =>
    { val := cocycleBarYVal b
      diag_false := fun i => by
        unfold cocycleBarYVal
        split
        · cases isSpanB (b.chain.obj i) <;> rfl
        · rfl
      cocycle := fun i j k => by
        unfold cocycleBarYVal
        split
        · cases isSpanB (b.chain.obj i) <;> cases isSpanB (b.chain.obj j) <;>
            cases isSpanB (b.chain.obj k) <;> rfl
        · rfl }
  nat := fun {m n} φ b => by
    rcases b with ⟨ch, ⟨⟩, x⟩
    congr 1
    funext i j
    dsimp only [barDiag, barVertMap, barHorizMap, BG2, NerveSimplex.reindex, cocycleBarYVal]
    exact spanDiagY_cocycle_nat φ
      (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x ch rfl i j

private lemma not_equiv_barY_colimY :
    ¬ HasSimpHomotopyEquiv (barDiag unitWeight spanDiagY) (weightedColim unitWeight spanDiagY) := by
  rintro ⟨f, g, hgf, _⟩
  have hcb :
      Nonempty (SimpHomotopy (SimpHom.comp cocycleBarY (SimpHom.comp g f)) cocycleBarY) ∨
      Nonempty (SimpHomotopy cocycleBarY (SimpHom.comp cocycleBarY (SimpHom.comp g f))) := by
    rcases hgf with hH | hH
    · rcases hH with ⟨H⟩
      exact Or.inl ⟨compHomotopyLeft cocycleBarY H⟩
    · rcases hH with ⟨H⟩
      exact Or.inr ⟨compHomotopyLeft cocycleBarY H⟩
  rcases bg2_homotopy_either_edge hcb with ⟨h, hh⟩
  let eb0 : (barDiag unitWeight spanDiagY).obj 1 := ⟨edgeChain (I := spanCat) SpanHom.ab, (), false⟩
  let eb1 : (barDiag unitWeight spanDiagY).obj 1 := ⟨edgeChain (I := spanCat) SpanHom.ab, (), true⟩
  let ec0 : (barDiag unitWeight spanDiagY).obj 1 := ⟨edgeChain (I := spanCat) SpanHom.ac, (), false⟩
  let ec1 : (barDiag unitWeight spanDiagY).obj 1 := ⟨edgeChain (I := spanCat) SpanHom.ac, (), true⟩
  have hd1_0 : (barDiag unitWeight spanDiagY).map SimpMap.d1 eb0 =
      (barDiag unitWeight spanDiagY).map SimpMap.d1 ec0 := by
    dsimp only [barDiag, barVertMap, barHorizMap]
    have hc : (edgeChain (I := spanCat) SpanHom.ab).reindex SimpMap.d1 = (edgeChain (I := spanCat) SpanHom.ac).reindex SimpMap.d1 :=
      (chain0_eq_const _).trans (chain0_eq_const _).symm
    cases hc
    rfl
  have hd1_1 : (barDiag unitWeight spanDiagY).map SimpMap.d1 eb1 =
      (barDiag unitWeight spanDiagY).map SimpMap.d1 ec1 := by
    dsimp only [barDiag, barVertMap, barHorizMap]
    have hc : (edgeChain (I := spanCat) SpanHom.ab).reindex SimpMap.d1 = (edgeChain (I := spanCat) SpanHom.ac).reindex SimpMap.d1 :=
      (chain0_eq_const _).trans (chain0_eq_const _).symm
    cases hc
    rfl
  have hd0_b : (barDiag unitWeight spanDiagY).map SimpMap.d0 eb0 =
      (barDiag unitWeight spanDiagY).map SimpMap.d0 eb1 := rfl
  have hd0_c : (barDiag unitWeight spanDiagY).map SimpMap.d0 ec0 =
      (barDiag unitWeight spanDiagY).map SimpMap.d0 ec1 := rfl
  have heb0 := hh eb0
  have heb1 := hh eb1
  have hec0 := hh ec0
  have hec1 := hh ec1
  have ht_b0 :
      ((SimpHom.comp cocycleBarY (SimpHom.comp g f)).app 1 eb0).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleBarY g) (f.app 1 eb0)
  have ht_b1 :
      ((SimpHom.comp cocycleBarY (SimpHom.comp g f)).app 1 eb1).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleBarY g) (f.app 1 eb1)
  have ht_c0 :
      ((SimpHom.comp cocycleBarY (SimpHom.comp g f)).app 1 ec0).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleBarY g) (f.app 1 ec0)
  have ht_c1 :
      ((SimpHom.comp cocycleBarY (SimpHom.comp g f)).app 1 ec1).val
        ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false :=
    bg2_on_weightedColim_spanDiagY_trivial (SimpHom.comp cocycleBarY g) (f.app 1 ec1)
  have hv_b0 : (cocycleBarY.app 1 eb0).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := rfl
  have hv_b1 : (cocycleBarY.app 1 eb1).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = true := rfl
  have hv_c0 : (cocycleBarY.app 1 ec0).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := rfl
  have hv_c1 : (cocycleBarY.app 1 ec1).val ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = false := rfl
  rw [ht_b0, hv_b0, hd1_0, hd0_b] at heb0
  rw [ht_b1, hv_b1, hd1_1] at heb1
  rw [ht_c0, hv_c0, hd0_c] at hec0
  rw [ht_c1, hv_c1] at hec1
  revert heb0 heb1 hec0 hec1
  generalize h ((barDiag unitWeight spanDiagY).map SimpMap.d1 ec0) = a0
  generalize h ((barDiag unitWeight spanDiagY).map SimpMap.d1 ec1) = a1
  generalize h ((barDiag unitWeight spanDiagY).map SimpMap.d0 eb1) = vb
  generalize h ((barDiag unitWeight spanDiagY).map SimpMap.d0 ec1) = vc
  cases a0 <;> cases a1 <;> cases vb <;> cases vc <;> decide

private theorem homotopyColimitSeparation_proof : HomotopyColimitSeparationWitness := by
  refine ⟨?_, not_equiv_spanX_spanY, not_equiv_barY_colimY, ?_⟩
  · intro x
    refine ⟨spanCollapseEquivFamily x, ?_⟩
    cases x <;> rfl
  · exact (pointwiseHomotopyInvariance_proof spanCat unitWeight spanDiagX spanDiagY spanCollapse).1
      spanCollapseEquivFamily (fun x => by cases x <;> rfl)

end Proofs

end OMA.S_mo_429412

theorem OMA.solution : type_of% @OMA.S_mo_429412.main :=
  ⟨OMA.S_mo_429412.barWeightResolution_proof,
   OMA.S_mo_429412.barAsWeightedColimit_proof,
   OMA.S_mo_429412.pointwiseHomotopyInvariance_proof,
   OMA.S_mo_429412.homotopyColimitSeparation_proof⟩
