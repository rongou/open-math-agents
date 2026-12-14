import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_332759

/-!
Formalization of MathOverflow 332759:
"Homotopy colimits of simplicial objects"

We formalize the explicit computation of homotopy colimits of simplicial diagrams
`F : Δᵒᵖ → M` from first principles:
1. Universal reduction to the 1-truncation `Δᵒᵖ_{≤ 1}`: for any category `C` and any
   simplicial object `X : Δᵒᵖ → C`, cocones over `X` are in canonical bijection with
   coequalizer forks for `d₀, d₁ : X₁ ⇉ X₀`.
2. Explicit geometric realization / coend formula: for any simplicial diagram of
   simplicial sets `F : Δᵒᵖ → sSet`, the coend `∫^{[n] ∈ Δ} Fₙ × Δⁿ` is canonically
   isomorphic to the diagonal simplicial set `diag(F)`.
3. Explicit Bousfield–Kan projective cofibrant replacement `F̃ : Δᵒᵖ → sSet`: equipped
   with a natural augmentation `ε : F̃ → F`, its truncated coequalizer
   `coeq(F̃₁ ⇉ F̃₀)` is canonically isomorphic to the explicit Bousfield–Kan homotopy
   colimit `hocolim^{BK}_{Δᵒᵖ} F`, and `ε` induces the comparison map to `coeq(F₁ ⇉ F₀)`.
4. Necessity of cofibrant replacement: there exists a simplicial diagram `F : Δᵒᵖ → sSet`
   (modeling the classifying space `B(ℤ/2)`) whose naive coequalizer `coeq(F₁ ⇉ F₀)` is
   trivial in degree 1, while both its coend realization and Bousfield–Kan homotopy
   colimit have two distinct 1-simplices.
-/

/-- A morphism in the simplex category `Δ` from `[m]` to `[n]`: a monotone map
`Fin (m + 1) → Fin (n + 1)`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun i := i
  mono _ _ h := h

def SimplexHom.comp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) :
    SimplexHom l n where
  toFun i := g.toFun (f.toFun i)
  mono i j h := g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Standard coface map `δ⁰ : [0] → [1]` sending `0 ↦ 1`. -/
def delta0 : SimplexHom 0 1 where
  toFun _ := ⟨1, Nat.lt_succ_self 1⟩
  mono _ _ _ := Nat.le_refl 1

/-- Standard coface map `δ¹ : [0] → [1]` sending `0 ↦ 0`. -/
def delta1 : SimplexHom 0 1 where
  toFun _ := ⟨0, Nat.zero_lt_succ 1⟩
  mono _ _ _ := Nat.le_refl 0

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A simplicial object `X : Δᵒᵖ → C` in a category `C`. -/
structure SimplicialObj (C : Cat) where
  obj : Nat → C.Obj
  map : {m n : Nat} → SimplexHom m n → C.Hom (obj n) (obj m)
  map_id : ∀ n, map (SimplexHom.id n) = C.id (obj n)
  map_comp : ∀ {l m n} (g : SimplexHom m n) (f : SimplexHom l m),
    map (SimplexHom.comp g f) = C.comp (map f) (map g)

/-- A cocone over a simplicial object `X : Δᵒᵖ → C` with apex `Y`. -/
structure SimplicialCocone {C : Cat} (X : SimplicialObj C) (Y : C.Obj) where
  leg : (n : Nat) → C.Hom (X.obj n) Y
  compat : ∀ {m n} (α : SimplexHom m n), C.comp (leg m) (X.map α) = leg n

/-- A coequalizer fork for the 1-truncation `d₀, d₁ : X₁ ⇉ X₀` with apex `Y`. -/
structure TruncatedFork {C : Cat} (X : SimplicialObj C) (Y : C.Obj) where
  leg0 : C.Hom (X.obj 0) Y
  coeq : C.comp leg0 (X.map delta0) = C.comp leg0 (X.map delta1)

/-- A simplicial set `K : Δᵒᵖ → Set`. -/
structure SSet where
  simplex : Nat → Type
  map : {m n : Nat} → SimplexHom m n → simplex n → simplex m
  map_id : ∀ n x, map (SimplexHom.id n) x = x
  map_comp : ∀ {l m n} (g : SimplexHom m n) (f : SimplexHom l m) x,
    map (SimplexHom.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  toFun : {n : Nat} → X.simplex n → Y.simplex n
  natural : ∀ {m n} (α : SimplexHom m n) (x : X.simplex n),
    toFun (X.map α x) = Y.map α (toFun x)

/-- A simplicial diagram of simplicial sets `F : Δᵒᵖ → sSet`. -/
structure SimplicialSSet where
  level : Nat → SSet
  face : {p q : Nat} → SimplexHom p q → SSetHom (level q) (level p)
  face_id : ∀ p k x, (face (SimplexHom.id p)).toFun (n := k) x = x
  face_comp : ∀ {p q r} (g : SimplexHom q r) (f : SimplexHom p q) k x,
    (face (SimplexHom.comp g f)).toFun (n := k) x =
      (face f).toFun ((face g).toFun (n := k) x)

/-- A natural transformation of simplicial diagrams `F → G`. -/
structure SimplicialSSetHom (F G : SimplicialSSet) where
  comp : (p : Nat) → SSetHom (F.level p) (G.level p)
  comm : ∀ {p q} (α : SimplexHom p q) k (x : (F.level q).simplex k),
    (comp p).toFun ((F.face α).toFun x) = (G.face α).toFun ((comp q).toFun x)

/-- Raw generator `(n, x ∈ Fₙ(k), β : [k] → [n])` of the coend `∫^{[n]} Fₙ × Δⁿ`. -/
structure CoendRaw (F : SimplicialSSet) (k : Nat) where
  deg : Nat
  val : (F.level deg).simplex k
  coord : SimplexHom k deg

/-- Coend equivalence generator `(F(α)(x), β) ~ (x, α ∘ β)`. -/
inductive CoendRel (F : SimplicialSSet) (k : Nat) : CoendRaw F k → CoendRaw F k → Prop
  | step {m n : Nat} (α : SimplexHom m n) (x : (F.level n).simplex k) (β : SimplexHom k m) :
      CoendRel F k ⟨m, (F.face α).toFun x, β⟩ ⟨n, x, SimplexHom.comp α β⟩

/-- The coend geometric realization `∫^{[n] ∈ Δ} Fₙ × Δⁿ` as a simplicial set. -/
def coendRealization (F : SimplicialSSet) : SSet where
  simplex k := Quot (CoendRel F k)
  map γ := Quot.lift
    (fun r => Quot.mk (CoendRel F _)
      ⟨r.deg, (F.level r.deg).map γ r.val, SimplexHom.comp r.coord γ⟩)
    (by
      intro a b h
      cases h with
      | step α x β =>
        dsimp only
        rw [← (F.face α).natural γ x]
        exact Quot.sound (CoendRel.step α ((F.level _).map γ x) (SimplexHom.comp β γ)))
  map_id n q := by
    revert q
    refine Quot.ind (fun r => ?_)
    apply congrArg (Quot.mk _)
    cases r with
    | mk deg val coord =>
      have hv : (F.level deg).map (SimplexHom.id n) val = val := (F.level deg).map_id n val
      have hc : SimplexHom.comp coord (SimplexHom.id n) = coord := rfl
      rw [hv, hc]
  map_comp g f q := by
    revert q
    refine Quot.ind (fun r => ?_)
    apply congrArg (Quot.mk _)
    cases r with
    | mk deg val coord =>
      have hv := (F.level deg).map_comp g f val
      have hc : SimplexHom.comp coord (SimplexHom.comp g f) =
          SimplexHom.comp (SimplexHom.comp coord g) f := rfl
      rw [hv, hc]

/-- The diagonal simplicial set `diag(F)` with `k`-simplices `Fₖ(k)`. -/
def diagSSet (F : SimplicialSSet) : SSet where
  simplex k := (F.level k).simplex k
  map α x := (F.face α).toFun ((F.level _).map α x)
  map_id n x := by
    rw [(F.level n).map_id n x, F.face_id n n x]
  map_comp g f x := by
    rw [(F.level _).map_comp g f x, F.face_comp g f _ _]
    have hnat := (F.face g).natural f ((F.level _).map g x)
    rw [hnat]

/-- A `k`-simplex of the nerve `N(Δᵒᵖ)`: a functor `[k] → Δᵒᵖ`. -/
structure NerveSimplex (k : Nat) where
  obj : Fin (k + 1) → Nat
  mor : ∀ {i j : Fin (k + 1)}, i.val ≤ j.val → SimplexHom (obj j) (obj i)
  mor_id : ∀ i : Fin (k + 1), mor (Nat.le_refl i.val) = SimplexHom.id (obj i)
  mor_comp : ∀ {i j l : Fin (k + 1)} (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val),
    mor (Nat.le_trans hij hjl) = SimplexHom.comp (mor hij) (mor hjl)

/-- Pullback of a nerve simplex along `γ : [m] → [k]`. -/
def NerveSimplex.reindex {m k : Nat} (γ : SimplexHom m k) (σ : NerveSimplex k) :
    NerveSimplex m where
  obj i := σ.obj (γ.toFun i)
  mor hij := σ.mor (γ.mono _ _ hij)
  mor_id i := σ.mor_id (γ.toFun i)
  mor_comp hij hjl := σ.mor_comp (γ.mono _ _ hij) (γ.mono _ _ hjl)

/-- A `k`-simplex of the Bousfield–Kan homotopy colimit `hocolim^{BK}_{Δᵒᵖ} F`. -/
structure BKSimplex (F : SimplicialSSet) (k : Nat) where
  nerve : NerveSimplex k
  val : (F.level (nerve.obj ⟨0, Nat.zero_lt_succ k⟩)).simplex k

/-- The explicit Bousfield–Kan homotopy colimit `hocolim^{BK}_{Δᵒᵖ} F`. -/
def bkHocolim (F : SimplicialSSet) : SSet where
  simplex k := BKSimplex F k
  map γ s :=
    ⟨s.nerve.reindex γ,
      (F.level _).map γ
        ((F.face (s.nerve.mor (Nat.zero_le (γ.toFun ⟨0, Nat.zero_lt_succ _⟩).val))).toFun s.val)⟩
  map_id n s := by
    cases s with
    | mk nerve val =>
      have h0 : nerve.mor (Nat.zero_le (0 : Nat)) = SimplexHom.id (nerve.obj ⟨0, Nat.zero_lt_succ n⟩) :=
        nerve.mor_id ⟨0, Nat.zero_lt_succ n⟩
      have hv : (F.level _).map (SimplexHom.id n)
          ((F.face (nerve.mor (Nat.zero_le 0))).toFun val) = val := by
        rw [h0, F.face_id, (F.level _).map_id]
      exact congrArg (BKSimplex.mk nerve) hv
  map_comp g f s := by
    cases s with
    | mk nerve val =>
      have h0 : (g.toFun ⟨0, Nat.zero_lt_succ _⟩).val ≤
          (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ _⟩)).val :=
        g.mono ⟨0, Nat.zero_lt_succ _⟩ (f.toFun ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _)
      have hmc : nerve.mor (Nat.zero_le (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ _⟩)).val) =
          SimplexHom.comp (nerve.mor (Nat.zero_le (g.toFun ⟨0, Nat.zero_lt_succ _⟩).val))
            (nerve.mor h0) :=
        nerve.mor_comp (i := ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _) h0
      have hv :
          (F.level _).map (SimplexHom.comp g f)
            ((F.face (nerve.mor (Nat.zero_le (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ _⟩)).val))).toFun val) =
          (F.level _).map f
            ((F.face (nerve.mor h0)).toFun
              ((F.level _).map g
                ((F.face (nerve.mor (Nat.zero_le (g.toFun ⟨0, Nat.zero_lt_succ _⟩).val))).toFun val))) := by
        rw [hmc, F.face_comp, (F.level _).map_comp]
        rw [(F.face (nerve.mor h0)).natural g]
      exact congrArg (BKSimplex.mk (nerve.reindex (SimplexHom.comp g f))) hv

/-- A `k`-simplex at level `p` of the Bousfield–Kan projective cofibrant replacement `F̃`. -/
structure BKRepSimplex (F : SimplicialSSet) (p k : Nat) where
  nerve : NerveSimplex k
  anchor : SimplexHom p (nerve.obj ⟨k, Nat.lt_succ_self k⟩)
  val : (F.level (nerve.obj ⟨0, Nat.zero_lt_succ k⟩)).simplex k

/-- The explicit Bousfield–Kan projective cofibrant replacement `F̃ : Δᵒᵖ → sSet`. -/
def bkReplacement (F : SimplicialSSet) : SimplicialSSet where
  level p := {
    simplex := fun k => BKRepSimplex F p k
    map := fun {m k} γ s =>
      ⟨s.nerve.reindex γ,
        SimplexHom.comp
          (s.nerve.mor (Nat.le_of_lt_succ (γ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt))
          s.anchor,
        (F.level _).map γ
          ((F.face (s.nerve.mor (Nat.zero_le (γ.toFun ⟨0, Nat.zero_lt_succ m⟩).val))).toFun s.val)⟩
    map_id := fun n s => by
      cases s with
      | mk nerve anchor val =>
        have ha : SimplexHom.comp (nerve.mor (Nat.le_refl n)) anchor = anchor := by
          rw [nerve.mor_id ⟨n, Nat.lt_succ_self n⟩]
          rfl
        have h0 : nerve.mor (Nat.zero_le (0 : Nat)) =
            SimplexHom.id (nerve.obj ⟨0, Nat.zero_lt_succ n⟩) :=
          nerve.mor_id ⟨0, Nat.zero_lt_succ n⟩
        have hv : (F.level _).map (SimplexHom.id n)
            ((F.face (nerve.mor (Nat.zero_le 0))).toFun val) = val := by
          rw [h0, F.face_id, (F.level _).map_id]
        exact congrArg₂ (BKRepSimplex.mk nerve) ha hv
    map_comp := fun {l m k} g f s => by
      cases s with
      | mk nerve anchor val =>
        have hm : (g.toFun (f.toFun ⟨l, Nat.lt_succ_self l⟩)).val ≤
            (g.toFun ⟨m, Nat.lt_succ_self m⟩).val :=
          g.mono (f.toFun ⟨l, Nat.lt_succ_self l⟩) ⟨m, Nat.lt_succ_self m⟩
            (Nat.le_of_lt_succ (f.toFun ⟨l, Nat.lt_succ_self l⟩).isLt)
        have hmk : (g.toFun ⟨m, Nat.lt_succ_self m⟩).val ≤ k :=
          Nat.le_of_lt_succ (g.toFun ⟨m, Nat.lt_succ_self m⟩).isLt
        have ha : SimplexHom.comp
            (nerve.mor (Nat.le_of_lt_succ (g.toFun (f.toFun ⟨l, Nat.lt_succ_self l⟩)).isLt))
            anchor =
          SimplexHom.comp (nerve.mor hm) (SimplexHom.comp (nerve.mor hmk) anchor) := by
          rw [nerve.mor_comp hm hmk]
          rfl
        have h0 : (g.toFun ⟨0, Nat.zero_lt_succ m⟩).val ≤
            (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ l⟩)).val :=
          g.mono ⟨0, Nat.zero_lt_succ m⟩ (f.toFun ⟨0, Nat.zero_lt_succ l⟩) (Nat.zero_le _)
        have hmc : nerve.mor (Nat.zero_le (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ l⟩)).val) =
            SimplexHom.comp (nerve.mor (Nat.zero_le (g.toFun ⟨0, Nat.zero_lt_succ m⟩).val))
              (nerve.mor h0) :=
          nerve.mor_comp (i := ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _) h0
        have hv :
            (F.level _).map (SimplexHom.comp g f)
              ((F.face (nerve.mor (Nat.zero_le (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ l⟩)).val))).toFun val) =
            (F.level _).map f
              ((F.face (nerve.mor h0)).toFun
                ((F.level _).map g
                  ((F.face (nerve.mor (Nat.zero_le (g.toFun ⟨0, Nat.zero_lt_succ m⟩).val))).toFun val))) := by
          rw [hmc, F.face_comp, (F.level _).map_comp, (F.face (nerve.mor h0)).natural g]
        exact congrArg₂ (BKRepSimplex.mk (nerve.reindex (SimplexHom.comp g f))) ha hv
  }
  face α := {
    toFun := fun s => ⟨s.nerve, SimplexHom.comp s.anchor α, s.val⟩
    natural := fun _ _ => rfl
  }
  face_id _ _ _ := rfl
  face_comp _ _ _ _ := rfl

/-- Coequalizer relation on `G₀` identifying `d₀(x) ~ d₁(x)` for `x ∈ G₁`. -/
inductive CoeqRel (G : SimplicialSSet) (k : Nat) :
    (G.level 0).simplex k → (G.level 0).simplex k → Prop
  | step (x : (G.level 1).simplex k) :
      CoeqRel G k ((G.face delta0).toFun x) ((G.face delta1).toFun x)

/-- The truncated coequalizer `coeq(G₁ ⇉ G₀)` in `sSet`. -/
def truncatedCoeq (G : SimplicialSSet) : SSet where
  simplex k := Quot (CoeqRel G k)
  map γ := Quot.lift
    (fun x => Quot.mk (CoeqRel G _) ((G.level 0).map γ x))
    (by
      intro a b h
      cases h with
      | step x =>
        rw [← (G.face delta0).natural γ x, ← (G.face delta1).natural γ x]
        exact Quot.sound (CoeqRel.step ((G.level 1).map γ x)))
  map_id n q := by
    revert q
    refine Quot.ind (fun x => ?_)
    exact congrArg (Quot.mk _) ((G.level 0).map_id n x)
  map_comp g f q := by
    revert q
    refine Quot.ind (fun x => ?_)
    exact congrArg (Quot.mk _) ((G.level 0).map_comp g f x)

/-- Main theorem for MathOverflow 332759:
1. Universal reduction of simplicial colimits to the 1-truncation `Δᵒᵖ_{≤ 1}`:
   cocones over any simplicial object `X : Δᵒᵖ → C` are in canonical bijection with
   coequalizer forks for `d₀, d₁ : X₁ ⇉ X₀`.
2. Explicit geometric realization / coend formula: for every `F : Δᵒᵖ → sSet`,
   `∫^{[n] ∈ Δ} Fₙ × Δⁿ ≅ diag(F)` as simplicial sets.
3. Explicit Bousfield–Kan projective cofibrant replacement `F̃ : Δᵒᵖ → sSet`:
   there is a natural augmentation `ε : F̃ → F`, the truncated coequalizer
   `coeq(F̃₁ ⇉ F̃₀)` is isomorphic as a simplicial set to `hocolim^{BK}_{Δᵒᵖ} F`, and `ε`
   induces a simplicial comparison map `hocolim^{BK}_{Δᵒᵖ} F → coeq(F₁ ⇉ F₀)`.
4. Necessity of cofibrant replacement: there exists `F : Δᵒᵖ → sSet` whose naive
   coequalizer `coeq(F₁ ⇉ F₀)` is trivial in degree 1 (all 1-simplices coincide), yet
   both `∫^{[n]} Fₙ × Δⁿ` and `coeq(F̃₁ ⇉ F̃₀)` have two distinct 1-simplices. -/
theorem main :
    (∀ (C : Cat) (X : SimplicialObj C) (Y : C.Obj),
      ∃ (toFork : SimplicialCocone X Y → TruncatedFork X Y)
        (ofFork : TruncatedFork X Y → SimplicialCocone X Y),
        (∀ c, (toFork c).leg0 = c.leg 0) ∧
        (∀ c, ofFork (toFork c) = c) ∧
        (∀ f, toFork (ofFork f) = f)) ∧
    (∀ (F : SimplicialSSet),
      ∃ (toDiag : SSetHom (coendRealization F) (diagSSet F))
        (ofDiag : SSetHom (diagSSet F) (coendRealization F)),
        (∀ k x, toDiag.toFun (n := k) (ofDiag.toFun x) = x) ∧
        (∀ k y, ofDiag.toFun (n := k) (toDiag.toFun y) = y)) ∧
    (∀ (F : SimplicialSSet),
      ∃ (aug : SimplicialSSetHom (bkReplacement F) F)
        (toBK : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F))
        (ofBK : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)))
        (cmp : SSetHom (bkHocolim F) (truncatedCoeq F)),
        (∀ k x, toBK.toFun (n := k) (ofBK.toFun x) = x) ∧
        (∀ k y, ofBK.toFun (n := k) (toBK.toFun y) = y) ∧
        (∀ k (s : BKRepSimplex F 0 k),
          cmp.toFun (toBK.toFun (Quot.mk (CoeqRel (bkReplacement F) k) s)) =
            Quot.mk (CoeqRel F k) ((aug.comp 0).toFun s))) ∧
    (∃ (F : SimplicialSSet),
      (∀ x y : (truncatedCoeq F).simplex 1, x = y) ∧
      (∃ u v : (coendRealization F).simplex 1, u ≠ v) ∧
      (∃ u v : (truncatedCoeq (bkReplacement F)).simplex 1, u ≠ v)) := by
  sorry

end OMA.S_mo_332759
