import Mathlib.Logic.Basic

namespace OMA.S_mo_417403

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i ≤ j → toFun i ≤ toFun j

def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  monotone := fun _ _ h => h

def SimplexHom.comp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) :
    SimplexHom l n where
  toFun := fun i => g.toFun (f.toFun i)
  monotone := fun i j h => g.monotone _ _ (f.monotone i j h)

/-- A simplicial set `X : Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) (x : obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- A morphism (natural transformation) of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (φ : SimplexHom m n) (x : X.obj n),
    app m (X.map φ x) = Y.map φ (app n x)

def sId (X : SSet) : SSetHom X X where
  app := fun _ x => x
  naturality := fun _ _ => rfl

def sComp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  naturality := fun φ x => by rw [f.naturality, g.naturality]

/-- A morphism of simplicial sets is a monomorphism if it is levelwise injective. -/
def IsMono {X Y : SSet} (f : SSetHom X Y) : Prop :=
  ∀ (n : Nat) (x y : X.obj n), f.app n x = f.app n y → x = y

/-- An isomorphism in the category of simplicial sets. -/
structure SSetIso (X Y : SSet) where
  toHom : SSetHom X Y
  invHom : SSetHom Y X
  left_inv : sComp invHom toHom = sId X
  right_inv : sComp toHom invHom = sId Y

/-- An isomorphism in the arrow category `sSet^[1]`. -/
structure ArrowIso {A B A' B' : SSet} (f : SSetHom A B) (g : SSetHom A' B') where
  domIso : SSetIso A A'
  codIso : SSetIso B B'
  comm : sComp codIso.toHom f = sComp g domIso.toHom

/-- The standard `n`-simplex `Δ^n`. -/
def stdSimplex (n : Nat) : SSet where
  obj := fun m => SimplexHom m n
  map := fun φ ψ => SimplexHom.comp ψ φ
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The `i`-th horn `Λ^n_i ⊆ Δ^n`: simplices whose image misses some vertex `k ≠ i`. -/
def horn (n i : Nat) : SSet where
  obj := fun m =>
    { f : SimplexHom m n // ∃ k : Fin (n + 1), k.val ≠ i ∧ ∀ j : Fin (m + 1), f.toFun j ≠ k }
  map := fun φ x =>
    ⟨SimplexHom.comp x.val φ,
     let ⟨k, hk, hmiss⟩ := x.property
     ⟨k, hk, fun j => hmiss (φ.toFun j)⟩⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The canonical inclusion `Λ^n_i ↪ Δ^n`. -/
def hornIncl (n i : Nat) : SSetHom (horn n i) (stdSimplex n) where
  app := fun _ x => Subtype.val x
  naturality := fun _ _ => rfl

/-- The inner horn inclusion `Λ^n_i ↪ Δ^n` for `0 < i < n`. -/
def innerHornIncl (n i : Nat) (_hi0 : 0 < i) (_hin : i < n) :
    SSetHom (horn n i) (stdSimplex n) :=
  hornIncl n i

/-- The right horn inclusion `Λ^n_n ↪ Δ^n`. -/
def rightHornIncl (n : Nat) : SSetHom (horn n n) (stdSimplex n) :=
  hornIncl n n

/-- The last edge `[1] → [n]` sending `0 ↦ n - 1` and `1 ↦ n` (for `n ≥ 2`). -/
def lastEdgeMap (n : Nat) (hn : 2 ≤ n) : SimplexHom 1 n where
  toFun := fun j =>
    if j.val = 0 then ⟨n - 1, by omega⟩ else ⟨n, by omega⟩
  monotone := by
    intro a b hab
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    have hab' : a.val ≤ b.val := hab
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, Fin.le_def] <;> omega

/-- The target vertex map `d₀ : [0] → [1]` sending `0 ↦ 1`. -/
def targetVertexMap : SimplexHom 0 1 where
  toFun := fun _ => ⟨1, by omega⟩
  monotone := fun _ _ _ => Nat.le_refl 1

/-- Left lifting property `f ⧄ p` in `sSet`. -/
def HasLLP {A B X S : SSet} (f : SSetHom A B) (p : SSetHom X S) : Prop :=
  ∀ (u : SSetHom A X) (v : SSetHom B S),
    sComp p u = sComp v f →
    ∃ l : SSetHom B X, sComp l f = u ∧ sComp p l = v

/-- The class of morphisms having the left lifting property against a class `Fib`. -/
def LLP (Fib : ∀ {X S : SSet}, SSetHom X S → Prop) {A B : SSet} (f : SSetHom A B) : Prop :=
  ∀ {X S : SSet} (p : SSetHom X S), Fib p → HasLLP f p

/-- An inner fibration is a morphism with the right lifting property against all inner horns. -/
def IsInnerFibration {X S : SSet} (p : SSetHom X S) : Prop :=
  ∀ (n i : Nat) (hi0 : 0 < i) (hin : i < n), HasLLP (innerHornIncl n i hi0 hin) p

/-- An edge `e ∈ X₁` is `p`-Cartesian (Lurie HTT Prop 2.4.1.7) if every lifting problem
    against a right horn `Λ^n_n ↪ Δ^n` (`n ≥ 2`) whose final edge is `e` has a solution. -/
def IsCartesianEdge {X S : SSet} (p : SSetHom X S) (e : X.obj 1) : Prop :=
  ∀ (n : Nat) (hn : 2 ≤ n) (u : SSetHom (horn n n) X) (v : SSetHom (stdSimplex n) S),
    sComp p u = sComp v (rightHornIncl n) →
    u.app 1 (Subtype.mk (lastEdgeMap n hn) ⟨⟨0, by omega⟩, by dsimp only; omega, by
      intro j hj
      have hv := congrArg Fin.val hj
      dsimp only [lastEdgeMap] at hv
      by_cases h0 : j.val = 0 <;> simp [h0] at hv <;> omega⟩) = e →
    ∃ l : SSetHom (stdSimplex n) X, sComp l (rightHornIncl n) = u ∧ sComp p l = v

/-- A Cartesian fibration (Lurie HTT Def 2.4.2.1): an inner fibration with enough
    `p`-Cartesian lifts of edges in `S`. -/
def IsCartesianFibration {X S : SSet} (p : SSetHom X S) : Prop :=
  IsInnerFibration p ∧
  ∀ (e : S.obj 1) (x₁ : X.obj 0),
    p.app 0 x₁ = S.map targetVertexMap e →
    ∃ e' : X.obj 1, IsCartesianEdge p e' ∧ X.map targetVertexMap e' = x₁ ∧ p.app 1 e' = e

/-- Concrete fiber product `X ×_S T` in `sSet`. -/
def sPullback {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) : SSet where
  obj := fun n => { xt : X.obj n × T.obj n // p.app n xt.1 = f.app n xt.2 }
  map := fun φ ⟨⟨x, t⟩, h⟩ =>
    ⟨⟨X.map φ x, T.map φ t⟩, by
      dsimp only
      rw [p.naturality, f.naturality]
      exact congrArg (S.map φ) h⟩
  map_id := fun n ⟨⟨x, t⟩, _⟩ => by
    apply Subtype.ext
    exact Prod.ext (X.map_id n x) (T.map_id n t)
  map_comp := fun g φ ⟨⟨x, t⟩, _⟩ => by
    apply Subtype.ext
    exact Prod.ext (X.map_comp g φ x) (T.map_comp g φ t)

/-- First projection `X ×_S T → X`. -/
def sPullbackFst {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    SSetHom (sPullback p f) X where
  app := fun _ z => z.val.1
  naturality := fun _ _ => rfl

/-- Second projection `X ×_S T → T`. -/
def sPullbackSnd {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    SSetHom (sPullback p f) T where
  app := fun _ z => z.val.2
  naturality := fun _ _ => rfl

/-- Induced map `X ×_{S'} T → X ×_{S'} S` from `f : T → S` over `h : S → S'`. -/
def sPullbackLift {X T S S' : SSet} (p : SSetHom X S') (h : SSetHom S S') (f : SSetHom T S) :
    SSetHom (sPullback p (sComp h f)) (sPullback p h) where
  app := fun n z => ⟨⟨z.val.1, f.app n z.val.2⟩, z.property⟩
  naturality := fun φ z => by
    apply Subtype.ext
    exact Prod.ext rfl (f.naturality φ z.val.2)

/-- Universal property of a pushout square in `sSet`. -/
def IsPushoutSquare {T S T' S' : SSet}
    (f : SSetHom T S) (g : SSetHom T T') (h : SSetHom S S') (F : SSetHom T' S') : Prop :=
  sComp h f = sComp F g ∧
  ∀ (Z : SSet) (u : SSetHom T' Z) (v : SSetHom S Z),
    sComp v f = sComp u g →
    (∃ w : SSetHom S' Z, sComp w F = u ∧ sComp w h = v) ∧
    (∀ w₁ w₂ : SSetHom S' Z,
      sComp w₁ F = u → sComp w₁ h = v →
      sComp w₂ F = u → sComp w₂ h = v → w₁ = w₂)

/-- `F : T' → S'` is a retract of `f : T → S` in the arrow category `sSet^[1]`. -/
def IsRetract {T' S' T S : SSet} (F : SSetHom T' S') (f : SSetHom T S) : Prop :=
  ∃ (iT : SSetHom T' T) (rT : SSetHom T T') (iS : SSetHom S' S) (rS : SSetHom S S'),
    sComp rT iT = sId T' ∧
    sComp rS iS = sId S' ∧
    sComp f iT = sComp iS F ∧
    sComp F rT = sComp rS f

/-- A diagram of simplicial sets indexed by a small category `(J, Hom)`. -/
structure Diag (J : Type) where
  Hom : J → J → Type
  obj : J → SSet
  map : ∀ {j k : J}, Hom j k → SSetHom (obj j) (obj k)

/-- A cocone over a diagram `D` with apex `S`. -/
structure Cocone {J : Type} (D : Diag J) (S : SSet) where
  leg : ∀ j : J, SSetHom (D.obj j) S
  comm : ∀ {j k : J} (u : D.Hom j k), sComp (leg k) (D.map u) = leg j

/-- Universal property of a colimit cocone in `sSet`. -/
def IsColimit {J : Type} (D : Diag J) {S : SSet} (c : Cocone D S) : Prop :=
  ∀ (Z : SSet) (d : Cocone D Z),
    (∃ w : SSetHom S Z, ∀ j : J, sComp w (c.leg j) = d.leg j) ∧
    (∀ w₁ w₂ : SSetHom S Z,
      (∀ j : J, sComp w₁ (c.leg j) = d.leg j) →
      (∀ j : J, sComp w₂ (c.leg j) = d.leg j) → w₁ = w₂)

/-- Pulling back a diagram `D` with cocone `c : D → S` along `p : X → S`. -/
def pullbackDiag {J : Type} (D : Diag J) {S X : SSet} (c : Cocone D S)
    (p : SSetHom X S) : Diag J where
  Hom := D.Hom
  obj := fun j => sPullback p (c.leg j)
  map := fun {j k} u =>
    { app := fun n z =>
        ⟨⟨z.val.1, (D.map u).app n z.val.2⟩, by
          have hc := congrFun (congrArg (fun m => m.app n) (c.comm u)) z.val.2
          exact z.property.trans hc.symm⟩
      naturality := fun φ z => by
        apply Subtype.ext
        exact Prod.ext rfl ((D.map u).naturality φ z.val.2) }

/-- The pulled-back cocone over `pullbackDiag D c p` with apex `X`. -/
def pullbackCocone {J : Type} (D : Diag J) {S X : SSet} (c : Cocone D S)
    (p : SSetHom X S) : Cocone (pullbackDiag D c p) X where
  leg := fun j => sPullbackFst p (c.leg j)
  comm := fun _ => rfl

/-- A well-ordering on an index type `I`. -/
structure IsWellOrder (I : Type) (le : I → I → Prop) : Prop where
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  wf : WellFounded (fun a b => le a b ∧ a ≠ b)

/-- `α` is the immediate predecessor of `β` in `(I, le)`. -/
def IsPred {I : Type} (le : I → I → Prop) (α β : I) : Prop :=
  (le α β ∧ α ≠ β) ∧ ∀ γ, le γ β ∧ γ ≠ β → le γ α

/-- A well-ordered transfinite sequence in `sSet` (continuous at limit stages). -/
structure TransfiniteDiag where
  I : Type
  le : I → I → Prop
  wo : IsWellOrder I le
  bot : I
  bot_le : ∀ a, le bot a
  obj : I → SSet
  map : ∀ {a b : I}, le a b → SSetHom (obj a) (obj b)
  map_id : ∀ a, map (wo.le_refl a) = sId (obj a)
  map_comp : ∀ {a b c : I} (hab : le a b) (hbc : le b c),
    map (wo.le_trans a b c hab hbc) = sComp (map hbc) (map hab)
  limit_colim : ∀ (β : I), β ≠ bot → (¬ ∃ α, IsPred le α β) →
    IsColimit
      { Hom := fun a b => PLift (le a.val b.val)
        obj := fun a : { α : I // le α β ∧ α ≠ β } => obj a.val
        map := fun h => map h.down }
      { leg := fun a => map a.property.1
        comm := fun h => (map_comp h.down _).symm }

/-- The underlying diagram of a `TransfiniteDiag`. -/
def TransfiniteDiag.toDiag (D : TransfiniteDiag) : Diag D.I where
  Hom := fun a b => PLift (D.le a b)
  obj := D.obj
  map := fun h => D.map h.down

/-- `f : A → B` is a transfinite composition of morphisms in `C`. -/
def IsTransfiniteCompOf (C : ∀ {X Y : SSet}, SSetHom X Y → Prop)
    {A B : SSet} (f : SSetHom A B) : Prop :=
  ∃ (D : TransfiniteDiag) (c : Cocone D.toDiag B) (eA : SSetIso A (D.obj D.bot)),
    IsColimit D.toDiag c ∧
    sComp (c.leg D.bot) eA.toHom = f ∧
    ∀ (α β : D.I) (h : IsPred D.le α β), C (D.map h.1.1)

/-- A class of morphisms in `sSet` is weakly saturated if it is closed under
    arrow isomorphisms, pushouts, transfinite compositions, and retracts. -/
def IsWeaklySaturated (W : ∀ {X Y : SSet}, SSetHom X Y → Prop) : Prop :=
  (∀ {A B A' B' : SSet} {f : SSetHom A B} {g : SSetHom A' B'},
    ArrowIso f g → W f → W g) ∧
  (∀ {T S T' S' : SSet} {f : SSetHom T S} {g : SSetHom T T'}
     {h : SSetHom S S'} {F : SSetHom T' S'},
    IsPushoutSquare f g h F → W f → W F) ∧
  (∀ {A B : SSet} {f : SSetHom A B},
    IsTransfiniteCompOf W f → W f) ∧
  (∀ {T' S' T S : SSet} {F : SSetHom T' S'} {f : SSetHom T S},
    IsRetract F f → W f → W F)

/-- The class of inner anodyne morphisms: the smallest weakly saturated class
    containing all middle/inner horn inclusions `Λ^n_i ↪ Δ^n` (`0 < i < n`). -/
inductive InnerAnodyne : ∀ {A B : SSet}, SSetHom A B → Prop
  | horn (n i : Nat) (hi0 : 0 < i) (hin : i < n) :
      InnerAnodyne (innerHornIncl n i hi0 hin)
  | iso {A B A' B' : SSet} {f : SSetHom A B} {g : SSetHom A' B'} :
      ArrowIso f g → InnerAnodyne f → InnerAnodyne g
  | pushout {T S T' S' : SSet} {f : SSetHom T S} {g : SSetHom T T'}
      {h : SSetHom S S'} {F : SSetHom T' S'} :
      IsPushoutSquare f g h F → InnerAnodyne f → InnerAnodyne F
  | transfinite (D : TransfiniteDiag) {A B : SSet} (c : Cocone D.toDiag B)
      (eA : SSetIso A (D.obj D.bot)) (f : SSetHom A B) :
      IsColimit D.toDiag c →
      sComp (c.leg D.bot) eA.toHom = f →
      (∀ (α β : D.I) (h : IsPred D.le α β), InnerAnodyne (D.map h.1.1)) →
      InnerAnodyne f
  | retract {T' S' T S : SSet} {F : SSetHom T' S'} {f : SSetHom T S} :
      IsRetract F f → InnerAnodyne f → InnerAnodyne F

/-- The base-change property `R_W(f : T → S)` of Lurie HTT Proposition 3.3.1.3:
    for every Cartesian fibration `p : X → S`, the pulled-back morphism
    `X ×_S T → X` belongs to `W`. -/
def CartBaseChange (W : ∀ {A B : SSet}, SSetHom A B → Prop)
    {T S : SSet} (f : SSetHom T S) : Prop :=
  ∀ {X : SSet} (p : SSetHom X S), IsCartesianFibration p → W (sPullbackFst p f)

/-- Main theorem for MO-417403 (Lurie HTT Proposition 3.3.1.3 reduction):
    1. Stability of Cartesian fibrations under pullback, pullback pasting, and
       universality of pushouts and arbitrary colimits in `sSet`.
    2. For any class of fibrations `Fib`, `LLP Fib` is weakly saturated; every
       inner anodyne morphism lies in `LLP IsInnerFibration` and is a monomorphism.
    3. For any weakly saturated class `W`, the property `CartBaseChange W` is closed
       under transfinite compositions, pushouts, and retracts.
    4. Reduction to generators: if `CartBaseChange W` holds for all inner horn
       inclusions `Λ^n_i ↪ Δ^n` (`0 < i < n`), then it holds for all inner anodyne
       morphisms. -/
theorem main :
    -- Part 1: Cartesian fibration base-change stability, pasting, and universality of colimits
    ((∀ {X S S' : SSet} (p : SSetHom X S) (g : SSetHom S' S),
        IsCartesianFibration p → IsCartesianFibration (sPullbackSnd p g)) ∧
     (∀ {X S S' T : SSet} (p : SSetHom X S') (h : SSetHom S S') (f : SSetHom T S),
        Nonempty (ArrowIso (sPullbackFst (sPullbackSnd p h) f) (sPullbackLift p h f))) ∧
     (∀ {T S T' S' X : SSet} {f : SSetHom T S} {g : SSetHom T T'}
        {h : SSetHom S S'} {F : SSetHom T' S'} (p : SSetHom X S'),
        IsPushoutSquare f g h F →
        ∃ gX : SSetHom (sPullback p (sComp h f)) (sPullback p F),
          IsPushoutSquare (sPullbackLift p h f) gX (sPullbackFst p h) (sPullbackFst p F)) ∧
     (∀ {J : Type} (D : Diag J) {S X : SSet} (c : Cocone D S) (p : SSetHom X S),
        IsColimit D c → IsColimit (pullbackDiag D c p) (pullbackCocone D c p))) ∧
    -- Part 2: Weak saturation of LLP classes and inner anodyne properties
    ((∀ (Fib : ∀ {X S : SSet}, SSetHom X S → Prop), IsWeaklySaturated (LLP Fib)) ∧
     (∀ {A B : SSet} {f : SSetHom A B},
        InnerAnodyne f → LLP IsInnerFibration f ∧ IsMono f)) ∧
    -- Part 3: Closure of CartBaseChange W under transfinite compositions, pushouts, and retracts
    (∀ (W : ∀ {A B : SSet}, SSetHom A B → Prop), IsWeaklySaturated W →
      (∀ {A B : SSet} {f : SSetHom A B},
        IsTransfiniteCompOf (CartBaseChange W) f → CartBaseChange W f) ∧
      (∀ {T S T' S' : SSet} {f : SSetHom T S} {g : SSetHom T T'}
         {h : SSetHom S S'} {F : SSetHom T' S'},
        IsPushoutSquare f g h F → CartBaseChange W f → CartBaseChange W F) ∧
      (∀ {T' S' T S : SSet} {F : SSetHom T' S'} {f : SSetHom T S},
        IsRetract F f → CartBaseChange W f → CartBaseChange W F)) ∧
    -- Part 4: Full reduction from inner anodyne morphisms to inner horn inclusions
    (∀ (W : ∀ {A B : SSet}, SSetHom A B → Prop), IsWeaklySaturated W →
      (∀ (n i : Nat) (hi0 : 0 < i) (hin : i < n),
        CartBaseChange W (innerHornIncl n i hi0 hin)) →
      ∀ {T S : SSet} {f : SSetHom T S}, InnerAnodyne f → CartBaseChange W f) := by
  sorry

end OMA.S_mo_417403
