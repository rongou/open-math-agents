import Mathlib.Init

/-!
# K-projective complexes of condensed abelian groups and stability under cardinal enlargement

In the condensed setting, condensed abelian groups are built as the union over strong-limit
cutoff cardinals `κ` of the Grothendieck abelian categories `CondAb_κ` of `κ`-condensed abelian
groups, each of which has enough projectives and whose enlargement functors
`i : CondAb_κ → CondAb_{κ'}` (`κ < κ'`) are exact, preserve small colimits (in particular
sequential colimits), and preserve projective objects.

Because `K`-projectivity is defined by orthogonality against all acyclic complexes in the ambient
category, passing from `κ` to `κ' > κ` introduces new acyclic complexes. Using Spaltenstein's
semi-projective (Property `(P)`) complexes—complexes equipped with an exhaustive sequential
filtration `0 = F_0 P ⊆ F_1 P ⊆ ⋯` that is degreewise split with projective quotients having
zero induced differential—we state:
1. Every semi-projective cochain complex in a preadditive category is `K`-projective.
2. Any additive functor `i : C → C'` preserving sequential colimits and projective objects
   preserves semi-projectivity, and therefore sends every semi-projective complex in `C` to a
   `K`-projective complex in `C'` (resolving the stability of `K`-projective resolutions under
   cardinal enlargement `κ < κ'`).
3. For any `K`-projective complex `P` and any chain map `s : X → Y` with an acyclic mapping cone,
   post-composition by `s` induces a bijection on chain-homotopy classes
   `Hom_{K(C)}(P, X) → Hom_{K(C)}(P, Y)`.
-/

namespace OMA.S_mo_496693

universe u

/-- A preadditive category (enriched in abelian groups), with diagrammatic composition. -/
structure PreaddCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  zero : (X Y : Obj) → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  neg_add_cancel : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_add : ∀ {X Y Z} (f : Hom X Y) (g1 g2 : Hom Y Z),
    comp f (add g1 g2) = add (comp f g1) (comp f g2)
  add_comp : ∀ {X Y Z} (f1 f2 : Hom X Y) (g : Hom Y Z),
    comp (add f1 f2) g = add (comp f1 g) (comp f2 g)

/-- An additive functor between preadditive categories. -/
structure AddFunctor (C D : PreaddCat.{u}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)
  map_add : ∀ {X Y} (f g : C.Hom X Y), map (C.add f g) = D.add (map f) (map g)

/-- A morphism `e : X → Y` is an epimorphism. -/
def IsEpi (C : PreaddCat.{u}) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Y Z), C.comp e u = C.comp e v → u = v

/-- An object `Q` is projective iff every morphism out of `Q` lifts along every epimorphism. -/
def IsProjective (C : PreaddCat.{u}) (Q : C.Obj) : Prop :=
  ∀ {X Y : C.Obj} (e : C.Hom X Y), IsEpi C e →
    ∀ (g : C.Hom Q Y), ∃ s : C.Hom Q X, C.comp s e = g

/-- A morphism `ι : K → X` is a kernel of `f : X → Y`. -/
def IsKernel (C : PreaddCat.{u}) {K X Y : C.Obj} (ι : C.Hom K X) (f : C.Hom X Y) : Prop :=
  C.comp ι f = C.zero K Y ∧
    ∀ {W : C.Obj} (g : C.Hom W X), C.comp g f = C.zero W Y →
      ∃ u : C.Hom W K, C.comp u ι = g ∧ ∀ v : C.Hom W K, C.comp v ι = g → v = u

/-- A biproduct decomposition `M ≅ A ⊕ B` in a preadditive category. -/
structure Biproduct (C : PreaddCat.{u}) (A B M : C.Obj) where
  inl : C.Hom A M
  inr : C.Hom B M
  fst : C.Hom M A
  snd : C.Hom M B
  inl_fst : C.comp inl fst = C.id A
  inr_snd : C.comp inr snd = C.id B
  inl_snd : C.comp inl snd = C.zero A B
  inr_fst : C.comp inr fst = C.zero B A
  total : C.add (C.comp fst inl) (C.comp snd inr) = C.id M

/-- A sequential diagram `X_0 → X_1 → X_2 → ⋯` in `C`. -/
structure SeqSystem (C : PreaddCat.{u}) where
  obj : Nat → C.Obj
  step : (n : Nat) → C.Hom (obj n) (obj (n + 1))

/-- The image of a sequential diagram under an additive functor. -/
def mapSeqSystem {C D : PreaddCat.{u}} (F : AddFunctor C D) (S : SeqSystem C) : SeqSystem D where
  obj n := F.obj (S.obj n)
  step n := F.map (S.step n)

/-- Universal property of a sequential colimit `(pt, ι)` of `S`. -/
structure IsSeqColimit {C : PreaddCat.{u}} (S : SeqSystem C)
    (pt : C.Obj) (ι : (n : Nat) → C.Hom (S.obj n) pt) : Prop where
  comm : ∀ n, C.comp (S.step n) (ι (n + 1)) = ι n
  exists_desc : ∀ {Y : C.Obj} (f : (n : Nat) → C.Hom (S.obj n) Y),
    (∀ n, C.comp (S.step n) (f (n + 1)) = f n) →
    ∃ u : C.Hom pt Y, ∀ n, C.comp (ι n) u = f n
  uniq : ∀ {Y : C.Obj} {u v : C.Hom pt Y},
    (∀ n, C.comp (ι n) u = C.comp (ι n) v) → u = v

/-- An additive functor preserves all sequential colimits. -/
def PreservesSeqColimits {C D : PreaddCat.{u}} (F : AddFunctor C D) : Prop :=
  ∀ (S : SeqSystem C) (pt : C.Obj) (ι : (n : Nat) → C.Hom (S.obj n) pt),
    IsSeqColimit S pt ι →
    IsSeqColimit (mapSeqSystem F S) (F.obj pt) (fun n => F.map (ι n))

/-- An unbounded `ℤ`-indexed cochain complex in `C`. -/
structure CochainComplex (C : PreaddCat.{u}) where
  obj : Int → C.Obj
  d : ∀ {i j : Int}, i + 1 = j → C.Hom (obj i) (obj j)
  d_comp_d : ∀ {i j k : Int} (hij : i + 1 = j) (hjk : j + 1 = k),
    C.comp (d hij) (d hjk) = C.zero (obj i) (obj k)

/-- A chain map between cochain complexes. -/
structure ChainMap {C : PreaddCat.{u}} (X Y : CochainComplex C) where
  f : (k : Int) → C.Hom (X.obj k) (Y.obj k)
  comm : ∀ {i j : Int} (h : i + 1 = j), C.comp (f i) (Y.d h) = C.comp (X.d h) (f j)

/-- The zero chain map between two cochain complexes. -/
def zeroChainMap {C : PreaddCat.{u}} (X Y : CochainComplex C) : ChainMap X Y where
  f k := C.zero (X.obj k) (Y.obj k)
  comm {i j} h := by
    have h1 : C.add (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h))
        (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)) =
        C.add (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)) (C.zero (X.obj i) (Y.obj j)) := by
      rw [← C.add_comp, C.zero_add, C.add_comm, C.zero_add]
    have h2 : C.add (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j)))
        (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))) =
        C.add (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))) (C.zero (X.obj i) (Y.obj j)) := by
      rw [← C.comp_add, C.zero_add, C.add_comm, C.zero_add]
    have hl : C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h) = C.zero (X.obj i) (Y.obj j) := by
      calc
        C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)
            = C.add (C.zero (X.obj i) (Y.obj j)) (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)) :=
              (C.zero_add _).symm
        _ = C.add (C.add (C.neg (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)) := by rw [C.neg_add_cancel]
        _ = C.add (C.neg (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.add (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h))
                (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h))) := C.add_assoc _ _ _
        _ = C.add (C.neg (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.add (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h))
                (C.zero (X.obj i) (Y.obj j))) := by rw [h1]
        _ = C.add (C.add (C.neg (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.comp (C.zero (X.obj i) (Y.obj i)) (Y.d h)))
              (C.zero (X.obj i) (Y.obj j)) := (C.add_assoc _ _ _).symm
        _ = C.add (C.zero (X.obj i) (Y.obj j)) (C.zero (X.obj i) (Y.obj j)) := by
              rw [C.neg_add_cancel]
        _ = C.zero (X.obj i) (Y.obj j) := C.zero_add _
    have hr : C.comp (X.d h) (C.zero (X.obj j) (Y.obj j)) = C.zero (X.obj i) (Y.obj j) := by
      calc
        C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))
            = C.add (C.zero (X.obj i) (Y.obj j)) (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))) :=
              (C.zero_add _).symm
        _ = C.add (C.add (C.neg (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))) := by rw [C.neg_add_cancel]
        _ = C.add (C.neg (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.add (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j)))
                (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j)))) := C.add_assoc _ _ _
        _ = C.add (C.neg (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.add (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j)))
                (C.zero (X.obj i) (Y.obj j))) := by rw [h2]
        _ = C.add (C.add (C.neg (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.comp (X.d h) (C.zero (X.obj j) (Y.obj j))))
              (C.zero (X.obj i) (Y.obj j)) := (C.add_assoc _ _ _).symm
        _ = C.add (C.zero (X.obj i) (Y.obj j)) (C.zero (X.obj i) (Y.obj j)) := by
              rw [C.neg_add_cancel]
        _ = C.zero (X.obj i) (Y.obj j) := C.zero_add _
    rw [hl, hr]

/-- Composition of chain maps. -/
def compChainMap {C : PreaddCat.{u}} {X Y Z : CochainComplex C}
    (u : ChainMap X Y) (v : ChainMap Y Z) : ChainMap X Z where
  f k := C.comp (u.f k) (v.f k)
  comm {i j} h := by
    rw [C.comp_assoc, v.comm h, ← C.comp_assoc, u.comm h, C.comp_assoc]

/-- A chain homotopy between two chain maps `u, v : X → Y`. -/
structure ChainHomotopy {C : PreaddCat.{u}} {X Y : CochainComplex C}
    (u v : ChainMap X Y) where
  h : ∀ {i j : Int}, i + 1 = j → C.Hom (X.obj j) (Y.obj i)
  homotopy : ∀ {i j k : Int} (hij : i + 1 = j) (hjk : j + 1 = k),
    C.add (C.comp (h hij) (Y.d hij)) (C.comp (X.d hjk) (h hjk)) =
      C.add (u.f j) (C.neg (v.f j))

/-- A cochain complex `A` is acyclic iff at every degree `j`, `d^{j-1}` factors as an
    epimorphism onto `ker(d^j)`. -/
def IsAcyclic (C : PreaddCat.{u}) (A : CochainComplex C) : Prop :=
  ∀ {i j k : Int} (hij : i + 1 = j) (hjk : j + 1 = k),
    ∃ (Z : C.Obj) (ι : C.Hom Z (A.obj j)) (p : C.Hom (A.obj i) Z),
      IsKernel C ι (A.d hjk) ∧ IsEpi C p ∧ C.comp p ι = A.d hij

/-- A cochain complex `P` is `K`-projective iff every chain map from `P` to any acyclic
    complex is null-homotopic. -/
def IsKProjective (C : PreaddCat.{u}) (P : CochainComplex C) : Prop :=
  ∀ (A : CochainComplex C), IsAcyclic C A →
    ∀ (f : ChainMap P A), Nonempty (ChainHomotopy f (zeroChainMap P A))

/-- The image of a cochain complex under an additive functor. -/
def mapComplex {C D : PreaddCat.{u}} (F : AddFunctor C D) (X : CochainComplex C) :
    CochainComplex D where
  obj k := F.obj (X.obj k)
  d {i j} h := F.map (X.d h)
  d_comp_d {i j k} hij hjk := by
    rw [← F.map_comp, X.d_comp_d hij hjk]
    have h0 : D.add (F.map (C.zero (X.obj i) (X.obj k)))
        (F.map (C.zero (X.obj i) (X.obj k))) =
        D.add (F.map (C.zero (X.obj i) (X.obj k)))
          (D.zero (F.obj (X.obj i)) (F.obj (X.obj k))) := by
      rw [← F.map_add, C.zero_add, D.add_comm, D.zero_add]
    calc
      F.map (C.zero (X.obj i) (X.obj k))
          = D.add (D.zero (F.obj (X.obj i)) (F.obj (X.obj k)))
              (F.map (C.zero (X.obj i) (X.obj k))) := (D.zero_add _).symm
      _ = D.add (D.add (D.neg (F.map (C.zero (X.obj i) (X.obj k))))
            (F.map (C.zero (X.obj i) (X.obj k))))
            (F.map (C.zero (X.obj i) (X.obj k))) := by rw [D.neg_add_cancel]
      _ = D.add (D.neg (F.map (C.zero (X.obj i) (X.obj k))))
            (D.add (F.map (C.zero (X.obj i) (X.obj k)))
              (F.map (C.zero (X.obj i) (X.obj k)))) := D.add_assoc _ _ _
      _ = D.add (D.neg (F.map (C.zero (X.obj i) (X.obj k))))
            (D.add (F.map (C.zero (X.obj i) (X.obj k)))
              (D.zero (F.obj (X.obj i)) (F.obj (X.obj k)))) := by rw [h0]
      _ = D.add (D.add (D.neg (F.map (C.zero (X.obj i) (X.obj k))))
            (F.map (C.zero (X.obj i) (X.obj k))))
            (D.zero (F.obj (X.obj i)) (F.obj (X.obj k))) := (D.add_assoc _ _ _).symm
      _ = D.add (D.zero (F.obj (X.obj i)) (F.obj (X.obj k)))
            (D.zero (F.obj (X.obj i)) (F.obj (X.obj k))) := by rw [D.neg_add_cancel]
      _ = D.zero (F.obj (X.obj i)) (F.obj (X.obj k)) := D.zero_add _

/-- A semi-projective (Spaltenstein Property `(P)`) filtration of a cochain complex `P`:
    an exhaustive sequential filtration `0 = F_0 P → F_1 P → F_2 P → ⋯` whose transition maps
    are degreewise split with projective complements `Q_n^k` and zero induced differential on
    the quotients `Q_n^• = F_{n+1} P^• / F_n P^•`. -/
structure SemiProjFiltration (C : PreaddCat.{u}) (P : CochainComplex C) where
  F : Nat → CochainComplex C
  step : (n : Nat) → ChainMap (F n) (F (n + 1))
  toP : (n : Nat) → ChainMap (F n) P
  base_zero : ∀ k : Int, C.id ((F 0).obj k) = C.zero ((F 0).obj k) ((F 0).obj k)
  exhaustive : ∀ k : Int,
    IsSeqColimit
      { obj := fun n => (F n).obj k, step := fun n => (step n).f k }
      (P.obj k) (fun n => (toP n).f k)
  Q : Nat → Int → C.Obj
  Q_proj : ∀ n k, IsProjective C (Q n k)
  split : ∀ n k, Biproduct C ((F n).obj k) (Q n k) ((F (n + 1)).obj k)
  split_inl : ∀ n k, (split n k).inl = (step n).f k
  diff_quot_zero : ∀ (n : Nat) {i j : Int} (h : i + 1 = j),
    C.comp (split n i).inr (C.comp ((F (n + 1)).d h) (split n j).snd) =
      C.zero (Q n i) (Q n j)

/-- A cochain complex is semi-projective iff it admits a Spaltenstein Property `(P)` filtration. -/
def IsSemiProjective (C : PreaddCat.{u}) (P : CochainComplex C) : Prop :=
  Nonempty (SemiProjFiltration C P)

/-- Witness that `M` is the mapping cone of a chain map `s : X → Y`, with degreewise biproduct
    `M^k ≅ X^{k+1} ⊕ Y^k` and differential `(x, y) ↦ (-d_X x, s(x) + d_Y y)`. -/
structure IsMappingCone {C : PreaddCat.{u}} {X Y : CochainComplex C}
    (s : ChainMap X Y) (M : CochainComplex C) where
  biprod : (k : Int) → Biproduct C (X.obj (k + 1)) (Y.obj k) (M.obj k)
  d_inl : ∀ {i j : Int} (h : i + 1 = j),
    C.comp (biprod i).inl (M.d h) =
      C.add
        (C.comp (C.neg (X.d (congrArg (· + 1) h))) (biprod j).inl)
        (C.comp (h ▸ s.f (i + 1)) (biprod j).inr)
  d_inr : ∀ {i j : Int} (h : i + 1 = j),
    C.comp (biprod i).inr (M.d h) = C.comp (Y.d h) (biprod j).inr

/-- Main theorem (MO 496693):
    1. Every semi-projective cochain complex in a preadditive category `C` is `K`-projective.
    2. Any additive functor `i : C → C'` preserving sequential colimits and projective objects
       (such as the cardinal enlargement `CondAb_κ ↪ CondAb_{κ'}`) preserves semi-projectivity
       and sends every semi-projective complex in `C` to a `K`-projective complex in `C'`.
    3. For any `K`-projective complex `P` and any chain map `s : X → Y` admitting an acyclic
       mapping cone `M`, post-composition by `s` induces a bijection on chain-homotopy classes
       `Hom_{K(C)}(P, X) → Hom_{K(C)}(P, Y)`. -/
theorem main :
    (∀ (C : PreaddCat.{u}) (P : CochainComplex C),
      IsSemiProjective C P → IsKProjective C P) ∧
    (∀ (C C' : PreaddCat.{u}) (i : AddFunctor C C'),
      PreservesSeqColimits i →
      (∀ Q : C.Obj, IsProjective C Q → IsProjective C' (i.obj Q)) →
      ∀ (P : CochainComplex C), IsSemiProjective C P →
        IsSemiProjective C' (mapComplex i P) ∧ IsKProjective C' (mapComplex i P)) ∧
    (∀ (C : PreaddCat.{u}) (P X Y M : CochainComplex C) (s : ChainMap X Y),
      IsKProjective C P →
      Nonempty (IsMappingCone s M) →
      IsAcyclic C M →
      (∀ f g : ChainMap P X,
        Nonempty (ChainHomotopy (compChainMap f s) (compChainMap g s)) →
        Nonempty (ChainHomotopy f g)) ∧
      (∀ g : ChainMap P Y,
        ∃ f : ChainMap P X,
          Nonempty (ChainHomotopy (compChainMap f s) g))) := by
  sorry

end OMA.S_mo_496693
