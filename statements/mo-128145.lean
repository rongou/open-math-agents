import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs

/-!
# Cocompleteness of the category of small $A_\infty$-categories (MO 128145)

We formalize small (non-unital) $A_\infty$-categories and $A_\infty$-functors
over an arbitrary field $K$, following the standard cohomological grading
conventions (e.g., Seidel, Lefèvre-Hasegawa, Ornaghi 2026).

The main theorem asserts that the category of small $A_\infty$-categories over
any field $K$ is not cocomplete: there exists a parallel pair of
$A_\infty$-functors $f, g : \mathscr{A} \rightrightarrows \mathscr{B}$ that
admits no coequalizer.
-/

namespace OMA.S_mo_128145

/-- The Koszul sign $(-1)^t$ for an integer shifted degree $t$. -/
def sign (t : ℤ) : ℤ :=
  if t % 2 = 0 then 1 else -1

/-- Sum of a list of elements in an additive commutative group. -/
def listSum {M : Type} [AddCommGroup M] : List M → M
  | [] => 0
  | a :: l => a + listSum l

/-- Composable paths of homogeneous morphisms in a graded quiver, indexed by
source object, target object, and total shifted degree $\sum_i (\deg f_i - 1)$. -/
inductive Path (Obj : Type) (Hom : Obj → Obj → ℤ → Type) :
    Obj → Obj → ℤ → Type where
  | nil (x : Obj) : Path Obj Hom x x 0
  | cons {x y z : Obj} {d t : ℤ} :
      Hom x y d → Path Obj Hom y z t → Path Obj Hom x z ((d - 1) + t)

/-- Number of morphisms in a composable path. -/
def Path.length {Obj : Type} {Hom : Obj → Obj → ℤ → Type} {x y : Obj} {t : ℤ} :
    Path Obj Hom x y t → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

/-- Reindex a path along an equality of shifted degrees. -/
def Path.cast {Obj : Type} {Hom : Obj → Obj → ℤ → Type} {x y : Obj} {t₁ t₂ : ℤ}
    (h : t₁ = t₂) (p : Path Obj Hom x y t₁) : Path Obj Hom x y t₂ :=
  h ▸ p

/-- Concatenation of composable paths. -/
def Path.append {Obj : Type} {Hom : Obj → Obj → ℤ → Type} {x y z : Obj} {t₁ t₂ : ℤ} :
    Path Obj Hom x y t₁ → Path Obj Hom y z t₂ → Path Obj Hom x z (t₁ + t₂)
  | .nil _, q => q.cast (by omega)
  | .cons f p, q => (Path.cons f (p.append q)).cast (by omega)

/-- All splittings of a path into a nonempty prefix and a strictly shorter suffix. -/
def nonemptySplits {Obj : Type} {Hom : Obj → Obj → ℤ → Type} {x y : Obj} {t : ℤ} :
    (p : Path Obj Hom x y t) →
    List ((u : Obj) × (tq : ℤ) × (tr : ℤ) × (PLift (tq + tr = t)) ×
      Path Obj Hom x u tq × { r : Path Obj Hom u y tr // r.length < p.length })
  | .nil _ => []
  | .cons (y := y') (d := d) (t := t') f p =>
    ⟨y', d - 1, t', ⟨rfl⟩, (Path.cons f (Path.nil y')).cast (by omega), ⟨p, Nat.lt_succ_self _⟩⟩ ::
    (nonemptySplits p).map fun ⟨u, tq, tr, ⟨h⟩, q, ⟨r, hr⟩⟩ =>
      ⟨u, (d - 1) + tq, tr, ⟨by omega⟩, Path.cons f q, ⟨r, Nat.lt_trans hr (Nat.lt_succ_self _)⟩⟩

/-- Bar differential terms of a path under an $A_\infty$-operation family `m`,
returning all `(sign, contractedPath)` pairs of shifted degree `t + 1`. -/
def barDiff {Obj : Type} {Hom : Obj → Obj → ℤ → Type}
    (m : ∀ {x y : Obj} {t : ℤ}, Path Obj Hom x y t → Hom x y (t + 2))
    {x y : Obj} {t : ℤ} :
    Path Obj Hom x y t → List (ℤ × Path Obj Hom x y (t + 1))
  | .nil _ => []
  | .cons (d := d) f rest =>
    let headTerms := (nonemptySplits (Path.cons f rest)).map fun ⟨_, _, _, ⟨h⟩, q, ⟨r, _⟩⟩ =>
      (1, (Path.cons (m q) r).cast (by omega))
    let tailTerms := (barDiff m rest).map fun (ε, p') =>
      (sign (d - 1) * ε, (Path.cons f p').cast (by omega))
    headTerms ++ tailTerms

/-- All partitions of a path into nonempty subpaths mapped through `F`. -/
def barMap {Obj₁ Obj₂ : Type} {Hom₁ : Obj₁ → Obj₁ → ℤ → Type} {Hom₂ : Obj₂ → Obj₂ → ℤ → Type}
    (obj : Obj₁ → Obj₂)
    (F : ∀ {x y : Obj₁} {t : ℤ}, Path Obj₁ Hom₁ x y t → Hom₂ (obj x) (obj y) (t + 1)) :
    ∀ {x y : Obj₁} {t : ℤ}, Path Obj₁ Hom₁ x y t → List (Path Obj₂ Hom₂ (obj x) (obj y) t)
  | x, _, _, .nil _ => [.nil (obj x)]
  | _, _, _, .cons f rest =>
    (nonemptySplits (Path.cons f rest)).flatMap fun ⟨_, _, _, ⟨h⟩, q, ⟨r, _⟩⟩ =>
      (barMap obj F r).map fun r' => (Path.cons (F q) r').cast (by omega)
termination_by _ _ _ p => p.length

/-- A small (non-unital) $A_\infty$-category over a field $K$. -/
structure AInfCat (K : Type) [Field K] where
  Obj : Type
  Hom : Obj → Obj → ℤ → Type
  instAddCommGroup : ∀ x y d, AddCommGroup (Hom x y d)
  instModule : ∀ x y d, Module K (Hom x y d)
  m : ∀ {x y : Obj} {t : ℤ}, Path Obj Hom x y t → Hom x y (t + 2)
  m_nil : ∀ x, m (.nil x) = 0
  m_add : ∀ {x y z w : Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path Obj Hom x y t₁) (f g : Hom y z d) (p₂ : Path Obj Hom z w t₂),
      m (p₁.append (.cons (f + g) p₂)) =
        m (p₁.append (.cons f p₂)) + m (p₁.append (.cons g p₂))
  m_smul : ∀ {x y z w : Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path Obj Hom x y t₁) (c : K) (f : Hom y z d) (p₂ : Path Obj Hom z w t₂),
      m (p₁.append (.cons (c • f) p₂)) = c • m (p₁.append (.cons f p₂))
  stasheff : ∀ {x y : Obj} {t : ℤ} (p : Path Obj Hom x y t),
      listSum ((barDiff m p).map fun (ε, p') => ε • m p') = 0

instance {K : Type} [Field K] (A : AInfCat K) (x y : A.Obj) (d : ℤ) :
    AddCommGroup (A.Hom x y d) :=
  A.instAddCommGroup x y d

instance {K : Type} [Field K] (A : AInfCat K) (x y : A.Obj) (d : ℤ) :
    Module K (A.Hom x y d) :=
  A.instModule x y d

/-- A (non-unital) $A_\infty$-functor between small $A_\infty$-categories over $K$. -/
structure AInfFunctor {K : Type} [Field K] (A B : AInfCat K) where
  obj : A.Obj → B.Obj
  map : ∀ {x y : A.Obj} {t : ℤ}, Path A.Obj A.Hom x y t → B.Hom (obj x) (obj y) (t + 1)
  map_nil : ∀ x, map (.nil x) = 0
  map_add : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path A.Obj A.Hom x y t₁) (f g : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      map (p₁.append (.cons (f + g) p₂)) =
        map (p₁.append (.cons f p₂)) + map (p₁.append (.cons g p₂))
  map_smul : ∀ {x y z w : A.Obj} {t₁ d t₂ : ℤ}
      (p₁ : Path A.Obj A.Hom x y t₁) (c : K) (f : A.Hom y z d) (p₂ : Path A.Obj A.Hom z w t₂),
      map (p₁.append (.cons (c • f) p₂)) = c • map (p₁.append (.cons f p₂))
  functor_eq : ∀ {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t),
      listSum ((barMap obj map p).map B.m) =
        listSum ((barDiff A.m p).map fun (ε, p') =>
          (by omega : (t + 1) + 1 = t + 2) ▸ (ε • map p'))

/-- The morphism-level composition $(G \circ F)^n$ of two $A_\infty$-functors. -/
def compMap {K : Type} [Field K] {A B C : AInfCat K}
    (G : AInfFunctor B C) (F : AInfFunctor A B)
    {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t) :
    C.Hom (G.obj (F.obj x)) (G.obj (F.obj y)) (t + 1) :=
  listSum ((barMap F.obj F.map p).map G.map)

/-- Equality of the composite $G \circ F_1$ and $G \circ F_2$. -/
def CompEqComp {K : Type} [Field K] {A B C : AInfCat K}
    (G : AInfFunctor B C) (F₁ F₂ : AInfFunctor A B) : Prop :=
  (∀ x, G.obj (F₁.obj x) = G.obj (F₂.obj x)) ∧
  ∀ {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (hx : G.obj (F₁.obj x) = G.obj (F₂.obj x))
    (hy : G.obj (F₁.obj y) = G.obj (F₂.obj y)),
    hx ▸ hy ▸ compMap G F₁ p = compMap G F₂ p

/-- Equality of the composite $G \circ F$ and an $A_\infty$-functor $H$. -/
def CompEq {K : Type} [Field K] {A B C : AInfCat K}
    (G : AInfFunctor B C) (F : AInfFunctor A B) (H : AInfFunctor A C) : Prop :=
  (∀ x, G.obj (F.obj x) = H.obj x) ∧
  ∀ {x y : A.Obj} {t : ℤ} (p : Path A.Obj A.Hom x y t)
    (hx : G.obj (F.obj x) = H.obj x)
    (hy : G.obj (F.obj y) = H.obj y),
    hx ▸ hy ▸ compMap G F p = H.map p

/-- Universal property of a coequalizer $(R, q)$ of two parallel
$A_\infty$-functors $f, g : A \rightrightarrows B$ in the category of small
$A_\infty$-categories over $K$. -/
def IsCoequalizer {K : Type} [Field K] {A B : AInfCat K}
    (f g : AInfFunctor A B) (R : AInfCat K) (q : AInfFunctor B R) : Prop :=
  CompEqComp q f g ∧
  ∀ (C : AInfCat K) (h : AInfFunctor B C),
    CompEqComp h f g → ∃! u : AInfFunctor R C, CompEq u q h

/-- The category of small $A_\infty$-categories over any field $K$ is not
cocomplete: there exists a parallel pair of $A_\infty$-functors with no
coequalizer. -/
theorem main : ∀ (K : Type) [Field K],
    ∃ (A B : AInfCat K) (f g : AInfFunctor A B),
      ¬ ∃ (R : AInfCat K) (q : AInfFunctor B R), IsCoequalizer f g R q := by
  sorry

end OMA.S_mo_128145
