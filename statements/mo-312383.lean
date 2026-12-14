import Mathlib

namespace OMA.S_mo_312383

open CategoryTheory

universe u

/-- A finite pointed set with `n` non-basepoint elements. -/
abbrev FinPointed (n : ℕ) := Option (Fin n)

abbrev BasedMap (m n : ℕ) :=
  { f : FinPointed m → FinPointed n // f none = none }

def BasedMap.id (n : ℕ) : BasedMap n n := ⟨fun x => x, rfl⟩

def BasedMap.comp {m n k : ℕ} (g : BasedMap n k) (f : BasedMap m n) : BasedMap m k :=
  ⟨g.val ∘ f.val, (congrArg g.val f.property).trans g.property⟩

/-- Collapse the right summand of the wedge. -/
def wedgeFst (m n : ℕ) : BasedMap (m + n) m :=
  ⟨fun x => x.bind (fun i => (finSumFinEquiv.symm i).elim some (fun _ => none)), rfl⟩

/-- Collapse the left summand of the wedge. -/
def wedgeSnd (m n : ℕ) : BasedMap (m + n) n :=
  ⟨fun x => x.bind (fun i => (finSumFinEquiv.symm i).elim (fun _ => none) some), rfl⟩

structure GammaSpace where
  obj : ℕ → TopCat.{u}
  point : (n : ℕ) → obj n
  map : {m n : ℕ} → BasedMap m n → C(obj m, obj n)
  map_point : ∀ {m n : ℕ} (f : BasedMap m n), map f (point m) = point n
  map_id : ∀ n : ℕ, map (BasedMap.id n) = ContinuousMap.id (obj n)
  map_comp : ∀ {m n k : ℕ} (g : BasedMap n k) (f : BasedMap m n),
    map (g.comp f) = (map g).comp (map f)
  reduced : Subsingleton (obj 0)

def segalMap (F : GammaSpace.{u}) (m n : ℕ) : C(F.obj (m + n), F.obj m × F.obj n) :=
  (F.map (wedgeFst m n)).prodMk (F.map (wedgeSnd m n))

def pathComponentMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))

def homotopyGroupMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (x : X) : HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map
    (fun p => ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

def WeakHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  Function.Bijective (pathComponentMap f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (homotopyGroupMap f (n + 1) x)

def IntegralHomologyIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∀ n : ℕ,
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))

def HomologicallySpecial (F : GammaSpace.{u}) : Prop :=
  ∀ m n : ℕ, IntegralHomologyIso (segalMap F m n)

def Special (F : GammaSpace.{u}) : Prop :=
  ∀ m n : ℕ, WeakHomotopyEquiv (segalMap F m n)

/--
Gregory Arone, https://mathoverflow.net/questions/312383

Question 2 asks whether there exists a homologically special Γ-space that fails to be special.

In the opening sentence, the pointed functor is covariant, preserves basepoints,
and sends the one-point set to a one-point space, as for a pointed functor
preserving the zero object. The domain is represented by its skeleton, indexed
by the number of non-basepoint elements, with `none` as basepoint. The natural map in the next sentence
pairs the images of the two wedge collapse maps, with the product topology.
Its weak homotopy equivalence test uses a bijection on path components and on
positive homotopy groups at every source point. The following sentence calls
for integral homology isomorphisms, implemented as induced maps on unreduced
singular homology in every nonnegative degree with coefficients in ℤ, lifted
to the universe of the spaces.

Not stated here: Question 1 asks for literature, and Question 3 is a separate
delooping question about the extension to spaces.

Lean evaluated both wedge projections on every element for all nine pairs of
summands with zero, one, or two non-basepoint elements each. The results agreed
with retaining the index on its own summand and collapsing the other summand
to the basepoint, including the common basepoint.
-/
theorem main : ∃ F : GammaSpace.{u}, HomologicallySpecial F ∧ ¬ Special F := by
  sorry

end OMA.S_mo_312383
