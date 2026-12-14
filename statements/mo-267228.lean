import Mathlib

namespace OMA.S_mo_267228

universe u

abbrev GradedHom (R : Type u) [CommRing R] (O : Type u) :=
  O → O → ℤ → ModuleCat.{u} R

/-- A composable word in the suspended morphism modules, in traversal order. -/
inductive Word {O : Type u} (M : O → O → ℤ → Type u) : O → O → Type u
  | nil (X : O) : Word M X X
  | cons {X Y Z : O} {d : ℤ} (x : M X Y d) (xs : Word M Y Z) : Word M X Z

variable {R : Type u} [CommRing R] {O : Type u}

abbrev HomWord (M : GradedHom R O) := Word (fun X Y d => ↥(M X Y d))

def Word.degree {M : O → O → ℤ → Type u} {X Y : O} : Word M X Y → ℤ
  | .nil _ => 0
  | .cons (d := d) _ xs => d + xs.degree

def Word.length {M : O → O → ℤ → Type u} {X Y : O} : Word M X Y → ℕ
  | .nil _ => 0
  | .cons _ xs => xs.length + 1

def Word.single {M : O → O → ℤ → Type u} {X Y : O} {d : ℤ}
    (x : M X Y d) : Word M X Y :=
  .cons x (.nil Y)

def Word.append {M : O → O → ℤ → Type u} {X Y Z : O}
    (xs : Word M X Y) (ys : Word M Y Z) : Word M X Z :=
  match xs with
  | .nil _ => ys
  | .cons x xs => .cons x (xs.append ys)

def Word.splits {M : O → O → ℤ → Type u} {X Y : O}
    (w : Word M X Y) : List (Σ Z, Word M X Z × Word M Z Y) :=
  match w with
  | .nil X => [⟨X, .nil X, .nil X⟩]
  | .cons (X := X) x xs =>
    ⟨X, .nil X, .cons x xs⟩ ::
      xs.splits.map (fun ⟨Z, p, q⟩ => ⟨Z, .cons x p, q⟩)

/-- The Taylor components of a fixed degree in the suspended convention. -/
abbrev Components (M : GradedHom R O) (f g : O → O) (k : ℤ) :=
  ∀ {X Y} (w : HomWord M X Y), M (f X) (g Y) (w.degree + k)

def inDegree {M : GradedHom R O} {X Y : O} {d : ℤ} (x : M X Y d) :
    ∀ j, M X Y j :=
  fun j => if h : d = j then h ▸ x else 0

def Components.separatelyLinear {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (T : Components M f g k) : Prop :=
  ∀ {A X Y B : O} {d : ℤ} (p : HomWord M A X) (q : HomWord M Y B)
      (x y : M X Y d) (c : R),
    inDegree (M := M) (T (p.append (.cons (x + y) q))) =
      inDegree (M := M) (T (p.append (.cons x q))) +
      inDegree (M := M) (T (p.append (.cons y q))) ∧
    inDegree (M := M) (T (p.append (.cons (c • x) q))) =
      c • inDegree (M := M) (T (p.append (.cons x q)))

def koszul (d : ℤ) : R :=
  if d % 2 = 0 then 1 else -1

/-- The words in the coderivation obtained by applying b to one nonempty block. -/
def barTerms {M : GradedHom R O} (b : Components M id id 1) {X Y : O}
    (w : HomWord M X Y) : List (R × HomWord M X Y) :=
  w.splits.flatMap fun ⟨_, p, rest⟩ =>
    rest.splits.filterMap fun ⟨_, q, s⟩ =>
      if q.length = 0 then none
      else some (koszul (R := R) p.degree, p.append (.cons (b q) s))

def barApply {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (T : Components M f g k) {X Y : O}
    (w : HomWord M X Y) : ∀ j, M (f X) (g Y) j :=
  ((barTerms b w).map fun (c, q) => c • inDegree (M := M) (T q)).sum

/-- The uncurved Stasheff identities on suspended morphisms. -/
structure AInfinityCategory (R : Type u) [CommRing R] where
  Obj : Type u
  hom : GradedHom R Obj
  b : Components hom id id 1
  multilinear : b.separatelyLinear
  uncurved : ∀ X, b (Word.nil X) = 0
  stasheff : ∀ {X Y} (w : HomWord hom X Y), barApply b b w = 0

def functorTerms {M : GradedHom R O} {f : O → O}
    (F : Components M f f 0) (n : ℕ) {X Y : O} (w : HomWord M X Y) :
    List (HomWord M (f X) (f Y)) :=
  match n, w with
  | _, .nil X => [.nil (f X)]
  | 0, .cons _ _ => []
  | n + 1, .cons x xs =>
    xs.splits.flatMap fun ⟨_, p, q⟩ =>
      (functorTerms F n q).map fun tail => .cons (F (.cons x p)) tail

def functorApply {M : GradedHom R O} {f : O → O}
    (b : Components M id id 1) (F : Components M f f 0) {X Y : O}
    (w : HomWord M X Y) : ∀ j, M (f X) (f Y) j :=
  ((functorTerms F w.length w).map fun q => inDegree (M := M) (b q)).sum

structure AInfinityEndofunctor (C : AInfinityCategory R) where
  obj : C.Obj → C.Obj
  map : Components C.hom obj obj 0
  multilinear : map.separatelyLinear
  uncurved : ∀ X, map (Word.nil X) = 0
  commutes : ∀ {X Y} (w : HomWord C.hom X Y), functorApply C.b map w = barApply C.b map w

def identityComponents {M : GradedHom R O} : Components M id id 0
  | _, _, .cons x (.nil _) => by simpa [Word.degree] using x
  | _, _, .nil _ => 0
  | _, _, .cons _ (.cons _ _) => 0

def transformationApply {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (F : Components M f f 0) (G : Components M g g 0)
    (T : Components M f g k) {X Y : O} (w : HomWord M X Y) :
    ∀ j, M (f X) (g Y) j :=
  (w.splits.flatMap fun ⟨_, p, rest⟩ =>
    rest.splits.flatMap fun ⟨_, q, s⟩ =>
      (functorTerms F p.length p).flatMap fun p' =>
        (functorTerms G s.length s).map fun s' =>
          koszul (R := R) (k * p.degree) •
            inDegree (M := M) (b (p'.append (.cons (T q) s')))).sum

structure NaturalTransformation (C : AInfinityCategory R)
    (F : AInfinityEndofunctor C) where
  map : Components C.hom id F.obj (-1)
  multilinear : map.separatelyLinear
  closed : ∀ {X Y} (w : HomWord C.hom X Y),
    transformationApply C.b identityComponents F.map map w + barApply C.b map w = 0

def AInfinityCategory.differential (C : AInfinityCategory R) {X Y : C.Obj} {d : ℤ}
    (x : C.hom X Y d) : C.hom X Y (d + 1) := by
  simpa only [Word.single, Word.degree, add_zero, id_eq] using C.b (Word.single x)

def AInfinityCategory.compose (C : AInfinityCategory R) {X Y Z : C.Obj} {d e : ℤ}
    (x : C.hom X Y d) (y : C.hom Y Z e) : C.hom X Z (d + e + 1) := by
  simpa only [Word.single, Word.degree, add_zero, id_eq] using C.b (Word.cons x (Word.single y))

def HomotopicToId (C : AInfinityCategory R) (X Y : C.Obj)
    (U : ∀ d, C.hom X Y d → ∀ j, C.hom X Y j) : Prop :=
  ∃ H : ∀ d : ℤ, (C.hom X Y d) →ₗ[R] (C.hom X Y (d - 1)),
    ∀ (d : ℤ) (x : C.hom X Y d),
      U d x - inDegree (M := C.hom) x =
        inDegree (M := C.hom) (C.differential (H d x)) +
        inDegree (M := C.hom) (H (d + 1) (C.differential x))

structure Units (C : AInfinityCategory R) where
  unit : ∀ X, C.hom X X (-1)
  closed : ∀ X, C.differential (unit X) = 0
  precompose : ∀ X Y, HomotopicToId C X Y fun _ x =>
    inDegree (M := C.hom) (C.compose (unit X) x)
  postcompose : ∀ X Y, HomotopicToId C X Y fun d x =>
    (-koszul (R := R) d) • inDegree (M := C.hom) (C.compose x (unit Y))

/-- Two degree-zero cycles represent the same class when their difference is a boundary. -/
def AInfinityCategory.Cohomologous (C : AInfinityCategory R) {X Y : C.Obj}
    (x y : C.hom X Y (-1)) : Prop :=
  ∃ h : C.hom X Y (-2),
    x - y = (by
      simpa only [show (-2 : ℤ) + 1 = -1 by decide] using C.differential h)

def IsCohomologyIso {C : AInfinityCategory R} (U : Units C) {a b : C.Obj}
    (m : C.hom a b (-1)) : Prop :=
  C.differential m = 0 ∧
    ∃ n : C.hom b a (-1), C.differential n = 0 ∧
      C.Cohomologous (C.compose m n) (U.unit a) ∧
      C.Cohomologous (C.compose n m) (U.unit b)

def AInfinityEndofunctor.PreservesUnits {C : AInfinityCategory R}
    (F : AInfinityEndofunctor C) (U : Units C) : Prop :=
  ∀ X, C.Cohomologous (F.map (Word.single (U.unit X))) (U.unit (F.obj X))

/--
Yasha, https://mathoverflow.net/questions/267228.

Given a small unital A∞-category and a specified closed degree-zero map m from a to b
whose class in H⁰ is invertible, there is a unital A∞ endofunctor F and a natural
A∞ transformation from the identity to F with F(a) = b and component m at a.

The opening small enriched category and identity functor use the uncurved,
unital A∞ analogue. Objects and morphism modules are small in a common universe,
and the coefficient ring is commutative and arbitrary. Units act by maps chain
homotopic to the identity, and functors preserve the units in H⁰, as in
Lyubashenko and Manzyuk, Definition 3.2, https://arxiv.org/abs/0802.2885.
An isomorphism means a closed map with an inverse modulo boundaries.
The bar degrees are suspended by one, so m and the transformation have degree −1
in the code. The question's equation N_a = m gives equality of representatives
after transport along F(a) = b.

Lyubashenko and Ovsienko, Proposition 8.9, extends the prescribed components
as cycles, https://arxiv.org/pdf/math/0211037#page=45.

Numerical controls checked the Lean bar formulas through arity four in a two-object
graded category over ℤ, comparing the Stasheff and transformation sums to zero
and comparing both sides of the functor equation. The prescribed component was −1.
Through arity five the counts of consecutive-block partitions and nonempty
intervals matched the counts used in the functor and category formulas.
A dg example used the inclusion of ℤ in degree zero into its direct sum with
the contractible complex ℤ → ℤ. Matrix calculations checked the inverse and unit
homotopies, the differential and naturality on 16 basis maps, and composition
on 160 composable pairs of basis maps.

Not stated here: homotopy extension for general subcategories, whose conditions
are left open, and the topological analogy, which motivates the extension.
-/
theorem main :
    ∀ (R : Type u) [CommRing R] (C : AInfinityCategory R)
      (U : Units C) (a b : C.Obj) (m : C.hom a b (-1)),
      IsCohomologyIso U m →
        ∃ (F : AInfinityEndofunctor C) (N : NaturalTransformation C F),
          F.PreservesUnits U ∧
            ∃ h : F.obj a = b, (h ▸ N.map (Word.nil a) : C.hom a b (-1)) = m := by
  sorry

end OMA.S_mo_267228
