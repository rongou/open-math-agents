import Mathlib.Algebra.Module.Defs

/-!
# MathOverflow 382201: Finite-Dimensional Representations of an Affine Group Scheme and Quasicoherent Sheaves on BG

Ref: https://mathoverflow.net/questions/382201

For an arbitrary affine group scheme `G = Spec H` over a commutative ring (in particular,
a field `k` of characteristic zero), where `H` is a commutative Hopf algebra with a
(possibly infinite, i.e. not necessarily algebraic / finitely generated) `k`-basis `ι`:

1. **Fundamental Theorem of Comodules (Rational Representations)**: Every element of an
   `H`-comodule `V` lies in a finitely generated `H`-subcomodule.
2. **Question 1 (Finite-Dimensional Representations = Compact Objects)**: An `H`-comodule
   `V` is compact (every comodule morphism from `V` into a directed union of subcomodules
   factors through a single member) if and only if `V` is finitely generated over `k`
   (finite-dimensional over a field `k`).
3. **Question 2 (Non-Algebraic fpqc Descent Equivalence `Rep(G) ≃ QCoh(BG)`)**: Without
   assuming `G` is algebraic (so `ι` is arbitrary), `H`-comodule structures on any
   `k`-module `V` are in canonical correspondence with fpqc descent data on `V` along
   `Spec k → BG` (right `H`-linear automorphisms of `V ⊗_k H` satisfying counit and
   cocycle conditions, with inverse constructed from the Hopf antipode), preserving
   morphisms and finite-dimensionality / coherence.
4. **Question 3 (Bounded Cochain Complexes)**: The equivalence lifts degreewise to bounded
   cochain complexes, preserving differentials, comodule/descent morphisms, and
   degreewise compactness / coherence.
-/

namespace OMA.S_mo_382201

/-- Sum of a list of elements in an additive commutative group. -/
def listSum {V : Type} [AddCommGroup V] : List V → V
  | [] => 0
  | v :: vs => v + listSum vs

/-- A function `ι → V` has finite support if it vanishes outside a duplicate-free list. -/
def HasFinSupp {ι V : Type} [Zero V] (f : ι → V) : Prop :=
  ∃ L : List ι, L.Nodup ∧ ∀ i, f i ≠ 0 → i ∈ L

/-- A `k`-module `V` is finitely generated (finite-dimensional when `k` is a field) if
every element is a `k`-linear combination of a fixed finite list of generators. -/
def IsFinGenModule (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] : Prop :=
  ∃ gens : List V, ∀ v : V, ∃ cs : List k,
    cs.length = gens.length ∧ listSum (List.zipWith (· • ·) cs gens) = v

/-- A commutative Hopf algebra `H` over `k` equipped with a (possibly infinite) `k`-basis
`{e i | i : ι}`, representing an arbitrary (not necessarily algebraic) affine group scheme
`G = Spec H` over `k`. -/
structure FreeHopfAlgebra (k H ι : Type) [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] where
  smul_mul : ∀ (c : k) (x y : H), (c • x) * y = c • (x * y)
  e : ι → H
  coord : H → ι → k
  coord_fin : ∀ h : H, HasFinSupp (coord h)
  coord_add : ∀ x y i, coord (x + y) i = coord x i + coord y i
  coord_smul : ∀ (c : k) (x : H) (i : ι), coord (c • x) i = c * coord x i
  coord_e : ∀ i j, coord (e i) j = if i = j then 1 else 0
  basis_repr : ∀ (h : H) (L : List ι), L.Nodup → (∀ i, coord h i ≠ 0 → i ∈ L) →
    listSum (L.map fun i => coord h i • e i) = h
  comul : H → ι → H
  comul_fin : ∀ h : H, HasFinSupp (comul h)
  comul_add : ∀ x y i, comul (x + y) i = comul x i + comul y i
  comul_smul : ∀ (c : k) (x : H) (i : ι), comul (c • x) i = c • comul x i
  counit : H → k
  counit_add : ∀ x y, counit (x + y) = counit x + counit y
  counit_smul : ∀ (c : k) (x : H), counit (c • x) = c * counit x
  counit_one : counit 1 = 1
  antipode : H → H
  antipode_add : ∀ x y, antipode (x + y) = antipode x + antipode y
  antipode_smul : ∀ (c : k) (x : H), antipode (c • x) = c • antipode x
  antipode_left : ∀ (h : H) (L : List ι), L.Nodup → (∀ i, comul h i ≠ 0 → i ∈ L) →
    listSum (L.map fun i => antipode (comul h i) * e i) = counit h • (1 : H)
  antipode_right : ∀ (h : H) (L : List ι), L.Nodup → (∀ i, comul h i ≠ 0 → i ∈ L) →
    listSum (L.map fun i => comul h i * antipode (e i)) = counit h • (1 : H)

/-- Right action of `h : H` on a finitely supported element `f : ι → V` of `V ⊗_k H`,
computed over a duplicate-free support list `L` of `f`. -/
def rightActWith {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L : List ι) (f : ι → V) (h : H) (j : ι) : V :=
  listSum (L.map fun i => A.coord (A.e i * h) j • f i)

/-- The canonical embedding `v ↦ v ⊗ 1_H` into `V ⊗_k H`. -/
def tensorOne {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (v : V) (i : ι) : V :=
  A.coord 1 i • v

/-- Right `H`-linearity (and additivity / `k`-linearity) of an endomorphism `φ` of `V ⊗_k H`. -/
def IsRightHLinear {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (φ : (ι → V) → (ι → V)) : Prop :=
  (∀ f g, HasFinSupp f → HasFinSupp g → ∀ i, φ (fun j => f j + g j) i = φ f i + φ g i) ∧
  (∀ (c : k) (f : ι → V), HasFinSupp f → ∀ i, φ (fun j => c • f j) i = c • φ f i) ∧
  (∀ (f : ι → V) (L L' : List ι),
    L.Nodup → (∀ i, f i ≠ 0 → i ∈ L) →
    L'.Nodup → (∀ i, φ f i ≠ 0 → i ∈ L') →
    ∀ (h : H) (j : ι),
      φ (rightActWith A L f h) j = rightActWith A L' (φ f) h j)

/-- An `H`-comodule structure on a `k`-module `V` (a rational representation of `G = Spec H`). -/
structure ComoduleStr {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) (V : Type) [AddCommGroup V] [Module k V] where
  coact : V → ι → V
  coact_fin : ∀ v, HasFinSupp (coact v)
  coact_add : ∀ v w i, coact (v + w) i = coact v i + coact w i
  coact_smul : ∀ (c : k) (v : V) (i : ι), coact (c • v) i = c • coact v i
  coact_counit : ∀ (v : V) (L : List ι), L.Nodup → (∀ i, coact v i ≠ 0 → i ∈ L) →
    listSum (L.map fun i => A.counit (A.e i) • coact v i) = v
  coact_coassoc : ∀ (v : V) (L : List ι), L.Nodup → (∀ i, coact v i ≠ 0 → i ∈ L) →
    ∀ j l, coact (coact v l) j =
      listSum (L.map fun i => A.coord (A.comul (A.e i) l) j • coact v i)

/-- An `H`-subcomodule of `(V, C)`. -/
def IsSubcomodule {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    {A : FreeHopfAlgebra k H ι} {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (W : V → Prop) : Prop :=
  W 0 ∧ (∀ x y, W x → W y → W (x + y)) ∧ (∀ (c : k) (x : V), W x → W (c • x)) ∧
  (∀ x i, W x → W (C.coact x i))

/-- A subset `W` of `V` is finitely spanned over `k` by a finite list of elements of `W`. -/
def IsFinSpanned {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (W : V → Prop) : Prop :=
  ∃ gens : List V, (∀ g, g ∈ gens → W g) ∧
    ∀ v, W v → ∃ cs : List k,
      cs.length = gens.length ∧ listSum (List.zipWith (· • ·) cs gens) = v

/-- A `k`-linear morphism of `H`-comodules. -/
def IsComoduleHom {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    {A : FreeHopfAlgebra k H ι} {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (CV : ComoduleStr A V) (CW : ComoduleStr A W) (f : V → W) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧
  (∀ (c : k) (x : V), f (c • x) = c • f x) ∧
  (∀ x i, CW.coact (f x) i = f (CV.coact x i))

/-- An `H`-comodule `(V, C)` is compact if every comodule morphism from `V` into a
directed union of subcomodules factors through a single member. -/
def IsCompactComodule {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    {A : FreeHopfAlgebra k H ι} {V : Type} [AddCommGroup V] [Module k V]
    (CV : ComoduleStr A V) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] (CW : ComoduleStr A W)
    (J : Type) (_ : Nonempty J) (sub : J → W → Prop),
    (∀ j, IsSubcomodule CW (sub j)) →
    (∀ j₁ j₂, ∃ j₃, (∀ w, sub j₁ w → sub j₃ w) ∧ (∀ w, sub j₂ w → sub j₃ w)) →
    (∀ w, ∃ j, sub j w) →
    ∀ (f : V → W), IsComoduleHom CV CW f → ∃ j, ∀ v, sub j (f v)

/-- An fpqc descent datum on a `k`-module `V` along `Spec k → BG` (`G = Spec H`):
a right `H`-linear automorphism of `V ⊗_k H` satisfying counit and cocycle conditions. -/
structure DescentStr {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) (V : Type) [AddCommGroup V] [Module k V] where
  toFun : (ι → V) → (ι → V)
  invFun : (ι → V) → (ι → V)
  fin : ∀ f, HasFinSupp f → HasFinSupp (toFun f)
  inv_fin : ∀ f, HasFinSupp f → HasFinSupp (invFun f)
  left_inv : ∀ f, HasFinSupp f → invFun (toFun f) = f
  right_inv : ∀ f, HasFinSupp f → toFun (invFun f) = f
  right_linear : IsRightHLinear A toFun
  counit : ∀ (v : V) (L : List ι), L.Nodup → (∀ i, toFun (tensorOne A v) i ≠ 0 → i ∈ L) →
    listSum (L.map fun i => A.counit (A.e i) • toFun (tensorOne A v) i) = v
  cocycle : ∀ (v : V) (L : List ι), L.Nodup → (∀ i, toFun (tensorOne A v) i ≠ 0 → i ∈ L) →
    ∀ j l, toFun (tensorOne A (toFun (tensorOne A v) l)) j =
      listSum (L.map fun i => A.coord (A.comul (A.e i) l) j • toFun (tensorOne A v) i)

/-- A `k`-linear morphism compatible with fpqc descent data on `V` and `W`. -/
def IsDescentHom {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    {A : FreeHopfAlgebra k H ι} {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (DV : DescentStr A V) (DW : DescentStr A W) (f : V → W) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧
  (∀ (c : k) (x : V), f (c • x) = c • f x) ∧
  (∀ (g : ι → V), HasFinSupp g → ∀ i, DW.toFun (fun j => f (g j)) i = f (DV.toFun g i))

theorem main :
    ∀ (k H ι : Type) [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
      (A : FreeHopfAlgebra k H ι),
      -- 1. Fundamental Theorem of Comodules: every element lies in a finitely generated subcomodule
      (∀ (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V) (v : V),
        ∃ W : V → Prop, IsSubcomodule C W ∧ IsFinSpanned (k := k) W ∧ W v) ∧
      -- 2. Question 1: compact objects in Rep(G) are precisely the finitely generated (finite-dim) ones
      (∀ (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V),
        IsCompactComodule C ↔ IsFinGenModule k V) ∧
      -- 3. Question 2: fpqc descent equivalence Rep(G) ≃ QCoh(BG) for arbitrary (non-algebraic) G
      (∀ (V : Type) [AddCommGroup V] [Module k V],
        (∀ C : ComoduleStr A V, ∃ D : DescentStr A V,
          ∀ v, D.toFun (tensorOne A v) = C.coact v) ∧
        (∀ D : DescentStr A V, ∃ C : ComoduleStr A V,
          ∀ v, C.coact v = D.toFun (tensorOne A v)) ∧
        (∀ D₁ D₂ : DescentStr A V,
          (∀ v, D₁.toFun (tensorOne A v) = D₂.toFun (tensorOne A v)) →
          ∀ f, HasFinSupp f → D₁.toFun f = D₂.toFun f ∧ D₁.invFun f = D₂.invFun f)) ∧
      (∀ (V W : Type) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (CV : ComoduleStr A V) (CW : ComoduleStr A W)
        (DV : DescentStr A V) (DW : DescentStr A W),
        (∀ v, DV.toFun (tensorOne A v) = CV.coact v) →
        (∀ w, DW.toFun (tensorOne A w) = CW.coact w) →
        ∀ f : V → W, IsComoduleHom CV CW f ↔ IsDescentHom DV DW f) ∧
      -- 4. Question 3: degreewise lift to bounded cochain complexes preserving coherence/compactness
      (∀ (V : ℤ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
        (d : ∀ n, V n → V (n + 1)) (lo hi : ℤ),
        (∀ n x, d (n + 1) (d n x) = 0) →
        (∀ n, n < lo ∨ hi < n → ∀ x : V n, x = 0) →
        (∀ (C : ∀ n, ComoduleStr A (V n)),
          (∀ n, IsComoduleHom (C n) (C (n + 1)) (d n)) →
          ∃ D : ∀ n, DescentStr A (V n),
            (∀ n v, (D n).toFun (tensorOne A v) = (C n).coact v) ∧
            (∀ n, IsDescentHom (D n) (D (n + 1)) (d n)) ∧
            ((∀ n, IsCompactComodule (C n)) ↔ (∀ n, IsFinGenModule k (V n)))) ∧
        (∀ (D : ∀ n, DescentStr A (V n)),
          (∀ n, IsDescentHom (D n) (D (n + 1)) (d n)) →
          ∃ C : ∀ n, ComoduleStr A (V n),
            (∀ n v, (C n).coact v = (D n).toFun (tensorOne A v)) ∧
            (∀ n, IsComoduleHom (C n) (C (n + 1)) (d n)) ∧
            ((∀ n, IsCompactComodule (C n)) ↔ (∀ n, IsFinGenModule k (V n))))) := by
  sorry

end OMA.S_mo_382201
