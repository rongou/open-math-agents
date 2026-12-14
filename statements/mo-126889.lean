import Mathlib.Init

/-!
# Geometric Operation Corresponding to Tensor Product of Central Simple Algebras (MO 126889)

Formalization of the geometric correspondence between the tensor product `A₁ ⊗_k A₂`
of two central simple algebras over a field `k` and their Brauer-Severi varieties
`B(A₁)`, `B(A₂)`, `B(A₁ ⊗_k A₂)`:

Over a Galois splitting field `K/k` with Galois group `G`, a Brauer-Severi variety
of dimension `m - 1` is classified by a projective 1-cocycle `c : G → PGL_m(K)`
(inducing a twisted `G`-action on `P^{m-1}(K)`), and corresponds to the twisted
algebra of `m × m` matrices whose minimal left ideals of rank `m` are parametrized
by `P^{m-1}(K)`.

Given two central simple algebras `A₁, A₂` of degrees `m, n ≥ 1` with classifying
1-cocycles `c₁, c₂`:
1. **Kronecker / Segre Cocycle Operation**: The tensor product `A₁ ⊗_k A₂` is
   classified by the Kronecker product 1-cocycle `c₁ ⊗ c₂ : G → PGL_{mn}(K)`, which
   is well-defined on cohomology classes (functorial up to `k`-isomorphism).
2. **Twisted Segre Embedding**: The Segre map
   `σ : B(A₁) ×_k B(A₂) ↪ B(A₁ ⊗_k A₂)`, `([v], [w]) ↦ [v ⊗ w]`
   is `G`-equivariant for the twisted actions (hence descends to a `k`-morphism),
   injective on geometric points, and has image precisely the determinantal rank-1
   Segre locus `z_{i₁,j₁} z_{i₂,j₂} = z_{i₁,j₂} z_{i₂,j₁}`.
3. **Minimal Linear Ambient & Uniqueness**: The Segre image spans `B(A₁ ⊗_k A₂)`
   (no nonzero linear form vanishes on it), and `c₁ ⊗ c₂` is the unique `PGL_{mn}(K)`
   1-cocycle (up to pointwise projective equivalence) for which the Segre embedding
   is `G`-equivariant.
4. **Compatibility with Left Ideals**: Under the identification of `P^{m-1}(K)` with
   rank-`m` left ideals of `M_m(K)`, taking tensor products of matrices maps
   `I(v) × I(w)` into `I(v ⊗ w)`.
-/

namespace OMA.S_mo_126889

/-- A field `K` equipped with a group `G` acting by field automorphisms. -/
structure GaloisField where
  El : Type
  zero : El
  one : El
  add : El → El → El
  neg : El → El
  mul : El → El → El
  inv : El → El
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  G : Type
  gOne : G
  gMul : G → G → G
  gMul_assoc : ∀ g h k, gMul (gMul g h) k = gMul g (gMul h k)
  gOne_mul : ∀ g, gMul gOne g = g
  act : G → El → El
  act_one : ∀ a, act gOne a = a
  act_mul : ∀ g h a, act (gMul g h) a = act g (act h a)
  act_zero : ∀ g, act g zero = zero
  act_one_el : ∀ g, act g one = one
  act_add : ∀ g a b, act g (add a b) = add (act g a) (act g b)
  act_mul_el : ∀ g a b, act g (mul a b) = mul (act g a) (act g b)

/-- Finite sum indexed by `Fin n` in a `GaloisField`. -/
def finSum (F : GaloisField) : {n : Nat} → (Fin n → F.El) → F.El
  | 0, _ => F.zero
  | _ + 1, f => F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _))

/-- Double finite sum indexed by `Fin m × Fin n` in a `GaloisField`. -/
def finSumProd (F : GaloisField) {m n : Nat} (f : Fin m × Fin n → F.El) : F.El :=
  finSum F (fun i => finSum F (fun j => f (i, j)))

/-- Index typeclass providing a finite summation operator and decidable equality. -/
class FinIdx (I : Type) where
  decEq : DecidableEq I
  sum : (F : GaloisField) → (I → F.El) → F.El

instance (n : Nat) : FinIdx (Fin n) where
  decEq := inferInstance
  sum := fun F f => finSum F f

instance (m n : Nat) : FinIdx (Fin m × Fin n) where
  decEq := inferInstance
  sum := fun F f => finSumProd F f

/-- Matrix over `F` indexed by `I`. -/
abbrev Mat (F : GaloisField) (I : Type) := I → I → F.El

/-- Identity matrix indexed by `I`. -/
def matId (F : GaloisField) (I : Type) [h : FinIdx I] : Mat F I :=
  letI := h.decEq
  fun i j => if i = j then F.one else F.zero

/-- Scalar multiplication of a matrix. -/
def smulMat (F : GaloisField) {I : Type} (c : F.El) (A : Mat F I) : Mat F I :=
  fun i j => F.mul c (A i j)

/-- Matrix multiplication indexed by `I`. -/
def matMul (F : GaloisField) {I : Type} [FinIdx I] (A B : Mat F I) : Mat F I :=
  fun i j => FinIdx.sum F (fun k => F.mul (A i k) (B k j))

/-- Entrywise Galois action on matrices. -/
def galActMat (F : GaloisField) {I : Type} (g : F.G) (A : Mat F I) : Mat F I :=
  fun i j => F.act g (A i j)

/-- Kronecker product of two matrices. -/
def kronMat (F : GaloisField) {m n : Nat}
    (A : Mat F (Fin m)) (B : Mat F (Fin n)) : Mat F (Fin m × Fin n) :=
  fun p q => F.mul (A p.1 q.1) (B p.2 q.2)

/-- Outer (tensor) product of two vectors. -/
def kronVec (F : GaloisField) {m n : Nat}
    (v : Fin m → F.El) (w : Fin n → F.El) : Fin m × Fin n → F.El :=
  fun p => F.mul (v p.1) (w p.2)

/-- An invertible matrix in `GL(I, F)`. -/
structure GLMat (F : GaloisField) (I : Type) [FinIdx I] where
  mat : Mat F I
  inv : Mat F I
  mul_inv : matMul F mat inv = matId F I
  inv_mul : matMul F inv mat = matId F I

/-- Projective equivalence in `PGL(I, F)`: `B = c · A` for some `c ≠ 0`. -/
def PGLRel (F : GaloisField) {I : Type} [FinIdx I] (A B : GLMat F I) : Prop :=
  ∃ c : F.El, c ≠ F.zero ∧ B.mat = smulMat F c A.mat

/-- A projective 1-cocycle `c : G → PGL(I, F)` classifying a Brauer-Severi variety
and its corresponding central simple algebra via Galois descent. -/
structure PGLCocycle (F : GaloisField) (I : Type) [FinIdx I] where
  val : F.G → GLMat F I
  cocycle : ∀ g h : F.G,
    ∃ lam : F.El, lam ≠ F.zero ∧
      (val (F.gMul g h)).mat =
        smulMat F lam (matMul F (val g).mat (galActMat F g (val h).mat))

/-- Cohomologous 1-cocycles (classifying `k`-isomorphic Brauer-Severi varieties). -/
def Cohomologous (F : GaloisField) {I : Type} [FinIdx I]
    (c1 c2 : PGLCocycle F I) : Prop :=
  ∃ P : GLMat F I, ∀ g : F.G,
    ∃ lam : F.El, lam ≠ F.zero ∧
      (c2.val g).mat =
        smulMat F lam (matMul F (matMul F P.mat (c1.val g).mat) (galActMat F g P.inv))

/-- Nonzero vector in `F^I`. -/
structure NZVec (F : GaloisField) (I : Type) where
  val : I → F.El
  nonzero : ∃ i : I, val i ≠ F.zero

/-- Projective equivalence of nonzero vectors: `w = c · v` for some `c ≠ 0`. -/
def ProjRel (F : GaloisField) (I : Type) (v w : NZVec F I) : Prop :=
  ∃ c : F.El, c ≠ F.zero ∧ ∀ i : I, w.val i = F.mul c (v.val i)

/-- Projective space `P(F^I)` as the quotient of nonzero vectors by nonzero scaling. -/
def ProjSpace (F : GaloisField) (I : Type) : Type :=
  Quot (ProjRel F I)

/-- The Segre rank-1 locus in `P(F^m ⊗ F^n)` cut out by the `2 × 2` minors
`z_{i₁,j₁} z_{i₂,j₂} = z_{i₁,j₂} z_{i₂,j₁}`. -/
def IsSegreLocus (F : GaloisField) {m n : Nat} (p : ProjSpace F (Fin m × Fin n)) : Prop :=
  ∃ z : NZVec F (Fin m × Fin n),
    Quot.mk (ProjRel F (Fin m × Fin n)) z = p ∧
    ∀ i1 i2 j1 j2,
      F.mul (z.val (i1, j1)) (z.val (i2, j2)) =
      F.mul (z.val (i1, j2)) (z.val (i2, j1))

/-- The rank-`m` left ideal of `M_m(F)` associated to a nonzero row vector `v`:
all matrices whose rows are scalar multiples of `v`. -/
def LeftIdealOfVec (F : GaloisField) {m : Nat} (v : NZVec F (Fin m)) (X : Mat F (Fin m)) : Prop :=
  ∃ u : Fin m → F.El, ∀ a b : Fin m, X a b = F.mul (u a) (v.val b)

/--
**Main Theorem (MO 126889 / Twisted Segre Geometry of `B(A₁ ⊗_k A₂)`)**:
For every Galois splitting field `F` and degrees `m, n ≥ 1`:
There exist:
- a Kronecker cocycle operation `kronCocycle` sending `(c₁, c₂)` to a 1-cocycle
  `c₁ ⊗ c₂` on `Fin m × Fin n`,
- a twisted Galois action `twistedAct` of `F.G` on `ProjSpace F I` for any `PGLCocycle`,
- the Segre morphism `segre : ProjSpace F (Fin m) → ProjSpace F (Fin n) → ProjSpace F (Fin m × Fin n)`
such that:
1. **Functoriality on cohomology**: `kronCocycle` preserves cohomology classes
   (hence is a well-defined operation on Brauer-Severi varieties up to `k`-isomorphism).
2. **Genuine twisted Galois action**: `twistedAct c` satisfies the group action axioms
   on `ProjSpace F I`.
3. **Galois-equivariant Segre embedding**: `segre` is `G`-equivariant for
   `(twistedAct c₁, twistedAct c₂)` and `twistedAct (kronCocycle c₁ c₂)` (descending to a
   `k`-morphism `B(A₁) ×_k B(A₂) → B(A₁ ⊗_k A₂)`), is injective, and has image precisely
   the determinantal Segre locus `IsSegreLocus`.
4. **Linear span & uniqueness of ambient Brauer-Severi variety**: no nonzero linear form
   vanishes on the Segre image, and `kronCocycle c₁ c₂` is the unique `PGL`-cocycle (up to
   pointwise projective equivalence) making `segre` `G`-equivariant.
5. **Left-ideal compatibility**: the Kronecker product of matrices in the rank-`m` and
   rank-`n` left ideals `LeftIdealOfVec v` and `LeftIdealOfVec w` lies in the rank-`mn`
   left ideal corresponding to `v ⊗ w`.
-/
theorem main :
    ∀ (F : GaloisField) (m n : Nat), 0 < m → 0 < n →
      ∃ (kronCocycle : PGLCocycle F (Fin m) → PGLCocycle F (Fin n) → PGLCocycle F (Fin m × Fin n))
        (act1 : PGLCocycle F (Fin m) → F.G → ProjSpace F (Fin m) → ProjSpace F (Fin m))
        (act2 : PGLCocycle F (Fin n) → F.G → ProjSpace F (Fin n) → ProjSpace F (Fin n))
        (act12 : PGLCocycle F (Fin m × Fin n) → F.G →
          ProjSpace F (Fin m × Fin n) → ProjSpace F (Fin m × Fin n))
        (segre : ProjSpace F (Fin m) → ProjSpace F (Fin n) → ProjSpace F (Fin m × Fin n)),
        (∀ c1 c1' c2 c2',
          Cohomologous F c1 c1' → Cohomologous F c2 c2' →
          Cohomologous F (kronCocycle c1 c2) (kronCocycle c1' c2')) ∧
        (∀ c g h x,
          act1 c F.gOne x = x ∧ act1 c (F.gMul g h) x = act1 c g (act1 c h x)) ∧
        (∀ c g h y,
          act2 c F.gOne y = y ∧ act2 c (F.gMul g h) y = act2 c g (act2 c h y)) ∧
        (∀ c g h p,
          act12 c F.gOne p = p ∧ act12 c (F.gMul g h) p = act12 c g (act12 c h p)) ∧
        (∀ c1 c2 g x y,
          segre (act1 c1 g x) (act2 c2 g y) = act12 (kronCocycle c1 c2) g (segre x y)) ∧
        (∀ x1 y1 x2 y2, segre x1 y1 = segre x2 y2 → x1 = x2 ∧ y1 = y2) ∧
        (∀ p, (∃ x y, segre x y = p) ↔ IsSegreLocus F p) ∧
        (∀ L : Fin m × Fin n → F.El,
          (∀ (v : Fin m → F.El) (w : Fin n → F.El),
            finSumProd F (fun p => F.mul (L p) (kronVec F v w p)) = F.zero) →
          ∀ p, L p = F.zero) ∧
        (∀ c1 c2 (c : PGLCocycle F (Fin m × Fin n)),
          (∀ g x y, segre (act1 c1 g x) (act2 c2 g y) = act12 c g (segre x y)) →
          ∀ g, PGLRel F (c.val g) ((kronCocycle c1 c2).val g)) ∧
        (∀ (v : NZVec F (Fin m)) (w : NZVec F (Fin n))
           (X : Mat F (Fin m)) (Y : Mat F (Fin n)),
          LeftIdealOfVec F v X → LeftIdealOfVec F w Y →
          ∃ u : Fin m × Fin n → F.El,
            ∀ p q, kronMat F X Y p q = F.mul (u p) (kronVec F v.val w.val q)) := by
  sorry

end OMA.S_mo_126889
