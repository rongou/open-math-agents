import Mathlib.Init

namespace OMA.S_mo_330105

/-- A Z-graded carrier with additive operations and mixed complex differentials
    b (degree -1) and B (degree +1). -/
structure MixedComplexData where
  obj : Int → Type
  zero : ∀ n : Int, obj n
  add : ∀ n : Int, obj n → obj n → obj n
  neg : ∀ n : Int, obj n → obj n
  b : ∀ n : Int, obj (n + 1) → obj n
  B : ∀ n : Int, obj n → obj (n + 1)

/-- Transport along a degree equality in a Z-graded family. -/
def castObj (M : MixedComplexData) {n m : Int} (h : n = m) (x : M.obj n) : M.obj m :=
  h ▸ x

/-- Axioms for a Z-graded mixed complex of abelian groups:
    each degree is an abelian group, b and B are additive, and b^2 = B^2 = bB + Bb = 0. -/
def IsMixedComplex (M : MixedComplexData) : Prop :=
  (∀ n (x y z : M.obj n), M.add n (M.add n x y) z = M.add n x (M.add n y z)) ∧
  (∀ n (x : M.obj n), M.add n (M.zero n) x = x) ∧
  (∀ n (x : M.obj n), M.add n (M.neg n x) x = M.zero n) ∧
  (∀ n (x y : M.obj n), M.add n x y = M.add n y x) ∧
  (∀ n (x y : M.obj (n + 1)), M.b n (M.add (n + 1) x y) = M.add n (M.b n x) (M.b n y)) ∧
  (∀ n (x y : M.obj n), M.B n (M.add n x y) = M.add (n + 1) (M.B n x) (M.B n y)) ∧
  (∀ n (x : M.obj (n + 1 + 1)), M.b n (M.b (n + 1) x) = M.zero n) ∧
  (∀ n (x : M.obj n), M.B (n + 1) (M.B n x) = M.zero (n + 1 + 1)) ∧
  (∀ n (x : M.obj (n + 1)),
    M.add (n + 1) (M.b (n + 1) (M.B (n + 1) x)) (M.B n (M.b n x)) = M.zero (n + 1))

/-- A morphism of Z-graded mixed complexes commutes with addition, b, and B. -/
def IsMixedHom (M N : MixedComplexData) (f : ∀ n : Int, M.obj n → N.obj n) : Prop :=
  (∀ n (x y : M.obj n), f n (M.add n x y) = N.add n (f n x) (f n y)) ∧
  (∀ n (x : M.obj (n + 1)), f n (M.b n x) = N.b n (f (n + 1) x)) ∧
  (∀ n (x : M.obj n), f (n + 1) (M.B n x) = N.B n (f n x))

/-- A Z-graded mixed complex is bounded below if it vanishes below some integer degree. -/
def IsBoundedBelow (M : MixedComplexData) : Prop :=
  ∃ n0 : Int, ∀ n : Int, n < n0 → ∀ x : M.obj n, x = M.zero n

/-- A Z-graded chain complex of abelian groups (carrier, additive ops, degree -1 differential). -/
structure ChainData where
  obj : Int → Type
  zero : ∀ n : Int, obj n
  add : ∀ n : Int, obj n → obj n → obj n
  neg : ∀ n : Int, obj n → obj n
  d : ∀ n : Int, obj (n + 1) → obj n

/-- Transport along a degree equality in a Z-graded chain complex. -/
def castChain (C : ChainData) {n m : Int} (h : n = m) (x : C.obj n) : C.obj m :=
  h ▸ x

/-- A chain map f : C -> D induces an isomorphism on homology in degree n
    (element-level injectivity and surjectivity on H_n = ker d_{n-1} / im d_n). -/
def IsHomologyIso (C D : ChainData) (f : ∀ n : Int, C.obj n → D.obj n) (n : Int) : Prop :=
  (∀ x : C.obj n,
    C.d (n - 1) (castChain C (by omega) x) = C.zero (n - 1) →
    (∃ y : D.obj (n + 1), D.d n y = f n x) →
    ∃ u : C.obj (n + 1), C.d n u = x) ∧
  (∀ z : D.obj n,
    D.d (n - 1) (castChain D (by omega) z) = D.zero (n - 1) →
    ∃ x : C.obj n,
      C.d (n - 1) (castChain C (by omega) x) = C.zero (n - 1) ∧
      ∃ y : D.obj (n + 1), D.add n (f n x) (D.neg n z) = D.d n y)

/-- Underlying Hochschild chain complex (M, b) of a mixed complex. -/
def hochschildChain (M : MixedComplexData) : ChainData where
  obj := M.obj
  zero := M.zero
  add := M.add
  neg := M.neg
  d := M.b

/-- Direct-product cyclic total complex CC^Pi_n(M) = prod_{p >= 0} M_{n - 2p}
    with total differential (D z)_p = b(z_p) + B(z_{p+1}). -/
def cyclicPiDiff (M : MixedComplexData) (n : Int)
    (z : ∀ p : Nat, M.obj ((n + 1) - 2 * (p : Int))) :
    ∀ p : Nat, M.obj (n - 2 * (p : Int)) :=
  fun p =>
    M.add (n - 2 * (p : Int))
      (M.b (n - 2 * (p : Int)) (castObj M (by omega) (z p)))
      (castObj M (by omega)
        (M.B (n - 2 * (p : Int) - 1) (castObj M (by omega) (z (p + 1)))))

def cyclicPiChain (M : MixedComplexData) : ChainData where
  obj n := ∀ p : Nat, M.obj (n - 2 * (p : Int))
  zero n := fun p => M.zero (n - 2 * (p : Int))
  add n z w := fun p => M.add (n - 2 * (p : Int)) (z p) (w p)
  neg n z := fun p => M.neg (n - 2 * (p : Int)) (z p)
  d := cyclicPiDiff M

def mapCyclicPi {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (n : Int) (z : (cyclicPiChain M).obj n) : (cyclicPiChain N).obj n :=
  fun p => f (n - 2 * (p : Int)) (z p)

/-- Finite support predicate carving out the direct-sum (mixed) cyclic complex
    CC^oplus_n(M) = oplus_{p >= 0} M_{n - 2p} inside CC^Pi_n(M). -/
def HasFinSupport (M : MixedComplexData) (n : Int)
    (z : (cyclicPiChain M).obj n) : Prop :=
  ∃ K : Nat, ∀ p : Nat, K ≤ p → z p = M.zero (n - 2 * (p : Int))

/-- Induced isomorphism on direct-sum (mixed) cyclic homology HC^oplus_n(M) -> HC^oplus_n(N). -/
def IsCyclicSumIso (M N : MixedComplexData)
    (f : ∀ n : Int, M.obj n → N.obj n) (n : Int) : Prop :=
  (∀ z : (cyclicPiChain M).obj n,
    HasFinSupport M n z →
    (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z) =
      (cyclicPiChain M).zero (n - 1) →
    (∃ y : (cyclicPiChain N).obj (n + 1),
      HasFinSupport N (n + 1) y ∧ (cyclicPiChain N).d n y = mapCyclicPi f n z) →
    ∃ u : (cyclicPiChain M).obj (n + 1),
      HasFinSupport M (n + 1) u ∧ (cyclicPiChain M).d n u = z) ∧
  (∀ w : (cyclicPiChain N).obj n,
    HasFinSupport N n w →
    (cyclicPiChain N).d (n - 1) (castChain (cyclicPiChain N) (by omega) w) =
      (cyclicPiChain N).zero (n - 1) →
    ∃ z : (cyclicPiChain M).obj n,
      HasFinSupport M n z ∧
      (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z) =
        (cyclicPiChain M).zero (n - 1) ∧
      ∃ y : (cyclicPiChain N).obj (n + 1),
        HasFinSupport N (n + 1) y ∧
        (cyclicPiChain N).add n (mapCyclicPi f n z) ((cyclicPiChain N).neg n w) =
          (cyclicPiChain N).d n y)

/-- Negative cyclic total complex CC^-_n(M) = prod_{p >= 0} M_{n + 2p}
    with (D^- z)_0 = b(z_0) and (D^- z)_{p+1} = b(z_{p+1}) + B(z_p). -/
def negCyclicDiff (M : MixedComplexData) (n : Int)
    (z : ∀ p : Nat, M.obj ((n + 1) + 2 * (p : Int))) :
    ∀ p : Nat, M.obj (n + 2 * (p : Int)) :=
  fun p =>
    match p with
    | 0 =>
      castObj M (by omega) (M.b n (castObj M (by omega) (z 0)))
    | p + 1 =>
      M.add (n + 2 * ((p + 1 : Nat) : Int))
        (M.b (n + 2 * ((p + 1 : Nat) : Int)) (castObj M (by omega) (z (p + 1))))
        (castObj M (by omega)
          (M.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) (z p))))

def negCyclicChain (M : MixedComplexData) : ChainData where
  obj n := ∀ p : Nat, M.obj (n + 2 * (p : Int))
  zero n := fun p => M.zero (n + 2 * (p : Int))
  add n z w := fun p => M.add (n + 2 * (p : Int)) (z p) (w p)
  neg n z := fun p => M.neg (n + 2 * (p : Int)) (z p)
  d := negCyclicDiff M

def mapNegCyclic {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (n : Int) (z : (negCyclicChain M).obj n) : (negCyclicChain N).obj n :=
  fun p => f (n + 2 * (p : Int)) (z p)

/-- Periodic cyclic total complex CC^per_n(M) = prod_{p in Z} M_{n - 2p}
    with (D^per z)_p = b(z_p) + B(z_{p+1}). -/
def perCyclicDiff (M : MixedComplexData) (n : Int)
    (z : ∀ p : Int, M.obj ((n + 1) - 2 * p)) :
    ∀ p : Int, M.obj (n - 2 * p) :=
  fun p =>
    M.add (n - 2 * p)
      (M.b (n - 2 * p) (castObj M (by omega) (z p)))
      (castObj M (by omega)
        (M.B (n - 2 * p - 1) (castObj M (by omega) (z (p + 1)))))

def perCyclicChain (M : MixedComplexData) : ChainData where
  obj n := ∀ p : Int, M.obj (n - 2 * p)
  zero n := fun p => M.zero (n - 2 * p)
  add n z w := fun p => M.add (n - 2 * p) (z p) (w p)
  neg n z := fun p => M.neg (n - 2 * p) (z p)
  d := perCyclicDiff M

def mapPerCyclic {M N : MixedComplexData} (f : ∀ n : Int, M.obj n → N.obj n)
    (n : Int) (z : (perCyclicChain M).obj n) : (perCyclicChain N).obj n :=
  fun p => f (n - 2 * p) (z p)

/-- Zero mixed complex (trivial abelian group in every degree). -/
def zeroMixed : MixedComplexData where
  obj _ := Unit
  zero _ := ()
  add _ _ _ := ()
  neg _ _ := ()
  b _ _ := ()
  B _ _ := ()

/-- Explicit unbounded mixed complex over Z:
    M_n = Z x Z with b(x, y) = (0, x) and B(x, y) = (0, x).
    It has vanishing HH_*, HC^oplus_*, and HN_*, yet nonzero HC^Pi_* and HP_* in every degree. -/
def exMixed : MixedComplexData where
  obj _ := Int × Int
  zero _ := (0, 0)
  add _ u v := (u.1 + v.1, u.2 + v.2)
  neg _ u := (-u.1, -u.2)
  b _ u := (0, u.1)
  B _ u := (0, u.1)

def zeroToEx (n : Int) (_ : zeroMixed.obj n) : exMixed.obj n := (0, 0)

/-- Main theorem answering MathOverflow 330105 (Keller 1998, Section 1.4 & 2.2):
    1. For ANY morphism of Z-graded mixed complexes f : M -> N (even unbounded),
       f induces an isomorphism on Hochschild homology HH_* iff it induces an
       isomorphism on direct-sum (mixed) cyclic homology HC^oplus_*.
    2. For bounded-below mixed complexes (covering algebras, affine schemes, and
       finite-cohomological-dimension separated schemes), HH_* isomorphism is also
       equivalent to direct-product cyclic homology HC^Pi_* isomorphism.
    3. For ANY morphism of Z-graded mixed complexes, HH_* isomorphism implies
       negative cyclic homology HN_* isomorphism.
    4. For unbounded mixed complexes, HH_* isomorphism does NOT imply HC^Pi_* or
       periodic cyclic homology HP_* isomorphism: the zero morphism zeroMixed -> exMixed
       induces isomorphisms on HH_*, HC^oplus_*, and HN_* in all degrees, yet fails
       to induce an isomorphism on HC^Pi_n and HP_n for every n : Int. -/
theorem main :
    (∀ (M N : MixedComplexData) (f : ∀ n : Int, M.obj n → N.obj n),
      IsMixedComplex M → IsMixedComplex N → IsMixedHom M N f →
      ((∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
       (∀ n : Int, IsCyclicSumIso M N f n))) ∧
    (∀ (M N : MixedComplexData) (f : ∀ n : Int, M.obj n → N.obj n),
      IsMixedComplex M → IsMixedComplex N → IsMixedHom M N f →
      IsBoundedBelow M → IsBoundedBelow N →
      ((∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
       (∀ n : Int, IsHomologyIso (cyclicPiChain M) (cyclicPiChain N) (mapCyclicPi f) n))) ∧
    (∀ (M N : MixedComplexData) (f : ∀ n : Int, M.obj n → N.obj n),
      IsMixedComplex M → IsMixedComplex N → IsMixedHom M N f →
      (∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) →
      (∀ n : Int, IsHomologyIso (negCyclicChain M) (negCyclicChain N) (mapNegCyclic f) n)) ∧
    (IsMixedComplex zeroMixed ∧ IsMixedComplex exMixed ∧ IsMixedHom zeroMixed exMixed zeroToEx ∧
      (∀ n : Int, IsHomologyIso (hochschildChain zeroMixed) (hochschildChain exMixed) zeroToEx n) ∧
      (∀ n : Int, IsCyclicSumIso zeroMixed exMixed zeroToEx n) ∧
      (∀ n : Int, IsHomologyIso (negCyclicChain zeroMixed) (negCyclicChain exMixed)
        (mapNegCyclic zeroToEx) n) ∧
      (∀ n : Int, ¬ IsHomologyIso (cyclicPiChain zeroMixed) (cyclicPiChain exMixed)
        (mapCyclicPi zeroToEx) n) ∧
      (∀ n : Int, ¬ IsHomologyIso (perCyclicChain zeroMixed) (perCyclicChain exMixed)
        (mapPerCyclic zeroToEx) n)) := by
  sorry

end OMA.S_mo_330105
