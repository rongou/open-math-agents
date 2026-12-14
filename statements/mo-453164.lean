import Mathlib.Logic.Equiv.Defs

/-
  MO-453164: Hypercohomology spectral sequence from the derived category point of view.
  https://mathoverflow.net/questions/453164/

  Following Verdier's thesis (Chapter III, Section 4), a filtration / Postnikov tower
  of an object in a triangulated or derived category (such as the stupid truncation
  tower sigma_{>= p} M of a cochain complex M in D(A)) together with a cohomological
  functor H^* (such as H^* o RF) yields an exact couple (D, E, i, j, k). We formalize:
    1. Canonical construction of the exact couple D^{p,q} = H^{p+q}(X_p),
       E^{p,q} = H^{p+q}(C_p) from any filtered triangulated tower.
    2. For every exact couple and every page r = m + 1 >= 1, the explicit Verdier
       subquotient page E_{m+1}^{p,q} = Z_{m+1}^{p,q} / B_{m+1}^{p,q}, the unique
       differential d_{m+1} characterized by lifting k(x) along i^m and applying j,
       d_{m+1}^2 = 0, identification of d_1 with j o k, and the canonical homology
       isomorphism H(E_{m+1}, d_{m+1}) ~= E_{m+2}.
    3. For bounded filtrations of length N, degeneration at E_{N+1} (d_r = 0 for r > N)
       and convergence gr^p H^n ~= E_{N+1}^{p, n-p}.
    4. For every first-quadrant exact couple, the exact 5-term sequence
         0 -> E_2^{1,0} -> D^{0,1} -> E_2^{0,1} --(d_2^{0,1})--> E_2^{2,0} -> D^{0,2}
       together with the edge isomorphism D^{0,0} ~= E_2^{0,0}.
    5. Concrete non-degenerate witness: a bounded first-quadrant filtered triangulated
       tower whose induced exact couple has nontrivial d_2^{0,1} != 0 and nontrivial
       edge terms E_2^{1,0}, E_2^{0,1}, E_2^{2,0}.
-/

namespace OMA.S_mo_453164

/-- An abelian group. -/
structure AbGrp where
  A : Type
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G H : AbGrp) where
  fn : G.A → H.A
  map_zero : fn G.zero = H.zero
  map_add : ∀ x y, fn (G.add x y) = H.add (fn x) (fn y)

/-- Identity homomorphism. -/
def abId (G : AbGrp) : AbHom G G where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

/-- Composition of abelian group homomorphisms. -/
def abComp {G H K : AbGrp} (g : AbHom H K) (f : AbHom G H) : AbHom G K where
  fn := fun x => g.fn (f.fn x)
  map_zero := Eq.trans (congrArg g.fn f.map_zero) g.map_zero
  map_add := fun x y => Eq.trans (congrArg g.fn (f.map_add x y)) (g.map_add (f.fn x) (f.fn y))

/-- Transport along an equality of abelian groups. -/
def abEqCast {G H : AbGrp} (h : G = H) : AbHom G H :=
  h ▸ abId G

/-- Exactness of G --f--> H --g--> K at H. -/
def IsExact {G H K : AbGrp} (f : AbHom G H) (g : AbHom H K) : Prop :=
  ∀ y : H.A, g.fn y = K.zero ↔ ∃ x : G.A, f.fn x = y

/-- A cohomological functor applied to a Postnikov / filtration tower
    ... -> X_{p+1} -> X_p -> C_p -> Sigma X_{p+1} -> ... in a triangulated category. -/
structure FilteredTriTower where
  HX : Int → Int → AbGrp
  HC : Int → Int → AbGrp
  u : ∀ p n, AbHom (HX (p + 1) n) (HX p n)
  v : ∀ p n, AbHom (HX p n) (HC p n)
  w : ∀ p n, AbHom (HC p n) (HX (p + 1) (n + 1))
  exact_X : ∀ p n, IsExact (u p n) (v p n)
  exact_C : ∀ p n, IsExact (v p n) (w p n)
  exact_X' : ∀ p n, IsExact (w p n) (u p (n + 1))

/-- A cohomological exact couple (D^{p,q}, E^{p,q}, i, j, k) in Ab. -/
structure ExactCouple where
  D : Int → Int → AbGrp
  E : Int → Int → AbGrp
  i : ∀ p q, AbHom (D (p + 1) (q - 1)) (D p q)
  j : ∀ p q, AbHom (D p q) (E p q)
  k : ∀ p q, AbHom (E p q) (D (p + 1) q)
  exact_D : ∀ p q, IsExact (i p q) (j p q)
  exact_E : ∀ p q, IsExact (j p q) (k p q)
  exact_D' : ∀ p q, IsExact (k p q)
    (abComp (i p (q + 1)) (abEqCast (congrArg (D (p + 1)) (Int.add_sub_cancel q 1).symm)))

/-- Step (p, q) -> (p + 1, q - 1) iterated m times. -/
def iterPQ (p q : Int) : Nat → Int × Int
  | 0 => (p, q)
  | m + 1 => ((iterPQ p q m).1 + 1, (iterPQ p q m).2 - 1)

/-- Step (p, q) -> (p - 1, q + 1) iterated m times. -/
def iterPQDown (p q : Int) : Nat → Int × Int
  | 0 => (p, q)
  | m + 1 => ((iterPQDown p q m).1 - 1, (iterPQDown p q m).2 + 1)

/-- Downward-indexed i-map D^{p,q} -> D^{p-1, q+1}. -/
def ExactCouple.iDown (C : ExactCouple) (p q : Int) :
    AbHom (C.D p q) (C.D (p - 1) (q + 1)) :=
  abComp (C.i (p - 1) (q + 1))
    (abEqCast (congr (congrArg C.D (Int.sub_add_cancel p 1).symm)
                     (Int.add_sub_cancel q 1).symm))

/-- Iterated i^m : D^{p+m, q-m} -> D^{p,q}. -/
def iterI (C : ExactCouple) (p q : Int) : (m : Nat) →
    AbHom (C.D (iterPQ p q m).1 (iterPQ p q m).2) (C.D p q)
  | 0 => abId (C.D p q)
  | m + 1 => abComp (iterI C p q m) (C.i (iterPQ p q m).1 (iterPQ p q m).2)

/-- Iterated i^m : D^{p,q} -> D^{p-m, q+m}. -/
def iterIDown (C : ExactCouple) (p q : Int) : (m : Nat) →
    AbHom (C.D p q) (C.D (iterPQDown p q m).1 (iterPQDown p q m).2)
  | 0 => abId (C.D p q)
  | m + 1 => abComp (C.iDown (iterPQDown p q m).1 (iterPQDown p q m).2) (iterIDown C p q m)

/-- Verdier (m+1)-cycles in E^{p,q}: elements whose boundary k(x) lifts m steps along i. -/
def ZCycle (C : ExactCouple) (m : Nat) (p q : Int) (x : (C.E p q).A) : Prop :=
  ∃ y : (C.D (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2).A,
    (iterI C (p + 1) q m).fn y = (C.k p q).fn x

/-- Verdier (m+1)-boundaries in E^{p,q}: images under j of elements killed by i^m. -/
def BBoundary (C : ExactCouple) (m : Nat) (p q : Int) (x : (C.E p q).A) : Prop :=
  ∃ w : (C.D p q).A, (C.j p q).fn w = x ∧
    (iterIDown C p q m).fn w = (C.D (iterPQDown p q m).1 (iterPQDown p q m).2).zero

/-- Quotient relation for a subquotient Z / B inside an abelian group G. -/
def SubquotRel (G : AbGrp) (Z B : G.A → Prop) (a b : Subtype Z) : Prop :=
  B (G.add a.1 (G.neg b.1))

/-- The subquotient type Z / B. -/
def Subquot (G : AbGrp) (Z B : G.A → Prop) : Type :=
  Quot (SubquotRel G Z B)

/-- The (m+1)-th page E_{m+1}^{p,q} = Z_{m+1}^{p,q} / B_{m+1}^{p,q} of an exact couple. -/
def PageObj (C : ExactCouple) (m : Nat) (p q : Int) : Type :=
  Subquot (C.E p q) (ZCycle C m p q) (BBoundary C m p q)

/-- Canonical class [x] in E_{m+1}^{p,q}. -/
def pageMk (C : ExactCouple) (m : Nat) (p q : Int) (x : (C.E p q).A) (hx : ZCycle C m p q x) :
    PageObj C m p q :=
  Quot.mk _ ⟨x, hx⟩

/-- Zero class in E_{m+1}^{p,q}. -/
def pageZero (C : ExactCouple) (m : Nat) (p q : Int) : PageObj C m p q :=
  pageMk C m p q (C.E p q).zero
    ⟨(C.D _ _).zero, Eq.trans (iterI C (p + 1) q m).map_zero (C.k p q).map_zero.symm⟩

/-- Bounded filtration of length N: D^{p,q} = 0 for p > N and E^{p,q} = 0 for p < 0. -/
def IsBoundedCouple (C : ExactCouple) (N : Nat) : Prop :=
  (∀ p q, (N : Int) < p → ∀ y : (C.D p q).A, y = (C.D p q).zero) ∧
  (∀ p q, p < 0 → ∀ x : (C.E p q).A, x = (C.E p q).zero)

/-- A first-quadrant exact couple: E^{p,q} = 0 if p < 0 or q < 0, and D^{p,q} = 0 if q < 0. -/
def IsFirstQuadrant (C : ExactCouple) : Prop :=
  (∀ p q, (p < 0 ∨ q < 0) → ∀ x : (C.E p q).A, x = (C.E p q).zero) ∧
  (∀ p q, q < 0 → ∀ y : (C.D p q).A, y = (C.D p q).zero)

/-- Filtration F^p H^n := im(i^p : D^{p, n-p} -> D^{0, n}) on H^n = D^{0, n}. -/
def FiltSub (C : ExactCouple) (n : Int) (p : Nat) (x : (C.D 0 n).A) : Prop :=
  ∃ y : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A, (iterI C 0 n p).fn y = x

/-- Associated graded gr^p H^n = F^p H^n / F^{p+1} H^n. -/
def AssocGraded (C : ExactCouple) (n : Int) (p : Nat) : Type :=
  Subquot (C.D 0 n) (FiltSub C n p) (FiltSub C n (p + 1))

/-- Verdier lifting predicate characterizing the (m+1)-th differential d_{m+1}. -/
def IsVerdierDiff (C : ExactCouple) (m : Nat)
    (d : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2) : Prop :=
  ∀ p q x (hx : ZCycle C m p q x)
    (y : (C.D (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2).A),
    (iterI C (p + 1) q m).fn y = (C.k p q).fn x →
    ∃ hz : ZCycle C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2 ((C.j _ _).fn y),
      d p q (pageMk C m p q x hx) = pageMk C m _ _ ((C.j _ _).fn y) hz

/-- Main theorem for MO-453164: derived-category exact-couple construction of the
    hypercohomology spectral sequence, explicit Verdier differentials on all pages,
    bounded convergence, the 5-term exact sequence, and a non-degenerate witness. -/
theorem main :
    -- Part 1: Every filtered triangulated tower induces an exact couple
    -- D^{p,q} = H^{p+q}(X_p), E^{p,q} = H^{p+q}(C_p).
    (∀ T : FilteredTriTower,
      ∃ C : ExactCouple,
        (∀ p q, C.D p q = T.HX p (p + q)) ∧
        (∀ p q, C.E p q = T.HC p (p + q))) ∧
    -- Part 2: For every exact couple and every page r = m + 1 >= 1, there is a unique
    -- Verdier differential d_{m+1} on E_{m+1}, satisfying d_{m+1}^2 = 0, d_1 = j o k,
    -- and canonical homology identification H(E_{m+1}, d_{m+1}) ~= E_{m+2}.
    (∀ (C : ExactCouple) (m : Nat),
      ∃ (d : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2),
        IsVerdierDiff C m d ∧
        (∀ d', IsVerdierDiff C m d' → ∀ p q u, d' p q u = d p q u) ∧
        (∀ p q u,
          d (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2 (d p q u) = pageZero C m _ _) ∧
        (∀ (d1 : ∀ p q, PageObj C 0 p q → PageObj C 0 (p + 1) q),
          IsVerdierDiff C 0 d1 →
          ∀ p q (x : (C.E p q).A) (hx : ZCycle C 0 p q x)
            (hy : ZCycle C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x))),
            d1 p q (pageMk C 0 p q x hx) =
              pageMk C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x)) hy) ∧
        (∀ p q,
          ∃ ψ : { u : PageObj C m p q // d p q u = pageZero C m _ _ } → PageObj C (m + 1) p q,
            Function.Surjective ψ ∧
            (∀ x (hx1 : ZCycle C (m + 1) p q x) (hx : ZCycle C m p q x)
               (hd0 : d p q (pageMk C m p q x hx) = pageZero C m _ _),
              ψ ⟨pageMk C m p q x hx, hd0⟩ = pageMk C (m + 1) p q x hx1) ∧
            (∀ u : { u : PageObj C m p q // d p q u = pageZero C m _ _ },
              ψ u = pageZero C (m + 1) p q ↔
                ∃ (p' q' : Int)
                  (hp : (iterPQ (p' + 1) q' m).1 = p)
                  (hq : (iterPQ (p' + 1) q' m).2 = q)
                  (v : PageObj C m p' q'),
                  d p' q' v = hp ▸ hq ▸ u.1))) ∧
    -- Part 3: Bounded filtration degeneration at E_{N+1} and convergence gr^p H^n ~= E_{N+1}^{p, n-p}.
    (∀ (C : ExactCouple) (N : Nat),
      IsBoundedCouple C N →
      (∀ (m : Nat)
         (d : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2),
        IsVerdierDiff C m d → N ≤ m → ∀ p q u, d p q u = pageZero C m _ _) ∧
      (∀ (n : Int) (p : Nat),
        p ≤ N →
        ∃ Θ : AssocGraded C n p → PageObj C N (iterPQ 0 n p).1 (iterPQ 0 n p).2,
          Function.Bijective Θ ∧
          (∀ (y : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A)
             (hz : ZCycle C N (iterPQ 0 n p).1 (iterPQ 0 n p).2 ((C.j _ _).fn y)),
            Θ (Quot.mk _ ⟨(iterI C 0 n p).fn y, ⟨y, rfl⟩⟩) =
              pageMk C N _ _ ((C.j _ _).fn y) hz))) ∧
    -- Part 4: First-quadrant 5-term exact sequence and edge isomorphism D^{0,0} ~= E_2^{0,0}.
    (∀ (C : ExactCouple)
       (d2 : ∀ p q, PageObj C 1 p q → PageObj C 1 (iterPQ (p + 1) q 1).1 (iterPQ (p + 1) q 1).2),
      IsFirstQuadrant C →
      IsVerdierDiff C 1 d2 →
      (∃ e0 : (C.D 0 0).A → PageObj C 1 0 0,
        Function.Bijective e0 ∧
        ∀ (x : (C.D 0 0).A) (hx : ZCycle C 1 0 0 ((C.j 0 0).fn x)),
          e0 x = pageMk C 1 0 0 ((C.j 0 0).fn x) hx) ∧
      (∃ (α : PageObj C 1 1 0 → (C.D 0 1).A)
         (β : (C.D 0 1).A → PageObj C 1 0 1)
         (γ : PageObj C 1 2 0 → (C.D 0 2).A),
        (∀ (w : (C.D 1 0).A) (hw : ZCycle C 1 1 0 ((C.j 1 0).fn w)),
          α (pageMk C 1 1 0 ((C.j 1 0).fn w) hw) = (C.i 0 1).fn w) ∧
        (∀ (x : (C.D 0 1).A) (hx : ZCycle C 1 0 1 ((C.j 0 1).fn x)),
          β x = pageMk C 1 0 1 ((C.j 0 1).fn x) hx) ∧
        (∀ (y : (C.D 2 0).A) (hy : ZCycle C 1 2 0 ((C.j 2 0).fn y)),
          γ (pageMk C 1 2 0 ((C.j 2 0).fn y) hy) = (C.i 0 2).fn ((C.i 1 1).fn y)) ∧
        Function.Injective α ∧
        (∀ x : (C.D 0 1).A, β x = pageZero C 1 0 1 ↔ ∃ u, α u = x) ∧
        (∀ u : PageObj C 1 0 1, d2 0 1 u = pageZero C 1 2 0 ↔ ∃ x, β x = u) ∧
        (∀ v : PageObj C 1 2 0, γ v = (C.D 0 2).zero ↔ ∃ u, d2 0 1 u = v))) ∧
    -- Part 5: Concrete non-degenerate bounded first-quadrant filtered triangulated tower
    -- whose induced exact couple has nonzero d_2^{0,1} and nontrivial edge terms.
    (∃ (T : FilteredTriTower) (C : ExactCouple)
       (d2 : ∀ p q, PageObj C 1 p q → PageObj C 1 (iterPQ (p + 1) q 1).1 (iterPQ (p + 1) q 1).2),
      (∀ p q, C.D p q = T.HX p (p + q)) ∧
      (∀ p q, C.E p q = T.HC p (p + q)) ∧
      IsBoundedCouple C 2 ∧
      IsFirstQuadrant C ∧
      IsVerdierDiff C 1 d2 ∧
      (∃ u : PageObj C 1 0 1, d2 0 1 u ≠ pageZero C 1 2 0) ∧
      (∃ u : PageObj C 1 1 0, u ≠ pageZero C 1 1 0)) := by
  sorry

end OMA.S_mo_453164
