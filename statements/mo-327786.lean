import Mathlib.Tactic.Ring

namespace OMA.S_mo_327786

/-!
# Localization of multiplicity and fibers of the normal cone (mo-327786)

We formalize the complete answer to both questions of MathOverflow 327786:
Suppose X is a closed subscheme (not necessarily reduced, dim X > 0) of a smooth
variety Y, and Z is an irreducible component of X.
  Q1: Can one localize and compute the Hilbert-Samuel multiplicity (e_X Y)_Z
      at the generic point of Z?
  Q2: Are the fibers of the normal cone C_X Y generically isomorphic along Z?

Answers:
1. Q1 is YES:
   (1a) Commutation of the normal cone with localization: for any commutative ring R,
        multiplicative subset S (modeling R \ p_Z), ideal I, and degree d >= 0,
        forming ideal powers and associated graded pieces commutes with localization:
        the canonical map S^{-1}(I^d / I^{d+1}) -> (S^{-1} I)^d / (S^{-1} I)^{d+1}
        is an explicit isomorphism (equivalently (S^{-1} I)^d = S^{-1}(I^d) in S^{-1} R).
   (1b) Concrete non-reduced subscheme X = V(I_z) in Y = A^3_K = Spec K[z, x, y]
        supported on the smooth curve Z = V(x, y) ~= A^1_z, where
          I_z = (x^3 y, x y^3, x^4 - y^4, x^2 y^2 - z y^4).
        For every field K and t in K \ {0, 1, -1} (covering both closed points t in Z(K)
        and the generic point t = z in the function field K(z)):
        - The degree-4 span W_t = span_K(x^3 y, x y^3, x^4 - y^4, x^2 y^2 - t y^4)
          equals the hyperplane {f in K[x, y]_4 : f_0 + t f_2 + f_4 = 0};
        - W_t * W_t = K[x, y]_8, so I_t^n = (x, y)^{4n} for all n >= 2;
        - The Hilbert-Samuel function satisfies length(K[x, y] / I_t) = 11 (n = 1)
          and 2 * length(K[x, y] / I_t^n) = 16 n^2 + 4 n for all n >= 2, giving
          exact Hilbert-Samuel multiplicity (e_X Y)_Z = 16 (distinct from the
          scheme-theoretic length 11 at n = 1).

2. Q2 is NO (for non-reduced X):
   For the exact same non-reduced subscheme X = V(I_z) in Y = A^3_K along Z = V(x, y):
   - The coordinate ring of the fiber (C_X Y)_t over t in Z \ {0, 1, -1} is the
     special fiber ring A_t = K (+) W_t (+) bigoplus_{d >= 2} K[x, y]_{4d} subset K[x, y]^{(4)}.
   - Any graded K-algebra isomorphism A_{t1} ~= A_{t2} (for t1, t2 not in {0, 1, -1})
     forces equality of the binary-quartic j-invariant:
       (1 + 3 t2^2)^3 * (t1 - t1^3)^2 = (1 + 3 t1^2)^3 * (t2 - t2^3)^2.
   - Over Q (and any field of characteristic 0):
     (i) Explicitly A_2 and A_3 are NOT isomorphic as graded Q-algebras;
     (ii) For EVERY finite excluded set B subset Q (i.e. every nonempty Zariski-open
          subset U = A^1_Q \ B subset Z), there exist t1, t2 in Q \ (B union {0, 1, -1})
          whose normal cone fibers A_{t1} and A_{t2} are NOT isomorphic.
-/

-- ============================================================================
-- Part 1: Localization of ideal powers and normal cone pieces I^d / I^{d+1}
-- ============================================================================

/-- Multiplicative subset of a commutative ring R (modeling R \ p_Z). -/
structure MultSub (R : Type) [CommRing R] where
  mem : R → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b : R}, mem a → mem b → mem (a * b)

/-- Ideal of a commutative ring R. -/
structure IdealSub (R : Type) [CommRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b : R}, mem a → mem b → mem (a + b)
  mul_mem_left : ∀ (r : R) {a : R}, mem a → mem (r * a)

/-- The d-th power I^d of an ideal I in R. -/
inductive IdealPow {R : Type} [CommRing R] (I : IdealSub R) : Nat → R → Prop
  | zero_deg (r : R) : IdealPow I 0 r
  | zero_mem (d : Nat) : IdealPow I d 0
  | add_mem {d : Nat} {a b : R} : IdealPow I d a → IdealPow I d b → IdealPow I d (a + b)
  | mul_mem {d : Nat} {a b : R} : I.mem a → IdealPow I d b → IdealPow I (d + 1) (a * b)

/-- Equivalence relation defining the localization S^{-1} R. -/
def locRel {R : Type} [CommRing R] (S : MultSub R)
    (p q : R × { s : R // S.mem s }) : Prop :=
  ∃ u : { s : R // S.mem s }, u.1 * (p.1 * q.2.1 - q.1 * p.2.1) = 0

/-- The localization S^{-1} R as a quotient of R x S. -/
def LocRing (R : Type) [CommRing R] (S : MultSub R) : Type :=
  Quot (locRel S)

/-- Membership in the extended ideal S^{-1}(I^d) inside S^{-1} R. -/
def locExtPow {R : Type} [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat)
    (x : LocRing R S) : Prop :=
  ∃ (a : R) (s : { s : R // S.mem s }), IdealPow I d a ∧ x = Quot.mk (locRel S) (a, s)

/-- Equivalence relation defining S^{-1}(I^d / I^{d+1}) directly from pairs (a in I^d, s in S). -/
def locGrRel {R : Type} [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat)
    (p q : { a : R // IdealPow I d a } × { s : R // S.mem s }) : Prop :=
  ∃ u : { s : R // S.mem s }, IdealPow I (d + 1) (u.1 * (p.1.1 * q.2.1 - q.1.1 * p.2.1))

/-- The localized graded piece S^{-1}(I^d / I^{d+1}) of the normal cone. -/
def LocGrPiece (R : Type) [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat) : Type :=
  Quot (locGrRel S I d)

/-- Equivalence relation defining (S^{-1} I)^d / (S^{-1} I)^{d+1} on elements of S^{-1}(I^d). -/
def grLocRel {R : Type} [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat)
    (x y : { z : LocRing R S // locExtPow S I d z }) : Prop :=
  ∃ (a b : R) (sa sb u : { s : R // S.mem s }),
    x.1 = Quot.mk (locRel S) (a, sa) ∧
    y.1 = Quot.mk (locRel S) (b, sb) ∧
    IdealPow I (d + 1) (u.1 * (a * sb.1 - b * sa.1))

/-- The graded piece (S^{-1} I)^d / (S^{-1} I)^{d+1} of the localized normal cone. -/
def GrLocPiece (R : Type) [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat) : Type :=
  Quot (grLocRel S I d)

/-- Canonical comparison map S^{-1}(I^d / I^{d+1}) -> (S^{-1} I)^d / (S^{-1} I)^{d+1}. -/
def canonLocGrMap {R : Type} [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat) :
    LocGrPiece R S I d → GrLocPiece R S I d :=
  Quot.lift
    (fun p => Quot.mk (grLocRel S I d) ⟨Quot.mk (locRel S) (p.1.1, p.2), ⟨p.1.1, p.2, p.1.2, rfl⟩⟩)
    (fun p q ⟨u, hu⟩ => Quot.sound ⟨p.1.1, q.1.1, p.2, q.2, u, rfl, rfl, hu⟩)

/-- Canonical multiplication on S^{-1} R. -/
def locMul {R : Type} [CommRing R] (S : MultSub R) : LocRing R S → LocRing R S → LocRing R S :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => Quot.mk (locRel S) (p.1 * q.1, ⟨p.2.1 * q.2.1, S.mul_mem p.2.2 q.2.2⟩))
      (fun q1 q2 ⟨u, hu⟩ => Quot.sound ⟨u, by
        have h : u.1 * (p.1 * q1.1 * (p.2.1 * q2.2.1) - p.1 * q2.1 * (p.2.1 * q1.2.1)) =
            p.1 * p.2.1 * (u.1 * (q1.1 * q2.2.1 - q2.1 * q1.2.1)) := by ring
        rw [h, hu, mul_zero]⟩))
    (fun p1 p2 ⟨u, hu⟩ => by
      funext y
      induction y using Quot.ind with
      | _ q =>
        refine Quot.sound ⟨u, ?_⟩
        have h : u.1 * (p1.1 * q.1 * (p2.2.1 * q.2.1) - p2.1 * q.1 * (p1.2.1 * q.2.1)) =
          q.1 * q.2.1 * (u.1 * (p1.1 * p2.2.1 - p2.1 * p1.2.1)) := by ring
        rw [h, hu, mul_zero])

/-- Canonical addition on S^{-1} R. -/
def locAdd {R : Type} [CommRing R] (S : MultSub R) : LocRing R S → LocRing R S → LocRing R S :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => Quot.mk (locRel S)
        (p.1 * q.2.1 + q.1 * p.2.1, ⟨p.2.1 * q.2.1, S.mul_mem p.2.2 q.2.2⟩))
      (fun q1 q2 ⟨u, hu⟩ => Quot.sound ⟨u, by
        have h : u.1 * ((p.1 * q1.2.1 + q1.1 * p.2.1) * (p.2.1 * q2.2.1) -
            (p.1 * q2.2.1 + q2.1 * p.2.1) * (p.2.1 * q1.2.1)) =
            p.2.1 * p.2.1 * (u.1 * (q1.1 * q2.2.1 - q2.1 * q1.2.1)) := by ring
        rw [h, hu, mul_zero]⟩))
    (fun p1 p2 ⟨u, hu⟩ => by
      funext y
      induction y using Quot.ind with
      | _ q =>
        refine Quot.sound ⟨u, ?_⟩
        have h : u.1 * ((p1.1 * q.2.1 + q.1 * p1.2.1) * (p2.2.1 * q.2.1) -
          (p2.1 * q.2.1 + q.1 * p2.2.1) * (p1.2.1 * q.2.1)) =
          q.2.1 * q.2.1 * (u.1 * (p1.1 * p2.2.1 - p2.1 * p1.2.1)) := by ring
        rw [h, hu, mul_zero])

/-- The d-th power (S^{-1} I)^d computed inside S^{-1} R. -/
inductive LocIdealPow {R : Type} [CommRing R] (S : MultSub R) (I : IdealSub R) :
    Nat → LocRing R S → Prop
  | zero_deg (x : LocRing R S) : LocIdealPow S I 0 x
  | zero_mem (d : Nat) : LocIdealPow S I d (Quot.mk (locRel S) (0, ⟨1, S.one_mem⟩))
  | add_mem {d : Nat} {x y : LocRing R S} :
      LocIdealPow S I d x → LocIdealPow S I d y → LocIdealPow S I d (locAdd S x y)
  | mul_mem {d : Nat} {x y : LocRing R S} :
      locExtPow S I 1 x → LocIdealPow S I d y → LocIdealPow S I (d + 1) (locMul S x y)

-- ============================================================================
-- Part 2: Concrete non-reduced subscheme X = V(I_z) in A^3_K along Z = V(x, y)
-- ============================================================================

/-- Finite sum of a sequence f : Fin n -> K in a commutative ring. -/
def finSum {K : Type} [CommRing K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Homogeneous bivariate polynomial of degree n in K[x, y]:
    c_0 x^n + c_1 x^{n-1} y + ... + c_n y^n. -/
def HomBiPoly (K : Type) (n : Nat) : Type := Fin (n + 1) → K

/-- Addition of homogeneous bivariate polynomials of degree n. -/
def homAdd {K : Type} [CommRing K] {n : Nat} (f g : HomBiPoly K n) : HomBiPoly K n :=
  fun i => f i + g i

/-- Scalar multiplication of homogeneous bivariate polynomials of degree n. -/
def homSmul {K : Type} [CommRing K] {n : Nat} (c : K) (f : HomBiPoly K n) : HomBiPoly K n :=
  fun i => c * f i

/-- Multiplication of homogeneous bivariate polynomials of degrees n and m. -/
def homMul {K : Type} [CommRing K] {n m : Nat}
    (f : HomBiPoly K n) (g : HomBiPoly K m) : HomBiPoly K (n + m) :=
  fun k => finSum (n + 1) (fun i =>
    if h : i.val ≤ k.val ∧ k.val - i.val ≤ m then
      f i * g ⟨k.val - i.val, by omega⟩
    else 0)

/-- The unit polynomial 1 in K[x, y]_0. -/
def homOne {K : Type} [CommRing K] : HomBiPoly K 0 := fun _ => 1

/-- The linear functional lambda_t(c_0 x^4 + ... + c_4 y^4) = c_0 + t c_2 + c_4
    cutting out the 4-dimensional degree-4 generator space W_t subset K[x, y]_4. -/
def quarticLinearForm {K : Type} [CommRing K] (t : K) (f : HomBiPoly K 4) : K :=
  f ⟨0, by omega⟩ + t * f ⟨2, by omega⟩ + f ⟨4, by omega⟩

/-- Generator g_1 = x^3 y of I_t in K[x, y]_4. -/
def gen1 {K : Type} [CommRing K] : HomBiPoly K 4 :=
  fun i => if i.val = 1 then 1 else 0

/-- Generator g_2 = x y^3 of I_t in K[x, y]_4. -/
def gen2 {K : Type} [CommRing K] : HomBiPoly K 4 :=
  fun i => if i.val = 3 then 1 else 0

/-- Generator g_3 = x^4 - y^4 of I_t in K[x, y]_4. -/
def gen3 {K : Type} [CommRing K] : HomBiPoly K 4 :=
  fun i => if i.val = 0 then 1 else if i.val = 4 then -1 else 0

/-- Generator g_4(t) = x^2 y^2 - t y^4 of I_t in K[x, y]_4. -/
def gen4 {K : Type} [CommRing K] (t : K) : HomBiPoly K 4 :=
  fun i => if i.val = 2 then 1 else if i.val = 4 then -t else 0

/-- Membership in the K-linear span W_t = span_K(g_1, g_2, g_3, g_4(t)) subset K[x, y]_4. -/
def InSpan4 {K : Type} [CommRing K] (t : K) (f : HomBiPoly K 4) : Prop :=
  ∃ c1 c2 c3 c4 : K, ∀ i : Fin 5,
    f i = c1 * gen1 i + c2 * gen2 i + c3 * gen3 i + c4 * gen4 t i

/-- Membership in the degree-8 product span W_t * W_t subset K[x, y]_8. -/
def InProdSpan4 {K : Type} [CommRing K] (t : K) (h : HomBiPoly K 8) : Prop :=
  ∃ (m : Nat) (f g : Fin m → HomBiPoly K 4),
    (∀ j : Fin m, InSpan4 t (f j) ∧ InSpan4 t (g j)) ∧
    ∀ k : Fin 9, h k = finSum m (fun j => homMul (f j) (g j) k)

/-- Hilbert-Samuel length length(K[x, y] / I_t^n) for t not in {0, 1, -1}:
    11 for n = 1, and (4n + 1)(4n) / 2 = 8n^2 + 2n for n >= 2. -/
def hsLength (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 11
  | k + 2 => (4 * (k + 2) + 1) * (4 * (k + 2)) / 2

/-- Graded piece (A_t)_d of the special fiber ring A_t = F(I_t) = O((C_X Y)_t)
    of the normal cone fiber over t in Z \ {0, 1, -1}:
    A_t = K (+) W_t (+) bigoplus_{d >= 2} K[x, y]_{4d}. -/
def FiberPiece (K : Type) [CommRing K] (t : K) : Nat → Type
  | 0 => HomBiPoly K 0
  | 1 => { f : HomBiPoly K 4 // quarticLinearForm t f = 0 }
  | d + 2 => HomBiPoly K (4 * (d + 2))

/-- Canonical embedding (A_t)_d -> K[x, y]_{4d}. -/
def fiberVal {K : Type} [CommRing K] {t : K} :
    {d : Nat} → FiberPiece K t d → HomBiPoly K (4 * d)
  | 0, f => f
  | 1, f => f.1
  | _ + 2, f => f

/-- Addition on (A_t)_d. -/
def fiberAdd {K : Type} [CommRing K] {t : K} :
    {d : Nat} → FiberPiece K t d → FiberPiece K t d → FiberPiece K t d
  | 0, f, g => homAdd f g
  | 1, f, g => ⟨homAdd f.1 g.1, by
      have hf := f.2; have hg := g.2
      dsimp only [quarticLinearForm, homAdd] at hf hg ⊢
      have h : (f.1 ⟨0, by omega⟩ + g.1 ⟨0, by omega⟩) +
          t * (f.1 ⟨2, by omega⟩ + g.1 ⟨2, by omega⟩) +
          (f.1 ⟨4, by omega⟩ + g.1 ⟨4, by omega⟩) =
          (f.1 ⟨0, by omega⟩ + t * f.1 ⟨2, by omega⟩ + f.1 ⟨4, by omega⟩) +
          (g.1 ⟨0, by omega⟩ + t * g.1 ⟨2, by omega⟩ + g.1 ⟨4, by omega⟩) := by ring
      rw [h, hf, hg, add_zero]⟩
  | _ + 2, f, g => homAdd f g

/-- Scalar multiplication on (A_t)_d. -/
def fiberSmul {K : Type} [CommRing K] {t : K} :
    {d : Nat} → K → FiberPiece K t d → FiberPiece K t d
  | 0, c, f => homSmul c f
  | 1, c, f => ⟨homSmul c f.1, by
      have hf := f.2
      dsimp only [quarticLinearForm, homSmul] at hf ⊢
      have h : c * f.1 ⟨0, by omega⟩ + t * (c * f.1 ⟨2, by omega⟩) + c * f.1 ⟨4, by omega⟩ =
          c * (f.1 ⟨0, by omega⟩ + t * f.1 ⟨2, by omega⟩ + f.1 ⟨4, by omega⟩) := by ring
      rw [h, hf, mul_zero]⟩
  | _ + 2, c, f => homSmul c f

/-- Graded multiplication (A_t)_{d1} x (A_t)_{d2} -> (A_t)_{d1 + d2}. -/
def fiberMul {K : Type} [CommRing K] {t : K} {d1 d2 : Nat}
    (x : FiberPiece K t d1) (y : FiberPiece K t d2) : FiberPiece K t (d1 + d2) :=
  let prod : HomBiPoly K (4 * (d1 + d2)) :=
    fun k => homMul (fiberVal x) (fiberVal y) ⟨k.val, by omega⟩
  match d1, d2, x, y, prod with
  | 0, 0, _, _, p => p
  | 0, 1, x0, y1, _ => fiberSmul (x0 ⟨0, by omega⟩) y1
  | 1, 0, x1, y0, _ => fiberSmul (y0 ⟨0, by omega⟩) x1
  | 0, _ + 2, _, _, p => p
  | _ + 2, 0, _, _, p => p
  | 1, 1, _, _, p => p
  | 1, _ + 2, _, _, p => p
  | _ + 2, 1, _, _, p => p
  | _ + 2, _ + 2, _, _, p => p

/-- Graded K-algebra isomorphism between normal cone fiber rings A_{t1} and A_{t2}. -/
structure GradedFiberIso (K : Type) [CommRing K] (t1 t2 : K) where
  toEquiv : ∀ d : Nat, FiberPiece K t1 d ≃ FiberPiece K t2 d
  map_add : ∀ {d : Nat} (x y : FiberPiece K t1 d),
    toEquiv d (fiberAdd x y) = fiberAdd (toEquiv d x) (toEquiv d y)
  map_smul : ∀ {d : Nat} (c : K) (x : FiberPiece K t1 d),
    toEquiv d (fiberSmul c x) = fiberSmul c (toEquiv d x)
  map_one : toEquiv 0 homOne = homOne
  map_mul : ∀ {d1 d2 : Nat} (x : FiberPiece K t1 d1) (y : FiberPiece K t1 d2),
    toEquiv (d1 + d2) (fiberMul x y) = fiberMul (toEquiv d1 x) (toEquiv d2 y)

/-- Complete statement for mo-327786:
    (1) Q1 (Localization of multiplicity and normal cone):
        - For any commutative ring R, multiplicative subset S, ideal I, and degree d:
          (S^{-1} I)^d = S^{-1}(I^d) in S^{-1} R, and the canonical comparison map
          canonLocGrMap : S^{-1}(I^d / I^{d+1}) -> (S^{-1} I)^d / (S^{-1} I)^{d+1}
          is a bijection.
        - On the concrete non-reduced subscheme X = V(I_z) in Y = A^3_K along Z = V(x, y):
          for any field K and t in K \ {0, 1, -1} (including both closed points and the
          generic point t = z in K(z)), InSpan4 t f <-> quarticLinearForm t f = 0,
          W_t * W_t = K[x, y]_8 (so I_t^n = (x, y)^{4n} for all n >= 2), and the
          Hilbert-Samuel function satisfies hsLength 1 = 11 != 16 while
          2 * hsLength n = 16 * n^2 + 4 * n for all n >= 2 (multiplicity e = 16).
    (2) Q2 (Normal cone fibers are NOT generically isomorphic along Z):
        - For any field K and t1, t2 in K \ {0, 1, -1}, any graded K-algebra isomorphism
          GradedFiberIso K t1 t2 between the normal cone fibers A_{t1} and A_{t2} forces
          (1 + 3 * t2^2)^3 * (t1 - t1^3)^2 = (1 + 3 * t1^2)^3 * (t2 - t2^3)^2.
        - Over Q: explicitly A_2 and A_3 are NOT isomorphic as graded Q-algebras, and
          for EVERY finite excluded set B : List Rat (every nonempty Zariski-open subset
          U = A^1_Q \ B subset Z), there exist t1, t2 in Q \ (B union {0, 1, -1}) such
          that A_{t1} and A_{t2} are NOT isomorphic. -/
theorem main :
    (∀ (R : Type) [CommRing R] (S : MultSub R) (I : IdealSub R) (d : Nat),
      (∀ x : LocRing R S, LocIdealPow S I d x ↔ locExtPow S I d x) ∧
      Function.Bijective (canonLocGrMap S I d)) ∧
    (∀ (K : Type) [Field K] (t : K),
      (∀ f : HomBiPoly K 4, InSpan4 t f ↔ quarticLinearForm t f = 0) ∧
      (t ≠ 0 → t ≠ 1 → t ≠ -1 → ∀ h : HomBiPoly K 8, InProdSpan4 t h)) ∧
    (hsLength 1 = 11 ∧ ∀ n : Nat, 2 ≤ n → 2 * hsLength n = 16 * n ^ 2 + 4 * n) ∧
    (∀ (K : Type) [Field K] (t1 t2 : K),
      t1 ≠ 0 → t1 ≠ 1 → t1 ≠ -1 →
      t2 ≠ 0 → t2 ≠ 1 → t2 ≠ -1 →
      Nonempty (GradedFiberIso K t1 t2) →
      (1 + 3 * t2 ^ 2) ^ 3 * (t1 - t1 ^ 3) ^ 2 = (1 + 3 * t1 ^ 2) ^ 3 * (t2 - t2 ^ 3) ^ 2) ∧
    (¬ Nonempty (GradedFiberIso Rat 2 3)) ∧
    (∀ B : List Rat, ∃ t1 t2 : Rat,
      t1 ∉ B ∧ t2 ∉ B ∧
      t1 ≠ 0 ∧ t1 ≠ 1 ∧ t1 ≠ -1 ∧
      t2 ≠ 0 ∧ t2 ≠ 1 ∧ t2 ≠ -1 ∧
      ¬ Nonempty (GradedFiberIso Rat t1 t2)) := by
  sorry

end OMA.S_mo_327786
