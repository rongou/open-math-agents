import Mathlib.Init

namespace OMA.S_mo_322581

-- ============================================================================
-- Part 1: Disproof of Delta_{Gr C} = 0 via the Cofree Conilpotent Coalgebra
--         T^c_+(Z) with Deconcatenation Comultiplication
-- ============================================================================

/-- Basis elements of the reduced tensor coalgebra T^c_+(Z) are positive
    integers n >= 1 (representing v^(otimes n)). Deconcatenation sends n to
    the sum over all pairs (a, b) with a >= 1, b >= 1, a + b = n. -/
def deconcatCoeff (n a b : Nat) : Int :=
  if a ≥ 1 ∧ b ≥ 1 ∧ a + b = n then 1 else 0

/-- Primitive filtration degree on T^c_+(Z): e_n lies in F_p iff n <= p.
    In Gr(T^c_+(Z)), the induced comultiplication preserves total degree
    (a + b = n), so Gr_n -> Gr_a (x) Gr_b has the exact same coefficient. -/
def grDeconcatCoeff (n a b : Nat) : Int :=
  if a ≥ 1 ∧ b ≥ 1 ∧ a + b = n then deconcatCoeff n a b else 0

-- ============================================================================
-- Part 2: Weight-m Composition Complex Gr'_m(B Omega C) and Explicit
--         Contracting Homotopy for Keller's Decreasing Weight Filtration
-- ============================================================================

/-- Sum of entries of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Predicate that a list alpha is a valid composition of weight m
    (all blocks >= 1 and sum = m). -/
def IsComp (m : Nat) (α : List Nat) : Prop :=
  (∀ x ∈ α, x ≥ 1) ∧ listSum α = m

/-- A formal Z-linear combination of compositions. -/
abbrev CompChain := List (Int × List Nat)

/-- Coefficient of a target composition beta in a formal chain. -/
def chainCoeff (c : CompChain) (β : List Nat) : Int :=
  match c with
  | [] => 0
  | (k, α) :: rest => (if α = β then k else 0) + chainCoeff rest β

/-- Scale a formal chain by an integer. -/
def chainScale (s : Int) (c : CompChain) : CompChain :=
  c.map (fun p => (s * p.1, p.2))

/-- Alternating sign (-1)^r as an integer. -/
def altSign (r : Nat) : Int :=
  if r % 2 = 0 then 1 else -1

/-- Merge blocks at positions r and r+1 in a composition (0-indexed),
    keeping the list unchanged if r + 1 >= length. -/
def mergeAt : Nat → List Nat → List Nat
  | _, [] => []
  | _, [a] => [a]
  | 0, a :: b :: rest => (a + b) :: rest
  | r + 1, a :: rest => a :: mergeAt r rest

/-- Bar differential d_mu on a single composition alpha = [i_1, ..., i_k]:
    sum_{r = 0}^{k - 2} (-1)^(r + 1) * mergeAt r alpha. -/
def barDiffAux (α : List Nat) : Nat → CompChain
  | 0 => []
  | n + 1 => barDiffAux α n ++ [(altSign (n + 1), mergeAt n α)]

def barDiffSingle (α : List Nat) : CompChain :=
  barDiffAux α (α.length - 1)

/-- Linear extension of the bar differential to CompChain. -/
def barDiff : CompChain → CompChain
  | [] => []
  | (k, α) :: rest => chainScale k (barDiffSingle α) ++ barDiff rest

/-- Explicit contracting homotopy h on Gr'_m(B Omega C) (for m >= 2):
    splits off 1 from the first block if i_1 >= 2 (with sign -1), and
    annihilates compositions with i_1 = 1. -/
def barHomotopySingle : List Nat → CompChain
  | [] => []
  | a :: rest =>
      if a ≥ 2 then [(-1, 1 :: (a - 1) :: rest)] else []

/-- Linear extension of the contracting homotopy to CompChain. -/
def barHomotopy : CompChain → CompChain
  | [] => []
  | (k, α) :: rest => chainScale k (barHomotopySingle α) ++ barHomotopy rest

-- ============================================================================
-- Part 3: Keller's Convergence Theorem for Finite Decreasing Filtrations
--         and Exhaustive Increasing Filtrations of Chain Complexes
-- ============================================================================

/-- A Z-module (abelian group) chain complex with differential d^2 = 0. -/
structure ChainComplex where
  E : Type
  zero : E
  add : E → E → E
  neg : E → E
  d : E → E
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  d_zero : d zero = zero
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_neg : ∀ x, d (neg x) = neg (d x)
  d_sq : ∀ x, d (d x) = zero

/-- A chain map f : C -> D between chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  toFun : C.E → D.E
  map_zero : toFun C.zero = D.zero
  map_add : ∀ x y, toFun (C.add x y) = D.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (C.neg x) = D.neg (toFun x)
  map_d : ∀ x, toFun (C.d x) = D.d (toFun x)

/-- A finite decreasing filtration F_0 >= F_1 >= ... >= F_N = {0} on C. -/
structure FiniteDecFilt (C : ChainComplex) (N : Nat) where
  mem : Nat → C.E → Prop
  zero_mem : ∀ l, mem l C.zero
  add_mem : ∀ l x y, mem l x → mem l y → mem l (C.add x y)
  neg_mem : ∀ l x, mem l x → mem l (C.neg x)
  d_mem : ∀ l x, mem l x → mem l (C.d x)
  antitone : ∀ l x, mem (l + 1) x → mem l x
  top_eq : ∀ x, mem 0 x
  bot_eq : ∀ x, mem N x → x = C.zero

/-- Acyclicity of each associated graded quotient F_l / F_{l+1} (0 <= l < N). -/
def GrAcyclic {C : ChainComplex} {N : Nat} (F : FiniteDecFilt C N) : Prop :=
  ∀ l, l < N → ∀ x : C.E, F.mem l x → F.mem (l + 1) (C.d x) →
    ∃ y : C.E, F.mem l y ∧ F.mem (l + 1) (C.add x (C.neg (C.d y)))

/-- Exhaustive increasing filtration on a chain complex C. -/
structure ExhaustiveIncFilt (C : ChainComplex) where
  mem : Nat → C.E → Prop
  monotone : ∀ p x, mem p x → mem (p + 1) x
  exhaustive : ∀ x, ∃ p, mem p x

/-- Stage-wise quasi-isomorphism of a filtered chain map f : C -> D on
    stage p (surjective and injective on homology restricted to F_p). -/
def StageQuasiIso {C D : ChainComplex} (f : ChainMap C D)
    (FC : ExhaustiveIncFilt C) (FD : ExhaustiveIncFilt D) (p : Nat) : Prop :=
  (∀ y : D.E, FD.mem p y → D.d y = D.zero →
    ∃ x : C.E, FC.mem p x ∧ C.d x = C.zero ∧
      ∃ z : D.E, FD.mem p z ∧ D.add y (D.neg (f.toFun x)) = D.d z) ∧
  (∀ x : C.E, FC.mem p x → C.d x = C.zero →
    (∃ z : D.E, FD.mem p z ∧ f.toFun x = D.d z) →
    ∃ w : C.E, FC.mem p w ∧ x = C.d w)

/-- Global quasi-isomorphism of a chain map f : C -> D (bijective on homology). -/
def IsQuasiIso {C D : ChainComplex} (f : ChainMap C D) : Prop :=
  (∀ y : D.E, D.d y = D.zero →
    ∃ x : C.E, C.d x = C.zero ∧ ∃ z : D.E, D.add y (D.neg (f.toFun x)) = D.d z) ∧
  (∀ x : C.E, C.d x = C.zero →
    (∃ z : D.E, f.toFun x = D.d z) →
    ∃ w : C.E, x = C.d w)

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete formalization of MO-322581 (Lefevre-Hasegawa Lemma 1.3.2.3 c and
    Keller's errata on psi : C -> B Omega C):
    (1) [Disproof of Delta_{Gr C} = 0]: On the cofree conilpotent coalgebra
        T^c_+(Z) with primitive filtration, the induced comultiplication on
        Gr(T^c_+(Z)) does NOT vanish: for every n >= 2, grDeconcatCoeff n 1 (n-1) = 1 != 0.
    (2) [Weight-m composition complex Gr'_m(B Omega C) for Keller's decreasing
        filtration F'_l]:
        (2a) For m = 1, the unique valid composition is [1] (so Gr'_1 ~= C).
        (2b) For every m >= 2 and every valid composition alpha of m,
             d_mu(h(alpha)) + h(d_mu(alpha)) = alpha coefficientwise
             (explicit contracting homotopy proving Gr'_m(B Omega C) is acyclic).
        (2c) For every composition alpha, d_mu(d_mu(alpha)) = 0 coefficientwise.
    (3) [Keller's convergence mechanism]:
        (3a) Finite decreasing filtration acyclicity: if F is a finite decreasing
             filtration of a chain complex C with every quotient F_l / F_{l+1}
             acyclic, then C is acyclic (every cycle is a boundary).
        (3b) Weight bound on primitive filtration stages: every composition alpha
             with positive blocks has length <= listSum alpha (so F'_{p+1} vanishes
             on stage F_p of the primitive filtration).
        (3c) Exhaustive increasing filtration colimit: if a filtered chain map
             f : C -> D is a quasi-isomorphism on every finite stage p, then f
             is a global quasi-isomorphism. -/
theorem main :
    (∀ n : Nat, n ≥ 2 → grDeconcatCoeff n 1 (n - 1) ≠ 0) ∧
    ((∀ α : List Nat, IsComp 1 α ↔ α = [1]) ∧
     (∀ (m : Nat) (_hm : m ≥ 2) (α : List Nat) (_hα : IsComp m α) (β : List Nat),
        chainCoeff (barDiff (barHomotopySingle α) ++ barHomotopy (barDiffSingle α)) β =
        chainCoeff [(1, α)] β) ∧
     (∀ (α β : List Nat), chainCoeff (barDiff (barDiffSingle α)) β = 0)) ∧
    ((∀ (C : ChainComplex) (N : Nat) (F : FiniteDecFilt C N),
        GrAcyclic F → ∀ x : C.E, C.d x = C.zero → ∃ y : C.E, x = C.d y) ∧
     (∀ (m : Nat) (α : List Nat), IsComp m α → α.length ≤ m) ∧
     (∀ (C D : ChainComplex) (f : ChainMap C D)
        (FC : ExhaustiveIncFilt C) (FD : ExhaustiveIncFilt D),
        (∀ p, StageQuasiIso f FC FD p) → IsQuasiIso f)) := by
  sorry

end OMA.S_mo_322581
