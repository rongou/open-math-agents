import Mathlib.Init

namespace OMA.S_mo_397814

-- ============================================================================
-- Part 1: Binomial Coefficients mod 2, F_2[x]-Comodule Algebras, and the
--         Concrete Chern-Class Coaction on H*(BU(n); F_2) = F_2[c_1, ..., c_n]
-- ============================================================================

/-- Binomial coefficient C(a, b) mod 2 defined by Pascal's recurrence. -/
def chooseMod2 : Nat → Nat → Bool
  | _, 0 => true
  | 0, _ + 1 => false
  | a + 1, b + 1 => xor (chooseMod2 a b) (chooseMod2 a (b + 1))

/-- Algebraic data for a commutative F_2-algebra equipped with coaction
    components d_j : R -> R (encoding phi(a) = sum_{j >= 0} x^j tensor d_j(a)). -/
structure F2AlgData where
  R : Type
  zero : R
  add : R → R → R
  one : R
  mul : R → R → R
  d : Nat → R → R

/-- Finite sum sum_{i < n} f i in A. -/
def sumFinAlg (A : F2AlgData) : (n : Nat) → (Fin n → A.R) → A.R
  | 0, _ => A.zero
  | n + 1, f => A.add (sumFinAlg A n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Natural-number power a^k in A. -/
def powAlg (A : F2AlgData) (a : A.R) : Nat → A.R
  | 0 => A.one
  | k + 1 => A.mul (powAlg A a k) a

/-- Axioms for a commutative F_2[x]-comodule algebra (R, d_j). -/
structure IsF2ComoduleAlg (A : F2AlgData) : Prop where
  add_assoc : ∀ a b c : A.R, A.add (A.add a b) c = A.add a (A.add b c)
  add_comm : ∀ a b : A.R, A.add a b = A.add b a
  add_zero : ∀ a : A.R, A.add a A.zero = a
  add_self : ∀ a : A.R, A.add a a = A.zero
  mul_assoc : ∀ a b c : A.R, A.mul (A.mul a b) c = A.mul a (A.mul b c)
  mul_comm : ∀ a b : A.R, A.mul a b = A.mul b a
  mul_one : ∀ a : A.R, A.mul a A.one = a
  mul_zero : ∀ a : A.R, A.mul a A.zero = A.zero
  mul_add : ∀ a b c : A.R, A.mul a (A.add b c) = A.add (A.mul a b) (A.mul a c)
  d_zero : ∀ a : A.R, A.d 0 a = a
  d_add : ∀ j (a b : A.R), A.d j (A.add a b) = A.add (A.d j a) (A.d j b)
  d_one : ∀ j, j ≥ 1 → A.d j A.one = A.zero
  d_mul : ∀ j (a b : A.R),
    A.d j (A.mul a b) = sumFinAlg A (j + 1) (fun s => A.mul (A.d s.val a) (A.d (j - s.val) b))
  d_coassoc : ∀ i j (a : A.R),
    A.d j (A.d i a) = if chooseMod2 (i + j) i then A.d (i + j) a else A.zero
  d_fin : ∀ a : A.R, ∃ N : Nat, ∀ j > N, A.d j a = A.zero

/-- Drop trailing zeros from a coefficient list. -/
def trimZero {α : Type} [DecidableEq α] (z : α) : List α → List α
  | [] => []
  | a :: as =>
    match trimZero z as with
    | [] => if a = z then [] else [a]
    | bs => a :: bs

/-- Normalized univariate polynomials over α (no trailing zeros). -/
abbrev NormPoly (α : Type) [DecidableEq α] (z : α) := { l : List α // trimZero z l = l }

/-- Helper: list addition for univariate polynomials over A. -/
def listAdd (A : F2AlgData) : List A.R → List A.R → List A.R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => A.add a b :: listAdd A p q

/-- Helper: scalar multiplication of a coefficient list by c in A. -/
def listScale (A : F2AlgData) (c : A.R) : List A.R → List A.R
  | [] => []
  | a :: p => A.mul c a :: listScale A c p

/-- Helper: polynomial multiplication on raw coefficient lists. -/
def listMul (A : F2AlgData) : List A.R → List A.R → List A.R
  | [], _ => []
  | a :: p, q => listAdd A (listScale A a q) (A.zero :: listMul A p q)

/-- Helper: coaction component d_j on a raw univariate polynomial list over A,
    where the adjoined variable T has d_0(T) = T and d_i(T) = delta i (for i >= 1). -/
def listCoact (A : F2AlgData) (δ : Nat → A.R) : Nat → List A.R → List A.R
  | _, [] => []
  | j, a :: p =>
    let headTerm := [A.d j a]
    let shiftTerm := A.zero :: listCoact A δ j p
    let rec sumDelta : Nat → List A.R
      | 0 => []
      | i + 1 =>
        listAdd A (sumDelta i) (listScale A (δ (i + 1)) (listCoact A δ (j - (i + 1)) p))
    listAdd A headTerm (listAdd A shiftTerm (sumDelta j))

/-- Normalize a raw list into NormPoly A.R A.zero. -/
def mkNormPoly (A : F2AlgData) [DecidableEq A.R] (l : List A.R) : NormPoly A.R A.zero :=
  ⟨trimZero A.zero l, by
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [trimZero]
      cases h : trimZero A.zero as with
      | nil =>
        by_cases ha : a = A.zero
        · simp [ha, trimZero]
        · simp [ha, trimZero]
      | cons b bs =>
        rw [h] at ih
        dsimp only
        rw [trimZero, ih]⟩

/-- Adjoin a polynomial variable T to A with coaction d_i(T) = delta i (i >= 1). -/
def adjoinVarData (A : F2AlgData) [DecidableEq A.R] (δ : Nat → A.R) : F2AlgData where
  R := NormPoly A.R A.zero
  zero := mkNormPoly A []
  add p q := mkNormPoly A (listAdd A p.val q.val)
  one := mkNormPoly A [A.one]
  mul p q := mkNormPoly A (listMul A p.val q.val)
  d j p := mkNormPoly A (listCoact A δ j p.val)

/-- Trivial F_2[x]-comodule algebra F_2 = Bool (d_0 = id, d_j = 0 for j >= 1). -/
def f2TrivialData : F2AlgData where
  R := Bool
  zero := false
  add := xor
  one := true
  mul := and
  d j b := if j = 0 then b else false

/-- Iterative construction of F_2[c_1, ..., c_k] with the U(n) Chern-class coaction
    d_t(c_k) = C(n - k + t, t) c_{k - t} (mod 2), bundling DecidableEq and c_j. -/
def chernAlgStep (n : Nat) :
    (k : Nat) → (A : F2AlgData) × DecidableEq A.R × (Nat → A.R)
  | 0 => ⟨f2TrivialData, inferInstanceAs (DecidableEq Bool), fun j => if j = 0 then true else false⟩
  | k + 1 =>
    let prev := chernAlgStep n k
    let A := prev.1
    letI : DecidableEq A.R := prev.2.1
    let cPrev := prev.2.2
    let δ : Nat → A.R := fun t =>
      if t ≤ k + 1 then
        if chooseMod2 (n - (k + 1) + t) t then cPrev (k + 1 - t) else A.zero
      else A.zero
    let cCur : Nat → NormPoly A.R A.zero := fun j =>
      if j = k + 1 then mkNormPoly A [A.zero, A.one]
      else mkNormPoly A [cPrev j]
    ⟨adjoinVarData A δ, inferInstanceAs (DecidableEq (NormPoly A.R A.zero)), cCur⟩

/-- The concrete F_2[x]-comodule algebra H*(BU(n); F_2) = F_2[c_1, ..., c_n]. -/
def chernAlgData (n : Nat) : F2AlgData := (chernAlgStep n n).1

/-- The j-th Chern class c_j in H*(BU(n); F_2) (with c_0 = 1). -/
def chernClass (n j : Nat) : (chernAlgData n).R := (chernAlgStep n n).2.2 j

-- ============================================================================
-- Part 2: Subspace B = {a in R : d_j(a) = 0 for all j >= 2^r} and
--         Direct-Sum Decomposition R = direct_sum_{m >= 0} B * u^m
-- ============================================================================

/-- Toda's subspace B = {a in R : d_j(a) = 0 for all j >= q} where q = 2^r. -/
def InB (A : F2AlgData) (r : Nat) (a : A.R) : Prop :=
  ∀ j, j ≥ 2 ^ r → A.d j a = A.zero

/-- Existence of a finite expansion a = sum_{m < M} b_m * u^m with b_m in B. -/
def HasFinBExpansion (A : F2AlgData) (r : Nat) (u a : A.R) : Prop :=
  ∃ (M : Nat) (b : Fin M → A.R),
    (∀ m : Fin M, InB A r (b m)) ∧
    a = sumFinAlg A M (fun m => A.mul (b m) (powAlg A u m.val))

-- ============================================================================
-- Part 3: Toda's Cochain Complex (E_1, d) = (F_2[y_0, y_1, ...] tensor R, d),
--         Subcomplex (C tensor B, d), and Cohomology Isomorphism (*)
-- ============================================================================

/-- Boolean check that a list of Nat is sorted in non-decreasing order
    (canonical representation of monomials in F_2[y_0, y_1, ...]). -/
def isSortedBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSortedBool (b :: rest)

/-- Deduplicate a list of Nat (preserving first occurrences). -/
def dedupNat : List Nat → List Nat
  | [] => []
  | a :: rest =>
    let rest' := dedupNat rest
    if rest'.contains a then rest' else a :: rest'

/-- Erase the first occurrence of x from a list of Nat. -/
def eraseFirstNat (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => if a = x then rest else a :: eraseFirstNat x rest

/-- Sum a list of elements in A. -/
def sumListAlg (A : F2AlgData) : List Nat → (Nat → A.R) → A.R
  | [], _ => A.zero
  | a :: rest, f => A.add (f a) (sumListAlg A rest f)

/-- Elements of E_1 = F_2[y_0, y_1, ...] tensor R as maps from sorted monomials
    in y_0, y_1, ... to R. -/
abbrev E1 (A : F2AlgData) := List Nat → A.R

/-- Finite-support condition on E_1 (and vanishing off sorted monomials). -/
def HasFinSupp (A : F2AlgData) (f : E1 A) : Prop :=
  (∀ l : List Nat, isSortedBool l = false → f l = A.zero) ∧
  ∃ L : List (List Nat), ∀ l : List Nat, f l ≠ A.zero → l ∈ L

/-- Pointwise addition in E_1. -/
def addE1 (A : F2AlgData) (f g : E1 A) : E1 A :=
  fun l => A.add (f l) (g l)

/-- Toda's differential d = (mu tensor 1)(1 tensor theta tensor 1)(1 tensor phi)
    on E_1 = F_2[y_0, y_1, ...] tensor R, where y_i = z_{2^{i+1} + 1}. -/
def dE1 (A : F2AlgData) (f : E1 A) : E1 A :=
  fun l =>
    if isSortedBool l then
      sumListAlg A (dedupNat l) (fun i => A.d (2 ^ i) (f (eraseFirstNat i l)))
    else A.zero

/-- Membership in Toda's subcomplex C tensor B, where C = F_2[y_0, ..., y_{r-1}]
    and B = {a in R : d_j(a) = 0 for all j >= 2^r}. -/
def InCB (A : F2AlgData) (r : Nat) (f : E1 A) : Prop :=
  HasFinSupp A f ∧
  ∀ l : List Nat, f l ≠ A.zero → (∀ i ∈ l, i < r) ∧ InB A r (f l)

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete formalization of MO-397814 (Toda's Cohomology of classifying spaces,
    p. 96, Theorem 4.1: H*(E_1, d) = H*(C tensor B, d)):
    (1) Concrete Chern-class F_2[x]-comodule algebra H*(BU(n); F_2) = F_2[c_1, ..., c_n]:
        (1a) chernAlgData n satisfies all F_2[x]-comodule algebra axioms.
        (1b) For n = 2^r * m with m odd (q = 2^r the highest power of 2 dividing n),
             d_q(c_q) = 1 and d_j(c_q) = 0 for all j > q.
        (1c) Clarification of the OP's parenthetical remark: for n = 4 (q = 4),
             c_2 lies in B while d_4(c_2^4) != 0, so B is a subcomplex/subcomodule
             rather than a subalgebra in general.
    (2) Vector-space decomposition R = direct_sum_{m >= 0} B * u^m:
        For any F_2[x]-comodule algebra A and u in R with d_{2^r}(u) = 1 and
        d_j(u) = 0 for all j > 2^r, B is closed under addition and every d_i,
        and every a in R has a unique finite expansion sum_m b_m * u^m (b_m in B).
    (3) Toda's Cohomology Isomorphism (*) H*(E_1, d) = H*(C tensor B, d):
        Under the same hypotheses, dE1^2 = 0 on E_1, C tensor B is a dE1-subcomplex,
        and the inclusion C tensor B -> E_1 induces an isomorphism on cohomology
        (both surjectivity and injectivity on cohomology classes). -/
theorem main :
    ((∀ n : Nat, IsF2ComoduleAlg (chernAlgData n)) ∧
     (∀ (n r m : Nat), m % 2 = 1 → n = 2 ^ r * m →
        (chernAlgData n).d (2 ^ r) (chernClass n (2 ^ r)) = (chernAlgData n).one ∧
        ∀ j, j > 2 ^ r → (chernAlgData n).d j (chernClass n (2 ^ r)) = (chernAlgData n).zero) ∧
     (InB (chernAlgData 4) 2 (chernClass 4 2) ∧
      (chernAlgData 4).d 4 (powAlg (chernAlgData 4) (chernClass 4 2) 4) ≠ (chernAlgData 4).zero)) ∧
    (∀ (A : F2AlgData) (r : Nat) (u : A.R),
      IsF2ComoduleAlg A →
      A.d (2 ^ r) u = A.one →
      (∀ j, j > 2 ^ r → A.d j u = A.zero) →
      ((InB A r A.zero ∧
        (∀ a b : A.R, InB A r a → InB A r b → InB A r (A.add a b)) ∧
        (∀ i (a : A.R), InB A r a → InB A r (A.d i a))) ∧
       (∀ a : A.R, HasFinBExpansion A r u a) ∧
       (∀ (M : Nat) (b : Fin M → A.R),
          (∀ m : Fin M, InB A r (b m)) →
          sumFinAlg A M (fun m => A.mul (b m) (powAlg A u m.val)) = A.zero →
          ∀ m : Fin M, b m = A.zero))) ∧
    (∀ (A : F2AlgData) (r : Nat) (u : A.R),
      IsF2ComoduleAlg A →
      A.d (2 ^ r) u = A.one →
      (∀ j, j > 2 ^ r → A.d j u = A.zero) →
      ((∀ f : E1 A, HasFinSupp A f →
          HasFinSupp A (dE1 A f) ∧ dE1 A (dE1 A f) = (fun _ => A.zero)) ∧
       (∀ f : E1 A, InCB A r f → InCB A r (dE1 A f)) ∧
       (∀ z : E1 A, HasFinSupp A z → dE1 A z = (fun _ => A.zero) →
          ∃ z0 w : E1 A,
            InCB A r z0 ∧
            dE1 A z0 = (fun _ => A.zero) ∧
            HasFinSupp A w ∧
            z = addE1 A z0 (dE1 A w)) ∧
       (∀ z0 w : E1 A, InCB A r z0 → HasFinSupp A w → z0 = dE1 A w →
          ∃ w0 : E1 A, InCB A r w0 ∧ z0 = dE1 A w0))) := by
  sorry

end OMA.S_mo_397814
