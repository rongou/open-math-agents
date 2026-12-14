import Mathlib.Init

namespace OMA.S_mo_314172

-- ============================================================================
-- Part 1: Integer Matrix Algebra & Finite Cellular Automorphism Diagrams
--         (Functors B Z -> fCW and B(Z/2Z) -> fCW)
-- ============================================================================

/-- Finite integer sum sum_{i < n} f i. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Identity matrix of size n over Z. -/
def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication over Z. -/
def matMul {m n k : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin k → Int) :
    Fin m → Fin k → Int :=
  fun i j => sumFinInt n (fun l => A i l * B l j)

/-- Trace of an n x n integer matrix. -/
def matTrace (n : Nat) (A : Fin n → Fin n → Int) : Int :=
  sumFinInt n (fun i => A i i)

/-- Invertibility of an n x n integer matrix in GL_n(Z). -/
def IsInvertibleMat (n : Nat) (A : Fin n → Fin n → Int) : Prop :=
  ∃ B : Fin n → Fin n → Int, matMul A B = matId n ∧ matMul B A = matId n

/-- Block upper-triangular matrix [[A, U], [0, C]] of size (n + m) x (n + m). -/
def matBlockTri {n m : Nat}
    (A : Fin n → Fin n → Int)
    (U : Fin n → Fin m → Int)
    (C : Fin m → Fin m → Int) :
    Fin (n + m) → Fin (n + m) → Int :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else U ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩
    else
      if _hj : j.val < n then 0
      else C ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩

/-- Block diagonal matrix [[A, 0], [0, C]] of size (n + m) x (n + m). -/
def matBlockDiag {n m : Nat}
    (A : Fin n → Fin n → Int)
    (C : Fin m → Fin m → Int) :
    Fin (n + m) → Fin (n + m) → Int :=
  matBlockTri A (fun _ _ => 0) C

/-- A square integer matrix representing the cellular automorphism in one degree. -/
structure FinMat where
  rank : Nat
  mat : Fin rank → Fin rank → Int

/-- Direct sum of two square integer matrices. -/
def finMatAdd (M N : FinMat) : FinMat :=
  ⟨M.rank + N.rank, matBlockDiag M.mat N.mat⟩

/-- Two square integer matrices are GL(Z)-conjugate (isomorphic automorphisms). -/
def FinMatIso (M N : FinMat) : Prop :=
  ∃ (h : M.rank = N.rank) (P Q : Fin M.rank → Fin M.rank → Int),
    matMul P Q = matId M.rank ∧
    matMul Q P = matId M.rank ∧
    matMul P M.mat = matMul (fun i j => N.mat (h ▸ i) (h ▸ j)) P

/-- A short exact / cofiber extension 0 -> M -> E -> N -> 0 of cellular
    automorphisms: E is GL(Z)-conjugate to a block upper-triangular matrix
    [[M, U], [0, N]]. -/
def FinMatCofiber (M E N : FinMat) : Prop :=
  ∃ U : Fin M.rank → Fin N.rank → Int,
    FinMatIso E ⟨M.rank + N.rank, matBlockTri M.mat U N.mat⟩

/-- A finite graded cellular complex with an endomorphism in each degree. -/
abbrev AutoCW := List FinMat

/-- Predicate asserting that every degree matrix is in GL_n(Z), so the complex
    defines a diagram B Z -> fCW. -/
def IsAutoCW (X : AutoCW) : Prop :=
  ∀ M ∈ X, IsInvertibleMat M.rank M.mat

/-- Degreewise direct sum (disjoint union / wedge) of cellular complexes. -/
def autoCWAdd : AutoCW → AutoCW → AutoCW
  | [], Y => Y
  | X, [] => X
  | M :: Xs, N :: Ys => finMatAdd M N :: autoCWAdd Xs Ys

/-- Degreewise GL(Z)-isomorphism of cellular automorphism complexes. -/
def AutoCWIso : AutoCW → AutoCW → Prop
  | [], [] => True
  | M :: Xs, N :: Ys => FinMatIso M N ∧ AutoCWIso Xs Ys
  | _, _ => False

/-- Degreewise cofiber sequence A -> B -> C of cellular automorphism complexes. -/
def AutoCWCofiber : AutoCW → AutoCW → AutoCW → Prop
  | [], [], [] => True
  | M :: As, E :: Bs, N :: Cs => FinMatCofiber M E N ∧ AutoCWCofiber As Bs Cs
  | _, _, _ => False

-- ============================================================================
-- Part 2: Exact Grothendieck Group K_0(AutoCW) and Euler / Lefschetz Maps
-- ============================================================================

/-- Alternating sign (-1)^k as an integer. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Euler characteristic chi(X) = sum_k (-1)^k rank(X_k). -/
def eulerCharAux : Nat → AutoCW → Int
  | _, [] => 0
  | k, M :: rest => altSign k * Int.ofNat M.rank + eulerCharAux (k + 1) rest

def eulerChar (X : AutoCW) : Int :=
  eulerCharAux 0 X

/-- Lefschetz number L(X, a) = sum_k (-1)^k Tr(a_k). -/
def lefschetzAux : Nat → AutoCW → Int
  | _, [] => 0
  | k, M :: rest => altSign k * matTrace M.rank M.mat + lefschetzAux (k + 1) rest

def lefschetzNum (X : AutoCW) : Int :=
  lefschetzAux 0 X

/-- Defining relations of the Grothendieck group K_0(AutoCW):
    abelian group axioms plus isomorphism invariance, coproduct additivity,
    and cofiber sequence additivity [B] = [A] + [C]. -/
inductive K0Rel : List (Bool × AutoCW) → List (Bool × AutoCW) → Prop where
  | cancel_tf (X : AutoCW) : K0Rel [(true, X), (false, X)] []
  | cancel_ft (X : AutoCW) : K0Rel [(false, X), (true, X)] []
  | comm (a b : List (Bool × AutoCW)) : K0Rel (a ++ b) (b ++ a)
  | congr_left (c a b : List (Bool × AutoCW)) : K0Rel a b → K0Rel (c ++ a) (c ++ b)
  | congr_right (a b c : List (Bool × AutoCW)) : K0Rel a b → K0Rel (a ++ c) (b ++ c)
  | iso (X Y : AutoCW) : AutoCWIso X Y → K0Rel [(true, X)] [(true, Y)]
  | coprod (X Y : AutoCW) : K0Rel [(true, autoCWAdd X Y)] [(true, X), (true, Y)]
  | cofiber (A B C : AutoCW) : AutoCWCofiber A B C → K0Rel [(true, B)] [(true, A), (true, C)]

/-- The Grothendieck group K_0(AutoCW) = Quot K0Rel. -/
def K0AutoCW : Type := Quot K0Rel

/-- Class [X] in K_0(AutoCW). -/
def k0Class (X : AutoCW) : K0AutoCW :=
  Quot.mk K0Rel [(true, X)]

/-- Concrete 0-dimensional witnesses for B Z and B(Z/2Z):
    cwPt = (*, id), cwTwoId = (* u *, id), cwTwoSwap = (* u *, swap). -/
def cwPt : AutoCW :=
  [⟨1, matId 1⟩]

def cwTwoId : AutoCW :=
  [⟨2, matId 2⟩]

def swapMat2 : Fin 2 → Fin 2 → Int :=
  fun i j => if i = j then 0 else 1

def cwTwoSwap : AutoCW :=
  [⟨2, swapMat2⟩]

-- ============================================================================
-- Part 3: Positive Case — Finite Poset Diagrams (Upper-Triangular Incidence
--         Matrix & Exact Mobius Inversion over Z)
-- ============================================================================

/-- Upper-triangular incidence matrix evaluation on a finite poset (Fin n, le):
    maps a skyscraper-basis coefficient vector c : Fin n -> Int to the diagram
    evaluation vector (ev_j = sum_{i <= j} c_i). -/
def posetIncidenceEval (n : Nat) (le : Fin n → Fin n → Bool) (c : Fin n → Int) : Fin n → Int :=
  fun j => sumFinInt n (fun i => if le i j then c i else 0)

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete answer to MO-314172 (K-theory of finite diagram categories):
    (1) [Explicit B Z / B(Z/2Z) counterexample witnesses]: cwPt, cwTwoId, and
        cwTwoSwap are valid GL(Z)-automorphism diagrams (IsAutoCW), and
        swapMat2^2 = I_2 so cwTwoSwap also defines a B(Z/2Z)-diagram.
    (2) [Well-definedness and non-injectivity of evaluation ev = chi]:
        Both the evaluation map ev = chi : K0AutoCW -> Z and the Lefschetz
        number L : K0AutoCW -> Z descend to additive homomorphisms on the exact
        Grothendieck group K0AutoCW (invariant under isomorphisms, coproducts,
        and cofiber sequences), satisfying ev [cwTwoId] = ev [cwTwoSwap] = 2
        while L [cwTwoId] = 2 != 0 = L [cwTwoSwap]. Hence [cwTwoId] != [cwTwoSwap]
        and ev is NOT injective (so NOT an isomorphism).
    (3) [Rank >= 2 obstruction]: There is NO injective additive homomorphism
        K0AutoCW -> Z at all (for any group addition extending ++ on K0AutoCW),
        because (ev, L) sends [cwPt] -> (1, 1) and [cwTwoSwap] -> (2, 0),
        witnessing Z-linear independence.
    (4) [Positive case for finite posets]: For every finite poset (Fin n, le)
        ordered topologically (le i i = true and le i j = true -> i.val <= j.val),
        the poset incidence evaluation map posetIncidenceEval n le : (Fin n -> Int)
        -> (Fin n -> Int) is a bijection (both injective and surjective),
        reflecting the splitting K_0(fCW^P) ~= Z^n for finite posets. -/
theorem main :
    (IsAutoCW cwPt ∧ IsAutoCW cwTwoId ∧ IsAutoCW cwTwoSwap ∧
     matMul swapMat2 swapMat2 = matId 2) ∧
    (∃ (ev L : K0AutoCW → Int) (addK0 : K0AutoCW → K0AutoCW → K0AutoCW),
      (∀ x y, addK0 (Quot.mk K0Rel x) (Quot.mk K0Rel y) = Quot.mk K0Rel (x ++ y)) ∧
      (∀ X, ev (k0Class X) = eulerChar X) ∧
      (∀ X, L (k0Class X) = lefschetzNum X) ∧
      (∀ a b, ev (addK0 a b) = ev a + ev b) ∧
      (∀ a b, L (addK0 a b) = L a + L b) ∧
      ev (k0Class cwTwoId) = ev (k0Class cwTwoSwap) ∧
      k0Class cwTwoId ≠ k0Class cwTwoSwap ∧
      ¬ (∀ a b : K0AutoCW, ev a = ev b → a = b) ∧
      ¬ ∃ φ : K0AutoCW → Int,
          (∀ a b, φ (addK0 a b) = φ a + φ b) ∧
          (∀ a b, φ a = φ b → a = b)) ∧
    (∀ (n : Nat) (le : Fin n → Fin n → Bool),
      (∀ i : Fin n, le i i = true) →
      (∀ i j : Fin n, le i j = true → i.val ≤ j.val) →
      (∀ c1 c2 : Fin n → Int,
        posetIncidenceEval n le c1 = posetIncidenceEval n le c2 → c1 = c2) ∧
      (∀ v : Fin n → Int, ∃ c : Fin n → Int, posetIncidenceEval n le c = v)) := by
  sorry

end OMA.S_mo_314172
