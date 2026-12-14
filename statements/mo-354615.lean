import Mathlib.Logic.Equiv.Defs

/-!
# Admissible relations for the quiver of the preprojective algebra (mo-354615)

Let Q_n be the double quiver of Dynkin type A_n (n >= 1) with vertices 0..n-1,
forward arrows a_i : i -> i+1 and backward arrows a_i^* : i+1 -> i (0 <= i < n-1),
and preprojective element p = sum_i (a_i a_i^* + a_i^* a_i).

Over ANY associative unital ring R, we formalize representations of kQ_n (as
orthogonal vertex idempotents e_v together with arrow elements a_i, a_i^*)
and prove the exact finite/infinite-dimensional phase transition:

1. Preprojective algebra A_n = kQ_n / <p> (all n >= 1, all rings R):
   Every path of length >= n vanishes under p = 0 (J^n = 0), and the exact
   Cartan dimension sum equals n(n+1)(n+2)/6 (giving 10 at n=3, 20 at n=4).
2. Quartic quotient B_2 = kQ_2 / <p^2> (all rings R):
   Every path of length >= 4 vanishes under p^2 = 0 (J^4 = 0).
3. Quartic quotient B_3 = kQ_3 / <p^2> (all rings R):
   Pure associative ring identity: if x^3 = 0, y^3 = 0, and (x + y)^2 = 0,
   then every 6-fold product of x and y vanishes. Consequently, every path
   of length >= 13 in Q_3 vanishes under p^2 = 0 (J^13 = 0, so B_3 is
   finite-dimensional over every field).
4. Sharp phase transition for B_n = kQ_n / <p^2> (all n >= 4, all nontrivial
   rings R with 1 != 0):
   There exists an R-algebra S (a ring S with a unital ring homomorphism
   R -> S) and a realization of kQ_n in S satisfying p^2 = 0 in which the
   homogeneous loop (a_1 a_1^*)^k (of length 2k) is nonzero for EVERY k : Nat,
   proving J^N is never contained in <p^2> and B_n is infinite-dimensional
   for all n >= 4.
5. Non-degenerate positive and negative witnesses over Int contrasting A_3,
   B_3, and B_4.
-/

namespace OMA.S_mo_354615

/-- A general associative unital ring. -/
structure AssocRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A unital ring homomorphism R -> S (making S an R-algebra when image is central). -/
structure RingHom (R S : AssocRing) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Arrows of the double quiver Q_n of Dynkin type A_n:
    fwd i : i -> i+1 (for i < n-1), bwd i : i+1 -> i (for i < n-1). -/
inductive ArrowAn (n : Nat) where
  | fwd : (i : Nat) → (hi : i + 1 < n) → ArrowAn n
  | bwd : (i : Nat) → (hi : i + 1 < n) → ArrowAn n

def ArrowAn.src {n : Nat} : ArrowAn n → Fin n
  | .fwd i hi => ⟨i, Nat.lt_of_succ_lt hi⟩
  | .bwd i hi => ⟨i + 1, hi⟩

def ArrowAn.tgt {n : Nat} : ArrowAn n → Fin n
  | .fwd i hi => ⟨i + 1, hi⟩
  | .bwd i hi => ⟨i, Nat.lt_of_succ_lt hi⟩

/-- Composable paths in the double quiver Q_n from u to v. -/
def IsValidPath {n : Nat} : Fin n → Fin n → List (ArrowAn n) → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => a.src = u ∧ IsValidPath a.tgt v rest

/-- An algebra realization (homomorphism kQ_n -> R) of the path algebra of Q_n
    into an associative unital ring R, given by orthogonal vertex idempotents
    and arrow images compatible with source and target idempotents. -/
structure QuiverAlgHom (n : Nat) (R : AssocRing) where
  idem : Fin n → R.carrier
  fwdVal : (i : Nat) → (i + 1 < n) → R.carrier
  bwdVal : (i : Nat) → (i + 1 < n) → R.carrier
  idem_mul : ∀ u v : Fin n, R.mul (idem u) (idem v) = if u = v then idem u else R.zero
  fwd_src : ∀ (i : Nat) (hi : i + 1 < n),
    R.mul (idem ⟨i, Nat.lt_of_succ_lt hi⟩) (fwdVal i hi) = fwdVal i hi
  fwd_tgt : ∀ (i : Nat) (hi : i + 1 < n),
    R.mul (fwdVal i hi) (idem ⟨i + 1, hi⟩) = fwdVal i hi
  bwd_src : ∀ (i : Nat) (hi : i + 1 < n),
    R.mul (idem ⟨i + 1, hi⟩) (bwdVal i hi) = bwdVal i hi
  bwd_tgt : ∀ (i : Nat) (hi : i + 1 < n),
    R.mul (bwdVal i hi) (idem ⟨i, Nat.lt_of_succ_lt hi⟩) = bwdVal i hi

/-- Evaluate a single arrow in R. -/
def evalArrow {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) : ArrowAn n → R.carrier
  | .fwd i hi => φ.fwdVal i hi
  | .bwd i hi => φ.bwdVal i hi

/-- Evaluate a path starting at vertex u in R (empty path evaluates to idem u). -/
def evalPath {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) (u : Fin n) :
    List (ArrowAn n) → R.carrier
  | [] => φ.idem u
  | a :: rest => R.mul (evalArrow φ a) (evalPath φ a.tgt rest)

/-- The preprojective element p_v = e_v p e_v at vertex v in R:
    p_v = (a_v a_v^* if v+1 < n else 0) + (a_{v-1}^* a_{v-1} if 0 < v else 0). -/
def preprojElem {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) (v : Fin n) : R.carrier :=
  let rightTerm :=
    if h : v.val + 1 < n then R.mul (φ.fwdVal v.val h) (φ.bwdVal v.val h) else R.zero
  let leftTerm :=
    if h : 0 < v.val then
      have hlt : v.val - 1 + 1 < n := by have := v.isLt; omega
      R.mul (φ.bwdVal (v.val - 1) hlt) (φ.fwdVal (v.val - 1) hlt)
    else R.zero
  R.add rightTerm leftTerm

/-- φ factors through the preprojective algebra A_n = kQ_n / <p>. -/
def SatisfiesP1 {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) : Prop :=
  ∀ v : Fin n, preprojElem φ v = R.zero

/-- φ factors through the quartic quotient B_n = kQ_n / <p^2>. -/
def SatisfiesP2 {n : Nat} {R : AssocRing} (φ : QuiverAlgHom n R) : Prop :=
  ∀ v : Fin n, R.mul (preprojElem φ v) (preprojElem φ v) = R.zero

/-- Product of a word over two ring elements x, y (false -> x, true -> y). -/
def evalWord2 (R : AssocRing) (x y : R.carrier) : List Bool → R.carrier
  | [] => R.one
  | false :: rest => R.mul x (evalWord2 R x y rest)
  | true :: rest => R.mul y (evalWord2 R x y rest)

/-- The k-fold loop (a_1 a_1^*)^k at vertex 1 in Q_n (for n >= 4). -/
def loopAtOne (n : Nat) (hn : 4 ≤ n) : Nat → List (ArrowAn n)
  | 0 => []
  | k + 1 =>
    ArrowAn.fwd 1 (by omega) :: ArrowAn.bwd 1 (by omega) :: loopAtOne n hn k

/-- Cartan entry min(i+1, j+1, n-i, n-j) of the preprojective algebra A_n. -/
def cartanEntry (n i j : Nat) : Nat :=
  min (min (i + 1) (j + 1)) (min (n - i) (n - j))

/-- Sum over j < m of cartanEntry n i j. -/
def cartanRowSum (n i : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cartanRowSum n i m + cartanEntry n i m

/-- Total Cartan dimension sum of A_n = sum_{i < n} sum_{j < n} min(i+1, j+1, n-i, n-j). -/
def cartanSumAux (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cartanSumAux n m + cartanRowSum n m n

def cartanSum (n : Nat) : Nat := cartanSumAux n n

/-- Main theorem for mo-354615: Preprojective algebras A_n = kQ_n/<p> and
    quartic quotients B_n = kQ_n/<p^2> of Dynkin type A_n. -/
theorem main :
    -- Part 1: Preprojective algebra A_n = kQ_n/<p> (all n >= 1, all rings R):
    -- J^n = 0 and exact Cartan dimension sum 6 * cartanSum n = n(n+1)(n+2)
    ((∀ (n : Nat) (_hn : 1 ≤ n) (R : AssocRing) (φ : QuiverAlgHom n R),
        SatisfiesP1 φ →
        ∀ (u v : Fin n) (w : List (ArrowAn n)),
          IsValidPath u v w → n ≤ w.length → evalPath φ u w = R.zero) ∧
      (∀ n : Nat, 6 * cartanSum n = n * (n + 1) * (n + 2))) ∧
    -- Part 2: Quartic quotient B_2 = kQ_2/<p^2> (all rings R): J^4 = 0
    (∀ (R : AssocRing) (φ : QuiverAlgHom 2 R),
      SatisfiesP2 φ →
      ∀ (u v : Fin 2) (w : List (ArrowAn 2)),
        IsValidPath u v w → 4 ≤ w.length → evalPath φ u w = R.zero) ∧
    -- Part 3: Quartic quotient B_3 = kQ_3/<p^2> (all rings R):
    -- Pure ring nilpotency identity (deg 6 = 0) and J^13 = 0 on Q_3
    ((∀ (R : AssocRing) (x y : R.carrier),
        R.mul (R.mul x x) x = R.zero →
        R.mul (R.mul y y) y = R.zero →
        R.mul (R.add x y) (R.add x y) = R.zero →
        ∀ w : List Bool, w.length = 6 → evalWord2 R x y w = R.zero) ∧
      (∀ (R : AssocRing) (φ : QuiverAlgHom 3 R),
        SatisfiesP2 φ →
        ∀ (u v : Fin 3) (w : List (ArrowAn 3)),
          IsValidPath u v w → 13 ≤ w.length → evalPath φ u w = R.zero)) ∧
    -- Part 4: Sharp phase transition — B_n = kQ_n/<p^2> is infinite-dimensional
    -- for ALL n >= 4 over EVERY nontrivial ring R (1 != 0)
    (∀ (n : Nat) (hn : 4 ≤ n) (R : AssocRing),
      R.one ≠ R.zero →
      ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom n S),
        SatisfiesP2 φ ∧
        ∀ k : Nat,
          IsValidPath ⟨1, by omega⟩ ⟨1, by omega⟩ (loopAtOne n hn k) ∧
          (loopAtOne n hn k).length = 2 * k ∧
          evalPath φ ⟨1, by omega⟩ (loopAtOne n hn k) ≠ S.zero) ∧
    -- Part 5: Non-degenerate positive and negative witnesses contrasting A_3, B_3, and B_4
    (cartanSum 3 = 10 ∧
      cartanSum 4 = 20 ∧
      (∀ R : AssocRing, R.one ≠ R.zero →
        ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom 3 S),
          SatisfiesP1 φ ∧
          evalPath φ ⟨0, by decide⟩ [ArrowAn.fwd 0 (by decide), ArrowAn.fwd 1 (by decide)] ≠ S.zero) ∧
      (∀ R : AssocRing, R.one ≠ R.zero →
        ∃ (S : AssocRing) (_ι : RingHom R S) (φ : QuiverAlgHom 3 S),
          SatisfiesP2 φ ∧
          preprojElem φ ⟨1, by decide⟩ ≠ S.zero)) := by
  sorry

end OMA.S_mo_354615
