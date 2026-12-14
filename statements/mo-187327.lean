import Mathlib.Logic.Equiv.Defs

/-!
# Cofree Lie Coalgebra (MathOverflow 187327)

Formalization of the cofree conilpotent Z-graded Lie coalgebra Lie^c(A) on a Z-graded
vector space A over a characteristic-zero commutative ring (Q-algebra) R:

1. Underlying graded space: Lie^c(A)_n = A^{\otimes n} / I_{sh, n}, where I_{sh, n} is
   the R-submodule spanned by all nontrivial graded shuffle products sh_{p,q}(u, v) for
   p + q = n with p, q >= 1 (with Koszul signs for Z-grading).
2. Lie coproduct (Question 1): The graded anti-symmetrized deconcatenation
   delta(w) = Delta(w) - tau_gr(Delta(w)) preserves the shuffle ideal and descends to a
   unique graded Lie cobracket barDelta on Lie^c(A) satisfying graded anti-symmetry and
   the graded co-Jacobi identity, with explicit degree 1, 2, 3 formulas.
3. Dynkin-Hopf convolution engine: On the shuffle Hopf algebra T^c(A), the graded
   antipode S satisfies S * id = 0 on nonempty words, the graded Dynkin operator D_n
   equals the Hopf convolution S * E, annihilates the shuffle ideal I_{sh, n}, and
   satisfies q_n(D_n(v)) = n * q_n(v), yielding a canonical isomorphism between
   Lie^c(A)_n and the Dynkin eigenspace { v // D_n(v) = n * v } inside A^{\otimes n}.
4. Cofree universal property (Question 2): For every conilpotent Z-graded Lie coalgebra C
   and graded linear map f : C -> A, the explicit map
   F_n(x) = (1 / n) * q_n(f^{\otimes n}(delta_C^{[n-1]}(x)))
   is the unique Lie coalgebra morphism C -> Lie^c(A) lifting f, establishing the
   canonical cofreeness equivalence LieCoalgHom(C, Lie^c(A)) ~= GradedLinHom(C, A).
5. Non-degenerate positive and contrast witnesses over Q:
   - Ungraded 2-generator space A_2 = span(x, y): [x (x) y] != 0, [x (x) x] = 0,
     linear independence of [x (x) x (x) y] and [y (x) y (x) x] in degree 3, and
     nonzero cobracket barDelta_{1,2}([x (x) x (x) y]) != 0.
   - Odd Z-graded 1-generator space A_odd = span(z) (|z| = 1): [z (x) z] != 0 in
     Lie^c(A_odd)_2, separating odd Koszul signs from degree 0.
   - 4-dimensional non-abelian 3-step conilpotent filiform Lie coalgebra C_fil:
     explicit nonzero cofree extension F in weights 2 and 3.
   - Contrast A: raw deconcatenation Delta is neither anti-symmetric nor well-defined on
     the shuffle quotient Lie^c(A).
   - Contrast B: omitting the 1/n Dynkin factor violates the Lie coalgebra morphism law
     on C_fil in weight 2.
-/

namespace OMA.S_mo_187327

universe u v w

/-! ## 1. Characteristic-Zero Commutative Rings (Q-Algebras) and Free Linear Combinations -/

structure QAlg where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  invNat : (n : Nat) → n ≠ 0 → Carrier
  mul_invNat : ∀ (n : Nat) (hn : n ≠ 0),
    mul (Nat.rec zero (fun _ acc => add acc one) n) (invNat n hn) = one

def QAlg.ofNat (R : QAlg.{u}) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (QAlg.ofNat R n) R.one

def QAlg.ofInt (R : QAlg.{u}) : Int → R.Carrier
  | Int.ofNat n => R.ofNat n
  | Int.negSucc n => R.neg (R.ofNat (n + 1))

/-- Formal finite R-linear combinations of basis elements X. -/
abbrev Lin (R : QAlg.{u}) (X : Type v) : Type (max u v) := List (R.Carrier × X)

def Lin.zero {R : QAlg.{u}} {X : Type v} : Lin R X := []

def Lin.single {R : QAlg.{u}} {X : Type v} (x : X) : Lin R X := [(R.one, x)]

def Lin.add {R : QAlg.{u}} {X : Type v} (v w : Lin R X) : Lin R X := v ++ w

def Lin.smul {R : QAlg.{u}} {X : Type v} (s : R.Carrier) (v : Lin R X) : Lin R X :=
  v.map (fun p => (R.mul s p.1, p.2))

def Lin.neg {R : QAlg.{u}} {X : Type v} (v : Lin R X) : Lin R X :=
  Lin.smul (R.neg R.one) v

def Lin.sub {R : QAlg.{u}} {X : Type v} (v w : Lin R X) : Lin R X :=
  Lin.add v (Lin.neg w)

def Lin.lift {R : QAlg.{u}} {X : Type v} {Y : Type w}
    (f : X → Lin R Y) (v : Lin R X) : Lin R Y :=
  v.flatMap (fun p => Lin.smul p.1 (f p.2))

def Lin.lift₂ {R : QAlg.{u}} {X : Type v} {Y : Type w} {Z : Type w}
    (f : X → Y → Lin R Z) (v : Lin R X) (w : Lin R Y) : Lin R Z :=
  Lin.lift (fun x => Lin.lift (fun y => f x y) w) v

def Lin.tprod {R : QAlg.{u}} {X : Type v} {Y : Type w}
    (v : Lin R X) (w : Lin R Y) : Lin R (X × Y) :=
  Lin.lift (fun x => Lin.lift (fun y => Lin.single (x, y)) w) v

def Lin.coeff {R : QAlg.{u}} {X : Type v} [DecidableEq X] :
    Lin R X → X → R.Carrier
  | [], _ => R.zero
  | (r, y) :: rest, x =>
    if y = x then R.add r (Lin.coeff rest x) else Lin.coeff rest x

/-- Semantic equality in the free R-module on X: equal coefficient at every basis element. -/
def LinEq {R : QAlg.{u}} {X : Type v} [DecidableEq X] (v w : Lin R X) : Prop :=
  ∀ x : X, Lin.coeff v x = Lin.coeff w x

/-- Free R-module FreeMod R X = Lin R X / LinEq. -/
def FreeMod (R : QAlg.{u}) (X : Type v) [DecidableEq X] : Type (max u v) :=
  Quot (LinEq (R := R) (X := X))

def mkFree {R : QAlg.{u}} {X : Type v} [DecidableEq X] (v : Lin R X) : FreeMod R X :=
  Quot.mk _ v

/-! ## 2. Z-Graded Spaces, Koszul Signs, Words, and Graded Shuffle Product -/

structure GradedBasis where
  Idx : Type v
  decEq : DecidableEq Idx
  deg : Idx → Int

instance (A : GradedBasis.{v}) : DecidableEq A.Idx := A.decEq

def koszulSign (a b : Int) : Int :=
  if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then -1 else 1

def wordDeg (A : GradedBasis.{v}) : List A.Idx → Int
  | [] => 0
  | x :: xs => A.deg x + wordDeg A xs

abbrev Word (A : GradedBasis.{v}) (n : Nat) := { l : List A.Idx // l.length = n }

/-- Recursive graded shuffle product on lists of homogeneous basis elements:
    (a :: us) sh (b :: vs) = a :: (us sh (b :: vs))
      + (-1)^{|b| * |a :: us|} * (b :: ((a :: us) sh vs)).
    Equivalently, the Koszul-signed sum over all (p, q)-shuffle permutations. -/
def shList (R : QAlg.{u}) (A : GradedBasis.{v}) :
    List A.Idx → List A.Idx → Lin R (List A.Idx)
  | [], v => Lin.single v
  | u, [] => Lin.single u
  | a :: us, b :: vs =>
    Lin.add
      (Lin.lift (fun w => Lin.single (a :: w)) (shList R A us (b :: vs)))
      (Lin.smul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
        (Lin.lift (fun w => Lin.single (b :: w)) (shList R A (a :: us) vs)))

/-- Length-indexed graded shuffle product sh_{p, q} : A^{\otimes p} x A^{\otimes q} -> A^{\otimes (p+q)}. -/
def shWord (R : QAlg.{u}) (A : GradedBasis.{v}) {p q : Nat}
    (u : Word A p) (v : Word A q) : Lin R (Word A (p + q)) :=
  Lin.lift (fun l =>
    if h : l.length = p + q then Lin.single ⟨l, h⟩ else Lin.zero)
    (shList R A u.1 v.1)

/-- The shuffle ideal I_{sh, n} subset A^{\otimes n}: the R-submodule (closed under LinEq)
    spanned by all nontrivial graded shuffle products sh_{p, q}(u, v) with p, q >= 1, p + q = n. -/
inductive InShuffleIdeal (R : QAlg.{u}) (A : GradedBasis.{v}) (n : Nat) :
    Lin R (Word A n) → Prop where
  | of_linEq {x y} : LinEq x y → InShuffleIdeal R A n x → InShuffleIdeal R A n y
  | zero : InShuffleIdeal R A n Lin.zero
  | add {x y} : InShuffleIdeal R A n x → InShuffleIdeal R A n y →
      InShuffleIdeal R A n (Lin.add x y)
  | smul (r : R.Carrier) {x} : InShuffleIdeal R A n x →
      InShuffleIdeal R A n (Lin.smul r x)
  | gen_sh (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = n)
      (u : Word A p) (v : Word A q) :
      InShuffleIdeal R A n (hpq ▸ shWord R A u v)

/-- Degree-n component of the cofree Lie coalgebra:
    Lie^c(A)_n = A^{\otimes n} / I_{sh, n}. -/
def LieCoalgDeg (R : QAlg.{u}) (A : GradedBasis.{v}) (n : Nat) : Type (max u v) :=
  Quot (fun x y : Lin R (Word A n) => InShuffleIdeal R A n (Lin.sub x y))

def qLie {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    (v : Lin R (Word A n)) : LieCoalgDeg R A n :=
  Quot.mk _ v

def LieCoalgDeg.zero {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat} : LieCoalgDeg R A n :=
  qLie Lin.zero

/-- Tensor product of two shuffle ideals: I_{sh, p} (x) A^{\otimes q} + A^{\otimes p} (x) I_{sh, q}. -/
inductive InShuffleIdeal2 (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat) :
    Lin R (Word A p × Word A q) → Prop where
  | of_linEq {x y} : LinEq x y → InShuffleIdeal2 R A p q x → InShuffleIdeal2 R A p q y
  | zero : InShuffleIdeal2 R A p q Lin.zero
  | add {x y} : InShuffleIdeal2 R A p q x → InShuffleIdeal2 R A p q y →
      InShuffleIdeal2 R A p q (Lin.add x y)
  | smul (r : R.Carrier) {x} : InShuffleIdeal2 R A p q x →
      InShuffleIdeal2 R A p q (Lin.smul r x)
  | left_sh {u : Lin R (Word A p)} (hu : InShuffleIdeal R A p u) (v : Word A q) :
      InShuffleIdeal2 R A p q (Lin.tprod u (Lin.single v))
  | right_sh (u : Word A p) {v : Lin R (Word A q)} (hv : InShuffleIdeal R A q v) :
      InShuffleIdeal2 R A p q (Lin.tprod (Lin.single u) v)

/-- Tensor product Lie^c(A)_p (x) Lie^c(A)_q. -/
def LieCoalgDeg2 (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat) : Type (max u v) :=
  Quot (fun x y : Lin R (Word A p × Word A q) => InShuffleIdeal2 R A p q (Lin.sub x y))

def qLie2 {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (v : Lin R (Word A p × Word A q)) : LieCoalgDeg2 R A p q :=
  Quot.mk _ v

def LieCoalgDeg2.zero {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat} :
    LieCoalgDeg2 R A p q :=
  qLie2 Lin.zero

/-- Triple tensor product ideal for the co-Jacobi identity. -/
inductive InShuffleIdeal3 (R : QAlg.{u}) (A : GradedBasis.{v}) (p q r : Nat) :
    Lin R (Word A p × Word A q × Word A r) → Prop where
  | of_linEq {x y} : LinEq x y → InShuffleIdeal3 R A p q r x → InShuffleIdeal3 R A p q r y
  | zero : InShuffleIdeal3 R A p q r Lin.zero
  | add {x y} : InShuffleIdeal3 R A p q r x → InShuffleIdeal3 R A p q r y →
      InShuffleIdeal3 R A p q r (Lin.add x y)
  | smul (s : R.Carrier) {x} : InShuffleIdeal3 R A p q r x →
      InShuffleIdeal3 R A p q r (Lin.smul s x)
  | slot1 {u : Lin R (Word A p)} (hu : InShuffleIdeal R A p u) (v : Word A q) (w : Word A r) :
      InShuffleIdeal3 R A p q r (Lin.tprod u (Lin.single (v, w)))
  | slot2 (u : Word A p) {v : Lin R (Word A q)} (hv : InShuffleIdeal R A q v) (w : Word A r) :
      InShuffleIdeal3 R A p q r (Lin.lift (fun b => Lin.single (u, (b, w))) v)
  | slot3 (u : Word A p) (v : Word A q) {w : Lin R (Word A r)} (hw : InShuffleIdeal R A r w) :
      InShuffleIdeal3 R A p q r (Lin.lift (fun c => Lin.single (u, (v, c))) w)

def LieCoalgDeg3 (R : QAlg.{u}) (A : GradedBasis.{v}) (p q r : Nat) : Type (max u v) :=
  Quot (fun x y : Lin R (Word A p × Word A q × Word A r) =>
    InShuffleIdeal3 R A p q r (Lin.sub x y))

def qLie3 {R : QAlg.{u}} {A : GradedBasis.{v}} {p q r : Nat}
    (v : Lin R (Word A p × Word A q × Word A r)) : LieCoalgDeg3 R A p q r :=
  Quot.mk _ v

def LieCoalgDeg3.zero {R : QAlg.{u}} {A : GradedBasis.{v}} {p q r : Nat} :
    LieCoalgDeg3 R A p q r :=
  qLie3 Lin.zero

/-! ## 3. Deconcatenation, Lie Cobracket, Antipode, and Dynkin Operator -/

def splitWord {A : GradedBasis.{v}} (p q : Nat) (w : Word A (p + q)) :
    Word A p × Word A q :=
  (⟨w.1.take p, by rw [List.length_take, w.2]; omega⟩,
   ⟨w.1.drop p, by rw [List.length_drop, w.2]; omega⟩)

def twistWord (R : QAlg.{u}) (A : GradedBasis.{v}) {p q : Nat}
    (pair : Word A p × Word A q) : Lin R (Word A q × Word A p) :=
  Lin.smul (R.ofInt (koszulSign (wordDeg A pair.1.1) (wordDeg A pair.2.1)))
    (Lin.single (pair.2, pair.1))

def twistLin (R : QAlg.{u}) (A : GradedBasis.{v}) {p q : Nat} :
    Lin R (Word A p × Word A q) → Lin R (Word A q × Word A p) :=
  Lin.lift (twistWord R A)

def cycleWord (R : QAlg.{u}) (A : GradedBasis.{v}) {p q r : Nat}
    (t : Word A p × Word A q × Word A r) : Lin R (Word A q × Word A r × Word A p) :=
  Lin.smul (R.ofInt (koszulSign (wordDeg A t.1.1) (wordDeg A t.2.1.1 + wordDeg A t.2.2.1)))
    (Lin.single (t.2.1, (t.2.2, t.1)))

def cycleLin (R : QAlg.{u}) (A : GradedBasis.{v}) {p q r : Nat} :
    Lin R (Word A p × Word A q × Word A r) → Lin R (Word A q × Word A r × Word A p) :=
  Lin.lift (cycleWord R A)

def deconcatWord (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat)
    (w : Word A (p + q)) : Lin R (Word A p × Word A q) :=
  Lin.single (splitWord p q w)

def deconcatLin (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat) :
    Lin R (Word A (p + q)) → Lin R (Word A p × Word A q) :=
  Lin.lift (deconcatWord R A p q)

/-- Graded anti-symmetrized deconcatenation (the Lie cobracket on T^c(A)):
    delta_{p, q}(w) = Delta_{p, q}(w) - tau_gr(Delta_{q, p}(w)). -/
def lieCobracketWord (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat)
    (w : Word A (p + q)) : Lin R (Word A p × Word A q) :=
  Lin.sub (deconcatWord R A p q w)
    (twistLin R A (deconcatWord R A q p (Nat.add_comm p q ▸ w)))

def lieCobracketLin (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat) :
    Lin R (Word A (p + q)) → Lin R (Word A p × Word A q) :=
  Lin.lift (lieCobracketWord R A p q)

/-- Graded shuffle antipode S(a_1 ... a_p) = (-1)^p * (prod_{i<j} sgn(|a_i|, |a_j|)) * a_p ... a_1. -/
def antipodeList (R : QAlg.{u}) (A : GradedBasis.{v}) :
    List A.Idx → Lin R (List A.Idx)
  | [] => Lin.single []
  | a :: us =>
    Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A us))))
      (Lin.lift (fun w => Lin.single (w ++ [a])) (antipodeList R A us))

/-- Hopf convolution (S * id)(w) = sum_{p=0}^n S(w_{<=p}) sh w_{>p}. -/
def antipodeConvId (R : QAlg.{u}) (A : GradedBasis.{v}) (w : List A.Idx) :
    Lin R (List A.Idx) :=
  let rec go (k : Nat) : Lin R (List A.Idx) :=
    match k with
    | 0 => Lin.lift (fun u => shList R A u w) (antipodeList R A [])
    | m + 1 =>
      Lin.add (go m)
        (Lin.lift (fun u => shList R A u (w.drop (m + 1))) (antipodeList R A (w.take (m + 1))))
  go w.length

/-- Hopf convolution (S * E)(w) = sum_{p=0}^{n-1} (n - p) * (S(w_{<=p}) sh w_{>p}). -/
def antipodeConvEuler (R : QAlg.{u}) (A : GradedBasis.{v}) (w : List A.Idx) :
    Lin R (List A.Idx) :=
  let n := w.length
  let rec go (k : Nat) : Lin R (List A.Idx) :=
    match k with
    | 0 => Lin.smul (R.ofNat n)
        (Lin.lift (fun u => shList R A u w) (antipodeList R A []))
    | m + 1 =>
      Lin.add (go m)
        (Lin.smul (R.ofNat (n - (m + 1)))
          (Lin.lift (fun u => shList R A u (w.drop (m + 1))) (antipodeList R A (w.take (m + 1)))))
  go n

/-- Graded Dynkin operator D_n = pi_1^{\otimes n} o delta^{[n-1]} on nonempty words. -/
def dynkinList (R : QAlg.{u}) (A : GradedBasis.{v}) :
    List A.Idx → Lin R (List A.Idx)
  | [] => Lin.zero
  | [a] => Lin.single [a]
  | a :: b :: rest =>
    let tail := b :: rest
    let init := (a :: tail).dropLast
    let last := tail.getLast (by simp)
    Lin.sub
      (Lin.lift (fun u => Lin.single (u ++ [last])) (dynkinList R A init))
      (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A tail)))
        (Lin.lift (fun u => Lin.single (u ++ [a])) (dynkinList R A tail)))
termination_by l => l.length
decreasing_by
  · simp
  · simp

def dynkinWord (R : QAlg.{u}) (A : GradedBasis.{v}) {n : Nat}
    (w : Word A n) : Lin R (Word A n) :=
  Lin.lift (fun l => if h : l.length = n then Lin.single ⟨l, h⟩ else Lin.zero)
    (dynkinList R A w.1)

def dynkinLin (R : QAlg.{u}) (A : GradedBasis.{v}) (n : Nat) :
    Lin R (Word A n) → Lin R (Word A n) :=
  Lin.lift (dynkinWord R A)

/-! ## 4. Conilpotent Z-Graded Lie Coalgebras and Cofree Extensions -/

def iterDeltaRaw (R : QAlg.{u}) (B : GradedBasis.{v})
    (cobr : B.Idx → Lin R (B.Idx × B.Idx)) : Nat → B.Idx → Lin R (List B.Idx)
  | 0, y => Lin.single [y]
  | m + 1, y => Lin.lift (fun p => Lin.lift (fun w => Lin.single (w ++ [p.2]))
      (iterDeltaRaw R B cobr m p.1)) (cobr y)

/-- A conilpotent Z-graded Lie coalgebra over R with homogeneous basis Idx. -/
structure GradedLieCoalg (R : QAlg.{u}) where
  basis : GradedBasis.{v}
  cobracket : basis.Idx → Lin R (basis.Idx × basis.Idx)
  deg_preserving : ∀ x a b, Lin.coeff (cobracket x) (a, b) ≠ R.zero →
    basis.deg a + basis.deg b = basis.deg x
  antisym : ∀ x,
    LinEq
      (Lin.lift (fun p => Lin.smul (R.ofInt (koszulSign (basis.deg p.1) (basis.deg p.2)))
        (Lin.single (p.2, p.1))) (cobracket x))
      (Lin.neg (cobracket x))
  cojacobi : ∀ x,
    let d2 := Lin.lift (fun p => Lin.lift (fun q => Lin.single (q.1, (q.2, p.2)))
      (cobracket p.1)) (cobracket x)
    let cyc := Lin.lift (fun t : basis.Idx × basis.Idx × basis.Idx =>
      Lin.smul (R.ofInt (koszulSign (basis.deg t.1) (basis.deg t.2.1 + basis.deg t.2.2)))
        (Lin.single (t.2.1, (t.2.2, t.1))))
    LinEq (Lin.add d2 (Lin.add (cyc d2) (cyc (cyc d2)))) Lin.zero
  conilpotent : ∀ x, ∃ N : Nat, ∀ n ≥ N,
    LinEq (iterDeltaRaw R basis cobracket n x) Lin.zero

/-- Left-nested iterated cobracket delta_C^{[k]} : C -> C^{\otimes (k+1)}. -/
def iterDelta {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    (k : Nat) → C.basis.Idx → Lin R (Word C.basis (k + 1))
  | 0, x => Lin.single ⟨[x], rfl⟩
  | k + 1, x =>
    Lin.lift (fun p =>
      Lin.lift (fun w => Lin.single ⟨w.1 ++ [p.2], by simp [w.2]⟩)
        (iterDelta C k p.1))
      (C.cobracket x)

/-- Graded linear maps C -> A (represented as degree-preserving maps on the basis,
    identified up to semantic equality LinEq in FreeMod R A.Idx). -/
structure GradedLinHom (R : QAlg.{u}) (C : GradedLieCoalg.{u, v} R) (A : GradedBasis.{w}) where
  map : C.basis.Idx → FreeMod R A.Idx
  deg_preserving : ∀ x, ∃ v : Lin R A.Idx, map x = mkFree v ∧
    ∀ a, Lin.coeff v a ≠ R.zero → A.deg a = C.basis.deg x

/-- Tensor power f^{\otimes n} : C^{\otimes n} -> A^{\otimes n} of a basis-level map f_raw. -/
def mapWordTensor {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R} {A : GradedBasis.{w}}
    (fRaw : C.basis.Idx → Lin R A.Idx) : (n : Nat) → Word C.basis n → Lin R (Word A n)
  | 0, _ => Lin.single ⟨[], rfl⟩
  | n + 1, ⟨x :: xs, hx⟩ =>
    Lin.lift (fun a => Lin.lift (fun w => Lin.single ⟨a :: w.1, by simp [w.2]⟩)
      (mapWordTensor fRaw n ⟨xs, Nat.succ.inj hx⟩)) (fRaw x)

/-- Explicit cofree extension formula in weight n >= 1 for a representative fRaw of f:
    F_n(x) = (1 / n) * q_n(f^{\otimes n}(delta_C^{[n-1]}(x))). -/
def cofreeExtRaw {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R} {A : GradedBasis.{w}}
    (fRaw : C.basis.Idx → Lin R A.Idx) (n : Nat) (hn : 1 ≤ n) (x : C.basis.Idx) :
    Lin R (Word A n) :=
  match n, hn with
  | m + 1, _ =>
    Lin.smul (R.invNat (m + 1) (Nat.succ_ne_zero m))
      (Lin.lift (mapWordTensor fRaw (m + 1)) (iterDelta C m x))

/-- Morphisms of conilpotent Z-graded Lie coalgebras C -> Lie^c(A). -/
structure LieCoalgHom (R : QAlg.{u}) (C : GradedLieCoalg.{u, v} R) (A : GradedBasis.{w}) where
  comp : (n : Nat) → (1 ≤ n) → C.basis.Idx → LieCoalgDeg R A n
  locally_finite : ∀ x, ∃ N : Nat, ∀ n (hn : 1 ≤ n), N ≤ n → comp n hn x = LieCoalgDeg.zero
  deg_preserving : ∀ n (hn : 1 ≤ n) x,
    ∃ v : Lin R (Word A n), comp n hn x = qLie v ∧
      ∀ w : Word A n, Lin.coeff v w ≠ R.zero → wordDeg A w.1 = C.basis.deg x
  cobracket_hom : ∀ (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : C.basis.Idx)
      (v : Lin R (Word A (p + q)))
      (up : C.basis.Idx → Lin R (Word A p)) (uq : C.basis.Idx → Lin R (Word A q)),
    comp (p + q) (by omega) x = qLie v →
    (∀ y, comp p hp y = qLie (up y)) →
    (∀ y, comp q hq y = qLie (uq y)) →
    qLie2 (lieCobracketLin R A p q v) =
      qLie2 (Lin.lift (fun pair => Lin.tprod (up pair.1) (uq pair.2)) (C.cobracket x))

def IsProj1 {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R} {A : GradedBasis.{w}}
    (F : LieCoalgHom R C A) (f : GradedLinHom R C A) : Prop :=
  ∀ x (v : Lin R A.Idx), f.map x = mkFree v →
    F.comp 1 (Nat.le_refl 1) x = qLie (Lin.lift (fun a => Lin.single ⟨[a], rfl⟩) v)

/-! ## 5. Pillar Statements (All Four Strongly Coupled Pillars) -/

def IsInducedCobracket (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat)
    (δbar : LieCoalgDeg R A (p + q) → LieCoalgDeg2 R A p q) : Prop :=
  ∀ v : Lin R (Word A (p + q)), δbar (qLie v) = qLie2 (lieCobracketLin R A p q v)

/-- Pillar 1 (Question 1 of MO 187327):
    The graded anti-symmetrized deconcatenation delta = Delta - tau_gr o Delta preserves
    the shuffle ideal I_{sh} and descends to a unique graded Lie cobracket barDelta on
    Lie^c(A) satisfying graded anti-symmetry, graded co-Jacobi, and explicit degree 1, 2, 3
    formulas. -/
def ShuffleHopfAndLieCobracketTheorem : Prop :=
  ∀ (R : QAlg.{u}) (A : GradedBasis.{v}),
    (∀ (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (v : Lin R (Word A (p + q))),
      InShuffleIdeal R A (p + q) v →
      InShuffleIdeal2 R A p q (lieCobracketLin R A p q v)) ∧
    (∃ (δbar : ∀ (p q : Nat), 1 ≤ p → 1 ≤ q → LieCoalgDeg R A (p + q) → LieCoalgDeg2 R A p q),
      (∀ p q hp hq, IsInducedCobracket R A p q (δbar p q hp hq)) ∧
      (∀ p q hp hq (δ' : LieCoalgDeg R A (p + q) → LieCoalgDeg2 R A p q),
        IsInducedCobracket R A p q δ' → ∀ x, δ' x = δbar p q hp hq x) ∧
      -- Graded anti-symmetry on Lie^c(A)
      (∀ (p q : Nat) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (v : Lin R (Word A (p + q))),
        qLie2 (twistLin R A (lieCobracketLin R A q p (Nat.add_comm p q ▸ v))) =
        qLie2 (Lin.neg (lieCobracketLin R A p q v))) ∧
      -- Graded co-Jacobi identity on Lie^c(A)
      (∀ (p q r : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
          (v : Lin R (Word A (p + q + r))),
        let t1 := Lin.lift (fun pair => Lin.lift (fun ab => Lin.single (ab.1, (ab.2, pair.2)))
          (lieCobracketLin R A p q (Lin.single pair.1)))
          (lieCobracketLin R A (p + q) r v)
        let t2 := cycleLin R A (cycleLin R A (Lin.lift (fun pair => Lin.lift (fun bc => Lin.single (bc.1, (bc.2, pair.2)))
          (lieCobracketLin R A q r (Lin.single pair.1)))
          (lieCobracketLin R A (q + r) p (by
            have h : p + q + r = q + r + p := by omega
            exact h ▸ v))))
        let t3 := cycleLin R A (Lin.lift (fun pair => Lin.lift (fun ca => Lin.single (ca.1, (ca.2, pair.2)))
          (lieCobracketLin R A r p (Lin.single pair.1)))
          (lieCobracketLin R A (r + p) q (by
            have h : p + q + r = r + p + q := by omega
            exact h ▸ v)))
        qLie3 (Lin.add t1 (Lin.add t2 t3)) = LieCoalgDeg3.zero) ∧
      -- Explicit degree 2 formula
      (∀ a b : A.Idx,
        δbar 1 1 (Nat.le_refl 1) (Nat.le_refl 1) (qLie (Lin.single ⟨[a, b], rfl⟩)) =
        qLie2 (Lin.sub
          (Lin.single (⟨[a], rfl⟩, ⟨[b], rfl⟩))
          (Lin.smul (R.ofInt (koszulSign (A.deg a) (A.deg b)))
            (Lin.single (⟨[b], rfl⟩, ⟨[a], rfl⟩))))) ∧
      -- Explicit degree 3 formula
      (∀ a b c : A.Idx,
        δbar 1 2 (Nat.le_refl 1) (by omega) (qLie (Lin.single ⟨[a, b, c], rfl⟩)) =
        qLie2 (Lin.sub
          (Lin.single (⟨[a], rfl⟩, ⟨[b, c], rfl⟩))
          (Lin.smul (R.ofInt (koszulSign (A.deg a + A.deg b) (A.deg c)))
            (Lin.single (⟨[c], rfl⟩, ⟨[a, b], rfl⟩))))))

/-- Pillar 2 (Dynkin-Hopf Convolution & Dual Friedrichs Theorem):
    On T^c(A), the graded antipode satisfies S * id = 0 on nonempty words, the graded
    Dynkin operator D_n equals S * E, annihilates the shuffle ideal I_{sh, n}, and
    satisfies q_n(D_n(v)) = n * q_n(v), yielding a canonical isomorphism between
    Lie^c(A)_n and the Dynkin eigenspace { v : FreeMod R (Word A n) // D_n(v) = n * v }. -/
def DynkinHopfConvolutionTheorem : Prop :=
  ∀ (R : QAlg.{u}) (A : GradedBasis.{v}),
    (∀ w : List A.Idx, w ≠ [] → LinEq (antipodeConvId R A w) Lin.zero) ∧
    (∀ w : List A.Idx, w ≠ [] → LinEq (dynkinList R A w) (antipodeConvEuler R A w)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n) (v : Lin R (Word A n)),
      InShuffleIdeal R A n v → LinEq (dynkinLin R A n v) Lin.zero) ∧
    (∀ (n : Nat) (hn : 1 ≤ n) (v : Lin R (Word A n)),
      qLie (dynkinLin R A n v) = qLie (Lin.smul (R.ofNat n) v)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      ∃ e : Equiv (LieCoalgDeg R A n)
        { x : FreeMod R (Word A n) //
          ∀ v : Lin R (Word A n), x = mkFree v →
            LinEq (dynkinLin R A n v) (Lin.smul (R.ofNat n) v) },
        (∀ v : Lin R (Word A n), (e (qLie v)).1 =
          mkFree (Lin.smul (R.invNat n (by omega)) (dynkinLin R A n v))) ∧
        (∀ (v : Lin R (Word A n))
           (hv : ∀ u, mkFree v = mkFree u → LinEq (dynkinLin R A n u) (Lin.smul (R.ofNat n) u)),
          e.symm ⟨mkFree v, hv⟩ = qLie v))

/-- Pillar 3 (Question 2 of MO 187327 — Cofreeness Universal Property):
    For every conilpotent Z-graded Lie coalgebra C and graded linear map f : C -> A,
    F_n(x) = (1 / n) * q_n(f^{\otimes n}(delta_C^{[n-1]}(x))) is the unique Lie coalgebra
    morphism C -> Lie^c(A) lifting f, establishing LieCoalgHom(C, Lie^c(A)) ~= GradedLinHom(C, A). -/
def CofreeUniversalPropertyTheorem : Prop :=
  ∀ (R : QAlg.{u}) (C : GradedLieCoalg.{u, v} R) (A : GradedBasis.{v}),
    ∃ e : Equiv (LieCoalgHom R C A) (GradedLinHom R C A),
      (∀ F : LieCoalgHom R C A, IsProj1 F (e F)) ∧
      (∀ (f : GradedLinHom R C A) (fRaw : C.basis.Idx → Lin R A.Idx),
        (∀ x, f.map x = mkFree (fRaw x)) →
        ∀ n (hn : 1 ≤ n) x, (e.symm f).comp n hn x = qLie (cofreeExtRaw fRaw n hn x)) ∧
      (∀ (f : GradedLinHom R C A) (fRaw : C.basis.Idx → Lin R A.Idx),
        (∀ x, f.map x = mkFree (fRaw x)) →
        ∀ (G : LieCoalgHom R C A), IsProj1 G f →
          ∀ n (hn : 1 ≤ n) x, G.comp n hn x = qLie (cofreeExtRaw fRaw n hn x))

/-! ## 6. Concrete Non-Degenerate Positive and Contrast Witnesses over Q -/

def ratQAlg : QAlg.{0} where
  Carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := fun a => by rw [Rat.add_comm]; exact Rat.neg_add_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  invNat := fun n _ => (n : Rat)⁻¹
  mul_invNat := fun n hn => by
    have hof : Nat.rec (0 : Rat) (fun _ acc => acc + 1) n = (n : Rat) := by
      clear hn
      induction n with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (0 : Rat) (fun _ acc => acc + 1) k) + 1 = ((k + 1 : Nat) : Rat)
        rw [ih, Rat.natCast_add]; rfl
    rw [hof]
    have hne : (n : Rat) ≠ 0 := by
      intro h
      have hnum := congrArg Rat.num h
      simp at hnum
      exact hn hnum
    exact Rat.mul_inv_cancel (n : Rat) hne

def even2Basis : GradedBasis.{0} where
  Idx := Bool
  decEq := inferInstance
  deg := fun _ => 0

def odd1Basis : GradedBasis.{0} where
  Idx := Unit
  decEq := inferInstance
  deg := fun _ => 1

def filiformBasis : GradedBasis.{0} where
  Idx := Fin 4
  decEq := inferInstance
  deg := fun _ => 0

def filiformCobracket (i : Fin 4) : Lin ratQAlg (Fin 4 × Fin 4) :=
  match i with
  | ⟨0, _⟩ => Lin.zero
  | ⟨1, _⟩ => Lin.zero
  | ⟨2, _⟩ => Lin.sub (Lin.single (⟨0, by decide⟩, ⟨1, by decide⟩))
                      (Lin.single (⟨1, by decide⟩, ⟨0, by decide⟩))
  | ⟨3, _⟩ => Lin.sub (Lin.single (⟨0, by decide⟩, ⟨2, by decide⟩))
                      (Lin.single (⟨2, by decide⟩, ⟨0, by decide⟩))

def filiformProj : Fin 4 → Lin ratQAlg Bool
  | ⟨0, _⟩ => Lin.single false
  | ⟨1, _⟩ => Lin.single true
  | ⟨2, _⟩ => Lin.zero
  | ⟨3, _⟩ => Lin.zero

/-- Pillar 4 (Concrete Non-Degenerate Positive and Contrast Witnesses over Q). -/
def ConcreteLieCoalgWitnesses : Prop :=
  let wx : Word even2Basis 1 := ⟨[false], rfl⟩
  let wy : Word even2Basis 1 := ⟨[true], rfl⟩
  let wxy : Word even2Basis 2 := ⟨[false, true], rfl⟩
  let wxx : Word even2Basis 2 := ⟨[false, false], rfl⟩
  let wxxy : Word even2Basis 3 := ⟨[false, false, true], rfl⟩
  let wyyx : Word even2Basis 3 := ⟨[true, true, false], rfl⟩
  -- 1. Ungraded 2-generator Lie^c(A_2): nonzero deg-2 & deg-3 elements + linear independence
  (qLie (R := ratQAlg) (Lin.single wxy) ≠ LieCoalgDeg.zero) ∧
  (qLie (R := ratQAlg) (Lin.single wxx) = LieCoalgDeg.zero) ∧
  (∀ a b : Rat,
    qLie (R := ratQAlg) (Lin.add (Lin.smul a (Lin.single wxxy)) (Lin.smul b (Lin.single wyyx))) =
      LieCoalgDeg.zero →
    a = 0 ∧ b = 0) ∧
  (qLie2 (lieCobracketLin ratQAlg even2Basis 1 2 (Lin.single wxxy)) ≠ LieCoalgDeg2.zero) ∧
  -- 2. Odd Z-graded witness: [z (x) z] != 0 in Lie^c(A_odd)_2 (contrasting [x (x) x] = 0 in deg 0)
  (let wzz : Word odd1Basis 2 := ⟨[(), ()], rfl⟩
   qLie (R := ratQAlg) (Lin.single wzz) ≠ LieCoalgDeg.zero) ∧
  -- 3. Non-abelian conilpotent Lie coalgebra C_fil with explicit nonzero cofree extension in wt 2 & 3
  (∃ (hdeg : ∀ x a b, Lin.coeff (filiformCobracket x) (a, b) ≠ ratQAlg.zero →
        filiformBasis.deg a + filiformBasis.deg b = filiformBasis.deg x)
     (hanti : ∀ x,
        LinEq
          (Lin.lift (fun p => Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg p.1) (filiformBasis.deg p.2)))
            (Lin.single (p.2, p.1))) (filiformCobracket x))
          (Lin.neg (filiformCobracket x)))
     (hjac : ∀ x,
        let d2 := Lin.lift (fun p => Lin.lift (fun q => Lin.single (q.1, (q.2, p.2)))
          (filiformCobracket p.1)) (filiformCobracket x)
        let cyc := Lin.lift (fun t : Fin 4 × Fin 4 × Fin 4 =>
          Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg t.1) (filiformBasis.deg t.2.1 + filiformBasis.deg t.2.2)))
            (Lin.single (t.2.1, (t.2.2, t.1))))
        LinEq (Lin.add d2 (Lin.add (cyc d2) (cyc (cyc d2)))) Lin.zero)
     (hconil : ∀ x, ∃ N : Nat, ∀ n ≥ N,
        LinEq (iterDeltaRaw ratQAlg filiformBasis filiformCobracket n x) Lin.zero),
    let Cfil : GradedLieCoalg.{0, 0} ratQAlg :=
      ⟨filiformBasis, filiformCobracket, hdeg, hanti, hjac, hconil⟩
    qLie (cofreeExtRaw (C := Cfil) (A := even2Basis) filiformProj 2 (by omega) ⟨2, by decide⟩) =
      qLie (R := ratQAlg) (Lin.single wxy) ∧
    qLie (cofreeExtRaw (C := Cfil) (A := even2Basis) filiformProj 2 (by omega) ⟨2, by decide⟩) ≠
      LieCoalgDeg.zero ∧
    qLie (cofreeExtRaw (C := Cfil) (A := even2Basis) filiformProj 3 (by omega) ⟨3, by decide⟩) ≠
      LieCoalgDeg.zero ∧
    -- Contrast B: omitting the 1/n Dynkin factor FAILS the Lie coalgebra morphism law at c_2
    qLie2 (lieCobracketLin ratQAlg even2Basis 1 1
      (Lin.lift (mapWordTensor (C := Cfil) (A := even2Basis) filiformProj 2)
        (iterDelta Cfil 1 ⟨2, by decide⟩))) ≠
    qLie2 (Lin.lift (fun pair =>
      Lin.tprod
        (Lin.lift (mapWordTensor (C := Cfil) (A := even2Basis) filiformProj 1) (iterDelta Cfil 0 pair.1))
        (Lin.lift (mapWordTensor (C := Cfil) (A := even2Basis) filiformProj 1) (iterDelta Cfil 0 pair.2)))
      (Cfil.cobracket ⟨2, by decide⟩))) ∧
  -- 4. Contrast A: raw deconcatenation Delta is NOT anti-symmetric and does NOT vanish on sh_{1,1}(x, y)
  (¬ LinEq (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy))
           (Lin.neg (twistLin ratQAlg even2Basis (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy))))) ∧
  (qLie2 (deconcatLin ratQAlg even2Basis 1 1 (shWord ratQAlg even2Basis wx wy)) ≠
    LieCoalgDeg2.zero)

/-! ## 7. Main Theorem -/

theorem main :
    ShuffleHopfAndLieCobracketTheorem.{u, v} ∧
    DynkinHopfConvolutionTheorem.{u, v} ∧
    CofreeUniversalPropertyTheorem.{u, v} ∧
    ConcreteLieCoalgWitnesses := by
  sorry

end OMA.S_mo_187327
