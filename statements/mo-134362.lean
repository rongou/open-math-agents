import Mathlib.Init

/-!
MathOverflow 134362: Polarizations of Hodge structures
https://mathoverflow.net/questions/134362/polarizations-of-hodge-structures

Let V be a rational pure Hodge structure of weight n that embeds as a Hodge
substructure of the cohomology H^n(X, Q) of a smooth projective complex
algebraic variety X. Then V is automatically polarizable: a projective
embedding gives a Lefschetz decomposition of H^n(X, Q) into polarized pieces,
declaring the pieces orthogonal yields a polarization Q on H^n(X, Q), and
restricting Q to V polarizes V (and splits H^n(X, Q) = V ⊕ V^⊥ as Hodge
structures). By contrast, an arbitrary rational pure Hodge structure need not
be polarizable.
-/

namespace OMA.S_mo_134362

structure OrderedFieldS where
  E : Type
  zero : E
  one : E
  add : E → E → E
  neg : E → E
  mul : E → E → E
  inv : E → E
  lt : E → E → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

def natCastF (K : OrderedFieldS) : Nat → K.E
  | 0 => K.zero
  | n + 1 => K.add (natCastF K n) K.one

def intCastF (K : OrderedFieldS) : Int → K.E
  | Int.ofNat n => natCastF K n
  | Int.negSucc n => K.neg (natCastF K (n + 1))

def ratCastF (K : OrderedFieldS) (q : Rat) : K.E :=
  K.mul (intCastF K q.num) (K.inv (natCastF K q.den))

structure ComplexK (K : OrderedFieldS) where
  re : K.E
  im : K.E

def cZero (K : OrderedFieldS) : ComplexK K := ⟨K.zero, K.zero⟩
def cOne (K : OrderedFieldS) : ComplexK K := ⟨K.one, K.zero⟩
def cI (K : OrderedFieldS) : ComplexK K := ⟨K.zero, K.one⟩
def cAdd (K : OrderedFieldS) (z w : ComplexK K) : ComplexK K :=
  ⟨K.add z.re w.re, K.add z.im w.im⟩
def cNeg (K : OrderedFieldS) (z : ComplexK K) : ComplexK K :=
  ⟨K.neg z.re, K.neg z.im⟩
def cMul (K : OrderedFieldS) (z w : ComplexK K) : ComplexK K :=
  ⟨K.add (K.mul z.re w.re) (K.neg (K.mul z.im w.im)),
   K.add (K.mul z.re w.im) (K.mul z.im w.re)⟩
def cConj (K : OrderedFieldS) (z : ComplexK K) : ComplexK K :=
  ⟨z.re, K.neg z.im⟩
def cOfRat (K : OrderedFieldS) (q : Rat) : ComplexK K :=
  ⟨ratCastF K q, K.zero⟩

def iPowZ (K : OrderedFieldS) (m : Int) : ComplexK K :=
  match m % 4 with
  | 0 => cOne K
  | 1 => cI K
  | 2 => cNeg K (cOne K)
  | _ => cNeg K (cI K)

def sumFin {α : Type} (zero : α) (add : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => add (sumFin zero add n (fun i => f i.castSucc)) (f (Fin.last n))

abbrev VecQ (d : Nat) := Fin d → Rat
abbrev MatQ (m n : Nat) := Fin m → Fin n → Rat
abbrev VecC (K : OrderedFieldS) (d : Nat) := Fin d → ComplexK K
abbrev MatC (K : OrderedFieldS) (m n : Nat) := Fin m → Fin n → ComplexK K

def vecQZero (d : Nat) : VecQ d := fun _ => 0
def matQZero (m n : Nat) : MatQ m n := fun _ _ => 0
def matQId (d : Nat) : MatQ d d := fun i j => if i = j then 1 else 0
def matQAdd {m n : Nat} (A B : MatQ m n) : MatQ m n := fun i j => A i j + B i j
def matQTranspose {m n : Nat} (A : MatQ m n) : MatQ n m := fun i j => A j i
def matQMul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) : MatQ m n :=
  fun i j => sumFin (0 : Rat) (· + ·) k (fun r => A i r * B r j)
def matQVec {m n : Nat} (A : MatQ m n) (x : VecQ n) : VecQ m :=
  fun i => sumFin (0 : Rat) (· + ·) n (fun j => A i j * x j)
def bilinearQ {d : Nat} (Q : MatQ d d) (x y : VecQ d) : Rat :=
  sumFin (0 : Rat) (· + ·) d (fun i => x i * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j))

def vecCZero (K : OrderedFieldS) (d : Nat) : VecC K d := fun _ => cZero K
def vecCConj (K : OrderedFieldS) {d : Nat} (v : VecC K d) : VecC K d := fun i => cConj K (v i)
def matCZero (K : OrderedFieldS) (m n : Nat) : MatC K m n := fun _ _ => cZero K
def matCId (K : OrderedFieldS) (d : Nat) : MatC K d d := fun i j => if i = j then cOne K else cZero K
def matCAdd (K : OrderedFieldS) {m n : Nat} (A B : MatC K m n) : MatC K m n :=
  fun i j => cAdd K (A i j) (B i j)
def matCSmul (K : OrderedFieldS) {m n : Nat} (c : ComplexK K) (A : MatC K m n) : MatC K m n :=
  fun i j => cMul K c (A i j)
def matCConj (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) : MatC K m n :=
  fun i j => cConj K (A i j)
def matCMul (K : OrderedFieldS) {m k n : Nat} (A : MatC K m k) (B : MatC K k n) : MatC K m n :=
  fun i j => sumFin (cZero K) (cAdd K) k (fun r => cMul K (A i r) (B r j))
def matCVec (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) (v : VecC K n) : VecC K m :=
  fun i => sumFin (cZero K) (cAdd K) n (fun j => cMul K (A i j) (v j))
def matQToC (K : OrderedFieldS) {m n : Nat} (A : MatQ m n) : MatC K m n :=
  fun i j => cOfRat K (A i j)
def bilinearC (K : OrderedFieldS) {d : Nat} (Q : MatC K d d) (u v : VecC K d) : ComplexK K :=
  sumFin (cZero K) (cAdd K) d (fun i =>
    cMul K (u i) (sumFin (cZero K) (cAdd K) d (fun j => cMul K (Q i j) (v j))))

def signPowQ (n : Nat) : Rat := if n % 2 = 0 then 1 else -1

structure PureHodgeStructure (K : OrderedFieldS) (d n : Nat) where
  P : Fin (n + 1) → MatC K d d
  idem : ∀ p, matCMul K (P p) (P p) = P p
  orth : ∀ p p', p ≠ p' → matCMul K (P p) (P p') = matCZero K d d
  complete : sumFin (matCZero K d d) (matCAdd K) (n + 1) P = matCId K d
  conj_symm : ∀ p : Fin (n + 1), matCConj K (P p) = P ⟨n - p.val, Nat.lt_succ_of_le (Nat.sub_le n p.val)⟩

def weilOp {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) : MatC K d d :=
  sumFin (matCZero K d d) (matCAdd K) (n + 1)
    (fun p => matCSmul K (iPowZ K (2 * (p.val : Int) - (n : Int))) (H.P p))

structure IsPolarization {K : OrderedFieldS} {d n : Nat}
    (H : PureHodgeStructure K d n) (Q : MatQ d d) : Prop where
  symm : ∀ i j, Q j i = signPowQ n * Q i j
  hr1 : ∀ (p p' : Fin (n + 1)), p.val + p'.val ≠ n →
    ∀ (u v : VecC K d), matCVec K (H.P p) u = u → matCVec K (H.P p') v = v →
      bilinearC K (matQToC K Q) u v = cZero K
  hr2 : ∀ (p : Fin (n + 1)) (v : VecC K d),
    matCVec K (H.P p) v = v → v ≠ vecCZero K d →
      let val := cMul K (iPowZ K (2 * (p.val : Int) - (n : Int)))
        (bilinearC K (matQToC K Q) v (vecCConj K v))
      K.lt K.zero val.re ∧ val.im = K.zero

def IsPolarizable {K : OrderedFieldS} {d n : Nat} (H : PureHodgeStructure K d n) : Prop :=
  ∃ Q : MatQ d d, IsPolarization H Q

structure IsHodgeSubstructure {K : OrderedFieldS} {d k n : Nat}
    (H : PureHodgeStructure K d n) (W : PureHodgeStructure K k n) (J : MatQ d k) : Prop where
  injective : ∀ x : VecQ k, matQVec J x = vecQZero d → x = vecQZero k
  compat : ∀ p : Fin (n + 1),
    matCMul K (H.P p) (matQToC K J) = matCMul K (matQToC K J) (W.P p)

structure LefschetzDecomposition {K : OrderedFieldS} {d n : Nat}
    (H : PureHodgeStructure K d n) (m : Nat) (dims : Fin m → Nat)
    (pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n) where
  E : ∀ r : Fin m, MatQ d (dims r)
  Pi : ∀ r : Fin m, MatQ (dims r) d
  pi_e_self : ∀ r, matQMul (Pi r) (E r) = matQId (dims r)
  pi_e_other : ∀ r s, r ≠ s → matQMul (Pi r) (E s) = matQZero (dims r) (dims s)
  sum_e_pi : sumFin (matQZero d d) matQAdd m (fun r => matQMul (E r) (Pi r)) = matQId d
  hodge_compat : ∀ (r : Fin m) (p : Fin (n + 1)),
    matCMul K (H.P p) (matQToC K (E r)) = matCMul K (matQToC K (E r)) ((pieces r).P p)

def lefschetzPolarization {K : OrderedFieldS} {d n m : Nat}
    {H : PureHodgeStructure K d n} {dims : Fin m → Nat}
    {pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n}
    (L : LefschetzDecomposition H m dims pieces)
    (Qs : ∀ r : Fin m, MatQ (dims r) (dims r)) : MatQ d d :=
  sumFin (matQZero d d) matQAdd m
    (fun r => matQMul (matQTranspose (L.Pi r)) (matQMul (Qs r) (L.Pi r)))

theorem main :
    (∀ (K : OrderedFieldS) (d n m : Nat) (H : PureHodgeStructure K d n)
      (dims : Fin m → Nat) (pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n)
      (L : LefschetzDecomposition H m dims pieces)
      (Qs : ∀ r : Fin m, MatQ (dims r) (dims r)),
      (∀ r, IsPolarization (pieces r) (Qs r)) →
      IsPolarization H (lefschetzPolarization L Qs)) ∧
    (∀ (K : OrderedFieldS) (d k n : Nat) (H : PureHodgeStructure K d n)
      (Q : MatQ d d), IsPolarization H Q →
      ∀ (W : PureHodgeStructure K k n) (J : MatQ d k),
        IsHodgeSubstructure H W J →
        IsPolarization W (matQMul (matQTranspose J) (matQMul Q J)) ∧
        (∀ v : VecC K d, v ≠ vecCZero K d →
          let val := bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v)
          K.lt K.zero val.re ∧ val.im = K.zero) ∧
        (∃ PiW : MatQ k d,
          matQMul PiW J = matQId k ∧
          (∀ p : Fin (n + 1),
            matCMul K (W.P p) (matQToC K PiW) = matCMul K (matQToC K PiW) (H.P p)) ∧
          (∀ (w : VecQ k) (y : VecQ d),
            matQVec PiW y = vecQZero k → bilinearQ Q (matQVec J w) y = 0))) ∧
    (∃ (K : OrderedFieldS) (H : PureHodgeStructure K 4 1) (Q : MatQ 4 4)
      (W : PureHodgeStructure K 2 1) (J : MatQ 4 2),
      IsPolarization H Q ∧
      IsHodgeSubstructure H W J ∧
      IsPolarization W (matQMul (matQTranspose J) (matQMul Q J))) ∧
    (∃ (K : OrderedFieldS) (Hbad : PureHodgeStructure K 2 2),
      ¬ IsPolarizable Hbad) := by
  sorry

end OMA.S_mo_134362
