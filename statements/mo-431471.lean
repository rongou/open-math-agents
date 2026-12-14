import Mathlib.Init

/-!
# Principal 3-Dimensional Subalgebras in Real Forms of Complex Simple Lie Algebras (mo-431471)

We formalize the structure, existence, and uniqueness of real principal 3-dimensional
subalgebras (TDS) of real forms of complex semisimple Lie algebras over any Euclidean
ordered field K (with algebraic complexification K[i]):
1. Compact obstruction: no real Lie algebra admitting a negative-definite ad-invariant
   bilinear form contains a nontrivial split sl_2(K)-triple. In particular, compact real
   forms admit only compact-type (su(2)) principal TDSs, and su(2) is not isomorphic
   to sl_2(K).
2. General existence in compact real forms: for any K[i]-Lie algebra g with a
   conjugate-linear compact involution tau and any tau-symmetric principal sl_2-triple
   (h, e, f), the real span of (i/2 h, 1/2 (e - f), i/2 (e + f)) lies in the compact
   real form g^tau, forms an su(2)-triple, and complexifies to span_{K[i]}(h, e, f).
3. Explicit principal su(2) inside su(n) for every n >= 2 via the spin-(n-1)/2
   representation, proved to be Schur-irreducible on K[i]^n.
4. Uniqueness up to unitary conjugacy in su(n) for every n >= 1: any two su(2)-triples
   in su(n) with the first Schur-irreducible that are GL_n(K[i])-conjugate are
   conjugate by a unitary matrix U in U(n, K[i]).
5. Non-uniqueness in the noncompact real case:
   (a) In sl_2(K), the regular nilpotent elements e and -e are SL_2(K[i])-conjugate
       but lie in distinct SL_2(K)-orbits.
   (b) In the split real form sl_3(K), both a compact-type principal TDS (so_3(K) ~= su(2))
       and a split-type principal TDS (sl_2(K)) exist whose complexifications are
       explicitly GL_3(K[i])-conjugate, while being non-isomorphic as real Lie algebras.
-/

namespace OMA.S_mo_431471

/-- A Euclidean ordered field: a commutative field with a compatible strict linear order
    in which every strictly positive element has a strictly positive square root. -/
structure EuclideanField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  lt : carrier → carrier → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  sqrt : (a : carrier) → lt zero a → carrier
  sqrt_pos : ∀ a h, lt zero (sqrt a h)
  sqrt_sq : ∀ a h, mul (sqrt a h) (sqrt a h) = a

/-- The element 2 = 1 + 1 in a Euclidean ordered field. -/
def two (K : EuclideanField) : K.carrier := K.add K.one K.one

/-- Subtraction in a Euclidean ordered field. -/
def sub (K : EuclideanField) (a b : K.carrier) : K.carrier := K.add a (K.neg b)

/-- Algebraic complexification K[i] of a Euclidean ordered field K. -/
structure ComplexOver (K : EuclideanField) where
  re : K.carrier
  im : K.carrier

/-- Zero in K[i]. -/
def cZero (K : EuclideanField) : ComplexOver K := ⟨K.zero, K.zero⟩

/-- Multiplicative identity 1 in K[i]. -/
def cOne (K : EuclideanField) : ComplexOver K := ⟨K.one, K.zero⟩

/-- Imaginary unit i in K[i]. -/
def cI (K : EuclideanField) : ComplexOver K := ⟨K.zero, K.one⟩

/-- Embedding of K into K[i]. -/
def cOfReal (K : EuclideanField) (a : K.carrier) : ComplexOver K := ⟨a, K.zero⟩

/-- Addition in K[i]. -/
def cAdd (K : EuclideanField) (z w : ComplexOver K) : ComplexOver K :=
  ⟨K.add z.re w.re, K.add z.im w.im⟩

/-- Negation in K[i]. -/
def cNeg (K : EuclideanField) (z : ComplexOver K) : ComplexOver K :=
  ⟨K.neg z.re, K.neg z.im⟩

/-- Multiplication in K[i]. -/
def cMul (K : EuclideanField) (z w : ComplexOver K) : ComplexOver K :=
  ⟨sub K (K.mul z.re w.re) (K.mul z.im w.im),
   K.add (K.mul z.re w.im) (K.mul z.im w.re)⟩

/-- Complex conjugation in K[i]. -/
def cConj (K : EuclideanField) (z : ComplexOver K) : ComplexOver K :=
  ⟨z.re, K.neg z.im⟩

/-- A Lie algebra over the Euclidean ordered field K. -/
structure RealLieAlgebra (K : EuclideanField) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul K.one x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_smul_left : ∀ a x y, bracket (smul a x) y = smul a (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  bracket_antisymm : ∀ x y, bracket x y = neg (bracket y x)
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
        (bracket z (bracket x y)) = zero

/-- A negative-definite ad-invariant symmetric bilinear form on a K-Lie algebra
    (as carried by every compact real form via its Killing form). -/
structure NegDefInvariantForm (K : EuclideanField) (L : RealLieAlgebra K) where
  form : L.carrier → L.carrier → K.carrier
  map_add_left : ∀ x y z, form (L.add x y) z = K.add (form x z) (form y z)
  map_smul_left : ∀ a x y, form (L.smul a x) y = K.mul a (form x y)
  symm : ∀ x y, form x y = form y x
  invariant : ∀ x y z, form (L.bracket x y) z = K.neg (form y (L.bracket x z))
  neg_def : ∀ x, K.lt (form x x) K.zero ∨ x = L.zero

/-- A Lie algebra over K[i]. -/
structure ComplexLieAlgebra (K : EuclideanField) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : ComplexOver K → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (cAdd K a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (cMul K a b) x = smul a (smul b x)
  one_smul : ∀ x, smul (cOne K) x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_smul_left : ∀ a x y, bracket (smul a x) y = smul a (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  bracket_antisymm : ∀ x y, bracket x y = neg (bracket y x)
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
        (bracket z (bracket x y)) = zero

/-- A conjugate-linear Lie algebra involution defining a real form g^tau of g. -/
structure CompactInvolution (K : EuclideanField) (g : ComplexLieAlgebra K) where
  tau : g.carrier → g.carrier
  map_add : ∀ x y, tau (g.add x y) = g.add (tau x) (tau y)
  map_smul : ∀ z x, tau (g.smul z x) = g.smul (cConj K z) (tau x)
  map_bracket : ∀ x y, tau (g.bracket x y) = g.bracket (tau x) (tau y)
  involutive : ∀ x, tau (tau x) = x

/-- An sl_2-triple (h, e, f) in a K[i]-Lie algebra g. -/
structure Sl2Triple (K : EuclideanField) (g : ComplexLieAlgebra K) where
  h : g.carrier
  e : g.carrier
  f : g.carrier
  br_he : g.bracket h e = g.smul (cOfReal K (two K)) e
  br_hf : g.bracket h f = g.smul (cNeg K (cOfReal K (two K))) f
  br_ef : g.bracket e f = h

/-- Compatibility of an sl_2-triple with a compact involution:
    tau(h) = -h, tau(e) = -f, tau(f) = -e. -/
def IsTauSymmetricTriple (K : EuclideanField) (g : ComplexLieAlgebra K)
    (σ : CompactInvolution K g) (t : Sl2Triple K g) : Prop :=
  σ.tau t.h = g.neg t.h ∧ σ.tau t.e = g.neg t.f ∧ σ.tau t.f = g.neg t.e

/-- Finite sum over Fin n using an explicit zero and addition. -/
def finSum {α : Type} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | _ + 1, f => add (finSum zero add (fun i => f i.castSucc)) (f (Fin.last _))

/-- n x n matrices over K. -/
abbrev RMat (K : EuclideanField) (n : Nat) : Type := Fin n → Fin n → K.carrier

/-- n x n matrices over K[i]. -/
abbrev CMat (K : EuclideanField) (n : Nat) : Type := Fin n → Fin n → ComplexOver K

/-- Zero matrix over K. -/
def rMatZero (K : EuclideanField) (n : Nat) : RMat K n := fun _ _ => K.zero

/-- Addition of matrices over K. -/
def rMatAdd (K : EuclideanField) (n : Nat) (A B : RMat K n) : RMat K n :=
  fun i j => K.add (A i j) (B i j)

/-- Negation of matrices over K. -/
def rMatNeg (K : EuclideanField) (n : Nat) (A : RMat K n) : RMat K n :=
  fun i j => K.neg (A i j)

/-- Scalar multiplication of matrices over K. -/
def rMatSmul (K : EuclideanField) (n : Nat) (a : K.carrier) (A : RMat K n) : RMat K n :=
  fun i j => K.mul a (A i j)

/-- Multiplication of matrices over K. -/
def rMatMul (K : EuclideanField) (n : Nat) (A B : RMat K n) : RMat K n :=
  fun i j => finSum K.zero K.add (fun k => K.mul (A i k) (B k j))

/-- Matrix commutator [A, B] = AB - BA over K. -/
def rMatComm (K : EuclideanField) (n : Nat) (A B : RMat K n) : RMat K n :=
  rMatAdd K n (rMatMul K n A B) (rMatNeg K n (rMatMul K n B A))

/-- Trace of an n x n matrix over K. -/
def rMatTrace (K : EuclideanField) (n : Nat) (A : RMat K n) : K.carrier :=
  finSum K.zero K.add (fun i => A i i)

/-- Identity matrix over K[i]. -/
def cMatId (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j => if i = j then cOne K else cZero K

/-- Addition of matrices over K[i]. -/
def cMatAdd (K : EuclideanField) (n : Nat) (A B : CMat K n) : CMat K n :=
  fun i j => cAdd K (A i j) (B i j)

/-- Negation of matrices over K[i]. -/
def cMatNeg (K : EuclideanField) (n : Nat) (A : CMat K n) : CMat K n :=
  fun i j => cNeg K (A i j)

/-- Scalar multiplication of matrices over K[i]. -/
def cMatSmul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) : CMat K n :=
  fun i j => cMul K z (A i j)

/-- Multiplication of matrices over K[i]. -/
def cMatMul (K : EuclideanField) (n : Nat) (A B : CMat K n) : CMat K n :=
  fun i j => finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j))

/-- Matrix commutator [A, B] = AB - BA over K[i]. -/
def cMatComm (K : EuclideanField) (n : Nat) (A B : CMat K n) : CMat K n :=
  cMatAdd K n (cMatMul K n A B) (cMatNeg K n (cMatMul K n B A))

/-- Trace of an n x n matrix over K[i]. -/
def cMatTrace (K : EuclideanField) (n : Nat) (A : CMat K n) : ComplexOver K :=
  finSum (cZero K) (cAdd K) (fun i => A i i)

/-- Conjugate transpose A* of a matrix over K[i]. -/
def cMatConjTranspose (K : EuclideanField) (n : Nat) (A : CMat K n) : CMat K n :=
  fun i j => cConj K (A j i)

/-- Embedding of real matrices into complex matrices. -/
def cMatOfReal (K : EuclideanField) (n : Nat) (A : RMat K n) : CMat K n :=
  fun i j => cOfReal K (A i j)

/-- Membership in the compact Lie algebra su(n) (skew-Hermitian traceless matrices). -/
def IsInSu (K : EuclideanField) (n : Nat) (A : CMat K n) : Prop :=
  cMatConjTranspose K n A = cMatNeg K n A ∧ cMatTrace K n A = cZero K

/-- Membership in the unitary group U(n, K[i]). -/
def IsUnitary (K : EuclideanField) (n : Nat) (U : CMat K n) : Prop :=
  cMatMul K n (cMatConjTranspose K n U) U = cMatId K n ∧
  cMatMul K n U (cMatConjTranspose K n U) = cMatId K n

/-- Schur-irreducibility of a family of n x n complex matrices: every matrix commuting
    with the family is a scalar multiple of the identity. -/
def IsSchurIrreducible (K : EuclideanField) (n : Nat) (S : CMat K n → Prop) : Prop :=
  ∀ M : CMat K n,
    (∀ A, S A → cMatMul K n M A = cMatMul K n A M) →
    ∃ c : ComplexOver K, M = cMatSmul K n c (cMatId K n)

/-- Determinant-1 condition for 2 x 2 matrices over K. -/
def IsInSL2Real (K : EuclideanField) (G : RMat K 2) : Prop :=
  sub K (K.mul (G 0 0) (G 1 1)) (K.mul (G 0 1) (G 1 0)) = K.one

/-- Determinant-1 condition for 2 x 2 matrices over K[i]. -/
def IsInSL2Complex (K : EuclideanField) (G : CMat K 2) : Prop :=
  cAdd K (cMul K (G 0 0) (G 1 1)) (cNeg K (cMul K (G 0 1) (G 1 0))) = cOne K

/-- Standard regular nilpotent element e = [[0, 1], [0, 0]] in sl_2(K). -/
def sl2E (K : EuclideanField) : RMat K 2 :=
  fun i j => if i = 0 ∧ j = 1 then K.one else K.zero

/-- Main theorem for mo-431471: classification, existence, unitary uniqueness in compact
    real forms, and non-uniqueness in noncompact real forms for real principal
    3-dimensional subalgebras. -/
theorem main :
    (∀ (K : EuclideanField) (L : RealLieAlgebra K),
      Nonempty (NegDefInvariantForm K L) →
      ∀ (h e f : L.carrier),
        L.bracket h e = L.smul (two K) e →
        L.bracket h f = L.smul (K.neg (two K)) f →
        L.bracket e f = h →
        h = L.zero ∧ e = L.zero ∧ f = L.zero)
    ∧
    (∀ (K : EuclideanField) (g : ComplexLieAlgebra K) (σ : CompactInvolution K g)
       (t : Sl2Triple K g),
      IsTauSymmetricTriple K g σ t →
      ∃ u₁ u₂ u₃ : g.carrier,
        σ.tau u₁ = u₁ ∧ σ.tau u₂ = u₂ ∧ σ.tau u₃ = u₃ ∧
        g.bracket u₁ u₂ = u₃ ∧ g.bracket u₂ u₃ = u₁ ∧ g.bracket u₃ u₁ = u₂ ∧
        t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁ ∧
        t.e = g.add u₂ (g.neg (g.smul (cI K) u₃)) ∧
        t.f = g.add (g.neg u₂) (g.neg (g.smul (cI K) u₃)))
    ∧
    (∀ (K : EuclideanField) (n : Nat), 2 ≤ n →
      ∃ u₁ u₂ u₃ : CMat K n,
        IsInSu K n u₁ ∧ IsInSu K n u₂ ∧ IsInSu K n u₃ ∧
        cMatComm K n u₁ u₂ = u₃ ∧ cMatComm K n u₂ u₃ = u₁ ∧ cMatComm K n u₃ u₁ = u₂ ∧
        IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃))
    ∧
    (∀ (K : EuclideanField) (n : Nat), 1 ≤ n →
      ∀ (u₁ u₂ u₃ v₁ v₂ v₃ : CMat K n),
        IsInSu K n u₁ → IsInSu K n u₂ → IsInSu K n u₃ →
        IsInSu K n v₁ → IsInSu K n v₂ → IsInSu K n v₃ →
        IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) →
        (∃ G Ginv : CMat K n,
          cMatMul K n Ginv G = cMatId K n ∧ cMatMul K n G Ginv = cMatId K n ∧
          cMatMul K n G u₁ = cMatMul K n v₁ G ∧
          cMatMul K n G u₂ = cMatMul K n v₂ G ∧
          cMatMul K n G u₃ = cMatMul K n v₃ G) →
        ∃ U : CMat K n,
          IsUnitary K n U ∧
          cMatMul K n U u₁ = cMatMul K n v₁ U ∧
          cMatMul K n U u₂ = cMatMul K n v₂ U ∧
          cMatMul K n U u₃ = cMatMul K n v₃ U)
    ∧
    (∀ (K : EuclideanField),
      (∃ G Ginv : CMat K 2,
        IsInSL2Complex K G ∧
        cMatMul K 2 Ginv G = cMatId K 2 ∧ cMatMul K 2 G Ginv = cMatId K 2 ∧
        cMatMul K 2 G (cMatOfReal K 2 (sl2E K)) =
          cMatMul K 2 (cMatNeg K 2 (cMatOfReal K 2 (sl2E K))) G) ∧
      (∀ G : RMat K 2,
        IsInSL2Real K G →
        rMatMul K 2 G (sl2E K) ≠ rMatMul K 2 (rMatNeg K 2 (sl2E K)) G))
    ∧
    (∀ (K : EuclideanField),
      ∃ (X₁ X₂ X₃ H E F : RMat K 3) (P Pinv : CMat K 3),
        rMatTrace K 3 X₁ = K.zero ∧ rMatTrace K 3 X₂ = K.zero ∧ rMatTrace K 3 X₃ = K.zero ∧
        rMatComm K 3 X₁ X₂ = X₃ ∧ rMatComm K 3 X₂ X₃ = X₁ ∧ rMatComm K 3 X₃ X₁ = X₂ ∧
        rMatTrace K 3 H = K.zero ∧ rMatTrace K 3 E = K.zero ∧ rMatTrace K 3 F = K.zero ∧
        rMatComm K 3 H E = rMatSmul K 3 (two K) E ∧
        rMatComm K 3 H F = rMatSmul K 3 (K.neg (two K)) F ∧
        rMatComm K 3 E F = H ∧
        E ≠ rMatZero K 3 ∧
        cMatMul K 3 Pinv P = cMatId K 3 ∧ cMatMul K 3 P Pinv = cMatId K 3 ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatSmul K 3 (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (cMatOfReal K 3 X₃)) P) =
          cMatOfReal K 3 H ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatAdd K 3 (cMatOfReal K 3 X₂) (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
          cMatOfReal K 3 E ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatAdd K 3 (cMatNeg K 3 (cMatOfReal K 3 X₂))
              (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
          cMatOfReal K 3 F) := by
  sorry

end OMA.S_mo_431471
