import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_487417

/-!
# Complex Traces in Positive Characteristic: Universal Grothendieck Ring Meaning of the Brauer Trace (`mo-487417`)

Let `k` be an algebraically closed field of prime characteristic `p`, and let `A` be a
characteristic-zero integral domain equipped with a ring homomorphism `star : A → k` whose
restriction to the group `U_{p'} = {ξ ∈ A | ∃ m ≠ 0, ¬ (p ∣ m) ∧ ξ^m = 1}` of prime-to-`p`
roots of unity is a bijection onto `kˣ`.

The MathOverflow question asks for the deeper meaning of the Brauer trace `BTr : GL_n(k) → A`
defined by summing the unique `U_{p'}`-lifts of the eigenvalues of `M ∈ GL_n(k)`.

The canonical algebraic perspective is via the Grothendieck ring `K₀(Aut_k) ≅ ℤ[kˣ]` of
finite-dimensional `k`-vector spaces equipped with an automorphism:
1. The universal class map `cls : GL_n(k) → ℤ[kˣ]` (sending `M` to the formal sum of its
   eigenvalues with algebraic multiplicity) is a trace-like invariant (conjugacy-invariant,
   block-upper-triangular additive, Kronecker tensor-multiplicative, and normalized), and
   every trace-like invariant `f : GL_n(k) → R` into any commutative ring `R` factors uniquely
   through `cls` via a ring homomorphism `Φ : ℤ[kˣ] → R`.
2. The Brauer trace `BTr : GL_n(k) → A` is the unique trace-like invariant induced by the
   multiplicative lift `kˣ → U_{p'} ⊆ Aˣ`; it automatically satisfies all five properties
   (conjugacy invariance, block-upper-triangular additivity, Kronecker tensor multiplicativity,
   reduction `(BTr M)* = Tr M`, and `BTr (I_n) = n`), plus explicit eigenvalue-lift power sums.
3. The ordinary trace `Tr : GL_n(k) → k` is the specialization induced by `id : kˣ → kˣ`,
   fitting into the commutative reduction triangle `star ∘ Φ_B = Φ_Tr` on `ℤ[kˣ]`.
4. Over characteristic zero, Brauer power sums `BTr (M^m)` (`m ≥ 0`) completely determine the
   Grothendieck class `cls M ∈ ℤ[kˣ]` (exact eigenvalue multiset), whereas in characteristic
   `p > 0` ordinary trace power sums collapse (`I_1` and `I_{p+1}` have identical `Tr(M^m)`
   for all `m` yet distinct `cls` and distinct `BTr`).
-/

/-! ## 1. Finite Sums, Matrices, and `GL_n(k)` -/

def finSum {k : Type} [Field k] : ∀ {n : Nat}, (Fin n → k) → k
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

abbrev Mat (k : Type) (n : Nat) := Fin n → Fin n → k

def matOne {k : Type} [Field k] (n : Nat) : Mat k n :=
  fun i j => if i = j then 1 else 0

def matMul {k : Type} [Field k] {n : Nat} (A B : Mat k n) : Mat k n :=
  fun i j => finSum (fun t => A i t * B t j)

def matTrace {k : Type} [Field k] {n : Nat} (A : Mat k n) : k :=
  finSum (fun i => A i i)

def matPow {k : Type} [Field k] {n : Nat} (A : Mat k n) : Nat → Mat k n
  | 0 => matOne n
  | m + 1 => matMul A (matPow A m)

def IsUpperTri {k : Type} [Field k] {n : Nat} (M : Mat k n) : Prop :=
  ∀ i j : Fin n, j.val < i.val → M i j = 0

def matBlockUpper {k : Type} [Field k] {m n : Nat}
    (A : Mat k m) (C : Fin m → Fin n → k) (B : Mat k n) : Mat k (m + n) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        C ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else
      if j.val < m then
        0
      else
        B ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

def matKron {k : Type} [Field k] {m n : Nat} (A : Mat k m) (B : Mat k n) : Mat k (m * n) :=
  fun i j =>
    if hn : 0 < n then
      A ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩
        ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m n))⟩ *
      B ⟨i.val % n, Nat.mod_lt i.val hn⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩
    else
      0

structure GLMat (k : Type) [Field k] (n : Nat) where
  val : Mat k n
  inv : Mat k n
  mul_inv : matMul val inv = matOne n
  inv_mul : matMul inv val = matOne n

/-! ## 2. Polynomials and Algebraic Closure -/

abbrev Poly (k : Type) := List k

def Poly.eval {k : Type} [Field k] : Poly k → k → k
  | [], _ => 0
  | c :: cs, x => c + x * Poly.eval cs x

def Poly.IsNonConst {k : Type} [Field k] (p : Poly k) : Prop :=
  ∃ i : Nat, 1 ≤ i ∧ p.getD i 0 ≠ 0

def IsAlgClosedField (k : Type) [Field k] : Prop :=
  ∀ p : Poly k, Poly.IsNonConst p → ∃ r : k, Poly.eval p r = 0

/-! ## 3. Arithmetic & Ring Homomorphism Predicates -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

def IsCharZeroDomain (A : Type) [CommRing A] : Prop :=
  (∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) ∧
  (∀ n : Nat, n ≠ 0 → (n : A) ≠ 0)

def IsRingHom {A B : Type} [CommRing A] [CommRing B] (f : A → B) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧
  (∀ x y : A, f (x + y) = f x + f y) ∧
  (∀ x y : A, f (x * y) = f x * f y)

def IsPrimeToPRootOfUnity {A : Type} [CommRing A] (p : Nat) (ξ : A) : Prop :=
  ∃ m : Nat, m ≠ 0 ∧ ¬ (p ∣ m) ∧ ξ ^ m = 1

/-! ## 4. The Integral Group Ring `ℤ[kˣ]` -/

abbrev GroupRingZ (k : Type) := List (k × Int)

def GroupRingZ.coeff {k : Type} [Field k] [DecidableEq k] (L : GroupRingZ k) (x : k) : Int :=
  if x = 0 then 0
  else L.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) 0

def GroupRingZ.Eq {k : Type} [Field k] [DecidableEq k] (L₁ L₂ : GroupRingZ k) : Prop :=
  ∀ x : k, GroupRingZ.coeff L₁ x = GroupRingZ.coeff L₂ x

def GroupRingZ.zero {k : Type} : GroupRingZ k := []

def GroupRingZ.one {k : Type} [Field k] : GroupRingZ k := [(1, 1)]

def GroupRingZ.single {k : Type} (c : k) : GroupRingZ k := [(c, 1)]

def GroupRingZ.add {k : Type} (L₁ L₂ : GroupRingZ k) : GroupRingZ k := L₁ ++ L₂

def GroupRingZ.neg {k : Type} (L : GroupRingZ k) : GroupRingZ k :=
  L.map (fun p => (p.1, -p.2))

def GroupRingZ.mul {k : Type} [Field k] (L₁ L₂ : GroupRingZ k) : GroupRingZ k :=
  L₁.flatMap (fun p => L₂.map (fun q => (p.1 * q.1, p.2 * q.2)))

def IsGRHom {k : Type} [Field k] [DecidableEq k] {R : Type} [CommRing R]
    (Φ : GroupRingZ k → R) : Prop :=
  (∀ x y : GroupRingZ k, GroupRingZ.Eq x y → Φ x = Φ y) ∧
  Φ GroupRingZ.zero = 0 ∧
  Φ GroupRingZ.one = 1 ∧
  (∀ x y : GroupRingZ k, Φ (GroupRingZ.add x y) = Φ x + Φ y) ∧
  (∀ x : GroupRingZ k, Φ (GroupRingZ.neg x) = -(Φ x)) ∧
  (∀ x y : GroupRingZ k, Φ (GroupRingZ.mul x y) = Φ x * Φ y)

/-! ## 5. Trace-Like Invariants on `GL_n(k)` -/

def IsGRTraceInvariant {k : Type} [Field k] [DecidableEq k]
    (f : ∀ {n : Nat}, GLMat k n → GroupRingZ k) : Prop :=
  (∀ {n : Nat} (B A M : GLMat k n),
    M.val = matMul B.inv (matMul A.val B.val) → GroupRingZ.Eq (f M) (f A)) ∧
  (∀ {m n : Nat} (A : GLMat k m) (C : Fin m → Fin n → k) (B : GLMat k n) (M : GLMat k (m + n)),
    M.val = matBlockUpper A.val C B.val → GroupRingZ.Eq (f M) (GroupRingZ.add (f A) (f B))) ∧
  (∀ {m n : Nat} (A : GLMat k m) (B : GLMat k n) (M : GLMat k (m * n)),
    M.val = matKron A.val B.val → GroupRingZ.Eq (f M) (GroupRingZ.mul (f A) (f B))) ∧
  (∀ (I : GLMat k 1), I.val = matOne 1 → GroupRingZ.Eq (f I) GroupRingZ.one)

def IsTraceInvariant {k : Type} [Field k] {R : Type} [CommRing R]
    (f : ∀ {n : Nat}, GLMat k n → R) : Prop :=
  (∀ {n : Nat} (B A M : GLMat k n),
    M.val = matMul B.inv (matMul A.val B.val) → f M = f A) ∧
  (∀ {m n : Nat} (A : GLMat k m) (C : Fin m → Fin n → k) (B : GLMat k n) (M : GLMat k (m + n)),
    M.val = matBlockUpper A.val C B.val → f M = f A + f B) ∧
  (∀ {m n : Nat} (A : GLMat k m) (B : GLMat k n) (M : GLMat k (m * n)),
    M.val = matKron A.val B.val → f M = f A * f B) ∧
  (∀ (I : GLMat k 1), I.val = matOne 1 → f I = 1)

def diagClass {k : Type} : ∀ {n : Nat}, (Fin n → k) → GroupRingZ k
  | 0, _ => GroupRingZ.zero
  | _ + 1, d => GroupRingZ.add (GroupRingZ.single (d 0)) (diagClass (fun i => d i.succ))

def finSumR {R : Type} [CommRing R] : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumR (fun i => f i.succ)

/-! ## 6. Main Theorem (`mo-487417`) -/

theorem main : ∀ (k : Type) [Field k] [DecidableEq k],
    IsAlgClosedField k →
    ∀ (A : Type) [CommRing A],
    IsCharZeroDomain A →
    ∀ (p : Nat), IsPrimeNat p → (p : k) = 0 →
    ∀ (star : A → k), IsRingHom star →
    (∀ x : k, x ≠ 0 → ∃ ξ : A, (IsPrimeToPRootOfUnity p ξ ∧ star ξ = x) ∧
      ∀ ξ' : A, IsPrimeToPRootOfUnity p ξ' → star ξ' = x → ξ' = ξ) →
    ∃ (cls : ∀ {n : Nat}, GLMat k n → GroupRingZ k)
      (BTr : ∀ {n : Nat}, GLMat k n → A)
      (Φ_B : GroupRingZ k → A)
      (Φ_Tr : GroupRingZ k → k),
      -- (1) Universal Grothendieck ring K₀(Aut_k) ≅ ℤ[kˣ]:
      -- cls is a trace-like invariant sending every invertible matrix to the formal sum
      -- of its eigenvalues (diagonal of any upper-triangular conjugate), and every
      -- trace-like invariant into any commutative ring R factors uniquely through cls.
      IsGRTraceInvariant cls ∧
      (∀ (M : GLMat k 1), GroupRingZ.Eq (cls M) (GroupRingZ.single (M.val 0 0))) ∧
      (∀ {n : Nat} (M : GLMat k n),
        ∃ (T P : GLMat k n), IsUpperTri T.val ∧ matMul P.val T.val = matMul M.val P.val ∧
          GroupRingZ.Eq (cls M) (diagClass (fun i => T.val i i))) ∧
      (∀ (R : Type) [CommRing R] (f : ∀ {n : Nat}, GLMat k n → R),
        IsTraceInvariant f →
        (∃ (Φ : GroupRingZ k → R), (IsGRHom Φ ∧ ∀ {n : Nat} (M : GLMat k n), Φ (cls M) = f M) ∧
          ∀ (Ψ : GroupRingZ k → R), IsGRHom Ψ → (∀ {n : Nat} (M : GLMat k n), Ψ (cls M) = f M) →
            ∀ z : GroupRingZ k, Ψ z = Φ z)) ∧
      -- (2) The Brauer trace as the canonical ring homomorphism Φ_B : ℤ[kˣ] → A
      -- with all five defining properties plus explicit eigenvalue-lift power sums.
      IsGRHom Φ_B ∧
      (∀ {n : Nat} (M : GLMat k n), Φ_B (cls M) = BTr M) ∧
      IsTraceInvariant BTr ∧
      (∀ {n : Nat} (M : GLMat k n), star (BTr M) = matTrace M.val) ∧
      (∀ {n : Nat} (I : GLMat k n), I.val = matOne n → BTr I = (n : A)) ∧
      (∀ {n : Nat} (M T P : GLMat k n),
        IsUpperTri T.val → matMul P.val T.val = matMul M.val P.val →
        ∃ ξ : Fin n → A,
          (∀ i : Fin n, IsPrimeToPRootOfUnity p (ξ i) ∧ star (ξ i) = T.val i i) ∧
          (∀ (m : Nat) (Q : GLMat k n), Q.val = matPow M.val m →
            BTr Q = finSumR (fun i => (ξ i) ^ m))) ∧
      -- (3) Ordinary trace as the specialization Φ_Tr : ℤ[kˣ] → k and commutative reduction triangle.
      IsGRHom Φ_Tr ∧
      (∀ {n : Nat} (M : GLMat k n), Φ_Tr (cls M) = matTrace M.val) ∧
      (∀ z : GroupRingZ k, star (Φ_B z) = Φ_Tr z) ∧
      -- (4) Strict refinement over characteristic p > 0:
      -- (a) Brauer power sums determine the Grothendieck class cls M ∈ ℤ[kˣ] completely;
      -- (b) Ordinary trace power sums collapse in characteristic p > 0 (I₁ vs I_{p+1}).
      (∀ {n₁ n₂ : Nat} (M₁ : GLMat k n₁) (M₂ : GLMat k n₂),
        GroupRingZ.Eq (cls M₁) (cls M₂) ↔
        ∀ (m : Nat) (Q₁ : GLMat k n₁) (Q₂ : GLMat k n₂),
          Q₁.val = matPow M₁.val m → Q₂.val = matPow M₂.val m → BTr Q₁ = BTr Q₂) ∧
      (∃ (I₁ : GLMat k 1) (I₂ : GLMat k (p + 1)),
        I₁.val = matOne 1 ∧ I₂.val = matOne (p + 1) ∧
        (∀ m : Nat, matTrace (matPow I₁.val m) = matTrace (matPow I₂.val m)) ∧
        ¬ GroupRingZ.Eq (cls I₁) (cls I₂) ∧ BTr I₁ ≠ BTr I₂) := by
  sorry

end OMA.S_mo_487417
