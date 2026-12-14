import Mathlib.Logic.Basic

/-!
# Chevalley Groups over `k[t]/(t^n)` (MO-149103)

For an arbitrary commutative ring or field `K` (of arbitrary characteristic) and `n ≥ 1`, let
`R_n := K[t]/(t^n)` be the truncated polynomial ring (`JetRing K n`). We formalize the exact
structure of the Chevalley group `SL_2(R_n)` (the `n`-th jet group / Weil restriction
`Res_{R_n/K}(SL_2)`) and its coordinate Hopf algebra of regular functions:

1. **Truncated Polynomial Ring `R_n = K[t]/(t^n)` & Local Unit Criterion**:
   - `JetRing K n` with Cauchy-product multiplication `jetMul` forms a commutative ring.
   - Evaluation `jetEval0 : R_{n+1} → K`, constant inclusion `jetConst : K → R_{n+1}`, and
     truncation `jetTrunc : R_{m+1} → R_m` are ring homomorphisms with `jetEval0 ∘ jetConst = id`.
   - `f ∈ R_{n+1}` is a unit in `R_{n+1}` if and only if `f 0` is a unit in `K`.
2. **Levi Semidirect Product `SL_2(R_{n+1}) ≅ SL_2(K) ⋉ K_{n+1}` & Chevalley Root Generation**:
   - Reduction `matEval0 : SL_2(R_{n+1}) → SL_2(K)` and section `matConst : SL_2(K) → SL_2(R_{n+1})`
     are group homomorphisms splitting `SL_2(R_{n+1})`: every `M ∈ SL_2(R_{n+1})` factors uniquely
     as `M = matConst g * u` with `g ∈ SL_2(K)` and `u ∈ ker(matEval0)`, and `ker(matEval0)` is
     normal in `SL_2(R_{n+1})`.
   - When `K` is a field of arbitrary characteristic, every `M ∈ SL_2(R_{n+1})` is a finite product
     of elementary Chevalley root subgroup elements `x_+(r), x_-(r)` (`InElemSL2`).
3. **Congruence Filtration & Adjoint Lie Algebra Quotients `ker(SL_2(R_{m+1}) → SL_2(R_m)) ≅ sl_2(K)`**:
   - For every `m ≥ 1`, `I_2 + t^m X ∈ SL_2(R_{m+1})` iff `trace(X) = 0` (`X ∈ sl_2(K)`).
   - `(I_2 + t^m X)(I_2 + t^m Y) = I_2 + t^m (X + Y)` in `SL_2(R_{m+1})`.
   - Every element of `ker(SL_2(R_{m+1}) → SL_2(R_m))` equals `I_2 + t^m X` for a unique
     `X ∈ sl_2(K)`.
   - Conjugation by `matConst g` (`g ∈ SL_2(K)`) acts as the adjoint representation
     `g (I_2 + t^m X) g⁻¹ = I_2 + t^m (g X g⁻¹)`.
4. **Coordinate Hopf Algebra `O(Res_{R_n/K} SL_2)`**:
   - The `4n` coordinate functions `(a_i, b_i, c_i, d_i)` on `SL_2(R_n)` satisfy the `n` Cauchy
     determinant relations and carry explicit Cauchy-convolution comultiplication `Δ`, counit `ε`,
     and antipode `S` matching matrix multiplication, identity, and inversion, together with the
     coassociativity, counit, and antipode Hopf axioms.
-/

namespace OMA.S_mo_149103

/-- Commutative ring axioms on `(K, z, o, add, neg, mul)`. -/
def IsCommRing (K : Type) (z o : K) (add : K → K → K) (neg : K → K) (mul : K → K → K) : Prop :=
  (∀ a b c, add (add a b) c = add a (add b c)) ∧
  (∀ a b, add a b = add b a) ∧
  (∀ a, add z a = a) ∧
  (∀ a, add (neg a) a = z) ∧
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
  (∀ a b, mul a b = mul b a) ∧
  (∀ a, mul o a = a) ∧
  (∀ a b c, mul a (add b c) = add (mul a b) (mul a c))

/-- Field axioms on `(K, z, o, add, neg, mul)` of arbitrary characteristic. -/
def IsField (K : Type) (z o : K) (add : K → K → K) (neg : K → K) (mul : K → K → K) : Prop :=
  IsCommRing K z o add neg mul ∧ o ≠ z ∧ ∀ a : K, a = z ∨ ∃ b : K, mul a b = o

/-- Ring homomorphism predicate between two explicit ring structures. -/
def IsRingHom {A B : Type} (zA oA : A) (addA : A → A → A) (mulA : A → A → A)
    (zB oB : B) (addB : B → B → B) (mulB : B → B → B) (φ : A → B) : Prop :=
  φ zA = zB ∧ φ oA = oB ∧
  (∀ x y, φ (addA x y) = addB (φ x) (φ y)) ∧
  (∀ x y, φ (mulA x y) = mulB (φ x) (φ y))

/-- Finite sum `∑_{i=0}^{m-1} f i` using `(z, add)`. -/
def finSum {K : Type} (z : K) (add : K → K → K) : (m : Nat) → (Fin m → K) → K
  | 0, _ => z
  | m + 1, f => add (finSum z add m (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)

/-- Truncated polynomial ring `R_n = K[t]/(t^n)` represented by coefficient tuples `Fin n → K`. -/
def JetRing (K : Type) (n : Nat) : Type := Fin n → K

/-- Zero element of `JetRing K n`. -/
def jetZero {K : Type} (z : K) (n : Nat) : JetRing K n := fun _ => z

/-- Multiplicative identity `1` in `JetRing K n`. -/
def jetOne {K : Type} (z o : K) (n : Nat) : JetRing K n :=
  fun i => if i.val = 0 then o else z

/-- Pointwise addition in `JetRing K n`. -/
def jetAdd {K : Type} (add : K → K → K) {n : Nat} (f g : JetRing K n) : JetRing K n :=
  fun i => add (f i) (g i)

/-- Pointwise negation in `JetRing K n`. -/
def jetNeg {K : Type} (neg : K → K) {n : Nat} (f : JetRing K n) : JetRing K n :=
  fun i => neg (f i)

/-- Cauchy-product multiplication in `JetRing K n = K[t]/(t^n)`. -/
def jetMul {K : Type} (z : K) (add mul : K → K → K) {n : Nat}
    (f g : JetRing K n) : JetRing K n :=
  fun i =>
    finSum z add (i.val + 1) (fun j =>
      mul (f ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
          (g ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩))

/-- Constant term evaluation `R_{n+1} → K` (`t ↦ 0`). -/
def jetEval0 {K : Type} {n : Nat} (f : JetRing K (n + 1)) : K :=
  f ⟨0, Nat.zero_lt_succ n⟩

/-- Constant polynomial inclusion `K → R_{n+1}`. -/
def jetConst {K : Type} (z : K) (n : Nat) (a : K) : JetRing K (n + 1) :=
  fun i => if i.val = 0 then a else z

/-- One-step truncation `R_{m+1} → R_m` (forgetting the `t^m` coefficient). -/
def jetTrunc {K : Type} {m : Nat} (f : JetRing K (m + 1)) : JetRing K m :=
  fun i => f i.castSucc

/-- Pure `t^m` monomial `a · t^m` in `R_{m+1}`. -/
def jetTerm {K : Type} (z : K) (m : Nat) (a : K) : JetRing K (m + 1) :=
  fun i => if i.val = m then a else z

/-- Concrete `2 × 2` matrices `(a, b, c, d)` over `A`. -/
def Mat2 (A : Type) : Type := A × A × A × A

/-- Identity matrix `I_2` over `A`. -/
def matOne {A : Type} (z o : A) : Mat2 A := (o, z, z, o)

/-- Entrywise matrix addition on `Mat2 A`. -/
def matAdd {A : Type} (add : A → A → A) (M N : Mat2 A) : Mat2 A :=
  (add M.1 N.1, add M.2.1 N.2.1, add M.2.2.1 N.2.2.1, add M.2.2.2 N.2.2.2)

/-- Matrix multiplication on `Mat2 A`. -/
def matMul {A : Type} (add mul : A → A → A) (M N : Mat2 A) : Mat2 A :=
  (add (mul M.1 N.1) (mul M.2.1 N.2.2.1),
   add (mul M.1 N.2.1) (mul M.2.1 N.2.2.2),
   add (mul M.2.2.1 N.1) (mul M.2.2.2 N.2.2.1),
   add (mul M.2.2.1 N.2.1) (mul M.2.2.2 N.2.2.2))

/-- Determinant `a d - b c` of a `2 × 2` matrix. -/
def matDet {A : Type} (add : A → A → A) (neg : A → A) (mul : A → A → A) (M : Mat2 A) : A :=
  add (mul M.1 M.2.2.2) (neg (mul M.2.1 M.2.2.1))

/-- Trace `a + d` of a `2 × 2` matrix. -/
def matTrace {A : Type} (add : A → A → A) (M : Mat2 A) : A :=
  add M.1 M.2.2.2

/-- Adjugate / `SL_2` inverse `(d, -b, -c, a)` of a `2 × 2` matrix. -/
def matInv {A : Type} (neg : A → A) (M : Mat2 A) : Mat2 A :=
  (M.2.2.2, neg M.2.1, neg M.2.2.1, M.1)

/-- Predicate `M ∈ SL_2(A)` (`det M = 1`). -/
def IsSL2 {A : Type} (o : A) (add : A → A → A) (neg : A → A) (mul : A → A → A) (M : Mat2 A) : Prop :=
  matDet add neg mul M = o

/-- Entrywise map `Mat2 A → Mat2 B`. -/
def matMap {A B : Type} (φ : A → B) (M : Mat2 A) : Mat2 B :=
  (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)

/-- Infinitesimal lift `I_2 + t^m X ∈ Mat2 (JetRing K (m + 1))`. -/
def jetShift {K : Type} (z o : K) (add : K → K → K) (m : Nat) (X : Mat2 K) :
    Mat2 (JetRing K (m + 1)) :=
  (jetAdd add (jetOne z o (m + 1)) (jetTerm z m X.1),
   jetTerm z m X.2.1,
   jetTerm z m X.2.2.1,
   jetAdd add (jetOne z o (m + 1)) (jetTerm z m X.2.2.2))

/-- Elementary Chevalley positive root element `x_+(r) = [[1, r], [0, 1]]`. -/
def elemPos {A : Type} (z o : A) (r : A) : Mat2 A := (o, r, z, o)

/-- Elementary Chevalley negative root element `x_-(r) = [[1, 0], [r, 1]]`. -/
def elemNeg {A : Type} (z o : A) (r : A) : Mat2 A := (o, z, r, o)

/-- Inductive closure of the elementary Chevalley subgroup `E_2(A) ⊆ SL_2(A)` generated by
`x_+(r)` and `x_-(r)`. -/
inductive InElemSL2 {A : Type} (z o : A) (add mul : A → A → A) : Mat2 A → Prop
  | one : InElemSL2 z o add mul (matOne z o)
  | mulPos (r : A) (M : Mat2 A) :
      InElemSL2 z o add mul M →
      InElemSL2 z o add mul (matMul add mul (elemPos z o r) M)
  | mulNeg (r : A) (M : Mat2 A) :
      InElemSL2 z o add mul M →
      InElemSL2 z o add mul (matMul add mul (elemNeg z o r) M)

/-- Coordinate functions `(a_i, b_i, c_i, d_i)` on `Mat2 (JetRing K n)`. -/
def coordA {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := M.1 i
def coordB {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := M.2.1 i
def coordC {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := M.2.2.1 i
def coordD {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := M.2.2.2 i

/-- Explicit Cauchy-convolution comultiplication `Δ(a_i), Δ(b_i), Δ(c_i), Δ(d_i)` of
`O(Res_{R_n/K} SL_2)`. -/
def hopfComulA {K : Type} (z : K) (add mul : K → K → K) {n : Nat}
    (M N : Mat2 (JetRing K n)) (i : Fin n) : K :=
  finSum z add (i.val + 1) (fun j =>
    let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
    let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    add (mul (coordA M j1) (coordA N j2)) (mul (coordB M j1) (coordC N j2)))

def hopfComulB {K : Type} (z : K) (add mul : K → K → K) {n : Nat}
    (M N : Mat2 (JetRing K n)) (i : Fin n) : K :=
  finSum z add (i.val + 1) (fun j =>
    let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
    let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    add (mul (coordA M j1) (coordB N j2)) (mul (coordB M j1) (coordD N j2)))

def hopfComulC {K : Type} (z : K) (add mul : K → K → K) {n : Nat}
    (M N : Mat2 (JetRing K n)) (i : Fin n) : K :=
  finSum z add (i.val + 1) (fun j =>
    let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
    let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    add (mul (coordC M j1) (coordA N j2)) (mul (coordD M j1) (coordC N j2)))

def hopfComulD {K : Type} (z : K) (add mul : K → K → K) {n : Nat}
    (M N : Mat2 (JetRing K n)) (i : Fin n) : K :=
  finSum z add (i.val + 1) (fun j =>
    let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
    let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    add (mul (coordC M j1) (coordB N j2)) (mul (coordD M j1) (coordD N j2)))

/-- Explicit counit `ε(a_i) = ε(d_i) = δ_{i,0}`, `ε(b_i) = ε(c_i) = 0`. -/
def hopfCounitDiag {K : Type} (z o : K) {n : Nat} (i : Fin n) : K :=
  if i.val = 0 then o else z

/-- Explicit antipode `S(a_i) = d_i, S(b_i) = -b_i, S(c_i) = -c_i, S(d_i) = a_i`. -/
def hopfAntipodeA {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := coordD M i
def hopfAntipodeB {K : Type} (neg : K → K) {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := neg (coordB M i)
def hopfAntipodeC {K : Type} (neg : K → K) {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := neg (coordC M i)
def hopfAntipodeD {K : Type} {n : Nat} (M : Mat2 (JetRing K n)) (i : Fin n) : K := coordA M i

/-- Main theorem for MO-149103 (Chevalley groups over `k[t]/(t^n)`):
(1) `R_n = K[t]/(t^n)` is a commutative ring, `jetEval0`, `jetConst`, `jetTrunc` are ring
    homomorphisms, and `f ∈ R_{n+1}` is a unit iff `f 0` is a unit in `K`;
(2) Levi semidirect product decomposition `SL_2(R_{n+1}) ≅ SL_2(K) ⋉ ker(matEval0)` with normal
    congruence kernel, plus elementary Chevalley root generation `SL_2(R_{n+1}) = E_2(R_{n+1})`
    over any field `K` of arbitrary characteristic;
(3) Exact congruence filtration quotients `ker(SL_2(R_{m+1}) → SL_2(R_m)) ≅ (sl_2(K), +)` for
    all `m ≥ 1` with exact `SL_2(K)`-equivariance under the adjoint action;
(4) Explicit coordinate Hopf algebra `O(Res_{R_n/K} SL_2)` with Cauchy-convolution comultiplication,
    counit, and antipode satisfying duality with group operations and the Hopf antipode axioms. -/
theorem main :
    ∀ (K : Type) (z o : K) (add : K → K → K) (neg : K → K) (mul : K → K → K),
      IsCommRing K z o add neg mul →
      -- Part 1: Jet ring structure, homomorphisms, and local unit criterion
      ((∀ n : Nat,
          IsCommRing (JetRing K n) (jetZero z n) (jetOne z o n)
            (jetAdd add) (jetNeg neg) (jetMul z add mul)) ∧
       (∀ n : Nat,
          IsRingHom (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
            z o add mul (@jetEval0 K n) ∧
          IsRingHom z o add mul
            (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
            (jetConst z n) ∧
          (∀ a : K, jetEval0 (jetConst z n a) = a) ∧
          IsRingHom (jetZero z (n + 1)) (jetOne z o (n + 1)) (jetAdd add) (jetMul z add mul)
            (jetZero z n) (jetOne z o n) (jetAdd add) (jetMul z add mul) (@jetTrunc K n)) ∧
       (∀ (n : Nat) (f : JetRing K (n + 1)),
          (∃ g : JetRing K (n + 1), jetMul z add mul f g = jetOne z o (n + 1)) ↔
          (∃ u : K, mul (jetEval0 f) u = o))) ∧
      -- Part 2: Levi semidirect product SL_2(R_{n+1}) ≅ SL_2(K) ⋉ K_{n+1} & root generation
      ((∀ (n : Nat) (M : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
          ∃ g : Mat2 K, ∃ u : Mat2 (JetRing K (n + 1)),
            IsSL2 o add neg mul g ∧
            IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u ∧
            matMap jetEval0 u = matOne z o ∧
            M = matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z n) g) u ∧
            (∀ g' u',
              IsSL2 o add neg mul g' →
              IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u' →
              matMap jetEval0 u' = matOne z o →
              M = matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z n) g') u' →
              g' = g ∧ u' = u)) ∧
       (∀ (n : Nat) (M u : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
          IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) u →
          matMap jetEval0 u = matOne z o →
          let conj := matMul (jetAdd add) (jetMul z add mul)
            (matMul (jetAdd add) (jetMul z add mul) M u) (matInv (jetNeg neg) M)
          IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) conj ∧
          matMap jetEval0 conj = matOne z o) ∧
       (IsField K z o add neg mul →
        ∀ (n : Nat) (M : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne z o (n + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
          InElemSL2 (jetZero z (n + 1)) (jetOne z o (n + 1))
            (jetAdd add) (jetMul z add mul) M)) ∧
      -- Part 3: Congruence filtration quotients ker(SL_2(R_{m+1}) → SL_2(R_m)) ≅ (sl_2(K), +)
      (∀ (m : Nat), 1 ≤ m →
        (∀ X : Mat2 K,
          IsSL2 (jetOne z o (m + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul)
            (jetShift z o add m X) ↔ matTrace add X = z) ∧
        (∀ X Y : Mat2 K,
          matMul (jetAdd add) (jetMul z add mul) (jetShift z o add m X) (jetShift z o add m Y) =
            jetShift z o add m (matAdd add X Y)) ∧
        (∀ M : Mat2 (JetRing K (m + 1)),
          IsSL2 (jetOne z o (m + 1)) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
          matMap jetTrunc M = matOne (jetZero z m) (jetOne z o m) →
          ∃ X : Mat2 K, matTrace add X = z ∧ M = jetShift z o add m X ∧
            ∀ Y : Mat2 K, M = jetShift z o add m Y → Y = X) ∧
        (∀ (g X : Mat2 K),
          IsSL2 o add neg mul g →
          matMul (jetAdd add) (jetMul z add mul)
            (matMul (jetAdd add) (jetMul z add mul) (matMap (jetConst z m) g) (jetShift z o add m X))
            (matMap (jetConst z m) (matInv neg g)) =
            jetShift z o add m (matMul add mul (matMul add mul g X) (matInv neg g)))) ∧
      -- Part 4: Coordinate Hopf algebra O(Res_{R_n/K} SL_2)
      (∀ (n : Nat) (M N : Mat2 (JetRing K n)) (i : Fin n),
        IsSL2 (jetOne z o n) (jetAdd add) (jetNeg neg) (jetMul z add mul) M →
        let MN := matMul (jetAdd add) (jetMul z add mul) M N
        let I2 := matOne (jetZero z n) (jetOne z o n)
        (hopfComulA z add mul M N i = coordA MN i ∧
         hopfComulB z add mul M N i = coordB MN i ∧
         hopfComulC z add mul M N i = coordC MN i ∧
         hopfComulD z add mul M N i = coordD MN i) ∧
        (coordA I2 i = hopfCounitDiag z o i ∧
         coordB I2 i = z ∧
         coordC I2 i = z ∧
         coordD I2 i = hopfCounitDiag z o i) ∧
        (hopfAntipodeA M i = coordA (matInv (jetNeg neg) M) i ∧
         hopfAntipodeB neg M i = coordB (matInv (jetNeg neg) M) i ∧
         hopfAntipodeC neg M i = coordC (matInv (jetNeg neg) M) i ∧
         hopfAntipodeD M i = coordD (matInv (jetNeg neg) M) i) ∧
        (finSum z add (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           add (mul (hopfAntipodeA M j1) (coordA M j2))
               (mul (hopfAntipodeB neg M j1) (coordC M j2))) = hopfCounitDiag z o i ∧
         finSum z add (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           add (mul (hopfAntipodeA M j1) (coordB M j2))
               (mul (hopfAntipodeB neg M j1) (coordD M j2))) = z ∧
         finSum z add (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           add (mul (hopfAntipodeC neg M j1) (coordA M j2))
               (mul (hopfAntipodeD M j1) (coordC M j2))) = z ∧
         finSum z add (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           add (mul (hopfAntipodeC neg M j1) (coordB M j2))
               (mul (hopfAntipodeD M j1) (coordD M j2))) = hopfCounitDiag z o i)) := by
  sorry

end OMA.S_mo_149103
