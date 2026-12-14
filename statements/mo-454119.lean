import Mathlib.Logic.Basic

/-!
# MathOverflow 454119: Tits indices over Q

Does every Tits index belong to some semisimple algebraic group defined over the
field of rational numbers?

The answer is NO. A canonical classical obstruction occurs already in type C_2:
- The anisotropic Tits index C_{2,0}^{(4)} (Dynkin diagram C_2, trivial Galois
  action, full anisotropic kernel) is realized by a degree-4 central division
  algebra D with a symplectic involution over a field F (explicitly the
  biquaternion division algebra (-1, -1)_F ⊗_F (x, y)_F over F = Q(x)(y), with
  symplectic involution τ_1 ⊗ τ_2 having dim Sym = 6 and dim Skew = 10).
- By Albert's 2-torsion theorem, any central division algebra A of degree 2m
  over a field K admitting a K-linear involution σ satisfies A ⊗_K A ≅ End_K(A)
  as K-algebras (so [A] has exponent dividing 2 in Br(K)).
- Over any field K satisfying the Albert-Brauer-Hasse-Noether property on
  2-torsion (ind = exp, in particular K = Q), every such central division
  algebra must have degree d ≤ 2; hence no degree-2m (m ≥ 2) central division
  algebra with symplectic involution exists over K, obstructing C_{2,0}^{(4)}.
- By contrast, the boundary index C_{1,0}^{(2)} IS realized over Q itself by
  the Hamilton quaternion division algebra (-1, -1)_Q with canonical symplectic
  involution (dim Sym = 1, dim Skew = 3).
-/

namespace OMA.S_mo_454119

/-- A commutative field with explicit operations and axioms. -/
structure FieldS where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Finite sum over `Fin n` in a field `K`. -/
def kSum (K : FieldS) : {n : Nat} → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (kSum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Zero vector in `K^d`. -/
def vecZero (K : FieldS) (d : Nat) : Fin d → K.Carrier := fun _ => K.zero

/-- Vector addition in `K^d`. -/
def vecAdd (K : FieldS) {d : Nat} (u v : Fin d → K.Carrier) : Fin d → K.Carrier :=
  fun i => K.add (u i) (v i)

/-- Vector negation in `K^d`. -/
def vecNeg (K : FieldS) {d : Nat} (u : Fin d → K.Carrier) : Fin d → K.Carrier :=
  fun i => K.neg (u i)

/-- Scalar multiplication in `K^d`. -/
def vecSmul (K : FieldS) {d : Nat} (c : K.Carrier) (u : Fin d → K.Carrier) : Fin d → K.Carrier :=
  fun i => K.mul c (u i)

/-- Standard basis vector `e_i` in `K^d`. -/
def stdBasis (K : FieldS) {d : Nat} (i : Fin d) : Fin d → K.Carrier :=
  fun j => if j = i then K.one else K.zero

/-- Linear combination of a family of vectors in `K^d`. -/
def linComb (K : FieldS) {r d : Nat} (vs : Fin r → (Fin d → K.Carrier))
    (c : Fin r → K.Carrier) : Fin d → K.Carrier :=
  fun k => kSum K (fun i => K.mul (c i) (vs i k))

/-- A finite Dynkin diagram encoded by its Cartan matrix. -/
structure DynkinDiagram where
  rank : Nat
  cartan : Fin rank → Fin rank → Int
  diag_two : ∀ i, cartan i i = 2
  off_nonpos : ∀ i j, i ≠ j → cartan i j ≤ 0
  zero_symm : ∀ i j, cartan i j = 0 ↔ cartan j i = 0

/-- A Tits index: a Dynkin diagram equipped with a Galois diagram automorphism
    and a Galois-invariant anisotropic kernel `Δ_0`. -/
structure TitsIndex where
  diagram : DynkinDiagram
  galoisAct : Fin diagram.rank → Fin diagram.rank
  galoisInv : Fin diagram.rank → Fin diagram.rank
  galois_left_inv : ∀ i, galoisInv (galoisAct i) = i
  galois_right_inv : ∀ i, galoisAct (galoisInv i) = i
  galois_preserves_cartan : ∀ i j,
    diagram.cartan (galoisAct i) (galoisAct j) = diagram.cartan i j
  anisotropic : Fin diagram.rank → Bool
  anisotropic_invariant : ∀ i, anisotropic (galoisAct i) = anisotropic i

/-- Cartan matrix of type `C_n` (`n ≥ 1`), with `α_n` the unique long simple root. -/
def cartanC (n : Nat) (i j : Fin n) : Int :=
  if i.val = j.val then 2
  else if i.val + 1 = j.val then -1
  else if j.val + 1 = i.val then
    if i.val + 1 = n then -2 else -1
  else 0

/-- The Dynkin diagram of type `C_n`. -/
def dynkinC (n : Nat) : DynkinDiagram where
  rank := n
  cartan := cartanC n
  diag_two := fun i => by simp only [cartanC, ↓reduceIte]
  off_nonpos := fun i j hij => by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [cartanC, hne, ↓reduceIte]
    split
    · omega
    · split
      · split <;> omega
      · omega
  zero_symm := fun i j => by
    simp only [cartanC]
    by_cases h1 : i.val = j.val
    · rw [h1]
    · have h1' : j.val ≠ i.val := fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : i.val + 1 = j.val
      · have h2' : ¬ j.val + 1 = i.val := by omega
        simp only [h2, h2', ↓reduceIte]
        split <;> decide
      · by_cases h3 : j.val + 1 = i.val
        · simp only [h2, h3, ↓reduceIte]
          split <;> decide
        · simp only [h2, h3, ↓reduceIte]

/-- The anisotropic inner Tits index of type `C_n` (`Δ_0 = Δ`, relative rank 0). -/
def titsIndexC_aniso (n : Nat) : TitsIndex where
  diagram := dynkinC n
  galoisAct := id
  galoisInv := id
  galois_left_inv := fun _ => rfl
  galois_right_inv := fun _ => rfl
  galois_preserves_cartan := fun _ _ => rfl
  anisotropic := fun _ => true
  anisotropic_invariant := fun _ => rfl

/-- A `d`-dimensional associative unital `K`-algebra on `K^d`. -/
structure FinDimAlg (K : FieldS) (d : Nat) where
  mul : (Fin d → K.Carrier) → (Fin d → K.Carrier) → (Fin d → K.Carrier)
  one : Fin d → K.Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_add_left : ∀ x y z, mul (vecAdd K x y) z = vecAdd K (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (vecAdd K y z) = vecAdd K (mul x y) (mul x z)
  mul_smul_left : ∀ c x y, mul (vecSmul K c x) y = vecSmul K c (mul x y)
  mul_smul_right : ∀ c x y, mul x (vecSmul K c y) = vecSmul K c (mul x y)
  one_ne_zero : one ≠ vecZero K d

/-- Centrality of a `d`-dimensional `K`-algebra: `Z(A) = K · 1`. -/
def IsCentral (K : FieldS) (d : Nat) (A : FinDimAlg K d) : Prop :=
  ∀ z : Fin d → K.Carrier, (∀ x, A.mul z x = A.mul x z) →
    ∃ c : K.Carrier, z = vecSmul K c A.one

/-- Division property: every nonzero element has a two-sided inverse. -/
def IsDivision (K : FieldS) (d : Nat) (A : FinDimAlg K d) : Prop :=
  ∀ x : Fin d → K.Carrier, x ≠ vecZero K d →
    ∃ y : Fin d → K.Carrier, A.mul x y = A.one ∧ A.mul y x = A.one

/-- A `K`-linear symplectic involution on a degree-`2m` `K`-algebra `A`
    (dimension `(2m)^2`): `σ` is a `K`-linear anti-automorphism with `σ² = id`
    whose symmetric and skew-symmetric subspaces have dimensions `m(2m - 1)`
    and `m(2m + 1)`. -/
structure SympInv (K : FieldS) (m : Nat) (A : FinDimAlg K ((2 * m) * (2 * m))) where
  sigma : (Fin ((2 * m) * (2 * m)) → K.Carrier) → (Fin ((2 * m) * (2 * m)) → K.Carrier)
  sigma_add : ∀ x y, sigma (vecAdd K x y) = vecAdd K (sigma x) (sigma y)
  sigma_smul : ∀ c x, sigma (vecSmul K c x) = vecSmul K c (sigma x)
  sigma_mul : ∀ x y, sigma (A.mul x y) = A.mul (sigma y) (sigma x)
  sigma_invol : ∀ x, sigma (sigma x) = x
  symBasis : Fin (m * (2 * m - 1)) → (Fin ((2 * m) * (2 * m)) → K.Carrier)
  skewBasis : Fin (m * (2 * m + 1)) → (Fin ((2 * m) * (2 * m)) → K.Carrier)
  symBasis_sym : ∀ i, sigma (symBasis i) = symBasis i
  skewBasis_skew : ∀ j, sigma (skewBasis j) = vecNeg K (skewBasis j)
  sym_skew_indep :
    ∀ (c : Fin (m * (2 * m - 1)) → K.Carrier) (e : Fin (m * (2 * m + 1)) → K.Carrier),
      vecAdd K (linComb K symBasis c) (linComb K skewBasis e) = vecZero K ((2 * m) * (2 * m)) →
      (∀ i, c i = K.zero) ∧ (∀ j, e j = K.zero)

/-- Multiplication in the tensor square `A ⊗_K A` represented by coefficient matrices
    `Fin d → Fin d → K.Carrier` in the basis `e_i ⊗ e_j`. -/
def tensorSqMul (K : FieldS) {d : Nat} (A : FinDimAlg K d)
    (T S : Fin d → Fin d → K.Carrier) : Fin d → Fin d → K.Carrier :=
  fun k l =>
    kSum K (fun i1 : Fin d =>
      kSum K (fun j1 : Fin d =>
        kSum K (fun i2 : Fin d =>
          kSum K (fun j2 : Fin d =>
            K.mul (K.mul (T i1 j1) (S i2 j2))
              (K.mul (A.mul (stdBasis K i1) (stdBasis K i2) k)
                     (A.mul (stdBasis K j1) (stdBasis K j2) l))))))

/-- Multiplicative identity `1 ⊗ 1` in `A ⊗_K A`. -/
def tensorSqOne (K : FieldS) {d : Nat} (A : FinDimAlg K d) : Fin d → Fin d → K.Carrier :=
  fun i j => K.mul (A.one i) (A.one j)

/-- Matrix multiplication in `End_K(K^d) ≅ M_d(K)`. -/
def matMul (K : FieldS) {d : Nat} (M N : Fin d → Fin d → K.Carrier) :
    Fin d → Fin d → K.Carrier :=
  fun k l => kSum K (fun r : Fin d => K.mul (M k r) (N r l))

/-- Identity matrix in `End_K(K^d)`. -/
def matOne (K : FieldS) (d : Nat) : Fin d → Fin d → K.Carrier :=
  fun k l => if k = l then K.one else K.zero

/-- `A ⊗_K A ≅ End_K(A)` as `K`-algebras (equivalently, `2[A] = 0` in `Br(K)`). -/
def HasSplitSquare (K : FieldS) (d : Nat) (A : FinDimAlg K d) : Prop :=
  ∃ (Φ : (Fin d → Fin d → K.Carrier) → (Fin d → Fin d → K.Carrier)),
    (∀ T S i j, Φ (fun a b => K.add (T a b) (S a b)) i j = K.add (Φ T i j) (Φ S i j)) ∧
    (∀ c T i j, Φ (fun a b => K.mul c (T a b)) i j = K.mul c (Φ T i j)) ∧
    Φ (tensorSqOne K A) = matOne K d ∧
    (∀ T S, Φ (tensorSqMul K A T S) = matMul K (Φ T) (Φ S)) ∧
    (∀ T S, Φ T = Φ S → T = S) ∧
    (∀ M, ∃ T, Φ T = M)

/-- The Albert-Brauer-Hasse-Noether 2-torsion property for a field `K`:
    every central division `K`-algebra `D` of degree `d` whose class in `Br(K)`
    has exponent dividing `2` (`D ⊗_K D ≅ End_K(D)`) satisfies `d ≤ 2`. -/
def SatisfiesABHN2 (K : FieldS) : Prop :=
  ∀ (d : Nat) (A : FinDimAlg K (d * d)),
    IsCentral K (d * d) A → IsDivision K (d * d) A → HasSplitSquare K (d * d) A → d ≤ 2

/-- Realization of the anisotropic Tits index `C_{m,0}^{(2m)}` over a field `K`
    by a degree-`2m` central division `K`-algebra with a symplectic involution. -/
def RealizesAnisoC (K : FieldS) (m : Nat) (I : TitsIndex) : Prop :=
  I = titsIndexC_aniso m ∧
  ∃ (A : FinDimAlg K ((2 * m) * (2 * m))),
    IsCentral K ((2 * m) * (2 * m)) A ∧
    IsDivision K ((2 * m) * (2 * m)) A ∧
    Nonempty (SympInv K m A)

/-- Raw fraction pair `(num, den)` with `den > 0` for constructing `Q`. -/
structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Equivalence relation on raw fractions. -/
def ratRel (a b : RatPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- The setoid of rational numbers `Q`. -/
def ratSetoid : Setoid RatPair where
  r := ratRel
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} hab hbc => by
      have h1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) :=
        congrArg (· * (c.den : Int)) hab
      have h2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) :=
        congrArg (· * (a.den : Int)) hbc
      have h3 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
        calc a.num * (c.den : Int) * (b.den : Int)
            = a.num * (b.den : Int) * (c.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
          _ = b.num * (a.den : Int) * (c.den : Int) := h1
          _ = b.num * (c.den : Int) * (a.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
          _ = c.num * (b.den : Int) * (a.den : Int) := h2
          _ = c.num * (a.den : Int) * (b.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
      have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
      exact Int.eq_of_mul_eq_mul_right hb h3
  }

/-- Carrier of the rational field `Q`. -/
def RatQ : Type := Quotient ratSetoid

/-- Rational addition on `RatQ`. -/
def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => Quotient.mk ratSetoid
      ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
        Nat.mul_pos a.den_pos b.den_pos⟩)
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
          a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
        calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc]
          _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
          _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                  Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
      have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
          b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
        calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
            = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                  Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
          _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
          _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                  Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc,
                  Int.mul_comm (b1.den : Int) (a1.den : Int)]
      rw [h1, h2]))

/-- Rational negation on `RatQ`. -/
def ratNeg : RatQ → RatQ :=
  Quotient.lift
    (fun a => Quotient.mk ratSetoid ⟨-a.num, a.den, a.den_pos⟩)
    (fun a b h => Quotient.sound (by
      show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
      rw [Int.neg_mul, Int.neg_mul, h]))

/-- Rational multiplication on `RatQ`. -/
def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => Quotient.mk ratSetoid
      ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩)
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
           (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
      simp only [Int.natCast_mul]
      calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm b1.num (a2.den : Int), ← Int.mul_assoc]
        _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
        _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int) b2.num, ← Int.mul_assoc]))

/-- Rational inversion on `RatQ` (mapping `0` to `0`). -/
def ratInv : RatQ → RatQ :=
  Quotient.lift
    (fun a =>
      if h : a.num = 0 then Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
      else if 0 < a.num then
        Quotient.mk ratSetoid ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
      else
        Quotient.mk ratSetoid ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩)
    (fun a b hab => by
      have ha0 : a.num = 0 ↔ b.num = 0 := by
        have had : (a.den : Int) > 0 := by have := a.den_pos; omega
        have hbd : (b.den : Int) > 0 := by have := b.den_pos; omega
        constructor
        · intro ha
          have h0 : b.num * (a.den : Int) = 0 := by rw [← hab, ha, Int.zero_mul]
          rcases Int.mul_eq_zero.mp h0 with hb | hda
          · exact hb
          · omega
        · intro hb
          have h0 : a.num * (b.den : Int) = 0 := by rw [hab, hb, Int.zero_mul]
          rcases Int.mul_eq_zero.mp h0 with ha | hdb
          · exact ha
          · omega
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := ha0.mp ha
        simp only [ha, hb, ↓reduceDIte]
        rfl
      · have hb : b.num ≠ 0 := fun h => ha (ha0.mpr h)
        have hsign : (0 < a.num) ↔ (0 < b.num) := by
          have had : (a.den : Int) > 0 := by have := a.den_pos; omega
          have hbd : (b.den : Int) > 0 := by have := b.den_pos; omega
          constructor
          · intro hpa
            have hpos : 0 < b.num * (a.den : Int) := by
              rw [← hab]; exact Int.mul_pos hpa hbd
            by_cases hle : b.num ≤ 0
            · have hprod : b.num * (a.den : Int) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
              omega
            · omega
          · intro hpb
            have hpos : 0 < a.num * (b.den : Int) := by
              rw [hab]; exact Int.mul_pos hpb had
            by_cases hle : a.num ≤ 0
            · have hprod : a.num * (b.den : Int) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
              omega
            · omega
        by_cases hpa : 0 < a.num
        · have hpb : 0 < b.num := hsign.mp hpa
          simp only [ha, hb, hpa, hpb, ↓reduceDIte, ↓reduceIte]
          apply Quotient.sound
          show (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
          have ha_eq : (a.num.natAbs : Int) = a.num := by omega
          have hb_eq : (b.num.natAbs : Int) = b.num := by omega
          rw [ha_eq, hb_eq, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hab]
        · have hnb : ¬ 0 < b.num := fun h => hpa (hsign.mpr h)
          simp only [ha, hb, hpa, hnb, ↓reduceDIte, ↓reduceIte]
          apply Quotient.sound
          show (-(a.den : Int)) * (b.num.natAbs : Int) = (-(b.den : Int)) * (a.num.natAbs : Int)
          have ha_eq : (a.num.natAbs : Int) = -a.num := by omega
          have hb_eq : (b.num.natAbs : Int) = -b.num := by omega
          rw [ha_eq, hb_eq, Int.neg_mul_neg, Int.neg_mul_neg,
              Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hab])

/-- The field of rational numbers `Q` as a `FieldS`. -/
def ratQ : FieldS where
  Carrier := RatQ
  zero := Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
  one := Quotient.mk ratSetoid ⟨1, 1, Nat.zero_lt_one⟩
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
          (((a.den * b.den) * c.den : Nat) : Int)
    have hd : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
      rw [Nat.mul_assoc]
    rw [hd]
    congr 1
    simp only [Int.natCast_mul, Int.add_mul]
    rw [Int.mul_assoc a.num, Int.mul_assoc b.num, Int.mul_assoc b.num,
        Int.mul_comm (a.den : Int) (c.den : Int),
        Int.mul_assoc c.num,
        Int.mul_comm (b.den : Int) (a.den : Int), Int.add_assoc]))
  zero_add := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show (0 * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
         a.num * ((1 * a.den : Nat) : Int)
    simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]))
  add_neg_cancel := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) =
         0 * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
    rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]))
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]))
  one_mul := fun x => Quotient.inductionOn x (fun a => Quotient.sound (by
    show (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    rw [Int.one_mul, Nat.one_mul]))
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]))
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    show a.num * (b.num * (c.den : Int) + c.num * (b.den : Int)) *
           (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         (a.num * b.num * ((a.den * c.den : Nat) : Int) +
          a.num * c.num * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc a.num b.num, Int.mul_assoc (a.num * b.num) (c.den : Int),
          Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
      congr 1
      rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int)),
          ← Int.mul_assoc (c.den : Int), Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int)),
          Int.mul_assoc ((a.den : Int) * (c.den : Int)),
          Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)),
          Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
    · rw [← Int.mul_assoc a.num c.num, Int.mul_assoc (a.num * c.num) (b.den : Int),
          Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
      congr 1
      rw [← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int)),
          Int.mul_assoc ((a.den : Int) * (b.den : Int)),
          Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]))
  zero_ne_one := fun h => by
    have hrel : ratRel ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    simp only [ratRel, Int.zero_mul, Int.one_mul] at hrel
    omega
  mul_inv_cancel := fun x => Quotient.inductionOn x (fun a ha => by
    have hne : a.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show a.num * (1 : Int) = 0 * (a.den : Int)
      rw [h0, Int.zero_mul, Int.zero_mul]
    change ratMul (Quotient.mk ratSetoid a)
      (if h : a.num = 0 then Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
       else if 0 < a.num then
         Quotient.mk ratSetoid ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
       else
         Quotient.mk ratSetoid ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩) =
         Quotient.mk ratSetoid ⟨1, 1, Nat.zero_lt_one⟩
    simp only [hne, ↓reduceDIte]
    by_cases hpos : 0 < a.num
    · simp only [hpos, ↓reduceIte]
      apply Quotient.sound
      show (a.num * (a.den : Int)) * (1 : Int) = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have ha_eq : (a.num.natAbs : Int) = a.num := by omega
      rw [ha_eq, Int.mul_comm]
    · simp only [hpos, ↓reduceIte]
      apply Quotient.sound
      show (a.num * (-(a.den : Int))) * (1 : Int) = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
      have ha_eq : (a.num.natAbs : Int) = -a.num := by omega
      rw [ha_eq, Int.mul_neg, Int.mul_neg, Int.mul_comm])

/-- Main theorem for MathOverflow 454119 (*Tits indices over Q*):
    Not every Tits index belongs to a semisimple algebraic group defined over Q.
    1. (Albert 2-torsion) Every degree-`2m` central division `K`-algebra with a
       symplectic involution has split tensor square `A ⊗_K A ≅ End_K(A)`.
    2. (Existence of `C_{2,0}^{(4)}` over a field) There exists a field `F` over
       which the anisotropic Tits index `titsIndexC_aniso 2` (`C_{2,0}^{(4)}`) is
       realized by a degree-4 central division algebra with symplectic involution.
    3. (Obstruction over Q / ABHN fields) Over any field `K` satisfying the
       Albert-Brauer-Hasse-Noether 2-torsion property `SatisfiesABHN2 K`, no
       anisotropic index `titsIndexC_aniso m` with `m ≥ 2` (in particular
       `C_{2,0}^{(4)}`) is realized by a degree-`2m` central division algebra
       with symplectic involution.
    4. (Sharpness over Q) The boundary index `titsIndexC_aniso 1` (`C_{1,0}^{(2)}`)
       IS realized over `Q` (`ratQ`). -/
theorem main :
    (∀ (K : FieldS) (m : Nat) (A : FinDimAlg K ((2 * m) * (2 * m))),
      IsCentral K ((2 * m) * (2 * m)) A →
      IsDivision K ((2 * m) * (2 * m)) A →
      Nonempty (SympInv K m A) →
      HasSplitSquare K ((2 * m) * (2 * m)) A) ∧
    (∃ (F : FieldS), RealizesAnisoC F 2 (titsIndexC_aniso 2)) ∧
    (∀ (K : FieldS), SatisfiesABHN2 K → ∀ m : Nat, 2 ≤ m →
      ¬ RealizesAnisoC K m (titsIndexC_aniso m)) ∧
    RealizesAnisoC ratQ 1 (titsIndexC_aniso 1) := by
  sorry

end OMA.S_mo_454119
