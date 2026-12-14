import Mathlib.Algebra.Field.Basic

/-!
# Classification of Crossed G-Algebras (MathOverflow 427720)

This file formalizes the classification of finite-dimensional split semisimple
and unitary crossed `G`-algebras (Turaev's `G`-Frobenius algebras / 2D
`G`-equivariant homotopy TQFTs with target `K(G, 1)`):

1. **Structure and dimension theorem**: Over a field `K` of characteristic `0`,
   if the identity sector `V_1` of a crossed `G`-algebra is split semisimple
   with minimal idempotent basis `{p_x | x ∈ Fin n}`, then `G` acts on `Fin n`
   with `G`-invariant nonzero Frobenius weights `λ x = ε(p_x)`, every non-fixed
   fiber `p_x V_g` (`g • x ≠ x`) vanishes, every fixed fiber `p_x V_g`
   (`g • x = x`) is `1`-dimensional, and `dim_K(V_g) = |{x | g • x = x}|`.
2. **Transitive (simple) classification**: On a transitive `G`-set `Fin n` with
   basepoint `x₀`, stabilizer `H = Stab_G(x₀)`, and section `s : Fin n → G`,
   isomorphism classes of split semisimple crossed `G`-algebras with spectrum
   `(X, λ)` are in canonical bijection with `H^2(H, Kˣ)`.
3. **General split semisimple classification**: For any finite `G`-set `Fin n`
   and `G`-invariant nonzero weights `λ : Fin n → K`, isomorphism classes of
   split semisimple crossed `G`-algebras with spectrum `(X, λ)` are in
   canonical bijection with the equivariant second cohomology `H^2_G(X, Kˣ)`
   (action-groupoid 2-cocycles on `X // G` modulo 1-coboundaries).
4. **Unitary `1`-dimensional-graded sub-classification**: Over an involutive
   field `(K, conj)` with unit circle `U(1) = {z : K | z * conj z = 1}`,
   unitary isomorphism classes of normalized crossed `G`-algebras with
   `dim_K(V_g) = 1` for all `g ∈ G` satisfying the dagger condition
   `A_{g,h} = Â_{g,h}†` are in canonical bijection with `H^2(G, U(1))`.
-/

namespace OMA.S_mo_427720

/-! ### Section 1: Finite Sums, Coordinate Vector Spaces, and Characteristic Zero -/

/-- Computable sum over `Fin n`. -/
def finSum {K : Type*} [AddCommMonoid K] : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Computable count of elements of `Fin n` satisfying a decidable predicate. -/
def finCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount (fun i : Fin n => p i.castSucc) + if p (Fin.last n) then 1 else 0

/-- Standard basis vector `e_i` in `Fin n → K`. -/
def stdBasis {K : Type*} [Zero K] [One K] {n : Nat} (i : Fin n) : Fin n → K :=
  fun j => if j = i then 1 else 0

/-- Coordinatewise scalar multiplication on `Fin n → K`. -/
def smulVec {K : Type*} [Mul K] {n : Nat} (c : K) (v : Fin n → K) : Fin n → K :=
  fun i => c * v i

/-- Coordinatewise addition on `Fin n → K`. -/
def addVec {K : Type*} [Add K] {n : Nat} (u v : Fin n → K) : Fin n → K :=
  fun i => u i + v i

/-- Transport a coordinate vector across an equality of grading indices. -/
def castSector {G K : Type*} {d : G → Nat} {g₁ g₂ : G} (h : g₁ = g₂)
    (v : Fin (d g₁) → K) : Fin (d g₂) → K :=
  h ▸ v

/-- Characteristic zero predicate for a ring `K`. -/
def CharZeroProp (K : Type*) [AddMonoidWithOne K] : Prop :=
  ∀ a b : Nat, (a : K) = (b : K) → a = b

/-- Field equipped with a field involution `conj`, modeling `ℂ` or `ℝ`. -/
structure InvolutiveField (K : Type*) [Field K] where
  conj : K → K
  conj_conj : ∀ x : K, conj (conj x) = x
  conj_zero : conj 0 = 0
  conj_one : conj 1 = 1
  conj_add : ∀ x y : K, conj (x + y) = conj x + conj y
  conj_mul : ∀ x y : K, conj (x * y) = conj x * conj y

/-- The unit circle group `U(1) = {z : K | z * conj z = 1}` of an involutive field. -/
abbrev U1 {K : Type*} [Field K] (I : InvolutiveField K) : Type _ :=
  { z : K // z * I.conj z = 1 }

/-- Finite enumeration of a type `G` (for constructive finite-group operations). -/
structure FinEnum (G : Type*) where
  card : Nat
  toFun : Fin card → G
  invFun : G → Fin card
  left_inv : ∀ i : Fin card, invFun (toFun i) = i
  right_inv : ∀ g : G, toFun (invFun g) = g

/-! ### Section 2: Crossed G-Algebras (Turaev / Moore–Segal) -/

/-- A finite-dimensional crossed `G`-algebra over a field `K`. -/
structure CrossedGAlgebra (G K : Type*) [Group G] [Field K] where
  /-- Dimension of each graded sector `V_g ≅ K^{d g}`. -/
  d : G → Nat
  /-- Graded multiplication `A_{g,h} : V_g × V_h → V_{gh}`. -/
  mul : ∀ g h : G, (Fin (d g) → K) → (Fin (d h) → K) → (Fin (d (g * h)) → K)
  /-- Unit element `1 ∈ V_1`. -/
  unit : Fin (d 1) → K
  /-- Frobenius linear form `ε : V_1 → K`. -/
  eps : (Fin (d 1) → K) → K
  /-- Dual copairing `η_g ∈ V_g ⊗ V_{g⁻¹}` represented as a matrix. -/
  eta : ∀ g : G, Fin (d g) → Fin (d g⁻¹) → K
  /-- Right `G`-action `ρ^h_g : V_h → V_{g⁻¹ h g}`. -/
  rho : ∀ h g : G, (Fin (d h) → K) → (Fin (d (g⁻¹ * h * g)) → K)
  /-- Bilinearity of multiplication. -/
  mul_add_left : ∀ g h a₁ a₂ b, mul g h (addVec a₁ a₂) b = addVec (mul g h a₁ b) (mul g h a₂ b)
  mul_smul_left : ∀ g h c a b, mul g h (smulVec c a) b = smulVec c (mul g h a b)
  mul_add_right : ∀ g h a b₁ b₂, mul g h a (addVec b₁ b₂) = addVec (mul g h a b₁) (mul g h a b₂)
  mul_smul_right : ∀ g h c a b, mul g h a (smulVec c b) = smulVec c (mul g h a b)
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ g h k a b c,
    castSector (mul_assoc g h k) (mul (g * h) k (mul g h a b) c) =
      mul g (h * k) a (mul h k b c)
  /-- Left and right unit laws. -/
  one_mul : ∀ g a, castSector (one_mul g) (mul 1 g unit a) = a
  mul_one : ∀ g a, castSector (mul_one g) (mul g 1 a unit) = a
  /-- Linearity of `ε`. -/
  eps_add : ∀ a b, eps (addVec a b) = eps a + eps b
  eps_smul : ∀ c a, eps (smulVec c a) = c * eps a
  /-- Symmetry of the Frobenius pairing `ε(a · b) = ε(b · a)`. -/
  frobenius_symm : ∀ g a b,
    eps (castSector (mul_inv_cancel g) (mul g g⁻¹ a b)) =
      eps (castSector (inv_mul_cancel g) (mul g⁻¹ g b a))
  /-- Nondegeneracy (left and right snake identities for `ε` and `η`). -/
  snake_left : ∀ g a i,
    finSum (fun k => eta g i k *
      eps (castSector (mul_inv_cancel g) (mul g g⁻¹ a (stdBasis k)))) = a i
  snake_right : ∀ g b k,
    finSum (fun i => eta g i k *
      eps (castSector (mul_inv_cancel g) (mul g g⁻¹ (stdBasis i) b))) = b k
  /-- Linearity of `ρ^h_g`. -/
  rho_add : ∀ h g a b, rho h g (addVec a b) = addVec (rho h g a) (rho h g b)
  rho_smul : ∀ h g c a, rho h g (smulVec c a) = smulVec c (rho h g a)
  /-- Group action axioms for `ρ`. -/
  rho_one : ∀ h a, castSector (by simp : (1 : G)⁻¹ * h * 1 = h) (rho h 1 a) = a
  rho_mul : ∀ h g₁ g₂ a,
    castSector (by rw [mul_inv_rev]; simp only [_root_.mul_assoc] : g₂⁻¹ * (g₁⁻¹ * h * g₁) * g₂ = (g₁ * g₂)⁻¹ * h * (g₁ * g₂))
      (rho (g₁⁻¹ * h * g₁) g₂ (rho h g₁ a)) = rho h (g₁ * g₂) a
  /-- `ρ_g` preserves multiplication, unit, and `ε`. -/
  rho_preserves_mul : ∀ h₁ h₂ g a b,
    castSector (by simp only [_root_.mul_assoc, mul_inv_cancel_left] : (g⁻¹ * h₁ * g) * (g⁻¹ * h₂ * g) = g⁻¹ * (h₁ * h₂) * g)
      (mul (g⁻¹ * h₁ * g) (g⁻¹ * h₂ * g) (rho h₁ g a) (rho h₂ g b)) =
      rho (h₁ * h₂) g (mul h₁ h₂ a b)
  rho_preserves_unit : ∀ g,
    castSector (by simp : g⁻¹ * (1 : G) * g = 1) (rho 1 g unit) = unit
  rho_preserves_eps : ∀ g a,
    eps (castSector (by simp : g⁻¹ * (1 : G) * g = 1) (rho 1 g a)) = eps a
  /-- Graded-commutativity: `a · b = b · ρ^g_h(a)`. -/
  graded_comm : ∀ g h a b,
    castSector (by simp only [← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul] : g * h = h * (h⁻¹ * g * h)) (mul g h a b) =
      mul h (h⁻¹ * g * h) b (rho g h a)
  /-- Self-action triviality: `ρ^g_g = id`. -/
  rho_self : ∀ g a, castSector (by simp : g⁻¹ * g * g = g) (rho g g a) = a
  /-- Torus condition: `Tr_{V_g}(x · ρ_{h⁻¹}(·)) = Tr_{V_h}(ρ_g(x · ·))`. -/
  torus : ∀ g h (x : Fin (d (g * h * g⁻¹ * h⁻¹)) → K),
    finSum (fun i => finSum (fun k =>
      eta g i k *
        eps (castSector (mul_inv_cancel g)
          (mul g g⁻¹
            (castSector (by simp only [inv_inv, _root_.mul_assoc, inv_mul_cancel_left, _root_.mul_one, mul_inv_cancel] : (g * h * g⁻¹ * h⁻¹) * ((h⁻¹)⁻¹ * g * h⁻¹) = g)
              (mul (g * h * g⁻¹ * h⁻¹) ((h⁻¹)⁻¹ * g * h⁻¹) x (rho g h⁻¹ (stdBasis i))))
            (stdBasis k))))) =
    finSum (fun j => finSum (fun l =>
      eta h j l *
        eps (castSector (mul_inv_cancel h)
          (mul h h⁻¹
            (castSector (by simp only [_root_.mul_assoc, inv_mul_cancel, _root_.mul_one, inv_mul_cancel_left] : g⁻¹ * ((g * h * g⁻¹ * h⁻¹) * h) * g = h)
              (rho ((g * h * g⁻¹ * h⁻¹) * h) g
                (mul (g * h * g⁻¹ * h⁻¹) h x (stdBasis j))))
            (stdBasis l)))))

/-- Frobenius coproduct matrix entry `(Â_{g,h}(e_k))_{i,j}` of a crossed `G`-algebra,
    defined by `Â_{g,h} = (A_{gh, h⁻¹} ⊗ 1) ∘ (1 ⊗ η_{h⁻¹})`. -/
def coproductEntry {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (g h : G)
    (k : Fin (A.d (g * h))) (i : Fin (A.d g)) (j : Fin (A.d h)) : K :=
  finSum (fun p : Fin (A.d h⁻¹) =>
    A.eta h⁻¹ p (congrArg (fun x => Fin (A.d x)) (inv_inv h).symm ▸ j) *
      (castSector (mul_inv_cancel_right g h)
        (A.mul (g * h) h⁻¹ (stdBasis k) (stdBasis p))) i)

/-- The unitary dagger condition `A_{g,h} = Â_{g,h}†` in the standard orthonormal basis. -/
def IsUnitaryCrossedGAlgebra {G K : Type*} [Group G] [Field K]
    (I : InvolutiveField K) (A : CrossedGAlgebra G K) : Prop :=
  ∀ g h (i : Fin (A.d g)) (j : Fin (A.d h)) (k : Fin (A.d (g * h))),
    A.mul g h (stdBasis i) (stdBasis j) k = I.conj (coproductEntry A g h k i j)

/-- An isomorphism of crossed `G`-algebras preserving grading, multiplication, unit,
    Frobenius form, and `G`-action. -/
structure CrossedGAlgebraIso {G K : Type*} [Group G] [Field K]
    (A B : CrossedGAlgebra G K) where
  toFun : ∀ g : G, (Fin (A.d g) → K) → (Fin (B.d g) → K)
  invFun : ∀ g : G, (Fin (B.d g) → K) → (Fin (A.d g) → K)
  left_inv : ∀ g v, invFun g (toFun g v) = v
  right_inv : ∀ g v, toFun g (invFun g v) = v
  map_add : ∀ g u v, toFun g (addVec u v) = addVec (toFun g u) (toFun g v)
  map_smul : ∀ g c v, toFun g (smulVec c v) = smulVec c (toFun g v)
  map_mul : ∀ g h a b, toFun (g * h) (A.mul g h a b) = B.mul g h (toFun g a) (toFun h b)
  map_unit : toFun 1 A.unit = B.unit
  map_eps : ∀ a, B.eps (toFun 1 a) = A.eps a
  map_rho : ∀ h g a, toFun (g⁻¹ * h * g) (A.rho h g a) = B.rho h g (toFun h a)

/-- A unitary isomorphism of crossed `G`-algebras preserves the standard Hermitian inner product. -/
def IsUnitaryIso {G K : Type*} [Group G] [Field K] (I : InvolutiveField K)
    {A B : CrossedGAlgebra G K} (Φ : CrossedGAlgebraIso A B) : Prop :=
  ∀ g (u v : Fin (A.d g) → K),
    finSum (fun i => I.conj (Φ.toFun g u i) * Φ.toFun g v i) =
      finSum (fun i => I.conj (u i) * v i)

/-! ### Section 3: Split Semisimple Spectrum `(X, λ)` and `G`-Sets -/

/-- A left `G`-action on `Fin n`. -/
structure FinGSet (G : Type*) [Group G] (n : Nat) where
  act : G → Fin n → Fin n
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)

/-- Split semisimple data on the identity sector `V_1` of a crossed `G`-algebra:
    a basis of pairwise orthogonal idempotents `{p_x | x ∈ Fin n}` summing to `1`. -/
structure SplitSemisimpleIdempotents {G K : Type*} [Group G] [Field K]
    (A : CrossedGAlgebra G K) (n : Nat) where
  idem : Fin n → (Fin (A.d 1) → K)
  idem_mul : ∀ x y : Fin n,
    castSector (mul_one (1 : G)) (A.mul 1 1 (idem x) (idem y)) =
      if x = y then idem x else fun _ => 0
  idem_sum : ∀ i : Fin (A.d 1), finSum (fun x : Fin n => idem x i) = A.unit i
  idem_span : ∀ v : Fin (A.d 1) → K,
    ∃ c : Fin n → K, ∀ i : Fin (A.d 1), v i = finSum (fun x : Fin n => c x * idem x i)
  idem_nonzero : ∀ x : Fin n, idem x ≠ fun _ => 0

/-- A crossed `G`-algebra with a fixed split semisimple spectrum `(X, λ)` on `V_1`,
    where `V_1 = K^n` has the standard coordinate idempotents `e_x`, `ρ^1_g(e_x) = e_{g⁻¹ • x}`,
    and `ε(e_x) = λ x`. -/
structure CrossedGAlgebraOnSpectrum {G K : Type*} [Group G] [Field K]
    {n : Nat} (X : FinGSet G n) (wt : Fin n → K) where
  alg : CrossedGAlgebra G K
  d_one : alg.d 1 = n
  mul_one_basis : ∀ x y : Fin n,
    castSector (by simp : (1 : G) * 1 = 1)
      (alg.mul 1 1 (d_one.symm ▸ stdBasis x) (d_one.symm ▸ stdBasis y)) =
      if x = y then (d_one.symm ▸ stdBasis x) else fun _ => 0
  unit_eq : ∀ x : Fin n, (d_one ▸ alg.unit) x = 1
  eps_basis : ∀ x : Fin n, alg.eps (d_one.symm ▸ stdBasis x) = wt x
  rho_one_basis : ∀ g : G, ∀ x : Fin n,
    castSector (by simp : g⁻¹ * (1 : G) * g = 1)
      (alg.rho 1 g (d_one.symm ▸ stdBasis x)) =
      (d_one.symm ▸ stdBasis (X.act g⁻¹ x))

/-- Equivalence of two crossed `G`-algebras on the same spectrum `(X, λ)` via an
    isomorphism fixing `V_1 = K^n`. -/
def SpectrumEquiv {G K : Type*} [Group G] [Field K]
    {n : Nat} {X : FinGSet G n} {wt : Fin n → K}
    (A B : CrossedGAlgebraOnSpectrum X wt) : Prop :=
  ∃ Φ : CrossedGAlgebraIso A.alg B.alg,
    ∀ x : Fin n, Φ.toFun 1 (A.d_one.symm ▸ stdBasis x) = (B.d_one.symm ▸ stdBasis x)

/-! ### Section 4: Group 2-Cohomology `H^2(H, Kˣ)`, `H^2(G, U(1))`, and Equivariant `H^2_G(X, Kˣ)` -/

/-- Normalized 2-cocycles `Z^2(H, Kˣ)` with values in nonzero elements of `K`. -/
structure GroupCocycle2 (H K : Type*) [Group H] [Field K] where
  val : H → H → K
  val_ne_zero : ∀ g h, val g h ≠ 0
  val_one_left : ∀ g, val 1 g = 1
  val_one_right : ∀ g, val g 1 = 1
  cocycle : ∀ g h k, val g h * val (g * h) k = val g (h * k) * val h k

/-- Cohomologous relation on `Z^2(H, Kˣ)`. -/
def GroupCohomologous {H K : Type*} [Group H] [Field K]
    (ω₁ ω₂ : GroupCocycle2 H K) : Prop :=
  ∃ b : H → K, (∀ g, b g ≠ 0) ∧ b 1 = 1 ∧
    ∀ g h, ω₁.val g h * b (g * h) = b g * b h * ω₂.val g h

/-- Second group cohomology `H^2(H, Kˣ)`. -/
def GroupH2 (H K : Type*) [Group H] [Field K] : Type _ :=
  Quot (GroupCohomologous (H := H) (K := K))

/-- Normalized unitary 2-cocycles `Z^2(G, U(1))`. -/
structure UnitaryCocycle2 (G K : Type*) [Group G] [Field K] (I : InvolutiveField K) where
  val : G → G → U1 I
  val_one_left : ∀ g, (val 1 g).1 = 1
  val_one_right : ∀ g, (val g 1).1 = 1
  cocycle : ∀ g h k, (val g h).1 * (val (g * h) k).1 = (val g (h * k)).1 * (val h k).1

/-- Cohomologous relation on `Z^2(G, U(1))`. -/
def UnitaryCohomologous {G K : Type*} [Group G] [Field K] {I : InvolutiveField K}
    (ω₁ ω₂ : UnitaryCocycle2 G K I) : Prop :=
  ∃ b : G → U1 I, (b 1).1 = 1 ∧
    ∀ g h, (ω₁.val g h).1 * (b (g * h)).1 = (b g).1 * (b h).1 * (ω₂.val g h).1

/-- Second unitary group cohomology `H^2(G, U(1))`. -/
def UnitaryGroupH2 (G K : Type*) [Group G] [Field K] (I : InvolutiveField K) : Type _ :=
  Quot (UnitaryCohomologous (G := G) (K := K) (I := I))

/-- Normalized 2-cocycles `Z^2_G(X, Kˣ)` on the action groupoid `X // G`. -/
structure ActionGroupoidCocycle2 (G K : Type*) [Group G] [Field K]
    {n : Nat} (X : FinGSet G n) where
  val : Fin n → G → G → K
  val_ne_zero : ∀ x g h, val x g h ≠ 0
  val_one_left : ∀ x g, val x 1 g = 1
  val_one_right : ∀ x g, val x g 1 = 1
  cocycle : ∀ x g₁ g₂ g₃,
    val x g₁ g₂ * val x (g₁ * g₂) g₃ = val x g₁ (g₂ * g₃) * val (X.act g₁⁻¹ x) g₂ g₃

/-- Cohomologous relation on `Z^2_G(X, Kˣ)`. -/
def ActionGroupoidCohomologous {G K : Type*} [Group G] [Field K]
    {n : Nat} {X : FinGSet G n}
    (ω₁ ω₂ : ActionGroupoidCocycle2 G K X) : Prop :=
  ∃ b : Fin n → G → K, (∀ x g, b x g ≠ 0) ∧ (∀ x, b x 1 = 1) ∧
    ∀ x g₁ g₂, ω₁.val x g₁ g₂ * b x (g₁ * g₂) =
      b x g₁ * b (X.act g₁⁻¹ x) g₂ * ω₂.val x g₁ g₂

/-- Equivariant second cohomology `H^2_G(X, Kˣ)` of the action groupoid `X // G`. -/
def EquivH2 (G K : Type*) [Group G] [Field K] {n : Nat} (X : FinGSet G n) : Type _ :=
  Quot (ActionGroupoidCohomologous (G := G) (K := K) (X := X))

/-- Stabilizer subgroup `Stab_G(x₀)` of a point `x₀ ∈ Fin n`. -/
abbrev Stabilizer {G : Type*} [Group G] {n : Nat} (X : FinGSet G n) (x₀ : Fin n) : Type _ :=
  { g : G // X.act g x₀ = x₀ }

instance instGroupStabilizer {G : Type*} [Group G] {n : Nat}
    (X : FinGSet G n) (x₀ : Fin n) : Group (Stabilizer X x₀) where
  mul a b := ⟨a.1 * b.1, by rw [X.mul_act, b.2, a.2]⟩
  one := ⟨1, X.one_act x₀⟩
  inv a := ⟨a.1⁻¹, by
    have h := congrArg (X.act a.1⁻¹) a.2
    rw [← X.mul_act, inv_mul_cancel, X.one_act] at h
    exact h.symm⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- Normalized unitary crossed `G`-algebras with `dim_K(V_g) = 1` for all `g ∈ G`. -/
structure UnitaryOneDimCrossedGAlgebra (G K : Type*) [Group G] [Field K]
    (I : InvolutiveField K) where
  alg : CrossedGAlgebra G K
  dim_one : ∀ g : G, alg.d g = 1
  eps_unit : alg.eps alg.unit = 1
  unit_norm : finSum (fun i => I.conj (alg.unit i) * alg.unit i) = 1
  unitary : IsUnitaryCrossedGAlgebra I alg

/-- Unitary isomorphism equivalence of `1`-dimensional-graded unitary crossed `G`-algebras. -/
def UnitaryOneDimEquiv {G K : Type*} [Group G] [Field K] {I : InvolutiveField K}
    (A B : UnitaryOneDimCrossedGAlgebra G K I) : Prop :=
  ∃ Φ : CrossedGAlgebraIso A.alg B.alg, IsUnitaryIso I Φ

/-! ### Section 5: Main Classification Theorem -/

/-- **Main Theorem (Classification of Crossed `G`-Algebras)**:
    1. **Structure and dimension theorem**: For any crossed `G`-algebra `A` over a
       characteristic-`0` field `K` whose identity sector `V_1` has split semisimple
       idempotents `{p_x | x ∈ Fin n}`, `G` acts on `Fin n` by permuting the
       idempotents with `G`-invariant nonzero Frobenius weights `ε(p_x) ≠ 0`,
       `dim_K(V_g) = |{x | g • x = x}|`, non-fixed fibers `p_x V_g` vanish, and
       every fixed fiber `p_x V_g` (`g • x = x`) is `1`-dimensional.
    2. **Simple (transitive) classification**: For a transitive `G`-set `X = Fin n`
       with basepoint `x₀`, stabilizer `H = Stab_G(x₀)`, section `s`, and nonzero
       constant weight `λ`, isomorphism classes of split semisimple crossed
       `G`-algebras on `(X, λ)` are in bijection with `H^2(H, Kˣ)`.
    3. **General split semisimple classification**: For any finite `G`-set `X = Fin n`
       and `G`-invariant nonzero weight `λ : Fin n → K`, isomorphism classes of
       split semisimple crossed `G`-algebras on `(X, λ)` are in bijection with
       `H^2_G(X, Kˣ)`.
    4. **Unitary `dim(A_h) = 1` sub-classification**: Over an involutive field
       `(K, conj)`, unitary isomorphism classes of normalized unitary crossed
       `G`-algebras with `dim_K(V_g) = 1` for all `g ∈ G` (satisfying
       `A_{g,h} = Â_{g,h}†`) are in bijection with `H^2(G, U(1))`. -/
theorem main :
    -- Part 1: Structure and dimension theorem for split semisimple crossed G-algebras
    (∀ (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K],
      CharZeroProp K →
      ∀ (A : CrossedGAlgebra G K) (n : Nat) (S : SplitSemisimpleIdempotents A n),
        ∃ X : FinGSet G n,
          (∀ g x, castSector (by simp : g⁻¹ * (1 : G) * g = 1)
            (A.rho 1 g (S.idem x)) = S.idem (X.act g⁻¹ x)) ∧
          (∀ x, A.eps (S.idem x) ≠ 0) ∧
          (∀ g x, A.eps (S.idem (X.act g x)) = A.eps (S.idem x)) ∧
          (∀ g, A.d g = finCount (fun x => decide (X.act g x = x))) ∧
          (∀ g x, X.act g x ≠ x → ∀ v : Fin (A.d g) → K,
            castSector (one_mul g) (A.mul 1 g (S.idem x) v) = fun _ => 0) ∧
          (∀ g x, X.act g x = x →
            ∃ v : Fin (A.d g) → K,
              v ≠ (fun _ => 0) ∧
              castSector (one_mul g) (A.mul 1 g (S.idem x) v) = v ∧
              ∀ w : Fin (A.d g) → K,
                castSector (one_mul g) (A.mul 1 g (S.idem x) w) = w →
                ∃ c : K, w = smulVec c v)) ∧
    -- Part 2: Transitive (simple) classification via H^2(Stab_G(x₀), Kˣ)
    (∀ (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K],
      CharZeroProp K →
      ∀ (n : Nat) (X : FinGSet G n) (x₀ : Fin n)
        (sec : Fin n → G),
        (∀ x, X.act (sec x) x₀ = x) →
        sec x₀ = 1 →
        ∀ (wt₀ : K), wt₀ ≠ 0 →
        ∃ f : GroupH2 (Stabilizer X x₀) K →
            Quot (SpectrumEquiv (X := X) (wt := fun _ => wt₀)),
          Function.Bijective f) ∧
    -- Part 3: General split semisimple classification via H^2_G(X, Kˣ)
    (∀ (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K],
      CharZeroProp K →
      FinEnum G →
      ∀ (n : Nat) (X : FinGSet G n) (wt : Fin n → K),
        (∀ x, wt x ≠ 0) →
        (∀ g x, wt (X.act g x) = wt x) →
        ∃ f : EquivH2 G K X → Quot (SpectrumEquiv (X := X) (wt := wt)),
          Function.Bijective f) ∧
    -- Part 4: Unitary dim(A_h) = 1 sub-classification via H^2(G, U(1))
    (∀ (G K : Type) [Group G] [DecidableEq G] [Field K] [DecidableEq K]
        (I : InvolutiveField K),
      ∃ f : UnitaryGroupH2 G K I →
          Quot (UnitaryOneDimEquiv (G := G) (K := K) (I := I)),
        Function.Bijective f) := by
  sorry

end OMA.S_mo_427720
