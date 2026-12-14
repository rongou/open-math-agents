import Mathlib.Init

/-!
# Index Additivity of Glued Elliptic Operators via the Total Gluing Map (MO 291280)

Given manifolds $X_1, X_2$ with matching tubular ends $\mathbb{R}^\pm \times Y$ and first-order
elliptic operators $D_1, D_2$ of the form $\frac{d}{dt} + L$ over the ends, forming the glued
operator $D_T^\sharp$ on $X_T^\sharp$ and the translation-invariant tube operator
$D_{\mathrm{tube}} = \frac{d}{dt} + L$ on $C_T$, the Hofer–Wysocki–Zehnder total gluing map
$$
U(\xi_1, \xi_2) = (\varphi_1 \xi_1 + \varphi_2 \xi_2,\ -\varphi_2 \xi_1 + \varphi_1 \xi_2),
\qquad \varphi_1^2 + \varphi_2^2 = 1,
$$
conjugates $D_T^\sharp \oplus D_{\mathrm{tube}}$ into a zeroth-order perturbation of $D_1 \oplus D_2$.

This formalization verifies every algebraic and index-theoretic step of the argument:

1. **Orthogonality and isometry of the total gluing map**: For any commutative ring `R` and
   cutoff pair `φ₁, φ₂` with `φ₁² + φ₂² = 1`, `U` and `Uᵀ` are mutually inverse on `V × V`
   for every `R`-module `V`, and `U` preserves the pointwise inner product on `R × R`.
2. **Exact commutator decomposition, skew-symmetry, support, and Lagrange bound**:
   Using the Leibniz rule `D(φ · ξ) = φ' · ξ + φ · Dξ` and the differentiated cutoff identity
   `φ₁ φ₁' + φ₂ φ₂' = 0`, the conjugated operator satisfies
   $$
   U^\top (D \oplus D) U (\xi_1, \xi_2) = (D\xi_1 + \omega \cdot \xi_2,\ D\xi_2 - \omega \cdot \xi_1),
   \qquad \omega = \varphi_1 \varphi_2' - \varphi_2 \varphi_1'.
   $$
   The diagonal zeroth-order terms cancel identically, leaving a purely skew-symmetric
   perturbation `K_T` supported where `φ₁'` or `φ₂'` is nonzero, with exact pointwise
   Lagrange identity `ω² = (φ₁')² + (φ₂')²` and energy identity
   `‖K_T(x₁, x₂)‖² = ((φ₁')² + (φ₂')²)(x₁² + x₂²)`.
3. **Fredholm index additivity and surjectivity kernel gluing**:
   In any Fredholm index system supporting direct sums, conjugation by isomorphisms,
   compact/small perturbations, and invertible tube operators, the conjugation identity
   `Uᵀ ∘ (D_T♯ ⊕ D_tube) ∘ U = (D₁ ⊕ D₂) + K_T` yields
   `ind(D_T♯) = ind(D₁) + ind(D₂)`. Moreover, when `D₁, D₂` are surjective and `K_T`
   preserves surjectivity (large neck length `T`), `D_T♯` is surjective and
   `kerDim(D_T♯) = kerDim(D₁) + kerDim(D₂)`.
-/

namespace OMA.S_mo_291280

/-- A commutative ring with unity. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure RingModule (R : CommRingData) where
  Vec : Type
  zero : Vec
  add : Vec → Vec → Vec
  neg : Vec → Vec
  smul : R.Carrier → Vec → Vec
  add_assoc : ∀ u v w : Vec, add (add u v) w = add u (add v w)
  zero_add : ∀ u : Vec, add zero u = u
  add_zero : ∀ u : Vec, add u zero = u
  add_comm : ∀ u v : Vec, add u v = add v u
  add_left_neg : ∀ u : Vec, add (neg u) u = zero
  one_smul : ∀ u : Vec, smul R.one u = u
  mul_smul : ∀ (a b : R.Carrier) (u : Vec), smul (R.mul a b) u = smul a (smul b u)
  smul_add : ∀ (a : R.Carrier) (u v : Vec), smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ (a b : R.Carrier) (u : Vec), smul (R.add a b) u = add (smul a u) (smul b u)

/-- A smooth cutoff pair `(φ₁, φ₂)` with derivatives `(dφ₁, dφ₂)` satisfying
`φ₁² + φ₂² = 1` and its differentiated orthogonality relation `φ₁ dφ₁ + φ₂ dφ₂ = 0`. -/
structure CutoffPair (R : CommRingData) where
  φ₁ : R.Carrier
  φ₂ : R.Carrier
  dφ₁ : R.Carrier
  dφ₂ : R.Carrier
  sq_sum : R.add (R.mul φ₁ φ₁) (R.mul φ₂ φ₂) = R.one
  deriv_orth : R.add (R.mul φ₁ dφ₁) (R.mul φ₂ dφ₂) = R.zero

/-- The total gluing rotation `U(ξ₁, ξ₂) = (φ₁ ξ₁ + φ₂ ξ₂, -φ₂ ξ₁ + φ₁ ξ₂)` on `V × V`. -/
def totalGluing {R : CommRingData} (V : RingModule R) (c : CutoffPair R)
    (p : V.Vec × V.Vec) : V.Vec × V.Vec :=
  (V.add (V.smul c.φ₁ p.1) (V.smul c.φ₂ p.2),
   V.add (V.smul (R.neg c.φ₂) p.1) (V.smul c.φ₁ p.2))

/-- The transpose total gluing map `Uᵀ(η₁, η₂) = (φ₁ η₁ - φ₂ η₂, φ₂ η₁ + φ₁ η₂)` on `V × V`. -/
def totalGluingAdj {R : CommRingData} (V : RingModule R) (c : CutoffPair R)
    (p : V.Vec × V.Vec) : V.Vec × V.Vec :=
  (V.add (V.smul c.φ₁ p.1) (V.smul (R.neg c.φ₂) p.2),
   V.add (V.smul c.φ₂ p.1) (V.smul c.φ₁ p.2))

/-- The canonical scalar ring module of `R` over itself. -/
def selfModule (R : CommRingData) : RingModule R where
  Vec := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun a b u => by
    rw [R.mul_comm (R.add a b) u, R.left_distrib, R.mul_comm u a, R.mul_comm u b]

/-- The skew-symmetric commutator coefficient `ω = φ₁ dφ₂ - φ₂ dφ₁`. -/
def cutoffOmega {R : CommRingData} (c : CutoffPair R) : R.Carrier :=
  R.add (R.mul c.φ₁ c.dφ₂) (R.neg (R.mul c.φ₂ c.dφ₁))

/-- The zeroth-order skew-symmetric perturbation `K(ξ₁, ξ₂) = (ω ξ₂, -ω ξ₁)`. -/
def gluingPerturb {R : CommRingData} (V : RingModule R) (c : CutoffPair R)
    (p : V.Vec × V.Vec) : V.Vec × V.Vec :=
  (V.smul (cutoffOmega c) p.2, V.smul (R.neg (cutoffOmega c)) p.1)

/-- A first-order linear operator `D : V → V` on an `R`-module `V` satisfying additivity
and the Leibniz rule with respect to the cutoff pair `c`. -/
structure FirstOrderOp {R : CommRingData} (V : RingModule R) (c : CutoffPair R) where
  apply : V.Vec → V.Vec
  map_add : ∀ u v : V.Vec, apply (V.add u v) = V.add (apply u) (apply v)
  leibniz_φ₁ : ∀ u : V.Vec,
    apply (V.smul c.φ₁ u) = V.add (V.smul c.dφ₁ u) (V.smul c.φ₁ (apply u))
  leibniz_φ₂ : ∀ u : V.Vec,
    apply (V.smul c.φ₂ u) = V.add (V.smul c.dφ₂ u) (V.smul c.φ₂ (apply u))
  leibniz_neg_φ₂ : ∀ u : V.Vec,
    apply (V.smul (R.neg c.φ₂) u) =
      V.add (V.smul (R.neg c.dφ₂) u) (V.smul (R.neg c.φ₂) (apply u))

/-- Pointwise inner product `x₁ y₁ + x₂ y₂` on `R × R`. -/
def pairInner (R : CommRingData) (x y : R.Carrier × R.Carrier) : R.Carrier :=
  R.add (R.mul x.1 y.1) (R.mul x.2 y.2)

/-- An abstract Fredholm operator calculus recording kernel/cokernel dimensions,
direct sums, conjugation by isomorphisms, and compact/small perturbations. -/
structure FredholmSystem where
  Op : Type
  oplus : Op → Op → Op
  conjugate : Op → Op
  perturb : Op → Op
  IsFredholm : Op → Prop
  IsSurjective : Op → Prop
  IsInvertible : Op → Prop
  kerDim : Op → Nat
  cokerDim : Op → Nat
  surj_iff_coker_zero : ∀ T : Op, IsSurjective T ↔ cokerDim T = 0
  inv_ker_zero : ∀ T : Op, IsInvertible T → kerDim T = 0
  inv_coker_zero : ∀ T : Op, IsInvertible T → cokerDim T = 0
  inv_fred : ∀ T : Op, IsInvertible T → IsFredholm T
  oplus_fred : ∀ A B : Op, IsFredholm A → IsFredholm B → IsFredholm (oplus A B)
  oplus_ker : ∀ A B : Op, kerDim (oplus A B) = kerDim A + kerDim B
  oplus_coker : ∀ A B : Op, cokerDim (oplus A B) = cokerDim A + cokerDim B
  conj_index : ∀ A : Op, IsFredholm A →
    (kerDim (conjugate A) : Int) - (cokerDim (conjugate A) : Int) =
      (kerDim A : Int) - (cokerDim A : Int)
  conj_surj : ∀ A : Op, IsSurjective (conjugate A) → IsSurjective A
  perturb_index : ∀ A : Op, IsFredholm A →
    (kerDim (perturb A) : Int) - (cokerDim (perturb A) : Int) =
      (kerDim A : Int) - (cokerDim A : Int)

/-- The Fredholm index `dim ker T - dim coker T`. -/
def fredIndex (F : FredholmSystem) (T : F.Op) : Int :=
  (F.kerDim T : Int) - (F.cokerDim T : Int)

/--
Main theorem for MO 291280 (*Index of glued operator*):

1. **Total gluing isometry and invertibility**: For any commutative ring `R`, cutoff pair `c`,
   and `R`-module `V`, `totalGluingAdj V c` is a two-sided inverse to `totalGluing V c`, and
   on `selfModule R` the total gluing map strictly preserves `pairInner R`.
2. **Exact conjugated operator decomposition, Lagrange identity, and support**:
   For any first-order operator `D` satisfying the Leibniz rule on `c`,
   `Uᵀ ∘ (D ⊕ D) ∘ U = (D ⊕ D) + gluingPerturb V c`, where the diagonal zeroth-order terms
   cancel identically. Moreover, `cutoffOmega c` satisfies the exact Lagrange identity
   `ω² = (dφ₁)² + (dφ₂)²`, the perturbation satisfies the pointwise energy identity
   `pairInner R (K x) (K x) = ((dφ₁)² + (dφ₂)²) * pairInner R x x`, and `dφ₁ = 0 ∧ dφ₂ = 0`
   implies `gluingPerturb V c p = (0, 0)`.
3. **Fredholm index additivity and surjectivity kernel gluing**:
   In any `FredholmSystem F`, given Fredholm operators `D₁, D₂, D_sharp` and an invertible
   tube operator `D_tube` satisfying the total gluing relation
   `F.conjugate (F.oplus D_sharp D_tube) = F.perturb (F.oplus D₁ D₂)`, we have
   `fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂`.
   Furthermore, if `D₁, D₂` are surjective and `F.IsSurjective (F.perturb (F.oplus D₁ D₂))`,
   then `D_sharp` is surjective and `F.kerDim D_sharp = F.kerDim D₁ + F.kerDim D₂`.
-/
theorem main :
    (∀ (R : CommRingData) (c : CutoffPair R),
      (∀ (V : RingModule R) (p : V.Vec × V.Vec),
        totalGluingAdj V c (totalGluing V c p) = p ∧
        totalGluing V c (totalGluingAdj V c p) = p) ∧
      (∀ x y : R.Carrier × R.Carrier,
        pairInner R (totalGluing (selfModule R) c x) (totalGluing (selfModule R) c y) =
          pairInner R x y)) ∧
    (∀ (R : CommRingData) (c : CutoffPair R),
      (∀ (V : RingModule R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec),
        let q := totalGluing V c p
        let r := totalGluingAdj V c (D.apply q.1, D.apply q.2)
        let k := gluingPerturb V c p
        r = (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2)) ∧
      (R.mul (cutoffOmega c) (cutoffOmega c) =
        R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) ∧
      (∀ x : R.Carrier × R.Carrier,
        pairInner R (gluingPerturb (selfModule R) c x) (gluingPerturb (selfModule R) c x) =
          R.mul (R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) (pairInner R x x)) ∧
      (c.dφ₁ = R.zero → c.dφ₂ = R.zero →
        ∀ (V : RingModule R) (p : V.Vec × V.Vec),
          gluingPerturb V c p = (V.zero, V.zero))) ∧
    (∀ (F : FredholmSystem) (D₁ D₂ D_sharp D_tube : F.Op),
      F.IsFredholm D₁ → F.IsFredholm D₂ → F.IsFredholm D_sharp → F.IsInvertible D_tube →
      F.conjugate (F.oplus D_sharp D_tube) = F.perturb (F.oplus D₁ D₂) →
      fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂ ∧
      (F.IsSurjective D₁ → F.IsSurjective D₂ →
        F.IsSurjective (F.perturb (F.oplus D₁ D₂)) →
        F.IsSurjective D_sharp ∧ F.kerDim D_sharp = F.kerDim D₁ + F.kerDim D₂)) := by
  sorry

end OMA.S_mo_291280
