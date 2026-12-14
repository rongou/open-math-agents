import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Hall algebras and recollement

Formalization of MathOverflow 499084:
Given a finite quiver $Q$, its path algebra $A = \mathbb{F}_p Q$, and a vertex idempotent
$e \in A$, there is a recollement relating the three module categories
$$A/(AeA)\text{-mod}, \qquad A\text{-mod}, \qquad eAe\text{-mod},$$
and one asks how the corresponding Ringel–Hall algebras $H(A/(AeA))$, $H(A)$, and $H(eAe)$
are related — in particular whether algebra homomorphisms exist between $H(eAe)$ and $H(A)$.

We formalize:
1. **General recollement over any ring $A$ and idempotent $e \in A$ ($e^2 = e$)**:
   the corner ring `CornerRing A e` ($= eAe$) and the exact restriction functor
   `jStarMod e M` ($= eM$) preserve short exact sequences, and $\ker(j^*)$ is a Serre
   subcategory (closed under extensions, submodules, and quotients).
2. **Concrete $A_2$ path algebra $A = T_2(\mathbb{F}_p)$** (lower-triangular $2 \times 2$
   matrices over $\mathbb{F}_p$) with vertex idempotent $e_1 = \operatorname{diag}(1, 0)$:
   $e_1 A e_1 \cong \mathbb{F}_p$, $A/(Ae_1A) \cong \mathbb{F}_p$, and exact submodule
   classifications for the concrete `T2 p`-modules `ModS1 p`, `ModS2 p`, `ModP1 p`, and
   `ModS1 p × ModS2 p` witnessing the Hall multiplication $[S_1][S_2] = [S_1 \oplus S_2] + [P_1]$
   vs $[S_2][S_1] = [S_1 \oplus S_2]$.
3. **Concrete Ringel–Hall algebras $H(\mathbb{F}_p\text{-vec})$ and $H(\mathbb{F}_p A_2)$**:
   exact Grassmannian count `Nat.card {U : Submodule (ZMod p) (Fin 2 → ZMod p) // finrank = 1} = p + 1`
   matching the divided-power basis `hallVecBasis p`, and the PBW operator realization
   `HallA2 p ⊆ Module.End ℚ ((ℕ × ℕ × ℕ) →₀ ℚ)` satisfying the exact Hall / $q$-Serre relations
   $xy - yx = z$, $xz = pzx$, $zy = pyz$, and $x^2 y - (p+1)xyx + pyx^2 = 0$.
4. **Recollement–Hall algebra theorem for $A = T_2(\mathbb{F}_p)$**:
   - The Serre inclusion $i_*$ induces an injective algebra hom $H(A/(Ae_1A)) \hookrightarrow H(A)$.
   - Both $j_!$ ($P_1$) and $j_*$ ($S_1$) induce **injective algebra homomorphisms**
     $H(e_1 A e_1) \hookrightarrow H(A)$ (refuting the assumption that no algebra hom
     $H(eAe) \to H(A)$ exists).
   - Conversely, the naive restriction map $j^* : [M] \mapsto [e_1 M]$ fails to be an algebra
     homomorphism $H(A) \to H(e_1 A e_1)$ because $[S_2] \mapsto 1$, $[S_1], [P_1] \mapsto X$
     forces $2X = X$.
-/

namespace OMA.S_mo_499084

/-! ### Part 1 definitions: Corner ring `eAe` and exact functor `j* : M ↦ eM` -/

/-- The corner ring `eAe = {x : A // e * x = x ∧ x * e = x}` of an idempotent `e : A`. -/
def CornerRing (A : Type*) [Ring A] (e : A) : Type _ :=
  {x : A // e * x = x ∧ x * e = x}

namespace CornerRing

variable {A : Type*} [Ring A] {e : A}

instance : Zero (CornerRing A e) where
  zero := ⟨0, by simp⟩

instance : Add (CornerRing A e) where
  add x y := ⟨x.1 + y.1, by
    refine ⟨?_, ?_⟩
    · rw [mul_add, x.2.1, y.2.1]
    · rw [add_mul, x.2.2, y.2.2]⟩

instance : Neg (CornerRing A e) where
  neg x := ⟨-x.1, by
    refine ⟨?_, ?_⟩
    · rw [mul_neg, x.2.1]
    · rw [neg_mul, x.2.2]⟩

instance : Sub (CornerRing A e) where
  sub x y := x + (-y)

instance : Mul (CornerRing A e) where
  mul x y := ⟨x.1 * y.1, by
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, x.2.1]
    · rw [mul_assoc, y.2.2]⟩

instance : AddCommGroup (CornerRing A e) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Ring structure on `CornerRing A e` when `e` is idempotent (`e * e = e`), with unit `e`. -/
instance [he : Fact (e * e = e)] : Ring (CornerRing A e) where
  one := ⟨e, he.out, he.out⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext a.2.1
  mul_one a := Subtype.ext a.2.2
  left_distrib a b c := Subtype.ext (mul_add a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (add_mul a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)

end CornerRing

/-- The restriction `j* M = eM = {m : M // e • m = m}` of a left `A`-module `M`. -/
def jStarMod {A : Type*} [Ring A] (e : A) (M : Type*) [AddCommGroup M] [Module A M] : Type _ :=
  {m : M // e • m = m}

namespace jStarMod

variable {A : Type*} [Ring A] {e : A} {M : Type*} [AddCommGroup M] [Module A M]

instance : Zero (jStarMod e M) where
  zero := ⟨0, smul_zero e⟩

instance : Add (jStarMod e M) where
  add x y := ⟨x.1 + y.1, by rw [smul_add, x.2, y.2]⟩

instance : Neg (jStarMod e M) where
  neg x := ⟨-x.1, by rw [smul_neg, x.2]⟩

instance : Sub (jStarMod e M) where
  sub x y := x + (-y)

instance : AddCommGroup (jStarMod e M) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Left `CornerRing A e`-module structure on `jStarMod e M = eM`. -/
instance [he : Fact (e * e = e)] : Module (CornerRing A e) (jStarMod e M) where
  smul r x := ⟨r.1 • x.1, by rw [← mul_smul, r.2.1]⟩
  one_smul x := Subtype.ext x.2
  mul_smul r s x := Subtype.ext (mul_smul r.1 s.1 x.1)
  smul_zero r := Subtype.ext (smul_zero r.1)
  smul_add r x y := Subtype.ext (smul_add r.1 x.1 y.1)
  add_smul r s x := Subtype.ext (add_smul r.1 s.1 x.1)
  zero_smul x := Subtype.ext (zero_smul A x.1)

/-- Action of `j*` on an `A`-linear map `f : M →ₗ[A] N`. -/
def map {N : Type*} [AddCommGroup N] [Module A N] [he : Fact (e * e = e)] (f : M →ₗ[A] N) :
    jStarMod e M →ₗ[CornerRing A e] jStarMod e N where
  toFun x := ⟨f x.1, by rw [← map_smul, x.2]⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul f r.1 x.1)

end jStarMod

/-! ### Part 2 definitions: Concrete `A₂` path algebra `T₂(𝔽_p)` and its indecomposables -/

/-- The path algebra `𝔽_p A₂` realized as lower-triangular `2 × 2` matrices over `ZMod p`. -/
def T2 (p : ℕ) : Subring (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  carrier := {M | M 0 1 = 0}
  mul_mem' {A B} hA hB := by
    have hA' : A 0 1 = 0 := hA
    have hB' : B 0 1 = 0 := hB
    change (A * B) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA', hB']
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    change A 0 1 + B 0 1 = 0
    rw [hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by
    change -A 0 1 = 0
    rw [hA, neg_zero]

/-- The vertex-1 idempotent `e₁ = diag(1, 0) ∈ T₂(𝔽_p)`. -/
def e1 (p : ℕ) : T2 p :=
  ⟨!![1, 0; 0, 0], rfl⟩

/-- The projection `T₂(𝔽_p) →+* 𝔽_p` onto the `(1, 1)` entry (whose kernel is `A e₁ A`). -/
def proj2 (p : ℕ) : T2 p →+* ZMod p where
  toFun M := M.1 1 1
  map_one' := rfl
  map_mul' A B := by
    have hB' : B.1 0 1 = 0 := B.2
    change (A.1 * B.1) 1 1 = A.1 1 1 * B.1 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hB']
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Simple module `S₁` at vertex 1 for `T₂(𝔽_p)`. -/
structure ModS1 (p : ℕ) where
  val : ZMod p

namespace ModS1

instance (p : ℕ) : Zero (ModS1 p) where zero := ⟨0⟩
instance (p : ℕ) : Add (ModS1 p) where add x y := ⟨x.val + y.val⟩
instance (p : ℕ) : Neg (ModS1 p) where neg x := ⟨-x.val⟩
instance (p : ℕ) : Sub (ModS1 p) where sub x y := x + (-y)

instance (p : ℕ) : AddCommGroup (ModS1 p) where
  add_assoc a b c := by cases a; cases b; cases c; change ModS1.mk _ = ModS1.mk _; congr 1; exact add_assoc _ _ _
  zero_add a := by cases a; change ModS1.mk _ = ModS1.mk _; congr 1; exact zero_add _
  add_zero a := by cases a; change ModS1.mk _ = ModS1.mk _; congr 1; exact add_zero _
  add_comm a b := by cases a; cases b; change ModS1.mk _ = ModS1.mk _; congr 1; exact add_comm _ _
  neg_add_cancel a := by cases a; change ModS1.mk _ = ModS1.mk _; congr 1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (p : ℕ) : SMul (T2 p) (ModS1 p) where
  smul M x := ⟨M.1 0 0 * x.val⟩

instance (p : ℕ) : Module (T2 p) (ModS1 p) where
  one_smul x := by
    cases x with | mk v =>
    change ModS1.mk ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * v) = ModS1.mk v
    simp
  mul_smul A B x := by
    cases x with | mk v =>
    change ModS1.mk ((A.1 * B.1) 0 0 * v) = ModS1.mk (A.1 0 0 * (B.1 0 0 * v))
    have hA : A.1 0 1 = 0 := A.2
    congr 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, mul_assoc]
  smul_zero A := by
    change ModS1.mk (A.1 0 0 * 0) = ModS1.mk 0
    rw [mul_zero]
  smul_add A x y := by
    cases x; cases y
    change ModS1.mk (A.1 0 0 * (_ + _)) = ModS1.mk (A.1 0 0 * _ + A.1 0 0 * _)
    rw [mul_add]
  add_smul A B x := by
    cases x
    change ModS1.mk ((A.1 0 0 + B.1 0 0) * _) = ModS1.mk (A.1 0 0 * _ + B.1 0 0 * _)
    rw [add_mul]
  zero_smul x := by
    cases x with | mk v =>
    change ModS1.mk ((0 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * v) = ModS1.mk 0
    simp

end ModS1

/-- Simple module `S₂` at vertex 2 for `T₂(𝔽_p)`. -/
structure ModS2 (p : ℕ) where
  val : ZMod p

namespace ModS2

instance (p : ℕ) : Zero (ModS2 p) where zero := ⟨0⟩
instance (p : ℕ) : Add (ModS2 p) where add x y := ⟨x.val + y.val⟩
instance (p : ℕ) : Neg (ModS2 p) where neg x := ⟨-x.val⟩
instance (p : ℕ) : Sub (ModS2 p) where sub x y := x + (-y)

instance (p : ℕ) : AddCommGroup (ModS2 p) where
  add_assoc a b c := by cases a; cases b; cases c; change ModS2.mk _ = ModS2.mk _; congr 1; exact add_assoc _ _ _
  zero_add a := by cases a; change ModS2.mk _ = ModS2.mk _; congr 1; exact zero_add _
  add_zero a := by cases a; change ModS2.mk _ = ModS2.mk _; congr 1; exact add_zero _
  add_comm a b := by cases a; cases b; change ModS2.mk _ = ModS2.mk _; congr 1; exact add_comm _ _
  neg_add_cancel a := by cases a; change ModS2.mk _ = ModS2.mk _; congr 1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (p : ℕ) : SMul (T2 p) (ModS2 p) where
  smul M x := ⟨M.1 1 1 * x.val⟩

instance (p : ℕ) : Module (T2 p) (ModS2 p) where
  one_smul x := by
    cases x with | mk v =>
    change ModS2.mk ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * v) = ModS2.mk v
    simp
  mul_smul A B x := by
    cases x with | mk v =>
    change ModS2.mk ((A.1 * B.1) 1 1 * v) = ModS2.mk (A.1 1 1 * (B.1 1 1 * v))
    have hB : B.1 0 1 = 0 := B.2
    congr 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hB, mul_assoc]
  smul_zero A := by
    change ModS2.mk (A.1 1 1 * 0) = ModS2.mk 0
    rw [mul_zero]
  smul_add A x y := by
    cases x; cases y
    change ModS2.mk (A.1 1 1 * (_ + _)) = ModS2.mk (A.1 1 1 * _ + A.1 1 1 * _)
    rw [mul_add]
  add_smul A B x := by
    cases x
    change ModS2.mk ((A.1 1 1 + B.1 1 1) * _) = ModS2.mk (A.1 1 1 * _ + B.1 1 1 * _)
    rw [add_mul]
  zero_smul x := by
    cases x with | mk v =>
    change ModS2.mk ((0 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * v) = ModS2.mk 0
    simp

end ModS2

/-- Indecomposable projective-injective module `P₁ = T₂(𝔽_p) e₁` (carrier `Fin 2 → ZMod p`). -/
structure ModP1 (p : ℕ) where
  vec : Fin 2 → ZMod p

namespace ModP1

instance (p : ℕ) : Zero (ModP1 p) where zero := ⟨0⟩
instance (p : ℕ) : Add (ModP1 p) where add x y := ⟨x.vec + y.vec⟩
instance (p : ℕ) : Neg (ModP1 p) where neg x := ⟨-x.vec⟩
instance (p : ℕ) : Sub (ModP1 p) where sub x y := x + (-y)

instance (p : ℕ) : AddCommGroup (ModP1 p) where
  add_assoc a b c := by cases a; cases b; cases c; change ModP1.mk _ = ModP1.mk _; congr 1; exact add_assoc _ _ _
  zero_add a := by cases a; change ModP1.mk _ = ModP1.mk _; congr 1; exact zero_add _
  add_zero a := by cases a; change ModP1.mk _ = ModP1.mk _; congr 1; exact add_zero _
  add_comm a b := by cases a; cases b; change ModP1.mk _ = ModP1.mk _; congr 1; exact add_comm _ _
  neg_add_cancel a := by cases a; change ModP1.mk _ = ModP1.mk _; congr 1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (p : ℕ) : SMul (T2 p) (ModP1 p) where
  smul M x := ⟨M.1.mulVec x.vec⟩

instance (p : ℕ) : Module (T2 p) (ModP1 p) where
  one_smul x := by
    cases x with | mk v =>
    change ModP1.mk ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) = ModP1.mk v
    simp
  mul_smul A B x := by
    cases x with | mk v =>
    change ModP1.mk ((A.1 * B.1).mulVec v) = ModP1.mk (A.1.mulVec (B.1.mulVec v))
    rw [Matrix.mulVec_mulVec]
  smul_zero A := by
    change ModP1.mk (A.1.mulVec 0) = ModP1.mk 0
    simp
  smul_add A x y := by
    cases x; cases y
    change ModP1.mk (A.1.mulVec (_ + _)) = ModP1.mk (A.1.mulVec _ + A.1.mulVec _)
    rw [Matrix.mulVec_add]
  add_smul A B x := by
    cases x
    change ModP1.mk ((A.1 + B.1).mulVec _) = ModP1.mk (A.1.mulVec _ + B.1.mulVec _)
    rw [Matrix.add_mulVec]
  zero_smul x := by
    cases x with | mk v =>
    change ModP1.mk ((0 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) = ModP1.mk 0
    simp

end ModP1

/-! ### Part 3 definitions: Ringel–Hall algebras `H(𝔽_p)` and `H(𝔽_p A₂)` -/

/-- The `p`-integer `[n]_p = 1 + p + ... + p^(n-1)` in `ℚ`. -/
def qInt (p n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (p : ℚ) ^ i

/-- The `p`-factorial `[n]_p! = ∏_{i=1}^n [i]_p` in `ℚ`. -/
def qFact (p n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, qInt p (i + 1)

/-- Divided-power basis `u_n = ([n]_p!)⁻¹ X^n` of the Ringel–Hall algebra `H(𝔽_p-vec) = ℚ[X]`. -/
noncomputable def hallVecBasis (p n : ℕ) : Polynomial ℚ :=
  Polynomial.C (qFact p n)⁻¹ * Polynomial.X ^ n

/-- PBW state space `V = (ℕ × ℕ × ℕ) →₀ ℚ` indexing monomials `y^b z^c x^a`. -/
abbrev PBWSpace := (ℕ × ℕ × ℕ) →₀ ℚ

/-- Operator `y = [S₂]` on `PBWSpace`: `e(b, c, a) ↦ e(b + 1, c, a)`. -/
noncomputable def opY : Module.End ℚ PBWSpace :=
  Finsupp.lsum ℚ fun t =>
    LinearMap.smulRight LinearMap.id (Finsupp.single (t.1 + 1, t.2.1, t.2.2) (1 : ℚ))

/-- Operator `z = [P₁]` on `PBWSpace`: `e(b, c, a) ↦ p^b · e(b, c + 1, a)`. -/
noncomputable def opZ (p : ℕ) : Module.End ℚ PBWSpace :=
  Finsupp.lsum ℚ fun t =>
    LinearMap.smulRight LinearMap.id
      (Finsupp.single (t.1, t.2.1 + 1, t.2.2) ((p : ℚ) ^ t.1))

/-- Operator `x = [S₁]` on `PBWSpace`:
`e(b, c, a) ↦ p^c · e(b, c, a + 1) + [b]_p · e(b - 1, c + 1, a)`. -/
noncomputable def opX (p : ℕ) : Module.End ℚ PBWSpace :=
  Finsupp.lsum ℚ fun t =>
    LinearMap.smulRight LinearMap.id
      (Finsupp.single (t.1, t.2.1, t.2.2 + 1) ((p : ℚ) ^ t.2.1) +
        if t.1 = 0 then 0 else Finsupp.single (t.1 - 1, t.2.1 + 1, t.2.2) (qInt p t.1))

/-- Concrete Ringel–Hall algebra `H(𝔽_p A₂)` generated by `opY`, `opZ p`, `opX p` in `End_ℚ(V)`. -/
noncomputable def HallA2 (p : ℕ) : Subalgebra ℚ (Module.End ℚ PBWSpace) :=
  Algebra.adjoin ℚ {opY, opZ p, opX p}

/-- Main theorem for MathOverflow 499084:
General recollement exactness and Serre kernel for an idempotent `e ∈ A`; concrete `A₂`
path algebra `T₂(𝔽_p)` with corner/quotient rings and module submodule counts; exact
Ringel–Hall algebra `H(𝔽_p A₂)` relations and Grassmannian count; and the recollement
algebra-homomorphism theorem (injective `i_*`, `j_!`, `j_*` into `H(A)`, and obstruction
to a multiplicative `j*` pushforward). -/
theorem main :
    -- (1) General recollement over any ring `A` and idempotent `e ∈ A`:
    -- `j* : M ↦ eM` is exact and `ker(j*)` is a Serre subcategory
    (∀ (A : Type) [Ring A] (e : A) [Fact (e * e = e)]
       (L M N : Type) [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M]
       [AddCommGroup N] [Module A N]
       (f : L →ₗ[A] M) (g : M →ₗ[A] N),
      Function.Injective f →
      LinearMap.ker g = LinearMap.range f →
      Function.Surjective g →
      Function.Injective (jStarMod.map (e := e) f) ∧
      LinearMap.ker (jStarMod.map (e := e) g) = LinearMap.range (jStarMod.map (e := e) f) ∧
      Function.Surjective (jStarMod.map (e := e) g) ∧
      (Subsingleton (jStarMod e M) ↔ Subsingleton (jStarMod e L) ∧ Subsingleton (jStarMod e N))) ∧
    -- (2) Concrete `A₂` path algebra `T₂(𝔽_p)` with idempotent `e₁`:
    -- `e₁ A e₁ ≃+* 𝔽_p`, `ker(proj2) = A e₁ A`, and exact submodule classifications of `P₁` and `S₁ × S₂`
    (∀ (p : ℕ) [Fact p.Prime],
      e1 p * e1 p = e1 p ∧
      (have : Fact (e1 p * e1 p = e1 p) := ⟨by
         apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
           simp [e1, Matrix.mul_apply, Fin.sum_univ_two]⟩
       Nonempty (CornerRing (T2 p) (e1 p) ≃+* ZMod p)) ∧
      Function.Surjective (proj2 p) ∧
      (∀ x : T2 p, proj2 p x = 0 ↔ ∃ a b : T2 p, x = a * e1 p * b) ∧
      (∃ U₀ : Submodule (T2 p) (ModP1 p),
        U₀ ≠ ⊥ ∧ U₀ ≠ ⊤ ∧
        ∀ U : Submodule (T2 p) (ModP1 p), U = ⊥ ∨ U = U₀ ∨ U = ⊤) ∧
      (∃ U₁ U₂ : Submodule (T2 p) (ModS1 p × ModS2 p),
        U₁ ≠ U₂ ∧ U₁ ≠ ⊥ ∧ U₁ ≠ ⊤ ∧ U₂ ≠ ⊥ ∧ U₂ ≠ ⊤ ∧
        ∀ U : Submodule (T2 p) (ModS1 p × ModS2 p),
          U = ⊥ ∨ U = U₁ ∨ U = U₂ ∨ U = ⊤)) ∧
    -- (3) Exact Grassmannian count in `𝔽_p²` matching `hallVecBasis`, and exact Hall / `q`-Serre
    -- relations in `HallA2 p`
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card {U : Submodule (ZMod p) (Fin 2 → ZMod p) // Module.finrank (ZMod p) U = 1} = p + 1 ∧
      hallVecBasis p 1 * hallVecBasis p 1 = ((p : ℚ) + 1) • hallVecBasis p 2 ∧
      ∃ x y z : HallA2 p,
        x.1 = opX p ∧ y.1 = opY ∧ z.1 = opZ p ∧
        x * y - y * x = z ∧
        x * y ≠ y * x ∧
        x * z = (p : ℚ) • (z * x) ∧
        z * y = (p : ℚ) • (y * z) ∧
        x ^ 2 * y - ((p : ℚ) + 1) • (x * y * x) + (p : ℚ) • (y * x ^ 2) = 0) ∧
    -- (4) Recollement–Hall algebra theorem on `T₂(𝔽_p)`:
    -- injective algebra embeddings `i_*`, `j_!`, `j_*` from `H(𝔽_p)` into `H(𝔽_p A₂)`,
    -- and obstruction to any multiplicative `j*` pushforward `H(𝔽_p A₂) → H(𝔽_p)`
    (∀ (p : ℕ) [Fact p.Prime],
      (∃ ι_serre : Polynomial ℚ →ₐ[ℚ] HallA2 p,
        Function.Injective ι_serre ∧
        ∀ n : ℕ, (ι_serre (hallVecBasis p n)).1 = (qFact p n)⁻¹ • opY ^ n) ∧
      (∃ ι_left : Polynomial ℚ →ₐ[ℚ] HallA2 p,
        Function.Injective ι_left ∧
        ∀ n : ℕ, (ι_left (hallVecBasis p n)).1 = (qFact p n)⁻¹ • (opZ p) ^ n) ∧
      (∃ ι_right : Polynomial ℚ →ₐ[ℚ] HallA2 p,
        Function.Injective ι_right ∧
        ∀ n : ℕ, (ι_right (hallVecBasis p n)).1 = (qFact p n)⁻¹ • (opX p) ^ n) ∧
      (¬ ∃ Ψ : HallA2 p →+* Polynomial ℚ,
        ∀ x y z : HallA2 p, x.1 = opX p → y.1 = opY → z.1 = opZ p →
          Ψ y = 1 ∧ Ψ x = Polynomial.X ∧ Ψ z = Polynomial.X)) := by
  sorry

end OMA.S_mo_499084
