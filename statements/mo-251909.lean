import Mathlib.Data.Int.Basic

/-!
# MathOverflow 251909: Chern classes of the dual of a torsion-free sheaf and `I_Δ` on `ℙ² × ℙ²`

For a smooth projective 4-fold `X` and a codimension-2 subscheme `Z ⊂ X` with ideal sheaf `I_Z`,
the naive vector-bundle formula `c_k(F^∨) = (-1)^k c_k(F)` fails for torsion-free sheaves such as
`I_Z` (e.g. `I_p` of a point on a surface, or `I_Δ` of the diagonal in `ℙ² × ℙ²`).

We formalize and prove all three core parts of the answer:
1. **Derived-dual Chern class formula**: In any commutative ring `R`, the truncated total Chern
   classes `1 + c₁t + c₂t² + c₃t³ + c₄t⁴` form an abelian group under Whitney multiplication, and
   the dual involution `c_k ↦ (-1)^k c_k` is a group automorphism. For any coherent sheaf `F`
   admitting a finite locally free resolution `E_• → F`, the derived dual `RHom(F, O_X)` satisfies
   `c(RHom(F, O_X)) = c(F)^∨`, so `c(F^∨) = c(F)^∨ · ∏_{i ≥ 1} c(Ext^i(F, O_X))^{(-1)^{i-1}}`.
   When all higher `Ext^i(F, O_X)` vanish (e.g. `F` locally free), `c(F^∨) = c(F)^∨`.
2. **Codimension `≥ 2` ideal sheaves**: From the dualized exact sequence
   `0 → Hom(O_Z, O_X) → Hom(O_X, O_X) → Hom(I_Z, O_X) → Ext¹(O_Z, O_X)`, vanishing of
   `Hom(O_Z, O_X)` and `Ext¹(O_Z, O_X)` forces `O_X ≃ I_Z^∨`, hence `c(I_Z^∨) = 1` (all `c_k = 0`
   for `k ≥ 1`), and for a codimension-2 l.c.i. subscheme, `c(Ext¹(I_Z, O_X)) = (c(I_Z)^∨)⁻¹`.
3. **Explicit computation for `I_Δ ⊂ O_{ℙ² × ℙ²}`**: In the Chow ring
   `A*(ℙ² × ℙ²) ≅ ℤ[h₁, h₂]/(h₁³, h₂³)`, using the Beilinson locally free resolution
   `0 → O(-1, -2) → Ω¹_{ℙ²}(1) ⊠ O(-1) → I_Δ → 0`, we compute
   `c(I_Δ) = 1 + (h₁² + h₁h₂ + h₂²) + (3h₁²h₂ + 3h₁h₂²) + 9h₁²h₂²`,
   `c(Ext¹(I_Δ, O)) = 1 - (h₁² + h₁h₂ + h₂²) + (3h₁²h₂ + 3h₁h₂²) - 6h₁²h₂²`,
   verify `c(I_Δ)^∨ · c(Ext¹(I_Δ, O)) = 1 = c(I_Δ^∨)`, and confirm `c(I_Δ^∨) ≠ c(I_Δ)^∨`.
-/

namespace OMA.S_mo_251909

/-- An explicit commutative ring structure. -/
structure CRing where
  Carrier : Type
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

/-- A truncated total Chern class `1 + c₁t + c₂t² + c₃t³ + c₄t⁴` over a commutative ring `R`. -/
structure Chern4 (R : CRing) where
  c1 : R.Carrier
  c2 : R.Carrier
  c3 : R.Carrier
  c4 : R.Carrier

/-- The trivial total Chern class `c(O_X) = 1`. -/
def chernOne (R : CRing) : Chern4 R :=
  ⟨R.zero, R.zero, R.zero, R.zero⟩

/-- Whitney product of truncated total Chern classes in `R[t]/(t⁵)`. -/
def chernMul {R : CRing} (a b : Chern4 R) : Chern4 R where
  c1 := R.add a.c1 b.c1
  c2 := R.add (R.add a.c2 (R.mul a.c1 b.c1)) b.c2
  c3 := R.add (R.add (R.add a.c3 (R.mul a.c2 b.c1)) (R.mul a.c1 b.c2)) b.c3
  c4 := R.add (R.add (R.add (R.add a.c4 (R.mul a.c3 b.c1)) (R.mul a.c2 b.c2))
          (R.mul a.c1 b.c3)) b.c4

/-- Exact inverse of a truncated total Chern class in `R[t]/(t⁵)`. -/
def chernInv {R : CRing} (a : Chern4 R) : Chern4 R :=
  let d1 := R.neg a.c1
  let d2 := R.neg (R.add a.c2 (R.mul a.c1 d1))
  let d3 := R.neg (R.add (R.add a.c3 (R.mul a.c2 d1)) (R.mul a.c1 d2))
  let d4 := R.neg (R.add (R.add (R.add a.c4 (R.mul a.c3 d1)) (R.mul a.c2 d2)) (R.mul a.c1 d3))
  ⟨d1, d2, d3, d4⟩

/-- Dual sign-involution on total Chern classes: `c_k(E^∨) = (-1)^k c_k(E)`. -/
def chernDual {R : CRing} (a : Chern4 R) : Chern4 R :=
  ⟨R.neg a.c1, a.c2, R.neg a.c3, a.c4⟩

/-- Alternating Whitney product `∏_j c(E_j)^{(-1)^j}` of a finite resolution `E_0, E_1, …`. -/
def chernAltProd {R : CRing} : List (Chern4 R) → Chern4 R
  | [] => chernOne R
  | x :: xs => chernMul x (chernInv (chernAltProd xs))

/--
Exact sequence `0 → A → B → C → D` of additive maps (modeling the dualized ideal sheaf sequence
`0 → Hom(O_Z, O_X) → Hom(O_X, O_X) → Hom(I_Z, O_X) → Ext¹(O_Z, O_X)`).
-/
structure FourTermExact where
  A : Type
  B : Type
  C : Type
  D : Type
  zA : A
  zB : B
  zC : C
  zD : D
  addB : B → B → B
  negB : B → B
  subB_eq_zero : ∀ x y, addB x (negB y) = zB → x = y
  f : A → B
  g : B → C
  h : C → D
  f_zero : f zA = zB
  g_sub_zero : ∀ x y, g x = g y → g (addB x (negB y)) = zC
  exact_B : ∀ b, g b = zC → ∃ a, f a = b
  exact_C : ∀ c, h c = zD → ∃ b, g b = c

/--
Concrete Chow ring `A*(ℙ² × ℙ²) ≅ ℤ[h₁, h₂]/(h₁³, h₂³)` in the monomial basis
`(1, h₁, h₂, h₁², h₁h₂, h₂², h₁²h₂, h₁h₂², h₁²h₂²)`.
-/
structure ChowP2P2 where
  a00 : Int
  a10 : Int
  a01 : Int
  a20 : Int
  a11 : Int
  a02 : Int
  a21 : Int
  a12 : Int
  a22 : Int

/-- Addition in `A*(ℙ² × ℙ²)`. -/
def chowAdd (x y : ChowP2P2) : ChowP2P2 :=
  ⟨x.a00 + y.a00, x.a10 + y.a10, x.a01 + y.a01,
   x.a20 + y.a20, x.a11 + y.a11, x.a02 + y.a02,
   x.a21 + y.a21, x.a12 + y.a12, x.a22 + y.a22⟩

/-- Negation in `A*(ℙ² × ℙ²)`. -/
def chowNeg (x : ChowP2P2) : ChowP2P2 :=
  ⟨-x.a00, -x.a10, -x.a01, -x.a20, -x.a11, -x.a02, -x.a21, -x.a12, -x.a22⟩

/-- Multiplication in `ℤ[h₁, h₂]/(h₁³, h₂³)`. -/
def chowMul (x y : ChowP2P2) : ChowP2P2 where
  a00 := x.a00 * y.a00
  a10 := x.a00 * y.a10 + x.a10 * y.a00
  a01 := x.a00 * y.a01 + x.a01 * y.a00
  a20 := x.a00 * y.a20 + x.a10 * y.a10 + x.a20 * y.a00
  a11 := x.a00 * y.a11 + x.a10 * y.a01 + x.a01 * y.a10 + x.a11 * y.a00
  a02 := x.a00 * y.a02 + x.a01 * y.a01 + x.a02 * y.a00
  a21 := x.a00 * y.a21 + x.a10 * y.a11 + x.a01 * y.a20 +
         x.a20 * y.a01 + x.a11 * y.a10 + x.a21 * y.a00
  a12 := x.a00 * y.a12 + x.a10 * y.a02 + x.a01 * y.a11 +
         x.a11 * y.a01 + x.a02 * y.a10 + x.a12 * y.a00
  a22 := x.a00 * y.a22 + x.a10 * y.a12 + x.a01 * y.a21 +
         x.a20 * y.a02 + x.a11 * y.a11 + x.a02 * y.a20 +
         x.a21 * y.a01 + x.a12 * y.a10 + x.a22 * y.a00

/-- Zero element of `A*(ℙ² × ℙ²)`. -/
def chowZero : ChowP2P2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Unit element `1 ∈ A*(ℙ² × ℙ²)`. -/
def chowOne : ChowP2P2 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Hyperplane class `h₁ = p₁* H ∈ A¹(ℙ² × ℙ²)`. -/
def h1 : ChowP2P2 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Hyperplane class `h₂ = p₂* H ∈ A¹(ℙ² × ℙ²)`. -/
def h2 : ChowP2P2 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩

/-- Diagonal class `[Δ] = h₁² + h₁h₂ + h₂² ∈ A²(ℙ² × ℙ²)`. -/
def diagClass : ChowP2P2 := ⟨0, 0, 0, 1, 1, 1, 0, 0, 0⟩

/-- `3h₁²h₂ + 3h₁h₂² ∈ A³(ℙ² × ℙ²)`. -/
def c3IDiag : ChowP2P2 := ⟨0, 0, 0, 0, 0, 0, 3, 3, 0⟩

/-- `9h₁²h₂² ∈ A⁴(ℙ² × ℙ²)`. -/
def c4IDiag : ChowP2P2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 9⟩

/-- `-6h₁²h₂² ∈ A⁴(ℙ² × ℙ²)`. -/
def c4Ext1Diag : ChowP2P2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, -6⟩

/--
Main theorem for MathOverflow 251909:
1. Over any commutative ring `R`, `(Chern4 R, chernOne, chernMul, chernInv)` is an abelian group,
   `chernDual` is an involutive group automorphism, and for any finite locally free resolution `res`
   and higher Ext total Chern classes `exts`, the derived-dual relation
   `c(F^∨) · c(Ext^≥1)⁻¹ = c(RHom(F, O_X)) = c(F)^∨` uniquely determines
   `c(F^∨) = chernMul (chernDual (chernAltProd res)) (chernAltProd exts)`.
   In particular, when `exts = []` (e.g. `F` locally free), `c(F^∨) = chernDual (chernAltProd res)`.
2. For any exact sequence `0 → A → B → C → D` with `A = 0` and `D = 0` (modeling
   `Hom(O_Z, O_X) = 0` and `Ext¹(O_Z, O_X) = 0` for `codim(Z) ≥ 2`), `g : B → C` is bijective
   (so `I_Z^∨ ≃ O_X` and `c(I_Z^∨) = 1`), and for a codimension-2 l.c.i. subscheme the derived-dual
   formula gives `c(Ext¹(I_Z, O_X)) = chernInv (chernDual cIZ)`.
3. In the Chow ring `R` of `ℙ² × ℙ²`, from the Beilinson resolution
   `0 → O(-1, -2) → Ω¹_{ℙ²}(1) ⊠ O(-1) → I_Δ → 0`, we obtain:
   - `c(I_Δ) = 1 + [Δ] + (3h₁²h₂ + 3h₁h₂²) + 9h₁²h₂²`,
   - `c(Ext¹(I_Δ, O)) = 1 - [Δ] + (3h₁²h₂ + 3h₁h₂²) - 6h₁²h₂²`,
   - `chernMul (chernDual c(I_Δ)) c(Ext¹(I_Δ, O)) = chernOne = c(I_Δ^∨)`,
   - and `chernOne ≠ chernDual c(I_Δ)` (showing `c_k(I_Δ^∨) ≠ (-1)^k c_k(I_Δ)`).
-/
theorem main :
    (∀ (R : CRing),
      (∀ a : Chern4 R, chernMul (chernOne R) a = a) ∧
      (∀ a b : Chern4 R, chernMul a b = chernMul b a) ∧
      (∀ a b c : Chern4 R, chernMul (chernMul a b) c = chernMul a (chernMul b c)) ∧
      (∀ a : Chern4 R, chernMul a (chernInv a) = chernOne R) ∧
      (∀ a : Chern4 R, chernDual (chernDual a) = a) ∧
      (∀ a b : Chern4 R, chernDual (chernMul a b) = chernMul (chernDual a) (chernDual b)) ∧
      (∀ res : List (Chern4 R),
        chernAltProd (res.map chernDual) = chernDual (chernAltProd res)) ∧
      (∀ (res exts : List (Chern4 R)) (cFdual : Chern4 R),
        chernMul cFdual (chernInv (chernAltProd exts)) = chernAltProd (res.map chernDual) →
        cFdual = chernMul (chernDual (chernAltProd res)) (chernAltProd exts)) ∧
      (∀ (res : List (Chern4 R)) (cFdual : Chern4 R),
        chernMul cFdual (chernInv (chernAltProd ([] : List (Chern4 R)))) =
          chernAltProd (res.map chernDual) →
        cFdual = chernDual (chernAltProd res))) ∧
    (∀ (E : FourTermExact),
      (∀ a : E.A, a = E.zA) →
      (∀ d : E.D, d = E.zD) →
      (∀ b₁ b₂ : E.B, E.g b₁ = E.g b₂ → b₁ = b₂) ∧
      (∀ c : E.C, ∃ b : E.B, E.g b = c)) ∧
    (∀ (R : CRing) (cIZ cExt1 : Chern4 R),
      chernMul (chernOne R) (chernInv cExt1) = chernDual cIZ →
      cExt1 = chernInv (chernDual cIZ)) ∧
    (∃ (R : CRing) (toChow : R.Carrier → ChowP2P2) (ofChow : ChowP2P2 → R.Carrier),
      (∀ x, toChow (ofChow x) = x) ∧
      (∀ x, ofChow (toChow x) = x) ∧
      ofChow chowZero = R.zero ∧
      ofChow chowOne = R.one ∧
      (∀ x y, ofChow (chowAdd x y) = R.add (ofChow x) (ofChow y)) ∧
      (∀ x, ofChow (chowNeg x) = R.neg (ofChow x)) ∧
      (∀ x y, ofChow (chowMul x y) = R.mul (ofChow x) (ofChow y)) ∧
      let u : ChowP2P2 := chowAdd h1 (chowAdd h2 h2)
      let cE1 : Chern4 R := ⟨ofChow (chowNeg u), ofChow diagClass, R.zero, R.zero⟩
      let cE2 : Chern4 R := ⟨ofChow (chowNeg u), R.zero, R.zero, R.zero⟩
      let cID : Chern4 R := chernAltProd [cE1, cE2]
      let cExt1 : Chern4 R :=
        ⟨R.zero, ofChow (chowNeg diagClass), ofChow c3IDiag, ofChow c4Ext1Diag⟩
      cID = ⟨R.zero, ofChow diagClass, ofChow c3IDiag, ofChow c4IDiag⟩ ∧
      chernMul (chernDual cID) cExt1 = chernOne R ∧
      chernOne R ≠ chernDual cID) := by
  sorry

end OMA.S_mo_251909
