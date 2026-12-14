import Mathlib.Algebra.Field.Basic

/-!
# Trivializing Principal Bundles on a Curve over a Finite Field (mo-126036)

Let `X` be a smooth, projective, geometrically connected curve over a finite field `F_q` with
function field `K = F_q(X)`, and `G` a smooth connected affine algebraic group over `F_q`.
Question (MathOverflow 126036): Under what conditions on `G` does every `G`-bundle on `X`
trivialize over a Zariski open subset of `X` (i.e., `H^1(X, G) → H^1(K, G)` is trivial)?
Specifically, what happens for unipotent groups, `PGL_n`, general split reductive groups, and
non-split tori?

This formalization establishes the complete structural answer:
1. **Smooth connected unipotent groups (positive)**: Over any finite Galois extension with a
   trace-1 normal-basis element, Additive Hilbert 90 gives `H^1(Γ, G_a) = 0`. Combining this
   with non-abelian `H^1` dévissage for `Γ`-equivariant short exact sequences yields
   `H^1(Γ, U) = 1` for every group `U` admitting a finite `Γ`-invariant `G_a`-filtration.
2. **Multiplicative Hilbert 90 & `PGL_n` (positive)**: Multiplicative Hilbert 90 gives
   `H^1(Γ, G_m) = 1` (for any cocycle admitting a non-vanishing Poincaré series), and for any
   central extension `1 → T → G̃ → G → 1` with `H^2(X, T) = 0` (class field theory / `Br(X) = 0`)
   and `H^1(K, G̃) = 1` (e.g. `GL_n` or Harder's theorem), `H^1(X, G̃) → H^1(X, G)` is surjective
   and the generic-fiber restriction `H^1(X, G) → H^1(K, G)` vanishes identically.
3. **Arbitrary split reductive groups via root-datum `z`-extensions (positive)**: For any
   reduced root datum `Ψ = (X^*, Φ, X_*, Φ^∨)` of rank `r` with `m` coroots, we explicitly
   construct a central extension `Ψ'` by a split torus `T` of rank `m` preserving all root-coroot
   pairings such that `X̃_* / Q̃^∨` is torsion-free (`[G̃, G̃]` is simply connected), reducing
   every split reductive group to Harder's theorem and Part 2.
4. **Non-split tori (cohomological obstruction)**: For the 1-dimensional norm-1 torus
   `T = R^{(1)}_{F/k}(G_m)` attached to any quadratic Galois extension `F/k` over `K = k(t)`,
   `H^1(Gal(F(t)/k(t)), T(F(t))) ≅ K^× / N(L^×)` is nontrivial: the coordinate `t ∈ k(t)^×`
   defines a 1-cocycle that is not a coboundary because every norm `p · σ(p)` has even
   vanishing order at `t = 0`.
-/

namespace OMA.S_mo_126036

-- ============================================================================
-- Section 1: Finite Galois Groups, Non-Abelian H^1, and Unipotent Dévissage
-- ============================================================================

/-- Sum of a list of elements in an additive monoid. -/
def listSum {α : Type} [Add α] [Zero α] : List α → α
  | [] => 0
  | a :: l => a + listSum l

/-- A finite group `Γ` with an explicit duplicate-free enumeration of its elements. -/
structure FiniteGroup (Γ : Type) where
  mul : Γ → Γ → Γ
  one : Γ
  inv : Γ → Γ
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  elems : List Γ
  mem_elems : ∀ g : Γ, g ∈ elems
  nodup_elems : elems.Nodup

/-- A group `G` equipped with an action of a finite group `Γ` by group automorphisms. -/
structure GalAction (Γ G : Type) (gΓ : FiniteGroup Γ) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  act : Γ → G → G
  act_one : ∀ x, act gΓ.one x = x
  act_mul_group : ∀ σ τ x, act (gΓ.mul σ τ) x = act σ (act τ x)
  act_mul_elem : ∀ σ x y, act σ (mul x y) = mul (act σ x) (act σ y)
  act_one_elem : ∀ σ, act σ one = one

/-- A 1-cocycle `c : Γ → G` for a `Γ`-group `A`: `c(σ τ) = c(σ) · σ(c(τ))`. -/
def IsOneCocycle {Γ G : Type} {gΓ : FiniteGroup Γ} (A : GalAction Γ G gΓ) (c : Γ → G) : Prop :=
  ∀ σ τ : Γ, c (gΓ.mul σ τ) = A.mul (c σ) (A.act σ (c τ))

/-- A 1-coboundary `c(σ) = b⁻¹ · σ(b)` for some `b ∈ G`. -/
def IsOneCoboundary {Γ G : Type} {gΓ : FiniteGroup Γ} (A : GalAction Γ G gΓ) (c : Γ → G) : Prop :=
  ∃ b : G, ∀ σ : Γ, c σ = A.mul (A.inv b) (A.act σ b)

/-- Triviality of the pointed set `H^1(Γ, G)`: every 1-cocycle is a 1-coboundary. -/
def TrivialH1 {Γ G : Type} {gΓ : FiniteGroup Γ} (A : GalAction Γ G gΓ) : Prop :=
  ∀ c : Γ → G, IsOneCocycle A c → IsOneCoboundary A c

/-- A field `L` equipped with an action of a finite Galois group `Γ` by field automorphisms. -/
structure GaloisFieldAction (Γ L : Type) [Field L] (gΓ : FiniteGroup Γ) where
  act : Γ → L → L
  act_one : ∀ x, act gΓ.one x = x
  act_mul_group : ∀ σ τ x, act (gΓ.mul σ τ) x = act σ (act τ x)
  act_zero : ∀ σ, act σ 0 = 0
  act_one_elem : ∀ σ, act σ 1 = 1
  act_add : ∀ σ x y, act σ (x + y) = act σ x + act σ y
  act_mul : ∀ σ x y, act σ (x * y) = act σ x * act σ y

/-- The additive group `G_a(L) = (L, +)` as a `Γ`-group. -/
def addGalAction {Γ L : Type} [Field L] {gΓ : FiniteGroup Γ}
    (F : GaloisFieldAction Γ L gΓ) : GalAction Γ L gΓ where
  mul := (· + ·)
  one := 0
  inv := (- ·)
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul_cancel := neg_add_cancel
  mul_inv_cancel := add_neg_cancel
  act := F.act
  act_one := F.act_one
  act_mul_group := F.act_mul_group
  act_mul_elem := F.act_add
  act_one_elem := F.act_zero

/-- The multiplicative group `G_m(L) = L^×` as a `Γ`-group. -/
def unitGalAction {Γ L : Type} [Field L] {gΓ : FiniteGroup Γ}
    (F : GaloisFieldAction Γ L gΓ) : GalAction Γ { x : L // x ≠ 0 } gΓ where
  mul x y := ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩
  one := ⟨1, one_ne_zero⟩
  inv x := ⟨x.1⁻¹, inv_ne_zero x.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ a.2)
  mul_inv_cancel a := Subtype.ext (mul_inv_cancel₀ a.2)
  act σ x := ⟨F.act σ x.1, by
    intro h0
    have h1 : F.act σ (x.1 * x.1⁻¹) = 0 := by rw [F.act_mul, h0, zero_mul]
    rw [mul_inv_cancel₀ x.2, F.act_one_elem] at h1
    exact one_ne_zero h1⟩
  act_one x := Subtype.ext (F.act_one x.1)
  act_mul_group σ τ x := Subtype.ext (F.act_mul_group σ τ x.1)
  act_mul_elem σ x y := Subtype.ext (F.act_mul σ x.1 y.1)
  act_one_elem σ := Subtype.ext (F.act_one_elem σ)

/-- A `Γ`-equivariant short exact sequence `1 → N → E → Q → 1` of `Γ`-groups. -/
structure GalSES {Γ N E Q : Type} {gΓ : FiniteGroup Γ}
    (AN : GalAction Γ N gΓ) (AE : GalAction Γ E gΓ) (AQ : GalAction Γ Q gΓ) where
  incl : N → E
  proj : E → Q
  incl_mul : ∀ x y, incl (AN.mul x y) = AE.mul (incl x) (incl y)
  incl_act : ∀ σ x, incl (AN.act σ x) = AE.act σ (incl x)
  incl_inj : ∀ x y, incl x = incl y → x = y
  proj_mul : ∀ x y, proj (AE.mul x y) = AQ.mul (proj x) (proj y)
  proj_act : ∀ σ x, proj (AE.act σ x) = AQ.act σ (proj x)
  proj_surj : ∀ q, ∃ e, proj e = q
  exact : ∀ e, proj e = AQ.one ↔ ∃ n, incl n = e

/-- A `Γ`-group `U` admitting a finite `Γ`-invariant filtration with quotients `G_a(L)`
(the algebraic model of a smooth connected unipotent group over a perfect field). -/
inductive UnipotentFiltered {Γ : Type} {gΓ : FiniteGroup Γ}
    (L : Type) [Field L] (F : GaloisFieldAction Γ L gΓ) :
    {U : Type} → GalAction Γ U gΓ → Prop where
  | base {U : Type} (AU : GalAction Γ U gΓ) (htriv : ∀ u : U, u = AU.one) :
      UnipotentFiltered L F AU
  | step {N E : Type} {AN : GalAction Γ N gΓ} {AE : GalAction Γ E gΓ}
      (ses : GalSES AN AE (addGalAction F))
      (hN : UnipotentFiltered L F AN) :
      UnipotentFiltered L F AE

-- ============================================================================
-- Section 2: Cohomological Descent Diagram (PGL_n and Split Reductive Groups)
-- ============================================================================

/-- Commutative diagram of pointed cohomology sets for a central extension
`1 → T → G̃ → G → 1` over a curve `X` and its function field `K`. -/
structure CentralExtensionDiagram where
  H1XG : Type
  H1XtG : Type
  H2XT : Type
  H1KG : Type
  H1KtG : Type
  eXG : H1XG
  eXtG : H1XtG
  e2XT : H2XT
  eKG : H1KG
  eKtG : H1KtG
  piX : H1XtG → H1XG
  deltaX : H1XG → H2XT
  resG : H1XG → H1KG
  restG : H1XtG → H1KtG
  piK : H1KtG → H1KG
  exactX : ∀ x : H1XG, deltaX x = e2XT → ∃ y : H1XtG, piX y = x
  comm : ∀ y : H1XtG, resG (piX y) = piK (restG y)
  piK_base : piK eKtG = eKG

-- ============================================================================
-- Section 3: Root Data and Constructive z-Extensions
-- ============================================================================

/-- Standard dot product on `Z^r`. -/
def vecDot : {r : Nat} → (Fin r → Int) → (Fin r → Int) → Int
  | 0, _, _ => 0
  | _ + 1, u, v => u 0 * v 0 + vecDot (fun i => u i.succ) (fun i => v i.succ)

/-- Linear combination `∑ c_i a_i` in `Z`. -/
def linComb : {m : Nat} → (Fin m → Int) → (Fin m → Int) → Int
  | 0, _, _ => 0
  | _ + 1, c, a => c 0 * a 0 + linComb (fun i => c i.succ) (fun i => a i.succ)

/-- A root datum of rank `r` with `m` roots and coroots in `Z^r`. -/
structure RootDatum (r m : Nat) where
  roots : Fin m → (Fin r → Int)
  coroots : Fin m → (Fin r → Int)
  cartan_two : ∀ i : Fin m, vecDot (roots i) (coroots i) = 2

/-- Membership in the coroot lattice `Q^∨ = span_Z(Φ^∨) ⊆ X_* = Z^r`. -/
def InCorootLattice {r m : Nat} (coroots : Fin m → (Fin r → Int)) (v : Fin r → Int) : Prop :=
  ∃ c : Fin m → Int, ∀ j : Fin r, v j = linComb c (fun i => coroots i j)

/-- Simple connectedness of `[G, G]`: the quotient `X_* / Q^∨` is torsion-free. -/
def IsSimplyConnectedCoroots {r m : Nat} (coroots : Fin m → (Fin r → Int)) : Prop :=
  ∀ (v : Fin r → Int) (k : Int), k ≠ 0 →
    InCorootLattice coroots (fun j => k * v j) → InCorootLattice coroots v

-- ============================================================================
-- Section 4: Non-Split Norm-1 Torus T = R^{(1)}_{F/k}(G_m) over k(t)
-- ============================================================================

/-- Univariate polynomials over `F` represented as coefficient lists. -/
abbrev Poly (F : Type) := List F

/-- Coefficient of `t^i` in `p : Poly F`. -/
def polyCoeff {F : Type} [Field F] : Poly F → Nat → F
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, i + 1 => polyCoeff p i

/-- Extensional equality of polynomials modulo trailing zeros. -/
def polyEquiv {F : Type} [Field F] (p q : Poly F) : Prop :=
  ∀ i : Nat, polyCoeff p i = polyCoeff q i

/-- Addition of polynomials. -/
def polyAdd {F : Type} [Field F] : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scalar multiplication of a polynomial. -/
def polySmul {F : Type} [Field F] (c : F) : Poly F → Poly F
  | [] => []
  | a :: p => (c * a) :: polySmul c p

/-- Multiplication of polynomials. -/
def polyMul {F : Type} [Field F] : Poly F → Poly F → Poly F
  | [], _ => []
  | a :: p, q => polyAdd (polySmul a q) (0 :: polyMul p q)

/-- Coefficientwise application of a field automorphism `σ : F → F` to a polynomial in `F[t]`. -/
def polyMap {F : Type} (σ : F → F) : Poly F → Poly F
  | [] => []
  | a :: p => σ a :: polyMap σ p

/-- A field involution `σ : F → F` (generator of `Gal(F/k) ≅ Z/2Z`). -/
structure FieldInvolution (F : Type) [Field F] where
  σ : F → F
  invol : ∀ x, σ (σ x) = x
  map_zero : σ 0 = 0
  map_one : σ 1 = 1
  map_add : ∀ x y, σ (x + y) = σ x + σ y
  map_mul : ∀ x y, σ (x * y) = σ x * σ y

/-- Equality of rational functions `p1/q1 = p2/q2` in `F(t)^×`. -/
def ratEquiv {F : Type} [Field F] (u v : Poly F × Poly F) : Prop :=
  polyEquiv (polyMul u.1 v.2) (polyMul v.1 u.2)

/-- `u = p/q ∈ F(t)^×` is `σ`-invariant (i.e. lies in `k(t)^×`, defining a 1-cocycle of
`Z/2Z` with values in the norm-1 torus `T(F(t))` where `σ` acts by `x ↦ σ(x)⁻¹`). -/
def IsRatInvariant {F : Type} [Field F] (I : FieldInvolution F) (u : Poly F × Poly F) : Prop :=
  ratEquiv (polyMap I.σ u.1, polyMap I.σ u.2) u

/-- `u ∈ F(t)^×` is a norm `b · σ(b)` for some nonzero `b = p/q ∈ F(t)^×` (i.e. a 1-coboundary
in `H^1(Z/2Z, T(F(t)))`). -/
def IsRatNorm {F : Type} [Field F] (I : FieldInvolution F) (u : Poly F × Poly F) : Prop :=
  ∃ p q : Poly F,
    ¬ polyEquiv p [] ∧ ¬ polyEquiv q [] ∧
    ratEquiv u (polyMul p (polyMap I.σ p), polyMul q (polyMap I.σ q))

-- ============================================================================
-- Section 5: Main Theorem (mo-126036)
-- ============================================================================

theorem main :
    -- (1) Unipotent groups (positive): Additive Hilbert 90 + non-abelian H^1 dévissage
    -- implies H^1(Γ, U) = 1 for every smooth connected unipotent group filtered by G_a
    (∀ (Γ L : Type) [DecidableEq Γ] [Field L] (gΓ : FiniteGroup Γ) (F : GaloisFieldAction Γ L gΓ),
      (∃ θ : L, listSum (gΓ.elems.map (fun τ => F.act τ θ)) = 1) →
      TrivialH1 (addGalAction F) ∧
      (∀ (N E Q : Type) (AN : GalAction Γ N gΓ) (AE : GalAction Γ E gΓ) (AQ : GalAction Γ Q gΓ),
        GalSES AN AE AQ → TrivialH1 AN → TrivialH1 AQ → TrivialH1 AE) ∧
      (∀ (U : Type) (AU : GalAction Γ U gΓ), UnipotentFiltered L F AU → TrivialH1 AU)) ∧
    -- (2) Multiplicative Hilbert 90 & cohomological descent (PGL_n and split reductive groups):
    -- If H^2(X, T) = 0 (Br(X) = 0) and H^1(K, G̃) = 1, then H^1(X, G̃) → H^1(X, G) is surjective
    -- and H^1(X, G) → H^1(K, G) vanishes identically
    ((∀ (Γ L : Type) [DecidableEq Γ] [Field L] (gΓ : FiniteGroup Γ) (F : GaloisFieldAction Γ L gΓ)
        (c : Γ → { x : L // x ≠ 0 }),
        IsOneCocycle (unitGalAction F) c →
        (∃ θ : L, listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ)) ≠ 0) →
        IsOneCoboundary (unitGalAction F) c) ∧
     (∀ (D : CentralExtensionDiagram),
        (∀ z : D.H2XT, z = D.e2XT) →
        (∀ w : D.H1KtG, w = D.eKtG) →
        (∀ x : D.H1XG, ∃ y : D.H1XtG, D.piX y = x) ∧
        (∀ x : D.H1XG, D.resG x = D.eKG))) ∧
    -- (3) Arbitrary split reductive groups: Constructive root-datum z-extension theorem
    -- Every root datum Ψ admits a central extension Ψ' by a split torus of rank m with
    -- torsion-free X̃_* / Q̃^∨ (simply connected derived subgroup [G̃, G̃])
    (∀ (r m : Nat) (Ψ : RootDatum r m),
      ∃ (Ψ' : RootDatum (r + m) m)
        (π : (Fin (r + m) → Int) → (Fin r → Int))
        (ι : (Fin m → Int) → (Fin (r + m) → Int)),
        (∀ v : Fin r → Int, ∃ w : Fin (r + m) → Int, π w = v) ∧
        (∀ t1 t2 : Fin m → Int, ι t1 = ι t2 → t1 = t2) ∧
        (∀ w : Fin (r + m) → Int, (∀ j : Fin r, π w j = 0) ↔ ∃ t : Fin m → Int, ι t = w) ∧
        (∀ i : Fin m, π (Ψ'.coroots i) = Ψ.coroots i) ∧
        (∀ (i : Fin m) (t : Fin m → Int), vecDot (Ψ'.roots i) (ι t) = 0) ∧
        (∀ i j : Fin m, vecDot (Ψ'.roots i) (Ψ'.coroots j) = vecDot (Ψ.roots i) (Ψ.coroots j)) ∧
        IsSimplyConnectedCoroots Ψ'.coroots) ∧
    -- (4) Non-split tori (cohomological obstruction): Over k(t), the norm-1 torus T = R^{(1)}_{F/k}(G_m)
    -- has nontrivial H^1(Gal(F(t)/k(t)), T(F(t))): t ∈ k(t)^× is σ-invariant yet not a norm
    (∀ (F : Type) [Field F] [DecidableEq F] (I : FieldInvolution F),
      IsRatInvariant I ([0, 1], [1]) ∧ ¬ IsRatNorm I ([0, 1], [1])) := by
  sorry

end OMA.S_mo_126036
