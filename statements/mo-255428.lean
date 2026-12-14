import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Complex.Basic

/-!
# Amenability and Structure of Twisted Crossed Products by 2-Cocycles (MathOverflow 255428)

We formalize the algebraic structure, faithful left-regular representation, cocycle-independent
amenability multiplier factorization, cohomological invariance, and a concrete non-commutative
benchmark for twisted crossed products `A ⋊_{(θ, ω)} G` associated to a `*`-action `θ : G → Aut_*(A)`
and a normalized central unitary 2-cocycle `ω : G × G → U(Z(A))`:

1. **Twisted crossed product `*`-algebra**: Associativity, unitality, anti-multiplicative
   involution `(f₁ ★ f₂)* = f₂* ★ f₁*`, `(f*)* = f`, generator covariance law
   `(x u_g)(y u_h) = x θ_g(y) ω(g, h) u_{gh}`, and exact cancellation of `ω` in the canonical
   conditional expectation `E(f* ★ f) = ∑_g θ_{g⁻¹}(f(g)* f(g))`.
2. **Faithful twisted left-regular representation**: The exact representation from the problem
   `(U_g ξ)(h) = ω(h⁻¹, g) ξ(g⁻¹ h)` and `(π̃(a) ξ)(h) = θ_{h⁻¹}(a) ξ(h)` satisfies the twisted
   covariance relations and integrates to a faithful algebra representation of `A ⋊_{(θ, ω)} G`.
3. **Cocycle-independent amenability criterion & cohomological invariance**:
   - Any finitely supported central vector `ξ : G →₀ Z(A)` defines the untwisted Herz–Schur
     multiplier `m_ξ(g) = ∑_k ξ(k)* θ_g(ξ(g⁻¹ k))` and multiplier operator `Φ_ξ(f)(g) = m_ξ(g) f(g)`
     on `A ⋊_{(θ, ω)} G`, which satisfies the exact sum-of-squares positivity identity
     `Φ_ξ(f* ★ f) = ∑_h F_h* ★ F_h` independently of `ω`.
   - Cohomologous 2-cocycles induce an explicit unital `*`-isomorphism preserving `E`.
4. **Concrete non-commutative amenable benchmark**: On the Klein four-group `V₄` over `ℂ` with
   trivial action and the non-trivial bicharacter 2-cocycle `ω(b, a) = -1 ≠ 1 = ω(a, b)`, the
   twisted algebra is non-commutative (`u_b ★ u_a ≠ u_a ★ u_b`), while the uniform amenability
   vector `ξ ≡ 1/2` gives `m_ξ ≡ 1` and `Φ_ξ = id` identically.
-/

namespace OMA.S_mo_255428

/-- A unital `*`-action `θ : G → Aut_*(A)` of a group `G` on a `*`-ring `A`. -/
def IsStarAction {G A : Type*} [Group G] [Ring A] [StarRing A] (θ : G → A → A) : Prop :=
  (∀ g a b, θ g (a + b) = θ g a + θ g b) ∧
  (∀ g a b, θ g (a * b) = θ g a * θ g b) ∧
  (∀ g, θ g 1 = 1) ∧
  (∀ g a, θ g (star a) = star (θ g a)) ∧
  (∀ a, θ 1 a = a) ∧
  (∀ g h a, θ (g * h) a = θ g (θ h a))

/-- A normalized central unitary 2-cocycle `ω : G × G → U(Z(A))` with respect to `θ`. -/
def IsTwistedCocycle {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A) : Prop :=
  (∀ g h a, ω g h * a = a * ω g h) ∧
  (∀ g h, star (ω g h) * ω g h = 1 ∧ ω g h * star (ω g h) = 1) ∧
  (∀ g, ω 1 g = 1 ∧ ω g 1 = 1) ∧
  (∀ g h k, ω g h * ω (g * h) k = θ g (ω h k) * ω g (h * k))

/-- Twisted convolution product on `A ⋊_{(θ, ω)} G` modeled on finitely supported functions `G →₀ A`. -/
noncomputable def twistedMul {G A : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ω : G → G → A) (f₁ f₂ : G →₀ A) : G →₀ A :=
  f₁.sum fun g a => f₂.sum fun h b => Finsupp.single (g * h) (a * θ g b * ω g h)

/-- Multiplicative unit `1 · u_1` in `A ⋊_{(θ, ω)} G`. -/
noncomputable def twistedOne {G A : Type*} [Group G] [Ring A] : G →₀ A :=
  Finsupp.single (1 : G) (1 : A)

/-- Twisted involution `(a u_g)* = θ_{g⁻¹}(a*) ω(g⁻¹, g)* u_{g⁻¹}` on `A ⋊_{(θ, ω)} G`. -/
noncomputable def twistedStar {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A) (f : G →₀ A) : G →₀ A :=
  f.sum fun g a => Finsupp.single g⁻¹ (θ g⁻¹ (star a) * star (ω g⁻¹ g))

/-- Canonical conditional expectation `E : A ⋊_{(θ, ω)} G → A`, `E(f) = f(1)`. -/
def condExp {G A : Type*} [Group G] [Ring A] (f : G →₀ A) : A := f 1

/-- Left-regular embedding of `A` acting on `G → A` by `(π̃(a) ξ)(h) = θ_{h⁻¹}(a) ξ(h)`. -/
def regA {G A : Type*} [Group G] [Ring A] (θ : G → A → A) (a : A) (ξ : G → A) : G → A :=
  fun h => θ h⁻¹ a * ξ h

/-- Twisted left-regular unitaries `(U_g ξ)(h) = ω(h⁻¹, g) ξ(g⁻¹ h)` on `G → A`. -/
def regU {G A : Type*} [Group G] [Ring A] (ω : G → G → A) (g : G) (ξ : G → A) : G → A :=
  fun h => ω h⁻¹ g * ξ (g⁻¹ * h)

/-- Integrated left-regular representation of `A ⋊_{(θ, ω)} G` on `G → A`. -/
def regRep {G A : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ω : G → G → A) (f : G →₀ A) (ξ : G → A) : G → A :=
  fun h => f.sum fun g a => θ h⁻¹ a * ω h⁻¹ g * ξ (g⁻¹ * h)

/-- Untwisted Herz–Schur multiplier `m_ξ(g) = ∑_k ξ(k)* θ_g(ξ(g⁻¹ k))` associated to `ξ : G →₀ Z(A)`. -/
def hsMultiplier {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ξ : G →₀ A) (g : G) : A :=
  ξ.sum fun k c => star c * θ g (ξ (g⁻¹ * k))

/-- Coefficientwise Herz–Schur multiplier operator `Φ_ξ(f)(g) = m_ξ(g) f(g)` on `A ⋊_{(θ, ω)} G`. -/
noncomputable def multOp {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ξ f : G →₀ A) : G →₀ A :=
  f.sum fun g a => Finsupp.single g (hsMultiplier θ ξ g * a)

/-- Factorization slice `F_h = ∑_g f(g) θ_g(ξ(g⁻¹ h)) u_g` realizing `Φ_ξ(f* ★ f) = ∑_h F_h* ★ F_h`. -/
noncomputable def factorSlice {G A : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ξ f : G →₀ A) (h : G) : G →₀ A :=
  f.sum fun g a => Finsupp.single g (a * θ g (ξ (g⁻¹ * h)))

/-- Cohomologous 2-cocycle obtained by twisting `ω` by a 1-cochain `c : G → U(Z(A))`. -/
def coboundaryTwist {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A) (c : G → A) (g h : G) : A :=
  c g * θ g (c h) * star (c (g * h)) * ω g h

/-- Gauge isomorphism `a u'_g ↦ a c(g) u_g` between cohomologous twisted crossed products. -/
noncomputable def gaugeMap {G A : Type*} [Group G] [Ring A]
    (c : G → A) (f : G →₀ A) : G →₀ A :=
  f.sum fun g a => Finsupp.single g (a * c g)

/-- The Klein four-group `V₄ = {e, a, b, c}` for the concrete non-commutative benchmark. -/
inductive V4 : Type
  | e | a | b | c
  deriving DecidableEq

/-- Multiplication on the Klein four-group `V₄`. -/
def V4.mul : V4 → V4 → V4
  | .e, x => x
  | x, .e => x
  | .a, .a => .e
  | .b, .b => .e
  | .c, .c => .e
  | .a, .b => .c
  | .b, .a => .c
  | .a, .c => .b
  | .c, .a => .b
  | .b, .c => .a
  | .c, .b => .a

instance : Group V4 where
  mul := V4.mul
  one := V4.e
  inv := id
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl

/-- Non-trivial bicharacter 2-cocycle `ω_V4 : V₄ × V₄ → {±1} ⊂ U(ℂ)` yielding `M₂(ℂ)`. -/
def omegaV4 : V4 → V4 → ℂ
  | .b, .a => -1
  | .b, .c => -1
  | .c, .a => -1
  | .c, .c => -1
  | _, _ => 1

/-- Main theorem for MO-255428: twisted crossed product `*`-algebra, faithful left-regular
representation, cocycle-independent amenability multiplier factorization, cohomological
invariance, and the non-commutative `V₄` benchmark. -/
theorem main :
    -- Part 1: Twisted crossed product *-algebra axioms & cocycle cancellation in E(f* ★ f)
    (∀ {G A : Type*} [Group G] [Ring A] [StarRing A]
      (θ : G → A → A) (ω : G → G → A),
      IsStarAction θ → IsTwistedCocycle θ ω →
      (∀ f₁ f₂ f₃ : G →₀ A,
        twistedMul θ ω (twistedMul θ ω f₁ f₂) f₃ =
          twistedMul θ ω f₁ (twistedMul θ ω f₂ f₃)) ∧
      (∀ f : G →₀ A,
        twistedMul θ ω twistedOne f = f ∧ twistedMul θ ω f twistedOne = f) ∧
      (∀ f : G →₀ A, twistedStar θ ω (twistedStar θ ω f) = f) ∧
      (∀ f₁ f₂ : G →₀ A,
        twistedStar θ ω (twistedMul θ ω f₁ f₂) =
          twistedMul θ ω (twistedStar θ ω f₂) (twistedStar θ ω f₁)) ∧
      (∀ g h : G, ∀ x y : A,
        twistedMul θ ω (Finsupp.single g x) (Finsupp.single h y) =
          Finsupp.single (g * h) (x * θ g y * ω g h)) ∧
      (∀ f : G →₀ A,
        condExp (twistedMul θ ω (twistedStar θ ω f) f) =
          f.sum fun g a => θ g⁻¹ (star a * a))) ∧
    -- Part 2: Faithful twisted left-regular representation from the problem statement
    (∀ {G A : Type*} [Group G] [Ring A] [StarRing A]
      (θ : G → A → A) (ω : G → G → A),
      IsStarAction θ → IsTwistedCocycle θ ω →
      (∀ g₁ g₂ : G, ∀ ξ : G → A,
        regU ω g₁ (regU ω g₂ ξ) = regA θ (ω g₁ g₂) (regU ω (g₁ * g₂) ξ)) ∧
      (∀ g : G, ∀ a : A, ∀ ξ : G → A,
        regU ω g (regA θ a ξ) = regA θ (θ g a) (regU ω g ξ)) ∧
      (∀ f₁ f₂ : G →₀ A, ∀ ξ : G → A,
        regRep θ ω (twistedMul θ ω f₁ f₂) ξ = regRep θ ω f₁ (regRep θ ω f₂ ξ)) ∧
      (∀ f : G →₀ A, (∀ ξ : G → A, regRep θ ω f ξ = 0) → f = 0)) ∧
    -- Part 3: Cocycle-independent amenability multiplier CP factorization & cohomological invariance
    (∀ {G A : Type*} [Group G] [Ring A] [StarRing A]
      (θ : G → A → A) (ω : G → G → A),
      IsStarAction θ → IsTwistedCocycle θ ω →
      (∀ (ξ f : G →₀ A), (∀ h a, ξ h * a = a * ξ h) →
        multOp θ ξ twistedOne = Finsupp.single (1 : G) (hsMultiplier θ ξ 1) ∧
        ∃ S : Finset G,
          S.sum (fun h =>
            twistedMul θ ω (twistedStar θ ω (factorSlice θ ξ f h)) (factorSlice θ ξ f h)) =
          multOp θ ξ (twistedMul θ ω (twistedStar θ ω f) f)) ∧
      (∀ c : G → A,
        c 1 = 1 → (∀ g a, c g * a = a * c g) →
        (∀ g, star (c g) * c g = 1 ∧ c g * star (c g) = 1) →
        let ω' := coboundaryTwist θ ω c
        IsTwistedCocycle θ ω' ∧
        (∀ f₁ f₂ : G →₀ A,
          gaugeMap c (twistedMul θ ω' f₁ f₂) =
            twistedMul θ ω (gaugeMap c f₁) (gaugeMap c f₂)) ∧
        (∀ f : G →₀ A,
          gaugeMap c (twistedStar θ ω' f) = twistedStar θ ω (gaugeMap c f)) ∧
        (∀ f : G →₀ A, condExp (gaugeMap c f) = condExp f) ∧
        (∀ f : G →₀ A, gaugeMap (fun g => star (c g)) (gaugeMap c f) = f))) ∧
    -- Part 4: Concrete non-commutative amenable benchmark on V₄ over ℂ
    (let θ_triv : V4 → ℂ → ℂ := fun _ z => z
     let ξ_unif : V4 →₀ ℂ :=
       Finsupp.single V4.e (1 / 2 : ℂ) + Finsupp.single V4.a (1 / 2 : ℂ) +
       Finsupp.single V4.b (1 / 2 : ℂ) + Finsupp.single V4.c (1 / 2 : ℂ)
     IsStarAction θ_triv ∧
     IsTwistedCocycle θ_triv omegaV4 ∧
     twistedMul θ_triv omegaV4 (Finsupp.single V4.b (1 : ℂ)) (Finsupp.single V4.a (1 : ℂ)) ≠
       twistedMul θ_triv omegaV4 (Finsupp.single V4.a (1 : ℂ)) (Finsupp.single V4.b (1 : ℂ)) ∧
     (∀ g : V4, hsMultiplier θ_triv ξ_unif g = 1) ∧
     (∀ f : V4 →₀ ℂ, multOp θ_triv ξ_unif f = f)) := by
  sorry

end OMA.S_mo_255428
