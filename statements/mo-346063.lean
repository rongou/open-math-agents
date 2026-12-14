import Mathlib.Logic.Basic

/-!
# MathOverflow 346063: Hodge Theorem for Holomorphic Vector Bundles and Harmonic Forms

For a holomorphic vector bundle `E → M` over a compact complex `n`-manifold `M`, the Dolbeault
complex `A^{0,q-1}(E) → A^{0,q}(E) → A^{0,q+1}(E)` with operator `∂̄_E` (`∂̄_E² = 0`) and formal
`L²`-adjoint `∂̄_E*` defines the Dolbeault Laplacian `Δ_E = ∂̄_E ∂̄_E* + ∂̄_E* ∂̄_E`. The space of
harmonic `(0, q)`-forms `H^{0,q}(E) = ker Δ_E` is canonically isomorphic to the Dolbeault
cohomology group `H^{0,q}_{∂̄}(M, E) = ker ∂̄_E / im ∂̄_E` (and hence to sheaf cohomology
`H^q(M, O(E))`), while the complex Hodge star `⋆_E : A^{0,q}(E) → A^{0,n-q}(K_M ⊗ E*)`
intertwines `Δ_E` with `Δ_{K_M ⊗ E*}` to give Serre duality on harmonic forms.

We formalize the complete algebraic Hodge–Dolbeault–Serre theory:
1. **Dolbeault Laplacian, Orthogonality & Hodge Isomorphism Theorem**:
   For any 3-term complex `V₀ → V₁ → V₂` (`d₁ ∘ d₀ = 0`) of inner-product spaces with formal
   adjoints `d₀*, d₁*`, the Laplacian `Δ = d₀ d₀* + d₁* d₁` is self-adjoint, satisfies
   `⟨Δ α, α⟩ = ⟨d₀* α, d₀* α⟩ + ⟨d₁ α, d₁ α⟩`, and `Δ α = 0 ↔ d₁ α = 0 ∧ d₀* α = 0`. The three
   Hodge summands `ker Δ`, `im d₀`, `im d₁*` are pairwise orthogonal, Hodge decompositions are
   unique, and whenever every form decomposes as `α = h + d₀ β + d₁* γ`, the canonical map
   `h ↦ [h]` induces a bijection `ker Δ ≃ ker d₁ / im d₀` (harmonic forms ≅ Dolbeault cohomology).
2. **Complex Hodge Star & Serre Duality on Harmonic Forms**:
   If bijective Hodge star maps `⋆_i : V_i → W_{2-i}` intertwine `(d₀, d₁, d₀*, d₁*)` with the
   dual bundle's `(δ₁*, δ₀*, δ₁, δ₀)` up to signs `ε₀, ε₁` (`ε_k² = 1`), then
   `⋆₁ ∘ Δ_E = Δ_{K_M ⊗ E*} ∘ ⋆₁` and `⋆₁` restricts to a bijection `ker Δ_E ≃ ker Δ_{K_M ⊗ E*}`.
3. **Green's Operator & Harmonic Projector**:
   A harmonic projector `H` and Green's operator `G` satisfying `α = H α + Δ (G α)` and
   `Δ (H α) = 0` make `H` idempotent, fix `ker Δ`, annihilate `im d₀`, `im d₁*`, and `im Δ`, and
   induce the inverse isomorphism `ker d₁ / im d₀ ≃ ker Δ`.
4. **Explicit Non-Degenerate Witness**:
   On `K → K² → K` with standard inner product, `d₀(c) = (c, 0)`, `d₁ = 0`, we exhibit exact
   Hodge decomposition, Green's operator, a nonzero harmonic cohomology class `(0, 1) ∈ ker Δ`,
   and the swap Hodge star intertwining `Δ` with the dual Laplacian `Δ'(x, y) = (0, y)`.
-/

namespace OMA.S_mo_346063

/-- Commutative unital ring `K` with a non-negativity cone `nonneg` (e.g. `ℝ` or `ℚ`). -/
structure PosRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  nonneg : K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  nonneg_sq : ∀ a, nonneg (mul a a)
  nonneg_add : ∀ a b, nonneg a → nonneg b → nonneg (add a b)
  nonneg_add_eq_zero : ∀ a b, nonneg a → nonneg b → add a b = zero → a = zero ∧ b = zero
  sq_eq_zero : ∀ a, mul a a = zero → a = zero

/-- `K`-module with a positive-definite symmetric bilinear inner product. -/
structure InnerModData {K : Type} (R : PosRingData K) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  ip : V → V → K
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  smul_one : ∀ x, smul R.one x = x
  smul_mul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)
  ip_symm : ∀ x y, ip x y = ip y x
  ip_add_left : ∀ x y z, ip (add x y) z = R.add (ip x z) (ip y z)
  ip_smul_left : ∀ c x y, ip (smul c x) y = R.mul c (ip x y)
  ip_nonneg : ∀ x, R.nonneg (ip x x)
  ip_self_zero : ∀ x, ip x x = R.zero → x = zero

/-- A 3-term Dolbeault cochain complex `V₀ → V₁ → V₂` with formal `L²`-adjoints `d₀*, d₁*`. -/
structure DolbeaultComplex {K V₀ V₁ V₂ : Type} {R : PosRingData K}
    (M₀ : InnerModData R V₀) (M₁ : InnerModData R V₁) (M₂ : InnerModData R V₂) where
  d₀ : V₀ → V₁
  d₁ : V₁ → V₂
  d₀s : V₁ → V₀
  d₁s : V₂ → V₁
  d₀_add : ∀ x y, d₀ (M₀.add x y) = M₁.add (d₀ x) (d₀ y)
  d₁_add : ∀ x y, d₁ (M₁.add x y) = M₂.add (d₁ x) (d₁ y)
  d₀s_add : ∀ x y, d₀s (M₁.add x y) = M₀.add (d₀s x) (d₀s y)
  d₁s_add : ∀ x y, d₁s (M₂.add x y) = M₁.add (d₁s x) (d₁s y)
  d₀_smul : ∀ c x, d₀ (M₀.smul c x) = M₁.smul c (d₀ x)
  d₁_smul : ∀ c x, d₁ (M₁.smul c x) = M₂.smul c (d₁ x)
  d₀s_smul : ∀ c x, d₀s (M₁.smul c x) = M₀.smul c (d₀s x)
  d₁s_smul : ∀ c x, d₁s (M₂.smul c x) = M₁.smul c (d₁s x)
  dd_zero : ∀ x, d₁ (d₀ x) = M₂.zero
  d₀_adj : ∀ x y, M₁.ip (d₀ x) y = M₀.ip x (d₀s y)
  d₁_adj : ∀ x y, M₂.ip (d₁ x) y = M₁.ip x (d₁s y)

/-- Dolbeault Laplacian `Δ α = d₀ (d₀* α) + d₁* (d₁ α)` on `V₁`. -/
def laplacian {K V₀ V₁ V₂ : Type} {R : PosRingData K}
    {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
    (C : DolbeaultComplex M₀ M₁ M₂) (α : V₁) : V₁ :=
  M₁.add (C.d₀ (C.d₀s α)) (C.d₁s (C.d₁ α))

/-- Cohomological equivalence `α₁ ~ α₂` in `H¹(C) = ker d₁ / im d₀`: `α₁ - α₂ ∈ im d₀`. -/
def CohomEq {K V₀ V₁ V₂ : Type} {R : PosRingData K}
    {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
    (C : DolbeaultComplex M₀ M₁ M₂) (α₁ α₂ : V₁) : Prop :=
  ∃ β : V₀, M₁.add α₁ (M₁.neg α₂) = C.d₀ β

/-- Complex Hodge star intertwining `C` (on `E`) with the Serre-dual complex `D` (on `K_M ⊗ E*`). -/
structure HodgeStarData {K V₀ V₁ V₂ W₀ W₁ W₂ : Type} {R : PosRingData K}
    {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
    {N₀ : InnerModData R W₀} {N₁ : InnerModData R W₁} {N₂ : InnerModData R W₂}
    (C : DolbeaultComplex M₀ M₁ M₂) (D : DolbeaultComplex N₀ N₁ N₂) where
  star0 : V₀ → W₂
  star1 : V₁ → W₁
  star2 : V₂ → W₀
  inv1 : W₁ → V₁
  ε₀ : K
  ε₁ : K
  ε₀_sq : R.mul ε₀ ε₀ = R.one
  ε₁_sq : R.mul ε₁ ε₁ = R.one
  star1_add : ∀ x y, star1 (M₁.add x y) = N₁.add (star1 x) (star1 y)
  inv1_star1 : ∀ x, inv1 (star1 x) = x
  star1_inv1 : ∀ y, star1 (inv1 y) = y
  star1_d0 : ∀ x, star1 (C.d₀ x) = N₁.smul ε₀ (D.d₁s (star0 x))
  star0_d0s : ∀ x, star0 (C.d₀s x) = N₂.smul ε₀ (D.d₁ (star1 x))
  star2_d1 : ∀ x, star2 (C.d₁ x) = N₀.smul ε₁ (D.d₀s (star1 x))
  star1_d1s : ∀ x, star1 (C.d₁s x) = N₁.smul ε₁ (D.d₀ (star2 x))

/-- Harmonic projector `H` and Green's operator `G` for a Dolbeault complex `C`. -/
structure GreenData {K V₀ V₁ V₂ : Type} {R : PosRingData K}
    {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
    (C : DolbeaultComplex M₀ M₁ M₂) where
  H : V₁ → V₁
  G : V₁ → V₁
  H_add : ∀ x y, H (M₁.add x y) = M₁.add (H x) (H y)
  decomp : ∀ α, α = M₁.add (H α) (laplacian C (G α))
  lap_H : ∀ α, laplacian C (H α) = M₁.zero

/-- Standard 1D inner-product space `K`. -/
def lineInnerMod {K : Type} (R : PosRingData K) : InnerModData R K where
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  ip := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  smul_one := R.one_mul
  smul_mul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun a b x => by rw [R.mul_comm, R.left_distrib, R.mul_comm x a, R.mul_comm x b]
  ip_symm := R.mul_comm
  ip_add_left := fun x y z => by rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]
  ip_smul_left := R.mul_assoc
  ip_nonneg := R.nonneg_sq
  ip_self_zero := R.sq_eq_zero

/-- Standard 2D inner-product space `K × K` with `⟨(x₁, x₂), (y₁, y₂)⟩ = x₁ y₁ + x₂ y₂`. -/
def planeInnerMod {K : Type} (R : PosRingData K) : InnerModData R (K × K) where
  zero := (R.zero, R.zero)
  add := fun p q => (R.add p.1 q.1, R.add p.2 q.2)
  neg := fun p => (R.neg p.1, R.neg p.2)
  smul := fun c p => (R.mul c p.1, R.mul c p.2)
  ip := fun p q => R.add (R.mul p.1 q.1) (R.mul p.2 q.2)
  add_assoc := fun p q r => Prod.ext (R.add_assoc p.1 q.1 r.1) (R.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (R.zero_add p.1) (R.zero_add p.2)
  add_comm := fun p q => Prod.ext (R.add_comm p.1 q.1) (R.add_comm p.2 q.2)
  add_neg := fun p => Prod.ext (R.add_neg p.1) (R.add_neg p.2)
  smul_one := fun p => Prod.ext (R.one_mul p.1) (R.one_mul p.2)
  smul_mul := fun a b p => Prod.ext (R.mul_assoc a b p.1) (R.mul_assoc a b p.2)
  smul_add := fun a p q => Prod.ext (R.left_distrib a p.1 q.1) (R.left_distrib a p.2 q.2)
  add_smul := fun a b p => Prod.ext
    (by dsimp only; rw [R.mul_comm, R.left_distrib, R.mul_comm p.1 a, R.mul_comm p.1 b])
    (by dsimp only; rw [R.mul_comm, R.left_distrib, R.mul_comm p.2 a, R.mul_comm p.2 b])
  ip_symm := fun p q => by rw [R.mul_comm p.1 q.1, R.mul_comm p.2 q.2]
  ip_add_left := fun p q r => by
    have h1 : R.mul (R.add p.1 q.1) r.1 = R.add (R.mul p.1 r.1) (R.mul q.1 r.1) := by
      rw [R.mul_comm, R.left_distrib, R.mul_comm r.1 p.1, R.mul_comm r.1 q.1]
    have h2 : R.mul (R.add p.2 q.2) r.2 = R.add (R.mul p.2 r.2) (R.mul q.2 r.2) := by
      rw [R.mul_comm, R.left_distrib, R.mul_comm r.2 p.2, R.mul_comm r.2 q.2]
    rw [h1, h2, R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (R.mul q.1 r.1) (R.mul p.2 r.2), R.add_assoc]
  ip_smul_left := fun c p q => by
    rw [R.left_distrib, R.mul_assoc, R.mul_assoc]
  ip_nonneg := fun p => R.nonneg_add _ _ (R.nonneg_sq p.1) (R.nonneg_sq p.2)
  ip_self_zero := fun p hp => by
    have ⟨h1, h2⟩ := R.nonneg_add_eq_zero _ _ (R.nonneg_sq p.1) (R.nonneg_sq p.2) hp
    exact Prod.ext (R.sq_eq_zero p.1 h1) (R.sq_eq_zero p.2 h2)

/-- Explicit witness Dolbeault complex `K → K² → K` with `d₀ c = (c, 0)` and `d₁ = 0`. -/
def witnessComplex {K : Type} (R : PosRingData K) :
    DolbeaultComplex (lineInnerMod R) (planeInnerMod R) (lineInnerMod R) where
  d₀ := fun c => (c, R.zero)
  d₁ := fun _ => R.zero
  d₀s := fun p => p.1
  d₁s := fun _ => (R.zero, R.zero)
  d₀_add := fun x y => Prod.ext rfl (R.zero_add R.zero).symm
  d₁_add := fun _ _ => (R.zero_add R.zero).symm
  d₀s_add := fun _ _ => rfl
  d₁s_add := fun _ _ => Prod.ext (R.zero_add R.zero).symm (R.zero_add R.zero).symm
  d₀_smul := fun c x => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact Prod.ext rfl hcz.symm
  d₁_smul := fun c _ => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact hcz.symm
  d₀s_smul := fun _ _ => rfl
  d₁s_smul := fun c _ => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact Prod.ext hcz.symm hcz.symm
  dd_zero := fun _ => rfl
  d₀_adj := fun c p => by
    have hzp : R.mul R.zero p.2 = R.zero := by
      rw [R.mul_comm]
      have h1 : R.mul p.2 R.zero = R.add (R.mul p.2 R.zero) (R.mul p.2 R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib p.2 R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul p.2 R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    show R.add (R.mul c p.1) (R.mul R.zero p.2) = R.mul c p.1
    rw [hzp, R.add_comm, R.zero_add]
  d₁_adj := fun p c => by
    have hmul0 : ∀ a, R.mul a R.zero = R.zero := fun a => by
      have h1 : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib a R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    show R.mul R.zero c = R.add (R.mul p.1 R.zero) (R.mul p.2 R.zero)
    rw [R.mul_comm R.zero c, hmul0 c, hmul0 p.1, hmul0 p.2, R.zero_add]

/-- Explicit Serre-dual witness complex `K → K² → K` with `δ₀ = 0` and `δ₁ (x, y) = y`. -/
def dualWitnessComplex {K : Type} (R : PosRingData K) :
    DolbeaultComplex (lineInnerMod R) (planeInnerMod R) (lineInnerMod R) where
  d₀ := fun _ => (R.zero, R.zero)
  d₁ := fun p => p.2
  d₀s := fun _ => R.zero
  d₁s := fun c => (R.zero, c)
  d₀_add := fun _ _ => Prod.ext (R.zero_add R.zero).symm (R.zero_add R.zero).symm
  d₁_add := fun _ _ => rfl
  d₀s_add := fun _ _ => (R.zero_add R.zero).symm
  d₁s_add := fun _ _ => Prod.ext (R.zero_add R.zero).symm rfl
  d₀_smul := fun c _ => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact Prod.ext hcz.symm hcz.symm
  d₁_smul := fun _ _ => rfl
  d₀s_smul := fun c _ => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact hcz.symm
  d₁s_smul := fun c _ => by
    have hcz : R.mul c R.zero = R.zero := by
      have h1 : R.mul c R.zero = R.add (R.mul c R.zero) (R.mul c R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib c R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul c R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    exact Prod.ext hcz.symm rfl
  dd_zero := fun _ => rfl
  d₀_adj := fun c p => by
    have hmul0 : ∀ a, R.mul a R.zero = R.zero := fun a => by
      have h1 : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib a R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    show R.add (R.mul R.zero p.1) (R.mul R.zero p.2) = R.mul c R.zero
    rw [R.mul_comm R.zero p.1, R.mul_comm R.zero p.2, hmul0 p.1, hmul0 p.2, hmul0 c, R.zero_add]
  d₁_adj := fun p c => by
    have hmul0 : R.mul p.1 R.zero = R.zero := by
      have h1 : R.mul p.1 R.zero = R.add (R.mul p.1 R.zero) (R.mul p.1 R.zero) := by
        conv => lhs; rw [← R.zero_add R.zero]
        exact R.left_distrib p.1 R.zero R.zero
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul p.1 R.zero))) h1
      rw [R.add_neg, R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    show R.mul p.2 c = R.add (R.mul p.1 R.zero) (R.mul p.2 c)
    rw [hmul0, R.zero_add]

/-- Explicit swap Hodge star `(x, y) ↦ (y, x)` intertwining `witnessComplex` and `dualWitnessComplex`. -/
def witnessHodgeStar {K : Type} (R : PosRingData K) :
    HodgeStarData (witnessComplex R) (dualWitnessComplex R) where
  star0 := id
  star1 := fun p => (p.2, p.1)
  star2 := id
  inv1 := fun p => (p.2, p.1)
  ε₀ := R.one
  ε₁ := R.one
  ε₀_sq := R.one_mul R.one
  ε₁_sq := R.one_mul R.one
  star1_add := fun _ _ => rfl
  inv1_star1 := fun _ => Prod.ext rfl rfl
  star1_inv1 := fun _ => Prod.ext rfl rfl
  star1_d0 := fun c => Prod.ext (R.one_mul R.zero).symm (R.one_mul c).symm
  star0_d0s := fun p => (R.one_mul p.1).symm
  star2_d1 := fun _ => (R.one_mul R.zero).symm
  star1_d1s := fun _ => Prod.ext (R.one_mul R.zero).symm (R.one_mul R.zero).symm

/-- Explicit harmonic projector `H (x, y) = (0, y)` and Green's operator `G (x, y) = (x, 0)`. -/
def witnessGreen {K : Type} (R : PosRingData K) :
    GreenData (witnessComplex R) where
  H := fun p => (R.zero, p.2)
  G := fun p => (p.1, R.zero)
  H_add := fun _ _ => Prod.ext (R.zero_add R.zero).symm rfl
  decomp := fun p => by
    show p = (R.add R.zero (R.add p.1 R.zero), R.add p.2 (R.add R.zero R.zero))
    exact Prod.ext
      (by dsimp only; rw [R.zero_add, R.add_comm, R.zero_add])
      (by dsimp only; rw [R.zero_add, R.add_comm, R.zero_add])
  lap_H := fun _ => Prod.ext (R.zero_add R.zero) (R.zero_add R.zero)

/--
Main Theorem (MathOverflow 346063 — Hodge Theorem for Holomorphic Vector Bundles and Harmonic Forms):

1. **Dolbeault Laplacian, Orthogonality & Hodge Isomorphism Theorem**:
   On any 3-term Dolbeault complex `V₀ → V₁ → V₂` (`d₁ ∘ d₀ = 0`) with formal adjoints `d₀*, d₁*`:
   - `Δ = d₀ d₀* + d₁* d₁` is self-adjoint and satisfies `⟨Δ α, α⟩ = ⟨d₀* α, d₀* α⟩ + ⟨d₁ α, d₁ α⟩`;
   - Harmonic characterization: `Δ α = 0 ↔ d₁ α = 0 ∧ d₀* α = 0`;
   - Pairwise orthogonality of `ker Δ`, `im d₀`, `im d₁*`, and uniqueness of Hodge decompositions;
   - Whenever every form admits a Hodge decomposition `α = h + d₀ β + d₁* γ`, every `d₁`-closed form
     `α` has `d₁* γ = 0` (`CohomEq C α h`) and `CohomEq C h₁ h₂ ↔ h₁ = h₂` for harmonic `h₁, h₂`,
     establishing the canonical isomorphism `ker Δ ≃ ker d₁ / im d₀` (harmonic forms ≅ Dolbeault
     cohomology `H^{0,q}_{∂̄}(M, E)`).
2. **Complex Hodge Star & Serre Duality on Harmonic Forms**:
   Any `HodgeStarData C D` intertwines the Laplacians `⋆₁ (Δ_C α) = Δ_D (⋆₁ α)` and restricts to a
   bijection `ker Δ_C ≃ ker Δ_D` (`Δ_C α = 0 ↔ Δ_D (⋆₁ α) = 0`).
3. **Green's Operator & Harmonic Projector**:
   Any `GreenData C` gives an idempotent harmonic projector `H` fixing `ker Δ`, annihilating
   `im d₀`, `im d₁*`, and `im Δ`, and satisfying `CohomEq C α (H α)` and
   `CohomEq C α₁ α₂ ↔ H α₁ = H α₂` for all `d₁`-closed forms.
4. **Explicit Non-Degenerate Witness**:
   For any `PosRingData K` with `1 ≠ 0`, `witnessComplex R` has `Δ (x, y) = (x, 0)`, explicit
   Green/Hodge decomposition `witnessGreen R`, a nonzero harmonic class `(0, 1) ∈ ker Δ` that is
   not cohomologous to `(0, 0)`, and `witnessHodgeStar R` intertwining `Δ` with `Δ'(x, y) = (0, y)`.
-/
theorem main :
    -- Part 1: Dolbeault Laplacian, orthogonality, uniqueness & Hodge isomorphism ker Δ ≃ ker d₁ / im d₀
    (∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K}
        {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
        (C : DolbeaultComplex M₀ M₁ M₂),
      (∀ α β, M₁.ip (laplacian C α) β = M₁.ip α (laplacian C β)) ∧
      (∀ α, M₁.ip (laplacian C α) α = R.add (M₀.ip (C.d₀s α) (C.d₀s α)) (M₂.ip (C.d₁ α) (C.d₁ α))) ∧
      (∀ α, laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero) ∧
      (∀ h β γ, laplacian C h = M₁.zero →
        M₁.ip h (C.d₀ β) = R.zero ∧ M₁.ip h (C.d₁s γ) = R.zero ∧ M₁.ip (C.d₀ β) (C.d₁s γ) = R.zero) ∧
      (∀ h₁ h₂ β₁ β₂ γ₁ γ₂,
        laplacian C h₁ = M₁.zero → laplacian C h₂ = M₁.zero →
        M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)) = M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂)) →
        h₁ = h₂ ∧ C.d₀ β₁ = C.d₀ β₂ ∧ C.d₁s γ₁ = C.d₁s γ₂) ∧
      (∀ h₁ h₂, laplacian C h₁ = M₁.zero → laplacian C h₂ = M₁.zero →
        (CohomEq C h₁ h₂ ↔ h₁ = h₂)) ∧
      ((∀ α, ∃ h β γ, laplacian C h = M₁.zero ∧ α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) →
        ∀ α, C.d₁ α = M₂.zero →
          ∃ h, laplacian C h = M₁.zero ∧ CohomEq C α h ∧
            ∀ h', laplacian C h' = M₁.zero → CohomEq C α h' → h' = h)) ∧
    -- Part 2: Complex Hodge star & Serre duality on harmonic forms
    (∀ {K V₀ V₁ V₂ W₀ W₁ W₂ : Type} {R : PosRingData K}
        {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
        {N₀ : InnerModData R W₀} {N₁ : InnerModData R W₁} {N₂ : InnerModData R W₂}
        (C : DolbeaultComplex M₀ M₁ M₂) (D : DolbeaultComplex N₀ N₁ N₂)
        (S : HodgeStarData C D),
      (∀ α, S.star1 (laplacian C α) = laplacian D (S.star1 α)) ∧
      (∀ α, laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero) ∧
      (∀ β, laplacian D β = N₁.zero →
        ∃ α, laplacian C α = M₁.zero ∧ S.star1 α = β ∧
          ∀ α', S.star1 α' = β → α' = α)) ∧
    -- Part 3: Green's operator & harmonic projector
    (∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K}
        {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
        (C : DolbeaultComplex M₀ M₁ M₂) (GD : GreenData C),
      (∀ α, GD.H (GD.H α) = GD.H α) ∧
      (∀ h, laplacian C h = M₁.zero → GD.H h = h) ∧
      (∀ β, GD.H (C.d₀ β) = M₁.zero) ∧
      (∀ γ, GD.H (C.d₁s γ) = M₁.zero) ∧
      (∀ α, GD.H (laplacian C α) = M₁.zero) ∧
      (∀ α, C.d₁ α = M₂.zero → CohomEq C α (GD.H α)) ∧
      (∀ α₁ α₂, C.d₁ α₁ = M₂.zero → C.d₁ α₂ = M₂.zero →
        (CohomEq C α₁ α₂ ↔ GD.H α₁ = GD.H α₂))) ∧
    -- Part 4: Explicit non-degenerate witness on K → K² → K
    (∀ {K : Type} (R : PosRingData K), R.one ≠ R.zero →
      (∀ x y, laplacian (witnessComplex R) (x, y) = (x, R.zero)) ∧
      (∀ x y, laplacian (dualWitnessComplex R) (x, y) = (R.zero, y)) ∧
      (∀ x y, (witnessHodgeStar R).star1 (laplacian (witnessComplex R) (x, y)) =
        laplacian (dualWitnessComplex R) ((witnessHodgeStar R).star1 (x, y))) ∧
      laplacian (witnessComplex R) (R.zero, R.one) = (R.zero, R.zero) ∧
      (R.zero, R.one) ≠ (R.zero, R.zero) ∧
      ¬ CohomEq (witnessComplex R) (R.zero, R.one) (R.zero, R.zero) ∧
      (witnessGreen R).H (R.one, R.one) = (R.zero, R.one)) := by
  sorry

end OMA.S_mo_346063
