import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Complex.Basic

/-!
# MathOverflow 463585: Gelfand-Kazhdan criterion, exposition by Paul Garrett

In Paul Garrett's exposition of the Gelfand-Kazhdan criterion (pages 3–4), the intertwining map
`S` satisfies `S (R_g η) = g · S η` for the right regular action `(R_g η)(y) = η(y * g)`, and
the Page 4 lemma states `B(α ⊗ β) = t(S(β * α))`. The question identifies a discrepancy in
Garrett's intermediate chain
`B(α ⊗ β) = T α (S β) = ∫ α(x) t(x · S β) dx = ∫ α(x) t(S(R_x⁻¹ β)) dx`
and asks whether `R_x⁻¹` should instead be `R_x`.

We formalize the complete resolution:
1. **Left-action and contragredient laws**: Right translation `(rightTrans g η) y = η (y * g)`
   is a left `G`-action, and the contragredient `(contragredient π g t) v = t (π g⁻¹ v)` is a
   left `G`-action on `V →ₗ[ℂ] ℂ`.
2. **General unimodular Haar-integral identities (`MeasureTheory.Measure G`)**:
   - For any measurable group `G` with left- and inversion-invariant measure `μ`,
     `∫ x, α x * rightTrans x⁻¹ β y ∂μ = conv μ β α y`, whereas without the inverse
     `∫ x, α x * rightTrans x β y ∂μ = conv μ β (reflect α) y` (`reflect α x = α x⁻¹`).
   - For any linear representation `π` and equivariant `S` (`S (rightTrans g η) = π g (S η)`),
     the contragredient action `contragredient π x t (S β)` yields
     `∫ x, α x * contragredient π x t (S β) ∂μ = ∫ x, α x * t (S (rightTrans x⁻¹ β)) ∂μ`
     (identifying the missing inverse in Garrett's middle step), whereas `t (π x (S β))` yields
     `∫ x, α x * t (S (rightTrans x β)) ∂μ`.
3. **End-to-end identity on compactly supported functions (`G →₀ ℂ`) for every group `G`**:
   - `∑ x ∈ α.support, α x * contragredient π x t (S β) = t (S (convFinsupp β α))`,
   - `∑ x ∈ α.support, α x * t (π x (S β)) = t (S (convFinsupp β (reflectFinsupp α)))`.
4. **Separating counterexample**: There exist a finite group `G`, equivariant `S`, `t`, and
   `α, β : G →₀ ℂ` such that
   `∑ x ∈ α.support, α x * t (S (rightTransFinsupp x β)) ≠ t (S (convFinsupp β α))`,
   confirming that `R_x` cannot replace `R_x⁻¹` in `B(α ⊗ β) = t(S(β * α))`.
-/

namespace OMA.S_mo_463585

open MeasureTheory

/-- Right regular translation `(R_g η)(y) = η(y * g)` on functions `G → ℂ`. -/
def rightTrans {G : Type*} [Mul G] (g : G) (η : G → ℂ) : G → ℂ :=
  fun y => η (y * g)

/-- Contragredient action `(g · t)(v) = t(π(g⁻¹)(v))` on linear functionals `V →ₗ[ℂ] ℂ`. -/
def contragredient {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) (g : G) (t : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  t.comp (π g⁻¹)

/-- Inversion reflection `α̌(x) = α(x⁻¹)` on functions `G → ℂ`. -/
def reflect {G : Type*} [Inv G] (α : G → ℂ) : G → ℂ :=
  fun x => α x⁻¹

/-- Group convolution `(β * α)(y) = ∫ u, β(u) * α(u⁻¹ * y) ∂μ`. -/
noncomputable def conv {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (β α : G → ℂ) : G → ℂ :=
  fun y => ∫ u, β u * α (u⁻¹ * y) ∂μ

/-- Right regular translation `(R_g η)(y) = η(y * g)` on finitely supported functions `G →₀ ℂ`. -/
noncomputable def rightTransFinsupp {G : Type*} [Group G] (g : G) (η : G →₀ ℂ) : G →₀ ℂ :=
  Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) η

/-- Inversion reflection `α̌(x) = α(x⁻¹)` on finitely supported functions `G →₀ ℂ`. -/
noncomputable def reflectFinsupp {G : Type*} [Group G] (α : G →₀ ℂ) : G →₀ ℂ :=
  Finsupp.equivMapDomain (Equiv.inv G) α

/-- Group-algebra convolution `(β * α)(y) = ∑_{u * v = y} β(u) * α(v)` on `G →₀ ℂ`. -/
noncomputable def convFinsupp {G : Type*} [Group G] (β α : G →₀ ℂ) : G →₀ ℂ :=
  β.sum fun u b => α.sum fun v a => Finsupp.single (u * v) (b * a)

theorem main :
    ((∀ {G : Type} [Group G] (g₁ g₂ : G) (η : G → ℂ),
        rightTrans (1 : G) η = η ∧
        rightTrans (g₁ * g₂) η = rightTrans g₁ (rightTrans g₂ η)) ∧
      (∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
        (π : G →* (V →ₗ[ℂ] V)) (g₁ g₂ : G) (t : V →ₗ[ℂ] ℂ),
        contragredient π 1 t = t ∧
        contragredient π (g₁ * g₂) t = contragredient π g₁ (contragredient π g₂ t))) ∧
    (∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
      (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
      (α β : G → ℂ) (y : G),
      (∫ x, α x * rightTrans x⁻¹ β y ∂μ = conv μ β α y) ∧
      (∫ x, α x * rightTrans x β y ∂μ = conv μ β (reflect α) y)) ∧
    (∀ {G V : Type} [Group G] [MeasurableSpace G] [AddCommGroup V] [Module ℂ V]
      (μ : Measure G) (π : G →* (V →ₗ[ℂ] V)) (S : (G → ℂ) →ₗ[ℂ] V)
      (t : V →ₗ[ℂ] ℂ) (α β : G → ℂ),
      (∀ g η, S (rightTrans g η) = π g (S η)) →
      (∫ x, α x * contragredient π x t (S β) ∂μ =
        ∫ x, α x * t (S (rightTrans x⁻¹ β)) ∂μ) ∧
      (∫ x, α x * t (π x (S β)) ∂μ =
        ∫ x, α x * t (S (rightTrans x β)) ∂μ)) ∧
    (∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
      (π : G →* (V →ₗ[ℂ] V)) (S : (G →₀ ℂ) →ₗ[ℂ] V)
      (t : V →ₗ[ℂ] ℂ) (α β : G →₀ ℂ),
      (∀ g η, S (rightTransFinsupp g η) = π g (S η)) →
      (∑ x ∈ α.support, α x * contragredient π x t (S β) =
        t (S (convFinsupp β α))) ∧
      (∑ x ∈ α.support, α x * t (π x (S β)) =
        t (S (convFinsupp β (reflectFinsupp α))))) ∧
    (∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : G →* (V →ₗ[ℂ] V)) (S : (G →₀ ℂ) →ₗ[ℂ] V)
      (t : V →ₗ[ℂ] ℂ) (α β : G →₀ ℂ),
      (∀ g η, S (rightTransFinsupp g η) = π g (S η)) ∧
      (∑ x ∈ α.support, α x * t (S (rightTransFinsupp x β)) ≠
        t (S (convFinsupp β α)))) := by
  sorry

end OMA.S_mo_463585
