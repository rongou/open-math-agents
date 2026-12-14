import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# MathOverflow mo-462984: Parallel transport of global sections and Riemannian curvature

Formalization of the operator-level parallel transport construction on global sections
`Γ(E)` of a real vector bundle `E → M` along a flow `θ : ℝ → M → M`, and the
second-order mixed-derivative formulas for the commutator
`P_t⁻¹ Q_s⁻¹ P_t Q_s` and the Lie-bracket-corrected holonomy `R_{ts} P_t⁻¹ Q_s⁻¹ P_t Q_s`
yielding the Riemannian curvature operator `∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X,Y]}`.
-/

namespace OMA.S_mo_462984

/-- Given a flow `θ : ℝ → M → M` with `θ t (θ (-t) q) = q` and fiberwise linear parallel
transport maps `P t p : E p →ₗ[ℝ] E (θ t p)`, the induced linear operator `𝒫_t` on global
sections `∀ p : M, E p` is defined by
`(𝒫_t σ) q = (hθinv t q) ▸ P t (θ (-t) q) (σ (θ (-t) q))`. -/
def sectionTransport {M : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (θ : ℝ → M → M)
    (hθinv : ∀ t q, θ t (θ (-t) q) = q)
    (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
    (t : ℝ) : (∀ p, E p) →ₗ[ℝ] (∀ p, E p) where
  toFun σ q := (hθinv t q) ▸ P t (θ (-t) q) (σ (θ (-t) q))
  map_add' σ τ := by
    ext q
    change (hθinv t q) ▸ (P t (θ (-t) q)) (σ (θ (-t) q) + τ (θ (-t) q)) =
      ((hθinv t q) ▸ P t (θ (-t) q) (σ (θ (-t) q))) +
      ((hθinv t q) ▸ P t (θ (-t) q) (τ (θ (-t) q)))
    rw [(P t (θ (-t) q)).map_add]
    exact (show ∀ {q₁ q₂ : M} (h : q₁ = q₂) (x y : E q₁), h ▸ (x + y) = (h ▸ x) + (h ▸ y)
      from fun h x y => by subst h; rfl) (hθinv t q) _ _
  map_smul' c σ := by
    ext q
    change (hθinv t q) ▸ (P t (θ (-t) q)) (c • σ (θ (-t) q)) =
      c • ((hθinv t q) ▸ P t (θ (-t) q) (σ (θ (-t) q)))
    rw [(P t (θ (-t) q)).map_smul]
    exact (show ∀ {q₁ q₂ : M} (h : q₁ = q₂) (x : E q₁), h ▸ (c • x) = c • (h ▸ x)
      from fun h x => by subst h; rfl) (hθinv t q) _

/-- The commutator holonomy family `P_t⁻¹ Q_s⁻¹ P_t Q_s` in a normed operator algebra. -/
def commFlow {𝔸 : Type} [NormedRing 𝔸]
    (P P_inv Q Q_inv : ℝ → 𝔸) (t s : ℝ) : 𝔸 :=
  P_inv t * Q_inv s * P t * Q s

/--
Main theorem for `mo-462984`:
1. **Global-section parallel transport operator**: For any flow `θ` and cocycle of
   fiberwise linear parallel transport maps `P`, the operator `𝒫_t = sectionTransport θ hθinv P t`
   satisfies `(𝒫_t σ) (θ t p) = P t p (σ p)`, the one-parameter group law
   `𝒫_s ∘ 𝒫_t = 𝒫_{s+t}`, `𝒫_0 = id`, `𝒫_{-t} = 𝒫_t⁻¹`, and
   `(𝒫_{-t} σ) p = (hθinv (-t) p) ▸ P (-t) (θ (-(-t)) p) (σ (θ (-(-t)) p))`.
2. **Inverse-curve derivative**: In a normed `ℝ`-algebra `𝔸`, if `P_inv t * P t = 1`
   with `P 0 = 1`, `P_inv 0 = 1`, `HasDerivAt P_inv nablaX 0`, and `HasDerivAt P dP0 0`,
   then `dP0 = -nablaX` (matching `d/dt|_{t=0} P_{-t} = ∇_X` and `P_t = 1 + A(t)` with
   `A'(0) = -∇_X`).
3. **Second-order commutator formula**: Without assuming `X` and `Y` commute,
   `∂²/(∂t ∂s)|_{t=s=0} (P_t⁻¹ Q_s⁻¹ P_t Q_s) = ∇_X ∇_Y - ∇_Y ∇_X`.
4. **Riemannian curvature formula**: Including the Lie-bracket correction `R_{ts}`,
   `∂²/(∂t ∂s)|_{t=s=0} (R_{ts} P_t⁻¹ Q_s⁻¹ P_t Q_s) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X,Y]}`.
-/
theorem main :
    (∀ {M : Type} {E : M → Type}
      [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
      (θ : ℝ → M → M)
      (hθ0 : ∀ p, θ 0 p = p)
      (hθadd : ∀ s t p, θ (s + t) p = θ s (θ t p))
      (hθinv : ∀ t q, θ t (θ (-t) q) = q)
      (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
      (hP0 : ∀ p v, P 0 p v = (hθ0 p).symm ▸ v)
      (hPadd : ∀ s t p v, P (s + t) p v = (hθadd s t p).symm ▸ P s (θ t p) (P t p v)),
      (∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p)) ∧
      (∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
        sectionTransport θ hθinv P (s + t)) ∧
      (sectionTransport θ hθinv P 0 = LinearMap.id) ∧
      (∀ t, (sectionTransport θ hθinv P (-t)).comp (sectionTransport θ hθinv P t) = LinearMap.id ∧
            (sectionTransport θ hθinv P t).comp (sectionTransport θ hθinv P (-t)) = LinearMap.id) ∧
      (∀ t p σ, sectionTransport θ hθinv P (-t) σ p =
        (hθinv (-t) p) ▸ P (-t) (θ (-(-t)) p) (σ (θ (-(-t)) p))))
    ∧
    (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv : ℝ → 𝔸) (nablaX dP0 : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hinv : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P dP0 0),
      dP0 = -nablaX)
    ∧
    (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv : ℝ → 𝔸) (nablaX nablaY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0),
      ∃ d_s : ℝ → 𝔸,
        (∀ t : ℝ, HasDerivAt (fun s => commFlow P P_inv Q Q_inv t s) (d_s t) 0) ∧
        HasDerivAt d_s (nablaX * nablaY - nablaY * nablaX) 0)
    ∧
    (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv R : ℝ → 𝔸) (nablaX nablaY nablaXY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hR0 : R 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0)
      (hdR : HasDerivAt R (-nablaXY) 0),
      ∃ d_s_corr : ℝ → 𝔸,
        (∀ t : ℝ, HasDerivAt (fun s => R (t * s) * commFlow P P_inv Q Q_inv t s) (d_s_corr t) 0) ∧
        HasDerivAt d_s_corr (nablaX * nablaY - nablaY * nablaX - nablaXY) 0) := by
  sorry

end OMA.S_mo_462984
