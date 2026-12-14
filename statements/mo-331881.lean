import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Exterior derivative on loop space

Source: https://mathoverflow.net/questions/331881
Credit: @yhay81

On the infinite-dimensional smooth loop space `LX = C^∞(S^1, X)`, the exterior derivative
`d : Ω^k(LX) → Ω^{k+1}(LX)` is defined identically to the finite-dimensional case via the
coordinate-free Cartan/Koszul formula on the Lie-Rinehart pair `(A, L) = (C^∞(LX), Vect(LX))`
(where vector fields act as derivations on `A` and satisfy `[V, f • W] = f • [V, W] + V(f) • W`
and the Jacobi identity).

We prove that for any Lie-Rinehart pair `(A, L)`:
1. `d₀ f (V) = act V f` is `A`-linear in `V`.
2. `d₁ ω (V, W) = act V (ω W) - act W (ω V) - ω (bracket V W)` is alternating
   (`d₁ ω V V = 0`, `d₁ ω V W = -d₁ ω W V`) and `A`-bilinear in both arguments (the
   Leibniz derivation terms cancel identically).
3. `d₁ (d₀ f) = 0` for all `f : A`.
4. `d₂ (d₁ ω) = 0` for all `A`-linear 1-forms `ω : L →ₗ[A] A`, where
   `d₂ η U V W = act U (η V W) - act V (η U W) + act W (η U V) - η (bracket U V) W + η (bracket U W) V - η (bracket V W) U`.
-/

namespace OMA.S_mo_331881

def d1 {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (act : L → A → A) (bracket : L → L → L) (ω : L →ₗ[A] A) (V W : L) : A :=
  act V (ω W) - act W (ω V) - ω (bracket V W)

def d2 {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (act : L → A → A) (bracket : L → L → L) (η : L → L → A) (U V W : L) : A :=
  act U (η V W) - act V (η U W) + act W (η U V) -
    η (bracket U V) W + η (bracket U W) V - η (bracket V W) U

theorem main :
    ∀ {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
      (act : L → A → A) (bracket : L → L → L),
      -- Vector fields act as derivations of A, A-linearly in the vector field
      (∀ V f g, act V (f + g) = act V f + act V g) →
      (∀ V f g, act V (f - g) = act V f - act V g) →
      (∀ V f g, act V (f * g) = act V f * g + f * act V g) →
      (∀ f V g, act (f • V) g = f * act V g) →
      -- Lie bracket axioms + Lie-Rinehart anchor compatibility + Jacobi identity
      (∀ V, bracket V V = 0) →
      (∀ V W, bracket V W = -bracket W V) →
      (∀ V f W, bracket V (f • W) = f • bracket V W + (act V f) • W) →
      (∀ V W f, act (bracket V W) f = act V (act W f) - act W (act V f)) →
      (∀ U V W, bracket U (bracket V W) + bracket V (bracket W U) + bracket W (bracket U V) = 0) →
      ∀ (ω : L →ₗ[A] A) (f : A),
        -- (1) d1 ω is alternating and A-bilinear
        (∀ V, d1 act bracket ω V V = 0) ∧
        (∀ V W, d1 act bracket ω V W = -d1 act bracket ω W V) ∧
        (∀ g V W, d1 act bracket ω V (g • W) = g * d1 act bracket ω V W) ∧
        (∀ g V W, d1 act bracket ω (g • V) W = g * d1 act bracket ω V W) ∧
        -- (2) d1 (d0 f) = 0
        (∀ V W, act V (act W f) - act W (act V f) - act (bracket V W) f = 0) ∧
        -- (3) d2 (d1 ω) = 0
        (∀ U V W, d2 act bracket (d1 act bracket ω) U V W = 0) := by
  sorry

end OMA.S_mo_331881
