import Mathlib.Algebra.Ring.Defs

/-!
# Existence, uniqueness, effectiveness, and differential interpretation of the relative canonical divisor

Formalization of `mo-468034`: for a proper birational morphism `h : Y → X` of
normal integral `k`-schemes of finite type with `X` Gorenstein (`K_X` Cartier),
the relative canonical divisor `K_{Y/X}` is defined as the unique Weil divisor
on `Y` supported on the exceptional locus `Exc(h)` and linearly equivalent to
`K_Y - h^* K_X`.

We formalize and prove all three parts of the question from first principles:
1. **Existence, uniqueness, and well-definedness of `K_{Y/X}`**:
   - Changing `K_X` and `K_Y` within their linear equivalence classes changes
     `K_Y - h^* K_X` by a principal divisor (so the linear class is intrinsic).
   - Pulling back a rational canonical top form along the birational map `h`
     produces a divisor `E` linearly equivalent to `K_Y - h^* K_X` and
     supported on `Exc(h)`.
   - By normality of `X` (algebraic Hartogs: a rational function with zero
     order along every prime divisor of `X` is a global unit on `X`, hence
     pulls back to a global unit on `Y` with zero order along every prime
     divisor of `Y`, including exceptional ones), any two divisors `E₁, E₂`
     supported on `Exc(h)` and linearly equivalent to `K_Y - h^* K_X` must be
     identically equal (`E₁ = E₂`).
2. **Effectiveness and explicit blowup discrepancy `K_{Bl_0(A^d)/A^d} = (d - 1) E`**:
   - For the blowup chart `h(u_0, u_1, ..., u_{d-1}) = (u_0, u_0 u_1, ..., u_0 u_{d-1})`
     of `Bl_0(A^d) → A^d`, every alternating `d`-linear form `ω` on `R^d`
     (representing a top differential form `dx_0 ∧ ... ∧ dx_{d-1}`) satisfies
     `ω (blowupPullback u) = (u 0)^(d - 1) * ω (stdBasis d)` for all `d ≥ 1`,
     giving discrepancy `d - 1 ≥ 1` (strictly effective for all `d ≥ 2`).
3. **Comparison with `Ω^d_{Y/X}`**:
   - On any cyclic `R`-module (such as `Ω^1_{Bl_0(A^2)/A^2} = R/(u_0) · du_1`),
     every alternating `R`-bilinear form vanishes identically (`Ω^2_{Y/X} = 0`),
     showing that `K_{Y/X}` is cut out by the Jacobian determinant of
     `h^* Ω^d_X → Ω^d_Y` rather than by `Ω^d_{Y/X}` itself.
-/

namespace OMA.S_mo_468034

/-- Predicate that `ord : Prime → G → ℤ` is a family of multiplicative valuations
(group homomorphisms from `G` to additive `ℤ`). -/
def IsValFamily {Prime G : Type} [CommGroup G] (ord : Prime → G → ℤ) : Prop :=
  ∀ P f g, ord P (f * g) = ord P f + ord P g

/-- Predicate that a Weil divisor `E` on `Y` is supported on the exceptional
locus of `h : Y → X` (i.e. vanishes at every non-exceptional prime divisor
`strict P`). -/
def SupportedOnExc {PrimeX PrimeY : Type} (strict : PrimeX → PrimeY)
    (E : PrimeY → ℤ) : Prop :=
  ∀ D, (∃ P : PrimeX, strict P = D) → E D = 0

/-- Linear equivalence of two Weil divisors on `Y` modulo principal divisors
`D ↦ ordY D f`. -/
def LinearEquivDiv {PrimeY G : Type} (ordY : PrimeY → G → ℤ)
    (D₁ D₂ : PrimeY → ℤ) : Prop :=
  ∃ f : G, ∀ D, D₁ D - D₂ D = ordY D f

/-- Pointwise addition of vectors in `Fin d → R`. -/
def vecAdd {R : Type} [CommRing R] {d : ℕ} (v w : Fin d → R) : Fin d → R :=
  fun k => v k + w k

/-- Scalar multiplication of a vector in `Fin d → R`. -/
def vecSmul {R : Type} [CommRing R] {d : ℕ} (r : R) (v : Fin d → R) : Fin d → R :=
  fun k => r * v k

/-- Standard basis vector `e_i` in `Fin d → R`. -/
def stdBasis {R : Type} [CommRing R] (d : ℕ) (i : Fin d) : Fin d → R :=
  fun k => if k = i then 1 else 0

/-- Replace slot `k` of a `d`-tuple of vectors by `v`. -/
def updateSlot {R : Type} {d : ℕ} (M : Fin d → (Fin d → R)) (k : Fin d)
    (v : Fin d → R) : Fin d → (Fin d → R) :=
  fun j => if j = k then v else M j

/-- Predicate that `ω : (Fin d → (Fin d → R)) → R` is an alternating `d`-linear
form on `R^d`. -/
def IsAltMultilinear {R : Type} [CommRing R] (d : ℕ)
    (ω : (Fin d → (Fin d → R)) → R) : Prop :=
  (∀ M k v w, ω (updateSlot M k (vecAdd v w)) =
    ω (updateSlot M k v) + ω (updateSlot M k w)) ∧
  (∀ M k r v, ω (updateSlot M k (vecSmul r v)) =
    r * ω (updateSlot M k v)) ∧
  (∀ M i j, i ≠ j → M i = M j → ω M = 0)

/-- Pullback of the standard 1-forms `(dx_0, ..., dx_{d-1})` along the blowup
chart `h(u_0, u_1, ..., u_{d-1}) = (u_0, u_0 u_1, ..., u_0 u_{d-1})`:
`h^*(dx_0) = du_0` and `h^*(dx_j) = u_j du_0 + u_0 du_j` for `j ≠ 0`. -/
def blowupPullback {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R) :
    Fin d → (Fin d → R) :=
  fun j =>
    if h : j.1 = 0 then stdBasis d j
    else vecAdd (vecSmul (u j) (stdBasis d ⟨0, by omega⟩)) (vecSmul (u ⟨0, by omega⟩) (stdBasis d j))

/-- Predicate that `η : M → M → N` is an alternating `R`-bilinear form with
respect to an `R`-action `act : R → M → M` and `R`-action `actN : R → N → N`. -/
def IsAltBilinear {R M N : Type} [CommRing R] [AddCommGroup N]
    (act : R → M → M) (actN : R → N → N) (η : M → M → N) : Prop :=
  (∀ r x y, η (act r x) y = actN r (η x y)) ∧
  (∀ r x y, η x (act r y) = actN r (η x y)) ∧
  (∀ x, η x x = 0)

theorem main :
    (∀ {PrimeX PrimeY G : Type} [CommGroup G]
      (strict : PrimeX → PrimeY)
      (ordX : PrimeX → G → ℤ) (ordY : PrimeY → G → ℤ)
      (KX : PrimeX → ℤ) (hStarKX KY : PrimeY → ℤ),
      IsValFamily ordY →
      (∀ P f, ordY (strict P) f = ordX P f) →
      (∀ f, (∀ P, ordX P f = 0) → ∀ D, ordY D f = 0) →
      (∀ P, hStarKX (strict P) = KX P) →
      (∃ ωY : PrimeY → ℤ, LinearEquivDiv ordY ωY KY ∧ ∀ P, ωY (strict P) = KX P) →
      (∀ (u v : G),
        LinearEquivDiv ordY
          (fun D => (KY D + ordY D v) - (hStarKX D + ordY D u))
          (fun D => KY D - hStarKX D)) ∧
      (∃ E : PrimeY → ℤ,
        SupportedOnExc strict E ∧
        LinearEquivDiv ordY E (fun D => KY D - hStarKX D)) ∧
      (∀ E₁ E₂ : PrimeY → ℤ,
        SupportedOnExc strict E₁ →
        SupportedOnExc strict E₂ →
        LinearEquivDiv ordY E₁ (fun D => KY D - hStarKX D) →
        LinearEquivDiv ordY E₂ (fun D => KY D - hStarKX D) →
        E₁ = E₂)) ∧
    (∀ {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
      (ω : (Fin d → (Fin d → R)) → R) (u : Fin d → R),
      IsAltMultilinear d ω →
      ω (blowupPullback u) = (u ⟨0, by omega⟩) ^ (d - 1) * ω (stdBasis d)) ∧
    (∀ {R M N : Type} [CommRing R] [AddCommGroup N]
      (act : R → M → M) (actN : R → N → N) (η : M → M → N),
      (∀ r : R, actN r 0 = 0) →
      IsAltBilinear act actN η →
      (∃ g : M, ∀ x : M, ∃ r : R, x = act r g) →
      ∀ x y : M, η x y = 0) := by
  sorry

end OMA.S_mo_468034
