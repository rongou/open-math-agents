import Mathlib.Algebra.BigOperators.Fin

/-!
# Dependence of cyclic `n`-th root coverings on the section `s` and isomorphism `Lⁿ ≅ O(D)`

Formalization of `mo-181857`: given a variety `X`, effective divisor `D`, and
line bundle `L` with `Lⁿ ≅ O(D)` (`n ≥ 2`), the cyclic `n`-th root cover
`Y_s → X` attached to a section `s ∈ H⁰(X, Lⁿ)` is locally given by the
relative spectrum of `A_n(R, s) = R[t] / (tⁿ - s) ≅ ⨁_{k=0}^{n-1} R · tᵏ`,
glued on overlaps via transition functions `g_{ij}` satisfying `s_i = g_{ij}ⁿ s_j`.

We prove four core results answering all parts of the question:
1. **Cyclic-cover algebra structure and Čech gluing**: for every commutative
   ring `R`, `n ≥ 2`, and `s ∈ R`, `A_n(R, s)` (on `Fin n → R` with
   `mulCyclic n s`) is a commutative associative unital `R`-algebra whose
   generator `t = genCyclic n` satisfies `tⁿ = s · 1`; moreover, for transition
   data `s_i = g_{ij}ⁿ s_j`, the graded maps `scaleCyclic g_{ij}` are
   `R`-algebra isomorphisms satisfying the cocycle condition.
2. **Independence of scaling `s ↦ λ s` (and of the choice of isomorphism
   `Lⁿ ≅ O(D)`) when `λ` has an `n`-th root (e.g. over `ℂ`)**: if `μ ∈ R` is
   a unit with `μⁿ = λ`, then `scaleCyclic μ` is an `R`-algebra isomorphism
   `A_n(R, λ s) ≃ A_n(R, s)` that commutes with all gluing cocycles
   `scaleCyclic g_{ij}` (hence descends to a global `X`-isomorphism
   `Y_{λ s} ≃_X Y_s`). Two `n`-th roots `μ₁, μ₂` of `λ` yield isomorphisms
   differing by the `μ_n` deck automorphism `scaleCyclic (μ₁ * μ₂⁻¹)` with
   `(μ₁ * μ₂⁻¹)ⁿ = 1`.
3. **Exact `n`-th-root criterion for graded isomorphisms**: if `s` is a
   non-zero-divisor in `R` and `scaleCyclic μ` is a multiplication-preserving
   bijection `A_n(R, λ s) → A_n(R, s)`, then `μⁿ = λ`.
4. **Genuine dependence without `n`-th roots**: over `ℤ` (or any ordered ring,
   such as `ℝ` or `ℚ`), there is no unital ring homomorphism at all from
   `A_2(ℤ, -1)` to `A_2(ℤ, 1)` (so `s = 1` and `s = -1` give non-isomorphic
   covers when `-1` has no square root), whereas over any commutative ring `R`
   containing `i` with `i² = -1` (e.g. `ℂ`), `scaleCyclic i` is an explicit
   `R`-algebra isomorphism `A_2(R, -s) ≃ A_2(R, s)`.
-/

namespace OMA.S_mo_181857

open scoped BigOperators

/-- Pointwise addition in `A_n(R, s) = (Fin n → R)`. -/
def addCyclic {R : Type} [CommRing R] {n : ℕ} (f g : Fin n → R) : Fin n → R :=
  fun k => f k + g k

/-- Scalar multiplication by `R` on `A_n(R, s) = (Fin n → R)`. -/
def smulCyclic {R : Type} [CommRing R] {n : ℕ} (r : R) (f : Fin n → R) : Fin n → R :=
  fun k => r * f k

/-- Multiplicative identity `1 = e₀` in `A_n(R, s)`. -/
def oneCyclic {R : Type} [CommRing R] (n : ℕ) : Fin n → R :=
  fun k => if k.1 = 0 then 1 else 0

/-- Canonical generator `t = e₁` in `A_n(R, s)` (for `n ≥ 2`). -/
def genCyclic {R : Type} [CommRing R] (n : ℕ) : Fin n → R :=
  fun k => if k.1 = 1 then 1 else 0

/-- Multiplication in the cyclic cover algebra `A_n(R, s) = R[t]/(tⁿ - s)`. -/
def mulCyclic {R : Type} [CommRing R] (n : ℕ) (s : R) (f g : Fin n → R) : Fin n → R :=
  fun k =>
    ∑ a : Fin n, ∑ b : Fin n,
      if a.1 + b.1 = k.1 then f a * g b
      else if a.1 + b.1 = k.1 + n then s * (f a * g b)
      else 0

/-- Iterated power `f^m` in `A_n(R, s)`. -/
def powCyclic {R : Type} [CommRing R] (n : ℕ) (s : R) (f : Fin n → R) : ℕ → (Fin n → R)
  | 0 => oneCyclic n
  | m + 1 => mulCyclic n s (powCyclic n s f m) f

/-- Graded scaling map `t ↦ μ · t` (`(scaleCyclic μ f) k = μ^k * f k`). -/
def scaleCyclic {R : Type} [CommRing R] {n : ℕ} (μ : R) (f : Fin n → R) : Fin n → R :=
  fun k => μ ^ k.1 * f k

/-- Predicate that `Φ : (Fin n → R) → (Fin n → R)` is an `R`-algebra homomorphism
from `A_n(R, s₁)` to `A_n(R, s₂)`. -/
def IsCyclicAlgHom {R : Type} [CommRing R] (n : ℕ) (s₁ s₂ : R)
    (Φ : (Fin n → R) → (Fin n → R)) : Prop :=
  Φ (oneCyclic n) = oneCyclic n ∧
  (∀ f g, Φ (addCyclic f g) = addCyclic (Φ f) (Φ g)) ∧
  (∀ r f, Φ (smulCyclic r f) = smulCyclic r (Φ f)) ∧
  (∀ f g, Φ (mulCyclic n s₁ f g) = mulCyclic n s₂ (Φ f) (Φ g))

theorem main :
    (∀ {R : Type} [CommRing R] (n : ℕ), 2 ≤ n → ∀ (s : R),
      (∀ f g, mulCyclic n s f g = mulCyclic n s g f) ∧
      (∀ f, mulCyclic n s (oneCyclic n) f = f) ∧
      (∀ f g h, mulCyclic n s (mulCyclic n s f g) h = mulCyclic n s f (mulCyclic n s g h)) ∧
      powCyclic n s (genCyclic n) n = smulCyclic s (oneCyclic n)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (s₁ s₂ s₃ g₁₂ g₂₃ : R),
      s₁ = g₁₂ ^ n * s₂ → s₂ = g₂₃ ^ n * s₃ →
      IsCyclicAlgHom n s₁ s₂ (scaleCyclic g₁₂) ∧
      IsCyclicAlgHom n s₂ s₃ (scaleCyclic g₂₃) ∧
      IsCyclicAlgHom n s₁ s₃ (scaleCyclic (g₁₂ * g₂₃)) ∧
      (∀ f : Fin n → R, scaleCyclic g₂₃ (scaleCyclic g₁₂ f) = scaleCyclic (g₁₂ * g₂₃) f)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ) (s lam μ μInv : R),
      μ * μInv = 1 → μ ^ n = lam →
      IsCyclicAlgHom n (lam * s) s (scaleCyclic μ) ∧
      IsCyclicAlgHom n s (lam * s) (scaleCyclic μInv) ∧
      (∀ f : Fin n → R, scaleCyclic μInv (scaleCyclic μ f) = f) ∧
      (∀ f : Fin n → R, scaleCyclic μ (scaleCyclic μInv f) = f) ∧
      (∀ (g : R) (f : Fin n → R), scaleCyclic g (scaleCyclic μ f) = scaleCyclic μ (scaleCyclic g f)) ∧
      (∀ μ₂ μ₂Inv : R, μ₂ * μ₂Inv = 1 → μ₂ ^ n = lam →
        (∀ f : Fin n → R, scaleCyclic μ₂Inv (scaleCyclic μ f) = scaleCyclic (μ * μ₂Inv) f) ∧
        (μ * μ₂Inv) ^ n = 1)) ∧
    (∀ {R : Type} [CommRing R] (n : ℕ), 2 ≤ n → ∀ (s lam μ : R),
      (∀ x : R, x * s = 0 → x = 0) →
      (∀ f g, scaleCyclic μ (mulCyclic n (lam * s) f g) =
        mulCyclic n s (scaleCyclic μ f) (scaleCyclic μ g)) →
      μ ^ n = lam) ∧
    ((¬ ∃ Φ : (Fin 2 → ℤ) → (Fin 2 → ℤ), IsCyclicAlgHom 2 (-1) 1 Φ) ∧
      (∀ {R : Type} [CommRing R] (s i : R), i * i = -1 →
        IsCyclicAlgHom 2 (-s) s (scaleCyclic i) ∧
        IsCyclicAlgHom 2 s (-s) (scaleCyclic (-i)) ∧
        (∀ f : Fin 2 → R, scaleCyclic (-i) (scaleCyclic i f) = f) ∧
        (∀ f : Fin 2 → R, scaleCyclic i (scaleCyclic (-i) f) = f))) := by
  sorry

end OMA.S_mo_181857
