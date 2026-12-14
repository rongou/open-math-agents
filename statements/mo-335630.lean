import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic

namespace OMA.S_mo_335630

/-- The `(k, m)`-unshuffles in `S_{k + m}`: permutations strictly increasing on the first `k`
indices (`Fin.castAdd m`, passed directly to the outer cochain or bracket) and strictly
increasing on the last `m` indices (`Fin.natAdd k`, passed into the inner `m`-ary bracket). -/
def unshuffles (k m : ℕ) : Finset (Equiv.Perm (Fin (k + m))) :=
  Finset.univ.filter fun σ =>
    (∀ i j : Fin k, i < j → σ (Fin.castAdd m i) < σ (Fin.castAdd m j)) ∧
    (∀ i j : Fin m, i < j → σ (Fin.natAdd k i) < σ (Fin.natAdd k j))

/-- The Chevalley-Eilenberg / `L_infty` cochain differential induced by an alternating
`m`-ary bracket `μ : L [⋀^Fin m]→ₗ[R] L`, evaluated on a `(k + 1)`-cochain `ω` and a
`(k + m)`-tuple `x`. -/
def cochainDiffEval {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {m k : ℕ}
    (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R) (x : Fin (k + m) → L) : R :=
  ∑ σ ∈ unshuffles k m,
    (Equiv.Perm.sign σ : ℤ) •
      ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k)) (x ∘ σ ∘ Fin.castAdd m))

/-- The unshuffle (`L_infty`) Jacobiator of an alternating `(n + 1)`-ary bracket `μ`,
summing over `(n, n + 1)`-unshuffles with permutation signs. -/
def jacobiSh {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {n : ℕ}
    (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin (n + (n + 1)) → L) : L :=
  ∑ σ ∈ unshuffles n (n + 1),
    (Equiv.Perm.sign σ : ℤ) •
      μ (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd n)) (x ∘ σ ∘ Fin.castAdd (n + 1)))

/-- The higher cyclic Jacobiator of an alternating `(n + 1)`-ary bracket `μ`, summing over
all `2n + 1` cyclic shifts of the `2n + 1` arguments. -/
def jacobiCyc {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {n : ℕ}
    (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin (n + (n + 1)) → L) : L :=
  ∑ r : Fin (n + (n + 1)),
    μ (Fin.cons (μ (x ∘ Equiv.addRight r ∘ Fin.natAdd n))
      (x ∘ Equiv.addRight r ∘ Fin.castAdd (n + 1)))

/-- Complete characterization of the cyclic higher Jacobi identity and cochain differentials
`d_μ^2 = 0` for alternating `m`-ary brackets:
1. For every arity `m` and degree `k`, `cochainDiffEval μ` defines a genuine `R`-linear
   differential `d_μ` sending alternating `(k + 1)`-cochains to alternating `(k + m)`-cochains.
2. Universal antisymmetrization identity (all arities `m = n + 1 >= 1`): antisymmetrizing
   `jacobiCyc μ` over `S_{2n + 1}` equals `(2n + 1) * n! * (n + 1)!` times `jacobiSh μ`.
3. For every even arity `m = n + 1`:
   (a) Over any commutative ring `R`, `jacobiSh μ = 0` implies `d_μ^2 = 0` in all degrees.
   (b) Over `ℚ`, the higher cyclic Jacobi identity `jacobiCyc μ = 0` implies `d_μ^2 = 0` in
       all degrees.
4. At the classical Lie arity `m = 2` (`n = 1`), `jacobiSh μ = jacobiCyc μ` identically, and
   `jacobiCyc μ = 0` is equivalent to the Leibniz derivation identity.
5. Sharpness of both hypotheses:
   (a) At higher even arity `m = 4`, there exists an alternating `4`-ary bracket on `ℚ^4` with
       `jacobiSh μ = 0` (hence `d_μ^2 = 0` in all degrees) yet `jacobiCyc μ ≠ 0`.
   (b) At odd arity `m = 3`, there exists an alternating `3`-ary bracket on `ℚ^8` satisfying
       both `jacobiCyc μ = 0` and `jacobiSh μ = 0`, yet `d_μ^2 ≠ 0` on `2`-cochains. -/
theorem main :
    (∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] (m k : ℕ)
      (μ : L [⋀^Fin m]→ₗ[R] L),
      ∃ d : (L [⋀^Fin (k + 1)]→ₗ[R] R) →ₗ[R] (L [⋀^Fin (k + m)]→ₗ[R] R),
        ∀ ω x, d ω x = cochainDiffEval μ ω x) ∧
    (∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] (n : ℕ)
      (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin (n + (n + 1)) → L),
      ∑ π : Equiv.Perm (Fin (n + (n + 1))),
        (Equiv.Perm.sign π : ℤ) • jacobiCyc μ (x ∘ π) =
        ((n + (n + 1)) * n.factorial * (n + 1).factorial : ℕ) • jacobiSh μ x) ∧
    (∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] (n k : ℕ)
      (_ : Even (n + 1)) (μ : L [⋀^Fin (n + 1)]→ₗ[R] L)
      (ω : L [⋀^Fin (k + 1)]→ₗ[R] R) (dω : L [⋀^Fin ((k + n) + 1)]→ₗ[R] R),
      (∀ y, dω y = cochainDiffEval μ ω y) →
      (∀ z, jacobiSh μ z = 0) →
      ∀ x, cochainDiffEval μ dω x = 0) ∧
    (∀ (L : Type) [AddCommGroup L] [Module ℚ L] (n k : ℕ)
      (_ : Even (n + 1)) (μ : L [⋀^Fin (n + 1)]→ₗ[ℚ] L)
      (ω : L [⋀^Fin (k + 1)]→ₗ[ℚ] ℚ) (dω : L [⋀^Fin ((k + n) + 1)]→ₗ[ℚ] ℚ),
      (∀ y, dω y = cochainDiffEval μ ω y) →
      (∀ z, jacobiCyc μ z = 0) →
      ∀ x, cochainDiffEval μ dω x = 0) ∧
    (∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L]
      (μ : L [⋀^Fin 2]→ₗ[R] L),
      (∀ x, jacobiSh μ x = jacobiCyc μ x) ∧
      ((∀ x, jacobiCyc μ x = 0) ↔
        ∀ a b c : L, μ ![a, μ ![b, c]] = μ ![μ ![a, b], c] + μ ![b, μ ![a, c]])) ∧
    (∃ μ : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] (Fin 4 → ℚ),
      (∀ z, jacobiSh μ z = 0) ∧ ∃ z, jacobiCyc μ z ≠ 0) ∧
    (∃ (μ : (Fin 8 → ℚ) [⋀^Fin 3]→ₗ[ℚ] (Fin 8 → ℚ))
      (ω : (Fin 8 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ)
      (dω : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ),
      (∀ y, dω y = cochainDiffEval μ ω y) ∧
      (∀ z, jacobiCyc μ z = 0) ∧
      (∀ z, jacobiSh μ z = 0) ∧
      ∃ x, cochainDiffEval μ dω x ≠ 0) := by
  sorry

end OMA.S_mo_335630
