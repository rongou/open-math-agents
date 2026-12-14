import Mathlib.RingTheory.Derivation.Basic

/-!
# Twisted bimodule L = R ⊕ R ξ associated to a derivation and its short exact sequence

Source: https://mathoverflow.net/questions/511407 (question body).
In discussing Kisin's proof of Lemma 1.3.6 for `(φ, N_∇)`-modules over the Robba ring `R`, the
question defines the `(R, R)`-bimodule `L = R ⊕ R ξ` with left `R`-multiplication and right
`R`-action twisted by the derivation `N_∇` via `ξ · a = a ξ + N_∇(a)`, fitting into a short
exact sequence of `(R, R)`-bimodules `0 → R → L → R → 0`.

Conventions:
* `R : Type` is a commutative ring (`[CommRing R]`) and `N : Derivation ℤ R R` is a derivation.
* `L = R × R` has left `R`-action `leftAct a (r₁, r₂) = (a * r₁, a * r₂)` and twisted right
  `R`-action `rightAct N (r₁, r₂) a = (r₁ * a + r₂ * N a, r₂ * a)`.
* `ι r := (r, 0)` and `π (r₁, r₂) := r₂`.
* We prove that `rightAct N` satisfies all `(R, R)`-bimodule laws (right associativity, right
  unit, biadditivity, left-right compatibility), and that `ι, π` are `(R, R)`-bimodule
  homomorphisms with `ι` injective, `π` surjective, and `∀ x, π x = 0 ↔ ∃ r, ι r = x`.

Credit: @yhay81

Not stated here: Robba rings, Frobenius actions, slopes of `φ`-modules, tensoring with `M`,
or the question's query on slope purity in Kisin's Lemma 1.3.6.
-/

namespace OMA.S_mo_511407

/-- Left `R`-action on `R × R`. -/
def leftAct {R : Type} [CommRing R] (a : R) (x : R × R) : R × R :=
  (a * x.1, a * x.2)

/-- Right `R`-action on `R × R` twisted by a derivation `N : Derivation ℤ R R`. -/
def rightAct {R : Type} [CommRing R] (N : Derivation ℤ R R) (x : R × R) (a : R) : R × R :=
  (x.1 * a + x.2 * N a, x.2 * a)

theorem main :
    ∀ (R : Type) [CommRing R] (N : Derivation ℤ R R),
      let ι : R → R × R := fun r => (r, 0)
      let π : R × R → R := fun x => x.2
      (∀ (x : R × R) (a b : R), rightAct N (rightAct N x a) b = rightAct N x (a * b)) ∧
      (∀ (x : R × R), rightAct N x 1 = x) ∧
      (∀ (x y : R × R) (a : R), rightAct N (x + y) a = rightAct N x a + rightAct N y a) ∧
      (∀ (x : R × R) (a b : R), rightAct N x (a + b) = rightAct N x a + rightAct N x b) ∧
      (∀ (a b : R) (x : R × R), rightAct N (leftAct a x) b = leftAct a (rightAct N x b)) ∧
      (∀ (r a : R), leftAct a (ι r) = ι (a * r) ∧ rightAct N (ι r) a = ι (r * a)) ∧
      (∀ (x : R × R) (a : R), π (leftAct a x) = a * π x ∧ π (rightAct N x a) = π x * a) ∧
      Function.Injective ι ∧
      Function.Surjective π ∧
      (∀ x : R × R, π x = 0 ↔ ∃ r : R, ι r = x) := by
  sorry

end OMA.S_mo_511407
