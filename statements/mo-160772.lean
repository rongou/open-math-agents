import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_160772

/-- The mod-2 simplicial/Čech coboundary operator `δ` on `ZMod 2`-valued cochains.
Since `-1 = 1` in `ZMod 2`, the alternating signs all equal `1`. -/
def coboundary {X : Type} {k : ℕ} (c : (Fin (k + 1) → X) → ZMod 2) :
    (Fin (k + 2) → X) → ZMod 2 :=
  fun σ => ∑ i : Fin (k + 2), c (σ ∘ i.succAbove)

/-- Pullback of a `ZMod 2`-valued cochain along a map `π : P → X` (such as a frame bundle
projection). -/
def pullback {P X : Type} {k : ℕ} (π : P → X) (c : (Fin (k + 1) → X) → ZMod 2) :
    (Fin (k + 1) → P) → ZMod 2 :=
  fun σ => c (π ∘ σ)

/-- The canonical cone trivialization `F = h_{x₀}(w)` of a `ZMod 2`-valued `(n + 1)`-cochain `w`
on a contractible total space `E` with basepoint `x₀ : E` (modeling the tautological framing on
the universal bundle `EO → BO`). -/
def canonTriv {E : Type} {n : ℕ} (x₀ : E) (w : (Fin (n + 2) → E) → ZMod 2) :
    (Fin (n + 1) → E) → ZMod 2 :=
  fun σ => w (Fin.cons x₀ σ)

/-- The homogeneous bar 2-cochain associated to an inhomogeneous 2-cochain `w : G → G → ZMod 2`
(such as the `w₂` cocycle obtained from a set-theoretic section `s : SO → Spin`). -/
def barW2 {G : Type} [Group G] (w : G → G → ZMod 2) : (Fin 3 → G) → ZMod 2 :=
  fun σ => w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2)

/-- Conversion from additive `ZMod 2` cochain values to multiplicative signs in `{±1} ⊂ ℤ`. -/
def signOf (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

/--
Canonical trivialization of Stiefel-Whitney classes on the frame bundle (MO 160772):

1. **Mod-2 simplicial/Čech cochain complex**: The coboundary satisfies `δ² = 0` in all degrees and
   commutes with pullback `π*`.
2. **Universal canonical trivialization**: On a contractible total space with basepoint `x₀`
   (such as `EO` over `BO`), every closed `(n + 1)`-cocycle `w` is canonically trivialized by
   `F = canonTriv x₀ w`, satisfying `δ F = w`.
3. **Explicit `w₂` from a set-theoretic section `s : G → G'`**: Given a central `ZMod 2`-extension
   `ι : ZMod 2 → G'` and a section `s : G → G'` with factor set `s g * s h = ι (w g h) * s (g * h)`,
   the homogeneous bar cochain `barW2 w` is a 2-cocycle (`δ (barW2 w) = 0`), and shifting `s` by a
   1-cochain `η` (`s' g = ι (η g) * s g`) yields a group homomorphism iff `δ η = w`.
4. **Translation between `w_{n+1}`-structures and fiber-nontrivial cocycles on the frame bundle**:
   Given `π : P → X`, a canonical trivialization `F` with `δ F = π* w`, and a `w`-structure `η`
   with `δ η = w`, the difference `α = π* η - F` is an ordinary `n`-cocycle on `P` (`δ α = 0`),
   restricts to `F` on every fiber simplex (for normalized `η`), and varies by `π* (η - η₂)` for
   a cocycle `η - η₂` when comparing two `w`-structures `η, η₂`.
5. **Homotopy/gauge invariance and framing-twist sign flip**: Shifting `η` by a coboundary `δ β`
   preserves `δ (η + δ β) = w` and shifts `α` by `δ (π* β)`, while `signOf` is a homomorphism
   `(ZMod 2, +) → ({±1}, *)` flipping sign under a unit fiber twist (`a ↦ a + 1`).
-/
theorem main :
    (∀ (X : Type) (k : ℕ) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (coboundary c) = 0) ∧
    (∀ (P X : Type) (k : ℕ) (π : P → X) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (pullback π c) = pullback π (coboundary c)) ∧
    (∀ (E : Type) (n : ℕ) (x₀ : E) (w : (Fin (n + 2) → E) → ZMod 2),
      coboundary w = 0 → coboundary (canonTriv x₀ w) = w) ∧
    (∀ (G G' : Type) [Group G] [Group G']
      (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2),
      ι 0 = 1 →
      (∀ a b, ι (a + b) = ι a * ι b) →
      (∀ a g, ι a * g = g * ι a) →
      Function.Injective ι →
      (∀ g h, s g * s h = ι (w g h) * s (g * h)) →
      coboundary (barW2 w) = 0 ∧
      (∀ η : G → ZMod 2,
        (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
        (∀ g h, η g + η h + η (g * h) = w g h))) ∧
    (∀ (P X : Type) (n : ℕ) (π : P → X)
      (w : (Fin (n + 2) → X) → ZMod 2)
      (F : (Fin (n + 1) → P) → ZMod 2)
      (η : (Fin (n + 1) → X) → ZMod 2),
      coboundary F = pullback π w →
      coboundary η = w →
      coboundary (pullback π η - F) = 0 ∧
      ((∀ x : X, η (fun _ => x) = 0) →
        ∀ (σ : Fin (n + 1) → P), (∃ x : X, ∀ i, π (σ i) = x) →
          (pullback π η - F) σ = F σ ∧
          signOf ((pullback π η - F) σ) = signOf (F σ)) ∧
      (∀ η₂ : (Fin (n + 1) → X) → ZMod 2, coboundary η₂ = w →
        coboundary (η - η₂) = 0 ∧
        (pullback π η - F) - (pullback π η₂ - F) = pullback π (η - η₂))) ∧
    (∀ (P X : Type) (k : ℕ) (π : P → X)
      (w : (Fin (k + 3) → X) → ZMod 2)
      (F : (Fin (k + 2) → P) → ZMod 2)
      (η : (Fin (k + 2) → X) → ZMod 2)
      (β : (Fin (k + 1) → X) → ZMod 2),
      coboundary F = pullback π w →
      coboundary η = w →
      coboundary (η + coboundary β) = w ∧
      pullback π (η + coboundary β) - F =
        (pullback π η - F) + coboundary (pullback π β)) ∧
    ((∀ a b : ZMod 2, signOf (a + b) = signOf a * signOf b) ∧
      (∀ a : ZMod 2, signOf (a + 1) = -signOf a)) := by
  sorry

end OMA.S_mo_160772
