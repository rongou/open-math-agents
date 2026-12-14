import Mathlib.Algebra.Field.Defs

/-!
# The Representation-Theoretic Nature of an Operator Resolvent

Formalization of the algebraic, spectral, and representation-theoretic properties
of the operator resolvent `R(s, A) = (s I - A)⁻¹` in an associative algebra `𝒜`
over a field `F`:
1. First resolvent identity `R(s) - R(t) = (t - s) R(s) R(t)` and commutativity.
2. Second resolvent identity `R(s, A) - R(s, B) = R(s, A) (A - B) R(s, B)`.
3. Pseudoresolvent characterization: an invertible value at one `s₀` yields a
   unique generator `A = s₀ I - R(s₀)⁻¹` such that `R(s) = (s I - A)⁻¹` for all `s`.
4. Independence of kernel and image on `s` for any pseudoresolvent.
5. Spectral mapping (`A v = λ v ↔ R(s) v = (s - λ)⁻¹ v`) and representation
   equivariance (`π(g) A = A π(g) → π(g) R(s) = R(s) π(g)`).
6. Finite Neumann expansion remainder and unitarity of the Cayley transform.
-/

namespace OMA.S_mo_185823

/-- `isResolvent ι s A R` asserts that `R` is the two-sided inverse of `ι s - A`. -/
def isResolvent {F 𝒜 : Type} [Ring 𝒜] (ι : F → 𝒜) (s : F) (A R : 𝒜) : Prop :=
  (ι s - A) * R = 1 ∧ R * (ι s - A) = 1

/-- Partial Neumann series `∑_{k=0}^{n-1} s^{-(k+1)} A^k`. -/
def neumannSum {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (s : F) (A : 𝒜) : ℕ → 𝒜
  | 0 => 0
  | n + 1 => neumannSum ι s A n + ι (s⁻¹ ^ (n + 1)) * A ^ n

/-- Cayley transform `U = (A - i I) (A + i I)⁻¹ = (A - i I) * (-R(-i, A))`. -/
def cayleyTransform {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (i : F) (A Rm : 𝒜) : 𝒜 :=
  (A - ι i) * (-Rm)

theorem main :
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s t : F) (A Rs Rt : 𝒜),
        isResolvent ι s A Rs → isResolvent ι t A Rt →
        Rs - Rt = ι (t - s) * (Rs * Rt) ∧ Rs * Rt = Rt * Rs) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜)
      (s : F) (A B RsA RsB : 𝒜),
      isResolvent ι s A RsA → isResolvent ι s B RsB →
      RsA - RsB = RsA * (A - B) * RsB ∧ RsA - RsB = RsB * (A - B) * RsA) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (R : F → 𝒜) (s₀ : F) (B : 𝒜),
        (∀ s t, R s - R t = ι (t - s) * (R s * R t)) →
        (∀ s, R s₀ * R s = R s * R s₀) →
        R s₀ * B = 1 → B * R s₀ = 1 →
        ∀ s, isResolvent ι s (ι s₀ - B) (R s)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (R : F → 𝒜),
      (∀ c x, ι c * x = x * ι c) →
      (∀ s t, R s - R t = ι (t - s) * (R s * R t)) →
      (∀ s t, R s * R t = R t * R s) →
      (∀ s t : F, ∀ x : 𝒜, R s * x = 0 ↔ R t * x = 0) ∧
      (∀ s t : F, ∀ y : 𝒜, (∃ x : 𝒜, R s * x = y) ↔ (∃ x : 𝒜, R t * x = y))) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      ι 1 = 1 →
      (∀ a b, ι (a - b) = ι a - ι b) →
      (∀ a b, ι (a * b) = ι a * ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s lam mu : F) (A Rs v g : 𝒜),
        isResolvent ι s A Rs →
        (A * v = ι lam * v → s ≠ lam → Rs * v = ι (s - lam)⁻¹ * v) ∧
        (Rs * v = ι mu * v → mu ≠ 0 → A * v = ι (s - mu⁻¹) * v) ∧
        (g * A = A * g → (∀ c, g * ι c = ι c * g) → g * Rs = Rs * g)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜),
      ι 1 = 1 →
      (∀ a b, ι (a * b) = ι a * ι b) →
      (∀ c x, ι c * x = x * ι c) →
      ∀ (s : F) (A Rs : 𝒜) (n : ℕ),
        s ≠ 0 → isResolvent ι s A Rs →
        (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n ∧
        Rs = neumannSum ι s A n + ι (s⁻¹ ^ n) * (A ^ n * Rs)) ∧
    (∀ {F 𝒜 : Type} [Field F] [Ring 𝒜] (ι : F → 𝒜) (conj : F → F) (star : 𝒜 → 𝒜),
      (∀ a, ι (-a) = -ι a) →
      (∀ c x, ι c * x = x * ι c) →
      star 1 = 1 →
      (∀ x y, star (x * y) = star y * star x) →
      (∀ x y, star (x - y) = star x - star y) →
      (∀ x, star (-x) = -star x) →
      (∀ c, star (ι c) = ι (conj c)) →
      ∀ (i : F) (A Rm : 𝒜),
        conj i = -i → star A = A →
        isResolvent ι (-i) A Rm →
        cayleyTransform ι i A Rm * star (cayleyTransform ι i A Rm) = 1 ∧
        star (cayleyTransform ι i A Rm) * cayleyTransform ι i A Rm = 1) := by
  sorry

end OMA.S_mo_185823
