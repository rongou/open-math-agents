import Mathlib
/-! # Rescaling an elliptic system
https://mathoverflow.net/questions/409099
-/
namespace OMA.S_mo_409099
open Filter Topology
abbrev Space (N : ℕ) := Fin N → ℝ
/-- Sum of second derivatives on the coordinate lines. -/
noncomputable def lap {N : ℕ} (f : Space N → ℝ) (x : Space N) : ℝ :=
  ∑ i : Fin N, deriv (deriv (fun t : ℝ => f (x + t • Pi.single i 1))) 0

def zoom {N : ℕ} (z : Space N) (r : ℝ) (x : Space N) := z + r • x
noncomputable def scaled {N : ℕ} (f : Space N → ℝ) (z : Space N) (r A : ℝ) (x : Space N) := f (zoom z r x) / A
noncomputable def coeff (r A B C p q : ℝ) := r^2 * A^p * B^q / C

theorem main :
  (∀ (N : ℕ) (Ω : Set (Space N)) (u v : Space N → ℝ) (p q s t : ℝ),
     (∀ y ∈ Ω, 0 < u y ∧ 0 < v y ∧ -lap u y = u y ^ p * v y ^ q ∧ -lap v y = u y ^ s * v y ^ t) →
     ∀ (z : Space N) (r A B : ℝ), 0 < r → 0 < A → 0 < B →
     let U := scaled u z r A
     let V := scaled v z r B
     ∀ x, zoom z r x ∈ Ω →
       -lap U x = coeff r A B A p q * U x ^ p * V x ^ q ∧
       -lap V x = coeff r A B B s t * U x ^ s * V x ^ t) ∧
  (∀ (p q s t : ℝ), s+t < p+q → ∀ (T : ℕ → ℝ), (∀ m, 0 < T m) → Tendsto T atTop atTop →
    let r := fun m => T m ^ (-(p+q-1)/2)
    (∀ m, coeff (r m) (T m) (T m) (T m) p q = 1 ∧
          coeff (r m) (T m) (T m) (T m) s t = T m ^ (s+t-(p+q))) ∧
    Tendsto (fun m => coeff (r m) (T m) (T m) (T m) s t) atTop (𝓝 0)) ∧
  -- A nontrivial normalized nonnegative entire profile for the degenerate limit:
  -- a nonexistence theorem for positive solutions of the original system cannot rule this out.
  (∀ (N : ℕ) (p q : ℝ), 1 < p → ∃ U V : Space N → ℝ, U 0 + V 0 = 1 ∧
    ∀ x, 0 ≤ U x ∧ 0 ≤ V x ∧ U x + V x ≤ 1 ∧ -lap U x = U x ^ p * V x ^ q ∧ -lap V x = 0) ∧
  -- Alternative, system-preserving weights. With positive weights use the maximum
  -- of u^(1/a)+v^(1/b) as M; its normalized value is one at a maximizer.
  (∀ (p q s t : ℝ), let D := (p-1)*(t-1)-q*s
    D ≠ 0 → let a := 2*(t-1-q)/D; let b := 2*(p-1-s)/D
    ∀ M : ℝ, 0 < M →
    (coeff M⁻¹ (M^a) (M^b) (M^a) p q = 1 ∧ coeff M⁻¹ (M^a) (M^b) (M^b) s t = 1) ∧
    (0 < a → 0 < b → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (u/M^a)^(1/a) + (v/M^b)^(1/b) = (u^(1/a)+v^(1/b))/M)) := by sorry
end OMA.S_mo_409099
