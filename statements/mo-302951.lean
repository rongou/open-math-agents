import Mathlib

/-!
# Harrow–Kolla–Schulman Spherical Maximal Inequality on the Hamming Cube

Problem: `mo-302951`
Reference: https://mathoverflow.net/questions/302951

Let `Q^n = {0, 1}^n` be the `n`-dimensional Hamming cube with Hamming distance
`d(x, y) = #{i : x_i ≠ y_i}`. For `0 ≤ k ≤ n`, let `S_k = {x ∈ Q^n : d(x, 0) = k}` be the
Hamming sphere of radius `k`, and for `f : Q^n → ℝ` define the spherical average
`A_k f(x) = (1 / |S_k|) ∑_{y ∈ S_k} f(x - y)` and the spherical maximal function
`M f(x) = sup_{0 ≤ k ≤ n} |A_k f(x)|`.

Harrow–Kolla–Schulman proved that `M` is bounded on `ℓ²(Q^n) → ℓ²(Q^n)` with a constant
independent of `n`.
-/

namespace OMA.S_mo_302951

/-- The Hamming sphere of radius `k` in `Q^n = (Fin n → ZMod 2)`. -/
def hammingSphere (n k : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun y => (Finset.univ.filter fun i => y i ≠ 0).card = k

/-- The spherical average `A_k f(x) = (1 / |S_k|) ∑_{y ∈ S_k} f(x - y)` on the Hamming cube. -/
noncomputable def sphericalAverage {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : ℝ :=
  ((hammingSphere n k).card : ℝ)⁻¹ * ∑ y ∈ hammingSphere n k, f (x - y)

/-- The spherical maximal function `M f(x) = sup_{0 ≤ k ≤ n} |A_k f(x)|`. -/
noncomputable def sphericalMaximal {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) : ℝ :=
  Finset.sup' (Finset.range (n + 1)) (by simp) fun k => |sphericalAverage k f x|

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ),
      ∑ x : Fin n → ZMod 2, (sphericalMaximal f x) ^ 2 ≤
        C * ∑ x : Fin n → ZMod 2, (f x) ^ 2 := by
  sorry

end OMA.S_mo_302951
