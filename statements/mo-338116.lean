import Mathlib.Init

/-!
# Mahler's root-separation inequality and sharper bounds (`mo-338116`)

For any degree-`n` polynomial `p(x) = a₀ ∏_{i=1}^n (x - α_i) ∈ ℚ[x]` (`n ≥ 2`) with discriminant
`D(p) = a₀^{2(n-1)} ∏_{i < j} (α_i - α_j)²` and Mahler measure
`M(p) = |a₀| ∏_{i=1}^n max(1, |α_i|)`, we establish:

1. **Leading-coefficient cancellation**: `D(a₀, α) · M(1, α)^{2(n-1)} = D(1, α) · M(a₀, α)^{2(n-1)}`
   for all `n`, `a₀ ∈ ℚ`, and `α : Fin n → ℚ` (showing `a₀` cancels from `D(p) / M(p)^{2(n-1)}`).
2. **General `n`-root separation inequality**: For all `n ≥ 2`, `a₀ ∈ ℚ`, `α : Fin n → ℚ`, and
   all `k < l : Fin n`,
   `D(a₀, α) · max(1, |α_k|)² · max(1, |α_l|)² ≤ 4^(n*(n-1)/2 - 1) · (α_k - α_l)² · M(a₀, α)^{2(n-1)}`,
   and hence `D(a₀, α) ≤ 4^(n*(n-1)/2 - 1) · (α_k - α_l)² · M(a₀, α)^{2(n-1)}`.
3. **Strict improvements over Mahler's 1964 constant `3⁻¹ n^{n+2}` in degrees 2 and 3**:
   - For `n = 2`: `D(a₀, α) ≤ (α₀ - α₁)² · M(a₀, α)²` (beating Mahler's squared factor `16/3`),
     and `3 * D(a₀, α) ≤ 2^4 * (α₀ - α₁)² * M(a₀, α)²`.
   - For `n = 3`: `D(a₀, α) ≤ 16 · (α_k - α_l)² · M(a₀, α)⁴` for all `k < l` (beating Mahler's
     squared factor `3⁵ / 3 = 81` by over `5×`), and `3 * D(a₀, α) ≤ 3^5 * (α_k - α_l)² * M(a₀, α)⁴`.
4. **Sharpness family**: For every positive integer `m ≥ 1`, the integral quadratic
   `p_m(x) = m(m+1)(x - 1/m)(x - 1/(m+1))` has `D(p_m) = 1`, `M(p_m) = m(m+1)`, and
   `|α₀ - α₁| = 1 / (m(m+1)) = 1 / M(p_m)`, showing the exponent `-(n-1)` and constant `1` in
   degree 2 are best possible.
-/

namespace OMA.S_mo_338116

/-- Finite product `∏_{i=0}^{n-1} f i` in `ℚ`. -/
def finProd : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

/-- Absolute value `|x|` on `ℚ`. -/
def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

/-- Clamped magnitude `max(1, |x|)` on `ℚ`. -/
def maxOneAbs (x : Rat) : Rat :=
  if 1 ≤ ratAbs x then ratAbs x else 1

/-- Mahler measure `M(p) = |a₀| ∏_{i=0}^{n-1} max(1, |α_i|)`. -/
def mahlerMeasure (n : Nat) (a0 : Rat) (α : Fin n → Rat) : Rat :=
  ratAbs a0 * finProd n (fun i => maxOneAbs (α i))

/-- Squared Vandermonde product `∏_{0 ≤ i < j < n} (α_i - α_j)²`. -/
def pairProdSq : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 1
  | n + 1, α =>
    pairProdSq n (fun i => α i.castSucc) *
      finProd n (fun i => (α i.castSucc - α ⟨n, Nat.lt_succ_self n⟩) *
                          (α i.castSucc - α ⟨n, Nat.lt_succ_self n⟩))

/-- Polynomial discriminant `D(p) = a₀^{2(n-1)} ∏_{0 ≤ i < j < n} (α_i - α_j)²`. -/
def polyDisc (n : Nat) (a0 : Rat) (α : Fin n → Rat) : Rat :=
  a0 ^ (2 * (n - 1)) * pairProdSq n α

/-- Main theorem on leading-coefficient cancellation, general `n`-root separation,
strictly sharper degree 2 and 3 bounds than Mahler (1964), and an explicit sharpness family. -/
theorem main :
    (∀ (n : Nat) (a0 : Rat) (α : Fin n → Rat),
      polyDisc n a0 α * (mahlerMeasure n 1 α) ^ (2 * (n - 1)) =
        polyDisc n 1 α * (mahlerMeasure n a0 α) ^ (2 * (n - 1))) ∧
    (∀ (n : Nat), 2 ≤ n → ∀ (a0 : Rat) (α : Fin n → Rat) (k l : Fin n), k.val < l.val →
      polyDisc n a0 α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) ∧
      polyDisc n a0 α ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1))) ∧
    (∀ (a0 : Rat) (α : Fin 2 → Rat),
      polyDisc 2 a0 α ≤ ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2 ∧
      3 * polyDisc 2 a0 α ≤ (2 : Rat) ^ 4 * ((α 0 - α 1) * (α 0 - α 1)) * (mahlerMeasure 2 a0 α) ^ 2) ∧
    (∀ (a0 : Rat) (α : Fin 3 → Rat) (k l : Fin 3), k.val < l.val →
      polyDisc 3 a0 α ≤ 16 * ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4 ∧
      3 * polyDisc 3 a0 α ≤ (3 : Rat) ^ 5 * ((α k - α l) * (α k - α l)) * (mahlerMeasure 3 a0 α) ^ 4) ∧
    (∀ m : Nat, 1 ≤ m →
      let a0 : Rat := (m : Rat) * ((m : Rat) + 1)
      let α : Fin 2 → Rat := fun i => if i.val = 0 then (1 : Rat) / (m : Rat) else (1 : Rat) / ((m : Rat) + 1)
      polyDisc 2 a0 α = 1 ∧
      mahlerMeasure 2 a0 α = a0 ∧
      ratAbs (α 0 - α 1) = 1 / mahlerMeasure 2 a0 α) := by
  sorry

end OMA.S_mo_338116
