import Mathlib.Topology.Instances.AddCircle.Real

namespace OMA.S_mo_65897

/-- Connected abelian Lie group `T^n × ℝ^k = (ℝ / ℤ)^n × ℝ^k`. -/
abbrev AbelianLieGroup (n k : ℕ) : Type :=
  (Fin n → AddCircle (1 : ℝ)) × (Fin k → ℝ)

/-- Abstract-group versus Lie/topological uniqueness for connected abelian Lie groups
`T^n × ℝ^k`:
1. Euclidean spaces `ℝ^m` and `ℝ^n` (`m, n ≥ 1`) are isomorphic as abstract additive groups.
2. Exact 2-torsion invariant: the 2-torsion subgroup `{x | x + x = 0}` of `T^n × ℝ^k` has
   cardinality `2^n` (so `T^n` has `2^n - 1` elements of order `2`, while `ℝ^m` is torsion-free).
3. Refutation of uniqueness of the Lie group structure on `T^n`: for every `n ≥ 1` and `k ≥ 1`,
   `T^n` and `T^n × ℝ^k` are isomorphic as abstract additive groups, yet not homeomorphic
   (hence not isomorphic as Lie groups).
4. Complete classification of abstract isomorphism classes of positive-dimensional connected
   abelian Lie groups: for all `n₁ + k₁ ≥ 1` and `n₂ + k₂ ≥ 1`,
   `T^{n₁} × ℝ^{k₁} ≃+ T^{n₂} × ℝ^{k₂}` if and only if `n₁ = n₂`. -/
theorem main :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nonempty ((Fin m → ℝ) ≃+ (Fin n → ℝ))) ∧
    (∀ n k : ℕ, Nat.card { x : AbelianLieGroup n k // x + x = 0 } = 2 ^ n) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      Nonempty ((Fin n → AddCircle (1 : ℝ)) ≃+ AbelianLieGroup n k) ∧
      IsEmpty ((Fin n → AddCircle (1 : ℝ)) ≃ₜ AbelianLieGroup n k)) ∧
    (∀ n₁ k₁ n₂ k₂ : ℕ, 1 ≤ n₁ + k₁ → 1 ≤ n₂ + k₂ →
      (Nonempty (AbelianLieGroup n₁ k₁ ≃+ AbelianLieGroup n₂ k₂) ↔ n₁ = n₂)) := by
  sorry

end OMA.S_mo_65897
