import Mathlib

namespace OMA.S_mo_30067

/-- The Čech differential `C^0(O(d)) → C^1(O(d))` for the line bundle `O(d)` on `ℙ¹`
with respect to the standard affine cover, where `C^0` is pairs of Laurent polynomials
supported on `[0, ∞)` and `(-∞, d]` respectively, and `d(f, g) = f - g`. -/
noncomputable def cechDiffP1 (k : Type) [Field k] (d : ℤ) :
    (Finsupp.supported k k { i : ℤ | 0 ≤ i } ×
     Finsupp.supported k k { i : ℤ | i ≤ d }) →ₗ[k] (ℤ →₀ k) where
  toFun fg := fg.1.1 - fg.2.1
  map_add' fg₁ fg₂ := by
    change (fg₁.1.1 + fg₂.1.1) - (fg₁.2.1 + fg₂.2.1) = (fg₁.1.1 - fg₁.2.1) + (fg₂.1.1 - fg₂.2.1)
    abel
  map_smul' c fg := by
    change c • fg.1.1 - c • fg.2.1 = c • (fg.1.1 - fg.2.1)
    rw [smul_sub]

/-- On `X = ℙ¹ × ℙ¹`, `RHom_X(O(a, b), O(x, y)) ≃ RΓ(ℙ¹, O(x - a)) ⊗ RΓ(ℙ¹, O(y - b))`.
This theorem gives the exact dimensions of `Ext^0`, `Ext^1`, `Ext^2` via the Künneth
decomposition of Čech cohomology and the Euler characteristic `(x - a + 1)(y - b + 1)`. -/
theorem main :
    ∀ (k : Type) [Field k] (a b x y : ℤ),
      let H0m := LinearMap.ker (cechDiffP1 k (x - a))
      let H1m := (ℤ →₀ k) ⧸ LinearMap.range (cechDiffP1 k (x - a))
      let H0n := LinearMap.ker (cechDiffP1 k (y - b))
      let H1n := (ℤ →₀ k) ⧸ LinearMap.range (cechDiffP1 k (y - b))
      Module.finrank k (TensorProduct k H0m H0n) = (x - a + 1).toNat * (y - b + 1).toNat ∧
      Module.finrank k (TensorProduct k H0m H1n × TensorProduct k H1m H0n) =
        (x - a + 1).toNat * (-(y - b) - 1).toNat + (-(x - a) - 1).toNat * (y - b + 1).toNat ∧
      Module.finrank k (TensorProduct k H1m H1n) = (-(x - a) - 1).toNat * (-(y - b) - 1).toNat ∧
      ((Module.finrank k (TensorProduct k H0m H0n) : ℤ) -
        (Module.finrank k (TensorProduct k H0m H1n × TensorProduct k H1m H0n) : ℤ) +
        (Module.finrank k (TensorProduct k H1m H1n) : ℤ) = (x - a + 1) * (y - b + 1)) := by
  sorry

end OMA.S_mo_30067
