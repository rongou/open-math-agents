import Mathlib

namespace OMA.S_mo_300492

/-- For any algebraically closed field `k` of prime characteristic `p ≡ 3 [MOD 4]`,
    the Fermat quartic surface `x^4 + y^4 + z^4 + t^4 = 0` admits an explicit
    non-constant rational parameterization (via the Hermitian surface of degree `p + 1`)
    by two affine parameters `(d, f)`. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    p % 4 = 3 →
    ∃ (a c e : k),
      a ^ (p + 1) + c ^ (p + 1) + e ^ (p + 1) + 1 = 0 ∧
      c ^ (p ^ 2) ≠ c ∧
      ∀ (d f : k),
        let b : k := -(c ^ p * d + e ^ p * f)
        let denom : k := b ^ (p + 1) + d ^ (p + 1) + f ^ (p + 1)
        denom ≠ 0 →
        let u : k := -(a * b ^ p + c * d ^ p + e * f ^ p) / denom
        let m : ℕ := (p + 1) / 4
        ((a + b * u) ^ m) ^ 4 + ((c + d * u) ^ m) ^ 4 + ((e + f * u) ^ m) ^ 4 + (1 : k) ^ 4 = 0 := by
  sorry

end OMA.S_mo_300492
