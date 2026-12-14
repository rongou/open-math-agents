import Mathlib

/-!
# A finite search for a false-Tate uniformizer

Source: https://mathoverflow.net/questions/230612
Credit: @romechenko

Take a basis of integral monomials in the two generators. The trace
discriminant bounds the denominators of integral coordinates. Search
that finite coefficient box and take an element whose norm to the base
has largest absolute value strictly below one and above zero. The
valuation of the norm is a positive multiple of the field valuation.
-/

namespace OMA.S_mo_230612

noncomputable def basisDiscr {p d : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (B : Module.Basis (Fin d) ℚ_[p] K) : ℚ_[p] :=
  Matrix.det (Matrix.of fun i j => Algebra.trace ℚ_[p] K (B i * B j))

noncomputable def sample {p d : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ_[p] K]
    (B : Module.Basis (Fin d) ℚ_[p] K) (D : ℕ)
    (c : Fin d → Fin (p ^ (D + 2))) : K :=
  (algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ D))⁻¹ *
    ∑ i : Fin d, (c i).val • B i

noncomputable def normValue {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ_[p] K] (x : K) : ℝ :=
  ‖Algebra.norm ℚ_[p] x‖

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
      ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
        (z a : K), IsPrimitiveRoot z (p ^ n) → a ^ (p ^ n) = (p : K) →
      IntermediateField.adjoin ℚ_[p] ({z, a} : Set K) = ⊤ →
      ∃ (d : ℕ) (B : Module.Basis (Fin d) ℚ_[p] K),
        (∀ i, ∃ e f : Fin (p ^ n), B i = z ^ e.val * a ^ f.val) ∧
        ∃ D : ℕ, ‖basisDiscr B‖ = ((p : ℝ) ^ D)⁻¹ ∧
          ∃ c : Fin d → Fin (p ^ (D + 2)),
            let u := sample B D c
            0 < normValue (p := p) u ∧ normValue (p := p) u < 1 ∧
              ∀ x : K, 0 < normValue (p := p) x → normValue (p := p) x < 1 →
                normValue (p := p) x ≤ normValue (p := p) u := by
  sorry

end OMA.S_mo_230612
