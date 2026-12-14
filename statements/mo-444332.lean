import Mathlib.Algebra.Module.Equiv.Basic

namespace OMA.S_mo_444332

/--
MathOverflow 444332: When does Leray spectral sequence degenerate?

For a cohomological spectral sequence `(E_r^{p,q}, d_r)` over an arbitrary field `k`
(of any characteristic, modeling the Leray spectral sequence
`E_2^{p,q} = H^p(Y, R^q f_* F) ⇒ H^{p+q}(X, F)` with differentials
`d_r : E_r^{p,q} →ₗ[k] E_r^{p+r, q-r+1}` and `E_{r+1}` the cohomology of `d_r`):
1. (Single-row degeneration, covering affine/finite `f` where `q₀ = 0` and unique
   nonzero `R^{q₀} f_* F`): If `E_2^{p,q}` is zero (`Subsingleton`) for all `q ≠ q₀`,
   then every differential `d_r` (`r ≥ 2`) vanishes identically and
   `E_r^{p,q} ≃ₗ[k] E_2^{p,q}` for all `r ≥ 2`.
2. (Two-consecutive-columns degeneration, covering single-column `p = p₀` and
   `dim Y ≤ 1` where `p ∈ {0, 1}`): If `E_2^{p,q}` is zero for all `p ∉ {p₀, p₀ + 1}`,
   then every differential `d_r` (`r ≥ 2`) vanishes identically and
   `E_r^{p,q} ≃ₗ[k] E_2^{p,q}` for all `r ≥ 2`.
3. (Non-degeneration in general): Over every field `k`, there exists a first-quadrant
   cohomological spectral sequence supported in `0 ≤ p ≤ 2, 0 ≤ q ≤ 1` whose
   differential `d_2 : E_2^{0,1} →ₗ[k] E_2^{2,0}` is nonzero (so `E_2` does not
   always degenerate).

Credit: @yhay81
-/
theorem main :
    (∀ (k : Type*) [Field k]
      (E : ℕ → ℤ → ℤ → Type*)
      [∀ r p q, AddCommGroup (E r p q)]
      [∀ r p q, Module k (E r p q)]
      (d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1))
      (_hsub : ∀ r p q, Subsingleton (E r p q) → Subsingleton (E (r + 1) p q))
      (_hiso : ∀ r p q,
        d r p q = 0 →
        (∀ x : E r (p - r) (q + r - 1),
          (d r (p - r) (q + r - 1) x) = 0) →
        Nonempty (E (r + 1) p q ≃ₗ[k] E r p q)),
      ((∃ q₀ : ℤ, ∀ p q : ℤ, q ≠ q₀ → Subsingleton (E 2 p q)) →
        (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0) ∧
        (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Nonempty (E r p q ≃ₗ[k] E 2 p q))) ∧
      ((∃ p₀ : ℤ, ∀ p q : ℤ, p ≠ p₀ → p ≠ p₀ + 1 → Subsingleton (E 2 p q)) →
        (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, d r p q = 0) ∧
        (∀ r : ℕ, 2 ≤ r → ∀ p q : ℤ, Nonempty (E r p q ≃ₗ[k] E 2 p q)))) ∧
    (∀ (k : Type) [Field k],
      ∃ (E : ℕ → ℤ → ℤ → Type)
        (_ : ∀ r p q, AddCommGroup (E r p q))
        (_ : ∀ r p q, Module k (E r p q))
        (d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1)),
        (∀ r p q, (p < 0 ∨ 2 < p ∨ q < 0 ∨ 1 < q) → Subsingleton (E r p q)) ∧
        d 2 0 1 ≠ 0) := by
  sorry

end OMA.S_mo_444332
