import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral mollifier growth bounds on Sobolev spaces on closed manifolds

Source: https://mathoverflow.net/questions/263479
Credit: @yhay81

On a closed `d`-dimensional Riemannian manifold `M`, the Sobolev norm `‖φ‖_{H^s(M)}^2` is
defined spectrally via powers of `1 + Δ` as `∑_k (1 + λ_k)^s |c_k|^2`, where `λ_k ≥ 0` are
the eigenvalues of `Δ`. For the spectral cutoff mollifier `J_n` projecting onto modes with
`λ_k ≤ n^2` (`n ≥ 1`), and for `s < 0`, `p ≥ 2`, `t = d * (1/2 - 1/p) ≥ 0 > s`:

1. **Exact Bernstein / spectral multiplier inequality:** for all `s ≤ t`, `Λ ≥ 0`, finite mode
   set `S`, and coefficients `c : ℕ → ℝ`,
   `∑_{k ∈ S, λ_k ≤ Λ} (1 + λ_k)^t c_k^2 ≤ (1 + Λ)^(t - s) * ∑_{k ∈ S} (1 + λ_k)^s c_k^2`,
   with equality achieved by a single eigenmode at `λ_{k₀} = Λ`.
2. **Resulting `L^p` growth exponent:** setting `Λ = n^2` (`n ≥ 1`) and `t = d * (1/2 - 1/p)`,
   the amplification factor satisfies
   `((1 + n^2) ^ (t - s)) ^ (1/2 : ℝ) ≤ 2 ^ ((t - s) / 2) * n ^ (d * (1/2 - 1/p) - s)`,
   so combining with the sharp Sobolev embedding `H^t(M) ↪ L^p(M)` yields the sharp growth
   rate `O(n ^ (d * (1/2 - 1/p) - s))`.
-/

namespace OMA.S_mo_263479

/-- Spectral mollifier Sobolev norm growth bound (sharp at `λ_{k₀} = Λ`) and the resulting
`n ^ (d * (1/2 - 1/p) - s)` growth rate for `s < 0`, `p ≥ 2`, `d ≥ 0`, `n ≥ 1`. -/
theorem main :
    (∀ (lam c : ℕ → ℝ) (S : Finset ℕ) (s t Λ : ℝ),
      (∀ k, 0 ≤ lam k) →
      s ≤ t →
      0 ≤ Λ →
      (∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * (c k) ^ 2 ≤
        (1 + Λ) ^ (t - s) * ∑ k ∈ S, (1 + lam k) ^ s * (c k) ^ 2) ∧
      (∀ k₀ ∈ S, lam k₀ = Λ →
        let e : ℕ → ℝ := fun k => if k = k₀ then 1 else 0
        ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * (e k) ^ 2 =
          (1 + Λ) ^ (t - s) * ∑ k ∈ S, (1 + lam k) ^ s * (e k) ^ 2)) ∧
    (∀ (d p s n : ℝ),
      0 ≤ d →
      2 ≤ p →
      s ≤ 0 →
      1 ≤ n →
      let t : ℝ := d * (1 / 2 - 1 / p)
      ((1 + n ^ 2) ^ (t - s)) ^ (1 / 2 : ℝ) ≤
        2 ^ ((t - s) / 2) * n ^ (d * (1 / 2 - 1 / p) - s)) := by
  sorry

end OMA.S_mo_263479
