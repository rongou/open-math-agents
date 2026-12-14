import Mathlib

namespace OMA.S_mo_285162

/-- In the Morel–Voevodsky pushout diagram of affine schemes over a field `k`:
`Spec k[u, x, y] ← Spec k[t, t⁻¹] → Spec k[v, x, y]`
induced by the open embeddings `j_0, j_∞ : ℙ¹ \ {0, ∞} → ℙ¹ \ {ε}` and the closed embedding
`i : ℙ¹ \ {0, ∞} → 𝔸²` (`x ↦ t, y ↦ t⁻¹`), both coordinate ring homomorphisms
`f₀, f_∞ : k[w, x, y] → k[t, t⁻¹]` are surjective, and the fiber product subring
`R = {(p, q) | f₀ p = f_∞ q}` satisfies the universal property of the pullback in
commutative rings (pushout in affine schemes). -/
theorem main :
    ∀ (k : Type) [Field k],
      ∃ (f₀ f_inf : MvPolynomial (Fin 3) k →+* LaurentPolynomial k),
        f₀ (MvPolynomial.X 0) = LaurentPolynomial.T (-1) ∧
        f₀ (MvPolynomial.X 1) = LaurentPolynomial.T 1 ∧
        f₀ (MvPolynomial.X 2) = LaurentPolynomial.T (-1) ∧
        f_inf (MvPolynomial.X 0) = LaurentPolynomial.T 1 ∧
        f_inf (MvPolynomial.X 1) = LaurentPolynomial.T 1 ∧
        f_inf (MvPolynomial.X 2) = LaurentPolynomial.T (-1) ∧
        Function.Surjective f₀ ∧
        Function.Surjective f_inf ∧
        ∀ (S : Type) [CommRing S]
          (φ₀ φ_inf : S →+* MvPolynomial (Fin 3) k),
          f₀.comp φ₀ = f_inf.comp φ_inf →
          ∃! ψ : S →+*
            RingHom.eqLocus
              (f₀.comp (RingHom.fst (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)))
              (f_inf.comp (RingHom.snd (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k))),
            (∀ s, (ψ s).1.1 = φ₀ s) ∧ (∀ s, (ψ s).1.2 = φ_inf s) := by
  sorry

end OMA.S_mo_285162
