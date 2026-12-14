import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_398023

/--
MathOverflow 398023: Edge morphisms on the Grothendieck spectral sequence when one
of the functors is exact.

For a convergent first-quadrant cohomological spectral sequence `(E_r^{p,q}, d_r)`
over a ring `R` with limit filtration `H^n = F^0 H^n ≥ F^1 H^n ≥ ... ≥ F^{n+1} H^n = 0`
and associated graded pieces `F^p H^n / F^{p+1} H^n ≃ₗ[R] E_∞^{p, n - p}`:
1. (`F` exact: single column `p = 0`, i.e. `E_2^{p,q} = 0` for `p > 0`) Every
   differential `d_r` (`r ≥ 2`) vanishes, `F^1 H^n = ⊥`, and the right edge
   morphism `H^n → F^0 H^n / F^1 H^n ≃ₗ[R] E_∞^{0, n}` is bijective (giving
   `H^n ≃ₗ[R] E_∞^{0, n}`, matching `R^n(F ∘ G) ≅ F ∘ R^n G`).
2. (`G` exact: single row `q = 0`, i.e. `E_2^{p,q} = 0` for `q > 0`) Every
   differential `d_r` (`r ≥ 2`) vanishes, `F^n H^n = ⊤`, and the left edge
   morphism `E_∞^{n, 0} ≃ₗ[R] F^n H^n / F^{n+1} H^n ≃ₗ[R] F^n H^n ↪ H^n` is
   bijective (giving `E_∞^{n, 0} ≃ₗ[R] H^n`, so any one-sided inverse
   `H^n →ₗ[R] E_∞^{n, 0}` is its two-sided inverse).

Credit: @yhay81
-/
theorem main :
    ∀ (R : Type*) [Ring R]
      (E : ℕ → ℕ → ℕ → Type*)
      [∀ r p q, AddCommGroup (E r p q)]
      [∀ r p q, Module R (E r p q)]
      (E_inf : ℕ → ℕ → Type*)
      [∀ p q, AddCommGroup (E_inf p q)]
      [∀ p q, Module R (E_inf p q)]
      (d : ∀ r p q, r ≤ q + 1 → E r p q →ₗ[R] E r (p + r) (q + 1 - r))
      (_hsub : ∀ r p q, Subsingleton (E r p q) → Subsingleton (E (r + 1) p q))
      (_hinf_sub : ∀ p q, Subsingleton (E 2 p q) → Subsingleton (E_inf p q))
      (H : ℕ → Type*)
      [∀ n, AddCommGroup (H n)]
      [∀ n, Module R (H n)]
      (F : ∀ n, ℕ → Submodule R (H n))
      (_hF_top : ∀ n, F n 0 = ⊤)
      (_hF_bot : ∀ n, F n (n + 1) = ⊥)
      (_hF_anti : ∀ n p, F n (p + 1) ≤ F n p)
      (gr : ∀ n p q, p + q = n →
        (F n p ⧸ (F n (p + 1)).comap (F n p).subtype) ≃ₗ[R] E_inf p q),
      ((∀ p q, 0 < p → Subsingleton (E 2 p q)) →
        (∀ r, 2 ≤ r → ∀ p q (h : r ≤ q + 1), d r p q h = 0) ∧
        ∀ n : ℕ,
          F n 1 = ⊥ ∧
          let eRight : H n →ₗ[R] E_inf 0 n :=
            (gr n 0 n (Nat.zero_add n)).toLinearMap.comp
              (((F n 1).comap (F n 0).subtype).mkQ.comp
                ({ toFun := fun x => ⟨x, (_hF_top n).symm ▸ Submodule.mem_top⟩
                   map_add' := fun _ _ => rfl
                   map_smul' := fun _ _ => rfl } : H n →ₗ[R] F n 0))
          Function.Bijective eRight) ∧
      ((∀ p q, 0 < q → Subsingleton (E 2 p q)) →
        (∀ r, 2 ≤ r → ∀ p q (h : r ≤ q + 1), d r p q h = 0) ∧
        ∀ n : ℕ,
          F n n = ⊤ ∧
          (∀ (eLeft : E_inf n 0 →ₗ[R] H n),
            (∀ x : F n n,
              eLeft (gr n n 0 (Nat.add_zero n) (Submodule.Quotient.mk x)) = x.1) →
            Function.Bijective eLeft ∧
            ∀ ψ : H n →ₗ[R] E_inf n 0,
              ψ.comp eLeft = LinearMap.id → eLeft.comp ψ = LinearMap.id)) := by
  sorry

end OMA.S_mo_398023
