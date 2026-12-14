import Mathlib

namespace OMA.S_mo_464690

/-- The congruence subgroup `Γ₀(I)` of `SL₂(A)` consisting of matrices whose
bottom-left entry lies in the ideal `I`. -/
def gamma0 {A : Type*} [CommRing A] (I : Ideal A) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) where
  carrier := {g | g.1 1 0 ∈ I}
  mul_mem' := by
    intro a b ha hb
    change (a.1 * b.1) 1 0 ∈ I
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb)
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) A) 1 0 ∈ I
    simp
  inv_mem' := by
    intro a ha
    change (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) A).1 1 0 ∈ I
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    exact I.neg_mem ha

/-- Degree of the degeneracy map `X₀(P * N) → X₀(N)` for Drinfeld modular curves:
for a prime `p`, a nonzero prime ideal `P` of `𝔽_p[t]`, and an ideal `N` coprime
to `P`, the index `[Γ₀(N) : Γ₀(P * N)]` equals `|𝔽_p[t] / P| + 1`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (P N : Ideal (Polynomial (ZMod p))),
      P.IsPrime → P ≠ ⊥ → P ⊔ N = ⊤ →
      (gamma0 (P * N)).relIndex (gamma0 N) =
        Nat.card (Polynomial (ZMod p) ⧸ P) + 1 := by
  sorry

end OMA.S_mo_464690
