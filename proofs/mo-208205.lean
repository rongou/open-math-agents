import OMAStatements.S_mo_208205
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.P_mo_208205

private def permAct (G : Type) [Group G] (r : ℕ) : DistribMulAction G ((G × Fin r) → ℤ) where
  smul g f p := f (g⁻¹ * p.1, p.2)
  one_smul f := by funext p; change f (1⁻¹ * p.1, p.2) = f p; simp
  mul_smul g₁ g₂ f := by
    funext p
    change f ((g₁ * g₂)⁻¹ * p.1, p.2) = f (g₂⁻¹ * (g₁⁻¹ * p.1), p.2)
    simp [mul_assoc]
  smul_zero g := by funext p; rfl
  smul_add g f₁ f₂ := by funext p; rfl

end OMA.P_mo_208205

theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  classical
  intro G L _ _ _ _ r b
  let _ : DistribMulAction G ((G × Fin r) → ℤ) := OMA.P_mo_208205.permAct G r
  let e : Module.Basis (G × Fin r) ℤ ((G × Fin r) → ℤ) := Pi.basisFun ℤ (G × Fin r)
  let φ : ((G × Fin r) → ℤ) →ₗ[ℤ] L :=
    { toFun := fun f => ∑ p : G × Fin r, f p • (p.1 • b p.2)
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ⟨(G × Fin r) → ℤ, inferInstance, inferInstance, e, φ, ?_, ?_, ?_⟩
  · intro g p
    funext q
    change e p (g⁻¹ * q.1, q.2) = e (g * p.1, p.2) q
    simp only [e, Pi.basisFun_apply]
    by_cases h : (g⁻¹ * q.1, q.2) = p
    · have hq : q = (g * p.1, p.2) := by
        rcases p with ⟨p1, p2⟩
        rcases q with ⟨q1, q2⟩
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨by rw [← h.1, mul_inv_cancel_left], h.2⟩
      rw [h, hq, Pi.single_eq_same, Pi.single_eq_same]
    · have hq : q ≠ (g * p.1, p.2) := by
        intro heq
        apply h
        rw [heq]
        simp
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hq]
  · intro g f
    change (∑ p : G × Fin r, f (g⁻¹ * p.1, p.2) • (p.1 • b p.2)) =
      g • ∑ p : G × Fin r, f p • (p.1 • b p.2)
    rw [Finset.smul_sum]
    let eqv : (G × Fin r) ≃ (G × Fin r) :=
      { toFun := fun p => (g⁻¹ * p.1, p.2)
        invFun := fun p => (g * p.1, p.2)
        left_inv := fun p => by cases p; simp
        right_inv := fun p => by cases p; simp }
    refine Fintype.sum_equiv eqv _ _ fun p => ?_
    dsimp [eqv]
    have hact : g • (f (g⁻¹ * p.1, p.2) • ((g⁻¹ * p.1) • b p.2)) =
        f (g⁻¹ * p.1, p.2) • (g • ((g⁻¹ * p.1) • b p.2)) :=
      map_zsmul (DistribMulAction.toAddMonoidHom L g) (f (g⁻¹ * p.1, p.2)) _
    rw [hact, ← mul_smul, mul_inv_cancel_left]
  · intro x
    let f : (G × Fin r) → ℤ := fun p => if p.1 = 1 then b.repr x p.2 else 0
    refine ⟨f, ?_⟩
    change ∑ p : G × Fin r, (if p.1 = 1 then b.repr x p.2 else 0) • (p.1 • b p.2) = x
    rw [Fintype.sum_prod_type]
    have hsum : ∑ g : G, ∑ i : Fin r, (if g = 1 then b.repr x i else 0) • (g • b i) =
        ∑ i : Fin r, b.repr x i • b i := by
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg
        simp [hg]
      · intro h1
        exact (h1 (Finset.mem_univ 1)).elim
    rw [hsum]
    exact b.sum_repr x
