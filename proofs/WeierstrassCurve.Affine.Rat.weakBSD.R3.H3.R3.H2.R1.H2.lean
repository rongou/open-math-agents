import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R1.H2`

For any rational elliptic curve `E`, negative integer `d < 0`, and quadratic number field `K`
containing a square root `r` of `d`, we construct the nontrivial `ℚ`-algebra involution
`σ : K →ₐ[ℚ] K` sending `a + b * r ↦ a - b * r` on the `ℚ`-basis `{1, r}` of `K`, and apply the
quadratic base-change rank decomposition from the parent reduction to conclude
`rank ℤ (E.baseChange K)(K) = rank ℤ E(ℚ) + rank ℤ E^d(ℚ)`.
-/

private theorem exists_quad_conj {K : Type} [Field K] [NumberField K]
    (d : ℤ) (hd : d < 0) (hK : Module.finrank ℚ K = 2)
    (r : K) (hr : r ^ 2 = (d : K)) :
    ∃ σ : K →ₐ[ℚ] K, σ r = -r := by
  have hli : LinearIndependent ℚ ![(1 : K), r] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right one_ne_zero, rfl⟩
    · exfalso
      apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.qd_not_rat d hd r hr (-s / t)
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have ht' : algebraMap ℚ K t ≠ 0 := by
        rw [Ne, map_eq_zero]
        exact ht
      rw [map_div₀, map_neg]
      field_simp
      linear_combination -hst
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hK])
  have hB0 : B 0 = 1 := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hB1 : B 1 = r := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hlin : ∀ a b : ℚ, algebraMap ℚ K a + algebraMap ℚ K b * r = a • B 0 + b • B 1 := by
    intro a b
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
  have hrepr0 : ∀ a b : ℚ, B.repr (algebraMap ℚ K a + algebraMap ℚ K b * r) 0 = a := by
    intro a b
    rw [hlin, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
    simp
  have hrepr1 : ∀ a b : ℚ, B.repr (algebraMap ℚ K a + algebraMap ℚ K b * r) 1 = b := by
    intro a b
    rw [hlin, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
    simp
  let σFun : K → K := fun x =>
    algebraMap ℚ K (B.repr x 0) - algebraMap ℚ K (B.repr x 1) * r
  have hσFun : ∀ a b : ℚ,
      σFun (algebraMap ℚ K a + algebraMap ℚ K b * r) =
        algebraMap ℚ K a - algebraMap ℚ K b * r := by
    intro a b
    dsimp only [σFun]
    rw [hrepr0, hrepr1]
  have hdecomp : ∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * r :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.quad_decomp hK d hd r hr
  let σ : K →ₐ[ℚ] K := {
    toFun := σFun
    map_one' := by
      have h1 : (1 : K) = algebraMap ℚ K 1 + algebraMap ℚ K 0 * r := by simp
      rw [h1, hσFun]
      simp
    map_mul' := by
      intro x y
      obtain ⟨a₁, b₁, rfl⟩ := hdecomp x
      obtain ⟨a₂, b₂, rfl⟩ := hdecomp y
      have hxy : (algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * r) *
          (algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * r) =
          algebraMap ℚ K (a₁ * a₂ + b₁ * b₂ * (d : ℚ)) +
            algebraMap ℚ K (a₁ * b₂ + b₁ * a₂) * r := by
        simp only [map_add, map_mul, map_intCast]
        linear_combination (algebraMap ℚ K b₁ * algebraMap ℚ K b₂) * hr
      rw [hxy, hσFun, hσFun, hσFun]
      simp only [map_add, map_mul, map_intCast]
      linear_combination -(algebraMap ℚ K b₁ * algebraMap ℚ K b₂) * hr
    map_zero' := by
      have h0 : (0 : K) = algebraMap ℚ K 0 + algebraMap ℚ K 0 * r := by simp
      rw [h0, hσFun]
      simp
    map_add' := by
      intro x y
      obtain ⟨a₁, b₁, rfl⟩ := hdecomp x
      obtain ⟨a₂, b₂, rfl⟩ := hdecomp y
      have hxy : (algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * r) +
          (algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * r) =
          algebraMap ℚ K (a₁ + a₂) + algebraMap ℚ K (b₁ + b₂) * r := by
        simp only [map_add]
        ring
      rw [hxy, hσFun, hσFun, hσFun]
      simp only [map_add]
      ring
    commutes' := by
      intro q
      have hq : algebraMap ℚ K q = algebraMap ℚ K q + algebraMap ℚ K 0 * r := by simp
      rw [hq, hσFun]
      simp
  }
  refine ⟨σ, ?_⟩
  change σFun r = -r
  have hr1 : r = algebraMap ℚ K 0 + algebraMap ℚ K 1 * r := by simp
  rw [hr1, hσFun]
  simp

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro E _ d K _ _ _ hd hK hr
  obtain ⟨r, hr⟩ := hr
  obtain ⟨σ, hσ⟩ := exists_quad_conj d hd hK r hr
  exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.rank_quadratic_extension
    E.toAffine d hd hK r hr σ hσ
