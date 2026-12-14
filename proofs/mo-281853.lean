import OMAStatements.S_mo_281853
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open OMA.S_mo_281853

private lemma dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  unfold dot3; ring

private lemma dot3_add_right (u v w : Fin 3 → ℝ) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply]; ring

private lemma dot3_sub_right (u v w : Fin 3 → ℝ) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3, Pi.sub_apply]; ring

private lemma dot3_smul_right (u v : Fin 3 → ℝ) (c : ℝ) : dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_281853.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k L hk
    have : L.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace L
    let proj : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Lᗮ := Lᗮ.orthogonalProjectionOnto.toLinearMap
    have hker : LinearMap.ker proj = L := by
      ext x
      simp only [LinearMap.mem_ker, proj, ContinuousLinearMap.coe_coe,
        Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    have hsurj : Function.Surjective proj := by
      intro y
      refine ⟨(y : EuclideanSpace ℝ (Fin n)), ?_⟩
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
    let qEquiv : (EuclideanSpace ℝ (Fin n) ⧸ L) ≃ₗ[ℝ] Lᗮ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
    have hhomEquiv : (L →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) ⧸ L)) ≃ₗ[ℝ] (L →ₗ[ℝ] Lᗮ) :=
      LinearEquiv.arrowCongr (LinearEquiv.refl ℝ L) qEquiv
    have hrank_orth : Module.finrank ℝ Lᗮ = n - k := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      omega
    have hrank_hom : Module.finrank ℝ (L →ₗ[ℝ] Lᗮ) = k * (n - k) := by
      rw [Module.finrank_linearMap, hk, hrank_orth]
    exact ⟨⟨hhomEquiv⟩, hrank_hom⟩
  · intro K _ n τ τ_dual ν₁ ν₂ h1 h2
    have hν1 : ν₁ = (n : K) - τ := eq_sub_of_add_eq' h1
    have hν2 : ν₂ = (n : K) - τ := eq_sub_of_add_eq' h2
    refine ⟨by rw [hν1, hν2], by rw [hν1], ?_⟩
    rw [hν1]
    push_cast
    ring
  · intro T N hTT hNN hTN
    let B : Fin 3 → ℝ := cross3 T N
    have hBB : dot3 B B = 1 := by
      have hlag : dot3 B B = dot3 T T * dot3 N N - dot3 T N ^ 2 := by
        simp only [B, cross3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hlag, hTT, hNN, hTN]
      ring
    have hTB : dot3 T B = 0 := by
      simp only [B, cross3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hNB : dot3 N B = 0 := by
      simp only [B, cross3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hspan : ∀ v : Fin 3 → ℝ, dot3 T v = 0 → v = dot3 v N • N + dot3 v B • B := by
      intro v hTv
      let w : Fin 3 → ℝ := v - (dot3 v N • N + dot3 v B • B)
      have hwT : dot3 T w = 0 := by
        simp only [w, dot3_sub_right, dot3_add_right, dot3_smul_right, hTv, hTN, hTB]
        ring
      have hwN : dot3 N w = 0 := by
        simp only [w, dot3_sub_right, dot3_add_right, dot3_smul_right, hNN, hNB]
        rw [dot3_comm N v]; ring
      have hwB : dot3 B w = 0 := by
        simp only [w, dot3_sub_right, dot3_add_right, dot3_smul_right, hBB]
        rw [dot3_comm B N, hNB, dot3_comm B v]; ring
      have hww : dot3 w w = 0 := by
        have hgram :
            (dot3 T T * dot3 N N - dot3 T N ^ 2) * dot3 w w =
              dot3 T T * dot3 N w ^ 2 + dot3 N N * dot3 T w ^ 2 - 2 * dot3 T N * dot3 T w * dot3 N w +
                dot3 B w ^ 2 := by
          simp only [B, cross3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [hTT, hNN, hTN, hwT, hwN, hwB] at hgram
        linarith
      have hw0 : w = 0 := by
        ext i
        simp only [dot3] at hww
        have h0 : w 0 = 0 := by nlinarith
        have h1 : w 1 = 0 := by nlinarith
        have h2 : w 2 = 0 := by nlinarith
        fin_cases i <;> simp [h0, h1, h2]
      exact sub_eq_zero.mp hw0
    refine ⟨hBB, hTB, hNB, hspan, ?_⟩
    let toFun : normalPlane T →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v => ![dot3 v.1 N, dot3 v.1 B]
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp [dot3] <;> ring
        map_smul' := fun c v => by
          ext i; fin_cases i <;> simp [dot3] <;> ring }
    let invFun : (Fin 2 → ℝ) → normalPlane T := fun c =>
      ⟨c 0 • N + c 1 • B, by
        change dot3 T (c 0 • N + c 1 • B) = 0
        rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hTN, hTB]
        ring⟩
    refine ⟨{ toFun := toFun
              map_add' := toFun.map_add
              map_smul' := toFun.map_smul
              invFun := invFun
              left_inv := fun v => by
                ext i
                exact (congrFun (hspan v.1 v.2) i).symm
              right_inv := fun c => by
                ext i
                fin_cases i
                · change dot3 (c 0 • N + c 1 • B) N = c 0
                  rw [dot3_comm, dot3_add_right, dot3_smul_right, dot3_smul_right, hNN, hNB]
                  ring
                · change dot3 (c 0 • N + c 1 • B) B = c 1
                  rw [dot3_comm, dot3_add_right, dot3_smul_right, dot3_smul_right,
                    dot3_comm B N, hNB, hBB]
                  ring }⟩
