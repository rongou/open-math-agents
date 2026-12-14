import OMAStatements.S_arxiv_2302_06824
import Mathlib

namespace OMA.P_arxiv_2302_06824

open Matrix OMA.S_arxiv_2302_06824

lemma ker_fromRows_eq {N j : ℕ} {U : Matrix (Fin j) (Fin N) ℝ} {P : Matrix (Fin N) (Fin (N - j)) ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hU : U.rank = j) (hP : Pᵀ * P = 1) (hUP : U * P = 0)
    (hS : S.PosSemidef) :
    LinearMap.ker (mulVecLin (fromRows U S)) =
      (LinearMap.ker (mulVecLin (Pᵀ * S * P))).map (mulVecLin P) := by
  have hPinj : Function.Injective (mulVecLin P) := by
    intro a b h
    have := congrArg (fun w => Pᵀ *ᵥ w) h
    simpa [mulVec_mulVec, hP] using this
  -- range P = ker U
  have hrange : LinearMap.range (mulVecLin P) = LinearMap.ker (mulVecLin U) := by
    have hle : LinearMap.range (mulVecLin P) ≤ LinearMap.ker (mulVecLin U) := by
      rintro _ ⟨y, rfl⟩
      simp [mulVec_mulVec, hUP]
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 := LinearMap.finrank_range_add_finrank_ker (mulVecLin U)
    have h2 := LinearMap.finrank_range_add_finrank_ker (mulVecLin P)
    have e1 : Module.finrank ℝ (LinearMap.range (mulVecLin U)) = U.rank := rfl
    rw [LinearMap.ker_eq_bot.mpr hPinj, finrank_bot] at h2
    simp only [Module.finrank_fin_fun] at h1 h2
    omega
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
  constructor
  · intro hx
    rw [fromRows_mulVec] at hx
    have hUx : U *ᵥ x = 0 := funext fun i => congrFun hx (Sum.inl i)
    have hSx : S *ᵥ x = 0 := funext fun i => congrFun hx (Sum.inr i)
    have : x ∈ LinearMap.range (mulVecLin P) := by rw [hrange]; simpa using hUx
    obtain ⟨y, rfl⟩ := this
    refine ⟨y, ?_, rfl⟩
    simp only [mulVecLin_apply] at hSx ⊢
    rw [← mulVec_mulVec, ← mulVec_mulVec, hSx, mulVec_zero]
  · rintro ⟨y, hy, rfl⟩
    have hq : star (P *ᵥ y) ⬝ᵥ S *ᵥ (P *ᵥ y) = 0 := by
      have e : y ⬝ᵥ ((Pᵀ * S * P) *ᵥ y) = (P *ᵥ y) ⬝ᵥ (S *ᵥ (P *ᵥ y)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [star_trivial, ← e, hy, dotProduct_zero]
    have hSP := (hS.dotProduct_mulVec_zero_iff _).mp hq
    rw [fromRows_mulVec]
    funext i
    rcases i with i | i
    · simp [mulVec_mulVec, hUP]
    · simp [hSP]

end OMA.P_arxiv_2302_06824

open Matrix OMA.S_arxiv_2302_06824 OMA.P_arxiv_2302_06824 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06824.main := by
  intro N j n U P S hjn hU hP hUP hS
  have hPinj : Function.Injective (mulVecLin P) := by
    intro a b h
    have := congrArg (fun w => Pᵀ *ᵥ w) h
    simpa [mulVec_mulVec, hP] using this
  have hk := ker_fromRows_eq hU hP hUP hS
  have hfin : Module.finrank ℝ (LinearMap.ker (mulVecLin (fromRows U S))) =
      Module.finrank ℝ (LinearMap.ker (mulVecLin (Pᵀ * S * P))) := by
    rw [hk]
    exact ((Submodule.equivMapOfInjective _ hPinj _).finrank_eq).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulVecLin (fromRows U S))
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulVecLin (Pᵀ * S * P))
  have h3 := LinearMap.finrank_range_add_finrank_ker (mulVecLin U)
  have e1 : Module.finrank ℝ (LinearMap.range (mulVecLin (fromRows U S))) = (fromRows U S).rank := rfl
  have e2 : Module.finrank ℝ (LinearMap.range (mulVecLin (Pᵀ * S * P))) = (Pᵀ * S * P).rank := rfl
  have e3 : Module.finrank ℝ (LinearMap.range (mulVecLin U)) = U.rank := rfl
  have hjN : j ≤ N := by
    have := Matrix.rank_le_width U
    simpa [hU] using this
  simp only [Module.finrank_fin_fun] at h1 h2 h3
  omega
