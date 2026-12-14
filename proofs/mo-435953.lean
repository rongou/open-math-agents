import OMAStatements.S_mo_435953
import Mathlib

namespace OMA.Sol435953
open OMA.S_mo_435953

theorem hM : hodgeStar2Mat = !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sM : sdBasisMat = !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem aM : asdBasisMat = !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, -1; 0, 1, 0; -1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem eM (ξ : Fin 4 → ℝ) : extSymbolMat ξ = !![-ξ 1, ξ 0, 0, 0; -ξ 2, 0, ξ 0, 0; -ξ 3, 0, 0, ξ 0;
    0, -ξ 2, ξ 1, 0; 0, -ξ 3, 0, ξ 1; 0, 0, -ξ 3, ξ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem pmM (ξ : Fin 4 → ℝ) : sigmaPlusMinus ξ =
    !![ξ 0 ^ 2 / 2 + ξ 1 ^ 2 / 2 - ξ 2 ^ 2 / 2 - ξ 3 ^ 2 / 2, -ξ 0 * ξ 3 + ξ 1 * ξ 2,
        ξ 0 * ξ 2 + ξ 1 * ξ 3;
      ξ 0 * ξ 3 + ξ 1 * ξ 2, ξ 0 ^ 2 / 2 - ξ 1 ^ 2 / 2 + ξ 2 ^ 2 / 2 - ξ 3 ^ 2 / 2,
        -ξ 0 * ξ 1 + ξ 2 * ξ 3;
      -ξ 0 * ξ 2 + ξ 1 * ξ 3, ξ 0 * ξ 1 + ξ 2 * ξ 3,
        ξ 0 ^ 2 / 2 - ξ 1 ^ 2 / 2 - ξ 2 ^ 2 / 2 + ξ 3 ^ 2 / 2] := by
  unfold sigmaPlusMinus
  rw [sM, aM, eM]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> ring

end OMA.Sol435953

/-- For an anti-self-dual `Ψ`, `d*Ψ = *dΨ` by the sign rules, so `d*dΨ = -*(d d*Ψ)` and the
self-dual/anti-self-dual projections of `d d*Ψ` are read off directly, with the norm identity from
bilinearity of the pairing; the matrix identities are explicit `6×6`/`3×3` computations, and
`σ₊₋(e₀)`, `σ₊₋(e₁)` have opposite `(1,1)` entries, so `σ₊₋` is not `|ξ|²` times a constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_435953.main := by
  open OMA.S_mo_435953 OMA.Sol435953 in
  refine ⟨fun G Ψ hΨ => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun ξ => ⟨?_, ?_, ?_⟩, ?_⟩
  · have hd : dStar2 G Ψ = G.star3 (G.d2 Ψ) := by
      unfold dStar2; rw [hΨ, G.d2_neg, G.star3_neg, G.neg1_neg1]
    have h1 : dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) := by
      unfold dStar3; rw [hd]
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · rw [h1, G.neg2_neg2]; rfl
    · rw [h1]
      set A := G.d1 (dStar2 G Ψ)
      have R : ∀ a b, G.inner2 a b = G.inner2 b a := G.inner2_comm
      have Rs : ∀ a c b, G.inner2 a (G.smul2 c b) = c * G.inner2 a b := fun a c b => by
        rw [R, G.inner2_smul_left, R]
      have Ra : ∀ a b c, G.inner2 a (G.add2 b c) = G.inner2 a b + G.inner2 a c := fun a b c => by
        rw [R, G.inner2_add_left, R, R c]
      have Rn : ∀ a b, G.inner2 a (G.neg2 b) = -G.inner2 a b := fun a b => by
        rw [R, G.inner2_neg_left, R]
      unfold projPlus projMinus
      simp only [G.inner2_smul_left, G.inner2_add_left, G.inner2_neg_left, Rs, Ra, Rn]
      rw [R (G.star2 A) A]
      ring
  · rw [hM, sM]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hM, aM]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [sM]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, Matrix.mulVec, dotProduct]
  · rw [aM]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, Matrix.mulVec, dotProduct]
  · rw [sM, aM]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, Matrix.mulVec, dotProduct]
  · unfold sigmaMinusMinus normSq4
    rw [aM, eM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> ring
  · rw [pmM]; unfold normSq4
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Matrix.transpose_apply] <;> ring
  · rw [pmM]; unfold normSq4
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply] <;> ring
  · rintro ⟨L, hL⟩
    have h0 := congrFun (congrFun (hL (fun i => if i = 0 then 1 else 0)) 1) 1
    have h1 := congrFun (congrFun (hL (fun i => if i = 1 then 1 else 0)) 1) 1
    rw [pmM] at h0 h1
    simp [normSq4] at h0 h1
    linarith
