import OMAStatements.S_arxiv_2605_30886
import Mathlib

open Matrix in
theorem OMA.S_arxiv_2605_30886_tr {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hS : S.PosSemidef) : 0 ≤ (A * S).trace := by
  have hH := hA.hadamard hS
  have h1 := hH.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  have hsym : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS.1 i) j
    simpa using this
  have e1 : (A * S).trace = ∑ i, ∑ j, A i j * S j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have e2 : star (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ ((A ⊙ S) *ᵥ fun _ => 1) =
      ∑ i, ∑ j, A i j * S i j := by
    simp [dotProduct, Matrix.mulVec, Matrix.hadamard]
  rw [e1]
  rw [e2] at h1
  calc (0 : ℝ) ≤ _ := h1
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hsym]))

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hpsd hc
  dsimp only
  have hvv : (Matrix.vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  have htv : (Matrix.vecMulVec v v).trace = 1 := by rw [Matrix.trace_vecMulVec, hv]
  have hQvv : (Q * Matrix.vecMulVec v v).trace = eig := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hQv, smul_dotProduct, hv, smul_eq_mul,
      mul_one]
  have hkey : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    have := OMA.S_arxiv_2605_30886_tr hpsd hS
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at this
    linarith
  split_ifs with he
  · refine ⟨hvv.smul hc, ?_, ?_, fun _ => ?_⟩
    · rw [Matrix.trace_smul, htv, smul_eq_mul, mul_one]
    · intro S hS hSc
      rw [Matrix.mul_smul, Matrix.trace_smul, hQvv, smul_eq_mul]
      nlinarith [hkey S hS]
    · rw [Matrix.trace_smul, htv, smul_eq_mul, mul_one]
  · refine ⟨Matrix.PosSemidef.zero, by simpa using hc, ?_, fun h => absurd h he⟩
    intro S hS hSc
    rw [Matrix.mul_zero, Matrix.trace_zero]
    have h1 := hkey S hS
    have h2 := hS.trace_nonneg
    push Not at he
    nlinarith
