-- Upstream: statements/mo-259478.lean (declaration OMA.S_mo_259478.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_259478
import Mathlib

open OMA.S_mo_259478
open scoped Matrix
open Matrix (fromBlocks fromBlocks_multiply fromBlocks_neg fromBlocks_transpose transpose_mul transpose_transpose mul_apply one_apply trace diag)

namespace SB259478

variable {n : ℕ} {K : Type} [CommRing K]

lemma JJ : J n K * J n K = -1 := by
  simp [OMA.S_mo_259478.J, fromBlocks_multiply]
  rw [← Matrix.fromBlocks_one, fromBlocks_neg]; simp

lemma JT : (J n K).transpose = -J n K := by
  simp [OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_neg]

lemma p1 (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h : IsHamiltonian H) : H.trace = 0 := by
  have e : ∀ i, H (Sum.inr i) (Sum.inr i) + H (Sum.inl i) (Sum.inl i) = 0 := by
    intro i
    have := congrFun (congrFun h (Sum.inl i)) (Sum.inr i)
    simpa [OMA.S_mo_259478.J, mul_apply, Fintype.sum_sum_type, Matrix.one_apply, add_comm] using this
  simp only [trace, diag, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [add_comm]; exact e i

lemma symp_inv (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hR : IsSymplectic R) :
    (-(J n K) * R.transpose * J n K) * R = 1 := by
  unfold IsSymplectic at hR
  simp only [neg_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.transpose, hR, JJ, neg_neg]

lemma symp_conj (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (-(J n K) * R.transpose * J n K) * (J n K * M) * R = J n K * (R.transpose * M * R) := by
  have : (-(J n K) * R.transpose * J n K) * (J n K * M) * R
      = -(J n K) * R.transpose * (J n K * J n K) * M * R := by simp only [Matrix.mul_assoc]
  rw [this, JJ]; simp [Matrix.mul_assoc]

end SB259478

open SB259478

theorem OMA.solution : type_of% @OMA.S_mo_259478.main := by
  refine ⟨fun n K _ H h => p1 H h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ M P Pinv hM hPP hPP' hH
    apply hM
    have := p1 _ hH
    rwa [Matrix.trace_mul_cycle, hPP, Matrix.one_mul] at this
  · intro n K _ A B D hA hD
    have hMs : (fromBlocks A B B.transpose D).transpose = fromBlocks A B B.transpose D := by
      rw [fromBlocks_transpose, hA, hD, transpose_transpose]
    refine ⟨?_, ?_, ?_⟩
    · show J n K * (J n K * _) + (J n K * _).transpose * J n K = 0
      rw [← Matrix.mul_assoc, JJ, transpose_mul, JT, hMs, Matrix.mul_assoc, neg_mul (OMA.S_mo_259478.J n K), JJ]
      simp
    · intro R hR
      exact ⟨symp_inv R hR, (symp_conj _ R).symm⟩
    · intro u v lam mu hu hv
      set M := fromBlocks A B B.transpose D with hMdef
      have hK : (OMA.S_mo_259478.J n K * M).transpose * OMA.S_mo_259478.J n K = M := by
        rw [transpose_mul, JT, hMs, Matrix.mul_assoc, neg_mul (OMA.S_mo_259478.J n K), JJ, neg_neg, Matrix.mul_one]
      have h1 : lam * (u ⬝ᵥ (OMA.S_mo_259478.J n K *ᵥ v)) = u ⬝ᵥ (M *ᵥ v) := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hu, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hK]
      have h2 : mu * (u ⬝ᵥ (OMA.S_mo_259478.J n K *ᵥ v)) = -(u ⬝ᵥ (M *ᵥ v)) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, JJ, neg_mul, Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg]
      linear_combination h1 + h2
  · intro n K _ M R lam s hR hs hD U
    have hU : IsSymplectic U := by
      unfold IsSymplectic
      simp [U, OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply]
      constructor <;> ext i j <;> simp [Matrix.one_apply] <;> split_ifs <;> first | simp | linear_combination hs | linear_combination -hs
    have key : R.transpose * M * R = fromBlocks 0 (Matrix.diagonal lam) (Matrix.diagonal lam) 0 := by
      rw [symp_conj] at hD
      have : R.transpose * M * R = -(OMA.S_mo_259478.J n K * (OMA.S_mo_259478.J n K * (R.transpose * M * R))) := by
        rw [← Matrix.mul_assoc, JJ]; simp
      rw [this, hD]
      simp [OMA.S_mo_259478.J, fromBlocks_multiply, -Matrix.fromBlocks_diagonal]
      rw [fromBlocks_neg]; congr 1 <;> ext i j <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> simp
    constructor
    · unfold IsSymplectic at hR hU ⊢
      have : (R * U).transpose * OMA.S_mo_259478.J n K * (R * U) = U.transpose * (R.transpose * OMA.S_mo_259478.J n K * R) * U := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [this, hR, hU]
    · have : (R * U).transpose * M * (R * U) = U.transpose * (R.transpose * M * R) * U := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [this, key]
      simp [U, fromBlocks_transpose, fromBlocks_multiply, -Matrix.fromBlocks_diagonal]
      refine ⟨?_, ?_⟩ <;> ext i j <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> first | simp | linear_combination (lam i) * hs | linear_combination -(lam i) * hs
  · intro n K _ L Linv Q s sInv hL hL' hQ hs hQJ R
    have hS : (fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).transpose = fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s) := by
      simp [fromBlocks_transpose]
    constructor
    · unfold IsSymplectic
      have e : R.transpose * OMA.S_mo_259478.J n K * R = (fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s)).transpose * (Q.transpose * (Linv.transpose * OMA.S_mo_259478.J n K * Linv) * Q) * fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s) := by
        simp only [R, transpose_mul, Matrix.mul_assoc]
      rw [e, hQJ, hS]
      simp [OMA.S_mo_259478.J, fromBlocks_multiply, -Matrix.fromBlocks_diagonal]
      constructor
      · funext i; simp; linear_combination (s i * sInv i + 1) * hs i
      · ext i j
        by_cases h : i = j
        · subst h; simp; first | linear_combination (s i * sInv i + 1) * hs i | linear_combination -(s i * sInv i + 1) * hs i
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    · have e : R.transpose * (L.transpose * L) * R = (fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s)).transpose * (Q.transpose * ((L * Linv).transpose * (L * Linv)) * Q) * fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s) := by
        simp only [R, transpose_mul, Matrix.mul_assoc]
      rw [e, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hQ, Matrix.mul_one, hS]
      simp [fromBlocks_multiply]
  · intro n K _ A Ainv B D hA hAA hAA' hS
    have hAi : Ainv.transpose = Ainv := by
      calc Ainv.transpose = Ainv.transpose * A.transpose * Ainv := by
            rw [hA, Matrix.mul_assoc, hAA, Matrix.mul_one]
        _ = Ainv := by rw [← transpose_mul, hAA, Matrix.transpose_one, Matrix.one_mul]
    refine ⟨fromBlocks 1 (-(Ainv * B)) 0 1, ?_, A, D - B.transpose * (Ainv * B), ?_⟩
    · unfold IsSymplectic
      simp [OMA.S_mo_259478.J, fromBlocks_transpose, fromBlocks_multiply, hS]
    · have hAB : A * (Ainv * B) = B := by rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
      simp [fromBlocks_transpose, fromBlocks_multiply, hAi, Matrix.mul_assoc, hAA', hAB, -Matrix.fromBlocks_diagonal]
      try abel
  · intro K _ _ _
    have hJM : OMA.S_mo_259478.J 2 K * counterexampleM K = fromBlocks (counterexampleB K).transpose 0 0 (-counterexampleB K) := by
      simp [OMA.S_mo_259478.J, counterexampleM, fromBlocks_multiply]
    have hB4 : counterexampleB K ^ 4 = (-4 : K) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_succ, counterexampleB, mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
    have hBT4 : (counterexampleB K).transpose ^ 4 = (-4 : K) • 1 := by
      rw [← Matrix.transpose_pow, hB4]; simp
    have hJM4 : (OMA.S_mo_259478.J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 := by
      rw [hJM, Matrix.fromBlocks_diagonal_pow, hBT4, neg_pow, hB4]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp <;> norm_num
    refine ⟨?_, hJM4, ?_, ?_⟩
    · simp [counterexampleM, fromBlocks_transpose]
    · rintro ⟨R, a, d, hR, hRD⟩
      have hRinv := symp_inv R hR
      set Ri := -(OMA.S_mo_259478.J 2 K) * R.transpose * OMA.S_mo_259478.J 2 K with hRi
      have hRinv' : R * Ri = 1 := mul_eq_one_comm.mp hRinv
      have hc := symp_conj (counterexampleM K) R
      rw [← hRi, hRD] at hc
      have cp : ∀ k : ℕ, (Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K) * R) ^ k
          = Ri * (OMA.S_mo_259478.J 2 K * counterexampleM K) ^ k * R := by
        intro k
        induction k with
        | zero => simp [hRinv]
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc R Ri, hRinv', Matrix.one_mul]
      have h4 := cp 4
      rw [hc, hJM4] at h4
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRinv] at h4
      have e := congrFun (congrFun h4 (Sum.inl 0)) (Sum.inl 0)
      simp [pow_succ, OMA.S_mo_259478.J, fromBlocks_multiply, -Matrix.fromBlocks_diagonal, Matrix.one_apply] at e
      nlinarith [sq_nonneg (a 0 * d 0), sq_nonneg (a 0), sq_nonneg (d 0)]
    · refine ⟨fromBlocks 1 (Matrix.diagonal ![-1/2, 1/2]) (Matrix.diagonal ![1, -1]) (Matrix.diagonal ![1/2, 1/2]), ?_,
        Matrix.of ![![2, -2], ![-2, -2]], Matrix.of ![![-1/2, -1/2], ![-1/2, 1/2]], ?_⟩
      · unfold IsSymplectic
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_259478.J, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.diagonal_apply] <;> norm_num
      · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [counterexampleM, counterexampleB, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
            Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num
  · intro K _ _ _ _ M hM
    have L7 : ∀ p q r t : K, p * t - q * r = 1 →
        p * (M (Sum.inl 0) (Sum.inl 0) * q + M (Sum.inl 0) (Sum.inr 0) * t)
          + r * (M (Sum.inl 0) (Sum.inr 0) * q + M (Sum.inr 0) (Sum.inr 0) * t) = 0 → IsSympDiag M := by
      intro p q r t hdet hoff
      have hb : M (Sum.inr 0) (Sum.inl 0) = M (Sum.inl 0) (Sum.inr 0) := by
        have := congrFun (congrFun hM (Sum.inl 0)) (Sum.inr 0)
        simpa using this
      set R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
        fromBlocks (Matrix.of ![![p]]) (Matrix.of ![![q]]) (Matrix.of ![![r]]) (Matrix.of ![![t]]) with hR
      refine ⟨R, fun _ => (R.transpose * M * R) (Sum.inl 0) (Sum.inl 0),
        fun _ => (R.transpose * M * R) (Sum.inr 0) (Sum.inr 0), ?_, ?_⟩
      · unfold IsSymplectic
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [R, OMA.S_mo_259478.J, mul_apply, Fintype.sum_sum_type] <;> first | ring1 | linear_combination hdet | linear_combination -hdet | linear_combination 2 * hdet | linear_combination -2 * hdet
      · have h12 : (R.transpose * M * R) (Sum.inl 0) (Sum.inr 0) = 0 := by
          simp [R, mul_apply, Fintype.sum_sum_type, hb]
          first | linear_combination hoff | linear_combination -hoff
        have h21 : (R.transpose * M * R) (Sum.inr 0) (Sum.inl 0) = 0 := by
          simp [R, mul_apply, Fintype.sum_sum_type, hb]
          first | linear_combination hoff | linear_combination -hoff
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
        · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]; rfl
        · simpa using h12
        · simpa using h21
        · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]; rfl
    by_cases ha : M (Sum.inl 0) (Sum.inl 0) = 0
    · by_cases hd : M (Sum.inr 0) (Sum.inr 0) = 0
      · exact L7 1 (-1/2) 1 (1/2) (by ring) (by rw [ha, hd]; ring)
      · exact L7 1 0 (-(M (Sum.inl 0) (Sum.inr 0)) / M (Sum.inr 0) (Sum.inr 0)) 1 (by ring)
          (by rw [ha]; field_simp; ring)
    · exact L7 1 (-(M (Sum.inl 0) (Sum.inr 0)) / M (Sum.inl 0) (Sum.inl 0)) 0 1 (by ring)
        (by field_simp; ring)
