import OMAStatements.S_arxiv_2611_27153
import Mathlib

-- Problem: arxiv-2611.27153
-- Upstream: https://arxiv.org/abs/2611.27153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2611_27153

open MeasureTheory OMA.S_arxiv_2611_27153

lemma rearr_zero (f : ℕ → ℝ) (hf : ∀ k : ℕ, (k : ℝ) ≤ |f k|) (t : ℝ) :
    decreasingRearrangement Measure.count f t = 0 := by
  unfold decreasingRearrangement
  have he : {s : ℝ | 0 ≤ s ∧ Measure.count {x : ℕ | s < |f x|} ≤ ENNReal.ofReal t} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨N, hN⟩ := exists_nat_gt s
    have hi : {x : ℕ | s < |f x|}.Infinite := by
      apply (Set.Ici_infinite N).mono
      intro k hk
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact lt_of_lt_of_le hN (hNk.trans (hf k))
    rw [Set.mem_ofPred_eq, Measure.count_apply_infinite hi] at hs
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hs.2
  rw [he, Real.sInf_empty]

lemma norm_zero (f : ℕ → ℝ) (hf : ∀ k : ℕ, (k : ℝ) ≤ |f k|) :
    (lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) 2 1 f).toReal = 0 := by
  simp [lorentzQuasiNorm, rearr_zero f hf]

lemma tensor_zero_of_rep {E X : Type} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (ν : E → ℝ)
    (hν : ∀ e, 0 ≤ ν e) (u : TensorProduct ℝ E X)
    (h : ∃ (n : ℕ) (e : Fin n → E) (x : Fin n → X),
      u = ∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i) ∧
      (0 : ℝ) = ∑ i : Fin n, ν (e i) * ‖x i‖) :
    projTensorNorm ν u = 0 := by
  unfold projTensorNorm
  let S := {r : ℝ | ∃ (n : ℕ) (e : Fin n → E) (x : Fin n → X),
    u = ∑ i : Fin n, TensorProduct.tmul ℝ (e i) (x i) ∧
    r = ∑ i : Fin n, ν (e i) * ‖x i‖}
  change sInf S = 0
  have h0 : (0 : ℝ) ∈ S := h
  have hb : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨n, e, x, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hν _) (norm_nonneg _))
  exact le_antisymm (csInf_le ⟨0, fun _ hr => hb _ hr⟩ h0) (le_csInf ⟨0, h0⟩ hb)

lemma source_zero {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (a : Fin n → ℕ → ℝ) (x : Fin n → X) :
    projTensorNorm (fun f => (lorentzQuasiNorm Measure.count (Set.Ioi (0 : ℝ)) 2 1 f).toReal)
      (∑ i : Fin n, TensorProduct.tmul ℝ (a i) (x i)) = 0 := by
  let b : Fin n → ℕ → ℝ := fun i k => |a i k| + (k : ℝ)
  let d : Fin n → ℕ → ℝ := fun i => a i - b i
  have hb (i : Fin n) (k : ℕ) : (k : ℝ) ≤ |b i k| := by
    dsimp [b]
    have := abs_nonneg (a i k)
    linarith [le_abs_self (|a i k| + (k : ℝ))]
  have hd (i : Fin n) (k : ℕ) : (k : ℝ) ≤ |d i k| := by
    change (k : ℝ) ≤ |a i k - (|a i k| + (k : ℝ))|
    linarith [le_abs_self (a i k), neg_le_abs (a i k - (|a i k| + (k : ℝ)))]
  apply tensor_zero_of_rep _ (fun e => ENNReal.toReal_nonneg)
  refine ⟨n+n, Fin.append b d, Fin.append x x, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← TensorProduct.add_tmul]
    congr 1
    change a i = b i + (a i - b i)
    abel
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, norm_zero _ (hb _), norm_zero _ (hd _),
      zero_mul, Finset.sum_const_zero, add_zero]

end OMA.Aux_arxiv_2611_27153

open MeasureTheory OMA.S_arxiv_2611_27153 OMA.Aux_arxiv_2611_27153 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_27153.main) := by
  intro h
  have hn := h 2 1 (by norm_num) (by norm_num) (by norm_num) ℝ inferInstance
  apply hn
  refine ⟨0, 1, 1, by norm_num, le_rfl, ?_⟩
  intro n a x _
  dsimp only
  rw [source_zero, LinearMap.zero_apply]
  have hz : projTensorNorm (fun f : Set.Ioo (0 : ℝ) 1 → ℝ =>
    (lorentzQuasiNorm (Measure.comap Subtype.val volume) (Set.Ioo (0 : ℝ) 1) 2 1 f).toReal)
    (0 : TensorProduct ℝ (Set.Ioo (0 : ℝ) 1 → ℝ) ℝ) = 0 := by
    apply tensor_zero_of_rep _ (fun e => ENNReal.toReal_nonneg)
    exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  rw [hz]
  simp
