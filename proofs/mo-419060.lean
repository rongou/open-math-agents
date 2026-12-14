import OMAStatements.S_mo_419060

open Matrix

namespace OMA.Mo419060

lemma separable_diag {K : Type} [Field K] {n : ℕ} {d : Fin n → K}
    (hd : Function.Injective d) : (diagonal d).charpoly.Separable := by
  rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  exact hd

lemma nonseparable_blocks {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K) : ¬ (fromBlocks A 0 0 A).charpoly.Separable := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]
  intro h
  have hu := Polynomial.isUnit_of_self_mul_dvd_separable h (dvd_refl _)
  have hdeg : n = 0 := by simpa using Polynomial.natDegree_eq_zero_of_isUnit hu
  exact (Nat.ne_of_gt hn) hdeg

lemma neighborhood_diag (K : Type) [NontriviallyNormedField K] [CharZero K] (n : ℕ)
    (U : Set (Matrix (Fin n) (Fin n) K)) (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ d : Fin n → K, diagonal d ∈ U ∧ (diagonal d).det ≠ 0 ∧ (diagonal d).charpoly.Separable := by
  let d (t : K) (i : Fin n) : K := 1 + t * (i.val : K)
  let M (t : K) := diagonal (d t)
  have hM : Continuous M := by
    apply Continuous.matrix_diagonal
    exact continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hM0 : M 0 = 1 := by simp [M, d, Matrix.diagonal_one]
  let V : Set K := M ⁻¹' U ∩ {t | (M t).det ≠ 0}
  have hV : IsOpen V := (hU.preimage hM).inter (isOpen_ne_fun hM.matrix_det continuous_const)
  have hV0 : (0 : K) ∈ V := by
    change M 0 ∈ U ∧ (M 0).det ≠ 0
    rw [hM0, Matrix.det_one]
    exact ⟨h1, one_ne_zero⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 hV0
  obtain ⟨t, htpos, htlt⟩ := NormedField.exists_norm_lt K hε
  have ht0 : t ≠ 0 := norm_pos_iff.mp htpos
  have htV : t ∈ V := hball (by simpa [Metric.mem_ball, dist_zero_right] using htlt)
  change M t ∈ U ∧ (M t).det ≠ 0 at htV
  refine ⟨d t, htV.1, htV.2, separable_diag ?_⟩
  intro i j hij
  change (1 : K) + t * (i.val : K) = 1 + t * (j.val : K) at hij
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ ht0 (add_left_cancel hij)))

end OMA.Mo419060

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  exact ⟨OMA.Mo419060.neighborhood_diag, fun K _ n => OMA.Mo419060.nonseparable_blocks⟩
