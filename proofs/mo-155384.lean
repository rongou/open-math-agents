import OMAStatements.S_mo_155384

open Equiv Matrix OMA.S_mo_155384 Finset

theorem OMA.solution : type_of% @OMA.S_mo_155384.main := by
  classical
  intro k z hz hu
  have ent (N i j) : gram z N i j = if i = j then (N : ℂ) else quotient z N i j := by
    have hzi : z i ≠ 0 := fun h => by simpa [h] using hu i
    have hs : gram z N i j = ∑ a ∈ range N, (z j / z i) ^ a := by
      rw [← Fin.sum_univ_eq_sum_range, OMA.S_mo_155384.gram, mul_apply]
      refine sum_congr rfl fun a _ => ?_
      change star (z i ^ a.1) * z j ^ a.1 = _
      rw [star_pow, div_pow, div_eq_mul_inv, ← inv_pow, Complex.star_def, ← Complex.inv_eq_conj (hu i)]; ring
    rw [hs]; by_cases he : i = j
    · subst he; simp [hzi]
    · simpa [he, quotient] using geom_sum_eq (fun hc => he (hz ((div_eq_one_iff_eq hzi).1 hc)).symm) N
  refine ⟨fun N => ?_, fun L _ hL r _ => ?_⟩
  · rw [det_apply]
    refine sum_congr rfl fun σ _ => congrArg _ ?_
    rw [← prod_mul_prod_compl σ.supportᶜ fun i => gram z N (σ i) i, compl_compl]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [ent, show σ i = i by simpa using hi]
    · exact prod_congr rfl fun i hi => by simp [ent, Perm.mem_support.1 hi]
  · let A : Matrix (Fin k) (Fin k) ℂ := fun i j => if i = j then 0 else quotient z r i j
    refine ⟨(-A).charpoly, charpoly_monic _, by simp, fun m => ?_⟩
    rw [eval_charpoly, sub_neg_eq_add]; congr 1; ext i j
    rw [ent]; change _ = diagonal (fun _ => ↑(m * L + r)) i j + A i j
    by_cases hij : i = j
    · subst hij; simp [A]
    · simp [A, hij, quotient, pow_add, mul_comm m L, pow_mul, div_pow, hL]

