import OMAStatements.S_mo_471321

open OMA.S_mo_471321

private lemma shellBound {n m : ℕ} {v : Fin n → ℤ} (h : energy v = m) (i : Fin n) :
    v i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  have hh : v i ^ 2 ≤ (m : ℤ) :=
    h ▸ Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : 0 ≤ v i * (v i - 1) := by
    rcases le_or_gt (v i) 0 with hv|hv
    · exact mul_nonneg_of_nonpos_of_nonpos hv (by omega)
    · exact mul_nonneg hv.le (by omega)
  have h2 : 0 ≤ v i * (v i + 1) := by
    rcases le_or_gt 0 (v i) with hv|hv
    · exact mul_nonneg hv (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hv.le (by omega)
  exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩

private lemma extract {n m : ℕ} (y : Fin n → ℝ) (z : ℝ) :
    (theta m y).coeff ((m:ℤ),z) =
      ({v : Fin n → ℤ | energy v = m ∧ projection y v = z} : Set _).ncard := by
  classical
  let box := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(m:ℤ)) (m:ℤ))
  let slice := box.filter (fun v => energy v = m ∧ projection y v = z)
  have hs : (slice : Set _) =
      {v : Fin n → ℤ | energy v = m ∧ projection y v = z} := by
    ext v
    simp only [slice, box, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Set.mem_setOf_eq]
    exact ⟨fun hv => hv.2, fun hv => ⟨fun i => shellBound hv.1 i, hv⟩⟩
  rw [← hs, Set.ncard_coe_finset]
  simp only [slice]
  rw [Finset.card_filter]
  unfold theta
  rw [Finset.prod_univ_sum]
  simp only [AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply, Finsupp.finset_sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, slice, box, energy, projection,
    Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_471321.main := by
  intro n m y z _
  rw [extract, extract]
  simp [projection]

