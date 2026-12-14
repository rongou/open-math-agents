import OMAStatements.S_mo_144528

open Finset Polynomial OMA.S_mo_144528

private lemma expand_count {n : ℕ} (A : Finset (Edge n)) :
    (X : ℤ[X]) ^ count A =
    ∑ F ∈ (trees n).powerset, if F.biUnion id ⊆ A then (X-1)^F.card else 0 := by
  classical
  let T := (trees n).filter (· ⊆ A)
  have h : T.powerset = (trees n).powerset.filter (fun F => F.biUnion id ⊆ A) := by
    ext F
    simp [T, mem_powerset, mem_filter, biUnion_subset_iff_forall_subset, id_eq, subset_iff]
    first | grind | aesop | tauto
  calc
    _ = ∏ _i ∈ T, (1 + ((X : ℤ[X])-1)) := by simp [T,count]
    _ = ∑ F ∈ T.powerset, (X-1)^F.card := by rw [prod_one_add]; simp
    _ = _ := by rw [h, sum_filter]

private lemma completions {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (b : ℤ[X]) :
    (∑ A : Finset α, if U ⊆ A then b else 0) =
      C ((2 : ℤ)^(Fintype.card α - U.card)) * b := by
  classical
  have h : (univ.filter fun A : Finset α => U ⊆ A) = Icc U univ := by
    ext; simp
  rw [← sum_filter, h, sum_const, card_Icc_finset (subset_univ U)]
  simp [nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_144528.main := by
  classical
  intro n k
  have H : (∑ A : Finset (Edge n), (X : ℤ[X]) ^ count A) = enumerator n := by
    simp_rw [expand_count]
    rw [sum_comm]
    unfold enumerator
    exact sum_congr rfl fun F _ => completions (F.biUnion id) _
  rw [← H, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← sum_filter, sum_const]
  simp [Finset.card_pos, Finset.Nonempty, eq_comm]
