import OMAStatements.S_mo_277047

open OMA.S_mo_277047

namespace OMA.P_mo_277047

lemma card_eq (p n : ℕ) : r p n + 1 = (vectors p n).card := by
  unfold r
  apply Finset.card_erase_add_one
  simp [vectors, wt]

lemma upper (p n : ℕ) (hp : 0 < p) :
    (vectors p n).card ≤ ∏ i : Fin (Nat.log p n), (n / p ^ (i.val + 1) + 1) := by
  have h := Fintype.card_piFinset
    (fun i : Fin (Nat.log p n) => Finset.range (n / p ^ (i.val + 1) + 1))
  simp only [Finset.card_range] at h
  rw [← h]
  apply Finset.card_le_card_of_injOn (fun a i => (a i).val)
  · intro a ha
    simp only [Finset.mem_coe] at ha ⊢
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (pow_pos hp _)]
    simp only [vectors, Finset.mem_filter, Finset.mem_univ, true_and, wt] at ha
    exact le_trans (Finset.single_le_sum
      (f := fun j : Fin (Nat.log p n) => ((a j).val * p ^ (j.val + 1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ha
  · intro a _ b _ hab
    funext i
    exact Fin.ext (congrFun hab i)

lemma lower (p n m : ℕ) (hp : 0 < p) (hm : m ≤ Nat.log p n) :
    (∏ i : Fin m, (n / m / p ^ (i.val + 1) + 1)) ≤ (vectors p n).card := by
  have h := Fintype.card_piFinset (fun i : Fin m => Finset.range (n / m / p ^ (i.val + 1) + 1))
  simp only [Finset.card_range] at h
  rw [← h]
  apply Finset.card_le_card_of_injOn (fun (b : Fin m → ℕ) (j : Fin (Nat.log p n)) =>
      if hj : j.val < m then (⟨min (b ⟨j.val, hj⟩) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)) else (0 : Fin (n + 1)))
  · intro b hb
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hb ⊢
    have hbn : ∀ i : Fin m, b i ≤ n := fun i =>
      le_trans (hb i) (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
    have hval : ∀ j : Fin (Nat.log p n),
        ((if hj : j.val < m then (⟨min (b ⟨j.val, hj⟩) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1))
          else (0 : Fin (n + 1))).val) * p ^ (j.val + 1) ≤ if j.val < m then n / m else 0 := by
      intro j
      by_cases hj : j.val < m
      · rw [dif_pos hj, if_pos hj]
        show min _ _ * _ ≤ _
        rw [Nat.min_eq_left (hbn _)]
        exact (Nat.le_div_iff_mul_le (pow_pos hp _)).1 (hb _)
      · simp [hj]
    simp only [vectors, Finset.mem_filter, Finset.mem_univ, true_and, wt]
    refine le_trans (Finset.sum_le_sum (fun j _ => hval j)) ?_
    have hs := Fin.sum_univ_eq_sum_range (fun j => if j < m then n / m else 0) (Nat.log p n)
    rw [hs]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range m, (if x < m then n / m else 0) = m * (n / m) := by
      rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.1 hx)),
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : ∑ x ∈ Finset.range k, (if m + x < m then n / m else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp
    rw [h1, h2, add_zero]
    exact Nat.mul_div_le n m
  · intro b hb b' hb' hbb
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hb hb'
    funext i
    have := congrArg Fin.val (congrFun hbb ⟨i.val, lt_of_lt_of_le i.2 hm⟩)
    simp only [i.2, dif_pos, Fin.eta] at this
    rwa [Nat.min_eq_left (le_trans (hb i) (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))),
      Nat.min_eq_left (le_trans (hb' i) (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)))] at this

end OMA.P_mo_277047

theorem OMA.solution : type_of% @OMA.S_mo_277047.main := by
  intro p n hp m hm
  have hp0 : 0 < p := hp.pos
  rw [OMA.P_mo_277047.card_eq]
  exact ⟨OMA.P_mo_277047.lower p n m hp0 hm, OMA.P_mo_277047.upper p n hp0⟩
