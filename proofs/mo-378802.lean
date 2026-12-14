import OMAStatements.S_mo_378802

open OMA.S_mo_378802

namespace OMA.P_mo_378802

theorem key (n : ℕ) : ∀ m j : ℕ, j + m = n + 1 →
    ∑ k ∈ Finset.Ico j (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)
      = (-1 : ℂ) ^ j * (n.choose j : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj' : j = n + 1 := by omega
    subst hj'
    simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    intro j hj
    have hlt : j < n + 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (j + 1) (by omega),
      Nat.choose_succ_succ' n j]
    push_cast
    ring

theorem gen (a : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k
      = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * ∑ j ∈ Finset.range (k + 1), a j := by
  simp_rw [Finset.mul_sum]
  have h := Finset.sum_Ico_Ico_comm 0 (n + 1)
    (fun j k => (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * a j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← Finset.sum_mul, key n (n + 1 - j) j (by simp at hj; omega)]

end OMA.P_mo_378802

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  exact OMA.P_mo_378802.gen (fun j => θ (j + 1) / ((j : ℂ) + 1) ^ z) n
