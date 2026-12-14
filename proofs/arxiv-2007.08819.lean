import OMAStatements.S_arxiv_2007_08819

namespace OMA.P_arxiv_2007_08819

theorem pow_expand (y : ℤ) : ∀ i : ℕ, ∃ c : ℤ, (1 + y) ^ i = 1 + i * y + y ^ 2 * c := by
  intro i
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨i + c + c * y, ?_⟩
    rw [pow_succ, hc]
    push_cast
    ring

theorem sum_expand (y : ℤ) : ∀ m : ℕ, ∃ c : ℤ,
    (∑ i ∈ Finset.range (2 * m + 1), (1 + y) ^ i) =
      (2 * m + 1) + y * (m * (2 * m + 1)) + y ^ 2 * c := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c1, h1⟩ := pow_expand y (2 * m + 1)
    obtain ⟨c2, h2⟩ := pow_expand y (2 * m + 1 + 1)
    refine ⟨c + c1 + c2, ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, hc, h1, h2]
    push_cast
    ring

end OMA.P_arxiv_2007_08819

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08819.main := by
  intro n k hn hk x hx
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨a, ha⟩ := hx
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c, hc⟩ := OMA.P_arxiv_2007_08819.sum_expand (x - 1) m
  have hx1 : (1 : ℤ) + (x - 1) = x := by ring
  rw [hx1] at hc
  set N : ℤ := ((2 * m + 1 : ℕ) : ℤ) with hN
  have hN' : N = 2 * m + 1 := by rw [hN]; push_cast; ring
  have hsum : (∑ i ∈ Finset.range (2 * m + 1), x ^ i) =
      N * (1 + N ^ (k + 1) * (a * m + a ^ 2 * N ^ k * c)) := by
    rw [hc, ha, ← hN']
    ring
  refine ⟨a * m + a ^ 2 * N ^ k * c, hsum, ?_⟩
  have h := geom_sum_mul x (2 * m + 1)
  rw [hsum] at h
  rw [← h]
  ring
