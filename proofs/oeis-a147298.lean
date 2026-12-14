import OMAStatements.S_oeis_a147298
import Mathlib

/-!
For m coprime to n with 0 < m < n, rad (m * (n - m) * n) = rad n * (rad m * rad (n - m)) by
multiplicativity of rad on coprime factors. The scan computes the minimum of
rad m * rad (n - m) over coprime m ≤ n / 2 (and m = 1), and the symmetry m ↦ n - m covers the
remaining splits.
-/

open OMA.S_oeis_a147298 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147298.main := by
  intro n hn
  have R1 : ∀ a b : ℕ, a.Coprime b → rad (a * b) = rad a * rad b := by
    intro a b h; unfold rad; rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  have rad1 : rad 1 = 1 := by simp [rad]
  have R2 : ∀ m, m < n → m.Coprime n →
      rad (m * (n - m) * n) = rad n * (rad m * rad (n - m)) := by
    intro m hmn hc
    have h1 : (n - m).Coprime n := (Nat.coprime_self_sub_left hmn.le).2 hc
    have h2 : m.Coprime (n - m) := (Nat.coprime_sub_self_right hmn.le).2 hc
    rw [R1 _ _ (Nat.Coprime.mul_left hc h1), R1 _ _ h2, mul_comm]
  have S : ∀ i, (∀ m, 1 ≤ m → (m ≤ i ∨ m = 1) → m.Coprime n →
      scan n i ≤ rad m * rad (n - m)) ∧
      ∃ m, 1 ≤ m ∧ (m ≤ i ∨ m = 1) ∧ m.Coprime n ∧ scan n i = rad m * rad (n - m) := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, 1, le_rfl, Or.inr rfl, Nat.coprime_one_left n, ?_⟩
      · intro m h1 h2 _
        have : m = 1 := by omega
        subst this; simp [scan, rad1]
      · simp [scan, rad1]
    | succ i ih =>
      obtain ⟨ha, m0, hm1, hm2, hm3, hm4⟩ := ih
      by_cases hc : (i + 1).Coprime n
      · have hs : scan n (i + 1) = min (scan n i) (rad (i + 1) * rad (n - (i + 1))) :=
          if_pos hc
        refine ⟨?_, ?_⟩
        · intro m h1 h2 h3
          rw [hs]
          by_cases hm : m = i + 1
          · subst hm; exact min_le_right _ _
          · exact le_trans (min_le_left _ _) (ha m h1 (by omega) h3)
        · rcases min_choice (scan n i) (rad (i + 1) * rad (n - (i + 1))) with h | h
          · exact ⟨m0, hm1, by omega, hm3, by rw [hs, h, hm4]⟩
          · exact ⟨i + 1, by omega, Or.inl le_rfl, hc, by rw [hs, h]⟩
      · have hs : scan n (i + 1) = scan n i := if_neg hc
        refine ⟨?_, m0, hm1, by omega, hm3, by rw [hs, hm4]⟩
        intro m h1 h2 h3
        rw [hs]
        by_cases hm : m = i + 1
        · subst hm; exact absurd h3 hc
        · exact ha m h1 (by omega) h3
  unfold a147298
  obtain ⟨ha, m0, hm1, hm2, hm3, hm4⟩ := S (n / 2)
  have hm0n : m0 < n := by omega
  have mem : ∀ m, m ∈ splits n ↔ m < n ∧ 0 < m ∧ m.Coprime n := by
    intro m; simp only [splits, Finset.mem_filter, Finset.mem_range]
  apply le_antisymm
  · rw [hm4, ← R2 m0 hm0n hm3]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem m0).2 ⟨hm0n, hm1, hm3⟩))
  · apply Finset.le_min'
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hmn, hm0, hc⟩ := (mem m).1 hm
    rw [R2 m hmn hc]
    apply Nat.mul_le_mul_left
    by_cases hle : m ≤ n / 2
    · exact ha m hm0 (Or.inl hle) hc
    · have e : rad m * rad (n - m) = rad (n - m) * rad (n - (n - m)) := by
        rw [Nat.sub_sub_self hmn.le, mul_comm]
      rw [e]
      exact ha (n - m) (by omega) (Or.inl (by omega)) ((Nat.coprime_self_sub_left hmn.le).2 hc)
