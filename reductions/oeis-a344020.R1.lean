import OMAStatements.S_oeis_a344020

namespace OMA.R_oeis_a344020_R1

open OMA.S_oeis_a344020

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (a n).Prime ∧ a n % 4 = 1 ∧
      IsSquare (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod (a n))) ∧
      (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod (a n))) ≠ 0

def H2 : Prop :=
  ∀ n p : ℕ, 2 ≤ n →
    IsLeast {q : ℕ | q.Prime ∧ q % 4 = 1 ∧
      IsSquare (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ∧
      (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ≠ 0} p →
    ∃ S ⊆ Finset.range (n - 1),
      p ∣ (∏ j ∈ S, a (j + 1)) ^ 2 + (∏ j ∈ Finset.range (n - 1) \ S, a (j + 1)) ^ 2

theorem length_seqList (k : ℕ) : (seqList k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList, ih]

theorem getD_seqList_of_le {j k : ℕ} (h : j ≤ k) : (seqList k).getD j 0 = a (j + 1) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · rw [seqList, List.getD_append _ _ _ _ (by rw [length_seqList]; exact hj)]
      exact ih (by omega)
    · obtain rfl : j = k + 1 := by omega
      simp [a]

theorem a_add_two (m : ℕ) : a (m + 2) = next (seqList m) := by
  have h : m + 2 - 1 = m + 1 := by omega
  simp only [a, h]
  rw [seqList, List.getD_append_right _ _ _ _ (by rw [length_seqList])]
  simp [length_seqList]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344020.main := by
  intro h1 h2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set s : Set ℕ := {q : ℕ | q.Prime ∧ q % 4 = 1 ∧
      IsSquare (((∏ i ∈ Finset.Icc 2 (m + 2 - 1), a i : ℕ) : ZMod q)) ∧
      (((∏ i ∈ Finset.Icc 2 (m + 2 - 1), a i : ℕ) : ZMod q)) ≠ 0} with hs
  have hmem : a (m + 2) ∈ s := h1 (m + 2) hn
  have hne : s.Nonempty := ⟨_, hmem⟩
  have hleast : IsLeast s (sInf s) := ⟨Nat.sInf_mem hne, fun q hq => Nat.sInf_le hq⟩
  refine ⟨sInf s, hleast, ?_⟩
  obtain ⟨S, hS, hdvd⟩ := h2 (m + 2) (sInf s) hn hleast
  have hp2 : 2 ≤ sInf s := (Nat.sInf_mem hne).1.two_le
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm] at hS hdvd
  have hS' : ∀ i ∈ S, (seqList m).getD i 0 = a (i + 1) := fun i hi =>
    getD_seqList_of_le (by have := hS hi; rw [Finset.mem_range] at this; omega)
  have hT' : ∀ i ∈ Finset.range (m + 1) \ S, (seqList m).getD i 0 = a (i + 1) := fun i hi =>
    getD_seqList_of_le (by rw [Finset.mem_sdiff, Finset.mem_range] at hi; omega)
  have e1 : (∏ i ∈ S, ((seqList m).getD i 0) ^ 2) = (∏ i ∈ S, a (i + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => by rw [hS' i hi])
  have e2 : (∏ i ∈ Finset.range (m + 1) \ S, ((seqList m).getD i 0) ^ 2) =
      (∏ i ∈ Finset.range (m + 1) \ S, a (i + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => by rw [hT' i hi])
  apply le_antisymm
  · rw [a_add_two]
    have hSmem : S ∈ (Finset.range (seqList m).length).powerset := by
      rw [Finset.mem_powerset, length_seqList]
      exact hS
    refine (Finset.fold_min_le _).mpr (Or.inr ⟨S, hSmem, ?_⟩)
    apply Nat.minFac_le_of_dvd hp2
    rw [length_seqList, e1, e2]
    exact hdvd
  · exact Nat.sInf_le hmem

end OMA.R_oeis_a344020_R1
