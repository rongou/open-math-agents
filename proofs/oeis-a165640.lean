import OMAStatements.S_oeis_a165640
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A165640Proof
open OMA.S_oeis_a165640

/-- The admissible multiplicities `z` of the value 3. -/
def T (n : ℕ) : Finset ℕ :=
  (Finset.range ((2 * n + 3) / 5 + 1)).filter (fun z => z % 3 = n % 3 ∧ 3 ≤ n + 2 * z)

lemma mem_S (n x y z : ℕ) : (x, y, z) ∈ S n ↔
    (x < n + 1 ∧ y < n + 1 ∧ z < n + 1) ∧ x + y + z = n ∧ (y : ℤ) + 3 * z - 2 * x = 3 := by
  unfold S
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]

lemma card_S (n : ℕ) : (S n).card = (T n).card := by
  apply Finset.card_bij (fun t _ => t.2.2)
  · rintro ⟨x, y, z⟩ h
    rw [mem_S] at h
    obtain ⟨⟨hx, hy, hz⟩, h1, h2⟩ := h
    simp only [T, Finset.mem_filter, Finset.mem_range]
    omega
  · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' hzz
    rw [mem_S] at h h'
    simp only at hzz
    obtain ⟨_, h1, h2⟩ := h
    obtain ⟨_, h1', h2'⟩ := h'
    have ex : x = x' := by omega
    have ey : y = y' := by omega
    rw [ex, ey, hzz]
  · intro z hz
    simp only [T, Finset.mem_filter, Finset.mem_range] at hz
    refine ⟨((n + 2 * z - 3) / 3, (2 * n + 3 - 5 * z) / 3, z), ?_, rfl⟩
    rw [mem_S]
    refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩

lemma count_mod (v b : ℕ) : ((Finset.range b).filter (fun z => z % 3 = v % 3)).card =
    b / 3 + if v % 3 < b % 3 then 1 else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : b % 3 = v % 3
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · rw [if_neg h, ih]
      split_ifs <;> omega

lemma card_T (n : ℕ) (hn : 3 ≤ n) : (T n).card =
    ((2 * n + 3) / 5 + 1) / 3 + if n % 3 < ((2 * n + 3) / 5 + 1) % 3 then 1 else 0 := by
  have h : T n = (Finset.range ((2 * n + 3) / 5 + 1)).filter (fun z => z % 3 = n % 3) := by
    unfold T
    apply Finset.filter_congr
    intro z _
    constructor
    · intro hz
      exact hz.1
    · intro hz
      exact ⟨hz, by omega⟩
  rw [h, count_mod]

lemma card_T1 : (T 1).card = 1 := by decide
lemma card_T2 : (T 2).card = 0 := by decide

end A165640Proof

open OMA.S_oeis_a165640 A165640Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a165640.main := by
  intro n hn
  unfold a
  rw [card_S]
  by_cases h3 : 3 ≤ n
  · rw [card_T n h3]
    obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 15 ∧ n = 15 * q + r :=
      ⟨n / 15, n % 15, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 15).symm⟩
    subst hq
    interval_cases r <;> split_ifs <;> omega
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · rw [card_T1]
      norm_num
    · rw [card_T2]
      norm_num
