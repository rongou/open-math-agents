import FormalConjectures.ErdosProblems.«441»

/-! Erdős' construction, also used by @philipsaint and @jacklarmer in the preceding proof.
Enumerate the even elements first and then the odd elements. For each label a, a or a/2
is at most the square-root cutoff, so the product of two such indices times two is a
common multiple. -/

open Erdos441 Finset in
theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.lower_bound := by
  use 3
  intro N
  let k := Nat.sqrt (N / 8)
  let f (i : ℕ) := if i < 2 * k then 2 * (i + 1) else 2 * (i - 2 * k) + 1
  let S := (range (3 * k)).image f
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    split_ifs at h <;> omega
  have pick {a} (ha : a ∈ S) : ∃ i, 0 < i ∧ i ≤ 2 * k ∧ a ∣ 2 * i := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hj := mem_range.mp hj
    unfold f
    split
    · refine ⟨j + 1, ?_, ?_, dvd_rfl⟩ <;> omega
    · refine ⟨_, ?_, ?_, dvd_mul_left ..⟩ <;> omega
  have pair a (ha : a ∈ S) b (hb : b ∈ S) : 1 ≤ a ∧ a.lcm b ≤ N := by
    obtain ⟨i, hi, hiu, hai⟩ := pick ha
    obtain ⟨j, hj, hju, hbj⟩ := pick hb
    refine ⟨Nat.pos_of_dvd_of_pos hai (by positivity), ?_⟩
    have := Nat.le_of_dvd (by positivity)
      (Nat.lcm_dvd (hai.mul_right j) (mul_right_comm 2 j i ▸ hbj.mul_right i))
    nlinarith [Nat.mul_le_mul hiu hju, Nat.sqrt_le (N / 8), Nat.div_mul_le_self N 8]
  have hg : 3 * k ≤ g N := by
    rw [← card_range (3 * k), ← card_image_of_injective _ hf]
    apply le_csSup
    · exact ⟨N, by rintro k ⟨A, hA, -, rfl⟩; simpa using card_le_card hA⟩
    · exact ⟨S, fun a ha => by simpa using pair a ha a ha,
        fun a ha b hb => (pair a ha b hb).2, rfl⟩
  have hs : √(9 / 8 * (N : ℝ)) ≤ 3 * ((k : ℝ) + 1) := by
    have hn := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_sqrt (N / 8))
    rw [Real.sqrt_le_left (by positivity)]
    rify at hn
    nlinarith
  rify at hg
  linarith
