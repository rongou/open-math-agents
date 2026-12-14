import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1

/-! On `B * q + c` with `B` even, a step of `T` depends only on `(B, c)` and has the parity of `c`, so iterating on
pairs gives both the iterate and the odd-step count of each class. -/

open Finset

def g (p : ℕ × ℕ) := if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

theorem t (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2) (q : ℕ) :
    ∀ i (p : ℕ × ℕ), (∀ j < i, 2 ∣ (g^[j] p).1) → T^[i] (p.1 * q + p.2) = (g^[i] p).1 * q + (g^[i] p).2
  | 0, _, _ => rfl
  | i + 1, (_, c), h => by
    obtain ⟨b, rfl⟩ := h 0 i.succ_pos
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← t T hT q i _ fun j _ => h (j + 1) (by omega)]
    congr 1
    have e : 2 * b * q = 2 * (b * q) := by ring
    have f : 3 * b * q = 3 * (b * q) := by ring
    rw [hT]
    simp only [g, e]
    split_ifs <;> simp only [show 2 * b / 2 = b by omega, show 3 * (2 * b) / 2 = 3 * b by omega, f] <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro n _ _ h
  obtain ⟨i, -, a, b, c, s⟩ : ∃ i < 20, (∀ j < i, 2 ∣ (g^[j] (256, n % 256)).1) ∧
      (g^[i] (256, n % 256)).1 ≤ 256 ∧ (g^[i] (256, n % 256)).2 < n % 256 ∧
      #{j ∈ range i | (g^[j] (256, n % 256)).2 % 2 = 1} ≤
        (256 - (g^[i] (256, n % 256)).1) * 8 + n % 256 - (g^[i] (256, n % 256)).2 := by
    generalize n % 256 = r at h ⊢; clear * - h; revert r; decide +kernel
  have k j (w : j ≤ i) := t _ (fun _ => rfl) (n / 256) j (256, n % 256) fun l _ => a l (by omega)
  simp only [Nat.div_add_mod] at k
  refine ⟨i, ?_⟩
  dsimp only
  rw [filter_congr (q := fun j => (g^[j] (256, n % 256)).2 % 2 = 1) fun j w => by
    have w := mem_range.1 w
    have := (a j w).mul_right (n / 256)
    rw [k j w.le]; omega, k i le_rfl]
  have := Nat.mul_le_mul_left (256 - (g^[i] (256, n % 256)).1) (show 8 ≤ n / 256 by omega)
  have : (256 - (g^[i] (256, n % 256)).1) * (n / 256) + (g^[i] (256, n % 256)).1 * (n / 256) = 256 * (n / 256) := by
    rw [← add_mul, Nat.sub_add_cancel b]
  omega
