import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Per class `n = 2^j q + r`: the first `j` iterates of `T` are linear in `q` with fixed parities,
so `s` is explicit and the inequality is linear in `n`. -/

open Finset

lemma OMA.E1135U.tE (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w) : T v = w := by
  rw [hT, if_pos (by omega)]; omega

lemma OMA.E1135U.tO (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w + 1) : T v = 3 * w + 2 := by
  rw [hT, if_neg (by omega)]; omega


lemma OMA.E1135U.c1_3 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16 = 3) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
  have e0 : T^[0] n = 16 * q + 3 := by simp; omega
  have e1 : T^[1] n = 24 * q + 5 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 16 * q + 3) (w := 8 * q + 1) (by ring)]; ring
  have e2 : T^[2] n = 36 * q + 8 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 24 * q + 5) (w := 12 * q + 2) (by ring)]; ring
  have e3 : T^[3] n = 18 * q + 4 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 36 * q + 8) (w := 18 * q + 4) (by ring)]
  have e4 : T^[4] n = 9 * q + 2 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 18 * q + 4) (w := 9 * q + 2) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  refine ⟨4, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs, e4]
  constructor <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ hr
  simp at hr
  exact OMA.E1135U.c1_3 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
