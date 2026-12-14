import OMAStatements.S_oeis_a092363
import Mathlib

namespace OMA.A092363Disproof

open OMA.S_oeis_a092363

theorem rootDistance_nonneg (n k : ℕ) : 0 ≤ rootDistance n k := by
  unfold rootDistance
  simp only
  apply le_min
  · have := Int.floor_le ((n : ℝ) ^ (1 / (k : ℝ)))
    linarith
  · have := Int.le_ceil ((n : ℝ) ^ (1 / (k : ℝ)))
    linarith

theorem rootDistance_sq (m : ℕ) : rootDistance (m ^ 2) 2 = 0 := by
  unfold rootDistance
  simp only
  have h : (((m ^ 2 : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ)) = (m : ℝ) := by
    rw [one_div]
    push_cast
    exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) (by norm_num)
  rw [h]
  simp

theorem a_sq (a : ℕ → ℕ) (hg : givesSequence a) (m : ℕ) (hm : 2 ≤ m) : a (m ^ 2) = 2 := by
  have hn : 2 ≤ m ^ 2 := by nlinarith
  obtain ⟨h2, -, hk⟩ := hg (m ^ 2) hn
  obtain ⟨hle, htie⟩ := hk 2 le_rfl hn
  have h0 := rootDistance_sq m
  have hnn := rootDistance_nonneg (m ^ 2) (a (m ^ 2))
  have heq : rootDistance (m ^ 2) 2 = rootDistance (m ^ 2) (a (m ^ 2)) := by linarith
  have := htie heq
  omega

end OMA.A092363Disproof

open OMA.A092363Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092363.main) := by
  rintro ⟨a, hg, ht⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / 2 < (a n : ℝ) / n :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hm : 2 ≤ N + 2 := by omega
  have hNle : N ≤ (N + 2) ^ 2 := by nlinarith
  have h1 := hN _ hNle
  rw [a_sq a hg (N + 2) hm] at h1
  have hpos : (0 : ℝ) < ((N + 2) ^ 2 : ℕ) := by positivity
  rw [lt_div_iff₀ hpos] at h1
  push_cast at h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith
