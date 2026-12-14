import OMAStatements.S_oeis_a071286

namespace OMA.S_oeis_a071286

-- Moving forward n+1 insertion blocks shifts the input by one old period.
-- That shift is even, so it also preserves the separator rule.
theorem a {n : ℕ} (h : 0 < n) (old : ℕ → Symbol)
    (j : ∀ i, old (i + n * (n + 1)) = old i) (i : ℕ) :
    expandStream n old (i + (n + 1) * (n + 2)) = expandStream n old i := by
  have d (q r : ℕ) : (q + (n + 1)) * n + r = q * n + r + n * (n + 1) := by ring
  have e (q : ℕ) : (q + (n + 1) + 1) * n = (q + 1) * n + n * (n + 1) := by ring
  have f (q : ℕ) : (q + 1) * n + n * (n + 1) - 1 =
      ((q + 1) * n - 1) + n * (n + 1) := by
    have : 0 < (q + 1) * n := by positivity
    omega
  have g (j : ℕ) : (j + n * (n + 1)) % 2 = j % 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    omega
  simp only [expandStream, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega : 0 < n + 2), d, e, f, g, j]

theorem b : ∀ n i, peirce n (i + n * (n + 1)) = peirce n i
  | 0, _ => rfl
  | 1, i => by simp [peirce]
  | n + 2, i => a (by omega) _ (b (n + 1)) i

theorem c (n i : ℕ) :
    denominatorAt n (i + n * (n + 1) / 2) = denominatorAt n i := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold denominatorAt
  rw [show 2 * (i + n * (n + 1) / 2) = 2 * i + n * (n + 1) by omega, b]

end OMA.S_oeis_a071286

open OMA.S_oeis_a071286

theorem OMA.solution : type_of% @OMA.S_oeis_a071286.main := by
  intro i
  rw [← (show Function.Periodic (denominatorAt 5) 15 from c 5).map_mod_nat i]
  exact (by decide : ∀ r : Fin 15, denominatorAt 5 r =
      ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[r.val]!) ⟨i % 15, Nat.mod_lt _ (by decide)⟩

