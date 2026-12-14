import OMAStatements.S_mo_193596
import Mathlib
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_193596.main := by
  rintro k a ⟨j₀, hj₀⟩ π _ hsum hst s
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j₀).ne'
  have hst' (x : _) : ∑ j, π (x - a j) = π x * k := by
    refine (div_eq_iff hk).mp (Eq.trans ?_ (hst x))
    simp_rw [card_filter, Nat.cast_sum, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]; congr 1; refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (x - a j)]
    · simp
    · intro r _ hr; simp [show r + (a j : ZMod 5) ≠ x from fun h => hr (eq_sub_of_add_eq h)]
    · simp
  obtain ⟨s₀, -, hmax⟩ := exists_max_image univ π univ_nonempty
  have hd : (a j₀ : ZMod 5) ≠ 0 := fun h0 => hj₀ ((CharP.cast_eq_zero_iff (ZMod 5) 5 _).mp h0)
  have iter (t : ℕ) : π (s₀ - t • (a j₀ : ZMod 5)) = π s₀ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [succ_nsmul, ← sub_sub]
      have he : ∑ j, π (s₀ - t • (a j₀ : ZMod 5) - a j) = ∑ _ : Fin k, π s₀ := by
        rw [hst', ih]; simp [mul_comm]
      exact (sum_eq_sum_iff_of_le fun i _ => hmax _ (mem_univ _)).mp he j₀ (mem_univ _)
  have hc (x : _) : π x = π s₀ := by
    obtain ⟨t, rfl⟩ := (by decide : ∀ d s₀ x : ZMod 5, d ≠ 0 → ∃ t : Fin 5, s₀ - t.1 • d = x) _ s₀ x hd
    exact iter t
  simp [hc] at hsum
  linarith [hc s]

