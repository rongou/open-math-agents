import OMAReductions.R_oeis_a073341_R1

open OMA.S_oeis_a073341

lemma L (a : ℕ) : ∀ b, 0 < a → Odd b → ∃ k : ℕ, ∃ m : ℤ, step^[k] (((a * b + 1 : ℕ) : ℚ) / 2) = m := by
  induction a using Nat.strong_induction_on with | h a ih => ?_
  intro b ha hb
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · obtain ⟨k, m, hm⟩ := ih c (by omega) (b * (2*c*b+3)) (by omega) (hb.mul ⟨c*b+1, by ring⟩)
    refine ⟨k+1, m, ?_⟩
    rw [Function.iterate_succ_apply, step, show ⌈(((2*c*b+1 : ℕ) : ℚ))/2⌉ = c*b+1 from Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)]
    convert hm using 2; push_cast; ring
  · obtain ⟨e, rfl⟩ := hb
    exact ⟨0, 2*c*e+c+e+1, by push_cast; simp; ring⟩

theorem OMA.solution : OMA.R_oeis_a073341_R1.H3 := by
  intro n hn hr
  obtain ⟨q, rfl⟩ : ∃ q, n = 4*q+2 := ⟨n/4, by omega⟩
  obtain ⟨k, m, hm⟩ := L (8*q*q + 13*q + 4) 1 (by omega) odd_one
  refine ⟨k+1, m, ?_⟩
  rw [Function.iterate_succ_apply, step, show ⌈(2*((4*q+2:ℕ):ℚ)+1)/4⌉ = 2*q+2 from Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)]
  convert hm using 2; push_cast; ring
