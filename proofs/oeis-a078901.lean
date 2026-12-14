import OMAStatements.S_oeis_a078901

open OMA.S_oeis_a078901

private theorem c (k m n : ℕ) (a : m < n) :
    Nat.Coprime (genFermat k m) (genFermat k n) := by
  by_contra b
  obtain ⟨p, d, e, f⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
  have : Fact p.Prime := ⟨d⟩
  have g : (2 : ZMod p) ≠ 0 := by
    intro h
    have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have i := Nat.le_of_dvd (by decide : 0 < 2) h
    have j := d.two_le
    have l : p = 2 := by omega
    rw [l, ← even_iff_two_dvd, genFermat, Nat.even_add',
      Nat.odd_pow_iff (by positivity), Nat.odd_pow_iff (by positivity),
      Nat.odd_add_one] at e
    tauto
  have o (i : ℕ) (h : p ∣ genFermat k i) :
      ((k : ZMod p) + 1) ^ (2 ^ i) + (k : ZMod p) ^ (2 ^ i) = 0 := by
    simpa [genFermat] using (ZMod.natCast_eq_zero_iff _ _).2 h
  have q := o m e
  have r := o n f
  have s : (k : ZMod p) ≠ 0 := by
    intro h
    simp [h] at q
  have t := eq_neg_of_add_eq_zero_left q
  obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
  have u : ((k : ZMod p) + 1) ^ (2 ^ (m + 1 + d)) =
      (k : ZMod p) ^ (2 ^ (m + 1 + d)) := by
    simp only [pow_add 2 (m + 1) d, pow_succ 2 m, pow_mul, t, even_two.neg_pow]
  rw [u, ← two_mul] at r
  exact (mul_ne_zero g (pow_ne_zero _ s)) r

theorem OMA.solution : type_of% @OMA.S_oeis_a078901.main := by
  constructor
  · intro k _ m n _ _ h
    rcases lt_or_gt_of_ne h with w | x
    · exact c k m n w
    · exact (c k n m x).symm
  · refine ⟨113, 2, by decide, by decide, ?_⟩
    intro h
    have v := h 17 (by decide : 17 * 17 ∣ genFermat 113 2)
    norm_num at v

