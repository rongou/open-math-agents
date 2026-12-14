import OMAStatements.S_oeis_a076218

-- A076218 and the repeated values of A055524. Apache-2.0.
-- Statement and first proof by agchua (#21374), previous shortening by usjpin (#55919).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12d6c2a44d4645e33ef0ae58e748b42de086f00d/proofs/oeis-a076218.lean
-- Shorter proof by science-prince. Invert both branches before counting indices.

open OMA.S_oeis_a076218

private lemma fiber (x t : ℕ) (ht : 3 ≤ t) :
    A055524 t = x + 1 ↔ t ^ 2 = 4 * x ∨ t ^ 2 = 2 * x + 1 := by
  rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
  · have E : A055524 (2 * u) = u ^ 2 + 1 := by
      apply IsGreatest.csSup_eq
      constructor
      · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
        exact ⟨w * (w + 2), Nat.mul_pos (by omega) (by omega), by ring⟩
      · rw [mem_upperBounds]
        rintro c ⟨b, hb, e⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ c by nlinarith)
        -- For an even leg the gap cannot be one.
        cases d with
        | zero => ring_nf at e; omega
        | succ d => nlinarith
    rw [E]
    ring_nf
    omega
  · have O : A055524 (2 * u + 1) = 2 * u ^ 2 + 2 * u + 1 := by
      apply IsGreatest.csSup_eq
      constructor
      · exact ⟨2 * u ^ 2 + 2 * u, by omega, by ring⟩
      · rw [mem_upperBounds]
        rintro c ⟨b, hb, e⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ c by nlinarith)
        nlinarith
    rw [O]
    ring_nf
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a076218.main := by
  rintro (_ | x) hx
  · omega
  rw [IsTerm, show 2 * (↑(x + 1 : ℕ) : ℤ) ^ 2 - 3 * ↑(x + 1 : ℕ) + 1 =
      ↑(x * (2 * x + 1)) by push_cast; ring, Int.isSquare_natCast_iff, isSquare_iff_exists_sq]
  have inj (a b : ℕ) : a ^ 2 = b ^ 2 ↔ a = b := (Nat.pow_left_injective (by decide : 2 ≠ 0)).eq_iff
  constructor
  · intro h
    obtain ⟨a, b, ne, S⟩ := Set.ncard_eq_two.mp h
    have F (t : ℕ) (ht : t ∈ ({a, b} : Set ℕ)) : t ^ 2 = 4 * x ∨ t ^ 2 = 2 * x + 1 := by
      rw [← S] at ht
      exact (fiber x t ht.1).mp ht.2
    have both (p q : ℕ) (hp : p ^ 2 = 4 * x) (hq : q ^ 2 = 2 * x + 1) :
        ∃ n : ℕ, x * (2 * x + 1) = n ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ 2 by omega)
      exact ⟨k * q, by rw [mul_pow, hq, show k ^ 2 = x by nlinarith]⟩
    rcases F a (by simp) with ha | ha <;> rcases F b (by simp) with hb | hb
    · exact (ne ((inj a b).mp (ha.trans hb.symm))).elim
    · exact both a b ha hb
    · exact both b a hb ha
    · exact (ne ((inj a b).mp (ha.trans hb.symm))).elim
  · rintro ⟨s, hs⟩
    have cop : x.Coprime (2 * x + 1) := (Nat.coprime_mul_right_add_right x 1 2).2 (by simp)
    have root {a b : ℕ} (h : a.Coprime b) (e : a * b = s ^ 2) : ∃ d : ℕ, a = d ^ 2 :=
      exists_eq_pow_of_mul_eq_pow (by rw [isUnit_iff_eq_one]; exact h.gcd_eq_one) e
    obtain ⟨k, hk⟩ := root cop hs
    obtain ⟨m, hm⟩ := root cop.symm ((mul_comm _ _).trans hs)
    have he : (2 * k) ^ 2 = 4 * x := by rw [hk]; ring
    have hm3 : 3 ≤ m := by
      by_contra! h
      interval_cases m <;> norm_num at hm <;> omega
    have hk3 : 3 ≤ 2 * k := by
      by_contra! h
      have hk2 := Nat.pow_le_pow_left (show 2 * k ≤ 2 by omega) 2
      have := Nat.pow_le_pow_left hm3 2
      omega
    have ne : 2 * k ≠ m := by intro e; rw [e] at he; omega
    have S : {t : ℕ | 3 ≤ t ∧ A055524 t = x + 1} = {2 * k, m} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases ht : 3 ≤ t
      · rw [fiber x t ht, ← he, hm, inj, inj]
        tauto
      · omega
    rw [S]
    exact Set.ncard_pair ne
