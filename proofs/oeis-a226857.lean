import OMAStatements.S_oeis_a226857
import Mathlib

open Nat

open OMA.S_oeis_a226857

-- Adapted from the accepted proof in PR #36410. Share the shift identities
-- and use the value itself as its index throughout the initial segment.
lemma a226857_shifts (u : ℕ) :
    fib (u + 2) = fib u + fib (u + 1) ∧
    fib (u + 3) = fib (u + 1) + fib (u + 2) ∧
    fib (u + 4) = fib (u + 2) + fib (u + 3) ∧
    fib (u + 5) = fib (u + 3) + fib (u + 4) :=
  ⟨fib_add_two, fib_add_two, fib_add_two, fib_add_two⟩

-- Vajda identity with n = 4: F(a+4) F(b+4) = 3 F(a+b+4) + F(a) F(b).
theorem a226857_vajda (a b : ℕ) :
    fib (a + 4) * fib (b + 4) = 3 * fib (a + b + 4) + fib a * fib b := by
  have h : fib (a + b + 4) =
      fib (a + 2) * fib (b + 1) + fib (a + 3) * fib (b + 2) := by
    have := fib_add (a + 2) (b + 1)
    rw [show a + 2 + (b + 1) + 1 = a + b + 4 by ring] at this
    exact this
  obtain ⟨e2a,e3a,e4a,_⟩ := a226857_shifts a
  obtain ⟨e2b,e3b,e4b,_⟩ := a226857_shifts b
  rw [h, e4a, e4b, e3a, e3b, e2a, e2b]
  ring

-- No sum of two Fibonacci numbers lies strictly between F(u+4)+F(u) and F(u+4)+F(u+1).
theorem a226857_gap (u a b N : ℕ) (hba : b ≤ a)
    (hlo : fib (u + 4) + fib u < N) (hhi : N < fib (u + 4) + fib (u + 1)) :
    fib a + fib b ≠ N := by
  intro hN
  obtain ⟨f2,f3,f4,f5⟩ := a226857_shifts u
  rcases lt_or_ge a (u + 4) with ha | ha
  · rcases lt_or_ge b (u + 3) with hb | hb
    · have m1 := fib_mono (show a ≤ u + 3 by omega)
      have m2 := fib_mono (show b ≤ u + 2 by omega)
      omega
    · have ea : a = u + 3 := by omega
      have eb : b = u + 3 := by omega
      rw [ea, eb] at hN
      omega
  · rcases lt_or_ge a (u + 5) with ha' | ha'
    · have ea : a = u + 4 := by omega
      rw [ea] at hN
      rcases lt_or_ge b (u + 1) with hb | hb
      · have m1 := fib_mono (show b ≤ u by omega)
        omega
      · have m1 := fib_mono hb
        omega
    · have m1 := fib_mono ha'
      omega

theorem a226857_notsum (i j a b : ℕ) (hi : 5 ≤ i) (hj : 5 ≤ j) :
    fib i * fib j ≠ fib a + fib b := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 4 := ⟨i - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 4 := ⟨j - 4, by omega⟩
  have hv := a226857_vajda p q
  have hp : 0 < fib p := Nat.fib_pos.mpr (by omega)
  have hq : 0 < fib q := Nat.fib_pos.mpr (by omega)
  have hpq : 0 < fib p * fib q := mul_pos hp hq
  have hadd := fib_add p q
  have hp1 : 0 < fib (p + 1) := Nat.fib_pos.mpr (by omega)
  have hq1 : 0 < fib (q + 1) := Nat.fib_pos.mpr (by omega)
  have hpq1 : 0 < fib (p + 1) * fib (q + 1) := mul_pos hp1 hq1
  obtain ⟨g2,g3,g4,g5⟩ := a226857_shifts (p + q)
  have g6 : fib (p + q + 2 + 4) = fib (p + q + 4) + fib (p + q + 5) :=
    fib_add_two
  have g7 : fib (p + q + 2 + 1) = fib (p + q + 3) := rfl
  intro h
  rcases le_total b a with hab | hab
  · exact a226857_gap (p + q + 2) a b (fib (p + 4) * fib (q + 4)) hab
      (by omega) (by omega) h.symm
  · exact a226857_gap (p + q + 2) b a (fib (p + 4) * fib (q + 4)) hab
      (by omega) (by omega) (by omega)

theorem a226857_three (k : ℕ) : ∃ x y : ℕ, fib x + fib y = 3 * fib k := by
  match k with
  | 0 => exact ⟨0, 0, by simp⟩
  | 1 => exact ⟨4, 0, by decide⟩
  | r + 2 =>
    refine ⟨r + 4, r, ?_⟩
    obtain ⟨e2,e3,e4,_⟩ := a226857_shifts r
    omega

theorem a226857_good_of (m : ℕ)
    (h : ∃ k, m = fib k ∨ m = 2 * fib k ∨ m = 3 * fib k) : good m := by
  obtain ⟨k, hk | hk | hk⟩ := h
  · refine ⟨⟨fib k, 0, ⟨k, rfl⟩, ⟨0, rfl⟩, by rw [hk, add_zero]⟩,
      ⟨fib k, 1, ⟨k, rfl⟩, ⟨1, rfl⟩, by rw [hk, mul_one]⟩⟩
  · refine ⟨⟨fib k, fib k, ⟨k, rfl⟩, ⟨k, rfl⟩, by rw [hk]; ring⟩,
      ⟨2, fib k, ⟨3, by decide⟩, ⟨k, rfl⟩, by rw [hk]⟩⟩
  · obtain ⟨x, y, hxy⟩ := a226857_three k
    refine ⟨⟨fib x, fib y, ⟨x, rfl⟩, ⟨y, rfl⟩, by rw [hk, hxy]⟩,
      ⟨3, fib k, ⟨4, by decide⟩, ⟨k, rfl⟩, by rw [hk]⟩⟩

theorem a226857_of_good (m : ℕ) (h : good m) :
    ∃ k, m = fib k ∨ m = 2 * fib k ∨ m = 3 * fib k := by
  obtain ⟨⟨a, b, ⟨ia, rfl⟩, ⟨ib, rfl⟩, hab⟩, ⟨c, d, ⟨ic, rfl⟩, ⟨jd, rfl⟩, hcd⟩⟩ := h
  have small (i j : ℕ) (hi : i < 5) (he : fib i * fib j = m) :
      ∃ k, m = fib k ∨ m = 2 * fib k ∨ m = 3 * fib k := by
    interval_cases i
    · exact ⟨0, Or.inl (by rw [← he]; simp)⟩
    · exact ⟨j, Or.inl (by rw [← he]; simp)⟩
    · exact ⟨j, Or.inl (by rw [← he, show fib 2 = 1 by decide, one_mul])⟩
    · exact ⟨j, Or.inr (Or.inl (by rw [← he, show fib 3 = 2 by decide]))⟩
    · exact ⟨j, Or.inr (Or.inr (by rw [← he, show fib 4 = 3 by decide]))⟩
  by_cases hi : ic < 5
  · exact small ic jd hi hcd
  by_cases hj : jd < 5
  · exact small jd ic hj (by simpa [mul_comm] using hcd)
  exact absurd (hcd.trans hab.symm) (a226857_notsum ic jd ia ib (by omega) (by omega))

-- The explicit enumeration (0-based index).
def a226857_f (k : ℕ) : ℕ :=
  if k < 6 then k
  else if k % 3 = 0 then 2 * fib (k / 3 + 2)
  else if k % 3 = 1 then fib (k / 3 + 4)
  else 3 * fib (k / 3 + 2)

theorem a226857_f_small (k : ℕ) (hk : k < 6) : a226857_f k = k := by
  rw [a226857_f, if_pos hk]

theorem a226857_f0 (m : ℕ) (hm : 2 ≤ m) : a226857_f (3 * m) = 2 * fib (m + 2) := by
  rw [a226857_f, if_neg (show ¬ (3 * m < 6) by omega), if_pos (show 3 * m % 3 = 0 by omega),
    show 3 * m / 3 = m by omega]

theorem a226857_f1 (m : ℕ) (hm : 2 ≤ m) : a226857_f (3 * m + 1) = fib (m + 4) := by
  rw [a226857_f, if_neg (show ¬ (3 * m + 1 < 6) by omega),
    if_neg (show ¬ ((3 * m + 1) % 3 = 0) by omega), if_pos (show (3 * m + 1) % 3 = 1 by omega),
    show (3 * m + 1) / 3 = m by omega]

theorem a226857_f2 (m : ℕ) (hm : 2 ≤ m) : a226857_f (3 * m + 2) = 3 * fib (m + 2) := by
  rw [a226857_f, if_neg (show ¬ (3 * m + 2 < 6) by omega),
    if_neg (show ¬ ((3 * m + 2) % 3 = 0) by omega), if_neg (show ¬ ((3 * m + 2) % 3 = 1) by omega),
    show (3 * m + 2) / 3 = m by omega]

theorem a226857_f_mono : StrictMono a226857_f := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases lt_or_ge k 6 with hk | hk
  · interval_cases k <;> decide +kernel
  · obtain ⟨m, hm, h | h | h⟩ : ∃ m, 2 ≤ m ∧ (k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2) :=
      ⟨k / 3, by omega, by omega⟩
    all_goals
      obtain ⟨e2,e3,e4,_⟩ := a226857_shifts m
      have l1 : fib m < fib (m + 1) := fib_lt_fib_succ hm
      have l0 : 0 < fib m := Nat.fib_pos.mpr (by omega)
    · rw [h, a226857_f0 m hm, a226857_f1 m hm]
      omega
    · rw [h, a226857_f1 m hm, show 3 * m + 1 + 1 = 3 * m + 2 by ring, a226857_f2 m hm]
      omega
    · have h3 : a226857_f (3 * (m + 1)) = 2 * fib (m + 3) := a226857_f0 (m + 1) (by omega)
      rw [h, a226857_f2 m hm, show 3 * m + 2 + 1 = 3 * (m + 1) by ring, h3]
      omega

theorem a226857_f_good (k : ℕ) : good (a226857_f k) := by
  apply a226857_good_of
  rcases lt_or_ge k 6 with hk | hk
  · rw [a226857_f_small k hk]
    interval_cases k
    · exact ⟨0, Or.inl (by decide)⟩
    · exact ⟨1, Or.inl (by decide)⟩
    · exact ⟨3, Or.inl (by decide)⟩
    · exact ⟨4, Or.inl (by decide)⟩
    · exact ⟨3, Or.inr (Or.inl (by decide))⟩
    · exact ⟨5, Or.inl (by decide)⟩
  · obtain ⟨m, hm, h | h | h⟩ : ∃ m, 2 ≤ m ∧ (k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2) :=
      ⟨k / 3, by omega, by omega⟩
    · exact ⟨m + 2, Or.inr (Or.inl (by rw [h, a226857_f0 m hm]))⟩
    · exact ⟨m + 4, Or.inl (by rw [h, a226857_f1 m hm])⟩
    · exact ⟨m + 2, Or.inr (Or.inr (by rw [h, a226857_f2 m hm]))⟩

theorem a226857_f_surj (v : ℕ) (hv : good v) : ∃ k, a226857_f k = v := by
  obtain ⟨n, hn | hn | hn⟩ := a226857_of_good v hv
  · rcases lt_or_ge n 6 with h6 | h6
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact ⟨3 * m + 1, by rw [hn, a226857_f1 m (by omega)]⟩
  · rcases lt_or_ge n 4 with h4 | h4
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact ⟨3 * m, by rw [hn, a226857_f0 m (by omega)]⟩
  · rcases lt_or_ge n 4 with h4 | h4
    · refine ⟨v, ?_⟩
      rw [hn]
      interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact ⟨3 * m + 2, by rw [hn, a226857_f2 m (by omega)]⟩

theorem a226857_nth (k : ℕ) : nth good k = a226857_f k := by
  have hinf : (Set.ofPred good).Infinite :=
    Set.infinite_of_injective_forall_mem a226857_f_mono.injective a226857_f_good
  have hS : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred good), n < hf.toFinset.card } :=
    fun n => Set.mem_ofPred.mpr (fun hf => absurd hf hinf)
  refine (eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn a226857_f ?_ ?_ ?_ (hS k)).symm
  · intro v hv
    obtain ⟨j, hj⟩ := a226857_f_surj v hv
    exact ⟨j, hS j, hj⟩
  · intro j _
    exact a226857_f_good j
  · exact a226857_f_mono.strictMonoOn _

theorem a226857_f_rec (K : ℕ) (hK : 12 ≤ K) :
    a226857_f K = a226857_f (K - 3) + a226857_f (K - 6) := by
  -- Subtracting 3 and 6 preserves the branch and lowers the Fibonacci index.
  simp only [a226857_f, if_neg (show ¬ K < 6 by omega),
    if_neg (show ¬ K - 3 < 6 by omega), if_neg (show ¬ K - 6 < 6 by omega),
    show (K - 3) % 3 = K % 3 by omega, show (K - 6) % 3 = K % 3 by omega,
    show K / 3 = (K - 6) / 3 + 2 by omega, show (K - 3) / 3 = (K - 6) / 3 + 1 by omega]
  split_ifs <;> rw [fib_add_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a226857.main := by
  intro n hn
  unfold term
  rw [a226857_nth, a226857_nth, a226857_nth, a226857_f_rec (n - 1) (by omega),
    show n - 1 - 3 = n - 3 - 1 by omega, show n - 1 - 6 = n - 6 - 1 by omega]
