import OMAStatements.S_oeis_a070931

-- Reduction oeis-a070931.R1 of A070931: Numbers k such that the smallest integer value >= 0 of the form x^3 - k^2 equals the smallest integer value >= 0 of the form x^2 - k^3
-- Credit: @LeoPeo1310
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Barker's generating function from the shape of the terms

Numerically the terms are `1, 64, 68, 120` and then exactly the sixth powers `t^6`, `t ≥ 3`
(checked for `k < 2 * 10^6`). For `t^6` both minima are `0`. If this is the whole sequence,
then `a n = (n - 2)^6` for `n ≥ 5`, a polynomial of degree six, which gives Barker's
generating function with denominator `(1 - x)^7` and the order-seven recurrence. Split:
* `H1` (the open core): a term `k ≥ 121` is a sixth power;
* `H2` (elementary): every sixth power `t^6`, `t ≥ 1`, is a term;
* `H3` (finite computation): below `121` the terms are exactly `1, 64, 68, 120`.
`main` proves the generating function and the recurrence from these three facts.
-/

namespace OMA.R_oeis_a070931_R1

open OMA.S_oeis_a070931 PowerSeries

/-- The open core: every term `k ≥ 121` is a perfect sixth power. -/
def H1 : Prop := ∀ k : ℕ, 121 ≤ k → OMA.S_oeis_a070931.P k → ∃ t : ℕ, k = t ^ 6

/-- Elementary: every sixth power `t^6` with `t ≥ 1` is a term (both minima vanish). -/
def H2 : Prop := ∀ t : ℕ, 1 ≤ t → OMA.S_oeis_a070931.P (t ^ 6)

/-- Finite computation: the terms below `121` are `1, 64, 68, 120`. -/
def H3 : Prop := ∀ k : ℕ, k < 121 →
    (OMA.S_oeis_a070931.P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120)

lemma charP (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) :
    OMA.S_oeis_a070931.P k ↔
      (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) ∨ ∃ t : ℕ, 3 ≤ t ∧ k = t ^ 6 := by
  by_cases hk : k < 121
  · rw [h3 k hk]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h
      · exfalso
        have : 3 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left ht 6
        omega
  · constructor
    · intro hP
      right
      obtain ⟨t, rfl⟩ := h1 k (by omega) hP
      refine ⟨t, ?_, rfl⟩
      by_contra ht
      have : t ^ 6 ≤ 2 ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    · rintro (h | ⟨t, ht, rfl⟩)
      · omega
      · exact h2 t (by omega)

lemma count_small (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ k, q k ↔ (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) ∨ ∃ t : ℕ, 3 ≤ t ∧ k = t ^ 6)
    (n : ℕ) (hn : n ≤ 729) :
    Nat.count q n = Nat.count (fun k => k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hq k]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact h
    · exfalso
      have : 3 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left ht 6
      omega
  · intro h; exact Or.inl h

lemma count_step (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ k, q k ↔ (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) ∨ ∃ t : ℕ, 3 ≤ t ∧ k = t ^ 6)
    (t : ℕ) (ht : 3 ≤ t) : Nat.count q ((t + 1) ^ 6) = Nat.count q (t ^ 6) + 1 := by
  have hlt : t ^ 6 < (t + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, (t + 1) ^ 6 = t ^ 6 + d := ⟨_, (Nat.add_sub_of_le hlt.le).symm⟩
  rw [hd, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range]
  have h729 : 729 ≤ t ^ 6 := by
    have : 3 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left ht 6
    simpa using this
  have : (Finset.range d).filter (fun j => q (t ^ 6 + j)) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hqj⟩
      rcases (hq _).1 hqj with h | ⟨s, hs, hse⟩
      · omega
      · have h1 : t ^ 6 ≤ s ^ 6 := by omega
        have h2 : s ^ 6 < (t + 1) ^ 6 := by omega
        have hts : t ≤ s := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
        have hst : s < t + 1 := (Nat.pow_lt_pow_iff_left (by norm_num)).1 h2
        have : s = t := by omega
        subst this
        omega
    · rintro rfl
      refine ⟨by omega, (hq _).2 (Or.inr ⟨t, ht, by simp⟩)⟩
  rw [this, Finset.card_singleton]

lemma count_pow (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ k, q k ↔ (k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) ∨ ∃ t : ℕ, 3 ≤ t ∧ k = t ^ 6)
    (m : ℕ) : Nat.count q ((m + 3) ^ 6) = m + 4 := by
  induction m with
  | zero =>
    rw [count_small q hq _ (by norm_num)]
    decide +kernel
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, count_step q hq (m + 3) (by omega), ih]

lemma mul_one_sub (f : ℕ → ℚ) :
    PowerSeries.mk f * (1 - PowerSeries.X) =
      PowerSeries.mk (fun n => f n - if n = 0 then 0 else f (n - 1)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_mul_X]

lemma mul_pow_one_sub (f : ℕ → ℚ) (k : ℕ) :
    PowerSeries.mk f * (1 - PowerSeries.X) ^ k =
      PowerSeries.mk ((fun g : ℕ → ℚ => fun n => g n - if n = 0 then 0 else g (n - 1))^[k] f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_one_sub, Function.iterate_succ_apply']

lemma coeff_ofNat_mul_X_pow (c : ℕ) [c.AtLeastTwo] (n k : ℕ) :
    PowerSeries.coeff n ((no_index (OfNat.ofNat c : PowerSeries ℚ)) * PowerSeries.X ^ k) =
      if n = k then (OfNat.ofNat c : ℚ) else 0 := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) c, PowerSeries.coeff_C_mul_X_pow]

lemma coeff_ofNat' (c : ℕ) [c.AtLeastTwo] (n : ℕ) :
    PowerSeries.coeff n (no_index (OfNat.ofNat c : PowerSeries ℚ)) = if n = 0 then (OfNat.ofNat c : ℚ) else 0 := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) c, PowerSeries.coeff_C]

lemma constantCoeff_ofNat' (c : ℕ) [c.AtLeastTwo] :
    PowerSeries.constantCoeff (no_index (OfNat.ofNat c : PowerSeries ℚ)) = (OfNat.ofNat c : ℚ) := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) c, PowerSeries.constantCoeff_C]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a070931.main := by
  intro h1 h2 h3
  classical
  have hP := charP h1 h2 h3
  have hA : ∀ m : ℕ, a (m + 5) = (m + 3) ^ 6 := by
    intro m
    have h := Nat.nth_count (p := OMA.S_oeis_a070931.P) (n := (m + 3) ^ 6)
      ((hP _).2 (Or.inr ⟨m + 3, by omega, rfl⟩))
    rw [count_pow _ hP m] at h
    simpa [a] using h
  have hsmall : ∀ n, n ≤ 729 → Nat.count OMA.S_oeis_a070931.P n =
      Nat.count (fun k => k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) n :=
    fun n hn => count_small _ hP n hn
  have hval : ∀ (n c : ℕ), c ≤ 729 → OMA.S_oeis_a070931.P c →
      Nat.count (fun k => k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120) c = n → a (n + 1) = c := by
    intro n c hc hPc hcnt
    have h := Nat.nth_count hPc
    rw [hsmall c hc, hcnt] at h
    simpa [a] using h
  have ha1 : a 1 = 1 := hval 0 1 (by norm_num) ((hP 1).2 (by norm_num)) (by decide)
  have ha2 : a 2 = 64 := hval 1 64 (by norm_num) ((hP 64).2 (by norm_num)) (by decide)
  have ha3 : a 3 = 68 := hval 2 68 (by norm_num) ((hP 68).2 (by norm_num)) (by decide)
  have ha4 : a 4 = 120 := hval 3 120 (by norm_num) ((hP 120).2 (by norm_num)) (by decide)
  have hge : ∀ n, 5 ≤ n → (a n : ℚ) = ((n : ℚ) - 2) ^ 6 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [hA m]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [mul_pow_one_sub]
    ext n
    rw [PowerSeries.coeff_mk]
    have ha5 : a 5 = 729 := by simpa using hA 0
    have ha6 : a 6 = 4096 := by simpa using hA 1
    have ha7 : a 7 = 15625 := by simpa using hA 2
    have ha8 : a 8 = 46656 := by simpa using hA 3
    have ha9 : a 9 = 117649 := by simpa using hA 4
    have ha10 : a 10 = 262144 := by simpa using hA 5
    have ha11 : a 11 = 531441 := by simpa using hA 6
    rcases lt_or_ge n 12 with hn | hn
    · interval_cases n <;>
        simp [Function.iterate_succ, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11,
          coeff_ofNat_mul_X_pow, coeff_ofNat', constantCoeff_ofNat', PowerSeries.coeff_X,
          mul_add, mul_sub] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have f5 : (a (m + 5) : ℚ) = ((m : ℚ) + 3) ^ 6 := by
        rw [hge (m + 5) (by omega)]; push_cast; ring
      have f6 : (a (m + 6) : ℚ) = ((m : ℚ) + 4) ^ 6 := by
        rw [hge (m + 6) (by omega)]; push_cast; ring
      have f7 : (a (m + 7) : ℚ) = ((m : ℚ) + 5) ^ 6 := by
        rw [hge (m + 7) (by omega)]; push_cast; ring
      have f8 : (a (m + 8) : ℚ) = ((m : ℚ) + 6) ^ 6 := by
        rw [hge (m + 8) (by omega)]; push_cast; ring
      have f9 : (a (m + 9) : ℚ) = ((m : ℚ) + 7) ^ 6 := by
        rw [hge (m + 9) (by omega)]; push_cast; ring
      have f10 : (a (m + 10) : ℚ) = ((m : ℚ) + 8) ^ 6 := by
        rw [hge (m + 10) (by omega)]; push_cast; ring
      have f11 : (a (m + 11) : ℚ) = ((m : ℚ) + 9) ^ 6 := by
        rw [hge (m + 11) (by omega)]; push_cast; ring
      have f12 : (a (m + 12) : ℚ) = ((m : ℚ) + 10) ^ 6 := by
        rw [hge (m + 12) (by omega)]; push_cast; ring
      simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
      simp [mul_add, mul_sub, coeff_ofNat_mul_X_pow, coeff_ofNat', PowerSeries.coeff_X]
      simp only [f5, f6, f7, f8, f9, f10, f11, f12]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have e : ∀ j, j ≤ 7 → ((a (m + 12 - j) : ℕ) : ℤ) = ((m : ℤ) + 10 - j) ^ 6 := by
      intro j hj
      have := hge (m + 12 - j) (by omega)
      have h' : ((a (m + 12 - j) : ℕ) : ℚ) = (((m : ℤ) + 10 - j) ^ 6 : ℤ) := by
        rw [this]; push_cast [show j ≤ m + 12 by omega]; ring
      exact_mod_cast h'
    have e0 := e 0 (by norm_num)
    simp only [Nat.sub_zero] at e0
    rw [e0, e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num),
      e 5 (by norm_num), e 6 (by norm_num), e 7 (by norm_num)]
    push_cast; ring

end OMA.R_oeis_a070931_R1
