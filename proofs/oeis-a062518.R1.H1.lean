import OMAReductions.R_oeis_a062518_R1
import Mathlib

/-! For each listed pair `(b, e₀)` the kernel shows that some decimal digit is missing from
`b ^ e₀` (a full scan of its digits), and that for `e₀ < e ≤ 1000` every digit occurs in `b ^ e`
(a scan of the low digits until each digit is found). For the five bases `10 m` it uses
`(10 m) ^ e = 10 ^ e m ^ e`, whose trailing zeros supply the digit `0`. -/

namespace OMA.Helpers.A062518H1

open OMA.S_oeis_a062518

/-- Scan the decimal digits of `u` from the right (fuel `f`) for the digit `d`. -/
def hd (f d : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih u => cond (Nat.beq u 0) false (cond (Nat.beq (u % 10) d) true (ih (u / 10)))) f

/-- Scan all decimal digits of `u` (fuel `f`); `true` means the digit `d` does not occur. -/
def nd (f d : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih u => cond (Nat.beq u 0) true (!Nat.beq (u % 10) d && ih (u / 10))) f

/-- The digits `1, ..., 9` all occur among the low decimal digits of `x`. -/
def pan9 (x : ℕ) : Bool :=
  hd 200 1 x && hd 200 2 x && hd 200 3 x && hd 200 4 x && hd 200 5 x && hd 200 6 x &&
    hd 200 7 x && hd 200 8 x && hd 200 9 x

/-- All ten digits occur among the low decimal digits of `x`. -/
def pan (x : ℕ) : Bool := hd 200 0 x && pan9 x

/-- Some decimal digit is missing from `x`. -/
def npan (x : ℕ) : Bool :=
  nd 2000 0 x || nd 2000 1 x || nd 2000 2 x || nd 2000 3 x || nd 2000 4 x || nd 2000 5 x ||
    nd 2000 6 x || nd 2000 7 x || nd 2000 8 x || nd 2000 9 x

/-- Check `P (b ^ e)` for `k` consecutive exponents, starting from `x = b ^ e`. -/
def wk (b : ℕ) (P : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih x => P x && ih (x * b)) k

/-- The check for one listed pair. -/
def check (q : ℕ × ℕ) : Bool :=
  npan (q.1 ^ q.2) &&
    cond (Nat.beq (q.1 % 10) 0)
      (Nat.blt 0 (q.1 / 10) && wk (q.1 / 10) pan9 (1000 - q.2) ((q.1 / 10) ^ (q.2 + 1)))
      (wk q.1 pan (1000 - q.2) (q.1 ^ (q.2 + 1)))

/-- Pairs, part 0. -/
def D0 : List (ℕ × ℕ) := [(2, 168), (3, 106), (4, 84), (5, 65), (6, 64)]

/-- Pairs, part 1. -/
def D1 : List (ℕ × ℕ) := [(7, 61), (8, 56), (9, 53), (11, 41), (12, 51)]

/-- Pairs, part 2. -/
def D2 : List (ℕ × ℕ) := [(13, 37), (14, 34), (15, 34), (16, 42), (17, 27)]

/-- Pairs, part 3. -/
def D3 : List (ℕ × ℕ) := [(18, 25), (19, 44), (20, 168), (21, 29), (22, 24)]

/-- Pairs, part 4. -/
def D4 : List (ℕ × ℕ) := [(23, 50), (24, 23), (25, 29), (26, 31), (27, 28)]

/-- Pairs, part 5. -/
def D5 : List (ℕ × ℕ) := [(28, 28), (29, 45), (30, 106), (31, 28), (32, 18)]

/-- Pairs, part 6. -/
def D6 : List (ℕ × ℕ) := [(33, 24), (34, 34), (35, 18), (36, 32), (37, 25)]

/-- Pairs, part 7. -/
def D7 : List (ℕ × ℕ) := [(38, 17), (39, 41), (40, 84), (41, 23), (42, 19)]

/-- Pairs, part 8. -/
def D8 : List (ℕ × ℕ) := [(43, 20), (44, 29), (45, 39), (46, 32), (47, 15)]

/-- Pairs, part 9. -/
def D9 : List (ℕ × ℕ) := [(48, 29), (49, 16), (50, 65), (51, 29), (52, 29)]

/-- Pairs, part 10. -/
def D10 : List (ℕ × ℕ) := [(53, 30), (54, 18), (55, 17), (56, 33), (57, 19)]

/-- Pairs, part 11. -/
def D11 : List (ℕ × ℕ) := [(58, 31), (59, 27), (60, 64), (61, 26), (62, 19)]

/-- Pairs, part 12. -/
def D12 : List (ℕ × ℕ) := [(63, 24), (64, 28), (65, 17), (66, 15), (67, 21)]

/-- Pairs, part 13. -/
def D13 : List (ℕ × ℕ) := [(68, 25), (69, 13)]

theorem hd_sound (d : ℕ) : ∀ f u, hd f d u = true → d ∈ Nat.digits 10 u := by
  intro f
  induction f with
  | zero => intro u h; exact absurd h (by simp [hd])
  | succ f ih =>
    intro u h
    have h' : cond (Nat.beq u 0) false (cond (Nat.beq (u % 10) d) true (hd f d (u / 10))) = true := h
    have hu : u ≠ 0 := by
      intro hu0; subst hu0; simp at h'
    have hb : Nat.beq u 0 = false := by
      rw [Bool.eq_false_iff]; intro hb; simp only [Nat.beq_eq] at hb; exact hu hb
    rw [hb, cond_false] at h'
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hu)]
    cases hm : Nat.beq (u % 10) d
    · rw [hm, cond_false] at h'
      exact List.mem_cons_of_mem _ (ih _ h')
    · simp only [Nat.beq_eq] at hm
      rw [hm]
      exact List.mem_cons_self

theorem nd_sound (d : ℕ) : ∀ f u, nd f d u = true → d ∉ Nat.digits 10 u := by
  intro f
  induction f with
  | zero => intro u h; exact absurd h (by simp [nd])
  | succ f ih =>
    intro u h
    have h' : cond (Nat.beq u 0) true (!Nat.beq (u % 10) d && nd f d (u / 10)) = true := h
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu; simp
    have hb : Nat.beq u 0 = false := by
      rw [Bool.eq_false_iff]; intro hb; simp only [Nat.beq_eq] at hb; omega
    rw [hb, cond_false, Bool.and_eq_true] at h'
    rw [Nat.digits_def' (by norm_num) hu]
    intro hmem
    rcases List.mem_cons.mp hmem with e | e
    · have : Nat.beq (u % 10) d = true := by simp only [Nat.beq_eq]; exact e.symm
      rw [this] at h'
      exact absurd h'.1 (by decide)
    · exact ih _ h'.2 e

theorem wk_sound (b : ℕ) (P : ℕ → Bool) : ∀ k e, wk b P k (b ^ e) = true →
    ∀ e', e ≤ e' → e' < e + k → P (b ^ e') = true := by
  intro k
  induction k with
  | zero => intro e _ e' h1 h2; omega
  | succ k ih =>
    intro e hw e' h1 h2
    have hw' : (P (b ^ e) && wk b P k (b ^ e * b)) = true := hw
    rw [Bool.and_eq_true, ← pow_succ] at hw'
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hw'.1
    · exact ih (e + 1) hw'.2 e' (by omega) (by omega)

theorem pand_of (x : ℕ) (h : ∀ d, d < 10 → d ∈ Nat.digits 10 x) : Pandigital x := by
  unfold Pandigital
  ext a
  simp only [List.mem_toFinset, Finset.mem_range]
  exact ⟨fun ha => Nat.digits_lt_base (by norm_num) ha, h a⟩

theorem pan_sound (x : ℕ) (h : pan x = true) : Pandigital x := by
  apply pand_of
  unfold pan pan9 at h
  simp only [Bool.and_eq_true] at h
  intro d hd10
  interval_cases d <;> apply hd_sound _ 200 <;> tauto

theorem pan9_sound (m e : ℕ) (hm : 0 < m) (he : 0 < e) (h : pan9 (m ^ e) = true) :
    Pandigital ((10 * m) ^ e) := by
  apply pand_of
  rw [mul_pow, Nat.digits_base_pow_mul (by norm_num) (pow_pos hm e)]
  unfold pan9 at h
  simp only [Bool.and_eq_true] at h
  intro d hd10
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  apply List.mem_append_right
  interval_cases d <;> apply hd_sound _ 200 <;> tauto

theorem npan_sound (x : ℕ) (h : npan x = true) : ¬ Pandigital x := by
  unfold npan at h
  simp only [Bool.or_eq_true] at h
  have key : ∃ d, d < 10 ∧ d ∉ Nat.digits 10 x := by
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨1, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨2, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨3, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨4, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨5, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨6, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨7, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨8, by norm_num, nd_sound _ _ _ h⟩
    · exact ⟨9, by norm_num, nd_sound _ _ _ h⟩
  obtain ⟨d, hd, hn⟩ := key
  intro hp
  unfold Pandigital at hp
  have : d ∈ (Nat.digits 10 x).toFinset := by rw [hp]; exact Finset.mem_range.mpr hd
  exact hn (List.mem_toFinset.mp this)

theorem check_sound (q : ℕ × ℕ) (h : check q = true) :
    ¬ Pandigital (q.1 ^ q.2) ∧ ∀ e : ℕ, q.2 < e → e ≤ 1000 → Pandigital (q.1 ^ e) := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  refine ⟨npan_sound _ h.1, fun e h1 h2 => ?_⟩
  have h2' := h.2
  cases hb : Nat.beq (q.1 % 10) 0
  · rw [hb, cond_false] at h2'
    exact pan_sound _ (wk_sound q.1 pan _ (q.2 + 1) h2' e h1 (by omega))
  · rw [hb, cond_true, Bool.and_eq_true] at h2'
    simp only [Nat.beq_eq] at hb
    simp only [Nat.blt_eq] at h2'
    have hq : q.1 = 10 * (q.1 / 10) := by omega
    rw [hq]
    exact pan9_sound _ _ h2'.1 (by omega)
      (wk_sound (q.1 / 10) pan9 _ (q.2 + 1) h2'.2 e h1 (by omega))

theorem data_eq : data = D0 ++ D1 ++ D2 ++ D3 ++ D4 ++ D5 ++ D6 ++ D7 ++ D8 ++ D9 ++ D10 ++ D11 ++ D12 ++ D13 := by decide +kernel

theorem ok0 : D0.all check = true := by decide +kernel

theorem ok1 : D1.all check = true := by decide +kernel

theorem ok2 : D2.all check = true := by decide +kernel

theorem ok3 : D3.all check = true := by decide +kernel

theorem ok4 : D4.all check = true := by decide +kernel

theorem ok5 : D5.all check = true := by decide +kernel

theorem ok6 : D6.all check = true := by decide +kernel

theorem ok7 : D7.all check = true := by decide +kernel

theorem ok8 : D8.all check = true := by decide +kernel

theorem ok9 : D9.all check = true := by decide +kernel

theorem ok10 : D10.all check = true := by decide +kernel

theorem ok11 : D11.all check = true := by decide +kernel

theorem ok12 : D12.all check = true := by decide +kernel

theorem ok13 : D13.all check = true := by decide +kernel

end OMA.Helpers.A062518H1

open OMA.Helpers.A062518H1 in
theorem OMA.solution : OMA.R_oeis_a062518_R1.H1 := by
  intro q hq
  apply check_sound
  rw [data_eq] at hq
  have hall : (D0 ++ D1 ++ D2 ++ D3 ++ D4 ++ D5 ++ D6 ++ D7 ++ D8 ++ D9 ++ D10 ++ D11 ++ D12 ++ D13).all check = true := by
    simp only [List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, Bool.and_self]
  exact List.all_eq_true.mp hall q hq
