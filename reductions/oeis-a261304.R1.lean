import OMAStatements.S_oeis_a261304

/-!
# Reduction R1 of oeis-a261304

Write `D(n) = 4 a(n) + 4n + 3` (the candidate). A jump is a step with `gcd(a n, 4n+3) > 1`.
Proved below: after every jump at `n`, with `s` the last zero before `n` (restart value
`A = 4s+3`, restart candidate `D0 = 20s+19`), `8 A + 5 D(n+1) ≤ 8 a(n+1) + 5 D0`
(`jump_budget`). Hence the conjecture follows from
* `H1`: no jump consumes the whole remaining value (no full jump), and
* `H2`: after a jump landing on a positive value, the candidate has dropped by at most the
  restart value `A` since the last zero.
Both are checked numerically: the first 29 blocks (zeros up to n about 4.5e20) by a
shortcut simulation, and literally for all n < 5000000.
-/

namespace OMA.R_oeis_a261304_R1

open OMA.S_oeis_a261304 (a)

/-- No jump consumes the whole remaining value. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 1 < a n → ¬ a n ∣ 4 * n + 3

/-- After a jump landing on a positive value, the candidate has dropped by at most the
restart value `4s+3` since the last zero `s`. -/
def H2 : Prop :=
  ∀ s n : ℕ, 1 ≤ s → s < n → a s = 0 → (∀ m, s < m → m ≤ n → 0 < a m) →
    1 < Nat.gcd (a n) (4 * n + 3) → 0 < a (n + 1) →
    20 * s + 19 ≤ 4 * a (n + 1) + (4 * (n + 1) + 3) + (4 * s + 3)

theorem a_one : a 1 = 1 := by decide

theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (4 * n + 3) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- A step from a positive value subtracts the gcd (no absolute value needed). -/
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (4 * n + 3) := by
  rw [recurrence n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  simp

/-- After a zero the sequence restarts at `4n+3`. -/
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n + 1) = 4 * n + 3 := by
  rw [recurrence n hn, ha]
  simp only [Nat.cast_zero, Nat.gcd_zero_left, Int.zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast]

/-- From any positive value the sequence reaches zero within `a n` steps. -/
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0 := by
  induction k generalizing n with
  | zero => exact ⟨n, by omega, by omega, by omega⟩
  | succ k ih =>
    by_cases hz : a n = 0
    · exact ⟨n, by omega, by omega, hz⟩
    · have hp : 0 < a n := by omega
      have hs := step n hn hp
      have hg := Nat.gcd_pos_of_pos_left (4 * n + 3) hp
      obtain ⟨t, ht, hbound, hzero⟩ := ih (n + 1) (by omega) (by omega)
      exact ⟨t, by omega, by omega, hzero⟩

/-- The candidate `D(n) = 4 a(n) + 4n + 3` drops by `4 (g - 1)` on a step from a positive value. -/
theorem candidate_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    4 * a (n + 1) + (4 * (n + 1) + 3) =
      4 * a n + (4 * n + 3) - 4 * (Nat.gcd (a n) (4 * n + 3) - 1) := by
  have hs := step n hn ha
  have hg := Nat.gcd_pos_of_pos_left (4 * n + 3) ha
  have hle := Nat.gcd_le_left (4 * n + 3) ha
  omega

/-- The gcd divides the candidate. -/
theorem gcd_dvd_candidate (x n : ℕ) :
    Nat.gcd x (4 * n + 3) ∣ 4 * x + (4 * n + 3) :=
  Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 4) (Nat.gcd_dvd_right _ _)

/-- A common prime factor of `x` and the candidate divides the gcd. -/
theorem gcd_candidate (x n p : ℕ) (hx : p ∣ x) (hd : p ∣ 4 * x + (4 * n + 3)) :
    p ∣ Nat.gcd x (4 * n + 3) :=
  Nat.dvd_gcd hx ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hx 4)).mpr hd)

/-- At a zero, the candidate is exactly `4n+3`: the conjecture says the candidate is prime there. -/
theorem candidate_at_zero (n : ℕ) (ha : a n = 0) : 4 * a n + (4 * n + 3) = 4 * n + 3 := by
  rw [ha]; ring

/-- Small cases, checked by the kernel: the first two zeros are at n = 2 and n = 14. -/
theorem a_two : a 2 = 0 := by decide
theorem a_fourteen : a 14 = 0 := by decide

/-! ## Milestone 1: the conjecture follows from the size bound after jumps -/

/-- If `D` is composite and `D ≤ x^2`, then `minFac D ≤ x`. -/
theorem minFac_le_of_le_sq {d x : ℕ} (hd : 0 < d) (hnp : ¬ d.Prime) (hx : d ≤ x ^ 2) :
    d.minFac ≤ x := by
  have h := Nat.minFac_sq_le_self hd hnp
  by_contra! hc
  have : (x + 1) ^ 2 ≤ d.minFac ^ 2 := Nat.pow_le_pow_left hc 2
  nlinarith

/-- The invariant: while positive, `a(n)` is at least the least prime factor of a composite
candidate. -/
theorem invariant (h : (∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < Nat.gcd (a n) (4 * n + 3) →
      4 * a (n + 1) + (4 * (n + 1) + 3) ≤ a (n + 1) ^ 2)) (n : ℕ) (hn : 1 ≤ n) :
    0 < a n → ((4 * a n + (4 * n + 3))).Prime ∨ ((4 * a n + (4 * n + 3))).minFac ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => intro _; left; norm_num [a_one]
  | succ n hn ih =>
    intro hpos
    by_cases hz : a n = 0
    · -- restart
      have hr := restart n hn hz
      by_cases hp : ((4 * a (n + 1) + (4 * (n + 1) + 3))).Prime
      · exact Or.inl hp
      · right
        apply minFac_le_of_le_sq (by omega) hp
        rw [hr]; nlinarith
    · have ha : 0 < a n := Nat.pos_of_ne_zero hz
      have hs := step n hn ha
      have hc := candidate_step n hn ha
      have hgpos := Nat.gcd_pos_of_pos_left (4 * n + 3) ha
      by_cases hg : Nat.gcd (a n) (4 * n + 3) = 1
      · -- unit step: the candidate is unchanged
        have hD : (4 * a (n + 1) + (4 * (n + 1) + 3)) = 4 * a n + (4 * n + 3) := by rw [hc, hg]; simp
        rw [hD]
        rcases ih ha with hp | hm
        · exact Or.inl hp
        · right
          have hne : ((4 * a n + (4 * n + 3))).minFac ≠ a n := by
            intro heq
            have h1 : ((4 * a n + (4 * n + 3))).minFac ∣ Nat.gcd (a n) (4 * n + 3) :=
              gcd_candidate (a n) n _ (by rw [heq]) (Nat.minFac_dvd _)
            rw [hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at h1
            omega
          rw [hs, hg]; omega
      · -- jump
        have hjump : 1 < Nat.gcd (a n) (4 * n + 3) := by omega
        have hsize := h n hn ha hjump
        by_cases hp : ((4 * a (n + 1) + (4 * (n + 1) + 3))).Prime
        · exact Or.inl hp
        · exact Or.inr (minFac_le_of_le_sq (by omega) hp (by exact hsize))

/-- **Milestone 1.** The conjecture follows from the size bound after jumps. -/
theorem conj_of_size (h : (∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < Nat.gcd (a n) (4 * n + 3) →
      4 * a (n + 1) + (4 * (n + 1) + 3) ≤ a (n + 1) ^ 2)) : ∀ n : ℕ, 1 ≤ n → a n = 0 → (4 * n + 3).Prime := by
  intro n hn hz
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp [a_one] at hz
    · exact h0
  have hat : 0 < a t := by
    rcases Nat.eq_zero_or_pos (a t) with h0 | h0
    · rw [restart t ht h0] at hz; omega
    · exact h0
  have hs := step t ht hat
  have hle := Nat.gcd_le_left (4 * t + 3) hat
  have hgeq : Nat.gcd (a t) (4 * t + 3) = a t := by omega
  have hone : a t = 1 := by
    by_contra hne
    have hjump : 1 < Nat.gcd (a t) (4 * t + 3) := by omega
    have := h t ht hat hjump
    rw [hz] at this; omega
  rcases invariant h t ht hat with hp | hm
  · rw [hone] at hp
    have : 4 * 1 + (4 * t + 3) = 4 * (t + 1) + 3 := by ring
    rwa [this] at hp
  · have h1 : (4 * a t + (4 * t + 3)).minFac = 1 := by
      have := Nat.minFac_pos (4 * a t + (4 * t + 3)); omega
    rw [Nat.minFac_eq_one_iff] at h1; omega


/-! ## Milestone 2 infrastructure: phases and the block budget -/

theorem remainder_lt (n : ℕ) (hn : 1 ≤ n) : a n < 4 * n + 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · by_cases hz : a n = 0
      · rw [restart n hn' hz]; omega
      · have hs := step n hn' (Nat.pos_of_ne_zero hz)
        have hp := ih hn'
        omega
    · have he : n = 0 := by omega
      subst n; decide

/-- A phase: the maximal run of unit steps ending at `n` started right after an event at `k`
(a zero or a jump); along it the value drops by one per step and the candidate is constant. -/
theorem unit_stretch (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    (∃ k, 1 ≤ k ∧ k < n ∧
      (a k = 0 ∨ (0 < a k ∧ 1 < Nat.gcd (a k) (4 * k + 3))) ∧
      a (k + 1) = a n + (n - (k + 1)) ∧
      4 * a (k + 1) + (4 * (k + 1) + 3) = 4 * a n + (4 * n + 3) ∧
      (∀ m, k < m → m < n →
        a m = a n + (n - m) ∧
        Nat.gcd (a m) (4 * m + 3) = 1)) ∨ n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · by_cases hz : a n = 0
      · exact Or.inl ⟨n, hn', by omega, Or.inl hz, by simp, rfl, by omega⟩
      · have hp : 0 < a n := Nat.pos_of_ne_zero hz
        have hgpos := Nat.gcd_pos_of_pos_left (4 * n + 3) hp
        by_cases hj : 1 < Nat.gcd (a n) (4 * n + 3)
        · exact Or.inl ⟨n, hn', by omega, Or.inr ⟨hp, hj⟩, by simp, rfl, by omega⟩
        · have hg : Nat.gcd (a n) (4 * n + 3) = 1 := by omega
          have hx := step n hn' hp
          have hd := candidate_step n hn' hp
          rw [hg] at hx hd
          rcases ih hn' hp with ⟨k, hk, hkn, hkind, hstart, hD, hunit⟩ | he
          · refine Or.inl ⟨k, hk, by omega, hkind, by omega, by omega, ?_⟩
            intro m hkm hmn
            by_cases hem : m = n
            · subst m; exact ⟨by omega, hg⟩
            · obtain ⟨hm, hmg⟩ := hunit m hkm (by omega)
              exact ⟨by omega, hmg⟩
          · subst n
            exact False.elim ((by decide : ¬ 0 < a 2) ha)
    · exact Or.inr (by omega)

/-- Inside a phase ending at `n`, every divisor `q ≥ 2` of the candidate bounds the phase
length: some multiple of `q` lies within `q - 1` of the phase start. -/
theorem gap_before (n k q : ℕ) (hkn : k < n) (hq : 2 ≤ q)
    (hqd : q ∣ 4 * a n + (4 * n + 3))
    (hstart : a (k + 1) = a n + (n - (k + 1)))
    (hunit : ∀ m, k < m → m < n →
      a m = a n + (n - m) ∧ Nat.gcd (a m) (4 * m + 3) = 1) :
    a (k + 1) < a n + q := by
  by_contra hlt
  have hmod := Nat.mod_lt (a n) (by omega : 0 < q)
  have hdecomp := Nat.mod_add_div (a n) q
  set j := q - a n % q with hjdef
  have hj : 0 < j := by omega
  have hle : j ≤ q := Nat.sub_le _ _
  have hjn : j ≤ n - (k + 1) := by omega
  set m := n - j with hmdef
  have hkm : k < m := by omega
  have hmn : m < n := by omega
  obtain ⟨hm, hg⟩ := hunit m hkm hmn
  have hsub : n - m = j := by omega
  have hme : a m = a n + j := by rw [hm, hsub]
  have hdiv : q ∣ a m := by
    refine ⟨a n / q + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, hme]
    omega
  have hmd : 4 * a m + (4 * m + 3) = 4 * a n + (4 * n + 3) := by omega
  have hcontr := gcd_candidate (a m) m q hdiv (hmd.symm ▸ hqd)
  rw [hg] at hcontr
  have := Nat.dvd_one.mp hcontr
  omega

/-- A jump gcd is odd, hence at least 3. -/
theorem jump_ge_three (n : ℕ) (hj : 1 < Nat.gcd (a n) (4 * n + 3)) :
    3 ≤ Nat.gcd (a n) (4 * n + 3) := by
  by_contra h
  have h2 : Nat.gcd (a n) (4 * n + 3) = 2 := by omega
  have hd := Nat.gcd_dvd_right (a n) (4 * n + 3)
  rw [h2] at hd
  omega

/-- **Block budget.** After every jump at `n`, with `s` the last zero before `n`
(restart value `A = 4s+3`, restart candidate `D0 = 20s+19`):
`8 A + 5 D(n+1) ≤ 8 a(n+1) + 5 D0`, i.e. the value lost since the restart is at most
`5/8` of the candidate lost. -/
theorem jump_budget (n : ℕ) (hn : 1 ≤ n) (hpos : 0 < a n)
    (hjump : 1 < Nat.gcd (a n) (4 * n + 3)) :
    ∃ s, 1 ≤ s ∧ s < n ∧ a s = 0 ∧ (∀ m, s < m → m ≤ n → 0 < a m) ∧
      8 * (4 * s + 3) + 5 * (4 * a (n + 1) + (4 * (n + 1) + 3)) ≤
        8 * a (n + 1) + 5 * (20 * s + 19) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases unit_stretch n hn hpos with ⟨k, hk, hkn, hkind, hstart, hsame, hunit⟩ | hone
    · set g := Nat.gcd (a n) (4 * n + 3) with hgdef
      have hg3 : 3 ≤ g := jump_ge_three n hjump
      have hgD : g ∣ 4 * a n + (4 * n + 3) := gcd_dvd_candidate (a n) n
      have hgap := gap_before n k g hkn (by omega) hgD hstart hunit
      have hstep := step n hn hpos
      have hle := Nat.gcd_le_left (4 * n + 3) hpos
      have hcand := candidate_step n hn hpos
      rw [← hgdef] at hstep hcand hle
      have hlocal : 8 * a (k + 1) + 5 * (4 * a (n + 1) + (4 * (n + 1) + 3)) ≤
          8 * a (n + 1) + 5 * (4 * a (k + 1) + (4 * (k + 1) + 3)) := by omega
      have htail (m : ℕ) (h1 : k < m) (h2 : m ≤ n) : 0 < a m := by
        by_cases heq : m = n
        · rw [heq]; exact hpos
        · have := (hunit m h1 (by omega)).1; omega
      rcases hkind with hzero | ⟨hkpos, hkjump⟩
      · refine ⟨k, hk, hkn, hzero, htail, ?_⟩
        rw [restart k hk hzero] at hlocal
        omega
      · obtain ⟨s, hs1, hsk, hsz, hbetween, hbud⟩ := ih k hkn hk hkpos hkjump
        refine ⟨s, hs1, by omega, hsz, ?_, by omega⟩
        intro m h1 h2
        by_cases hm : m ≤ k
        · exact hbetween m h1 hm
        · exact htail m (by omega) h2
    · subst n
      exact False.elim ((by decide : ¬ 1 < Nat.gcd (a 1) (4 * 1 + 3)) hjump)

/-! ## The size bound after jumps from H1 and H2 -/

theorem small_zero (s : ℕ) (_h1 : 1 ≤ s) (h : s < 14) (hz : a s = 0) : s = 2 := by
  have hall : ∀ t : Fin 14, a t = 0 → (t : ℕ) = 2 := by decide
  exact hall ⟨s, h⟩ hz

theorem no_early_jump (n : ℕ) (h : n < 14) (hpos : 0 < a n) :
    ¬ 1 < Nat.gcd (a n) (4 * n + 3) := by
  have hall : ∀ t : Fin 14, 0 < a t → ¬ 1 < Nat.gcd (a t) (4 * (t : ℕ) + 3) := by decide
  exact hall ⟨n, h⟩ hpos

theorem size_of_drop (h1 : H1) (h2 : H2) :
    (∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < Nat.gcd (a n) (4 * n + 3) →
      4 * a (n + 1) + (4 * (n + 1) + 3) ≤ a (n + 1) ^ 2) := by
  intro n hn hpos hjump
  have hstep := step n hn hpos
  have hle := Nat.gcd_le_left (4 * n + 3) hpos
  have hpos' : 0 < a (n + 1) := by
    by_contra h0
    have heq : Nat.gcd (a n) (4 * n + 3) = a n := by omega
    exact h1 n hn (by omega) (heq ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨s, hs1, hsn, hsz, hbetween, hbud⟩ := jump_budget n hn hpos hjump
  have hdrop := h2 s n hs1 hsn hsz hbetween hjump hpos'
  by_cases hsmall : s < 14
  · have hs2 : s = 2 := small_zero s hs1 hsmall hsz
    subst hs2
    have hn14 : n < 14 := by
      by_contra hge
      have := hbetween 14 (by norm_num) (by omega)
      rw [a_fourteen] at this
      omega
    exact absurd hjump (no_early_jump n hn14 hpos)
  · have h3 : 3 * (4 * s + 3) ≤ 8 * a (n + 1) := by omega
    have hx : 23 ≤ a (n + 1) := by omega
    have h5 : 5 * (4 * a (n + 1) + (4 * (n + 1) + 3)) ≤ 8 * a (n + 1) + 68 * s + 71 := by
      omega
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261304.main := by
  intro h1 h2
  exact conj_of_size (size_of_drop h1 h2)

end OMA.R_oeis_a261304_R1
