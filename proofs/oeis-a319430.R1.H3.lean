import OMAReductions.R_oeis_a319430_R1

-- Step oeis-a319430.R1.H3: hypothesis H3 of reduction oeis-a319430.R1 = conjunct 3 of the root statement OMA.S_oeis_a319430.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a319430.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a319430); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib

/-!
Proof for A319430 (Sloane's conjecture on the first differences of A003726).

Idea. Write g(j) = floor(6*2^j/7) (binary 110110... with j digits), the largest number below 2^j
without 111. Every number m without 111 can be written m = y*2^(j+1) + g(j) with y not ending
in 11; then the next number without 111 is (2y+1)*2^j, so the difference is 2^j - g(j) =
ceiling(2^j/7). The number of such numbers below 2^k is the tribonacci number A000073(k+3), and
the difference ceiling(2^k/7) appears for the first time just before 2^k.
-/

namespace OMA.P_oeis_a319430

open OMA.S_oeis_a319430
open Classical

lemma P_iff (m : ℕ) : NoThreeOnes m ↔ m % 8 ≠ 7 ∧ NoThreeOnes (m / 2) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro h7
      apply h 0
      simp only [Nat.testBit_succ, Nat.testBit_zero, zero_add, decide_eq_true_eq]
      omega
    · intro i hi
      apply h (i + 1)
      simpa [Nat.testBit_succ] using hi
  · rintro ⟨h7, h2⟩ i hi
    cases i with
    | zero =>
      apply h7
      simp only [Nat.testBit_succ, Nat.testBit_zero, zero_add, decide_eq_true_eq] at hi
      omega
    | succ i =>
      apply h2 i
      simpa [Nat.testBit_succ] using hi

lemma P0 : NoThreeOnes 0 := by
  intro i
  simp

lemma P2 (x : ℕ) : NoThreeOnes (2 * x) ↔ NoThreeOnes x := by
  rw [P_iff, show 2 * x / 2 = x by omega]
  exact and_iff_right (by omega)

lemma P21 (x : ℕ) (h : x % 4 ≠ 3) : NoThreeOnes (2 * x + 1) ↔ NoThreeOnes x := by
  rw [P_iff, show (2 * x + 1) / 2 = x by omega]
  exact and_iff_right (by omega)

lemma P41 (x : ℕ) : NoThreeOnes (4 * x + 1) ↔ NoThreeOnes x := by
  rw [P_iff, show (4 * x + 1) / 2 = 2 * x by omega, P2]
  exact and_iff_right (by omega)

lemma P83 (x : ℕ) : NoThreeOnes (8 * x + 3) ↔ NoThreeOnes x := by
  rw [P_iff, show (8 * x + 3) / 2 = 4 * x + 1 by omega, P41]
  exact and_iff_right (by omega)

lemma P_half {m : ℕ} (h : NoThreeOnes m) : NoThreeOnes (m / 2) := ((P_iff m).1 h).2

lemma P_mul_pow {x : ℕ} (h : NoThreeOnes x) (j : ℕ) : NoThreeOnes (x * 2 ^ j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show x * 2 ^ (j + 1) = 2 * (x * 2 ^ j) by ring, P2]
    exact ih

lemma P_div_pow {m : ℕ} (h : NoThreeOnes m) (j : ℕ) : NoThreeOnes (m / 2 ^ j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact P_half ih

lemma P_mod_pow {m : ℕ} (h : NoThreeOnes m) (j : ℕ) : NoThreeOnes (m % 2 ^ j) := by
  rintro i ⟨h1, h2, h3⟩
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
  exact h i ⟨h1.2, h2.2, h3.2⟩

lemma P1 : NoThreeOnes 1 := (P21 0 (by norm_num)).2 P0

lemma P_pow (k : ℕ) : NoThreeOnes (2 ^ k) := by
  have := P_mul_pow P1 k
  rwa [one_mul] at this

lemma hinf : (setOf NoThreeOnes).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (le_refl 2))
    (fun k => P_pow k)

lemma bound8 : ∀ (i w : ℕ), w < 8 ^ i → NoThreeOnes w → 7 * w + 6 ≤ 6 * 8 ^ i := by
  intro i
  induction i with
  | zero => intro w hw _; simp at hw; subst hw; norm_num
  | succ i ih =>
    intro w hw hP
    have h1 := (P_iff w).1 hP
    have h3 : NoThreeOnes (w / 2 / 2 / 2) := P_half (P_half (P_half hP))
    rw [pow_succ] at hw
    have := ih (w / 2 / 2 / 2) (by omega) h3
    rw [pow_succ]
    omega

lemma bound (j w : ℕ) (hw : w < 2 ^ j) (hP : NoThreeOnes w) : 7 * w ≤ 6 * 2 ^ j := by
  obtain ⟨i, hi⟩ : ∃ i, j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 := ⟨j / 3, by omega⟩
  have h8 : (2 : ℕ) ^ (3 * i) = 8 ^ i := by rw [pow_mul]; norm_num
  rcases hi with rfl | rfl | rfl
  · rw [h8] at hw ⊢
    have := bound8 i w hw hP
    omega
  · rw [pow_succ, h8] at hw ⊢
    have := bound8 i (w / 2) (by omega) (P_half hP)
    omega
  · rw [pow_succ, pow_succ, h8] at hw ⊢
    have := bound8 i (w / 2 / 2) (by omega) (P_half (P_half hP))
    omega

/-- The gap lemma. -/
lemma gap {m y j : ℕ} (hP : NoThreeOnes m) (hm : m = y * 2 ^ (j + 1) + 6 * 2 ^ j / 7)
    (hy : y % 4 ≠ 3) :
    NoThreeOnes ((2 * y + 1) * 2 ^ j) ∧
      ∀ z, m < z → z < (2 * y + 1) * 2 ^ j → ¬ NoThreeOnes z := by
  have hX : 0 < 2 ^ j := by positivity
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hK : 0 < 2 ^ (j + 1) := by positivity
  have hdiv : m / 2 ^ (j + 1) = y := by
    apply Nat.div_eq_of_lt_le
    · rw [hm]; omega
    · rw [hm, add_mul, one_mul]; omega
  have hPy : NoThreeOnes y := hdiv ▸ P_div_pow hP (j + 1)
  refine ⟨P_mul_pow ((P21 y hy).2 hPy) j, ?_⟩
  intro z hz1 hz2 hPz
  have hz2' : z < y * 2 ^ (j + 1) + 2 ^ j := by
    have : (2 * y + 1) * 2 ^ j = y * 2 ^ (j + 1) + 2 ^ j := by ring
    omega
  have hzdiv : z / 2 ^ (j + 1) = y := by
    apply Nat.div_eq_of_lt_le
    · rw [hm] at hz1; omega
    · rw [add_mul, one_mul]; omega
  have hdm := Nat.div_add_mod z (2 ^ (j + 1))
  rw [hzdiv, mul_comm] at hdm
  have hPw := P_mod_pow hPz (j + 1)
  have hb := bound j (z % 2 ^ (j + 1)) (by omega) hPw
  rw [hm] at hz1
  omega

lemma next {m m' n : ℕ} (hP' : NoThreeOnes m') (hlt : m < m')
    (hno : ∀ z, m < z → z < m' → ¬ NoThreeOnes z) (hn : t n = m) : t (n + 1) = m' := by
  unfold t at *
  apply le_antisymm
  · have hc : Nat.nth NoThreeOnes (Nat.count NoThreeOnes m') = m' := Nat.nth_count hP'
    have hlt2 : n < Nat.count NoThreeOnes m' := by
      by_contra hcon
      have := Nat.nth_monotone hinf (not_lt.1 hcon)
      omega
    calc Nat.nth NoThreeOnes (n + 1) ≤ Nat.nth NoThreeOnes (Nat.count NoThreeOnes m') :=
          Nat.nth_monotone hinf hlt2
      _ = m' := hc
  · by_contra hcon
    have h1 : Nat.nth NoThreeOnes n < Nat.nth NoThreeOnes (n + 1) :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self n)
    exact hno _ (hn ▸ h1) (not_le.1 hcon) (Nat.nth_mem_of_infinite hinf (n + 1))

lemma decomp : ∀ (n j m : ℕ), NoThreeOnes m → m % 2 ^ (j + 1) = 6 * 2 ^ j / 7 → m < 2 ^ (j + n) →
    ∃ j' y, m = y * 2 ^ (j' + 1) + 6 * 2 ^ j' / 7 ∧ y % 4 ≠ 3 := by
  intro n
  induction n with
  | zero =>
    intro j m _ hmod hlt
    refine ⟨j, 0, ?_, by norm_num⟩
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [Nat.mod_eq_of_lt (by rw [add_zero] at hlt; omega)] at hmod
    simpa using hmod
  | succ n ih =>
    intro j m hP hmod hlt
    by_cases hy : m / 2 ^ (j + 1) % 4 = 3
    · apply ih (j + 3) m hP
      · have hPy := P_div_pow hP (j + 1)
        have h7 := ((P_iff _).1 hPy).1
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        have hpow3 : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
        have hX : 0 < 2 ^ j := by positivity
        rw [show 2 ^ (j + 3 + 1) = 2 ^ (j + 1) * 8 by ring, Nat.mod_mul, hmod,
          show m / 2 ^ (j + 1) % 8 = 3 by omega, hpow3, hpow]
        omega
      · calc m < 2 ^ (j + (n + 1)) := hlt
          _ ≤ 2 ^ (j + 3 + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · refine ⟨j, m / 2 ^ (j + 1), ?_, hy⟩
      have := Nat.div_add_mod m (2 ^ (j + 1))
      rw [hmod, mul_comm] at this
      exact this.symm

lemma decomp_all (m : ℕ) (hP : NoThreeOnes m) :
    ∃ j y, m = y * 2 ^ (j + 1) + 6 * 2 ^ j / 7 ∧ y % 4 ≠ 3 := by
  have hlt : m < 2 ^ m := Nat.lt_two_pow_self
  have h7 := ((P_iff m).1 hP).1
  have hmono : ∀ j, m < 2 ^ (j + m) := fun j =>
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases Nat.even_or_odd m with he | ho
  · exact decomp m 0 m hP (by norm_num; obtain ⟨r, rfl⟩ := he; omega) (hmono 0)
  · by_cases h4 : m % 4 = 1
    · exact decomp m 1 m hP (by norm_num; exact h4) (hmono 1)
    · exact decomp m 2 m hP (by norm_num; obtain ⟨r, rfl⟩ := ho; omega) (hmono 2)

/-- ceiling(2^j/7) as a natural number expression. -/
def c (j : ℕ) : ℕ := 2 ^ j - 6 * 2 ^ j / 7

lemma step (n : ℕ) : ∃ j y, t (n + 1) = (2 * y + 1) * 2 ^ j ∧ a n = c j := by
  have hP : NoThreeOnes (t n) := Nat.nth_mem_of_infinite hinf n
  obtain ⟨j, y, hm, hy⟩ := decomp_all (t n) hP
  obtain ⟨hP', hno⟩ := gap hP hm hy
  have hX : 0 < 2 ^ j := by positivity
  have hring : (2 * y + 1) * 2 ^ j = y * 2 ^ (j + 1) + 2 ^ j := by ring
  have hnext : t (n + 1) = (2 * y + 1) * 2 ^ j :=
    next hP' (by rw [hm, hring]; omega) hno rfl
  refine ⟨j, y, hnext, ?_⟩
  unfold a c
  rw [hnext, hm, hring]
  omega

lemma ceil_eq (k : ℕ) : ⌈(2 : ℚ) ^ k / 7⌉₊ = c k := by
  have hX : 0 < 2 ^ k := by positivity
  have hc : c k ≠ 0 := by unfold c; omega
  rw [Nat.ceil_eq_iff hc]
  have h1 : (c k - 1) * 7 < 2 ^ k := by unfold c; omega
  have h2 : 2 ^ k ≤ c k * 7 := by unfold c; omega
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    exact_mod_cast h1
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast h2

lemma c_le_succ (j : ℕ) : c j ≤ c (j + 1) := by
  unfold c
  rw [pow_succ]
  omega

lemma c_mono : Monotone c := monotone_nat_of_le_succ c_le_succ

lemma c_lt {j k : ℕ} (hk : 3 ≤ k) (hjk : j < k) : c j < c k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have h1 : c j ≤ c (d + 2) := c_mono (by omega)
  have h2 : c (d + 2) < c (d + 3) := by
    unfold c
    have hX : 0 < 2 ^ d := by positivity
    rw [show 2 ^ (d + 3) = 8 * 2 ^ d by ring, show 2 ^ (d + 2) = 4 * 2 ^ d by ring]
    rcases Nat.lt_or_ge (2 ^ d) 2 with h | h
    · have h1 : 2 ^ d = 1 := by omega
      rw [h1]
      norm_num
    · omega
  omega

lemma c_small {j : ℕ} (hj : j ≤ 2) : c j = 1 := by
  interval_cases j <;> simp [c]

/-- The number of terms below 2^k. -/
noncomputable def T (k : ℕ) : ℕ := Nat.count NoThreeOnes (2 ^ k)

lemma t_T (k : ℕ) : t (T k) = 2 ^ k :=
  Nat.nth_count (P_pow k)

lemma cstep (n : ℕ) (h : NoThreeOnes n) :
    Nat.count NoThreeOnes (n + 1) = Nat.count NoThreeOnes n + 1 := by
  rw [Nat.count_succ, if_pos h]

lemma count1 : Nat.count NoThreeOnes 1 = 1 := by
  have := cstep 0 P0
  rwa [Nat.count_zero] at this

lemma T_pos (k : ℕ) : 0 < T k := by
  have h : Nat.count NoThreeOnes 1 ≤ Nat.count NoThreeOnes (2 ^ k) :=
    Nat.count_monotone _ Nat.one_le_two_pow
  rw [count1] at h
  exact h

lemma a_T (k : ℕ) : a (T k - 1) = c k := by
  obtain ⟨j, y, hnext, ha⟩ := step (T k - 1)
  have hT := T_pos k
  rw [show T k - 1 + 1 = T k by omega, t_T] at hnext
  have hjk : j ≤ k := by
    rw [← Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)]
    exact ⟨2 * y + 1, by rw [hnext]; ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [pow_add, mul_comm] at hnext
  have h2 := Nat.eq_of_mul_eq_mul_right (by positivity) hnext
  cases d with
  | zero => simpa using ha
  | succ d => rw [pow_succ] at h2; omega

lemma T_rec (k : ℕ) : T (k + 3) = T (k + 2) + T (k + 1) + T k := by
  unfold T
  simp only [Nat.count_eq_card_filter_range]
  have hset : (Finset.range (2 ^ (k + 3))).filter NoThreeOnes =
      (((Finset.range (2 ^ (k + 2))).filter NoThreeOnes).image (fun x => 2 * x) ∪
        ((Finset.range (2 ^ (k + 1))).filter NoThreeOnes).image (fun x => 4 * x + 1)) ∪
        ((Finset.range (2 ^ k)).filter NoThreeOnes).image (fun x => 8 * x + 3) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e3, e2, e1]
    constructor
    · rintro ⟨hm, hP⟩
      have h7 := ((P_iff m).1 hP).1
      by_cases hc0 : m % 2 = 0
      · left; left
        refine ⟨m / 2, ⟨by omega, P_half hP⟩, by omega⟩
      · by_cases hc1 : m % 4 = 1
        · left; right
          refine ⟨m / 4, ⟨by omega, ?_⟩, by omega⟩
          rw [← P41, show 4 * (m / 4) + 1 = m by omega]
          exact hP
        · right
          refine ⟨m / 8, ⟨by omega, ?_⟩, by omega⟩
          rw [← P83, show 8 * (m / 8) + 3 = m by omega]
          exact hP
    · rintro ((⟨x, ⟨hx, hP⟩, rfl⟩ | ⟨x, ⟨hx, hP⟩, rfl⟩) | ⟨x, ⟨hx, hP⟩, rfl⟩)
      · exact ⟨by omega, (P2 x).2 hP⟩
      · exact ⟨by omega, (P41 x).2 hP⟩
      · exact ⟨by omega, (P83 x).2 hP⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun x y h => by simpa using h),
    Finset.card_image_of_injective _ (fun x y h => by simpa using h),
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨x, _, rfl⟩ := h1
    obtain ⟨y, _, hy⟩ := h2
    omega
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image, Finset.mem_union] at h1 h2
    obtain ⟨y, _, hy⟩ := h2
    rcases h1 with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega

lemma T_trib : ∀ k, T k = trib (k + 3) ∧ T (k + 1) = trib (k + 4) ∧ T (k + 2) = trib (k + 5) := by
  intro k
  induction k with
  | zero =>
    have h2 : NoThreeOnes 2 := (P2 1).2 P1
    have h3 : NoThreeOnes 3 := (P21 1 (by norm_num)).2 P1
    have c2 : Nat.count NoThreeOnes 2 = 2 := by
      have := cstep 1 P1
      rwa [count1] at this
    have c3 : Nat.count NoThreeOnes 3 = 3 := by
      have := cstep 2 h2
      rwa [c2] at this
    have c4 : Nat.count NoThreeOnes 4 = 4 := by
      have := cstep 3 h3
      rwa [c3] at this
    refine ⟨?_, ?_, ?_⟩
    · unfold T; rw [pow_zero, count1]; rfl
    · unfold T; rw [pow_one, c2]; rfl
    · unfold T; rw [show (2 : ℕ) ^ 2 = 4 by norm_num, c4]; rfl
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    rw [T_rec, h0, h1, h2]
    simp [trib]

lemma a_zero : a 0 = 1 := by
  have h := a_T 0
  have hT : T 0 = 1 := by rw [(T_trib 0).1]; rfl
  rw [hT] at h
  rw [h]
  simp [c]

/-- The claimed record positions. -/
def R (n : ℕ) : Prop := n = 0 ∨ ∃ j : ℕ, 6 ≤ j ∧ n + 1 = trib j

lemma first_R (n : ℕ) (h : ∀ m : ℕ, m < n → a m ≠ a n) : R n := by
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  obtain ⟨j, y, hnext, ha⟩ := step n
  have hj : 3 ≤ j := by
    by_contra hcon
    apply h 0 (by omega)
    rw [a_zero, ha, c_small (by omega)]
  refine ⟨j + 3, by omega, ?_⟩
  rw [← (T_trib j).1]
  have hT := T_pos j
  have hle : n ≤ T j - 1 := by
    by_contra hcon
    exact h (T j - 1) (by omega) (by rw [a_T, ha])
  have h1 : t (n + 1) ≤ t (T j) := Nat.nth_monotone hinf (by omega)
  have h2 : 2 ^ j ≤ t (n + 1) := by
    rw [hnext]
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [t_T] at h1
  have h3 : t (n + 1) = t (T j) := by rw [t_T]; omega
  exact Nat.nth_injective hinf h3

lemma R_record (n : ℕ) (h : R n) : ∀ m : ℕ, m < n → a m < a n := by
  rcases h with rfl | ⟨j, hj, hn⟩
  · intro m hm; omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  rw [← (T_trib k).1] at hn
  intro m hm
  obtain ⟨j', y, hnext, ha⟩ := step m
  have hak : a n = c k := by
    have := a_T k
    rwa [show T k - 1 = n by omega] at this
  rw [ha, hak]
  apply c_lt (by omega)
  have h1 : t (m + 1) < t (T k) := Nat.nth_strictMono hinf (by omega)
  rw [t_T, hnext] at h1
  have h2 : 2 ^ j' ≤ (2 * y + 1) * 2 ^ j' := Nat.le_mul_of_pos_left _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h2 h1)

end OMA.P_oeis_a319430

theorem oma_root_main_oeis_a319430 : type_of% @OMA.S_oeis_a319430.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨j, y, _, ha⟩ := OMA.P_oeis_a319430.step n
    exact ⟨j, by rw [ha, OMA.P_oeis_a319430.ceil_eq]⟩
  · intro k
    exact ⟨OMA.P_oeis_a319430.T k - 1,
      by rw [OMA.P_oeis_a319430.a_T, OMA.P_oeis_a319430.ceil_eq]⟩
  · intro n
    exact ⟨fun h => OMA.P_oeis_a319430.R_record n (OMA.P_oeis_a319430.first_R n h),
      fun h m hm => ne_of_lt (h m hm)⟩
  · intro n
    exact ⟨fun h => OMA.P_oeis_a319430.first_R n (fun m hm => ne_of_lt (h m hm)),
      OMA.P_oeis_a319430.R_record n⟩

theorem OMA.solution : OMA.R_oeis_a319430_R1.H3 :=
  oma_root_main_oeis_a319430.2.2.1
