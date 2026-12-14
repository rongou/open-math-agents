import OMAReductions.R_oeis_a098034_R1

-- Reused from the merged proof file proofs/oeis-a098034.lean of this repository (Apache 2.0): that file proves the
-- target of this reduction, and this step is a direct consequence of it.

namespace Insolite98034

open OMA.S_oeis_a098034

theorem digit_square_dvd {n d : ℕ} (h : IsInsolite n) (hd : d ∈ Nat.digits 10 n) :
    d ^ 2 ∣ n := by
  apply Dvd.dvd.trans _ h.2.2
  apply List.dvd_prod
  exact List.mem_map.2 ⟨d, hd, rfl⟩

private theorem sum_sq_mod_two (digits : List ℕ) (h : ∀ d ∈ digits, d % 2 = 1) :
    (digits.map (fun d => d ^ 2)).sum % 2 = digits.length % 2 := by
  induction digits with
  | nil => rfl
  | cons a ds ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have ha' : a ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ha]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Every insolite number containing five uses odd digits, ends in 75,
and has an odd number of decimal places. -/
theorem insolite_digits {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) :
    (∀ d ∈ Nat.digits 10 n, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) ∧
    n % 100 = 75 ∧ Odd (Nat.digits 10 n).length := by
  have hpos := h.1
  have h25 : 25 ∣ n := digit_square_dvd h hf
  have hn25 := Nat.le_of_dvd hpos h25
  have hd := Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne'
  have hn0 : n % 10 ≠ 0 := by
    intro hz
    have hzmem : 0 ∈ Nat.digits 10 n := by rw [hd, hz]; exact List.mem_cons_self
    have hn := digit_square_dvd h hzmem
    simp at hn
    omega
  have hnodd : n % 2 = 1 := by omega
  have hmod {d : ℕ} (hdvd : d ∣ n) : d % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ d := by omega
    have := h2.trans hdvd
    omega
  have ho (d : ℕ) (hmem : d ∈ Nat.digits 10 n) : d % 2 = 1 :=
    hmod ((dvd_pow_self d (by decide : 2 ≠ 0)).trans (digit_square_dvd h hmem))
  refine ⟨?_, ?_, ?_⟩
  · intro d hmem
    have := Nat.digits_lt_base (by decide : 1 < 10) hmem
    have := ho d hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have ht : n / 10 % 10 ∈ Nat.digits 10 n := by
      rw [hd]
      apply List.mem_cons_of_mem
      rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : n / 10 ≠ 0)]
      exact List.mem_cons_self
    have := ho _ ht
    omega
  · apply Nat.odd_iff.2
    exact (sum_sq_mod_two _ ho).symm.trans (hmod h.2.1)

/-- Decimal digits are stored from least to most significant in Mathlib. -/
theorem insolite_digits_tail {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) :
    Nat.digits 10 n = 5 :: 7 :: Nat.digits 10 (n / 100) := by
  have hres := (insolite_digits h hf).2.1
  have hpos := h.1
  rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) hpos.ne',
    Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : n / 10 ≠ 0)]
  have hu : n % 10 = 5 := by omega
  have ht : n / 10 % 10 = 7 := by omega
  rw [hu, ht, Nat.div_div_eq_div_mul]

/-- Removing the final 75 cancels the factor 25 in the product condition. -/
theorem insolite_append75_iff (u : ℕ) : IsInsolite (100 * u + 75) ↔
    (74 + sumSqDigits u) ∣ (100 * u + 75) ∧ (49 * prodSqDigits u) ∣ (4 * u + 3) := by
  have hd : Nat.digits 10 (100 * u + 75) = 5 :: 7 :: Nat.digits 10 u := by
    rw [Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega),
      show (100 * u + 75) % 10 = 5 by omega, show (100 * u + 75) / 10 = 10 * u + 7 by omega,
      Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : 10 * u + 7 ≠ 0),
      show (10 * u + 7) % 10 = 7 by omega, show (10 * u + 7) / 10 = u by omega]
  have hs : sumSqDigits (100 * u + 75) = 74 + sumSqDigits u := by
    unfold sumSqDigits
    rw [hd]
    simp only [List.map_cons, List.sum_cons]
    omega
  have hp : prodSqDigits (100 * u + 75) = 25 * (49 * prodSqDigits u) := by
    unfold prodSqDigits
    rw [hd]
    rfl
  rw [IsInsolite, hs, hp, and_iff_right (by omega : 0 < 100 * u + 75),
    show 100 * u + 75 = 25 * (4 * u + 3) by omega,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 25)]

theorem insolite_prefix_conditions {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) :
    (74 + sumSqDigits (n / 100)) ∣ n ∧ (49 * prodSqDigits (n / 100)) ∣ (4 * (n / 100) + 3) := by
  have hres := (insolite_digits h hf).2.1
  have he : 100 * (n / 100) + 75 = n := by omega
  have hc : IsInsolite (100 * (n / 100) + 75) := by rwa [he]
  simpa only [he] using (insolite_append75_iff _).1 hc

private theorem repunit_le (digits : List ℕ) (h : ∀ d ∈ digits, 0 < d) :
    10 ^ digits.length ≤ 9 * Nat.ofDigits 10 digits + 1 := by
  induction digits with
  | nil => decide
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hs := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [List.length_cons, pow_succ, Nat.ofDigits_cons]
    omega

theorem initial_eleven_ones {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n)
    (hlen : (Nat.digits 10 n).length = 31) (hcap : n ≤ 1111111111131111131111111111175) :
    n / 10 ^ 20 = 11111111111 := by
  have hmin := repunit_le (Nat.digits 10 n) (fun d hd => by
    have hu := (insolite_digits h hf).1 d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    omega)
  rw [hlen, Nat.ofDigits_digits] at hmin
  norm_num at hmin ⊢
  omega

end Insolite98034

namespace Insolite98034

/-- The four statistics of a decimal word determined by the multiplicities of its odd digits. -/
structure DigitProfileFacts (xs : List ℕ) : Prop where
  length_eq : xs.length = xs.count 1 + xs.count 3 + xs.count 5 + xs.count 7 + xs.count 9
  square_sum : (xs.map (fun x => x ^ 2)).sum =
    xs.count 1 + 9 * xs.count 3 + 25 * xs.count 5 + 49 * xs.count 7 + 81 * xs.count 9
  square_prod : (xs.map (fun x => x ^ 2)).prod =
    9 ^ xs.count 3 * 25 ^ xs.count 5 * 49 ^ xs.count 7 * 81 ^ xs.count 9
  digit_sum : xs.sum = xs.count 1 + 3 * xs.count 3 + 5 * xs.count 5 + 7 * xs.count 7 +
    9 * xs.count 9

theorem odd_digit_profile (xs : List ℕ)
    (h : ∀ x ∈ xs, x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9) : DigitProfileFacts xs := by
  induction xs with
  | nil => constructor <;> decide
  | cons d xs ih =>
    have e := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d List.mem_cons_self with rfl | rfl | rfl | rfl | rfl <;>
      constructor <;>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
        e.length_eq, e.square_sum, e.square_prod, e.digit_sum] <;>
      norm_num [pow_succ] <;> ring

theorem odd_digit_profile_of_mem (xs : List ℕ)
    (h : ∀ x ∈ xs, x ∈ ([1, 3, 5, 7, 9] : List ℕ)) : DigitProfileFacts xs :=
  odd_digit_profile xs (fun x hx => by simpa using h x hx)

theorem digits_mod_nine_profile {n : ℕ}
    (h : ∀ x ∈ Nat.digits 10 n, x ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    n ≡ (Nat.digits 10 n).count 1 + 3 * (Nat.digits 10 n).count 3 +
      5 * (Nat.digits 10 n).count 5 + 7 * (Nat.digits 10 n).count 7 +
      9 * (Nat.digits 10 n).count 9 [MOD 9] := by
  rw [← (odd_digit_profile_of_mem _ h).digit_sum]
  exact Nat.modEq_nine_digits_sum n

end Insolite98034

namespace Insolite98034

/-- Counts of the five possible decimal digits. -/
structure DigitCounts where
  c1 : ℕ
  c3 : ℕ
  c5 : ℕ
  c7 : ℕ
  c9 : ℕ
  deriving DecidableEq, Repr

namespace DigitCounts

def ofWord (w : List ℕ) : DigitCounts :=
  ⟨w.count 1, w.count 3, w.count 5, w.count 7, w.count 9⟩

def total (c : DigitCounts) : ℕ := c.c1 + c.c3 + c.c5 + c.c7 + c.c9

@[simp] theorem ofWord_reverse (w : List ℕ) : ofWord w.reverse = ofWord w := by
  simp [ofWord]

theorem total_ofWord {w : List ℕ} (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (ofWord w).total = w.length :=
  (odd_digit_profile_of_mem _ hw).length_eq.symm

theorem ofWord_append (xs ys : List ℕ) : ofWord (xs ++ ys) =
    ⟨(ofWord xs).c1 + (ofWord ys).c1, (ofWord xs).c3 + (ofWord ys).c3,
      (ofWord xs).c5 + (ofWord ys).c5, (ofWord xs).c7 + (ofWord ys).c7,
      (ofWord xs).c9 + (ofWord ys).c9⟩ := by
  simp [ofWord]

end DigitCounts
end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

def proposedMinimum : ℕ := 1111111111131111131111111111175

/-- An inclusive bound for counterexamples with this decimal length. -/
def upperAt (L : ℕ) : ℕ := min (proposedMinimum - 1) (10 ^ L - 1)

def DigitCounts.squareSum (c : DigitCounts) : ℕ :=
  c.c1 + 9*c.c3 + 25*c.c5 + 49*c.c7 + 81*c.c9

def DigitCounts.squareProduct (c : DigitCounts) : ℕ :=
  9^c.c3 * 25^c.c5 * 49^c.c7 * 81^c.c9

def DigitCounts.digitSum (c : DigitCounts) : ℕ :=
  c.c1 + 3*c.c3 + 5*c.c5 + 7*c.c7 + 9*c.c9

def DigitCounts.divisor (c : DigitCounts) : ℕ :=
  Nat.lcm c.squareProduct c.squareSum

/-- Conditions checked before searching the permutations of a digit profile. -/
structure Necessary (n L : ℕ) (c : DigitCounts) : Prop where
  digits_allowed : ∀ d ∈ Nat.digits 10 n, d ∈ ([1,3,5,7,9] : List ℕ)
  length_le : L ≤ 31
  length_odd : Odd L
  total_eq : c.total = L
  five_pos : 0 < c.c5
  seven_pos : 0 < c.c7
  le_upper : n ≤ upperAt L
  divisor_pos : 0 < c.divisor
  divisor_dvd : c.divisor ∣ n
  divisor_le : c.divisor ≤ upperAt L
  nine_dvd : Nat.gcd c.divisor 9 ∣ c.digitSum

theorem necessary_of_candidate {n : ℕ} (h : IsInsolite n)
    (hf : 5 ∈ Nat.digits 10 n) (hb : n < proposedMinimum) :
    Necessary n (Nat.digits 10 n).length (DigitCounts.ofWord (Nat.digits 10 n)) := by
  let c := DigitCounts.ofWord (Nat.digits 10 n)
  have hpos := h.1
  obtain ⟨hd, _, ho⟩ := insolite_digits h hf
  have hseven : 7 ∈ Nat.digits 10 n := by rw [insolite_digits_tail h hf]; simp
  have facts := odd_digit_profile_of_mem _ hd
  have hsum : sumSqDigits n = c.squareSum := facts.square_sum
  have hprod : prodSqDigits n = c.squareProduct := facts.square_prod
  have hdiv : c.divisor ∣ n := by
    apply Nat.lcm_dvd
    · exact hprod ▸ h.2.2
    · exact hsum ▸ h.2.1
  have hcap : n ≤ upperAt (Nat.digits 10 n).length := by
    exact le_min (by omega) (by have := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10); omega)
  have hmod : n ≡ c.digitSum [MOD 9] := digits_mod_nine_profile hd
  have hg : n ≡ 0 [MOD Nat.gcd c.divisor 9] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hdiv)
  exact
    { digits_allowed := hd
      length_le := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2
        (hb.trans_le (by decide +kernel : proposedMinimum ≤ 10^31))
      length_odd := ho
      total_eq := DigitCounts.total_ofWord hd
      five_pos := List.count_pos_iff.mpr hf
      seven_pos := List.count_pos_iff.mpr hseven
      le_upper := hcap
      divisor_pos := Nat.pos_of_dvd_of_pos hdiv hpos
      divisor_dvd := hdiv
      divisor_le := (Nat.le_of_dvd hpos hdiv).trans hcap
      nine_dvd := Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (Nat.gcd_dvd_right _ _)).symm.trans hg) }

end Insolite98034

namespace Insolite98034

/-- Words of odd decimal digits of the same length are determined by their value
modulo the corresponding power of five. The first digit is the units digit. -/
theorem oddDigits_mod_injective (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hx : ∀ d ∈ xs, d < 10 ∧ d % 2 = 1)
    (hy : ∀ d ∈ ys, d < 10 ∧ d % 2 = 1)
    (hmod : Nat.ofDigits 10 xs ≡ Nat.ofDigits 10 ys [MOD 5 ^ xs.length]) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have h5 : Nat.ModEq 5 (a + 10 * Nat.ofDigits 10 xs) (b + 10 * Nat.ofDigits 10 ys) :=
        hmod.of_dvd (by simp [pow_succ])
      change (a + 10 * Nat.ofDigits 10 xs) % 5 = (b + 10 * Nat.ofDigits 10 ys) % 5 at h5
      have hab : a = b := by omega
      subst b
      have ht : 10 * Nat.ofDigits 10 xs ≡ 10 * Nat.ofDigits 10 ys [MOD 5 ^ (xs.length + 1)] :=
        Nat.ModEq.add_left_cancel' a hmod
      have hscaled : 5 * (2 * Nat.ofDigits 10 xs) ≡ 5 * (2 * Nat.ofDigits 10 ys)
          [MOD 5 * 5 ^ xs.length] := by
        simpa only [pow_succ', ← Nat.mul_assoc, Nat.reduceMul] using ht
      have htwo := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hscaled
      have hcop : Nat.Coprime (5 ^ xs.length) 2 :=
        (show Nat.Coprime 5 2 by decide).pow_left _
      exact congrArg (a :: ·) (ih ys (by simpa using hlen)
        (fun d hd => hx d (by simp [hd])) (fun d hd => hy d (by simp [hd]))
        (Nat.ModEq.cancel_left_of_coprime hcop htwo))

/-- Truncating to the units end of a decimal word preserves its value modulo
the corresponding power of five. -/
theorem ofDigits_take_mod (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    Nat.ofDigits 10 (xs.take k) ≡ Nat.ofDigits 10 xs [MOD 5 ^ k] := by
  have hdiv : 5 ^ k ∣ 10 ^ k := pow_dvd_pow_of_dvd (by decide) k
  have hz : 10 ^ k * Nat.ofDigits 10 (xs.drop k) ≡ 0 [MOD 5 ^ k] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdiv _)
  have heq : Nat.ofDigits 10 (xs.take k) + 10 ^ k * Nat.ofDigits 10 (xs.drop k) =
      Nat.ofDigits 10 xs := by
    calc
      _ = Nat.ofDigits (10 : ℕ) (xs.take k ++ xs.drop k) := by
        rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left hk]
      _ = _ := congrArg (Nat.ofDigits (10 : ℕ)) (List.take_append_drop k xs)
  rw [← heq]
  simpa only [Nat.add_zero] using hz.symm.add_left (Nat.ofDigits 10 (xs.take k))

/-- The least-significant-digit-first word of length 31 with residue zero. -/
def referenceDigits : List ℕ :=
  [5, 7, 3, 9, 5, 3, 3, 9, 1, 3, 7, 7, 3, 7, 7, 5, 1, 5, 7, 9, 3, 7, 3, 3, 9, 9, 9, 5, 3, 7, 1]

private theorem reference_mod_zero :
    Nat.ofDigits 10 referenceDigits ≡ 0 [MOD 5 ^ 31] := by decide +kernel

/-- Every odd-digit decimal multiple of `5^k` has this explicitly known ending
whenever `k ≤ 31` and the number has at least `k` digits. -/
theorem ending_for_multiple {n k : ℕ} (hk : k ≤ (Nat.digits 10 n).length)
    (hk31 : k ≤ 31) (hodd : ∀ d ∈ Nat.digits 10 n, d < 10 ∧ d % 2 = 1)
    (hdiv : 5 ^ k ∣ n) :
    (Nat.digits 10 n).take k = referenceDigits.take k := by
  have hl : referenceDigits.length = 31 := rfl
  have hvalid : ∀ d ∈ referenceDigits, d < 10 ∧ d % 2 = 1 := by
    simp [referenceDigits]
  have lhs := (ofDigits_take_mod (Nat.digits 10 n) k hk)
  rw [Nat.ofDigits_digits] at lhs
  have hz := reference_mod_zero.of_dvd (pow_dvd_pow 5 hk31)
  have rhs := (ofDigits_take_mod referenceDigits k (hl ▸ hk31)).trans hz
  apply oddDigits_mod_injective
  · simp [List.length_take, hl, Nat.min_eq_left hk, Nat.min_eq_left hk31]
  · exact fun d hd => hodd d (List.mem_of_mem_take hd)
  · exact fun d hd => hvalid d (List.mem_of_mem_take hd)
  · simpa [List.length_take, Nat.min_eq_left hk] using
      (lhs.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)).trans rhs.symm

end Insolite98034

namespace Insolite98034

def DigitCounts.addCounts (a b : DigitCounts) : DigitCounts :=
  ⟨a.c1 + b.c1, a.c3 + b.c3, a.c5 + b.c5, a.c7 + b.c7, a.c9 + b.c9⟩

/-- Arithmetic and digit-profile information after removing the suffix
forced by a power of five. Digits are stored least significant first. -/
structure SuffixProfileFacts (n k : ℕ) : Prop where
  decompose : n = 10 ^ k * (n / 10 ^ k) + Nat.ofDigits 10 (referenceDigits.take k)
  quot_digits : Nat.digits 10 (n / 10 ^ k) = (Nat.digits 10 n).drop k
  quot_allowed : ∀ d ∈ Nat.digits 10 (n / 10 ^ k), d ∈ ([1,3,5,7,9] : List ℕ)
  word_split : Nat.digits 10 n = referenceDigits.take k ++ Nat.digits 10 (n / 10 ^ k)
  counts : DigitCounts.ofWord (Nat.digits 10 n) =
    (DigitCounts.ofWord (referenceDigits.take k)).addCounts (DigitCounts.ofWord (Nat.digits 10 (n / 10 ^ k)))
  suffix_dvd : 5 ^ k ∣ Nat.ofDigits 10 (referenceDigits.take k)
  quot_length : (Nat.digits 10 (n / 10 ^ k)).length = (Nat.digits 10 n).length - k

theorem suffix_profile {n k : ℕ} (hk : k ≤ (Nat.digits 10 n).length)
    (hlen : (Nat.digits 10 n).length ≤ 31)
    (hallowed : ∀ d ∈ Nat.digits 10 n, d ∈ ([1,3,5,7,9] : List ℕ)) (hdiv : 5 ^ k ∣ n) :
    SuffixProfileFacts n k := by
  have hodd : ∀ d ∈ Nat.digits 10 n, d < 10 ∧ d % 2 = 1 := by
    intro d hd
    have h := hallowed d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have ht := ending_for_multiple hk (hk.trans hlen) hodd hdiv
  have hquot : Nat.digits 10 (n / 10 ^ k) = (Nat.digits 10 n).drop k := by
    rw [Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 10)]
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hd => (hodd d (List.mem_of_mem_drop hd)).1
    · intro hne
      have h := (hodd _ (List.mem_of_mem_drop (List.getLast_mem hne))).2
      omega
  have hsplit : Nat.digits 10 n = referenceDigits.take k ++ Nat.digits 10 (n / 10 ^ k) := by
    rw [← ht, hquot, List.take_append_drop]
  refine ⟨?_, hquot, ?_, hsplit, ?_, ?_, by simp [hquot]⟩
  · have eq := Nat.mod_add_div n (10 ^ k)
    rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10), ht, Nat.add_comm] at eq
    exact eq.symm
  · intro d hd
    rw [hquot] at hd
    exact hallowed _ (List.mem_of_mem_drop hd)
  · exact (congrArg DigitCounts.ofWord hsplit).trans (DigitCounts.ofWord_append _ _)
  · have h := ofDigits_take_mod (Nat.digits 10 n) k hk
    rw [ht, Nat.ofDigits_digits] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))

end Insolite98034

namespace Insolite98034

/-- A certified root below `M` is the unique residue of every solution to a
linear congruence whose leading coefficient is invertible. -/
theorem linear_residue {a b M X R : ℕ} (hcop : Nat.Coprime a M) (hR : R < M)
    (hcert : M ∣ a * R + b) (hX : M ∣ a * X + b) : X % M = R := by
  have e := (Nat.modEq_zero_iff_dvd.mpr hX).trans (Nat.modEq_zero_iff_dvd.mpr hcert).symm
  exact Nat.mod_eq_of_modEq (Nat.ModEq.cancel_left_of_coprime hcop.symm
    (Nat.ModEq.add_right_cancel' b e)) hR

/-- Removing a fixed `s`-digit suffix cancels the entire factor `5^s`. -/
theorem decimal_prefix_dvd_iff {s X C M : ℕ} (hC : 5 ^ s ∣ C) :
    5 ^ s * M ∣ 10 ^ s * X + C ↔ M ∣ 2 ^ s * X + C / 5 ^ s := by
  have heq : 10 ^ s * X + C = 5 ^ s * (2 ^ s * X + C / 5 ^ s) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hC, ← Nat.mul_assoc, ← mul_pow]
    norm_num
  rw [heq, Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ s)]

theorem decimal_prefix_residue {s X C M R : ℕ} (hC : 5 ^ s ∣ C) (hM : Nat.Coprime 2 M)
    (hR : R < M) (cert : M ∣ 2 ^ s * R + C / 5 ^ s) (hdiv : 5 ^ s * M ∣ 10 ^ s * X + C) :
    X % M = R :=
  linear_residue (hM.pow_left s) hR cert (decimal_prefix_dvd_iff hC |>.mp hdiv)

/-- A computable canonical representative of the solution to `a*X+b ≡ 0`
modulo `M`, calculated using the extended Euclidean algorithm. -/
def linearResidue (a b M : ℕ) : ℕ :=
  ((-(b : ℤ) * Nat.gcdA a M) % (M : ℤ)).toNat

theorem linearResidue_lt {a b M : ℕ} (hm : 0 < M) : linearResidue a b M < M := by
  unfold linearResidue
  rw [Int.toNat_lt (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm.ne'))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast hm)

theorem linearResidue_dvd {a b M : ℕ} (hm : 0 < M) (hcop : Nat.Coprime a M) :
    M ∣ a * linearResidue a b M + b := by
  have hbez := Nat.gcd_eq_gcd_ab a M
  rw [hcop, Nat.cast_one] at hbez
  have hinv : (a : ℤ) * Nat.gcdA a M ≡ 1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB a M, by linarith only [hbez]⟩
  have hr : (linearResidue a b M : ℤ) ≡ -(b : ℤ) * Nat.gcdA a M [ZMOD (M : ℤ)] := by
    unfold linearResidue
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm.ne'))]
    exact Int.mod_modEq _ _
  have result : (a : ℤ) * (linearResidue a b M : ℤ) + b ≡ 0 [ZMOD (M : ℤ)] := calc
    _ ≡ (a : ℤ) * (-(b : ℤ) * Nat.gcdA a M) + b [ZMOD (M : ℤ)] := (hr.mul_left _).add_right _
    _ = -(b : ℤ) * ((a : ℤ) * Nat.gcdA a M) + b := by ring
    _ ≡ -(b : ℤ) * 1 + b [ZMOD (M : ℤ)] := (hinv.mul_left _).add_right _
    _ = 0 := by ring
  exact_mod_cast (Int.modEq_zero_iff_dvd.mp result)

theorem decimal_prefix_mod {s X C M : ℕ} (hC : 5 ^ s ∣ C) (hm : 0 < M)
    (hM : Nat.Coprime 2 M) (hdiv : 5 ^ s * M ∣ 10 ^ s * X + C) :
    X % M = linearResidue (2 ^ s) (C / 5 ^ s) M :=
  decimal_prefix_residue hC hM (linearResidue_lt hm) (linearResidue_dvd hm (hM.pow_left s)) hdiv

end Insolite98034

namespace Insolite98034

/-- Test a length and the multiplicities of the digits 1, 3, 5, 7, and 9. -/
abbrev ProfileTest := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Check the closed interval from zero to `bound`, without constructing a list. -/
def everyUpto (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | k + 1 => p (k + 1) && everyUpto p k

theorem everyUpto_iff {p : ℕ → Bool} (bound : ℕ) :
    everyUpto p bound = true ↔ ∀ i ≤ bound, p i = true := by
  induction bound with
  | zero => simp [everyUpto]
  | succ k ih =>
    rw [everyUpto, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hnext, hprev⟩ i hi
      by_cases he : i = k + 1
      · simpa [he] using hnext
      · exact hprev i (by omega)
    · intro h
      exact ⟨h _ (by omega), fun i hi => h i (by omega)⟩

/-- Check a block with the multiplicity `a` of 3 fixed, assuming `a ≤ L`. -/
def everyProfileAt (test : ProfileTest) (L a : ℕ) : Bool :=
  everyUpto (fun b =>
    everyUpto (fun c =>
      everyUpto (fun d => test L (L - a - b - c - d) a b c d)
        (L - a - b - c)) (L - a - b)) (L - a)

/-- Check each profile of total multiplicity `L` exactly once. -/
def everyProfile (test : ProfileTest) (L : ℕ) : Bool :=
  everyUpto (everyProfileAt test L) L

theorem everyProfileAt_iff (test : ProfileTest) {L a : ℕ} (ha : a ≤ L) :
    everyProfileAt test L a = true ↔ ∀ b c d, a + b + c + d ≤ L →
      test L (L - a - b - c - d) a b c d = true := by
  simp only [everyProfileAt, everyUpto_iff]
  constructor
  · intro h b c d hs
    exact h b (by omega) c (by omega) d (by omega)
  · intro h b hb c hc d hd
    exact h b c d (by omega)

theorem everyProfile_iff (test : ProfileTest) (L : ℕ) :
    everyProfile test L = true ↔ ∀ a b c d, a + b + c + d ≤ L →
      test L (L - a - b - c - d) a b c d = true := by
  rw [everyProfile, everyUpto_iff]
  constructor
  · intro h a b c d hs
    have ha : a ≤ L := by omega
    exact (everyProfileAt_iff test ha).1 (h a ha) b c d hs
  · intro h a ha
    exact (everyProfileAt_iff test ha).2 (h a)

theorem everyProfile_sound {test : ProfileTest} {L a b c d : ℕ}
    (h : everyProfile test L = true) (hs : a + b + c + d ≤ L) :
    test L (L - a - b - c - d) a b c d = true :=
  (everyProfile_iff test L).1 h a b c d hs

theorem everyProfile_of_total {test : ProfileTest} {L c1 a b c d : ℕ}
    (h : everyProfile test L = true) (hs : c1 + a + b + c + d = L) :
    test L c1 a b c d = true := by
  have h1 : L - a - b - c - d = c1 := by omega
  simpa only [h1] using (everyProfile_sound h (show a + b + c + d ≤ L by omega))

end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

/-- Count at most L successive divisions by five. -/
def fiveDepth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L+1, m => if 5 ∣ m then fiveDepth L (m / 5) + 1 else 0

theorem fiveDepth_le (L m : ℕ) : fiveDepth L m ≤ L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih =>
    simp only [fiveDepth]
    split <;> first | exact Nat.succ_le_succ (ih _) | omega

theorem fiveDepth_dvd (L m : ℕ) : 5 ^ fiveDepth L m ∣ m := by
  induction L generalizing m with
  | zero => simp [fiveDepth]
  | succ L ih =>
    simp only [fiveDepth]
    split
    · rename_i hm
      rw [pow_succ]
      obtain ⟨v, hv⟩ := ih (m / 5)
      refine ⟨v, ?_⟩
      calc
        m = m / 5 * 5 := (Nat.div_mul_cancel hm).symm
        _ = _ := by conv_lhs => rw [hv]
                    ring
    · simp

def DigitCounts.fits (s c : DigitCounts) : Bool :=
  decide (s.c1 ≤ c.c1 ∧ s.c3 ≤ c.c3 ∧ s.c5 ≤ c.c5 ∧ s.c7 ≤ c.c7 ∧ s.c9 ≤ c.c9)

def DigitCounts.minusCounts (c s : DigitCounts) : DigitCounts :=
  ⟨c.c1 - s.c1, c.c3 - s.c3, c.c5 - s.c5, c.c7 - s.c7, c.c9 - s.c9⟩

@[simp] theorem DigitCounts.fits_addCounts (s r : DigitCounts) :
    s.fits (s.addCounts r) = true := by simp [DigitCounts.fits, DigitCounts.addCounts]

@[simp] theorem DigitCounts.addCounts_minus (s r : DigitCounts) :
    (s.addCounts r).minusCounts s = r := by cases r; simp [DigitCounts.addCounts, DigitCounts.minusCounts]

abbrev PrefixTest := DigitCounts → ℕ → ℕ → ℕ → Bool

/-- A successful test excludes all words of the given profile in a bounded residue class. -/
def SoundPrefixTest (test : PrefixTest) : Prop :=
  ∀ {c M R maxX X}, 0 < M → X % M = R → X ≤ maxX →
    (∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ)) →
    DigitCounts.ofWord (Nat.digits 10 X) = c → test c M R maxX = true → False

/-- Check a full profile, stripping its forced suffix before checking the remaining word. -/
def verifyClass (test : PrefixTest) (L : ℕ) (c : DigitCounts) : Bool :=
  if c.c5 = 0 ∨ c.c7 = 0 ∨ L % 2 ≠ 1 then true else
  let cap := upperAt L
  let D := c.divisor
  if cap < D ∨ c.digitSum % (D.gcd 9) ≠ 0 then true else
  let s := fiveDepth L D
  let tail := referenceDigits.take s
  let sc := DigitCounts.ofWord tail
  let C := Nat.ofDigits (10 : ℕ) tail
  if !sc.fits c || cap < C then true else
  let M := D / 5^s
  if 0 < M ∧ Nat.Coprime 2 M then
    test (c.minusCounts sc) M (linearResidue (2^s) (C/5^s) M) ((cap-C)/10^s)
  else false

theorem verifyClass_excludes (test : PrefixTest) (hsound : SoundPrefixTest test)
    {n : ℕ} (h : IsInsolite n) (hf : 5 ∈ Nat.digits 10 n) (hb : n < proposedMinimum)
    (checked : verifyClass test (Nat.digits 10 n).length (DigitCounts.ofWord (Nat.digits 10 n)) = true) :
    False := by
  let L := (Nat.digits 10 n).length
  let c := DigitCounts.ofWord (Nat.digits 10 n)
  let D := c.divisor
  let s := fiveDepth L D
  let sc := DigitCounts.ofWord (referenceDigits.take s)
  let C := Nat.ofDigits (10 : ℕ) (referenceDigits.take s)
  let X := n / 10^s
  let M := D / 5^s
  have N : Necessary n L c := necessary_of_candidate h hf hb
  have hfirst : ¬ (c.c5 = 0 ∨ c.c7 = 0 ∨ L % 2 ≠ 1) := by
    obtain ⟨j, hj⟩ := N.length_odd
    have hfpos := N.five_pos
    have hspos := N.seven_pos
    omega
  have hsecond : ¬ (upperAt L < D ∨ c.digitSum % (D.gcd 9) ≠ 0) := by
    have hle := N.divisor_le
    have hmod := Nat.mod_eq_zero_of_dvd N.nine_dvd
    change D ≤ upperAt L at hle
    exact not_or.mpr ⟨Nat.not_lt_of_ge hle, not_not_intro hmod⟩
  have hpow : 5^s ∣ D := fiveDepth_dvd L D
  have sf := suffix_profile (fiveDepth_le L D) N.length_le N.digits_allowed (hpow.trans N.divisor_dvd)
  have hsplit : n = 10^s * X + C := sf.decompose
  have hcounts : c = sc.addCounts (DigitCounts.ofWord (Nat.digits 10 X)) := sf.counts
  have hfits : sc.fits c = true := by rw [hcounts, DigitCounts.fits_addCounts]
  have hsub : DigitCounts.ofWord (Nat.digits 10 X) = c.minusCounts sc := by
    rw [hcounts, DigitCounts.addCounts_minus]
  have hncap := N.le_upper
  have hc : C ≤ upperAt L := by omega
  have hthird : (!sc.fits c || decide (upperAt L < C)) = false := by simp [hfits, Nat.not_lt_of_ge hc]
  change verifyClass test L c = true at checked
  unfold verifyClass at checked
  rw [if_neg hfirst, if_neg hsecond] at checked
  change (if (!sc.fits c || decide (upperAt L < C)) then true else
    if 0 < M ∧ Nat.Coprime 2 M then
      test (c.minusCounts sc) M (linearResidue (2^s) (C/5^s) M) ((upperAt L-C)/10^s)
    else false) = true at checked
  rw [hthird] at checked
  simp only [Bool.false_eq_true, if_false] at checked
  split at checked
  · rename_i hM
    have hfac : 5^s * M = D := Nat.mul_div_cancel' hpow
    have hmod : X % M = linearResidue (2^s) (C/5^s) M :=
      decimal_prefix_mod sf.suffix_dvd hM.1 hM.2 (by rw [hfac, ← hsplit]; exact N.divisor_dvd)
    have hmax : X ≤ (upperAt L-C)/10^s := by
      apply (Nat.le_div_iff_mul_le (by positivity)).2
      rw [Nat.mul_comm]
      omega
    exact hsound hM.1 hmod hmax sf.quot_allowed hsub checked
  · contradiction

/-- It suffices to evaluate the finite profile checks for lengths up to 31. -/
theorem minimum_of_profile_checks (test : PrefixTest) (hsound : SoundPrefixTest test)
    (mem : IsInsolite proposedMinimum ∧ 5 ∈ Nat.digits 10 proposedMinimum)
    (checks : ∀ L ≤ 31, everyProfile (fun l e a b c d => verifyClass test l ⟨e,a,b,c,d⟩) L = true) :
    IsLeast {n : ℕ | IsInsolite n ∧ 5 ∈ Nat.digits 10 n} proposedMinimum := by
  refine ⟨mem, ?_⟩
  intro n hn
  by_contra! hb
  let ds := Nat.digits 10 n
  let c := DigitCounts.ofWord ds
  have N : Necessary n ds.length c := necessary_of_candidate hn.1 hn.2 hb
  exact verifyClass_excludes test hsound hn.1 hn.2 hb
    (everyProfile_of_total (checks ds.length N.length_le) N.total_eq)

end Insolite98034

namespace Insolite98034

open OMA.S_oeis_a098034

/-- The proposed minimum is divisible by both 119 and 99225. -/
theorem witness_mem : IsInsolite 1111111111131111131111111111175 ∧
    5 ∈ Nat.digits 10 1111111111131111131111111111175 := by
  have digits : Nat.digits 10 1111111111131111131111111111175 =
      [5,7,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1] := by
    norm_num [Nat.digits_def']
  unfold IsInsolite sumSqDigits prodSqDigits
  rw [digits]
  decide +kernel

/-- First index `k` with `lo ≤ residue + k * modulus`, for positive modulus. -/
def firstIndex (lo residue modulus : ℕ) : ℕ :=
  if lo ≤ residue then 0 else (lo - 1 - residue) / modulus + 1

theorem firstIndex_le_iff {lo residue modulus k : ℕ} (hm : 0 < modulus) :
    firstIndex lo residue modulus ≤ k ↔ lo ≤ residue + k * modulus := by
  unfold firstIndex
  split_ifs with h
  · omega
  · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hm]
    omega

/-- A path chooses one most-significant digit at each step. The state may
store a multiset, packed digit counters, or any further restrictions. -/
inductive DigitPath {σ : Type*} (base : ℕ) (moves : σ → List (ℕ × σ)) :
    ℕ → σ → ℕ → ℕ → Prop
  | leaf (st : σ) (p : ℕ) : DigitPath base moves 0 st p p
  | push {r st p x d st'} (hs : (d, st') ∈ moves st) (hd : d < base)
      (path : DigitPath base moves r st' (p * base + d) x) :
      DigitPath base moves (r + 1) st p x

theorem DigitPath.interval {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)}
    {r st p x} (path : DigitPath base moves r st p x) :
    p * base ^ r ≤ x ∧ x < (p + 1) * base ^ r := by
  induction path with
  | leaf => simp
  | @push r st p x d st' hs hd path ih =>
    rw [pow_succ', ← Nat.mul_assoc, ← Nat.mul_assoc]
    refine ⟨le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ih.1, ?_⟩
    apply lt_of_lt_of_le ih.2 (Nat.mul_le_mul_right _ ?_)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Describe the remaining digits by any representation `Rep`. A proof that
`moves` can consume the head of any represented word gives an entire path. -/
theorem path_of_representation {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)}
    (Rep : σ → List ℕ → Prop)
    (step : ∀ {st d w}, Rep st (d :: w) → ∃ t, (d, t) ∈ moves st ∧ Rep t w)
    {st : σ} {w : List ℕ} (rep : Rep st w) (hd : ∀ d ∈ w, d < base) (p : ℕ) :
    DigitPath base moves w.length st p (p * base ^ w.length + Nat.ofDigits base w.reverse) := by
  induction w generalizing st p with
  | nil => simpa using (DigitPath.leaf (base := base) (moves := moves) st p)
  | cons d w ih =>
    obtain ⟨t, ht, rep'⟩ := step rep
    have path := DigitPath.push ht (hd d (by simp))
      (ih rep' (fun i hi => hd i (by simp [hi])) (p * base + d))
    have eq : p * base ^ (d :: w).length + Nat.ofDigits base (d :: w).reverse =
        (p * base + d) * base ^ w.length + Nat.ofDigits base w.reverse := by
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring
    rw [eq]
    exact path

/-- Starting at prefix zero with the ordinary, most-significant-first digits
of `x`, the endpoint of the path is `x` itself. -/
theorem path_of_digits {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)}
    (Rep : σ → List ℕ → Prop)
    (step : ∀ {st d w}, Rep st (d :: w) → ∃ t, (d, t) ∈ moves st ∧ Rep t w)
    {st : σ} {x : ℕ} (hb : 1 < base) (rep : Rep st (Nat.digits base x).reverse) :
    DigitPath base moves (Nat.digits base x).length st 0 x := by
  have h := path_of_representation (base := base) Rep step rep
    (fun d hd => Nat.digits_lt_base hb (List.mem_reverse.mp hd)) 0
  simpa [Nat.ofDigits_digits] using h

/-- If the prefix interval contains at most `cap` points in the arithmetic
progression, examine them directly. Otherwise recurse on the next digit. -/
def clear {σ : Type*} (base : ℕ) (moves : σ → List (ℕ × σ)) (accept : ℕ → Bool)
    (modulus residue cap : ℕ) : ℕ → σ → ℕ → Bool
  | 0, _, p => !(decide (p % modulus = residue) && accept p)
  | r + 1, st, p =>
    let scale := base ^ (r + 1)
    let low := firstIndex (p * scale) residue modulus
    let high := firstIndex ((p + 1) * scale) residue modulus
    if high - low ≤ cap then
      (List.range (high - low)).all fun j => !accept (residue + (low + j) * modulus)
    else
      (moves st).all fun (d, st') => clear base moves accept modulus residue cap r st' (p * base + d)

/-- An accepted arithmetic-progression point cannot be lost by pruning a
prefix with `clear`. -/
theorem clear_sound {σ : Type*} {base : ℕ} {moves : σ → List (ℕ × σ)} {accept : ℕ → Bool}
    {modulus residue cap r p x : ℕ} {st : σ} (hm : 0 < modulus)
    (path : DigitPath base moves r st p x) (hx : x % modulus = residue)
    (hclear : clear base moves accept modulus residue cap r st p = true) : accept x = false := by
  induction path with
  | leaf => simpa [clear, hx] using hclear
  | @push r st p x d st' hs hd path ih =>
    have bounds := (DigitPath.push hs hd path).interval
    have repr : residue + x / modulus * modulus = x := by
      have he := Nat.mod_add_div x modulus
      rw [hx, Nat.mul_comm] at he
      exact he
    simp only [clear] at hclear
    split at hclear
    · rename_i small
      let low := firstIndex (p * base ^ (r + 1)) residue modulus
      let high := firstIndex ((p + 1) * base ^ (r + 1)) residue modulus
      have hlo : low ≤ x / modulus := (firstIndex_le_iff hm).2 (by rw [repr]; exact bounds.1)
      have hhi : x / modulus < high := by
        apply Nat.lt_of_not_ge
        intro h
        have h' := (firstIndex_le_iff hm).1 (show high ≤ x / modulus from h)
        omega
      have hj : x / modulus - low ∈ List.range (high - low) := List.mem_range.mpr (by omega)
      have htest := List.all_eq_true.mp hclear (x / modulus - low) hj
      have eqi : low + (x / modulus - low) = x / modulus := by omega
      change (!accept (residue + (low + (x / modulus - low)) * modulus)) = true at htest
      simpa [eqi, repr] using htest
    · exact ih hx (List.all_eq_true.mp hclear (d, st') hs)

end Insolite98034

namespace Insolite98034
namespace DigitCounts

/-- Remove one copy of a digit if that copy is still available. -/
def take? (c : DigitCounts) : ℕ → Option DigitCounts
  | 1 => if c.c1 = 0 then none else some {c with c1 := c.c1 - 1}
  | 3 => if c.c3 = 0 then none else some {c with c3 := c.c3 - 1}
  | 5 => if c.c5 = 0 then none else some {c with c5 := c.c5 - 1}
  | 7 => if c.c7 = 0 then none else some {c with c7 := c.c7 - 1}
  | 9 => if c.c9 = 0 then none else some {c with c9 := c.c9 - 1}
  | _ => none

theorem take_cons {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (w : List ℕ) :
    (ofWord (d :: w)).take? d = some (ofWord w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [ofWord, take?]

def moves (c : DigitCounts) : List (ℕ × DigitCounts) :=
  [1, 3, 5, 7, 9].filterMap (fun d => (c.take? d).map (fun c' => (d, c')))

theorem moves_cons {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (w : List ℕ) :
    (d, ofWord w) ∈ (ofWord (d :: w)).moves := by
  apply List.mem_filterMap.mpr
  exact ⟨d, hd, by simp [take_cons hd]⟩

/-- The low `r` digits of `x` must consume the remaining profile. -/
def lowMatch : ℕ → ℕ → DigitCounts → Bool
  | 0, _, _ => true
  | r + 1, x, c => match c.take? (x % 10) with
    | none => false
    | some c' => lowMatch r (x / 10) c'

private theorem lt_ten {d : ℕ} (hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)) : d < 10 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

theorem lowMatch_word (w : List ℕ) (h : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (p : ℕ) :
    lowMatch w.length (p * 10 ^ w.length + Nat.ofDigits 10 w) (ofWord w) = true := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have hd := h d List.mem_cons_self
    have hd' := lt_ten hd
    have hw := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have he : p * 10 ^ (w.length + 1) + Nat.ofDigits 10 (d :: w) =
        d + 10 * (p * 10 ^ w.length + Nat.ofDigits 10 w) := by
      rw [Nat.ofDigits_cons, pow_succ]; ring
    simp only [List.length_cons, he, lowMatch]
    have hm : (d + 10 * (p * 10 ^ w.length + Nat.ofDigits 10 w)) % 10 = d := by omega
    have hq : (d + 10 * (p * 10 ^ w.length + Nat.ofDigits 10 w)) / 10 =
        p * 10 ^ w.length + Nat.ofDigits 10 w := by omega
    rw [hm, take_cons hd, hq]
    exact hw

/-- All descendants realizing a given word constitute a path in the decimal digit tree. -/
theorem profilePath (w : List ℕ) (h : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (p : ℕ) :
    DigitPath 10 moves w.length (ofWord w) p (p * 10 ^ w.length + Nat.ofDigits 10 w.reverse) := by
  let Rep := fun (c : DigitCounts) (v : List ℕ) =>
    c = ofWord v ∧ ∀ d ∈ v, d ∈ ([1, 3, 5, 7, 9] : List ℕ)
  apply path_of_representation Rep ?_ (show Rep (ofWord w) w from ⟨rfl, h⟩)
    (fun d hd => lt_ten (h d hd)) p
  rintro _ d v ⟨rfl, hd⟩
  exact ⟨_, moves_cons (hd _ List.mem_cons_self) v, rfl, fun x hx => hd _ (List.mem_cons_of_mem _ hx)⟩

end DigitCounts

namespace DigitCounts

/-- The five multiplicities fit in five-digit base 32 for the lengths in this problem. -/
def countWeight (c : DigitCounts) : ℕ :=
  c.c1 + 32*c.c3 + 1024*c.c5 + 32768*c.c7 + 1048576*c.c9

def digitWeight : ℕ → ℕ
  | 1 => 1
  | 3 => 32
  | 5 => 1024
  | 7 => 32768
  | 9 => 1048576
  | _ => 33554432

private theorem countWeight_cons {d : ℕ} (w : List ℕ)
    (h : d ∈ ([1,3,5,7,9] : List ℕ)) :
    countWeight (ofWord (d::w)) = digitWeight d + countWeight (ofWord w) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [countWeight,ofWord,digitWeight] <;> omega

/-- The 100 packed entries give the two-digit increments. The 25 admissible
pairs are checked exhaustively in the next lemma. -/
def pairData : ℕ := 14888085409441193763910839065001322581876937390794455753965679901216026125137135580082042613535821691553484579862203277422556515469915823145108768267036417269099487981905472264861802119099429600962061207735809023772834225199942714689739810448374442664996101030565828706186440111822511484811305807328934413077103682502104947504712114405897141515966280019569795386087977527330453125718823396336842610860132537956939309302998711175638094534833645328890859080431889934010145222239420450469294366701549496174051099070743494443810427403441042160088410895386682923289900919461674249954751097977147336370084349874898607559736048303281631691645880755272633071108936692501919223012321047265478598112107310631485187464959011290009088398018144156227094736780184462664493343039249204567804477440

def pairWeight (z : ℕ) : ℕ := (pairData >>> (26*z)) &&& ((1 <<< 26)-1)

private theorem pairWeight_digits {a b : ℕ}
    (ha : a ∈ ([1,3,5,7,9] : List ℕ)) (hb : b ∈ ([1,3,5,7,9] : List ℕ)) :
    pairWeight (a+10*b) = digitWeight a + digitWeight b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def readPairs : ℕ → ℕ → ℕ → Bool
  | 0, _, budget => budget == 0
  | 1, x, budget => budget == digitWeight (x%10)
  | r+2, x, budget =>
    let w := pairWeight (x%100)
    if w ≤ budget then readPairs r (x/100) (budget-w) else false

def pairLowMatch (r x : ℕ) (c : DigitCounts) : Bool := readPairs r x (countWeight c)

private theorem oddMember_lt_ten {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) : d < 10 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega

theorem pairLowMatch_word : ∀ (w : List ℕ),
    (∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) → ∀ p : ℕ,
    pairLowMatch w.length (p * 10 ^ w.length + Nat.ofDigits 10 w) (ofWord w) = true
  | [], _, _ => by simp [pairLowMatch,readPairs,countWeight,ofWord]
  | [a], h, p => by
    have ha := h a List.mem_cons_self
    have hlt := oddMember_lt_ten ha
    have he : (p * 10 + a) % 10 = a := by omega
    simp only [pairLowMatch,List.length_cons,List.length_nil,zero_add,pow_one,Nat.ofDigits_singleton,
      readPairs,he,countWeight_cons [] ha]
    simp [countWeight,ofWord]
  | a::b::w,h,p => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a + 10*b < 100 := by have := oddMember_lt_ten ha; have := oddMember_lt_ten hb; omega
    have he : p*10^((a::b::w).length)+Nat.ofDigits 10 (a::b::w) =
        a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w) := by
      simp only [List.length_cons,pow_succ,Nat.ofDigits_cons]
      ring
    have hlow : (a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w))%100=a+10*b := by omega
    have hhigh : (a+10*b+100*(p*10^w.length+Nat.ofDigits 10 w))/100=p*10^w.length+Nat.ofDigits 10 w := by omega
    have budget : countWeight (ofWord (a::b::w)) = digitWeight a+digitWeight b+countWeight (ofWord w) := by
      rw [countWeight_cons (b::w) ha,countWeight_cons w hb,Nat.add_assoc]
    have all := pairLowMatch_word w (fun d hd => h d (by simp [hd])) p
    rw [he]
    simp only [pairLowMatch,List.length_cons,readPairs,hlow,hhigh,pairWeight_digits ha hb,budget,
      Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
    exact all

/-- Form the admissible transitions directly in digit order. -/
def directMoves (c : DigitCounts) : List (ℕ × DigitCounts) :=
  let rest := if c.c9 = 0 then [] else [(9,{c with c9:=c.c9-1})]
  let rest := if c.c7 = 0 then rest else (7,{c with c7:=c.c7-1}) :: rest
  let rest := if c.c5 = 0 then rest else (5,{c with c5:=c.c5-1}) :: rest
  let rest := if c.c3 = 0 then rest else (3,{c with c3:=c.c3-1}) :: rest
  if c.c1 = 0 then rest else (1,{c with c1:=c.c1-1}) :: rest

theorem directMoves_eq (c : DigitCounts) : directMoves c = moves c := by
  by_cases h1 : c.c1=0 <;> by_cases h3 : c.c3=0 <;> by_cases h5 : c.c5=0 <;>
    by_cases h7 : c.c7=0 <;> by_cases h9 : c.c9=0 <;> simp [directMoves,moves,take?,h1,h3,h5,h7,h9]

theorem directMoves_cons {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) (w : List ℕ) :
    (d, ofWord w) ∈ (ofWord (d::w)).directMoves := by
  rw [directMoves_eq]
  exact moves_cons hd w

end DigitCounts

/-- Search a capped decimal prefix. For at most twelve progression points,
checking just the low places suffices. Otherwise branch on the next digit. -/
def visitProfile (M R maxX : ℕ) : ℕ → DigitCounts → ℕ → Bool
  | 0, _, p => !(decide (p ≤ maxX ∧ p % M = R))
  | r + 1, c, p =>
    let k := 10 ^ (r + 1)
    let low := firstIndex (p * k) R M
    let high := firstIndex (min ((p + 1) * k) (maxX + 1)) R M
    if high - low ≤ 12 then
      (List.range (high - low)).all fun j => !(DigitCounts.pairLowMatch (r + 1) (R + (low + j) * M) c)
    else c.directMoves.all fun (d, c') => visitProfile M R maxX r c' (p * 10 + d)

def clearProfile (c : DigitCounts) (M R maxX : ℕ) : Bool := visitProfile M R maxX c.total c 0

/-- No word below the cap and in the given residue class can survive a successful search. -/
theorem visitProfile_sound {M R maxX X : ℕ} (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) (p : ℕ)
    (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hcheck : visitProfile M R maxX w.length (DigitCounts.ofWord w) p = true) : False := by
  induction w generalizing p with
  | nil =>
    simp at he
    subst X
    simp [visitProfile, hx, hr] at hcheck
  | cons d w ih =>
    have hb := (DigitCounts.profilePath (d :: w) hw p).interval
    rw [← he] at hb
    simp only [List.length_cons] at hb hcheck
    simp only [visitProfile] at hcheck
    split at hcheck
    · let lo := firstIndex (p * 10 ^ (w.length + 1)) R M
      let hi := firstIndex (min ((p + 1) * 10 ^ (w.length + 1)) (maxX + 1)) R M
      have repr : R + X / M * M = X := by
        have h := Nat.mod_add_div X M
        rwa [hr, Nat.mul_comm M] at h
      have hlo : lo ≤ X / M := (firstIndex_le_iff hM).2 (by rw [repr]; exact hb.1)
      have hhi : X / M < hi := by
        apply Nat.lt_of_not_ge
        intro hv
        have hle := (firstIndex_le_iff hM).1 (show hi ≤ X / M from hv)
        rw [repr] at hle
        have hm : X < min ((p + 1) * 10 ^ (w.length + 1)) (maxX + 1) := lt_min hb.2 (by omega)
        omega
      have hj : X / M - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
      have test := List.all_eq_true.mp hcheck (X / M - lo) hj
      change (!DigitCounts.pairLowMatch (w.length + 1) (R + (lo + (X / M - lo)) * M)
        (DigitCounts.ofWord (d :: w))) = true at test
      have hk : lo + (X / M - lo) = X / M := by omega
      rw [hk, repr] at test
      have hl := DigitCounts.pairLowMatch_word (d :: w).reverse
        (fun x h => hw x (List.mem_reverse.mp h)) p
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← he, List.length_cons] at hl
      simp [hl] at test
    · have hd := hw d List.mem_cons_self
      have hc := (List.all_eq_true.mp hcheck) (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (p*10+d) ?_ hc
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

theorem clearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1, 3, 5, 7, 9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : clearProfile c M R maxX = true) : False := by
  subst c
  apply visitProfile_sound hM hr hx (Nat.digits 10 X).reverse
    (fun d h => hd _ (List.mem_reverse.mp h)) 0
  · simp [Nat.ofDigits_digits]
  · simpa only [List.length_reverse, DigitCounts.ofWord_reverse, clearProfile,
      DigitCounts.total_ofWord hd] using hcheck

end Insolite98034

namespace Insolite98034

/-- Exhaustion of all multiplicity profiles for a fixed number of digits. -/
def testLength (test : PrefixTest) (L : ℕ) : Bool :=
  everyProfile (fun l e a b c d => verifyClass test l ⟨e,a,b,c,d⟩) L

theorem even_length_clear (test : PrefixTest) {L : ℕ} (he : Even L) :
    testLength test L = true := by
  obtain ⟨k, hk⟩ := he
  have hn : L % 2 ≠ 1 := by omega
  apply (everyProfile_iff _ _).2
  intro a b c d _
  simp [verifyClass, hn]

set_option maxRecDepth 20000 in
abbrev checked_length_1 : testLength clearProfile 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_3 : testLength clearProfile 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_5 : testLength clearProfile 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_7 : testLength clearProfile 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_9 : testLength clearProfile 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_11 : testLength clearProfile 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_13 : testLength clearProfile 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_15 : testLength clearProfile 15 = true := by decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
abbrev checked_length_17 : testLength clearProfile 17 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_19 : testLength clearProfile 19 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
abbrev checked_length_21 : testLength clearProfile 21 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 20000 in
abbrev checked_length_31 : testLength clearProfile 31 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034
open OMA.S_oeis_a098034

/-- A residual digit profile and the progression on which it must be excluded. -/
structure Family where
  counts : DigitCounts
  modulus : ℕ
  residue : ℕ
  limit : ℕ
  deriving DecidableEq

/-- The key guides the search. The returned record is subsequently compared in full. -/
def Family.key (f : Family) : ℕ :=
  let c := f.counts
  let tag := ((((c.c1 * 32 + c.c3) * 32 + c.c5) * 32 + c.c7) * 32 + c.c9)
  let scale := 10 ^ 32
  ((tag * scale + f.modulus) * scale + f.residue) * scale + f.limit

def Family.valid (f : Family) : Prop :=
  ∀ {X : ℕ}, 0 < f.modulus → X % f.modulus = f.residue → X ≤ f.limit →
    (∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ)) →
    DigitCounts.ofWord (Nat.digits 10 X) = f.counts → False

theorem family_valid_of_check (test : PrefixTest) (hs : SoundPrefixTest test) (f : Family)
    (h : test f.counts f.modulus f.residue f.limit = true) : f.valid := by
  intro X hm hr hx hd hc
  exact hs hm hr hx hd hc h

theorem V {t : PrefixTest} (hs : SoundPrefixTest t) {f : Family}
    (h : t f.counts f.modulus f.residue f.limit = true := by decide +kernel) : f.valid :=
  family_valid_of_check t hs f h

inductive FamilyTree where
  | leaf (f : Family)
  | branch (p e : ℕ) (lo hi : FamilyTree)

def FamilyTree.lookup : FamilyTree → ℕ → Family
  | .leaf f, _ => f
  | .branch p e lo hi, key => if key ≤ p * 10 ^ e then lo.lookup key else hi.lookup key

def FamilyTree.valid : FamilyTree → Prop
  | .leaf f => f.valid
  | .branch _ _ lo hi => lo.valid ∧ hi.valid

theorem FamilyTree.lookup_valid (t : FamilyTree) (h : t.valid) (key : ℕ) :
    (t.lookup key).valid := by
  induction t with
  | leaf => exact h
  | branch p e lo hi ihlo ihhi =>
    simp only [FamilyTree.lookup]
    split
    · exact ihlo h.1
    · exact ihhi h.2

def tableTest (t : FamilyTree) (c : DigitCounts) (M R limit : ℕ) : Bool :=
  let f : Family := ⟨c,M,R,limit⟩
  decide (t.lookup f.key = f)

theorem tableTest_sound (t : FamilyTree) (ht : t.valid) : SoundPrefixTest (tableTest t) := by
  intro c M R limit X hm hr hx hd hc h
  let f : Family := ⟨c,M,R,limit⟩
  have he : t.lookup f.key = f := of_decide_eq_true h
  have hv : (t.lookup f.key).valid := @FamilyTree.lookup_valid t ht f.key
  rw [he] at hv
  exact hv hm hr hx hd hc

/-- Different lengths may be discharged by different independently checked algorithms. -/
theorem minimum_of_profile_checks_by_length (test : ℕ → PrefixTest)
    (hsound : ∀ L, SoundPrefixTest (test L))
    (mem : IsInsolite proposedMinimum ∧ 5 ∈ Nat.digits 10 proposedMinimum)
    (checks : ∀ L ≤ 31, testLength (test L) L = true) :
    IsLeast {n : ℕ | IsInsolite n ∧ 5 ∈ Nat.digits 10 n} proposedMinimum := by
  refine ⟨mem, ?_⟩
  intro n hn
  by_contra! hb
  let ds := Nat.digits 10 n
  let c := DigitCounts.ofWord ds
  have h := necessary_of_candidate hn.1 hn.2 hb
  exact verifyClass_excludes (test ds.length) (hsound _) hn.1 hn.2 hb
    (everyProfile_of_total (checks ds.length h.length_le) h.total_eq)

end Insolite98034

namespace Insolite98034

def table23 : FamilyTree :=
(.branch 11633 99
(.branch 9603 99
(.branch 8 102
(.branch 67 101
(.branch 65 101
(.branch 5 102
(.leaf ⟨⟨4,11,1,1,0⟩,494344608159252249,363034321616950870,99999999999999999⟩)
(.branch 6 102
(.leaf ⟨⟨5,10,1,0,1⟩,1725161795821063971,1644294836641951597,99999999999999999⟩)
(.leaf ⟨⟨6,4,3,0,0⟩,1148640924868227,840168020240529,9999999999999⟩)))
(.branch 66 101
(.leaf ⟨⟨6,8,1,2,0⟩,631323498211610211,601730209232940982,99999999999999999⟩)
(.branch 6621 99
(.leaf ⟨⟨6,10,1,1,1⟩,41030602477217936667,33337364512739573541,9999999999999999999⟩)
(.leaf ⟨⟨6,12,0,0,3⟩,3169848602837324436399,792462150709331109099,999999999999999999999⟩))))
(.branch 7604 99
(.branch 7 102
(.leaf ⟨⟨6,15,0,0,0⟩,433812615323425443,108453153830856360,999999999999999999999⟩)
(.branch 76 101
(.leaf ⟨⟨7,7,1,1,1⟩,286841933129442663,76192388487508207,99999999999999999⟩)
(.leaf ⟨⟨7,8,1,3,0⟩,15015161796646893147,12199818959775600681,9999999999999999999⟩)))
(.branch 76352 98
(.leaf ⟨⟨7,9,0,5,0⟩,2182496090110950544623,545624022527737636155,999999999999999999999⟩)
(.branch 7636 99
(.leaf ⟨⟨7,9,1,0,2⟩,39860317282391951751,22421428471345472859,9999999999999999999⟩)
(.leaf ⟨⟨7,10,0,2,2⟩,1160007086635027582959,290001771658756895739,999999999999999999999⟩)))))
(.branch 8651 99
(.branch 8554 99
(.branch 85 101
(.leaf ⟨⟨8,1,3,1,0⟩,408356304805071,207767221487736,9999999999999⟩)
(.branch 8522 99
(.leaf ⟨⟨8,4,2,1,0⟩,32474093296241079,17378713990566514,999999999999999⟩)
(.leaf ⟨⟨8,5,1,3,0⟩,104969895053161383,27882628373495992,99999999999999999⟩)))
(.branch 86 101
(.leaf ⟨⟨8,6,1,0,2⟩,167023461713670261,70463022910454641,99999999999999999⟩)
(.branch 8620 99
(.leaf ⟨⟨8,7,1,2,1⟩,14586895563941941191,8205128754717341919,9999999999999999999⟩)
(.leaf ⟨⟨8,8,0,4,1⟩,424504955801051855919,106126238950262963979,999999999999999999999⟩))))
(.branch 95 101
(.branch 87 101
(.leaf ⟨⟨8,9,0,1,3⟩,6426479906070279237,4819859929552709427,999999999999999999999⟩)
(.branch 9 102
(.leaf ⟨⟨8,12,0,1,0⟩,162069082784720559,40517270696180139,999999999999999999999⟩)
(.leaf ⟨⟨9,0,3,0,1⟩,79104677705487,45191637165732,9999999999999⟩)))
(.branch 9538 99
(.leaf ⟨⟨9,3,2,0,1⟩,179907614738397,41463083084239,999999999999999⟩)
(.branch 96 101
(.leaf ⟨⟨9,4,1,2,1⟩,61122288000994101,25785965250419386,99999999999999999⟩)
(.leaf ⟨⟨9,5,1,4,0⟩,5338078989334644231,3002669431500737379,9999999999999999999⟩))))))
(.branch 10650 99
(.branch 10520 99
(.branch 9667 99
(.branch 9634 99
(.leaf ⟨⟨9,6,0,6,0⟩,155347721212974471279,38836930303243617819,999999999999999999999⟩)
(.branch 9635 99
(.leaf ⟨⟨9,6,1,1,2⟩,2825698192317701127,1589455233178706883,9999999999999999999⟩)
(.leaf ⟨⟨9,7,0,3,2⟩,2351772329595296517,1763829247196472387,999999999999999999999⟩)))
(.branch 97 101
(.leaf ⟨⟨9,8,0,0,4⟩,43492236852541560111,10873059213135390027,999999999999999999999⟩)
(.branch 1 103
(.leaf ⟨⟨9,11,0,0,1⟩,32757024929675823,8189256232418955,999999999999999999999⟩)
(.leaf ⟨⟨10,1,1,3,4⟩,157930557210514912257,148059897384857730240,9999999999999999999⟩))))
(.branch 10585 99
(.branch 10521 99
(.leaf ⟨⟨10,1,2,2,0⟩,65837247826077,64551364079473,999999999999999⟩)
(.branch 10553 99
(.leaf ⟨⟨10,2,1,4,0⟩,22367720391767541,9436382040276931,99999999999999999⟩)
(.leaf ⟨⟨10,3,0,2,6⟩,3366981126172667067939,841745281543166766984,999999999999999999999⟩)))
(.branch 106 101
(.leaf ⟨⟨10,3,1,1,2⟩,11829310087029813,4990490192965702,99999999999999999⟩)
(.branch 10618 99
(.leaf ⟨⟨10,4,1,3,1⟩,1034065136374760007,581661639210802503,9999999999999999999⟩)
(.leaf ⟨⟨10,5,0,5,1⟩,860631818832236997,645473864124177747,999999999999999999999⟩)))))
(.branch 11537 99
(.branch 10749 99
(.branch 10651 99
(.leaf ⟨⟨10,5,1,0,3⟩,545908898352734343,307073755323413067,9999999999999999999⟩)
(.branch 107 101
(.leaf ⟨⟨10,6,0,2,3⟩,15915997665440067951,3978999416360016987,999999999999999999999⟩)
(.leaf ⟨⟨10,8,1,0,0⟩,416709090547911,234398863433199,9999999999999999999⟩)))
(.branch 11 102
(.leaf ⟨⟨10,9,0,2,0⟩,11987443508024943,2996860877006235,999999999999999999999⟩)
(.branch 11535 99
(.leaf ⟨⟨11,0,0,10,0⟩,89925884117408725127,22481471029352181281,999999999999999999999⟩)
(.leaf ⟨⟨11,0,2,1,1⟩,445564168568631,15664365301240,999999999999999⟩))))
(.branch 116 101
(.branch 11568 99
(.leaf ⟨⟨11,1,0,4,5⟩,1232147795144120352099,308036948786030088024,999999999999999999999⟩)
(.branch 11569 99
(.leaf ⟨⟨11,1,1,3,1⟩,4328939722444533,1826271445406287,99999999999999999⟩)
(.leaf ⟨⟨11,2,0,1,7⟩,3198903959398521303279,799725989849630325819,999999999999999999999⟩)))
(.branch 11601 99
(.leaf ⟨⟨11,2,1,0,3⟩,152229520163259,49950311303569,99999999999999999⟩)
(.branch 11602 99
(.leaf ⟨⟨11,2,1,5,0⟩,378416459752446087,212859258610750923,9999999999999999999⟩)
(.leaf ⟨⟨11,3,0,7,0⟩,314948483008108677,236211362256081507,999999999999999999999⟩)))))))
(.branch 13764 99
(.branch 12650 99
(.branch 125831 98
(.branch 11699 99
(.branch 11634 99
(.leaf ⟨⟨11,3,1,2,2⟩,199775531922712263,112373736706525647,9999999999999999999⟩)
(.branch 11666 99
(.leaf ⟨⟨11,4,0,4,2⟩,5824464318658985391,1456116079664746347,999999999999999999999⟩)
(.leaf ⟨⟨11,5,0,1,4⟩,3069818986470418287,767454746617604571,999999999999999999999⟩)))
(.branch 117 101
(.leaf ⟨⟨11,5,1,0,0⟩,588491722791,156318113866,99999999999999999⟩)
(.branch 12 102
(.leaf ⟨⟨11,8,0,1,1⟩,343242543218841,257431907414130,999999999999999999999⟩)
(.leaf ⟨⟨12,0,0,3,6⟩,1170639903447012597039,292659975861753149259,999999999999999999999⟩))))
(.branch 12616 99
(.branch 12584 99
(.leaf ⟨⟨12,0,0,9,0⟩,42050524338841524527,10512631084710381131,999999999999999999999⟩)
(.branch 126 101
(.leaf ⟨⟨12,0,1,2,2⟩,55708440468219,18279332028634,99999999999999999⟩)
(.leaf ⟨⟨12,1,0,0,8⟩,607166154139760777583,151791538534940194395,999999999999999999999⟩)))
(.branch 12617 99
(.leaf ⟨⟨12,1,1,4,1⟩,73107918327454983,41123204059193427,9999999999999999999⟩)
(.branch 12649 99
(.leaf ⟨⟨12,2,0,6,1⟩,2131464537280936431,532866134320234107,999999999999999999999⟩)
(.leaf ⟨⟨12,2,1,1,3⟩,5500252460848257,5156486682045240,9999999999999999999⟩)))))
(.branch 13632 99
(.branch 12748 99
(.branch 127 101
(.leaf ⟨⟨12,3,0,3,3⟩,1123401217271067567,280850304317766891,999999999999999999999⟩)
(.branch 12714 99
(.leaf ⟨⟨12,4,0,0,5⟩,590747411564457903,147686852891114475,999999999999999999999⟩)
(.leaf ⟨⟨12,5,1,1,0⟩,6097955450139,4954588803237,9999999999999999999⟩)))
(.branch 128 101
(.leaf ⟨⟨12,6,0,3,0⟩,125609715937881,94207286953410,999999999999999999999⟩)
(.branch 13 102
(.leaf ⟨⟨12,7,0,0,2⟩,478215967381551,119553991845387,999999999999999999999⟩)
(.leaf ⟨⟨13,0,0,8,0⟩,780010113399105071,195002528349776267,999999999999999999999⟩))))
(.branch 13666 99
(.branch 13633 99
(.leaf ⟨⟨13,0,1,3,2⟩,2012819106614337,1887017912450940,9999999999999999999⟩)
(.branch 13665 99
(.leaf ⟨⟨13,1,0,5,2⟩,411109026469720047,102777256617430011,999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,0,4⟩,1480778059769883,1203132173563029,9999999999999999999⟩)))
(.branch 13698 99
(.leaf ⟨⟨13,2,0,2,4⟩,216184199842442223,54046049960610555,999999999999999999999⟩)
(.branch 137 101
(.leaf ⟨⟨13,2,1,1,0⟩,128874973941,54369129631,99999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,1⟩,6055769663559,3406370435751,9999999999999999999⟩))))))
(.branch 158 101
(.branch 14747 99
(.branch 147 101
(.branch 14 102
(.leaf ⟨⟨13,5,0,2,1⟩,175003282682991,43750820670747,999999999999999999999⟩)
(.branch 146802 98
(.leaf ⟨⟨14,0,0,4,3⟩,79112675479607343,19778168869901835,999999999999999999999⟩)
(.leaf ⟨⟨14,0,0,7,0⟩,14323393075498031,3580848268874507,999999999999999999999⟩)))
(.branch 14713 99
(.leaf ⟨⟨14,1,0,1,5⟩,41515604190786159,10378901047696539,999999999999999999999⟩)
(.branch 14714 99
(.leaf ⟨⟨14,1,1,0,1⟩,25545837429,10777150165,99999999999999999⟩)
(.leaf ⟨⟨14,2,1,2,0⟩,2216110800519,1246562325291,9999999999999999999⟩))))
(.branch 157287 98
(.branch 148 101
(.leaf ⟨⟨14,3,0,4,0⟩,64042505978031,16010626494507,999999999999999999999⟩)
(.branch 15 102
(.leaf ⟨⟨14,4,0,1,2⟩,6924796867107,1731199216776,999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,0,6⟩,318298087614087,79574521903521,999999999999999999999⟩)))
(.branch 15729 99
(.leaf ⟨⟨15,0,0,6,0⟩,259759436901167,64939859225291,999999999999999999999⟩)
(.branch 15763 99
(.leaf ⟨⟨15,1,1,1,1⟩,1275989841,1196240475,9999999999999999999⟩)
(.leaf ⟨⟨15,2,0,3,1⟩,2534131577187,633532894296,999999999999999999999⟩)))))
(.branch 178259 98
(.branch 16778 99
(.branch 159 101
(.leaf ⟨⟨15,3,0,0,3⟩,6815113821999,1703778455499,999999999999999999999⟩)
(.branch 16 102
(.leaf ⟨⟨15,6,0,0,0⟩,3723807087,930951771,999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,5,0⟩,927366242467,231841560616,999999999999999999999⟩)))
(.branch 168 101
(.leaf ⟨⟨16,0,1,0,2⟩,86012131527,48381823983,9999999999999999999⟩)
(.branch 17 102
(.leaf ⟨⟨16,1,0,2,2⟩,2493993032559,623498258139,999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,1,3⟩,488704109103,122176027275,999999999999999999999⟩))))
(.branch 189 101
(.branch 179 101
(.leaf ⟨⟨17,0,0,4,0⟩,11581485209,8686113906,999999999999999999999⟩)
(.branch 18 102
(.leaf ⟨⟨17,3,0,1,0⟩,292304943,73076235,999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,3,0⟩,1377787439,344446859,999999999999999999999⟩)))
(.branch 2 103
(.branch 19 102
(.leaf ⟨⟨18,2,0,0,1⟩,61404399,15351099,999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,2,0⟩,22470959,5617739,999999999999999999999⟩))
(.branch 21 102
(.leaf ⟨⟨20,0,0,1,0⟩,343343,85835,999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,0,0⟩,931,232,999999999999999999999⟩))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_23 : testLength (tableTest table23) 23 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

/-- Rotate a bit mask toward higher indices, wrapping at the specified width. -/
def rotateBits (width shift bits : ℕ) : ℕ :=
  ((bits <<< shift) % (2 ^ width)) ||| (bits >>> (width - shift))

theorem rotateBits_contains {T s i bits : ℕ} (hs : s < T) (hi : i < T)
    (h : bits.testBit i = true) :
    (rotateBits T s bits).testBit ((i + s) % T) = true := by
  unfold rotateBits
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hlt : i + s < T
  · left
    simpa [Nat.mod_eq_of_lt hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hlt] using h
  · right
    rw [Nat.mod_eq_sub_mod (by omega : T ≤ i + s), Nat.mod_eq_of_lt (by omega),
      Nat.testBit_shiftRight, show T - s + (i + s - T) = i by omega]
    exact h

/-- Add one freely chosen digit to the low decimal word. -/
def shiftUnion (T weight bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => rotateBits T ((weight * d) % T) bits ||| shiftUnion T weight bits ds

theorem shiftUnion_contains (T weight bits s d : ℕ) {ds : List ℕ} (hT : 0 < T)
    (hd : d ∈ ds) (hbits : bits.testBit (s % T) = true) :
    (shiftUnion T weight bits ds).testBit ((s + weight * d) % T) = true := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [shiftUnion, Nat.testBit_or, Bool.or_eq_true]
      left
      rw [Nat.add_mod]
      exact rotateBits_contains (Nat.mod_lt _ hT) (Nat.mod_lt _ hT) hbits
    · rw [shiftUnion, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih hd)

/-- Successively add the allowed digits in the units, tens, ... places. -/
def digitsMask (T : ℕ) (allowed : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | n + 1, w, bits => digitsMask T allowed n (10 * w) (shiftUnion T w bits allowed)

theorem digitsMask_contains (T : ℕ) (allowed word : List ℕ) (hT : 0 < T)
    (hw : ∀ d ∈ word, d ∈ allowed) (s weight bits : ℕ) (h : bits.testBit (s % T) = true) :
    (digitsMask T allowed word.length weight bits).testBit
      ((s + weight * Nat.ofDigits 10 word) % T) = true := by
  induction word generalizing s weight bits with
  | nil => simpa [digitsMask] using h
  | cons d word ih =>
    have hs := shiftUnion_contains T weight bits s d hT (hw d (by simp)) h
    have ht := ih (fun a ha => hw a (by simp [ha])) (s + weight * d)
      (10 * weight) (shiftUnion T weight bits allowed) hs
    rw [List.length_cons, digitsMask, Nat.ofDigits_cons]
    rw [show s + weight * (d + 10 * Nat.ofDigits 10 word) =
      s + weight * d + 10 * weight * Nat.ofDigits 10 word by ring]
    exact ht

/-- A mask on progression indices: the first bit represents minus residue times inverse. -/
def progressionMask (T inv residue digits : ℕ) (allowed : List ℕ) : ℕ :=
  let start := T - residue * inv % T
  digitsMask T allowed digits inv (1 <<< (start % T))

/-- Every progression index with an allowed low decimal word is marked. The modulus
inverse is needed only modulo the power of ten on which the mask is built. -/
theorem progression_index_marked {T modulus residue inv j : ℕ} (hT : 0 < T)
    (hinv : modulus * inv ≡ 1 [MOD T]) {allowed word : List ℕ}
    (hw : ∀ d ∈ word, d ∈ allowed)
    (hword : Nat.ofDigits 10 word ≡ residue + j * modulus [MOD T]) :
    (progressionMask T inv residue word.length allowed).testBit (j % T) = true := by
  let s := T - residue * inv % T
  have hstart : (1 <<< (s % T)).testBit (s % T) = true := by simp
  have marked := digitsMask_contains T allowed word hT hw s inv _ hstart
  have hs : s + residue * inv ≡ 0 [MOD T] := by
    calc
      s + residue * inv ≡ s + residue * inv % T [MOD T] :=
        (Nat.mod_modEq _ _).symm.add_left _
      _ = T := by dsimp [s]; have := Nat.mod_lt (residue * inv) hT; omega
      _ ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl T)
  have hindex : s + inv * Nat.ofDigits 10 word ≡ j [MOD T] := by
    calc
      s + inv * Nat.ofDigits 10 word ≡ s + inv * (residue + j * modulus) [MOD T] :=
        (hword.mul_left inv).add_left s
      _ = (s + residue * inv) + j * (modulus * inv) := by ring
      _ ≡ 0 + j * 1 [MOD T] := hs.add (hinv.mul_left j)
      _ = j := by simp
  rwa [show (s + inv * Nat.ofDigits 10 word) % T = j % T from hindex] at marked

/-- Read a consecutive window of the periodic mask, including a possible wrap. -/
def bitsWindow (T bits start count : ℕ) : ℕ :=
  let low := bits % 2 ^ T
  ((low ||| (low <<< T)) >>> (start % T)) % 2 ^ count

theorem bitsWindow_contains {T bits start count i : ℕ} (hT : 0 < T)
    (hcount : count ≤ T) (hi : i < count) (hb : bits.testBit ((start + i) % T) = true) :
    (bitsWindow T bits start count).testBit i = true := by
  have hstart := Nat.mod_lt start hT
  have hj : (start + i) % T = (start % T + i) % T := by simp
  rw [hj] at hb
  simp only [bitsWindow, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true]
  by_cases hlow : start % T + i < T
  · left
    simpa [Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt hlow, hlow] using hb
  · right
    have hwrap : start % T + i - T < T := by omega
    rw [Nat.mod_eq_sub_mod (by omega : T ≤ start % T + i), Nat.mod_eq_of_lt hwrap] at hb
    simpa [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, show T ≤ start % T + i by omega,
      hwrap] using hb

/-- Visit only set bits. Returning false on fuel exhaustion keeps every successful
test sound, even when the caller supplies a small fuel bound. -/
def checkSetBits (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, bits => bits == 0
  | _ + 1, 0 => true
  | fuel + 1, v + 1 =>
    let i := (v + 1).log2
    test i && checkSetBits test fuel ((v + 1) % 2 ^ i)

theorem checkSetBits_sound {test : ℕ → Bool} {fuel bits i : ℕ}
    (hc : checkSetBits test fuel bits = true) (hb : bits.testBit i = true) : test i = true := by
  induction fuel generalizing bits with
  | zero =>
    have hz : bits = 0 := by simpa [checkSetBits] using hc
    simp [hz] at hb
  | succ fuel ih =>
    cases bits with
    | zero => simp at hb
    | succ v =>
      change (test (v+1).log2 && checkSetBits test fuel ((v+1) % 2 ^ (v+1).log2)) = true at hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨hhigh, hrest⟩ := hc
      have hle : i ≤ (v+1).log2 := (Nat.le_log2 (by omega)).2 (Nat.ge_two_pow_of_testBit hb)
      by_cases he : i = (v+1).log2
      · exact he ▸ hhigh
      · apply ih hrest
        simpa [Nat.testBit_mod_two_pow, show i < (v+1).log2 by omega] using hb

/-- A successful window computation covers every marked index in that interval. -/
theorem marked_window_sound {T bits start count fuel j : ℕ} (hT : 0 < T)
    (hcount : count ≤ T) (hl : start ≤ j) (hr : j < start + count)
    (test : ℕ → Bool) (hmarked : bits.testBit (j % T) = true)
    (hcheck : checkSetBits (fun i => test (start + i)) fuel (bitsWindow T bits start count) = true) :
    test j = true := by
  have hi : j - start < count := by omega
  have he : start + (j - start) = j := by omega
  have hw := bitsWindow_contains hT hcount hi (show bits.testBit ((start + (j - start)) % T) = true
    by rwa [he])
  simpa [he] using checkSetBits_sound hcheck hw

/-- Recursively split a bit window into halves. A zero half finishes immediately. -/
def checkBitTree (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, start, bits => bits == 0 || test start
  | k + 1, start, bits =>
    if bits = 0 then true
    else
      let half := 2 ^ k
      checkBitTree test k start (bits % 2 ^ half) &&
        checkBitTree test k (start + half) (bits >>> half)

theorem checkBitTree_sound {test : ℕ → Bool} {k start bits i : ℕ}
    (hc : checkBitTree test k start bits = true) (hi : i < 2 ^ k) (hb : bits.testBit i = true) :
    test (start + i) = true := by
  induction k generalizing start bits i with
  | zero =>
    have hn : bits ≠ 0 := by rintro rfl; simp at hb
    have he : i = 0 := by simpa using hi
    simpa [checkBitTree, hn, he] using hc
  | succ k ih =>
    have hn : bits ≠ 0 := by rintro rfl; simp at hb
    simp only [checkBitTree, hn, if_false, Bool.and_eq_true] at hc
    by_cases hlow : i < 2 ^ k
    · exact ih hc.1 hlow
        (by simpa [Nat.testBit_mod_two_pow, hlow] using hb)
    · have he : 2 ^ k + (i - 2 ^ k) = i := by omega
      have hhigh : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at hi; omega
      have hb' : (bits >>> (2 ^ k)).testBit (i - 2 ^ k) = true := by
        simpa [Nat.testBit_shiftRight, he] using hb
      have ht := ih hc.2 hhigh hb'
      simpa [Nat.add_assoc, he] using ht

theorem marked_tree_window_sound {T bits start count height j : ℕ} (hT : 0 < T)
    (hperiod : count ≤ T) (hsize : count ≤ 2 ^ height) (hl : start ≤ j)
    (hr : j < start + count) (test : ℕ → Bool) (hmarked : bits.testBit (j % T) = true)
    (hcheck : checkBitTree test height start (bitsWindow T bits start count) = true) :
    test j = true := by
  have hi : j - start < count := by omega
  have he : start + (j - start) = j := by omega
  have hw := bitsWindow_contains hT hperiod hi
    (show bits.testBit ((start + (j - start)) % T) = true by rwa [he])
  simpa [he] using checkBitTree_sound hcheck (hi.trans_le hsize) hw

end Insolite98034

namespace Insolite98034

/-- A decimal word in the most-significant-first order used in the prefix search. -/
def decimalWord (ds : List ℕ) : ℕ := Nat.ofDigits 10 ds.reverse

@[simp] theorem decimalWord_nil : decimalWord [] = 0 := rfl

theorem decimalWord_cons (a : ℕ) (ds : List ℕ) :
    decimalWord (a :: ds) = a * 10 ^ ds.length + decimalWord ds := by
  simp [decimalWord, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

theorem decimalWord_lt_pow {ds : List ℕ} (h : ∀ x ∈ ds, x < 10) :
    decimalWord ds < 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [decimalWord_cons, List.length_cons, pow_succ]
    nlinarith [Nat.mul_le_mul_right (10 ^ xs.length) (show x + 1 ≤ 10 by omega)]

/-- In most-significant-first order the sorted extreme of a multiset minimizes
or maximizes the decimal value among all permutations of its entries. -/
theorem decimalWord_le_sorted_perm {xs ys : List ℕ} (hp : xs.Perm ys)
    (hb : ∀ d ∈ xs, d < 10)
    (hs : xs.Pairwise (· ≤ ·) ∨ ys.Pairwise (· ≥ ·)) : decimalWord xs ≤ decimalWord ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using hp.length_eq)
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using hp.length_eq
      have hb' : ∀ d ∈ xs, d < 10 := fun d hd => hb d (List.mem_cons_of_mem _ hd)
      rw [decimalWord_cons, decimalWord_cons, ← hlen]
      by_cases hxy : x = y
      · subst y
        apply Nat.add_le_add_left
        exact ih (hp.cons_inv) hb' (hs.imp (fun h => h.tail) (fun h => h.tail))
      · have hlt : x < y := by
          apply lt_of_le_of_ne _ hxy
          rcases hs with hs | hs
          · have hy : y ∈ x :: xs := hp.mem_iff.mpr List.mem_cons_self
            exact (List.pairwise_cons.mp hs).1 y ((List.mem_cons.mp hy).resolve_left (Ne.symm hxy))
          · have hx : x ∈ y :: ys := hp.mem_iff.mp List.mem_cons_self
            exact (List.pairwise_cons.mp hs).1 x ((List.mem_cons.mp hx).resolve_left hxy)
        have hword := decimalWord_lt_pow hb'
        have hprod := Nat.mul_le_mul_right (10 ^ xs.length) (show x + 1 ≤ y by omega)
        nlinarith

def minRest (digits : List ℕ) := decimalWord (digits.mergeSort (· ≤ ·))

def maxRest (digits : List ℕ) := decimalWord (digits.mergeSort (· ≥ ·))

theorem prefix_extremes {rest digits : List ℕ} (pfx : ℕ) (hp : rest.Perm digits)
    (hb : ∀ d ∈ digits, d < 10) :
    pfx * 10 ^ digits.length + minRest digits ≤ pfx * 10 ^ digits.length + decimalWord rest ∧
    pfx * 10 ^ digits.length + decimalWord rest ≤ pfx * 10 ^ digits.length + maxRest digits := by
  constructor <;> apply Nat.add_le_add_left
  · exact decimalWord_le_sorted_perm ((List.mergeSort_perm digits _).trans hp.symm)
      (fun d hd => hb d ((List.mergeSort_perm digits _).mem_iff.mp hd))
      (.inl (List.pairwise_mergeSort' (· ≤ ·) digits))
  · exact decimalWord_le_sorted_perm (hp.trans (List.mergeSort_perm digits _).symm)
      (fun d hd => hb d (hp.mem_iff.mp hd)) (.inr (List.pairwise_mergeSort' (· ≥ ·) digits))

/-- All members of one residue class in the inclusive interval from `lo` to `hi`. -/
def progressionWindow (lo hi residue modulus : ℕ) : List ℕ :=
  let a := firstIndex lo residue modulus
  let b := firstIndex (hi + 1) residue modulus
  (List.range (b - a)).map (fun j => residue + (a + j) * modulus)

theorem mem_progressionWindow {lo hi residue modulus x : ℕ}
    (hm : 0 < modulus) (hr : residue < modulus) :
    x ∈ progressionWindow lo hi residue modulus ↔ lo ≤ x ∧ x ≤ hi ∧ x % modulus = residue := by
  let a := firstIndex lo residue modulus
  let b := firstIndex (hi + 1) residue modulus
  change x ∈ (List.range (b - a)).map (fun j => residue + (a + j) * modulus) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := List.mem_range.1 hj
    have hlo := (firstIndex_le_iff hm).1 (show firstIndex lo residue modulus ≤ a + j by omega)
    have hb : ¬hi + 1 ≤ residue + (a + j) * modulus := fun h =>
      (show ¬b ≤ a + j by omega) ((firstIndex_le_iff hm).2 h)
    exact ⟨hlo, by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]⟩
  · rintro ⟨hlo, hhi, hx⟩
    have heq : residue + x / modulus * modulus = x := by
      simpa only [hx, Nat.mul_comm modulus] using Nat.mod_add_div x modulus
    have ha : a ≤ x / modulus := (firstIndex_le_iff hm).2 (heq.symm ▸ hlo)
    have hb : x / modulus < b := by
      by_contra! hn
      have hh := (firstIndex_le_iff hm).1 (show firstIndex (hi+1) residue modulus ≤ x/modulus from hn)
      omega
    refine ⟨x / modulus - a, List.mem_range.2 (by omega), ?_⟩
    have hj : a + (x / modulus - a) = x / modulus := by omega
    simpa only [hj] using heq

/-- A capped progression check rejects every possible completion of this digit profile. -/
theorem reject_prefix_of_all {rest digits : List ℕ} {pfx residue modulus cap x : ℕ}
    (accept : ℕ → Bool) (hm : 0 < modulus) (hr : residue < modulus)
    (hp : rest.Perm digits) (hb : ∀ d ∈ digits, d < 10)
    (hx : x = pfx * 10 ^ digits.length + decimalWord rest) (hcap : x ≤ cap)
    (hres : x % modulus = residue)
    (hcheck : (progressionWindow (pfx * 10 ^ digits.length + minRest digits)
        (min cap (pfx * 10 ^ digits.length + maxRest digits)) residue modulus).all
          (fun t => !accept t) = true) : accept x = false := by
  obtain ⟨hlo, hhi⟩ := prefix_extremes pfx hp hb
  rw [← hx] at hlo hhi
  have hmem := (mem_progressionWindow hm hr).2 ⟨hlo, le_min hcap hhi, hres⟩
  simpa using List.all_eq_true.1 hcheck x hmem

end Insolite98034

namespace Insolite98034

/-- Append a repeated digit. For `scale = 10 ^ k`, the quotient `scale / 9`
is a string of `k` ones. -/
private def appendBlock (pfx digit scale : ℕ) : ℕ :=
  pfx * scale + digit * (scale / 9)

/-- Smallest and largest possible high word with these five digit counts. -/
def profileBounds (c : DigitCounts) : ℕ × ℕ :=
  let a := 10 ^ c.c1
  let b := 10 ^ c.c3
  let e := 10 ^ c.c5
  let f := 10 ^ c.c7
  let g := 10 ^ c.c9
  (appendBlock (appendBlock (appendBlock (appendBlock (a / 9) 3 b) 5 e) 7 f) 9 g,
   appendBlock (appendBlock (appendBlock (appendBlock (9 * (g / 9)) 7 f) 5 e) 3 b) 1 a)

private theorem word_append (xs ys : List ℕ) :
    decimalWord (xs ++ ys) = decimalWord xs * 10 ^ ys.length + decimalWord ys := by
  simp [decimalWord, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

private theorem block_succ (k : ℕ) : 10 ^ (k + 1) / 9 = (10 ^ k / 9) * 10 + 1 := by
  have hmod : 10 ^ k % 9 = 1 := by
    simpa [Nat.ModEq] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  rw [pow_succ]
  omega

private theorem repeated_word (n d : ℕ) :
    decimalWord (List.replicate n d) = d * (10 ^ n / 9) := by
  induction n with
  | zero => simp [decimalWord]
  | succ n ih =>
    rw [List.replicate_succ', word_append, ih, block_succ]
    simp [decimalWord]
    ring

private theorem word_append_block (xs : List ℕ) (n d : ℕ) :
    decimalWord (xs ++ List.replicate n d) = appendBlock (decimalWord xs) d (10 ^ n) := by
  rw [word_append, repeated_word, List.length_replicate]
  rfl

private def ascending (c : DigitCounts) : List ℕ :=
  List.replicate c.c1 1 ++ List.replicate c.c3 3 ++ List.replicate c.c5 5 ++
    List.replicate c.c7 7 ++ List.replicate c.c9 9

private theorem ascending_perm {w : List ℕ}
    (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (ascending (DigitCounts.ofWord w)).Perm w := by
  apply List.perm_iff_count.mpr
  intro d
  by_cases hd : d ∈ ([1, 3, 5, 7, 9] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      simp [ascending, DigitCounts.ofWord, List.count_replicate]
  · have hn : d ∉ w := fun h => hd (hw d h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    rcases hd with ⟨h1, h3, h5, h7, h9⟩
    simp [ascending, DigitCounts.ofWord, List.count_replicate,
      Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h7, Ne.symm h9, List.count_eq_zero.mpr hn]

private theorem ascending_sorted (c : DigitCounts) : (ascending c).Pairwise (· ≤ ·) := by
  simp only [ascending, List.pairwise_append, List.pairwise_replicate_of_refl,
    List.mem_replicate, List.mem_append, true_and]
  grind

private theorem ascending_value (c : DigitCounts) : decimalWord (ascending c) = (profileBounds c).1 := by
  simp only [ascending, profileBounds, word_append_block, repeated_word, one_mul]

private theorem descending_value (c : DigitCounts) :
    decimalWord (ascending c).reverse = (profileBounds c).2 := by
  simp only [ascending, profileBounds, List.reverse_append, List.reverse_replicate,
    ← List.append_assoc, word_append_block, repeated_word]

theorem profileBounds_sound {w : List ℕ}
    (hw : ∀ d ∈ w, d ∈ ([1, 3, 5, 7, 9] : List ℕ)) :
    (profileBounds (DigitCounts.ofWord w)).1 ≤ decimalWord w ∧
      decimalWord w ≤ (profileBounds (DigitCounts.ofWord w)).2 := by
  let c := DigitCounts.ofWord w
  have hp := ascending_perm hw
  have hlt : ∀ d ∈ w, d < 10 := by
    intro d hd
    have := hw d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  rw [← ascending_value, ← descending_value]
  exact ⟨decimalWord_le_sorted_perm hp (fun d hd => hlt d (hp.mem_iff.mp hd))
      (.inl (ascending_sorted c)),
    decimalWord_le_sorted_perm (hp.symm.trans (List.reverse_perm _).symm) hlt
      (.inr (List.pairwise_reverse.mpr (ascending_sorted c)))⟩

end Insolite98034

namespace Insolite98034

private def activeDigits (c : DigitCounts) : List ℕ :=
  [1,3,5,7,9].filter (fun d => (c.take? d).isSome)

private theorem mem_activeDigits {d : ℕ} {w : List ℕ} (hd : d ∈ w)
    (ha : d ∈ ([1,3,5,7,9] : List ℕ)) : d ∈ activeDigits (DigitCounts.ofWord w) := by
  apply List.mem_filter.mpr
  refine ⟨ha, ?_⟩
  have hpos := List.count_pos_iff.mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [DigitCounts.take?, DigitCounts.ofWord, Nat.ne_of_gt hpos]

/-- Check the few exact candidates directly; handle larger intervals by their set bits. -/
private def bitWindowCheck (T mask start count : ℕ) (test : ℕ → Bool) : Bool :=
  if count ≤ 4 then (List.range count).all fun i => test (start+i)
  else checkBitTree test 10 start (bitsWindow T mask start count)

private theorem bitWindowCheck_sound {T mask start count j : ℕ} (hT : 0 < T)
    (hcount : count ≤ min T 1024) (hl : start ≤ j) (hr : j < start + count)
    (test : ℕ → Bool) (hm : mask.testBit (j % T) = true)
    (hc : bitWindowCheck T mask start count test = true) : test j = true := by
  simp only [bitWindowCheck] at hc
  split at hc
  · have h := List.all_eq_true.mp hc (j - start) (List.mem_range.mpr (by omega))
    simpa [show start + (j - start) = j by omega] using h
  · exact marked_tree_window_sound hT (hcount.trans (min_le_left _ _))
      (hcount.trans (min_le_right _ _)) hl hr test hm hc

def bitVisit (T mask M R maxX : ℕ) : ℕ → DigitCounts → ℕ → Bool
  | 0, _, p => !(decide (p ≤ maxX ∧ p % M = R))
  | r + 1, c, p =>
    let base := p * 10 ^ (r + 1)
    let bounds := profileBounds c
    let lo := firstIndex (base + bounds.1) R M
    let hi := firstIndex (min (base + bounds.2) maxX + 1) R M
    if hi - lo ≤ min T 1024 then
      bitWindowCheck T mask lo (hi-lo) fun j => !(DigitCounts.pairLowMatch (r+1) (R+j*M) c)
    else c.directMoves.all fun (d,c') => bitVisit T mask M R maxX r c' (p*10+d)

theorem bitVisit_sound {T mask M R maxX X : ℕ} (hM : 0 < M) (hr : X % M = R)
    (hx : X ≤ maxX) (hT : 0 < T) (hm : mask.testBit (X / M % T) = true)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (p : ℕ)
    (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : bitVisit T mask M R maxX w.length (DigitCounts.ofWord w) p = true) : False := by
  induction w generalizing p with
  | nil =>
    simp at he
    subst X
    simp [bitVisit, hx, hr] at hc
  | cons d w ih =>
    let c := DigitCounts.ofWord (d :: w)
    let base := p * 10 ^ (w.length + 1)
    let lo := firstIndex (base + (profileBounds c).1) R M
    let hi := firstIndex (min (base + (profileBounds c).2) maxX + 1) R M
    have hb := profileBounds_sound hw
    have hlow : base + (profileBounds c).1 ≤ X := by
      rw [he]
      exact Nat.add_le_add_left hb.1 _
    have hhigh : X ≤ base + (profileBounds c).2 := by
      rw [he]
      exact Nat.add_le_add_left hb.2 _
    have repr : R + X / M * M = X := by
      simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
    have hlo : lo ≤ X / M := (firstIndex_le_iff hM).2 (by rw [repr]; exact hlow)
    have hhi : X / M < hi := by
      apply Nat.lt_of_not_ge
      intro h
      have h' := (firstIndex_le_iff hM).1 (show hi ≤ X / M from h)
      rw [repr] at h'
      omega
    simp only [List.length_cons, bitVisit] at hc
    split at hc
    · rename_i small
      let test := fun j => !(DigitCounts.pairLowMatch (w.length+1) (R+j*M) c)
      have q := bitWindowCheck_sound hT (show hi-lo ≤ min T 1024 from small) hlo
        (show X/M < lo + (hi-lo) by omega) test hm hc
      have hl := DigitCounts.pairLowMatch_word (d :: w).reverse (fun x ht => hw x (List.mem_reverse.mp ht)) p
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← he, List.length_cons] at hl
      simp [test, c, repr, hl] at q
    · have hc' := List.all_eq_true.mp hc (d, DigitCounts.ofWord w)
        (DigitCounts.directMoves_cons (hw d List.mem_cons_self) w)
      apply ih (fun x h => hw x (List.mem_cons_of_mem _ h)) (p * 10 + d) ?_ hc'
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

/-- Profile filter with a selectable decimal ending width. -/
def bitClearProfileWith (width : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let k := min width c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  if M * inv % T = 1 % T then
    bitVisit T (progressionMask T inv R k (activeDigits c)) M R maxX c.total c 0
  else clearProfile c M R maxX

def bitClearProfile := bitClearProfileWith 5

theorem bitClearProfileWith_sound {width : ℕ} {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : bitClearProfileWith width c M R maxX = true) : False := by
  subst c
  let c := DigitCounts.ofWord (Nat.digits 10 X)
  let k := min width c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  have hk : k ≤ (Nat.digits 10 X).length := (min_le_right _ _).trans_eq (DigitCounts.total_ofWord hd)
  let w := (Nat.digits 10 X).take k
  have hw : w.length = k := by simp [w, List.length_take, hk]
  have he : Nat.ofDigits 10 w = X % T := (Nat.self_mod_pow_eq_ofDigits_take k X (by decide : 2 ≤ 10)).symm
  have repr : R + X / M * M = X := by
    simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
  simp only [bitClearProfileWith] at hcheck
  split at hcheck
  · rename_i hinv
    have hp : 0 < T := Nat.pow_pos (by decide)
    have hl : ∀ d ∈ w, d ∈ activeDigits c := fun d h =>
      mem_activeDigits (List.mem_of_mem_take h) (hd d (List.mem_of_mem_take h))
    have hm := progression_index_marked (T := T) (modulus := M) (residue := R)
      (inv := inv) (j := X/M) hp hinv hl
      (show Nat.ofDigits 10 w ≡ R + X / M * M [MOD T] by rw [he, repr]; exact Nat.mod_modEq _ _)
    rw [hw] at hm
    apply bitVisit_sound hM hr hx hp hm (Nat.digits 10 X).reverse
      (fun d h => hd d (List.mem_reverse.mp h)) 0
    · simp [Nat.ofDigits_digits]
    · change bitVisit T (progressionMask T inv R k (activeDigits c)) M R maxX c.total c 0 = true at hcheck
      rw [List.length_reverse, DigitCounts.ofWord_reverse, ← DigitCounts.total_ofWord hd]
      exact hcheck
  · exact clearProfile_sound hM hr hx hd rfl hcheck

theorem bitClearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : bitClearProfile c M R maxX = true) : False :=
  bitClearProfileWith_sound hM hr hx hd hc hcheck

end Insolite98034

namespace Insolite98034
namespace HistogramDP

/-- One residue mask for each choice of the four digit counts other than the ones.
The length of the remaining word determines the number of ones. -/
abbrev Layer := Array (Array (Array (Array ℕ)))

def bounded (a b : DigitCounts) : Prop :=
  a.c3 ≤ b.c3 ∧ a.c5 ≤ b.c5 ∧ a.c7 ≤ b.c7 ∧ a.c9 ≤ b.c9

def lookup (a : Layer) (c : DigitCounts) : ℕ :=
  (((a.getD c.c3 #[]).getD c.c5 #[]).getD c.c7 #[]).getD c.c9 0

def tabulate (b : DigitCounts) (n : ℕ) (f : DigitCounts → ℕ) : Layer :=
  Array.ofFn fun i : Fin (b.c3+1) => Array.ofFn fun j : Fin (b.c5+1) =>
  Array.ofFn fun k : Fin (b.c7+1) => Array.ofFn fun l : Fin (b.c9+1) =>
    f ⟨n-i-j-k-l, i, j, k, l⟩

private theorem getD_ofFn {α : Type} {n i : ℕ} (f : Fin n → α) (z : α) (h : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,h⟩ := by
  simp [Array.getD, h]

theorem lookup_tabulate {b c : DigitCounts} {n : ℕ} (f : DigitCounts → ℕ)
    (hc : bounded c b) (hn : c.total = n) : lookup (tabulate b n f) c = f c := by
  obtain ⟨h3,h5,h7,h9⟩ := hc
  simp only [lookup,tabulate,getD_ofFn _ _ (Nat.lt_succ_of_le h3),
    getD_ofFn _ _ (Nat.lt_succ_of_le h5), getD_ofFn _ _ (Nat.lt_succ_of_le h7),
    getD_ofFn _ _ (Nat.lt_succ_of_le h9)]
  congr 1
  obtain ⟨u,v,w,x,y⟩ := c
  change DigitCounts.mk (n-v-w-x-y) v w x y = DigitCounts.mk u v w x y
  congr 1
  change u+v+w+x+y = n at hn
  omega

/-- Rotate each predecessor mask by the contribution of the leading digit. -/
def joinMoves (q weight : ℕ) (prev : Layer) : List (ℕ × DigitCounts) → ℕ
  | [] => 0
  | (d,c) :: others => rotateBits q ((d * weight) % q) (lookup prev c) ||| joinMoves q weight prev others

theorem joinMoves_contains {q w x d : ℕ} {c : DigitCounts} {a : Layer} {moves : List (ℕ × DigitCounts)}
    (hq : 0 < q) (hm : (d,c) ∈ moves) (hh : (lookup a c).testBit (x % q) = true) :
    (joinMoves q w a moves).testBit ((x + d*w) % q) = true := by
  induction moves with
  | nil => simp at hm
  | cons item items ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst item
      rw [joinMoves, Nat.testBit_or, Bool.or_eq_true]
      left
      rw [Nat.add_mod]
      exact rotateBits_contains (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hh
    · rcases item with ⟨d',c'⟩
      rw [joinMoves, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih h)

/-- The head is the residue table for length `r`, followed by the preceding tables. -/
def layers (b : DigitCounts) (q : ℕ) : ℕ → List Layer
  | 0 => [tabulate b 0 (fun c => if c.total = 0 then 1 else 0)]
  | r+1 =>
    let a := layers b q r
    tabulate b (r+1) (fun c => joinMoves q (10^r) (a.headD #[]) c.directMoves) :: a

private theorem bounded_tail {d : ℕ} {w : List ℕ} {b : DigitCounts}
    (h : bounded (DigitCounts.ofWord (d::w)) b) : bounded (DigitCounts.ofWord w) b := by
  have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
  exact ⟨(sub.count_le 3).trans h.1, (sub.count_le 5).trans h.2.1,
    (sub.count_le 7).trans h.2.2.1, (sub.count_le 9).trans h.2.2.2⟩

theorem layers_contains {q : ℕ} (b : DigitCounts) (hq : 0 < q) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b) :
    (lookup ((layers b q w.length).headD #[]) (DigitCounts.ofWord w)).testBit
      (Nat.ofDigits 10 w.reverse % q) = true := by
  induction w with
  | nil =>
    rw [List.length_nil, layers, List.headD_cons, lookup_tabulate (n:=0) _ hb (by rfl)]
    simp [DigitCounts.ofWord,DigitCounts.total]
  | cons d w ih =>
    have ht := ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx)) (bounded_tail hb)
    have h := joinMoves_contains (w:=10^w.length) hq (DigitCounts.directMoves_cons (hw _ List.mem_cons_self) w) ht
    rw [List.length_cons, layers, List.headD_cons, lookup_tabulate (n:=w.length+1) _ hb (by simpa only [List.length_cons] using DigitCounts.total_ofWord hw)]
    simpa [List.reverse_cons,Nat.ofDigits_append,Nat.mul_comm] using h

def possible (q R base : ℕ) (a : List Layer) (c : DigitCounts) : Bool :=
  (lookup (a.headD #[]) c).testBit ((R + (q - base % q)) % q)

theorem possible_word {M R X q base : ℕ} (hq : 0 < q) (hdiv : q ∣ M)
    (hr : X % M = R) (b : DigitCounts) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (he : X = base + Nat.ofDigits 10 w.reverse) :
    possible q R base (layers b q w.length) (DigitCounts.ofWord w) = true := by
  let off := q - base % q
  have hbase : base + off ≡ 0 [MOD q] := calc
    base + off ≡ base % q + off [MOD q] := (Nat.mod_modEq base _).symm.add_right off
    _ = q := Nat.add_sub_of_le (Nat.mod_lt _ hq).le
    _ ≡ 0 [MOD q] := Nat.modulus_modEq_zero
  have hx : X ≡ R [MOD q] := (show X ≡ R [MOD M] from by rw [←hr]; exact (Nat.mod_modEq X M).symm).of_dvd hdiv
  have hs : Nat.ofDigits 10 w.reverse ≡ R + off [MOD q] := calc
    Nat.ofDigits 10 w.reverse = 0 + Nat.ofDigits 10 w.reverse := (Nat.zero_add _).symm
    _ ≡ (base + off) + Nat.ofDigits 10 w.reverse [MOD q] := hbase.symm.add_right _
    _ = X + off := by rw [he]; omega
    _ ≡ R + off [MOD q] := hx.add_right off
  unfold possible
  rw [← show Nat.ofDigits 10 w.reverse % q = (R + (q-base%q)) % q from hs]
  exact layers_contains b hq w hw hb

/-- At each prefix, reject it when one exact remaining histogram mask excludes
its residue. A short progression is checked directly against the digits. -/
def visit (M R maxX q t : ℕ) : ℕ → DigitCounts → ℕ → List Layer → List Layer → Bool
  | 0,c,p,_,_ => visitProfile M R maxX 0 c p
  | r+1,c,p,a,b =>
    let weight := 10^(r+1)
    let base := p*weight
    if possible q R base a c && possible t R base b c then
      let low := firstIndex base R M
      let high := firstIndex (min ((p+1)*weight) (maxX+1)) R M
      if high-low ≤ 12 then visitProfile M R maxX (r+1) c p
      else c.directMoves.all fun (d,c') => visit M R maxX q t r c' (p*10+d) a.tail b.tail
    else true

theorem visit_sound {M R maxX X q t : ℕ} (hq : 0 < q) (ht : 0 < t) (hqM : q ∣ M) (htM : t ∣ M)
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX) (b : DigitCounts)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (p : ℕ) (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : visit M R maxX q t w.length (DigitCounts.ofWord w) p
      (layers b q w.length) (layers b t w.length) = true) : False := by
  induction w generalizing p with
  | nil => exact visitProfile_sound hM hr hx [] hw p he hc
  | cons d w ih =>
    have h1 := possible_word hq hqM hr b (d::w) hw hb he
    have h2 := possible_word ht htM hr b (d::w) hw hb he
    simp only [List.length_cons] at h1 h2 hc
    simp only [visit, h1, h2, Bool.true_and, if_true] at hc
    split at hc
    · exact visitProfile_sound hM hr hx (d::w) hw p he hc
    · have hd := hw d List.mem_cons_self
      have hstep := List.all_eq_true.mp hc (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (bounded_tail hb) (p*10+d) ?_ hstep
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

end HistogramDP

/-- Two factors of the original modulus give independent necessary tests for every prefix. -/
def dpClearProfile (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let q := M.gcd 531441
  let t := M.gcd 117649
  HistogramDP.visit M R maxX q t c.total c 0
    (HistogramDP.layers c q c.total) (HistogramDP.layers c t c.total)

theorem dpClearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : dpClearProfile c M R maxX = true) : False := by
  subst c
  let w := (Nat.digits 10 X).reverse
  apply HistogramDP.visit_sound (q:=M.gcd 531441) (t:=M.gcd 117649)
    (Nat.gcd_pos_of_pos_left _ hM) (Nat.gcd_pos_of_pos_left _ hM)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hM hr hx (DigitCounts.ofWord (Nat.digits 10 X)) w
    (fun d h => hd d (List.mem_reverse.mp h)) (by simp [w, HistogramDP.bounded]) 0
  · simp [w, Nat.ofDigits_digits]
  · simpa only [w, List.length_reverse,DigitCounts.ofWord_reverse,dpClearProfile,DigitCounts.total_ofWord hd] using hcheck

end Insolite98034

namespace Insolite98034
namespace HistogramDP

/-- Split off the digit sum, which is prescribed by the histogram. -/
def weightedValue : List ℕ → ℕ
  | [] => 0
  | d :: w => weightedValue w + d * (10^w.length / 9)

theorem weightedValue_spec (w : List ℕ) : Nat.ofDigits 10 w.reverse = w.sum + 9 * weightedValue w := by
  induction w with
  | nil => simp [weightedValue]
  | cons d w ih =>
    have hp : 10^w.length % 9 = 1 := by
      have h := (by decide : 10 ≡ 1 [MOD 9]).pow w.length
      simpa [Nat.ModEq] using h
    have he := Nat.mod_add_div (10^w.length) 9
    rw [hp] at he
    simp only [List.reverse_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,List.length_reverse,
      List.sum_cons,weightedValue,ih]
    linear_combination d * he.symm

/-- The head is the residue table for length `r`, followed by the preceding tables. -/
def layers9 (b : DigitCounts) (q : ℕ) : ℕ → List Layer
  | 0 => [tabulate b 0 (fun c => if c.total = 0 then 1 else 0)]
  | r+1 =>
    let a := layers9 b q r
    tabulate b (r+1) (fun c => joinMoves q (10^r/9) (a.headD #[]) c.directMoves) :: a

private theorem bounded_tail_nine {d : ℕ} {w : List ℕ} {b : DigitCounts}
    (h : bounded (DigitCounts.ofWord (d::w)) b) : bounded (DigitCounts.ofWord w) b := by
  have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
  exact ⟨(sub.count_le 3).trans h.1, (sub.count_le 5).trans h.2.1,
    (sub.count_le 7).trans h.2.2.1, (sub.count_le 9).trans h.2.2.2⟩

theorem layers9_contains {q : ℕ} (b : DigitCounts) (hq : 0 < q) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b) :
    (lookup ((layers9 b q w.length).headD #[]) (DigitCounts.ofWord w)).testBit
      (weightedValue w % q) = true := by
  induction w with
  | nil =>
    rw [List.length_nil, layers9, List.headD_cons, lookup_tabulate (n:=0) _ hb (by rfl)]
    simp [weightedValue, DigitCounts.ofWord,DigitCounts.total]
  | cons d w ih =>
    have ht := ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx)) (bounded_tail_nine hb)
    have h := joinMoves_contains (w:=10^w.length/9) hq (DigitCounts.directMoves_cons (hw _ List.mem_cons_self) w) ht
    rw [List.length_cons, layers9, List.headD_cons, lookup_tabulate (n:=w.length+1) _ hb (by simpa only [List.length_cons] using DigitCounts.total_ofWord hw)]
    exact h

def digitSum (c : DigitCounts) : ℕ := c.c1+3*c.c3+5*c.c5+7*c.c7+9*c.c9

def possible9 (q R base : ℕ) (a : List Layer) (c : DigitCounts) : Bool :=
  let mod9 := 9*q
  let offset := mod9 - (base + digitSum c) % mod9
  (lookup (a.headD #[]) c).testBit (((R + offset) % mod9) / 9)

theorem possible9_word {M R X q base : ℕ} (hq : 0 < q) (hdiv : 9*q ∣ M)
    (hr : X % M = R) (b : DigitCounts) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (he : X = base + Nat.ofDigits 10 w.reverse) :
    possible9 q R base (layers9 b q w.length) (DigitCounts.ofWord w) = true := by
  let f := base + digitSum (DigitCounts.ofWord w)
  let off := 9*q - f % (9*q)
  have h9 : 0 < 9*q := by omega
  have hbase : f + off ≡ 0 [MOD 9*q] := calc
    f + off ≡ f % (9*q) + off [MOD 9*q] := (Nat.mod_modEq f _).symm.add_right off
    _ = 9*q := Nat.add_sub_of_le (Nat.mod_lt _ h9).le
    _ ≡ 0 [MOD 9*q] := Nat.modulus_modEq_zero
  have hx : X ≡ R [MOD 9*q] := (show X ≡ R [MOD M] from by rw [←hr]; exact (Nat.mod_modEq X M).symm).of_dvd hdiv
  have hc : w.sum = digitSum (DigitCounts.ofWord w) := (odd_digit_profile_of_mem w hw).digit_sum
  have hs : 9 * weightedValue w ≡ R + off [MOD 9*q] := calc
    9 * weightedValue w = 0 + 9 * weightedValue w := (Nat.zero_add _).symm
    _ ≡ (f + off) + 9 * weightedValue w [MOD 9*q] := hbase.symm.add_right _
    _ = X + off := by rw [he,weightedValue_spec,hc]; dsimp [f]; omega
    _ ≡ R + off [MOD 9*q] := hx.add_right off
  change (9 * weightedValue w) % (9*q) = (R+off)%(9*q) at hs
  have divhs := congrArg (· / 9) hs
  rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide : 0 < 9)] at divhs
  change (lookup ((layers9 b q w.length).headD #[]) (DigitCounts.ofWord w)).testBit ((R+off)%(9*q)/9) = true
  rw [←divhs]
  exact layers9_contains b hq w hw hb

/-- At each prefix, reject it when one exact remaining histogram mask excludes
its residue. A short progression is checked directly against the digits. -/
def visit9 (M R maxX q t : ℕ) : ℕ → DigitCounts → ℕ → List Layer → List Layer → Bool
  | 0,c,p,_,_ => visitProfile M R maxX 0 c p
  | r+1,c,p,a,b =>
    let weight := 10^(r+1)
    let base := p*weight
    if possible9 q R base a c && possible9 t R base b c then
      let low := firstIndex base R M
      let high := firstIndex (min ((p+1)*weight) (maxX+1)) R M
      if high-low ≤ 12 then visitProfile M R maxX (r+1) c p
      else c.directMoves.all fun (d,c') => visit9 M R maxX q t r c' (p*10+d) a.tail b.tail
    else true

theorem visit9_sound {M R maxX X q t : ℕ} (hq : 0 < q) (ht : 0 < t) (hqM : 9*q ∣ M) (htM : 9*t ∣ M)
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX) (b : DigitCounts)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (p : ℕ) (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : visit9 M R maxX q t w.length (DigitCounts.ofWord w) p
      (layers9 b q w.length) (layers9 b t w.length) = true) : False := by
  induction w generalizing p with
  | nil => exact visitProfile_sound hM hr hx [] hw p he hc
  | cons d w ih =>
    have h1 := possible9_word hq hqM hr b (d::w) hw hb he
    have h2 := possible9_word ht htM hr b (d::w) hw hb he
    simp only [List.length_cons] at h1 h2 hc
    simp only [visit9, h1, h2, Bool.true_and, if_true] at hc
    split at hc
    · exact visitProfile_sound hM hr hx (d::w) hw p he hc
    · have hd := hw d List.mem_cons_self
      have hstep := List.all_eq_true.mp hc (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (bounded_tail_nine hb) (p*10+d) ?_ hstep
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

end HistogramDP

/-- Two independent factors applied after extracting the known digit sum. -/
def dp9ClearProfileWith (widthA widthB : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  if 9 ∣ M then
    let q := (M/9).gcd widthA
    let t := (M/9).gcd widthB
    HistogramDP.visit9 M R maxX q t c.total c 0
      (HistogramDP.layers9 c q c.total) (HistogramDP.layers9 c t c.total)
  else clearProfile c M R maxX

theorem dp9ClearProfileWith_sound (widthA widthB : ℕ) {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : dp9ClearProfileWith widthA widthB c M R maxX = true) : False := by
  unfold dp9ClearProfileWith at hcheck
  split at hcheck
  · rename_i h9
    have he : 9*(M/9) = M := Nat.mul_div_cancel' h9
    have hpos : 0 < M/9 := by omega
    have divs (z : ℕ) : 9*((M/9).gcd z) ∣ M := by
      nth_rw 2 [← he]
      exact Nat.mul_dvd_mul_left 9 (Nat.gcd_dvd_left _ _)
    subst c
    let w := (Nat.digits 10 X).reverse
    apply HistogramDP.visit9_sound (q:=(M/9).gcd widthA) (t:=(M/9).gcd widthB)
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos) (divs _) (divs _)
      hM hr hx (DigitCounts.ofWord (Nat.digits 10 X)) w
      (fun d h => hd d (List.mem_reverse.mp h)) (by simp [w, HistogramDP.bounded]) 0
    · simp [w, Nat.ofDigits_digits]
    · simpa only [w, List.length_reverse,DigitCounts.ofWord_reverse,DigitCounts.total_ofWord hd] using hcheck
  · exact clearProfile_sound hM hr hx hd hc hcheck

abbrev dp9ClearProfile := dp9ClearProfileWith 59049 117649

theorem dp9ClearProfile_sound {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : dp9ClearProfile c M R maxX = true) : False :=
  dp9ClearProfileWith_sound _ _ hM hr hx hd hc hcheck

end Insolite98034

namespace Insolite98034.HistogramDP

def maskRoll (t s full v : ℕ) : ℕ :=
  ((v <<< s) &&& full) ||| (v >>> (t - s))

theorem maskRoll_eq (t s v : ℕ) :
    maskRoll t s ((1 <<< t) - 1) v = rotateBits t s v := by
  simp [maskRoll, rotateBits, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]

def wordJoin (q full w : ℕ) (a : Layer) : List (ℕ × DigitCounts) → ℕ
  | [] => 0
  | (d,c) :: ds => maskRoll q ((d*w) % q) full (lookup a c) ||| wordJoin q full w a ds

theorem wordJoin_eq (q w : ℕ) (a : Layer) (ds : List (ℕ × DigitCounts)) :
    wordJoin q ((1 <<< q)-1) w a ds = joinMoves q w a ds := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    obtain ⟨d,c⟩ := v
    simp only [wordJoin, joinMoves, maskRoll_eq, ih]

def wordLayers (b : DigitCounts) (q full : ℕ) : ℕ → List Layer
  | 0 => [tabulate b 0 (fun c => if c.total = 0 then 1 else 0)]
  | r+1 =>
    let a := wordLayers b q full r
    tabulate b (r+1) (fun c => wordJoin q full (10^r/9) (a.headD #[]) c.directMoves) :: a

theorem wordLayers_eq (b : DigitCounts) (q r : ℕ) :
    wordLayers b q ((1 <<< q)-1) r = layers9 b q r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [wordLayers, layers9, ih, wordJoin_eq]

end Insolite98034.HistogramDP

namespace Insolite98034
namespace HistogramDP

private theorem hybrid_bounded_tail {d : ℕ} {w : List ℕ} {b : DigitCounts}
    (h : bounded (DigitCounts.ofWord (d::w)) b) : bounded (DigitCounts.ofWord w) b := by
  have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
  exact ⟨(sub.count_le 3).trans h.1, (sub.count_le 5).trans h.2.1,
    (sub.count_le 7).trans h.2.2.1, (sub.count_le 9).trans h.2.2.2⟩

def hybridVisit (T mask M R maxX q t : ℕ) : ℕ → DigitCounts → ℕ → List Layer → List Layer → Bool
  | 0,c,p,_,_ => bitVisit T mask M R maxX 0 c p
  | r+1,c,p,a,b =>
    let base := p * 10^(r+1)
    if possible9 q R base a c && possible9 t R base b c then
      let bounds := profileBounds c
      let lo := firstIndex (base+bounds.1) R M
      let hi := firstIndex (min (base+bounds.2) maxX+1) R M
      if hi-lo ≤ min T 1024 then bitVisit T mask M R maxX (r+1) c p
      else c.directMoves.all fun (d,c') => hybridVisit T mask M R maxX q t r c' (p*10+d) a.tail b.tail
    else true
theorem hybridVisit_sound {T mask : ℕ} (hT : 0 < T) {M R maxX X q t : ℕ} (hq : 0 < q) (ht : 0 < t) (hqM : 9*q ∣ M) (htM : 9*t ∣ M)
    (hm : mask.testBit (X / M % T) = true) (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX) (b : DigitCounts)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (p : ℕ) (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : hybridVisit T mask M R maxX q t w.length (DigitCounts.ofWord w) p
      (layers9 b q w.length) (layers9 b t w.length) = true) : False := by
  induction w generalizing p with
  | nil => exact bitVisit_sound hM hr hx hT hm [] hw p he hc
  | cons d w ih =>
    have h1 := possible9_word hq hqM hr b (d::w) hw hb he
    have h2 := possible9_word ht htM hr b (d::w) hw hb he
    simp only [List.length_cons] at h1 h2 hc
    simp only [hybridVisit, h1, h2, Bool.true_and, if_true] at hc
    split at hc
    · exact bitVisit_sound hM hr hx hT hm (d::w) hw p he hc
    · have hd := hw d List.mem_cons_self
      have hstep := List.all_eq_true.mp hc (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (hybrid_bounded_tail hb) (p*10+d) ?_ hstep
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

end HistogramDP

private def hybridDigits (c : DigitCounts) : List ℕ :=
  [1,3,5,7,9].filter (fun d => (c.take? d).isSome)

private theorem mem_hybridDigits {d : ℕ} {w : List ℕ} (hd : d ∈ w)
    (ha : d ∈ ([1,3,5,7,9] : List ℕ)) : d ∈ hybridDigits (DigitCounts.ofWord w) := by
  apply List.mem_filter.mpr
  refine ⟨ha, ?_⟩
  have hpos := List.count_pos_iff.mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [DigitCounts.take?, DigitCounts.ofWord, Nat.ne_of_gt hpos]

def hybridClearWith (a b : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  if 9 ∣ M ∧ M * inv % T = 1 % T then
    let q := (M/9).gcd a
    let t := (M/9).gcd b
    HistogramDP.hybridVisit T (progressionMask T inv R k (hybridDigits c)) M R maxX q t c.total c 0
      (HistogramDP.wordLayers c q ((1 <<< q)-1) c.total) (HistogramDP.wordLayers c t ((1 <<< t)-1) c.total)
  else bitClearProfile c M R maxX

theorem hybridClearWith_sound (a b : ℕ) {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : hybridClearWith a b c M R maxX = true) : False := by
  subst c
  let c := DigitCounts.ofWord (Nat.digits 10 X)
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  have hk : k ≤ (Nat.digits 10 X).length := (min_le_right _ _).trans_eq (DigitCounts.total_ofWord hd)
  let w := (Nat.digits 10 X).take k
  have hw : w.length = k := by simp [w, List.length_take, hk]
  have he : Nat.ofDigits 10 w = X % T := (Nat.self_mod_pow_eq_ofDigits_take k X (by decide : 2 ≤ 10)).symm
  have repr : R + X / M * M = X := by
    simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
  simp only [hybridClearWith] at hcheck
  split at hcheck
  · rename_i hinv
    have hp : 0 < T := Nat.pow_pos (by decide)
    have hl : ∀ d ∈ w, d ∈ hybridDigits c := fun d h =>
      mem_hybridDigits (List.mem_of_mem_take h) (hd d (List.mem_of_mem_take h))
    have hm := progression_index_marked (T := T) (modulus := M) (residue := R)
      (inv := inv) (j := X/M) hp hinv.2 hl
      (show Nat.ofDigits 10 w ≡ R + X / M * M [MOD T] by rw [he, repr]; exact Nat.mod_modEq _ _)
    rw [hw] at hm
    have h9 : 9 ∣ M := hinv.1
    have he9 : 9*(M/9) = M := Nat.mul_div_cancel' h9
    have hpos : 0 < M/9 := by omega
    have divs (z : ℕ) : 9*((M/9).gcd z) ∣ M := by
      nth_rw 2 [← he9]
      exact Nat.mul_dvd_mul_left 9 (Nat.gcd_dvd_left _ _)
    let v := (Nat.digits 10 X).reverse
    apply HistogramDP.hybridVisit_sound hp (q:=(M/9).gcd a) (t:=(M/9).gcd b)
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos) (divs _) (divs _)
      hm hM hr hx (DigitCounts.ofWord (Nat.digits 10 X)) v
      (fun d h => hd d (List.mem_reverse.mp h)) (by simp [v, HistogramDP.bounded]) 0
    · simp [v, Nat.ofDigits_digits]
    · simpa only [HistogramDP.wordLayers_eq, v, inv, T, k, c, List.length_reverse,DigitCounts.ofWord_reverse,DigitCounts.total_ofWord hd] using hcheck
  · exact bitClearProfile_sound hM hr hx hd rfl hcheck

end Insolite98034

namespace Insolite98034.HistogramDP

/-- Four multiplicities are stored in mixed radix; the number of ones follows from the length. -/
def packedIndex (b c : DigitCounts) : ℕ :=
  ((c.c3 * (b.c5+1) + c.c5) * (b.c7+1) + c.c7) * (b.c9+1) + c.c9

def digitStride (b : DigitCounts) : ℕ → ℕ
  | 3 => (b.c5+1) * (b.c7+1) * (b.c9+1)
  | 5 => (b.c7+1) * (b.c9+1)
  | 7 => b.c9+1
  | 9 => 1
  | _ => 0

private theorem packedIndex_cons (b : DigitCounts) (w : List ℕ) {d : ℕ}
    (hd : d ∈ ([1,3,5,7,9] : List ℕ)) :
    packedIndex b (DigitCounts.ofWord (d::w)) = packedIndex b (DigitCounts.ofWord w) + digitStride b d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> simp [packedIndex, DigitCounts.ofWord, digitStride] <;> ring

def gridCells (b : DigitCounts) : List DigitCounts :=
  (List.range (b.c3+1)).flatMap fun i => (List.range (b.c5+1)).flatMap fun j =>
  (List.range (b.c7+1)).flatMap fun k => (List.range (b.c9+1)).map fun l => ⟨0,i,j,k,l⟩

private theorem gridCells_mem {b c : DigitCounts} (h : bounded c b) :
    ⟨0,c.c3,c.c5,c.c7,c.c9⟩ ∈ gridCells b := by
  unfold gridCells
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.1),?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.1),?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.1),?_⟩
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.2),rfl⟩

def digitDestination (c : DigitCounts) : ℕ → Bool
  | 1 => true
  | 3 => c.c3 != 0
  | 5 => c.c5 != 0
  | 7 => c.c7 != 0
  | 9 => c.c9 != 0
  | _ => false

private theorem cons_destination (w : List ℕ) {d : ℕ} (hd : d ∈ ([1,3,5,7,9] : List ℕ)) :
    let c := DigitCounts.ofWord (d::w)
    digitDestination ⟨0,c.c3,c.c5,c.c7,c.c9⟩ d = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> simp [digitDestination,DigitCounts.ofWord]

/-- A mask has q useful bits in every slot of width 2q. The intervening zeroes allow all
slots to be rotated simultaneously. The digit test also discards carries between coordinates. -/
def packMask (b : DigitCounts) (q d : ℕ) : List DigitCounts → ℕ
  | [] => 0
  | c::cs =>
    if digitDestination c d then
      (((1 <<< q)-1) <<< (2*q*packedIndex b c)) ||| packMask b q d cs
    else packMask b q d cs

private theorem packMask_contains (b : DigitCounts) {q d i : ℕ} {c : DigitCounts}
    {cs : List DigitCounts} (hm : c ∈ cs) (hd : digitDestination c d = true) (hi : i < q) :
    (packMask b q d cs).testBit (2*q*packedIndex b c+i) = true := by
  induction cs with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · simp only [packMask,hd,if_true,Nat.testBit_or,Bool.or_eq_true]
      left
      rw [Nat.testBit_shiftLeft]
      simp only [Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
      simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,hi,decide_true]
    · specialize ih hr
      unfold packMask
      split
      · rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inr ih
      · exact ih

def packMove (width rotation offset dest values : ℕ) : ℕ :=
  (((values <<< rotation) ||| (values >>> (width-rotation))) <<< offset) &&& dest

private theorem packMove_contains {q s j base off dest values : ℕ} (hs : s < q) (hj : j < q)
    (hv : values.testBit (base+j) = true)
    (hd : dest.testBit (off+base + (j+s)%q) = true) :
    (packMove q s off dest values).testBit (off+base+(j+s)%q) = true := by
  rw [packMove,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,hd⟩
  have ge : off ≤ off+base+(j+s)%q := by omega
  have sub : off+base+(j+s)%q-off = base+(j+s)%q := by omega
  simp only [Nat.testBit_shiftLeft,ge,decide_true,Bool.true_and,sub,Nat.testBit_or,Bool.or_eq_true]
  by_cases h : j+s < q
  · left
    rw [Nat.mod_eq_of_lt h]
    simpa [show s ≤ base+(j+s) by omega, show base+(j+s)-s = base+j by omega] using hv
  · right
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ j+s),Nat.mod_eq_of_lt (by omega), Nat.testBit_shiftRight]
    simpa only [show q-s+(base+(j+s-q))=base+j by omega] using hv

def packedNextM (b : DigitCounts) (q weight prev : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, mask)::ds =>
    (if mask == 0 then 0 else packMove q ((d*weight)%q) (2*q*digitStride b d) mask prev) |||
      packedNextM b q weight prev ds

private theorem packedNextM_mem (b : DigitCounts) {q weight vs d idx : ℕ} (hq : 0 < q)
    (w : List ℕ) (hd : d ∈ ([1,3,5,7,9] : List ℕ))
    (hb : bounded (DigitCounts.ofWord (d::w)) b)
    (hv : vs.testBit (2*q*packedIndex b (DigitCounts.ofWord w)+idx%q) = true)
    {ms : List (ℕ × ℕ)} (hin : (d, packMask b q d (gridCells b)) ∈ ms) :
    (packedNextM b q weight vs ms).testBit
      (2*q*packedIndex b (DigitCounts.ofWord (d::w))+(idx+d*weight)%q) = true := by
  induction ms with
  | nil => simp at hin
  | cons e es ih =>
    rcases e with ⟨e, mask⟩
    rw [packedNextM,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hin with h | hin
    · cases h
      left
      have eqidx : 2*q*packedIndex b (DigitCounts.ofWord (d::w)) =
          2*q*digitStride b d+2*q*packedIndex b (DigitCounts.ofWord w) := by
        rw [packedIndex_cons _ _ hd]
        ring
      have heq : (idx+d*weight)%q = (idx%q + d*weight%q)%q := Nat.add_mod _ _ _
      have hdest := packMask_contains b (gridCells_mem hb) (cons_destination w hd)
        (Nat.mod_lt (idx+d*weight) hq)
      change (packMask b q d (gridCells b)).testBit
        (2*q*packedIndex b (DigitCounts.ofWord (d::w))+(idx+d*weight)%q) = true at hdest
      have hne : (packMask b q d (gridCells b) == 0) = false := by
        by_contra h0
        simp only [Bool.not_eq_false, beq_iff_eq] at h0
        rw [h0] at hdest; simp at hdest
      rw [hne, if_neg Bool.false_ne_true]
      rw [eqidx,heq] at hdest ⊢
      exact packMove_contains (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hv hdest
    · exact Or.inr (ih hin)

def packedHistoryAux (b : DigitCounts) (q : ℕ) (ms : List (ℕ × ℕ)) : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let a := packedHistoryAux b q ms n
    packedNextM b q (10^n/9) (a.headD 0) ms :: a

def packedHistory (b : DigitCounts) (q : ℕ) (n : ℕ) : List ℕ :=
  let gs := gridCells b
  packedHistoryAux b q ([1,3,5,7,9].map (fun d => (d, packMask b q d gs))) n

theorem packedHistory_contains (b : DigitCounts) {q : ℕ} (hq : 0 < q) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b) :
    ((packedHistory b q w.length).headD 0).testBit
      (2*q*packedIndex b (DigitCounts.ofWord w) + weightedValue w % q) = true := by
  unfold packedHistory
  induction w with
  | nil => simp [packedHistoryAux,packedIndex,DigitCounts.ofWord,weightedValue]
  | cons d w ih =>
    have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
    have htail : bounded (DigitCounts.ofWord w) b := ⟨(sub.count_le 3).trans hb.1,
      (sub.count_le 5).trans hb.2.1,(sub.count_le 7).trans hb.2.2.1,(sub.count_le 9).trans hb.2.2.2⟩
    exact packedNextM_mem b hq w (hw d List.mem_cons_self) hb
      (ih (fun d h => hw d (List.mem_cons_of_mem _ h)) htail)
      (List.mem_map.mpr ⟨d, hw d List.mem_cons_self, rfl⟩)

end Insolite98034.HistogramDP

namespace Insolite98034.HistogramDP

def possible9Direct (b : DigitCounts) (q R base : ℕ) (a : List ℕ) (c : DigitCounts) : Bool :=
  let off := 9*q - (base + digitSum c) % (9*q)
  (a.headD 0).testBit (2*q*packedIndex b c + (R + off) % (9*q) / 9)

def hybridVisitDirect (T mask M R maxX q t : ℕ) (b : DigitCounts) : ℕ → DigitCounts → ℕ → List ℕ → List ℕ → Bool
  | 0,c,p,_,_ => bitVisit T mask M R maxX 0 c p
  | r+1,c,p,la,lb =>
    let base := p * 10^(r+1)
    if possible9Direct b q R base la c && possible9Direct b t R base lb c then
      let bounds := profileBounds c
      let lo := firstIndex (base+bounds.1) R M
      let hi := firstIndex (min (base+bounds.2) maxX+1) R M
      if hi-lo ≤ min T 1024 then bitVisit T mask M R maxX (r+1) c p
      else c.directMoves.all fun (d,c') => hybridVisitDirect T mask M R maxX q t b r c' (p*10+d) la.tail lb.tail
    else true

theorem possible9_packed_word {M R X q base : ℕ} (hq : 0 < q) (hdiv : 9*q ∣ M)
    (hr : X % M = R) (b : DigitCounts) (w : List ℕ)
    (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (he : X = base + Nat.ofDigits 10 w.reverse) :
    possible9Direct b q R base (packedHistory b q w.length) (DigitCounts.ofWord w) = true := by
  let f := base + digitSum (DigitCounts.ofWord w)
  let off := 9*q - f % (9*q)
  have h9 : 0 < 9*q := by omega
  have hbase : f + off ≡ 0 [MOD 9*q] := calc
    f + off ≡ f % (9*q) + off [MOD 9*q] := (Nat.mod_modEq f _).symm.add_right off
    _ = 9*q := Nat.add_sub_of_le (Nat.mod_lt _ h9).le
    _ ≡ 0 [MOD 9*q] := Nat.modulus_modEq_zero
  have hx : X ≡ R [MOD 9*q] := (show X ≡ R [MOD M] from by rw [←hr]; exact (Nat.mod_modEq X M).symm).of_dvd hdiv
  have hc : w.sum = digitSum (DigitCounts.ofWord w) := (odd_digit_profile_of_mem w hw).digit_sum
  have hs : 9 * weightedValue w ≡ R + off [MOD 9*q] := calc
    9 * weightedValue w = 0 + 9 * weightedValue w := (Nat.zero_add _).symm
    _ ≡ (f + off) + 9 * weightedValue w [MOD 9*q] := hbase.symm.add_right _
    _ = X + off := by rw [he,weightedValue_spec,hc]; dsimp [f]; omega
    _ ≡ R + off [MOD 9*q] := hx.add_right off
  change (9 * weightedValue w) % (9*q) = (R+off)%(9*q) at hs
  have divhs := congrArg (· / 9) hs
  rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide : 0 < 9)] at divhs
  change ((packedHistory b q w.length).headD 0).testBit (2*q*packedIndex b (DigitCounts.ofWord w) + (R+off)%(9*q)/9) = true
  rw [←divhs]
  exact packedHistory_contains b hq w hw hb

private theorem packed_bounded_tail {d : ℕ} {w : List ℕ} {b : DigitCounts}
    (h : bounded (DigitCounts.ofWord (d::w)) b) : bounded (DigitCounts.ofWord w) b := by
  have sub : w.Sublist (d::w) := List.sublist_cons_self _ _
  exact ⟨(sub.count_le 3).trans h.1, (sub.count_le 5).trans h.2.1,
    (sub.count_le 7).trans h.2.2.1, (sub.count_le 9).trans h.2.2.2⟩

theorem hybridVisit_packed_sound {T mask : ℕ} (hT : 0 < T) {M R maxX X q t : ℕ} (hq : 0 < q) (ht : 0 < t) (hqM : 9*q ∣ M) (htM : 9*t ∣ M)
    (hm : mask.testBit (X / M % T) = true) (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX) (b : DigitCounts)
    (w : List ℕ) (hw : ∀ d ∈ w, d ∈ ([1,3,5,7,9] : List ℕ)) (hb : bounded (DigitCounts.ofWord w) b)
    (p : ℕ) (he : X = p * 10 ^ w.length + Nat.ofDigits 10 w.reverse)
    (hc : hybridVisitDirect T mask M R maxX q t b w.length (DigitCounts.ofWord w) p
      (packedHistory b q w.length) (packedHistory b t w.length) = true) : False := by
  induction w generalizing p with
  | nil => exact bitVisit_sound hM hr hx hT hm [] hw p he hc
  | cons d w ih =>
    have h1 := possible9_packed_word hq hqM hr b (d::w) hw hb he
    have h2 := possible9_packed_word ht htM hr b (d::w) hw hb he
    simp only [List.length_cons] at h1 h2 hc
    simp only [hybridVisitDirect, h1, h2, Bool.true_and, if_true] at hc
    split at hc
    · exact bitVisit_sound hM hr hx hT hm (d::w) hw p he hc
    · have hd := hw d List.mem_cons_self
      have hstep := List.all_eq_true.mp hc (d, DigitCounts.ofWord w) (DigitCounts.directMoves_cons hd w)
      apply ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (packed_bounded_tail hb) (p*10+d) ?_ hstep
      rw [he]
      simp [List.reverse_cons, Nat.ofDigits_append, pow_succ]
      ring

end Insolite98034.HistogramDP

namespace Insolite98034

private def packedDigits (c : DigitCounts) : List ℕ :=
  [1,3,5,7,9].filter (fun d => (c.take? d).isSome)

private theorem mem_packedDigits {d : ℕ} {w : List ℕ} (hd : d ∈ w)
    (ha : d ∈ ([1,3,5,7,9] : List ℕ)) : d ∈ packedDigits (DigitCounts.ofWord w) := by
  apply List.mem_filter.mpr
  refine ⟨ha, ?_⟩
  have hpos := List.count_pos_iff.mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [DigitCounts.take?, DigitCounts.ofWord, Nat.ne_of_gt hpos]

def packedClearWith (a b : ℕ) (c : DigitCounts) (M R maxX : ℕ) : Bool :=
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  if 9 ∣ M ∧ M * inv % T = 1 % T then
    let q := (M/9).gcd a
    let t := (M/9).gcd b
    HistogramDP.hybridVisitDirect T (progressionMask T inv R k (packedDigits c)) M R maxX q t c c.total c 0
      (HistogramDP.packedHistory c q c.total) (HistogramDP.packedHistory c t c.total)
  else bitClearProfile c M R maxX

theorem packedClearWith_sound (a b : ℕ) {c : DigitCounts} {M R maxX X : ℕ}
    (hM : 0 < M) (hr : X % M = R) (hx : X ≤ maxX)
    (hd : ∀ d ∈ Nat.digits 10 X, d ∈ ([1,3,5,7,9] : List ℕ))
    (hc : DigitCounts.ofWord (Nat.digits 10 X) = c)
    (hcheck : packedClearWith a b c M R maxX = true) : False := by
  subst c
  let c := DigitCounts.ofWord (Nat.digits 10 X)
  let k := min 5 c.total
  let T := 10 ^ k
  let inv := ((Nat.gcdA M T) % (T : ℤ)).toNat
  have hk : k ≤ (Nat.digits 10 X).length := (min_le_right _ _).trans_eq (DigitCounts.total_ofWord hd)
  let w := (Nat.digits 10 X).take k
  have hw : w.length = k := by simp [w, List.length_take, hk]
  have he : Nat.ofDigits 10 w = X % T := (Nat.self_mod_pow_eq_ofDigits_take k X (by decide : 2 ≤ 10)).symm
  have repr : R + X / M * M = X := by
    simpa only [hr, Nat.mul_comm M] using Nat.mod_add_div X M
  simp only [packedClearWith] at hcheck
  split at hcheck
  · rename_i hinv
    have hp : 0 < T := Nat.pow_pos (by decide)
    have hl : ∀ d ∈ w, d ∈ packedDigits c := fun d h =>
      mem_packedDigits (List.mem_of_mem_take h) (hd d (List.mem_of_mem_take h))
    have hm := progression_index_marked (T := T) (modulus := M) (residue := R)
      (inv := inv) (j := X/M) hp hinv.2 hl
      (show Nat.ofDigits 10 w ≡ R + X / M * M [MOD T] by rw [he, repr]; exact Nat.mod_modEq _ _)
    rw [hw] at hm
    have h9 : 9 ∣ M := hinv.1
    have he9 : 9*(M/9) = M := Nat.mul_div_cancel' h9
    have hpos : 0 < M/9 := by omega
    have divs (z : ℕ) : 9*((M/9).gcd z) ∣ M := by
      nth_rw 2 [← he9]
      exact Nat.mul_dvd_mul_left 9 (Nat.gcd_dvd_left _ _)
    let v := (Nat.digits 10 X).reverse
    apply HistogramDP.hybridVisit_packed_sound hp (q:=(M/9).gcd a) (t:=(M/9).gcd b)
      (Nat.gcd_pos_of_pos_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos) (divs _) (divs _)
      hm hM hr hx (DigitCounts.ofWord (Nat.digits 10 X)) v
      (fun d h => hd d (List.mem_reverse.mp h)) (by simp [v, HistogramDP.bounded]) 0
    · simp [v, Nat.ofDigits_digits]
    · simpa only [v, inv, T, k, c, List.length_reverse,DigitCounts.ofWord_reverse,DigitCounts.total_ofWord hd] using hcheck
  · exact bitClearProfile_sound hM hr hx hd rfl hcheck

end Insolite98034

namespace Insolite98034

/-- Removing a specified low digit leaves a new residue in the same modulus. -/
def stripDigitResidue (M R d : ℕ) : ℕ := linearResidue 10 (d + (M - R)) M

theorem stripDigitResidue_spec {M R X : ℕ} (hM : 0 < M) (hc : Nat.Coprime 10 M)
    (hR : X % M = R) : X / 10 % M = stripDigitResidue M R (X % 10) := by
  have hrlt : R < M := by rw [← hR]; exact Nat.mod_lt _ hM
  have repr := Nat.mod_add_div X 10
  have hmod : X ≡ R [MOD M] := by rw [← hR]; exact (Nat.mod_modEq _ _).symm
  have hm := hmod.add_right (M - R)
  have hsum : R + (M - R) = M := by omega
  have hdiv : M ∣ 10 * (X / 10) + (X % 10 + (M - R)) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have e : 10 * (X / 10) + (X % 10 + (M - R)) = X + (M - R) := by omega
    rw [e]
    rw [hsum] at hm
    exact hm.trans Nat.modulus_modEq_zero
  exact linear_residue hc (linearResidue_lt hM) (linearResidue_dvd hM hc) hdiv

/-- Check the proper upper words individually after choosing one admissible unit digit. -/
def splitLow (test : PrefixTest) (c : DigitCounts) (M R cap : ℕ) : Bool :=
  if 0 < c.total ∧ Nat.Coprime 10 M then
    c.directMoves.all fun (d,t) => test t M (stripDigitResidue M R d) (cap / 10)
  else test c M R cap

theorem splitLow_sound (test : PrefixTest) (ht : SoundPrefixTest test) :
    SoundPrefixTest (splitLow test) := by
  intro c M R cap X hm hr hx hd hc hcheck
  unfold splitLow at hcheck
  split at hcheck
  · rename_i cond
    have hn : X ≠ 0 := by
      rintro rfl
      simp [DigitCounts.ofWord] at hc
      subst c
      simp [DigitCounts.total] at cond
    have eqDigits := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
    have hd0 : X % 10 ∈ ([1,3,5,7,9] : List ℕ) := hd _ (by rw [eqDigits]; exact List.mem_cons_self)
    have hdt : ∀ d ∈ Nat.digits 10 (X / 10), d ∈ ([1,3,5,7,9] : List ℕ) := by
      intro d h
      exact hd d (by rw [eqDigits]; exact List.mem_cons_of_mem _ h)
    have move : (X % 10, DigitCounts.ofWord (Nat.digits 10 (X/10))) ∈ c.directMoves := by
      rw [← hc, eqDigits]
      exact DigitCounts.directMoves_cons hd0 _
    exact ht hm (stripDigitResidue_spec hm cond.2 hr) (Nat.div_le_div_right hx) hdt rfl
      (List.all_eq_true.mp hcheck _ move)
  · exact ht hm hr hx hd hc hcheck

theorem splitLow_step (test : PrefixTest) {c : DigitCounts} {M R cap : ℕ}
    (good : 0 < c.total ∧ Nat.Coprime 10 M)
    (h : c.directMoves.all (fun (d,t) => test t M (stripDigitResidue M R d) (cap/10)) = true) :
    splitLow test c M R cap = true := by
  simpa only [splitLow,if_pos good] using h

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_23_3_1_2_0 : splitLow (bitClearProfile) ⟨17,3,0,1,0⟩ 292304943 73076235 999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,3,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,1,0⟩),(3,⟨17,2,0,1,0⟩),(7,⟨17,3,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

theorem cs : SoundPrefixTest clearProfile := @clearProfile_sound

theorem bs : SoundPrefixTest bitClearProfile := @bitClearProfile_sound

theorem ps (a b : ℕ) : SoundPrefixTest (packedClearWith a b) := @packedClearWith_sound a b

theorem S {t : PrefixTest} (hs : SoundPrefixTest t) : SoundPrefixTest (splitLow t) :=
  splitLow_sound t hs

theorem C {f : Family}
    (h : clearProfile f.counts f.modulus f.residue f.limit = true := by decide +kernel) : f.valid :=
  V cs h

theorem B {f : Family}
    (h : bitClearProfile f.counts f.modulus f.residue f.limit = true := by decide +kernel) : f.valid :=
  V bs h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev valid_table_23 : table23.valid :=
  ⟨⟨⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨C,⟨B,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,⟨C,B⟩⟩,⟨B,⟨B,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨B,B⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨B,⟨C,C⟩⟩,⟨C,⟨B,B⟩⟩⟩,⟨⟨B,⟨B,C⟩⟩,⟨C,⟨(V (ps 19683 21609)),(V (ps 729 16807))⟩⟩⟩⟩,⟨⟨⟨B,⟨B,B⟩⟩,⟨B,
  ⟨B,B⟩⟩⟩,⟨⟨B,⟨(V (S bs) family_23_3_1_2_0),B⟩⟩,⟨⟨B,C⟩,⟨C,C⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table25 : FamilyTree :=
(.branch 12682 99
(.branch 10618 99
(.branch 8750 99
(.branch 76 101
(.branch 6 102
(.branch 5 102
(.branch 4 102
(.leaf ⟨⟨3,19,0,0,1⟩,251991931969872963258327,62997982992468240814581,99999999999999999999999⟩)
(.leaf ⟨⟨4,17,0,2,0⟩,92216526239851392285207,23054131559962848071301,99999999999999999999999⟩))
(.branch 57 101
(.leaf ⟨⟨5,13,1,0,0⟩,18795183775524223263,2643072718433093896,9999999999999999999⟩)
(.leaf ⟨⟨5,16,0,1,1⟩,127213158429877496000913,95409868822408122000684,99999999999999999999999⟩)))
(.branch 6751 99
(.branch 6719 99
(.leaf ⟨⟨6,13,1,1,0⟩,1606125631909410557001,702679963960367118687,999999999999999999999⟩)
(.leaf ⟨⟨6,14,0,3,0⟩,46553695075466524599633,34915271306599893449724,99999999999999999999999⟩))
(.branch 7 102
(.leaf ⟨⟨6,15,0,0,2⟩,24954283780573182860097,18715712835429887145072,99999999999999999999999⟩)
(.leaf ⟨⟨7,7,1,1,3⟩,520544872391692618197,479877304236091632400,9999999999999999999⟩))))
(.branch 84 101
(.branch 7735 99
(.branch 77 101
(.leaf ⟨⟨7,10,1,1,0⟩,2252014326058815801,527815857670034953,9999999999999999999⟩)
(.leaf ⟨⟨7,12,1,0,1⟩,8989000936120280691,2809062792537587715,999999999999999999999⟩))
(.branch 8 102
(.leaf ⟨⟨7,13,0,2,1⟩,9132027946525866795777,6849020959894400096832,99999999999999999999999⟩)
(.leaf ⟨⟨8,0,4,0,1⟩,5332817073912237,2576573483709061,9999999999999⟩)))
(.branch 86 101
(.branch 8554 99
(.leaf ⟨⟨8,5,1,3,2⟩,190493558697219017877,175611249423998782105,9999999999999999999⟩)
(.leaf ⟨⟨8,6,1,0,4⟩,213284476757035750941,9997709847986050825,9999999999999999999⟩))
(.branch 87 101
(.leaf ⟨⟨8,9,1,0,1⟩,1321615176915551931,433654979925415477,9999999999999999999⟩)
(.branch 8718 99
(.leaf ⟨⟨8,10,1,2,0⟩,3289527701207863731,1027977406627457415,999999999999999999999⟩)
(.leaf ⟨⟨8,11,0,4,0⟩,3341868480354916350657,2506401360266187262992,99999999999999999999999⟩))))))
(.branch 97 101
(.branch 9539 99
(.branch 95 101
(.branch 9 102
(.leaf ⟨⟨8,12,0,1,2⟩,1784089690846741366641,1338067268135056024980,99999999999999999999999⟩)
(.leaf ⟨⟨9,0,3,0,3⟩,1120962830293089,743294689227546,999999999999999⟩))
(.branch 9537 99
(.leaf ⟨⟨9,3,1,5,1⟩,69711177325411196757,64264991596863447010,9999999999999999999⟩)
(.leaf ⟨⟨9,3,3,0,0⟩,628907815623969,220486236141606,999999999999999⟩)))
(.branch 9635 99
(.branch 96 101
(.leaf ⟨⟨9,4,1,2,3⟩,78051520910477493981,3658665042678632530,9999999999999999999⟩)
(.leaf ⟨⟨9,6,1,1,4⟩,40041913260899432169,17518337051643501573,999999999999999999999⟩))
(.branch 9636 99
(.leaf ⟨⟨9,6,2,0,0⟩,49945121660836521,41946098269843171,99999999999999999⟩)
(.branch 9668 99
(.leaf ⟨⟨9,7,1,2,0⟩,483645486934040571,158696175400232062,9999999999999999999⟩)
(.leaf ⟨⟨9,8,0,0,6⟩,381860114403519076710609,286395085802639307532956,99999999999999999999999⟩)))))
(.branch 1 103
(.branch 9765 99
(.branch 9734 99
(.leaf ⟨⟨9,9,1,1,1⟩,22465216081903796649,9828532035832911033,999999999999999999999⟩)
(.leaf ⟨⟨9,10,0,3,1⟩,652888179808417317681,489666134856312988260,99999999999999999999999⟩))
(.branch 98 101
(.leaf ⟨⟨9,11,0,0,3⟩,13892092355822251977,10419069266866688982,99999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,0⟩,234281231531255601,175710923648441700,99999999999999999999999⟩)))
(.branch 10521 99
(.branch 10520 99
(.leaf ⟨⟨10,1,1,7,0⟩,25510827123656802837,23517793754621115115,9999999999999999999⟩)
(.leaf ⟨⟨10,1,2,2,2⟩,20501399915608605273,10811285111746725436,99999999999999999⟩))
(.branch 10553 99
(.leaf ⟨⟨10,2,1,4,2⟩,28562978464571934621,1338889615526809435,9999999999999999999⟩)
(.branch 106 101
(.leaf ⟨⟨10,3,1,1,4⟩,104306712321602224539,86378996141326842196,9999999999999999999⟩)
(.leaf ⟨⟨10,4,1,3,3⟩,14653350669016847529,6410840917694870793,999999999999999999999⟩)))))))
(.branch 11633 99
(.branch 11 102
(.branch 107 101
(.branch 10651 99
(.branch 10650 99
(.leaf ⟨⟨10,5,0,5,3⟩,267996577630159644640353,200997433222619733480264,99999999999999999999999⟩)
(.leaf ⟨⟨10,5,1,0,5⟩,4773159497079869046921,2088257279972442708027,999999999999999999999⟩))
(.branch 10683 99
(.leaf ⟨⟨10,6,0,2,5⟩,139741828179065584999569,104806371134299188749676,99999999999999999999999⟩)
(.leaf ⟨⟨10,6,1,1,1⟩,94257751075632459,54492762340600015,9999999999999999999⟩)))
(.branch 107481 98
(.branch 10717 99
(.leaf ⟨⟨10,7,1,3,0⟩,8221152844482703209,3596754369461182653,999999999999999999999⟩)
(.leaf ⟨⟨10,8,0,5,0⟩,238924633397349486321,179193475048012114740,99999999999999999999999⟩))
(.branch 10749 99
(.leaf ⟨⟨10,8,1,0,2⟩,4368392149652167833,1911171565472823426,999999999999999999999⟩)
(.leaf ⟨⟨10,9,0,2,2⟩,5083815538230334857,3812861653672751142,99999999999999999999999⟩))))
(.branch 115683 98
(.branch 11537 99
(.branch 11536 99
(.leaf ⟨⟨11,0,1,6,1⟩,10452630893680416861,489967073141269540,9999999999999999999⟩)
(.leaf ⟨⟨11,0,2,1,3⟩,3912035726297292489,3774503220294653299,99999999999999999⟩))
(.branch 11538 99
(.leaf ⟨⟨11,0,3,1,0⟩,44752791693393,23381585503872,999999999999999⟩)
(.leaf ⟨⟨11,1,1,3,3⟩,38171073964969812699,31610420627240626141,9999999999999999999⟩)))
(.branch 116002 98
(.branch 116 101
(.leaf ⟨⟨11,1,1,8,0⟩,6421096991150163989289,2809229933628196745313,999999999999999999999⟩)
(.leaf ⟨⟨11,2,0,10,0⟩,187800434426586664957617,140850325819939998718212,99999999999999999999999⟩))
(.branch 11601 99
(.leaf ⟨⟨11,2,1,0,5⟩,6628253215523035257,1553496847388211388,9999999999999999999⟩)
(.branch 11602 99
(.leaf ⟨⟨11,2,1,5,2⟩,5362398255800861289,2346049236912876813,999999999999999999999⟩)
(.leaf ⟨⟨11,3,0,7,2⟩,98073431319922771952673,73555073489942078964504,99999999999999999999999⟩))))))
(.branch 118 101
(.branch 11667 99
(.branch 11635 99
(.branch 11634 99
(.leaf ⟨⟨11,3,1,2,4⟩,1746739209341375641161,764198404086851843007,999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,0⟩,142320078895617,132869136156454,99999999999999999⟩))
(.branch 11666 99
(.leaf ⟨⟨11,4,0,4,4⟩,51138565684794462670929,38353924263595847003196,99999999999999999999999⟩)
(.leaf ⟨⟨11,4,1,3,0⟩,34493653457185419,19941643404935320,9999999999999999999⟩)))
(.branch 117 101
(.branch 11699 99
(.leaf ⟨⟨11,5,0,1,6⟩,760796351957089211211,190199087989272302802,99999999999999999999999⟩)
(.leaf ⟨⟨11,5,1,0,2⟩,124551425588121,91467453166276,9999999999999999999⟩))
(.branch 11733 99
(.leaf ⟨⟨11,6,1,2,1⟩,1598614472079691353,699393831534864966,999999999999999999999⟩)
(.branch 11764 99
(.leaf ⟨⟨11,7,0,4,1⟩,1860423884665604937,1395317913499203702,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,0,1,3⟩,24662303229278251089,18496727421958688316,99999999999999999999999⟩)))))
(.branch 12616 99
(.branch 125841 98
(.branch 12 102
(.leaf ⟨⟨11,11,0,1,0⟩,17555600320241697,13166700240181272,99999999999999999999999⟩)
(.leaf ⟨⟨12,0,1,2,4⟩,2425611335234081337,568502656695487813,9999999999999999999⟩))
(.branch 126 101
(.leaf ⟨⟨12,0,1,7,1⟩,1962371317204369449,858537451276911633,999999999999999999999⟩)
(.leaf ⟨⟨12,1,0,9,1⟩,35890002834801794765793,26917502126101346074344,99999999999999999999999⟩)))
(.branch 12649 99
(.branch 12617 99
(.leaf ⟨⟨12,1,1,4,3⟩,639219759431282261001,279658644751185989187,999999999999999999999⟩)
(.leaf ⟨⟨12,2,0,6,3⟩,18714174090716583580689,14035630568037437685516,99999999999999999999999⟩))
(.branch 12650 99
(.leaf ⟨⟨12,2,1,1,5⟩,332693921291176763577,145553590564889834064,999999999999999999999⟩)
(.branch 12651 99
(.leaf ⟨⟨12,2,2,0,1⟩,690414692457609,493538627811493,99999999999999999⟩)
(.leaf ⟨⟨12,3,0,3,5⟩,278413662711320103051,69603415677830025762,99999999999999999999999⟩))))))))
(.branch 15 102
(.branch 137 101
(.branch 13 102
(.branch 12747 99
(.branch 12714 99
(.branch 127 101
(.leaf ⟨⟨12,3,1,2,1⟩,45579633110361,33472543065421,9999999999999999999⟩)
(.leaf ⟨⟨12,4,0,0,7⟩,5067344982261987324081,3800508736696490493060,99999999999999999999999⟩))
(.branch 12716 99
(.leaf ⟨⟨12,4,1,4,0⟩,585013465548443673,255943391177444106,999999999999999999999⟩)
(.leaf ⟨⟨12,5,0,6,0⟩,680822701887230217,510617026415422662,99999999999999999999999⟩)))
(.branch 128 101
(.branch 12748 99
(.leaf ⟨⟨12,5,1,1,2⟩,309897785910532617,135580281335858019,999999999999999999999⟩)
(.leaf ⟨⟨12,6,0,3,2⟩,9025177572549471249,6768883179412103436,99999999999999999999999⟩))
(.branch 129 101
(.leaf ⟨⟨12,7,0,0,4⟩,4771938768557679873,3578954076418259904,99999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,1⟩,3556635152905233,2667476364678924,99999999999999999999999⟩))))
(.branch 13634 99
(.branch 13632 99
(.branch 136318 98
(.leaf ⟨⟨13,0,0,8,2⟩,6848457855785782224849,5136343391839336668636,99999999999999999999999⟩)
(.leaf ⟨⟨13,0,0,10,0⟩,2255966745032384104273,1691975058774288078204,99999999999999999999999⟩))
(.branch 13633 99
(.leaf ⟨⟨13,0,1,3,4⟩,121749444447510350457,53265381945785778324,999999999999999999999⟩)
(.leaf ⟨⟨13,0,2,2,0⟩,252657472426569,117446246948287,99999999999999999⟩)))
(.branch 136653 98
(.branch 13665 99
(.leaf ⟨⟨13,1,0,5,4⟩,101885566860216364491,25471391715054091122,99999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,0,6⟩,63286198509856925673,27687711848062404981,999999999999999999999⟩))
(.branch 13666 99
(.leaf ⟨⟨13,1,1,4,0⟩,16679880978201,12249287593366,9999999999999999999⟩)
(.branch 13698 99
(.leaf ⟨⟨13,2,0,2,6⟩,1854396479562723908721,1390797359672042931540,99999999999999999999999⟩)
(.leaf ⟨⟨13,2,1,1,2⟩,259524849750831,101376894433918,9999999999999999999⟩))))))
(.branch 147 101
(.branch 138 101
(.branch 13763 99
(.branch 13731 99
(.leaf ⟨⟨13,3,1,3,1⟩,113407191582257097,49615646317237479,999999999999999999999⟩)
(.leaf ⟨⟨13,4,0,5,1⟩,3302766552612601809,2477074914459451356,99999999999999999999999⟩))
(.branch 13764 99
(.leaf ⟨⟨13,4,1,0,3⟩,59909235707886201,26210290622200212,999999999999999999999⟩)
(.leaf ⟨⟨13,5,0,2,3⟩,1746292483357260993,1309719362517945744,99999999999999999999999⟩)))
(.branch 14 102
(.branch 13862 99
(.leaf ⟨⟨13,7,1,0,0⟩,9055179089397,1697846079261,999999999999999999999⟩)
(.leaf ⟨⟨13,8,0,2,0⟩,1301551745484753,976163809113564,99999999999999999999999⟩))
(.branch 146802 98
(.leaf ⟨⟨14,0,0,4,5⟩,678616971106553894961,508962728329915421220,99999999999999999999999⟩)
(.branch 14681 99
(.leaf ⟨⟨14,0,0,9,0⟩,42210108871436748529,31657581653577561396,99999999999999999999999⟩)
(.leaf ⟨⟨14,0,1,3,1⟩,94973199855471,37098906193543,9999999999999999999⟩)))))
(.branch 14746 99
(.branch 14714 99
(.branch 14713 99
(.leaf ⟨⟨14,1,0,1,7⟩,352467705617546853537,264350779213160140152,99999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,0,3⟩,250640523097083,82241421641230,9999999999999999999⟩))
(.branch 14715 99
(.leaf ⟨⟨14,1,1,5,0⟩,41501397193872777,18156861272319339,999999999999999999999⟩)
(.leaf ⟨⟨14,2,0,7,0⟩,1208648451885818769,906486338914364076,99999999999999999999999⟩)))
(.branch 148 101
(.branch 14747 99
(.leaf ⟨⟨14,2,1,2,2⟩,21923803526083641,9591664042661592,999999999999999999999⟩)
(.leaf ⟨⟨14,3,0,4,2⟩,639056279917814913,479292209938361184,99999999999999999999999⟩))
(.branch 14812 99
(.leaf ⟨⟨14,4,0,1,4⟩,48146045513452551,12036511378363137,99999999999999999999999⟩)
(.branch 149 101
(.leaf ⟨⟨14,4,1,0,0⟩,27420761277,14995728823,9999999999999999999⟩)
(.leaf ⟨⟨14,7,0,1,1⟩,261385242939009,196038932204256,99999999999999999999999⟩)))))))
(.branch 178259 98
(.branch 159 101
(.branch 15762 99
(.branch 15729 99
(.branch 157287 98
(.leaf ⟨⟨15,0,0,0,8⟩,66918118080006534033,50188588560004900524,99999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,8,0⟩,783266940594925969,587450205446194476,99999999999999999999999⟩))
(.branch 15730 99
(.leaf ⟨⟨15,0,1,4,1⟩,8023022750514681,3510072453350172,999999999999999999999⟩)
(.leaf ⟨⟨15,1,0,6,1⟩,233862845310573633,175397133982930224,99999999999999999999999⟩)))
(.branch 158 101
(.branch 15763 99
(.leaf ⟨⟨15,1,1,1,3⟩,845548704026901,158540382005043,999999999999999999999⟩)
(.leaf ⟨⟨15,2,0,3,3⟩,17619060398993991,4404765099748497,99999999999999999999999⟩))
(.branch 15827 99
(.leaf ⟨⟨15,3,0,0,5⟩,64891292731411041,48668469548558280,99999999999999999999999⟩)
(.branch 15861 99
(.leaf ⟨⟨15,4,1,1,0⟩,3318849576441,1451996689692,999999999999999999999⟩)
(.leaf ⟨⟨15,5,0,3,0⟩,95654011323969,71740508492976,99999999999999999999999⟩)))))
(.branch 168 101
(.branch 167774 98
(.branch 16 102
(.leaf ⟨⟨15,6,0,0,2⟩,10421998574589,7816498930941,99999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,5,2⟩,6447700658129031,1611925164532257,99999999999999999999999⟩))
(.branch 16778 99
(.leaf ⟨⟨16,0,0,7,0⟩,14389858936637233,10792394202477924,99999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,0,4⟩,813428446124889,355874945179638,999999999999999999999⟩)))
(.branch 16812 99
(.branch 16811 99
(.leaf ⟨⟨16,1,0,2,4⟩,23746988850498081,17810241637873560,99999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,0⟩,1559543139,1486439554,9999999999999999999⟩))
(.branch 169 101
(.leaf ⟨⟨16,3,1,0,1⟩,660207559977,288840807489,999999999999999999999⟩)
(.branch 17 102
(.leaf ⟨⟨16,4,0,2,1⟩,3813933634749,2860450226061,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,1,5⟩,912522858801309,684392144100981,99999999999999999999999⟩))))))
(.branch 19 102
(.branch 179 101
(.branch 17827 99
(.branch 17826 99
(.leaf ⟨⟨17,0,0,6,0⟩,7460453801339,1865113450334,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,0,1⟩,2786345163,1610855797,9999999999999999999⟩))
(.branch 17860 99
(.leaf ⟨⟨17,1,1,2,0⟩,241603162857,105701383749,999999999999999999999⟩)
(.leaf ⟨⟨17,2,0,4,0⟩,1395710205309,1046782653981,99999999999999999999999⟩)))
(.branch 18875 99
(.branch 18 102
(.leaf ⟨⟨17,3,0,1,2⟩,539743702743,134935925685,99999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,5,0⟩,4664513786737,3498385340052,99999999999999999999999⟩))
(.branch 189 101
(.leaf ⟨⟨18,0,1,1,1⟩,47778730713,20903194686,999999999999999999999⟩)
(.branch 18908 99
(.leaf ⟨⟨18,1,0,3,1⟩,197519376663,49379844165,99999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,3⟩,744579133137,558434349852,99999999999999999999999⟩)))))
(.branch 21 102
(.branch 1992302 97
(.branch 191 101
(.leaf ⟨⟨18,5,0,0,0⟩,396395937,297296952,99999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,2,2⟩,272478966417,204359224812,99999999999999999999999⟩))
(.branch 2 103
(.leaf ⟨⟨19,0,0,4,0⟩,81635346961,61226510220,99999999999999999999999⟩)
(.leaf ⟨⟨20,0,0,3,0⟩,1389317041,1041987780,99999999999999999999999⟩)))
(.branch 22021 99
(.branch 22 102
(.leaf ⟨⟨20,2,0,1,0⟩,4473063,1118265,99999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,2,0⟩,22706257,17029692,99999999999999999999999⟩))
(.branch 23 102
(.leaf ⟨⟨21,1,0,0,1⟩,1321677,991257,99999999999999999999999⟩)
(.branch 24 102
(.leaf ⟨⟨22,0,0,1,0⟩,69629,52221,99999999999999999999999⟩)
(.leaf ⟨⟨23,0,0,0,0⟩,4753,3564,99999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_25 : testLength (tableTest table25) 25 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_2_0 : splitLow (bitClearProfile) ⟨20,2,0,1,0⟩ 4473063 1118265 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,2,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨19,2,0,1,0⟩),(3,⟨20,1,0,1,0⟩),(7,⟨20,2,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_5_1_1_0 : splitLow (bitClearProfile) ⟨18,5,0,0,0⟩ 396395937 297296952 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,5,0,0,0⟩ : DigitCounts).directMoves = [(1,⟨17,5,0,0,0⟩),(3,⟨18,4,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_0_1_3_2 : splitLow (bitClearProfile) ⟨19,0,0,2,2⟩ 272478966417 204359224812 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,0,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨18,0,0,2,2⟩),(7,⟨19,0,0,1,2⟩),(9,⟨19,0,0,2,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_25_2_1_1_3 : splitLow (bitClearProfile) ⟨18,2,0,0,3⟩ 744579133137 558434349852 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,2,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨17,2,0,0,3⟩),(3,⟨18,1,0,0,3⟩),(9,⟨18,2,0,0,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev valid_table_25 : table25.valid :=
  ⟨⟨⟨⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,⟨C,
  C⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,
  ⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,B⟩,⟨C,⟨B,C⟩⟩⟩⟩,⟨⟨⟨B,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨B,C⟩,⟨C,C⟩⟩,
  ⟨⟨C,C⟩,⟨C,B⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨B,⟨C,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,B⟩⟩,⟨⟨B,B⟩,⟨C,⟨C,B⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,
  ⟨⟨B,B⟩,⟨B,⟨B,B⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨B,B⟩⟩,⟨⟨B,B⟩,⟨B,⟨B,(V (ps 6561 16807))⟩⟩⟩⟩,⟨⟨⟨(V (ps 19683 11529)),
  B⟩,⟨C,B⟩⟩,⟨⟨B,B⟩,⟨B,⟨(V (ps 19683 16807)),B⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,C⟩,⟨B,(V (ps 9 16807))⟩⟩,
  ⟨⟨(V (ps 19683 16121)),B⟩,⟨B,⟨(V (ps 81 16807)),(V (S bs) family_25_2_1_1_3)⟩⟩⟩⟩,
  ⟨⟨⟨(V (S bs) family_25_5_1_1_0),(V (S bs) family_25_0_1_3_2)⟩,⟨B,B⟩⟩,⟨⟨(V (S bs) family_25_2_1_2_0),
  B⟩,⟨B,⟨C,C⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table27 : FamilyTree :=
(.branch 13633 99
(.branch 107481 98
(.branch 9506 99
(.branch 85 101
(.branch 7605 99
(.branch 6 102
(.branch 4 102
(.leaf ⟨⟨3,22,0,0,0⟩,530791516276966454522859,132697879069241613630714,9999999999999999999999999⟩)
(.leaf ⟨⟨5,19,0,1,0⟩,969775097265723347701011,242443774316430836925252,9999999999999999999999999⟩))
(.branch 68 101
(.leaf ⟨⟨6,15,0,0,4⟩,4777123646492698090705731,1194280911623174522676432,9999999999999999999999999⟩)
(.branch 7 102
(.leaf ⟨⟨6,18,0,0,1⟩,192419371220494012133427,48104842805123503033356,9999999999999999999999999⟩)
(.leaf ⟨⟨7,8,2,2,0⟩,2494957237379746100703,2348768336752026602614,9999999999999999999⟩))))
(.branch 78 101
(.branch 77 101
(.leaf ⟨⟨7,10,1,1,2⟩,21262255941537598481739,12292241716201424122255,999999999999999999999⟩)
(.branch 7734 99
(.leaf ⟨⟨7,12,0,5,1⟩,32614358224498861000178583,8153589556124715250044645,9999999999999999999999999⟩)
(.leaf ⟨⟨7,13,0,2,3⟩,1748189891057608309066371,437047472764402077266592,9999999999999999999999999⟩)))
(.branch 7833 99
(.leaf ⟨⟨7,15,1,0,0⟩,2434384889882028743499,1977937723029148354092,99999999999999999999999⟩)
(.branch 8 102
(.leaf ⟨⟨7,16,0,2,0⟩,70415929020028368104307,17603982255007092026076,9999999999999999999999999⟩)
(.leaf ⟨⟨8,3,4,0,0⟩,217825066634415219,18985241403439021,999999999999999⟩)))))
(.branch 8717 99
(.branch 8621 99
(.branch 86 101
(.leaf ⟨⟨8,4,3,1,1⟩,30045166740345664467,1789799971836997590,99999999999999999⟩)
(.leaf ⟨⟨8,7,2,1,1⟩,48940116207765972651,39190327432000095286,9999999999999999999⟩))
(.branch 8652 99
(.leaf ⟨⟨8,8,1,3,1⟩,7780929205247946037899,4498349696783968803160,999999999999999999999⟩)
(.branch 87 101
(.leaf ⟨⟨8,9,1,0,3⟩,2449094164141134657357,1951621912049966680081,999999999999999999999⟩)
(.leaf ⟨⟨8,10,0,7,0⟩,11935234582688883594182103,2983808645672220898545525,9999999999999999999999999⟩))))
(.branch 8782 99
(.branch 8718 99
(.leaf ⟨⟨8,10,1,2,2⟩,1073243401131887480425707,872010263419658577845886,99999999999999999999999⟩)
(.branch 8750 99
(.leaf ⟨⟨8,11,0,4,2⟩,639750636858606546268611,159937659214651636567152,9999999999999999999999999⟩)
(.leaf ⟨⟨8,12,0,1,4⟩,16434282333931171246826163,4108570583482792811706540,9999999999999999999999999⟩)))
(.branch 88 101
(.leaf ⟨⟨8,12,1,0,0⟩,10260172785672643617,8817335987687428108,999999999999999999999⟩)
(.branch 9 102
(.leaf ⟨⟨8,15,0,1,1⟩,13894543901532102962643,3473635975383025740660,9999999999999999999999999⟩)
(.leaf ⟨⟨9,2,3,3,0⟩,10995038156313052947,9588446360925347931,99999999999999999⟩))))))
(.branch 9832 99
(.branch 97 101
(.branch 9604 99
(.branch 96 101
(.leaf ⟨⟨9,3,3,0,2⟩,5760627984876184371,2323378279056507954,99999999999999999⟩)
(.leaf ⟨⟨9,5,2,3,0⟩,17909650817687258091,909474455585681074,9999999999999999999⟩))
(.branch 9635 99
(.leaf ⟨⟨9,6,1,5,0⟩,2847433473830257344459,1646172477058117527265,999999999999999999999⟩)
(.branch 9636 99
(.leaf ⟨⟨9,6,2,0,2⟩,460073411548701639003,454681926257115291670,9999999999999999999⟩)
(.leaf ⟨⟨9,7,1,2,2⟩,896246774592724327437,714196648503577198426,999999999999999999999⟩))))
(.branch 9734 99
(.branch 9701 99
(.leaf ⟨⟨9,8,1,4,1⟩,392753757981658564319787,319112428360097583509826,99999999999999999999999⟩)
(.branch 9733 99
(.leaf ⟨⟨9,9,0,6,1⟩,234116945450009803016451,58529236362502450754112,9999999999999999999999999⟩)
(.leaf ⟨⟨9,9,1,1,3⟩,205775392247762181916491,167192506201306772807148,99999999999999999999999⟩)))
(.branch 9765 99
(.leaf ⟨⟨9,10,0,3,3⟩,6014130755032577680784883,1503532688758144420196220,9999999999999999999999999⟩)
(.branch 98 101
(.leaf ⟨⟨9,11,0,0,5⟩,3147218384389689987928467,786804596097422496982116,9999999999999999999999999⟩)
(.leaf ⟨⟨9,12,1,1,0⟩,35098467179306909679,2193654198706681854,99999999999999999999999⟩)))))
(.branch 10619 99
(.branch 1 103
(.branch 9864 99
(.leaf ⟨⟨9,13,0,3,0⟩,5084712682148846092563,1271178170537211523140,9999999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,2⟩,389795767866306717237,292346825899730037927,9999999999999999999999999⟩))
(.branch 105 101
(.leaf ⟨⟨10,0,4,1,0⟩,9181763869898277,4131345413140264,999999999999999⟩)
(.branch 106 101
(.leaf ⟨⟨10,1,3,2,1⟩,2108103610987306611,454971580105658946,99999999999999999⟩)
(.leaf ⟨⟨10,4,2,2,1⟩,168364008707275207323,40117986449780420494,9999999999999999999⟩))))
(.branch 107 101
(.branch 10651 99
(.leaf ⟨⟨10,5,1,4,1⟩,327981787196636352717,261360486672319593571,999999999999999999999⟩)
(.branch 106835 98
(.leaf ⟨⟨10,6,1,1,3⟩,858676584372621156513,737925189695221306378,999999999999999999999⟩)
(.leaf ⟨⟨10,6,1,6,0⟩,143728360450230485129067,116779292865812269167366,99999999999999999999999⟩)))
(.branch 10716 99
(.leaf ⟨⟨10,7,0,8,0⟩,85675169337825565773891,21418792334456391443472,9999999999999999999999999⟩)
(.branch 10717 99
(.leaf ⟨⟨10,7,1,3,2⟩,75303569088077579451531,61184149884063033304368,99999999999999999999999⟩)
(.leaf ⟨⟨10,8,0,5,2⟩,2200873028933580096260403,550218257233395024065100,9999999999999999999999999⟩)))))))
(.branch 12 102
(.branch 11635 99
(.branch 11 102
(.branch 10781 99
(.branch 10749 99
(.leaf ⟨⟨10,8,1,0,4⟩,1125259480821602410137,492301022859451054434,99999999999999999999999⟩)
(.leaf ⟨⟨10,9,0,2,4⟩,1151725551123250367476947,287931387780812591869236,9999999999999999999999999⟩))
(.branch 108 101
(.leaf ⟨⟨10,9,1,1,0⟩,738465402311969409,265386003955864006,999999999999999999999⟩)
(.branch 10848 99
(.leaf ⟨⟨10,11,1,0,1⟩,34412437927167539211,27960105815823625608,99999999999999999999999⟩)
(.leaf ⟨⟨10,12,0,2,1⟩,142645883043286454517,106984412282464840887,9999999999999999999999999⟩))))
(.branch 11601 99
(.branch 11538 99
(.leaf ⟨⟨11,0,3,1,2⟩,11527926390544977,258928034162631,99999999999999999⟩)
(.branch 116 101
(.leaf ⟨⟨11,1,1,3,5⟩,62906834422089326441997,50128883680102432008466,999999999999999999999⟩)
(.leaf ⟨⟨11,2,1,0,7⟩,7744432897419263646237,363020292066527983417,999999999999999999999⟩)))
(.branch 11603 99
(.leaf ⟨⟨11,2,2,4,0⟩,61612861592160916443,30084405074297322481,9999999999999999999⟩)
(.branch 11634 99
(.leaf ⟨⟨11,3,1,6,0⟩,120025037503295821197,95644951760438857516,999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,2⟩,32242253887720118907,3652442823218294719,9999999999999999999⟩)))))
(.branch 11733 99
(.branch 116993 98
(.branch 11667 99
(.leaf ⟨⟨11,4,1,3,2⟩,314232964346694619233,270043953735440688403,999999999999999999999⟩)
(.leaf ⟨⟨11,5,1,0,4⟩,54751187520005346027,4277436525000417658,999999999999999999999⟩))
(.branch 117 101
(.leaf ⟨⟨11,5,1,5,1⟩,27557364636560626164171,22390358767205508758388,99999999999999999999999⟩)
(.branch 11732 99
(.leaf ⟨⟨11,6,0,7,1⟩,805410172606237739844723,201352543151559434961180,9999999999999999999999999⟩)
(.leaf ⟨⟨11,6,1,2,3⟩,411789058596657123417,180157713136037491494,99999999999999999999999⟩))))
(.branch 118 101
(.branch 11764 99
(.leaf ⟨⟨11,7,0,4,3⟩,421474325292931585476627,105368581323232896369156,9999999999999999999999999⟩)
(.branch 11797 99
(.leaf ⟨⟨11,8,0,1,5⟩,220190481021685977497331,55047620255421494374332,9999999999999999999999999⟩)
(.leaf ⟨⟨11,8,1,0,1⟩,48201401702602827,27866435359317259,999999999999999999999⟩)))
(.branch 11831 99
(.leaf ⟨⟨11,9,1,2,0⟩,12593242411694751051,10232009459501985228,99999999999999999999999⟩)
(.branch 11863 99
(.leaf ⟨⟨11,10,0,4,0⟩,52201305469734914997,39150979102301186247,9999999999999999999999999⟩)
(.leaf ⟨⟨11,11,0,1,2⟩,39053224044580927671,9763306011145231917,9999999999999999999999999⟩))))))
(.branch 12747 99
(.branch 12651 99
(.branch 12618 99
(.branch 126 101
(.leaf ⟨⟨12,0,1,2,6⟩,2834077638576993143517,132847389308296553602,999999999999999999999⟩)
(.leaf ⟨⟨12,1,2,3,1⟩,11799062884379820987,4286378313466106842,9999999999999999999⟩))
(.branch 126496 98
(.leaf ⟨⟨12,2,1,1,7⟩,541646960680186618950063,33852935042511663684378,99999999999999999999999⟩)
(.branch 12650 99
(.leaf ⟨⟨12,2,1,5,1⟩,114993651485507358753,98822669245357886428,999999999999999999999⟩)
(.leaf ⟨⟨12,2,2,0,3⟩,6164174603781696411,1468807229807357347,9999999999999999999⟩))))
(.branch 127 101
(.branch 12652 99
(.leaf ⟨⟨12,2,3,0,0⟩,68853531566547,38528392175421,99999999999999999⟩)
(.branch 126824 98
(.leaf ⟨⟨12,3,1,2,3⟩,20036214180084260907,1565329232819082883,999999999999999999999⟩)
(.leaf ⟨⟨12,3,1,7,0⟩,10084626199113254598411,8193758786779519361208,99999999999999999999999⟩)))
(.branch 12715 99
(.leaf ⟨⟨12,4,0,9,0⟩,294740104317570006609843,73685026079392501652460,9999999999999999999999999⟩)
(.branch 12716 99
(.leaf ⟨⟨12,4,1,4,2⟩,150694334657913999897,65928771412837374954,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,0,6,2⟩,154238661031600173255507,38559665257900043313876,9999999999999999999999999⟩)))))
(.branch 12813 99
(.branch 12749 99
(.branch 12748 99
(.leaf ⟨⟨12,5,1,1,4⟩,2753993812055194279179,2237619972294845351832,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,2,0,0⟩,1093284735717951,345922123410757,9999999999999999999⟩))
(.branch 12780 99
(.leaf ⟨⟨12,6,0,3,4⟩,80578775328923644561971,20144693832230911140492,9999999999999999999999999⟩)
(.branch 128 101
(.leaf ⟨⟨12,6,1,2,0⟩,17639318013709707,10197730726675924,999999999999999999999⟩)
(.leaf ⟨⟨12,7,0,0,6⟩,8406350239079029769847,2101587559769757442461,9999999999999999999999999⟩))))
(.branch 13 102
(.branch 12847 99
(.leaf ⟨⟨12,8,1,1,1⟩,2459517001088625387,1998357563384508126,99999999999999999999999⟩)
(.branch 129 101
(.leaf ⟨⟨12,9,0,3,1⟩,14291539541386801911,3572884885346700477,9999999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,3⟩,38044357497317147571,9511089374329286892,9999999999999999999999999⟩)))
(.branch 131 101
(.leaf ⟨⟨12,13,0,0,0⟩,3611991342055509,2708993506541631,9999999999999999999999999⟩)
(.branch 136327 98
(.leaf ⟨⟨13,0,1,3,6⟩,198215874499790896524783,12388492156236931032798,99999999999999999999999⟩)
(.leaf ⟨⟨13,0,1,7,0⟩,42081962691160367073,36164186687715940453,999999999999999999999⟩))))))))
(.branch 15827 99
(.branch 147132 98
(.branch 13764 99
(.branch 13698 99
(.branch 13665 99
(.branch 13634 99
(.leaf ⟨⟨13,0,2,2,2⟩,2255781622264876251,1101455870246521606,9999999999999999999⟩)
(.leaf ⟨⟨13,1,0,5,6⟩,29096088728867915908465683,7274022182216978977116420,9999999999999999999999999⟩))
(.branch 136653 98
(.leaf ⟨⟨13,1,1,0,8⟩,511728296837165190162891,415779241180196717007348,99999999999999999999999⟩)
(.branch 13666 99
(.leaf ⟨⟨13,1,1,4,2⟩,7332258839564442987,572832721840972108,999999999999999999999⟩)
(.leaf ⟨⟨13,2,0,2,8⟩,15027369669596208798136179,3756842417399052199534044,9999999999999999999999999⟩))))
(.branch 137301 98
(.branch 136981 98
(.leaf ⟨⟨13,2,1,1,4⟩,11479780345031524449,9865436234011466323,999999999999999999999⟩)
(.branch 137 101
(.leaf ⟨⟨13,2,1,6,1⟩,55146638852865647577,24126654498128720814,99999999999999999999999⟩)
(.leaf ⟨⟨13,3,0,8,1⟩,56443686196749278461587,14110921549187319615396,9999999999999999999999999⟩)))
(.branch 13731 99
(.leaf ⟨⟨13,3,1,3,3⟩,1007824896013492068939,818857728010962306012,99999999999999999999999⟩)
(.branch 13763 99
(.leaf ⟨⟨13,4,0,5,3⟩,29487828008648936228211,7371957002162234057052,9999999999999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,5⟩,525447963811394589483,426926470596758103954,99999999999999999999999⟩)))))
(.branch 13862 99
(.branch 138 101
(.branch 13796 99
(.leaf ⟨⟨13,5,0,2,5⟩,3076306496575026745527,769076624143756686381,9999999999999999999999999⟩)
(.leaf ⟨⟨13,5,1,1,1⟩,10322391604605633,3709609482905149,999999999999999999999⟩))
(.branch 13830 99
(.leaf ⟨⟨13,6,1,3,0⟩,900061015030298667,731299574712117666,99999999999999999999999⟩)
(.branch 138611 98
(.leaf ⟨⟨13,7,0,5,0⟩,5229993360595901751,1307498340148975437,9999999999999999999999999⟩)
(.leaf ⟨⟨13,7,1,0,2⟩,68378732647878429,47010378695416419,99999999999999999999999⟩))))
(.branch 14681 99
(.branch 14 102
(.leaf ⟨⟨13,8,0,2,2⟩,13922344513192877811,3480586128298219452,9999999999999999999999999⟩)
(.branch 1468011 97
(.leaf ⟨⟨14,0,0,1,9⟩,3243394974132854005689,1216273115299820252133,999999999999999999999999⟩)
(.leaf ⟨⟨14,0,0,4,7⟩,5499270625926001726005939,1374817656481500431501484,9999999999999999999999999⟩)))
(.branch 146812 98
(.leaf ⟨⟨14,0,1,3,3⟩,4201029204148863009,3610259472315429148,999999999999999999999⟩)
(.branch 147 101
(.leaf ⟨⟨14,0,1,8,0⟩,20180929718904194457,8829156752020585074,99999999999999999999999⟩)
(.leaf ⟨⟨14,1,0,10,0⟩,20655584599663925862867,5163896149915981465716,9999999999999999999999999⟩))))))
(.branch 149 101
(.branch 14748 99
(.branch 14715 99
(.branch 14714 99
(.leaf ⟨⟨14,1,1,0,5⟩,312748629651771831,161261012164194850,999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,5,2⟩,368813835593414793099,299661241419649519392,99999999999999999999999⟩))
(.branch 14746 99
(.leaf ⟨⟨14,2,0,7,2⟩,10791079873306827600051,2697769968326706900012,9999999999999999999999999⟩)
(.branch 14747 99
(.leaf ⟨⟨14,2,1,2,4⟩,192287846534241489003,156233875309071209814,99999999999999999999999⟩)
(.leaf ⟨⟨14,2,2,1,0⟩,389752372923291,92870682610627,9999999999999999999⟩))))
(.branch 14812 99
(.branch 14779 99
(.leaf ⟨⟨14,3,0,4,4⟩,1125775323620886940407,281443830905221735101,9999999999999999999999999⟩)
(.branch 148 101
(.leaf ⟨⟨14,3,1,3,0⟩,3777482432961153,1357532749345414,999999999999999999999⟩)
(.leaf ⟨⟨14,4,0,1,6⟩,2931957870992525088819,732989467748131272204,9999999999999999999999999⟩)))
(.branch 14813 99
(.leaf ⟨⟨14,4,1,0,2⟩,401332371339501,119145547741414,999999999999999999999⟩)
(.branch 14845 99
(.leaf ⟨⟨14,5,1,2,1⟩,25023218577588189,17203462772091879,99999999999999999999999⟩)
(.leaf ⟨⟨14,6,0,4,1⟩,5094886324672473651,1273721581168118412,9999999999999999999999999⟩)))))
(.branch 15730 99
(.branch 151 101
(.branch 15 102
(.leaf ⟨⟨14,7,0,1,3⟩,2703637795241342547,675909448810335636,9999999999999999999999999⟩)
(.leaf ⟨⟨14,10,0,1,0⟩,1900391641723827,475097910430956,9999999999999999999999999⟩))
(.branch 157287 98
(.leaf ⟨⟨15,0,0,0,10⟩,535557321136916770612851,133889330284229192653212,9999999999999999999999999⟩)
(.branch 15729 99
(.leaf ⟨⟨15,0,0,9,1⟩,3948999051335115541491,987249762833778885372,9999999999999999999999999⟩)
(.leaf ⟨⟨15,0,1,4,3⟩,70367797519999057323,57173835484999234074,99999999999999999999999⟩))))
(.branch 15764 99
(.branch 15762 99
(.leaf ⟨⟨15,1,0,6,3⟩,411977831430231602487,102994457857557900621,9999999999999999999999999⟩)
(.branch 15763 99
(.leaf ⟨⟨15,1,1,1,5⟩,36636428182469027787,29767097898256085076,99999999999999999999999⟩)
(.leaf ⟨⟨15,1,2,0,1⟩,75687628992507,46417803718060,9999999999999999999⟩)))
(.branch 15795 99
(.leaf ⟨⟨15,2,0,3,5⟩,1072950898986900280179,268237724746725070044,9999999999999999999999999⟩)
(.branch 158 101
(.leaf ⟨⟨15,2,1,2,1⟩,146867706688941,43601350423279,999999999999999999999⟩)
(.leaf ⟨⟨15,3,0,0,7⟩,558135239942741064723,139533809985685266180,9999999999999999999999999⟩)))))))
(.branch 17860 99
(.branch 16812 99
(.branch 16 102
(.branch 15860 99
(.branch 15829 99
(.leaf ⟨⟨15,3,1,4,0⟩,9157254657032349,6295612576709739,99999999999999999999999⟩)
(.leaf ⟨⟨15,4,0,6,0⟩,1864475242423199091,466118810605799772,9999999999999999999999999⟩))
(.branch 15861 99
(.leaf ⟨⟨15,4,1,1,2⟩,33981011778665259,27609572070165522,99999999999999999999999⟩)
(.branch 159 101
(.leaf ⟨⟨15,5,0,3,2⟩,989397095926606227,247349273981651556,9999999999999999999999999⟩)
(.leaf ⟨⟨15,6,0,0,4⟩,523489641746872563,130872410436718140,9999999999999999999999999⟩))))
(.branch 167783 98
(.branch 161 101
(.leaf ⟨⟨15,9,0,0,1⟩,385955652131091,96488913032772,9999999999999999999999999⟩)
(.branch 16778 99
(.leaf ⟨⟨16,0,0,5,4⟩,392646716730307509939,98161679182576877484,9999999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,0,6⟩,6971267841592720491,5664155121294085398,99999999999999999999999⟩)))
(.branch 168 101
(.leaf ⟨⟨16,0,1,4,0⟩,53746283151981,15955927810744,999999999999999999999⟩)
(.branch 16811 99
(.leaf ⟨⟨16,1,0,2,6⟩,204249765447724629843,51062441361931157460,9999999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,2⟩,15813342099513,3706252054573,999999999999999999999⟩)))))
(.branch 17 102
(.branch 16876 99
(.branch 16844 99
(.leaf ⟨⟨16,2,1,3,1⟩,12435361877850219,10103731525753302,99999999999999999999999⟩)
(.leaf ⟨⟨16,3,0,5,1⟩,362070176393809107,90517544098452276,9999999999999999999999999⟩))
(.branch 169 101
(.leaf ⟨⟨16,3,1,0,3⟩,262941898463811,82169343269940,99999999999999999999999⟩)
(.branch 16909 99
(.leaf ⟨⟨16,4,0,2,3⟩,191571197962847283,47892799490711820,9999999999999999999999999⟩)
(.leaf ⟨⟨16,6,1,0,0⟩,702393346557,482895425757,99999999999999999999999⟩))))
(.branch 178269 98
(.branch 171 101
(.leaf ⟨⟨16,7,0,2,0⟩,141240591490131,35310147872532,9999999999999999999999999⟩)
(.branch 17826 99
(.leaf ⟨⟨17,0,0,1,7⟩,5547645047120497461,4160733785340373095,9999999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,0,3⟩,3929606019927,61400094061,999999999999999999999⟩)))
(.branch 17827 99
(.leaf ⟨⟨17,0,1,5,0⟩,4550724564657579,3697463708784282,99999999999999999999999⟩)
(.branch 17859 99
(.leaf ⟨⟨17,1,0,7,0⟩,132499694180999187,33124923545249796,9999999999999999999999999⟩)
(.leaf ⟨⟨17,1,1,2,2⟩,96223669899651,30069896843640,99999999999999999999999⟩))))))
(.branch 191 101
(.branch 18875 99
(.branch 17925 99
(.branch 179 101
(.leaf ⟨⟨17,2,0,4,2⟩,70105539751378803,17526384937844700,9999999999999999999999999⟩)
(.leaf ⟨⟨17,3,0,1,4⟩,36994848743513619,9248712185878404,9999999999999999999999999⟩))
(.branch 18 102
(.leaf ⟨⟨17,3,1,0,0⟩,20858527809,7496033431,999999999999999999999⟩)
(.branch 181 101
(.leaf ⟨⟨17,6,0,1,1⟩,1136906948331,284226737082,9999999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,6,1⟩,25655144176659123,6413786044164780,9999999999999999999999999⟩))))
(.branch 18940 99
(.branch 189 101
(.leaf ⟨⟨18,0,1,1,3⟩,464168100450411,377136581615958,99999999999999999999999⟩)
(.branch 18908 99
(.leaf ⟨⟨18,1,0,3,3⟩,13538276456816979,3384569114204244,9999999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,5⟩,1425421870619607,356355467654901,9999999999999999999999999⟩)))
(.branch 19 102
(.leaf ⟨⟨18,3,1,1,0⟩,361105125003,293397914064,99999999999999999999999⟩)
(.branch 19006 99
(.leaf ⟨⟨18,4,0,3,0⟩,416051452971,104012863242,9999999999999999999999999⟩)
(.leaf ⟨⟨18,5,0,0,2⟩,5676097584339,1419024396084,9999999999999999999999999⟩)))))
(.branch 21005 99
(.branch 2 103
(.branch 19924 99
(.leaf ⟨⟨19,0,0,2,4⟩,521633578929687,130408394732421,9999999999999999999999999⟩)
(.branch 19925 99
(.leaf ⟨⟨19,0,1,1,0⟩,1528037217,1313156983,999999999999999999999⟩)
(.leaf ⟨⟨19,2,1,0,1⟩,71950202667,58459539666,99999999999999999999999⟩)))
(.branch 201 101
(.leaf ⟨⟨19,3,0,2,1⟩,2077169684499,519292421124,9999999999999999999999999⟩)
(.branch 21 102
(.leaf ⟨⟨20,0,1,2,0⟩,26330199147,21393286806,99999999999999999999999⟩)
(.leaf ⟨⟨20,1,0,4,0⟩,760140895059,190035223764,9999999999999999999999999⟩))))
(.branch 221 101
(.branch 22 102
(.leaf ⟨⟨20,2,0,1,2⟩,412144718643,103036179660,9999999999999999999999999⟩)
(.branch 22021 99
(.leaf ⟨⟨21,0,0,3,1⟩,150824488563,37706122140,9999999999999999999999999⟩)
(.leaf ⟨⟨21,1,0,0,3⟩,81324821907,20331205476,9999999999999999999999999⟩)))
(.branch 23 102
(.leaf ⟨⟨21,4,0,0,0⟩,42115059,10528764,9999999999999999999999999⟩)
(.branch 25 102
(.leaf ⟨⟨23,1,0,1,0⟩,669879,167469,9999999999999999999999999⟩)
(.leaf ⟨⟨24,0,0,0,1⟩,710451,177612,9999999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_27 : testLength (tableTest table27) 27 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_1_0 : splitLow (bitClearProfile) ⟨21,4,0,0,0⟩ 42115059 10528764 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨21,4,0,0,0⟩ : DigitCounts).directMoves = [(1,⟨20,4,0,0,0⟩),(3,⟨21,3,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_2_1_1 : splitLow (bitClearProfile) ⟨16,6,1,0,0⟩ 702393346557 482895425757 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,6,1,0,0⟩ : DigitCounts).directMoves = [(1,⟨15,6,1,0,0⟩),(3,⟨16,5,1,0,0⟩),(5,⟨16,6,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_2_1_2 : splitLow (bitClearProfile) ⟨19,2,1,0,1⟩ 71950202667 58459539666 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,2,1,0,1⟩ : DigitCounts).directMoves = [(1,⟨18,2,1,0,1⟩),(3,⟨19,1,1,0,1⟩),(5,⟨19,2,0,0,1⟩),(9,⟨19,2,1,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_0_1_3_4 : splitLow (bitClearProfile) ⟨19,0,0,2,4⟩ 521633578929687 130408394732421 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,0,0,2,4⟩ : DigitCounts).directMoves = [(1,⟨18,0,0,2,4⟩),(7,⟨19,0,0,1,4⟩),(9,⟨19,0,0,2,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_2_1_5_2 : splitLow (packedClearWith 19683 16807) ⟨17,2,0,4,2⟩ 70105539751378803 17526384937844700 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,2,0,4,2⟩ : DigitCounts).directMoves = [(1,⟨16,2,0,4,2⟩),(3,⟨17,1,0,4,2⟩),(7,⟨17,2,0,3,2⟩),(9,⟨17,2,0,4,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_3_1_2_4 : splitLow (packedClearWith 19683 10311) ⟨17,3,0,1,4⟩ 36994848743513619 9248712185878404 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,3,0,1,4⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,1,4⟩),(3,⟨17,2,0,1,4⟩),(7,⟨17,3,0,0,4⟩),(9,⟨17,3,0,1,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_7_1_3_0 : splitLow (packedClearWith 19683 16807) ⟨16,7,0,2,0⟩ 141240591490131 35310147872532 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,7,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,0⟩),(3,⟨16,6,0,2,0⟩),(7,⟨16,7,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_4_1_4_0 : splitLow (packedClearWith 729 16807) ⟨18,4,0,3,0⟩ 416051452971 104012863242 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,4,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,0⟩),(3,⟨18,3,0,3,0⟩),(7,⟨18,4,0,2,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_27_6_1_2_1 : splitLow (packedClearWith 19683 11319) ⟨17,6,0,1,1⟩ 1136906948331 284226737082 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,6,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,1⟩),(3,⟨17,5,0,1,1⟩),(7,⟨17,6,0,0,1⟩),(9,⟨17,6,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev valid_table_27 : table27.valid :=
  ⟨⟨⟨⟨⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,
  ⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨C,⟨C,B⟩⟩⟩,
  ⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,
  ⟨C,C⟩⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,⟨B,C⟩⟩⟩,⟨⟨B,⟨B,C⟩⟩,⟨B,⟨C,C⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩,
  ⟨⟨⟨C,B⟩,⟨B,⟨B,B⟩⟩⟩,⟨⟨B,⟨C,C⟩⟩,⟨C,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,⟨C,C⟩⟩⟩,⟨⟨C,⟨B,C⟩⟩,⟨B,⟨B,B⟩⟩⟩⟩,⟨⟨⟨B,B⟩,⟨C,⟨C,
  C⟩⟩⟩,⟨⟨C,⟨C,C⟩⟩,⟨C,⟨B,C⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,B⟩,⟨B,⟨B,B⟩⟩⟩,⟨⟨B,⟨C,C⟩⟩,⟨B,⟨C,B⟩⟩⟩⟩,⟨⟨⟨(V (ps 19683 16807)),
  B⟩,⟨(V (ps 19683 10773)),⟨(V (ps 19683 16807)),(V (S bs) family_27_7_2_1_1)⟩⟩⟩,
  ⟨⟨(V (S (ps 19683 16807)) family_27_7_1_3_0),⟨C,B⟩⟩,⟨B,⟨B,(V (ps 19683 16807))⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨(V (S (ps 19683 16807)) family_27_2_1_5_2),(V (S (ps 19683 10311)) family_27_3_1_2_4)⟩,⟨B,
  ⟨(V (S (ps 19683 11319)) family_27_6_1_2_1),B⟩⟩⟩,⟨⟨B,⟨(V (ps 19683 16807)),(V (ps 19683 15141))⟩⟩,
  ⟨(V (ps 19683 13867)),⟨(V (S (ps 729 16807)) family_27_4_1_4_0),(V (ps 19683 14651))⟩⟩⟩⟩,
  ⟨⟨⟨(V (S bs) family_27_0_1_3_4),⟨B,(V (S bs) family_27_3_2_1_2)⟩⟩,⟨(V (ps 6561 16807)),⟨B,
  (V (ps 1 16807))⟩⟩⟩,⟨⟨(V (ps 19683 15827)),⟨(V (ps 9 16807)),(V (ps 19683 17003))⟩⟩,
  ⟨(V (S bs) family_27_4_1_1_0),⟨B,C⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def table29 : FamilyTree :=
(.branch 14 102
(.branch 11734 99
(.branch 98 101
(.branch 87 101
(.branch 69 101
(.branch 67 101
(.branch 3 102
(.leaf ⟨⟨2,20,1,0,0⟩,3908555710766752983304689,427498280865113607548950,99999999999999999999999⟩)
(.branch 6 102
(.leaf ⟨⟨5,17,1,2,0⟩,127300009339740386869287561,55693754086136419255313307,9999999999999999999999999⟩)
(.leaf ⟨⟨6,10,3,0,0⟩,492760687680048114243,329629952207844685797,9999999999999999999⟩)))
(.branch 6817 99
(.branch 68 101
(.leaf ⟨⟨6,14,1,2,0⟩,2666431045956554087565879,1374878508071348201401156,99999999999999999999999⟩)
(.leaf ⟨⟨6,16,1,1,1⟩,17601904524618998688874203,14301547426252936434710289,9999999999999999999999999⟩))
(.branch 6849 99
(.leaf ⟨⟨6,17,0,3,1⟩,3589987404463664917590932229,2692490553347748688193199171,999999999999999999999999999⟩)
(.leaf ⟨⟨6,18,0,0,3⟩,379129903944375039380554833,284347427958281279535416124,999999999999999999999999999⟩))))
(.branch 7832 99
(.branch 7768 99
(.branch 7 102
(.leaf ⟨⟨6,21,0,0,0⟩,1442251695742464406733829,1081688771806848305050371,999999999999999999999999999⟩)
(.leaf ⟨⟨7,13,1,1,1⟩,171899933629041262301517,136982759610642255896521,99999999999999999999999⟩))
(.branch 78 101
(.leaf ⟨⟨7,14,1,3,0⟩,6441422460541108954730523,5233655749189651025718549,9999999999999999999999999⟩)
(.leaf ⟨⟨7,15,0,5,0⟩,1313757012363551206696513989,985317759272663405022385491,999999999999999999999999999⟩)))
(.branch 8 102
(.branch 7833 99
(.leaf ⟨⟨7,15,1,0,2⟩,23789110684049496552706317,16355013595284028879985592,9999999999999999999999999⟩)
(.leaf ⟨⟨7,16,0,2,2⟩,138742706808481095801358353,104057030106360821851018764,999999999999999999999999999⟩))
(.branch 85 101
(.leaf ⟨⟨8,3,4,0,2⟩,266451743797836962211,101285489524714880410,99999999999999999⟩)
(.leaf ⟨⟨8,7,3,1,0⟩,243711891822511358757,59737973483838233445,9999999999999999999⟩)))))
(.branch 95 101
(.branch 8816 99
(.branch 8751 99
(.branch 8719 99
(.leaf ⟨⟨8,10,2,1,0⟩,3884065586307244920393,1805483612385008380963,999999999999999999999⟩)
(.leaf ⟨⟨8,11,1,3,0⟩,62906834422089326441997,50128883680102432008466,99999999999999999999999⟩))
(.branch 88 101
(.leaf ⟨⟨8,12,1,0,2⟩,99486176451462848378583,1554471507054107005915,99999999999999999999999⟩)
(.leaf ⟨⟨8,13,1,2,1⟩,8705632487791928246158797,5985122335356950669234172,9999999999999999999999999⟩)))
(.branch 89 101
(.branch 8848 99
(.leaf ⟨⟨8,14,0,4,1⟩,50772936907051228626590673,38079702680288421469943004,999999999999999999999999999⟩)
(.leaf ⟨⟨8,15,0,1,3⟩,133721931388523437800551781,100291448541392578350413835,999999999999999999999999999⟩))
(.branch 9 102
(.leaf ⟨⟨8,18,0,1,0⟩,105590525268991802629653,79192893951743851972239,999999999999999999999999999⟩)
(.leaf ⟨⟨9,1,4,2,1⟩,97508098896297294051,20306252040659568316,99999999999999999⟩))))
(.branch 9735 99
(.branch 9636 99
(.branch 9635 99
(.leaf ⟨⟨9,6,1,5,2⟩,3483086800674635640795771,1142887856471364819636112,99999999999999999999999⟩)
(.leaf ⟨⟨9,6,2,0,4⟩,155484383555879062435989,69846500425492547578666,999999999999999999999⟩))
(.branch 97 101
(.leaf ⟨⟨9,6,3,0,1⟩,46942560444183688053,26909456035874828991,9999999999999999999⟩)
(.leaf ⟨⟨9,9,2,0,1⟩,3743510298942455076861,1330700926577200828102,999999999999999999999⟩)))
(.branch 9766 99
(.branch 9765 99
(.leaf ⟨⟨9,10,0,3,5⟩,2032509137885068424059074429,1524381853413801318044305821,999999999999999999999999999⟩)
(.leaf ⟨⟨9,10,1,2,1⟩,36406997357104450382103,568859333704757037220,99999999999999999999999⟩))
(.branch 9798 99
(.leaf ⟨⟨9,11,0,0,7⟩,3763939149468383122922415507,940984787367095780730603876,999999999999999999999999999⟩)
(.leaf ⟨⟨9,11,1,4,0⟩,3185828929002959871822477,2190257388689534911877952,9999999999999999999999999⟩))))))
(.branch 10847 99
(.branch 10619 99
(.branch 99 101
(.branch 9832 99
(.branch 9831 99
(.leaf ⟨⟨9,12,0,6,0⟩,18580372125259868912123793,13935279093944901684092844,999999999999999999999999999⟩)
(.leaf ⟨⟨9,12,1,1,2⟩,1676835201626685520941213,1152824201118346295647083,9999999999999999999999999⟩))
(.branch 9864 99
(.leaf ⟨⟨9,13,0,3,2⟩,48935582573364544148624421,36701686930023408111468315,999999999999999999999999999⟩)
(.leaf ⟨⟨9,14,0,0,4⟩,25719261652329374569153077,19289446239247030926864807,999999999999999999999999999⟩)))
(.branch 105 101
(.branch 1 103
(.leaf ⟨⟨9,17,0,0,1⟩,20982779730614586118437,15737084797960939588827,999999999999999999999999999⟩)
(.leaf ⟨⟨10,0,4,1,2⟩,389127867766114062159,339061855482729757774,99999999999999999⟩))
(.branch 106181 98
(.leaf ⟨⟨10,4,1,7,1⟩,1274636703005608927534011,418240168173715429347097,99999999999999999999999⟩)
(.leaf ⟨⟨10,4,2,2,3⟩,56899558743738093112149,11335458968479073237185,999999999999999999999⟩))))
(.branch 10750 99
(.branch 10718 99
(.branch 107 101
(.leaf ⟨⟨10,4,3,2,0⟩,17178644661863288373,4479197387419431636,9999999999999999999⟩)
(.leaf ⟨⟨10,7,2,2,0⟩,1369938763566656704701,144485728969920824323,999999999999999999999⟩))
(.branch 10749 99
(.leaf ⟨⟨10,8,0,5,4⟩,743797354071338101839024189,557848015553503576379268141,999999999999999999999999999⟩)
(.leaf ⟨⟨10,8,1,4,0⟩,13323152058284984814423,208174250910702887725,99999999999999999999999⟩)))
(.branch 108 101
(.branch 10781 99
(.leaf ⟨⟨10,9,0,2,6⟩,1377414707799662837698021587,344353676949915709424505396,999999999999999999999999999⟩)
(.leaf ⟨⟨10,9,1,1,2⟩,40041913260899432169,39416258366197878541,99999999999999999999999⟩))
(.branch 10815 99
(.leaf ⟨⟨10,10,1,3,1⟩,613638365966418523971933,421876376601912735230703,9999999999999999999999999⟩)
(.leaf ⟨⟨10,11,0,5,1⟩,17907991732761510516818661,13430993799571132887613995,999999999999999999999999999⟩)))))
(.branch 11604 99
(.branch 11 102
(.branch 109 101
(.branch 10848 99
(.leaf ⟨⟨10,11,1,0,3⟩,322287553654140125585709,221572693137221336340174,9999999999999999999999999⟩)
(.leaf ⟨⟨10,12,0,2,3⟩,9411971837714194229619957,7058978878285645672214967,999999999999999999999999999⟩))
(.branch 10946 99
(.leaf ⟨⟨10,14,1,0,0⟩,10623364742687604453,1991880889253925834,9999999999999999999999999⟩)
(.leaf ⟨⟨10,15,0,2,0⟩,7678654798537665183717,5758991098903248887787,999999999999999999999999999⟩)))
(.branch 11602 99
(.branch 116 101
(.leaf ⟨⟨11,0,3,1,4⟩,3367969815388985572437,2667405781523893846920,9999999999999999999⟩)
(.leaf ⟨⟨11,2,1,9,0⟩,466453699728161413657851,153055120223302963856482,99999999999999999999999⟩))
(.branch 11603 99
(.leaf ⟨⟨11,2,2,4,2⟩,20822411300672940338709,19765023226810642587133,999999999999999999999⟩)
(.leaf ⟨⟨11,2,4,0,0⟩,410216697993249,115273295749567,99999999999999999⟩))))
(.branch 11667 99
(.branch 11635 99
(.branch 11634 99
(.leaf ⟨⟨11,3,1,6,2⟩,5086722723868394810993799,3894522085461739777167127,99999999999999999999999⟩)
(.leaf ⟨⟨11,3,2,1,4⟩,38560362470246153178747,4368166061082572039779,999999999999999999999⟩))
(.branch 11636 99
(.leaf ⟨⟨11,3,3,1,1⟩,3301733740915499589,87057432621795399,9999999999999999999⟩)
(.leaf ⟨⟨11,4,1,3,4⟩,2638526281515180616614327,1360490113906265005441762,99999999999999999999999⟩)))
(.branch 11732 99
(.branch 117 101
(.leaf ⟨⟨11,5,1,0,6⟩,91146017946549795221097,89721861416134954670767,99999999999999999999999⟩)
(.leaf ⟨⟨11,6,0,7,3⟩,272192874123652306434308349,204144655592739229825731261,999999999999999999999999999⟩))
(.branch 11733 99
(.leaf ⟨⟨11,6,1,2,5⟩,120307249775509953633022077,82711234220663093122702677,9999999999999999999999999⟩)
(.leaf ⟨⟨11,6,2,1,1⟩,263485676148881448717,241871616777293517376,999999999999999999999⟩)))))))
(.branch 12814 99
(.branch 12619 99
(.branch 11831 99
(.branch 11797 99
(.branch 11764 99
(.leaf ⟨⟨11,7,0,4,5⟩,504065342695776630591822867,126016335673944157647955716,999999999999999999999999999⟩)
(.branch 11765 99
(.leaf ⟨⟨11,7,1,3,1⟩,14653350669016847529,14424392064813459286,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,0,1,7⟩,1827708205638423490723848213,1370781154228817618042886159,999999999999999999999999999⟩)))
(.branch 118 101
(.branch 117976 98
(.leaf ⟨⟨11,8,1,0,3⟩,448632864902730372669,245346097993680672553,99999999999999999999999⟩)
(.leaf ⟨⟨11,8,1,5,0⟩,224561151758172668199453,154385791833743709387123,9999999999999999999999999⟩))
(.branch 11830 99
(.leaf ⟨⟨11,9,0,7,0⟩,6553435169998534789038501,4915076377498901091778875,999999999999999999999999999⟩)
(.leaf ⟨⟨11,9,1,2,2⟩,117941230959242560818669,81084596284479260562834,9999999999999999999999999⟩))))
(.branch 12 102
(.branch 11895 99
(.branch 11863 99
(.leaf ⟨⟨11,10,0,4,2⟩,3444314034804417062234037,2583235526103312796675527,999999999999999999999999999⟩)
(.leaf ⟨⟨11,11,0,1,4⟩,1806571000591999681168773,1354928250443999760876579,999999999999999999999999999⟩))
(.branch 119 101
(.leaf ⟨⟨11,11,1,0,0⟩,373280622487598637,110817684801005845,99999999999999999999999⟩)
(.leaf ⟨⟨11,14,0,1,1⟩,1517143602440745152181,1137857701830558864135,999999999999999999999999999⟩)))
(.branch 12617 99
(.branch 126 101
(.leaf ⟨⟨12,0,2,6,1⟩,7619967921493023891669,5328024445106450299252,999999999999999999999⟩)
(.leaf ⟨⟨12,1,1,8,1⟩,1861487770158210019996359,1425201574027379546559712,99999999999999999999999⟩))
(.branch 12618 99
(.leaf ⟨⟨12,1,2,3,3⟩,14111176694263224170427,5126325908462811905662,999999999999999999999⟩)
(.leaf ⟨⟨12,1,3,3,0⟩,1208270494122559749,862544659378507008,9999999999999999999⟩)))))
(.branch 12717 99
(.branch 126824 98
(.branch 12651 99
(.branch 12650 99
(.leaf ⟨⟨12,2,1,5,3⟩,965569517134270486281207,497871782272358219488747,99999999999999999999999⟩)
(.leaf ⟨⟨12,2,2,0,5⟩,51166210510299921355053,2198548107864449745724,999999999999999999999⟩))
(.branch 12652 99
(.leaf ⟨⟨12,2,3,0,2⟩,126668799823119057,18678699973916970,9999999999999999999⟩)
(.leaf ⟨⟨12,3,1,2,5⟩,33354913746329226996777,32833743219042832824952,99999999999999999999999⟩)))
(.branch 12715 99
(.branch 127 101
(.leaf ⟨⟨12,3,1,7,2⟩,84937154845737394898402733,58394293956444458992651878,9999999999999999999999999⟩)
(.leaf ⟨⟨12,4,0,9,2⟩,99609067332859196425662909,74706800499644397319247181,999999999999999999999999999⟩))
(.branch 12716 99
(.leaf ⟨⟨12,4,1,4,4⟩,44026475645633195956848957,30268202006372822220333657,9999999999999999999999999⟩)
(.leaf ⟨⟨12,4,2,3,0⟩,96422665513407157197,64407327354658687033,999999999999999999999⟩))))
(.branch 12749 99
(.branch 127479 98
(.branch 12747 99
(.leaf ⟨⟨12,5,0,6,4⟩,184462869655930451158507347,46115717413982612789626836,999999999999999999999999999⟩)
(.leaf ⟨⟨12,5,1,1,6⟩,22797823273179830805987981,15673503500311133679116736,9999999999999999999999999⟩))
(.branch 12748 99
(.leaf ⟨⟨12,5,1,5,0⟩,5362398255800861289,5278610783053972831,99999999999999999999999⟩)
(.leaf ⟨⟨12,5,2,0,2⟩,50574480014333296413,24299457194386701010,999999999999999999999⟩)))
(.branch 128 101
(.branch 12780 99
(.leaf ⟨⟨12,6,0,3,6⟩,668850388925141716388958933,501637791693856287291719199,999999999999999999999999999⟩)
(.leaf ⟨⟨12,6,1,2,2⟩,164177337087556108029,89784481219757246578,99999999999999999999999⟩))
(.branch 12813 99
(.leaf ⟨⟨12,7,0,0,8⟩,346124322386789125299315237,259593241790091843974486427,999999999999999999999999999⟩)
(.leaf ⟨⟨12,7,1,4,1⟩,43160630320551956794029,29672933345379470295894,9999999999999999999999999⟩))))))
(.branch 137301 98
(.branch 13633 99
(.branch 12911 99
(.branch 12847 99
(.branch 12846 99
(.leaf ⟨⟨12,8,0,6,1⟩,1260447797220759848563317,945335847915569886422487,999999999999999999999999999⟩)
(.leaf ⟨⟨12,8,1,1,3⟩,4524736198481635835097,1979572086835715677854,9999999999999999999999999⟩))
(.branch 129 101
(.leaf ⟨⟨12,9,0,3,3⟩,661115222134033109965893,495836416600524832474419,999999999999999999999999999⟩)
(.leaf ⟨⟨12,10,0,0,5⟩,49445225421984529433667,12361306355496132358416,999999999999999999999999999⟩)))
(.branch 13 102
(.branch 12945 99
(.leaf ⟨⟨12,11,1,1,0⟩,19169585360842114989,13179089935578954054,9999999999999999999999999⟩)
(.leaf ⟨⟨12,12,0,3,0⟩,555199175348305000821,416399381511228750615,999999999999999999999999999⟩))
(.branch 131 101
(.leaf ⟨⟨12,13,0,0,2⟩,59654278939707317313,44740709204780487984,999999999999999999999999999⟩)
(.leaf ⟨⟨13,0,1,7,2⟩,353350466489770376095287,182196334283787850174132,99999999999999999999999⟩))))
(.branch 13666 99
(.branch 13635 99
(.branch 13634 99
(.leaf ⟨⟨13,0,2,2,4⟩,18724290723247997435373,14847777409450560466330,999999999999999999999⟩)
(.leaf ⟨⟨13,0,3,2,1⟩,46354486873237137,27115564098700239,9999999999999999999⟩))
(.branch 136655 98
(.leaf ⟨⟨13,1,1,4,4⟩,12206241107291033991657,12015518589989611585537,99999999999999999999999⟩)
(.leaf ⟨⟨13,1,1,9,1⟩,31082778354612937837382253,21369410118796394763200298,9999999999999999999999999⟩)))
(.branch 136981 98
(.branch 13698 99
(.leaf ⟨⟨13,2,0,11,1⟩,36451969313548991101663869,27338976985161743326247901,999999999999999999999999999⟩)
(.leaf ⟨⟨13,2,1,1,6⟩,94779208688548955944023,1480925135758577436625,99999999999999999999999⟩))
(.branch 137 101
(.leaf ⟨⟨13,2,1,6,3⟩,16111502518696129171223037,11076657981603588805215837,9999999999999999999999999⟩)
(.leaf ⟨⟨13,3,0,8,3⟩,67504244786448561687483027,16876061196612140421870756,999999999999999999999999999⟩)))))
(.branch 138 101
(.branch 137636 98
(.branch 13732 99
(.branch 13731 99
(.leaf ⟨⟨13,3,1,3,5⟩,8342870550054073123788621,5735723503162175272604676,9999999999999999999999999⟩)
(.leaf ⟨⟨13,3,2,2,1⟩,18507746763361415133,4265457261868451143,999999999999999999999⟩))
(.branch 13763 99
(.leaf ⟨⟨13,4,0,5,5⟩,244766008811044850030466453,183574506608283637522849839,999999999999999999999999999⟩)
(.leaf ⟨⟨13,4,1,0,7⟩,123315200751214428828543,7707200046950901801783,9999999999999999999999999⟩)))
(.branch 13796 99
(.branch 13764 99
(.leaf ⟨⟨13,4,1,4,1⟩,60080747804789241789,32856658955744116603,99999999999999999999999⟩)
(.leaf ⟨⟨13,5,0,2,7⟩,126664303924810347484172517,94998227943607760613129387,999999999999999999999999999⟩))
(.branch 137964 98
(.leaf ⟨⟨13,5,1,1,3⟩,94419820158417179559,25080264729579563320,99999999999999999999999⟩)
(.leaf ⟨⟨13,5,1,6,0⟩,15794646151447225767789,10858819229119967715354,9999999999999999999999999⟩))))
(.branch 13862 99
(.branch 13830 99
(.branch 13829 99
(.leaf ⟨⟨13,6,0,8,0⟩,461261265222838652095797,345945948917128989071847,999999999999999999999999999⟩)
(.leaf ⟨⟨13,6,1,3,2⟩,1655828625598903770777,724425023699520399714,9999999999999999999999999⟩))
(.branch 138611 98
(.leaf ⟨⟨13,7,0,5,2⟩,241935322106967458775813,181451491580225594081859,999999999999999999999999999⟩)
(.leaf ⟨⟨13,7,1,0,4⟩,4331881269306691631181,2978168372648350496436,9999999999999999999999999⟩)))
(.branch 139 101
(.branch 13894 99
(.leaf ⟨⟨13,8,0,2,4⟩,18094495692453110070147,4523623923113277517536,999999999999999999999999999⟩)
(.leaf ⟨⟨13,8,1,1,0⟩,11527926390544977,7024830144238345,99999999999999999999999⟩))
(.branch 13961 99
(.leaf ⟨⟨13,10,1,0,1⟩,3763072221293899773,2587112152139556093,9999999999999999999999999⟩)
(.leaf ⟨⟨13,11,0,2,1⟩,21830502017106732033,16372876512830049024,999999999999999999999999999⟩))))))))
(.branch 16943 99
(.branch 15763 99
(.branch 148122 98
(.branch 14716 99
(.branch 147 101
(.branch 14681 99
(.leaf ⟨⟨14,0,0,13,0⟩,13339609559797458868327229,10004707169848094151245421,999999999999999999999999999⟩)
(.branch 146812 98
(.leaf ⟨⟨14,0,1,3,5⟩,34684481033562878101143,541945016149419970330,99999999999999999999999⟩)
(.leaf ⟨⟨14,0,1,8,2⟩,5896009380793995753712317,4053506449295872080677217,9999999999999999999999999⟩)))
(.branch 14714 99
(.branch 147132 98
(.leaf ⟨⟨14,1,0,10,2⟩,24703199471462124159677907,6175799867865531039919476,999999999999999999999999999⟩)
(.leaf ⟨⟨14,1,1,0,7⟩,17937959958979661949831,13733750593593803680339,99999999999999999999999⟩))
(.branch 14715 99
(.leaf ⟨⟨14,1,1,5,4⟩,3053076084541964574030861,2098989808122600644646216,9999999999999999999999999⟩)
(.leaf ⟨⟨14,1,2,4,0⟩,6772915710841450653,6640632200864078569,999999999999999999999⟩))))
(.branch 14748 99
(.branch 147467 98
(.branch 14746 99
(.leaf ⟨⟨14,2,0,7,4⟩,89572197402121427362162773,67179148051591070521622079,999999999999999999999999999⟩)
(.leaf ⟨⟨14,2,1,2,6⟩,45127236245033660054463,2820452265314603753403,9999999999999999999999999⟩))
(.branch 14747 99
(.leaf ⟨⟨14,2,1,6,0⟩,21986568431534669949,12023904610995522628,99999999999999999999999⟩)
(.leaf ⟨⟨14,2,2,1,2⟩,506550647866888107,405636260987156491,999999999999999999999⟩)))
(.branch 148 101
(.branch 14779 99
(.leaf ⟨⟨14,3,0,4,6⟩,46352841597846310670552997,34764631198384733002914747,999999999999999999999999999⟩)
(.leaf ⟨⟨14,3,1,3,2⟩,34552962688669356519,9178130714177797825,99999999999999999999999⟩))
(.branch 14812 99
(.leaf ⟨⟨14,4,0,1,8⟩,23965445463867658248036021,17974084097900743686027015,999999999999999999999999999⟩)
(.leaf ⟨⟨14,4,1,0,4⟩,18068799861494301591,282324997835848462,99999999999999999999999⟩)))))
(.branch 15 102
(.branch 149 101
(.branch 148442 98
(.branch 14813 99
(.leaf ⟨⟨14,4,1,5,1⟩,605951002905497325657,265103563771155079974,9999999999999999999999999⟩)
(.leaf ⟨⟨14,5,0,7,1⟩,88536306718309536430533,66402230038732152322899,999999999999999999999999999⟩))
(.branch 14845 99
(.leaf ⟨⟨14,5,1,2,3⟩,1585253304009353239821,1089861646506430352376,9999999999999999999999999⟩)
(.leaf ⟨⟨14,6,0,4,3⟩,6621686352321279877827,1655421588080319969456,999999999999999999999999999⟩)))
(.branch 14911 99
(.branch 14910 99
(.leaf ⟨⟨14,7,0,1,5⟩,4845071504568831292449,3633803628426623469336,999999999999999999999999999⟩)
(.leaf ⟨⟨14,7,1,0,1⟩,15818031049691367,4201664497574269,99999999999999999999999⟩))
(.branch 14944 99
(.leaf ⟨⟨14,8,1,2,0⟩,1377097455163336893,946754500424794113,9999999999999999999999999⟩)
(.leaf ⟨⟨14,9,0,4,0⟩,7988879034152303553,5991659275614227664,999999999999999999999999999⟩))))
(.branch 15730 99
(.branch 15729 99
(.branch 151 101
(.leaf ⟨⟨14,10,0,1,2⟩,21366672508216569429,16025004381162427071,999999999999999999999999999⟩)
(.leaf ⟨⟨15,0,0,9,3⟩,32778973626351706614319893,24584230219763779960739919,999999999999999999999999999⟩))
(.branch 157291 98
(.leaf ⟨⟨15,0,0,12,0⟩,6355324188587529664924373,4766493141440647248693279,999999999999999999999999999⟩)
(.leaf ⟨⟨15,0,1,4,5⟩,16514326203981987165183,1032145387748874197823,9999999999999999999999999⟩)))
(.branch 15762 99
(.branch 15731 99
(.leaf ⟨⟨15,0,2,3,1⟩,185372367859838187,9413440555382407,999999999999999999999⟩)
(.leaf ⟨⟨15,1,0,6,5⟩,16962836865787073909464677,12722127649340305432098507,999999999999999999999999999⟩))
(.branch 157625 98
(.leaf ⟨⟨15,1,1,1,7⟩,298752714839570663412909,205392491452204831096374,9999999999999999999999999⟩)
(.leaf ⟨⟨15,1,1,5,1⟩,12644667492073635879,3358739802582059530,99999999999999999999999⟩))))))
(.branch 16 102
(.branch 15829 99
(.branch 157953 98
(.branch 15765 99
(.branch 15764 99
(.leaf ⟨⟨15,1,2,0,3⟩,135636502465463769,3708810614290024,999999999999999999999⟩)
(.leaf ⟨⟨15,1,3,0,0⟩,7536490772517,3731446114908,9999999999999999999⟩))
(.branch 15795 99
(.leaf ⟨⟨15,2,0,3,7⟩,8770162255562604397734261,6577621691671953298300695,999999999999999999999999999⟩)
(.leaf ⟨⟨15,2,1,2,3⟩,6612282954953180631,103316921171143447,99999999999999999999999⟩)))
(.branch 15827 99
(.branch 158 101
(.leaf ⟨⟨15,2,1,7,0⟩,221747958844093747737,97014731994291014634,9999999999999999999999999⟩)
(.leaf ⟨⟨15,3,0,0,9⟩,906098648998053846609729,679573986748540384957296,999999999999999999999999999⟩))
(.branch 15828 99
(.leaf ⟨⟨15,3,0,9,0⟩,32399889106944245842053,24299916830208184381539,999999999999999999999999999⟩)
(.leaf ⟨⟨15,3,1,4,2⟩,580123941918374810061,398835210068882681916,9999999999999999999999999⟩))))
(.branch 15893 99
(.branch 15861 99
(.branch 15860 99
(.leaf ⟨⟨15,4,0,6,2⟩,2423208189593566984707,605802047398391746176,999999999999999999999999999⟩)
(.leaf ⟨⟨15,4,1,1,4⟩,303033244801621628637,208335355801114869687,9999999999999999999999999⟩))
(.branch 15862 99
(.leaf ⟨⟨15,4,2,0,0⟩,598154377207149,175240540197406,999999999999999999999⟩)
(.leaf ⟨⟨15,5,0,3,4⟩,1773055430951038551009,1329791573213278913256,999999999999999999999999999⟩)))
(.branch 15926 99
(.branch 159 101
(.leaf ⟨⟨15,5,1,2,0⟩,5788613405015847,1537600435707334,99999999999999999999999⟩)
(.leaf ⟨⟨15,6,0,0,6⟩,4626066754488809908341,3469550065866607431255,999999999999999999999999999⟩))
(.branch 15960 99
(.leaf ⟨⟨15,7,1,1,1⟩,269210986885079757,185082553483492332,9999999999999999999999999⟩)
(.leaf ⟨⟨15,8,0,3,1⟩,7819140480449319189,5864355360336989391,999999999999999999999999999⟩)))))
(.branch 168111 98
(.branch 16778 99
(.branch 162 101
(.branch 161 101
(.leaf ⟨⟨15,9,0,0,3⟩,595231262885630259,148807815721407564,999999999999999999999999999⟩)
(.leaf ⟨⟨15,12,0,0,0⟩,2726292315651093,2044719236738319,999999999999999999999999999⟩))
(.branch 167774 98
(.leaf ⟨⟨16,0,0,5,6⟩,3209443617681117689218101,2407082713260838266913575,999999999999999999999999999⟩)
(.leaf ⟨⟨16,0,0,11,0⟩,120504594538376274658229,90378445903782205993671,999999999999999999999999999⟩)))
(.branch 168 101
(.branch 167783 98
(.leaf ⟨⟨16,0,1,0,8⟩,56461549243578050343933,38817315104959909611453,9999999999999999999999999⟩)
(.leaf ⟨⟨16,0,1,4,2⟩,2419767013388597271,37808859584196832,99999999999999999999999⟩))
(.branch 16811 99
(.leaf ⟨⟨16,1,0,2,8⟩,331587083713508197791489,248690312785131148343616,999999999999999999999999999⟩)
(.leaf ⟨⟨16,1,1,1,4⟩,140369456637812367,125016547318051639,99999999999999999999999⟩))))
(.branch 16876 99
(.branch 168431 98
(.branch 16812 99
(.leaf ⟨⟨16,1,1,6,1⟩,212296537806129845901,145953869741714269056,9999999999999999999999999⟩)
(.leaf ⟨⟨16,2,0,8,1⟩,886773794118907838787,221693448529726959696,999999999999999999999999999⟩))
(.branch 16844 99
(.leaf ⟨⟨16,2,1,3,3⟩,110895110618608981917,76240388550293675067,9999999999999999999999999⟩)
(.leaf ⟨⟨16,3,0,5,3⟩,648850188951904215969,486637641713928161976,999999999999999999999999999⟩)))
(.branch 16909 99
(.branch 169 101
(.leaf ⟨⟨16,3,1,0,5⟩,1180373860298622717,811507028955303117,9999999999999999999999999⟩)
(.leaf ⟨⟨16,4,0,2,5⟩,1692910574230701507381,1269682930673026130535,999999999999999999999999999⟩))
(.branch 16910 99
(.leaf ⟨⟨16,4,1,1,1⟩,8371769346801,915662272306,99999999999999999999999⟩)
(.leaf ⟨⟨16,5,1,3,0⟩,98517844766205837,67731018276766512,9999999999999999999999999⟩)))))))
(.branch 192 101
(.branch 17958 99
(.branch 17827 99
(.branch 171 101
(.branch 16974 99
(.leaf ⟨⟨16,6,0,5,0⟩,2861416901929403349,2146062676447052511,999999999999999999999999999⟩)
(.branch 17 102
(.leaf ⟨⟨16,6,1,0,2⟩,52436150172598941,36049853243661771,9999999999999999999999999⟩)
(.leaf ⟨⟨16,7,0,2,2⟩,217825066634415219,54456266658603804,999999999999999999999999999⟩)))
(.branch 178262 98
(.branch 17826 99
(.leaf ⟨⟨17,0,0,1,9⟩,313167803613494458993749,234875852710120844245311,999999999999999999999999999⟩)
(.leaf ⟨⟨17,0,0,10,0⟩,324515147032388008067,81128786758097002016,999999999999999999999999999⟩))
(.branch 178269 98
(.leaf ⟨⟨17,0,1,0,5⟩,48201401702602827,27866435359317259,99999999999999999999999⟩)
(.leaf ⟨⟨17,0,1,5,2⟩,40582100380320098397,27900194011470067647,9999999999999999999999999⟩))))
(.branch 17892 99
(.branch 17860 99
(.branch 17859 99
(.leaf ⟨⟨17,1,0,7,2⟩,237446929381728703329,178085197036296527496,999999999999999999999999999⟩)
(.leaf ⟨⟨17,1,1,2,4⟩,431958182986891197,296971250803487697,9999999999999999999999999⟩))
(.branch 17861 99
(.leaf ⟨⟨17,1,2,1,0⟩,6097955450139,4502006172172,999999999999999999999⟩)
(.leaf ⟨⟨17,2,0,4,4⟩,619521153593646444021,464640865195234833015,999999999999999999999999999⟩)))
(.branch 17925 99
(.branch 179 101
(.leaf ⟨⟨17,2,1,3,0⟩,3063651608241,335086894651,99999999999999999999999⟩)
(.leaf ⟨⟨17,3,0,1,6⟩,322807029127991718597,242105271845993788947,999999999999999999999999999⟩))
(.branch 17926 99
(.leaf ⟨⟨17,3,1,0,2⟩,219887084680263,168351049208326,99999999999999999999999⟩)
(.leaf ⟨⟨17,4,1,2,1⟩,19189025539461981,13192455058380111,9999999999999999999999999⟩)))))
(.branch 18908 99
(.branch 188746 98
(.branch 181 101
(.branch 18 102
(.leaf ⟨⟨17,5,0,4,1⟩,79713151194822579,19928287798705644,999999999999999999999999999⟩)
(.leaf ⟨⟨17,6,0,1,3⟩,296335519568714997,222251639676536247,999999999999999999999999999⟩))
(.branch 182 101
(.leaf ⟨⟨17,9,0,1,0⟩,205573447293669,154180085470251,999999999999999999999999999⟩)
(.leaf ⟨⟨18,0,0,6,3⟩,226713959728447662261,170035469796335746695,999999999999999999999999999⟩)))
(.branch 18876 99
(.branch 18875 99
(.leaf ⟨⟨18,0,0,9,0⟩,42529277936627196533,31896958452470397399,999999999999999999999999999⟩)
(.leaf ⟨⟨18,0,1,1,5⟩,4034096123373651069,2773441084819385109,9999999999999999999999999⟩))
(.branch 189 101
(.leaf ⟨⟨18,0,2,0,1⟩,8295834930957,7615317221776,999999999999999999999⟩)
(.leaf ⟨⟨18,1,0,3,5⟩,118131333171209894277,88598499878407420707,999999999999999999999999999⟩))))
(.branch 18973 99
(.branch 18940 99
(.branch 18909 99
(.leaf ⟨⟨18,1,1,2,1⟩,80467747342983,61608119059471,99999999999999999999999⟩)
(.leaf ⟨⟨18,2,0,0,7⟩,61470238724782121493,46102679043586591119,999999999999999999999999999⟩))
(.branch 18942 99
(.leaf ⟨⟨18,2,1,4,0⟩,7022229891822621,4827783050628051,9999999999999999999999999⟩)
(.leaf ⟨⟨18,3,0,6,0⟩,29171052586308339,7292763146577084,999999999999999999999999999⟩)))
(.branch 19006 99
(.branch 19 102
(.leaf ⟨⟨18,3,1,1,2⟩,745087471865289,325975768941063,9999999999999999999999999⟩)
(.leaf ⟨⟨18,4,0,3,2⟩,108444075976906677,81333056982680007,999999999999999999999999999⟩))
(.branch 191 101
(.leaf ⟨⟨18,5,0,0,4⟩,57418207196123781,43063655397092835,999999999999999999999999999⟩)
(.leaf ⟨⟨18,8,0,0,1⟩,170852435649,128139326736,999999999999999999999999999⟩))))))
(.branch 220202 98
(.branch 201 101
(.branch 19957 99
(.branch 19924 99
(.branch 199231 98
(.leaf ⟨⟨19,0,0,2,6⟩,22495053067855795413,16871289800891846559,999999999999999999999999999⟩)
(.leaf ⟨⟨19,0,0,8,0⟩,157956118997313553,118467089247985164,999999999999999999999999999⟩))
(.branch 19925 99
(.leaf ⟨⟨19,0,1,1,2⟩,15606631745271,8047169493655,99999999999999999999999⟩)
(.leaf ⟨⟨19,1,1,3,1⟩,272664993133449,119290934495883,9999999999999999999999999⟩)))
(.branch 2 103
(.branch 19989 99
(.leaf ⟨⟨19,2,0,5,1⟩,39685143487357557,29763857615518167,999999999999999999999999999⟩)
(.leaf ⟨⟨19,2,1,0,3⟩,103024018696347,83707015190781,9999999999999999999999999⟩))
(.branch 20022 99
(.leaf ⟨⟨19,3,0,2,3⟩,21012210863876421,15759158147907315,999999999999999999999999999⟩)
(.leaf ⟨⟨19,5,1,0,0⟩,533650200237,366884512662,9999999999999999999999999⟩))))
(.branch 21005 99
(.branch 20972 99
(.branch 202 101
(.leaf ⟨⟨19,6,0,2,0⟩,62523502209,46892626656,999999999999999999999999999⟩)
(.leaf ⟨⟨20,0,0,7,0⟩,14522790658915637,10892092994186727,999999999999999999999999999⟩))
(.branch 21 102
(.leaf ⟨⟨20,0,1,2,2⟩,37701671832027,30632608363521,9999999999999999999999999⟩)
(.leaf ⟨⟨20,1,0,4,2⟩,7689425130950661,5767068848212995,999999999999999999999999999⟩)))
(.branch 211 101
(.branch 21038 99
(.leaf ⟨⟨20,2,0,1,4⟩,812061626639697,609046219979772,999999999999999999999999999⟩)
(.leaf ⟨⟨20,2,1,0,0⟩,755177661,412987783,99999999999999999999999⟩))
(.branch 22 102
(.leaf ⟨⟨20,5,0,1,1⟩,3089171405061,2316878553795,999999999999999999999999999⟩)
(.leaf ⟨⟨21,0,0,3,3⟩,297174205999377,222880654499532,999999999999999999999999999⟩)))))
(.branch 24 102
(.branch 22119 99
(.branch 22053 99
(.branch 22021 99
(.leaf ⟨⟨21,0,0,6,0⟩,263828775338261,197871581503695,999999999999999999999999999⟩)
(.leaf ⟨⟨21,1,0,0,5⟩,782675007708069,587006255781051,999999999999999999999999999⟩))
(.branch 221 101
(.leaf ⟨⟨21,2,1,1,0⟩,39272131773,26999590593,9999999999999999999999999⟩)
(.leaf ⟨⟨21,3,0,3,0⟩,1130483240901,847862430675,999999999999999999999999999⟩)))
(.branch 231 101
(.branch 23 102
(.leaf ⟨⟨21,4,0,0,2⟩,618021773397,463516330047,999999999999999999999999999⟩)
(.leaf ⟨⟨22,0,0,5,0⟩,4719878935541,3539909201655,999999999999999999999999999⟩))
(.branch 23103 99
(.leaf ⟨⟨22,1,1,0,1⟩,1119746187,909793776,9999999999999999999999999⟩)
(.leaf ⟨⟨22,2,0,2,1⟩,226165261077,169623945807,999999999999999999999999999⟩))))
(.branch 252 101
(.branch 25 102
(.branch 24118 99
(.leaf ⟨⟨23,0,0,4,0⟩,82765247957,62073935967,999999999999999999999999999⟩)
(.leaf ⟨⟨23,1,0,1,2⟩,44943197733,33707398299,999999999999999999999999999⟩))
(.branch 251659 98
(.leaf ⟨⟨24,0,0,0,3⟩,8879847669,6659885751,999999999999999999999999999⟩)
(.leaf ⟨⟨24,0,0,3,0⟩,5764801,4323600,999999999999999999999999999⟩)))
(.branch 27 102
(.branch 26 102
(.leaf ⟨⟨24,2,0,0,0⟩,35721,13395,99999999999999999999999999⟩)
(.leaf ⟨⟨25,0,0,2,0⟩,23176853,17382639,999999999999999999999999999⟩))
(.branch 28 102
(.leaf ⟨⟨26,0,0,1,0⟩,357749,268311,999999999999999999999999999⟩)
(.leaf ⟨⟨27,0,0,0,0⟩,4949,3711,999999999999999999999999999⟩)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
abbrev checked_table_length_29 : testLength (tableTest table29) 29 = true := by
  unfold testLength everyProfile
  apply (everyUpto_iff _).2
  intro a ha
  interval_cases a <;> decide +kernel

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_6_0 : splitLow (bitClearProfile) ⟨22,0,0,5,0⟩ 4719878935541 3539909201655 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨22,0,0,5,0⟩ : DigitCounts).directMoves = [(1,⟨21,0,0,5,0⟩),(7,⟨22,0,0,4,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_0_1_5_0 : splitLow (bitClearProfile) ⟨23,0,0,4,0⟩ 82765247957 62073935967 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨23,0,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨22,0,0,4,0⟩),(7,⟨23,0,0,3,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_1_3 : splitLow (packedClearWith 19683 11151) ⟨15,9,0,0,3⟩ 595231262885630259 148807815721407564 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨15,9,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨14,9,0,0,3⟩),(3,⟨15,8,0,0,3⟩),(9,⟨15,9,0,0,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_2_1_3 : splitLow (packedClearWith 19683 20629) ⟨16,6,1,0,2⟩ 52436150172598941 36049853243661771 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,6,1,0,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,1,0,2⟩),(3,⟨16,5,1,0,2⟩),(5,⟨16,6,0,0,2⟩),(9,⟨16,6,1,0,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_4_1 : splitLow (packedClearWith 19683 16807) ⟨15,8,0,3,1⟩ 7819140480449319189 5864355360336989391 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨15,8,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨14,8,0,3,1⟩),(3,⟨15,7,0,3,1⟩),(7,⟨15,8,0,2,1⟩),(9,⟨15,8,0,3,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_1_4 : splitLow (packedClearWith 19683 9681) ⟨18,5,0,0,4⟩ 57418207196123781 43063655397092835 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,5,0,0,4⟩ : DigitCounts).directMoves = [(1,⟨17,5,0,0,4⟩),(3,⟨18,4,0,0,4⟩),(9,⟨18,5,0,0,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_7_0 : splitLow (packedClearWith 81 16807) ⟨18,3,0,6,0⟩ 29171052586308339 7292763146577084 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,3,0,6,0⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,6,0⟩),(3,⟨18,2,0,6,0⟩),(7,⟨18,3,0,5,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_9_1_2_0 : splitLow (packedClearWith 19683 10829) ⟨17,9,0,1,0⟩ 205573447293669 154180085470251 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,9,0,1,0⟩ : DigitCounts).directMoves = [(1,⟨16,9,0,1,0⟩),(3,⟨17,8,0,1,0⟩),(7,⟨17,9,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_2_3 : splitLow (splitLow (packedClearWith 19683 21413)) ⟨17,6,0,1,3⟩ 296335519568714997 222251639676536247 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,6,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,3⟩),(3,⟨17,5,0,1,3⟩),(7,⟨17,6,0,0,3⟩),(9,⟨17,6,0,1,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,6,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,3⟩),(3,⟨16,5,0,1,3⟩),(7,⟨16,6,0,0,3⟩),(9,⟨16,6,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,1,3⟩),(3,⟨17,4,0,1,3⟩),(7,⟨17,5,0,0,3⟩),(9,⟨17,5,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,6,0,0,3⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,0,3⟩),(3,⟨17,5,0,0,3⟩),(9,⟨17,6,0,0,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨16,6,0,1,2⟩),(3,⟨17,5,0,1,2⟩),(7,⟨17,6,0,0,2⟩),(9,⟨17,6,0,1,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_2_3_2 : splitLow (packedClearWith 19683 16807) ⟨17,4,1,2,1⟩ 19189025539461981 13192455058380111 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,4,1,2,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,1,2,1⟩),(3,⟨17,3,1,2,1⟩),(5,⟨17,4,0,2,1⟩),(7,⟨17,4,1,1,1⟩),(9,⟨17,4,1,2,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_6_1 : splitLow (packedClearWith 729 16807) ⟨19,2,0,5,1⟩ 39685143487357557 29763857615518167 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,2,0,5,1⟩ : DigitCounts).directMoves = [(1,⟨18,2,0,5,1⟩),(3,⟨19,1,0,5,1⟩),(7,⟨19,2,0,4,1⟩),(9,⟨19,2,0,5,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_1_1_5_2 : splitLow (packedClearWith 6561 16807) ⟨20,1,0,4,2⟩ 7689425130950661 5767068848212995 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,1,0,4,2⟩ : DigitCounts).directMoves = [(1,⟨19,1,0,4,2⟩),(3,⟨20,0,0,4,2⟩),(7,⟨20,1,0,3,2⟩),(9,⟨20,1,0,4,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_7_1_3_2 : splitLow (splitLow (splitLow (packedClearWith 19683 16807))) ⟨16,7,0,2,2⟩ 217825066634415219 54456266658603804 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,2⟩),(3,⟨16,6,0,2,2⟩),(7,⟨16,7,0,1,2⟩),(9,⟨16,7,0,2,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨15,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,2⟩),(3,⟨15,6,0,2,2⟩),(7,⟨15,7,0,1,2⟩),(9,⟨15,7,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨14,7,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨13,7,0,2,2⟩),(3,⟨14,6,0,2,2⟩),(7,⟨14,7,0,1,2⟩),(9,⟨14,7,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,6,0,2,2⟩),(3,⟨15,5,0,2,2⟩),(7,⟨15,6,0,1,2⟩),(9,⟨15,6,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,1,2⟩),(3,⟨15,6,0,1,2⟩),(7,⟨15,7,0,0,2⟩),(9,⟨15,7,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,1⟩),(3,⟨15,6,0,2,1⟩),(7,⟨15,7,0,1,1⟩),(9,⟨15,7,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,2⟩),(3,⟨16,5,0,2,2⟩),(7,⟨16,6,0,1,2⟩),(9,⟨16,6,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,6,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨14,6,0,2,2⟩),(3,⟨15,5,0,2,2⟩),(7,⟨15,6,0,1,2⟩),(9,⟨15,6,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,2,2⟩),(3,⟨16,4,0,2,2⟩),(7,⟨16,5,0,1,2⟩),(9,⟨16,5,0,2,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,2⟩),(3,⟨16,5,0,1,2⟩),(7,⟨16,6,0,0,2⟩),(9,⟨16,6,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,1⟩),(3,⟨16,5,0,2,1⟩),(7,⟨16,6,0,1,1⟩),(9,⟨16,6,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,2⟩),(3,⟨16,6,0,1,2⟩),(7,⟨16,7,0,0,2⟩),(9,⟨16,7,0,1,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,1,2⟩),(3,⟨15,6,0,1,2⟩),(7,⟨15,7,0,0,2⟩),(9,⟨15,7,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,1,2⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,1,2⟩),(3,⟨16,5,0,1,2⟩),(7,⟨16,6,0,0,2⟩),(9,⟨16,6,0,1,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,0,2⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,0,2⟩),(3,⟨16,6,0,0,2⟩),(9,⟨16,7,0,0,1⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,1⟩),(3,⟨16,6,0,1,1⟩),(7,⟨16,7,0,0,1⟩),(9,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,1⟩),(3,⟨16,6,0,2,1⟩),(7,⟨16,7,0,1,1⟩),(9,⟨16,7,0,2,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,7,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨14,7,0,2,1⟩),(3,⟨15,6,0,2,1⟩),(7,⟨15,7,0,1,1⟩),(9,⟨15,7,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,6,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨15,6,0,2,1⟩),(3,⟨16,5,0,2,1⟩),(7,⟨16,6,0,1,1⟩),(9,⟨16,6,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,1,1⟩),(3,⟨16,6,0,1,1⟩),(7,⟨16,7,0,0,1⟩),(9,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,7,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨15,7,0,2,0⟩),(3,⟨16,6,0,2,0⟩),(7,⟨16,7,0,1,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_2_2_3 : splitLow (packedClearWith 19683 13083) ⟨18,3,1,1,2⟩ 745087471865289 325975768941063 9999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,3,1,1,2⟩ : DigitCounts).directMoves = [(1,⟨17,3,1,1,2⟩),(3,⟨18,2,1,1,2⟩),(5,⟨18,3,0,1,2⟩),(7,⟨18,3,1,0,2⟩),(9,⟨18,3,1,1,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_5_1 : splitLow (splitLow (splitLow (packedClearWith 19683 16807))) ⟨17,5,0,4,1⟩ 79713151194822579 19928287798705644 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨17,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,4,1⟩),(3,⟨17,4,0,4,1⟩),(7,⟨17,5,0,3,1⟩),(9,⟨17,5,0,4,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨16,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,1⟩),(3,⟨16,4,0,4,1⟩),(7,⟨16,5,0,3,1⟩),(9,⟨16,5,0,4,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨15,5,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨14,5,0,4,1⟩),(3,⟨15,4,0,4,1⟩),(7,⟨15,5,0,3,1⟩),(9,⟨15,5,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,0,4,1⟩),(3,⟨16,3,0,4,1⟩),(7,⟨16,4,0,3,1⟩),(9,⟨16,4,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,3,1⟩),(3,⟨16,4,0,3,1⟩),(7,⟨16,5,0,2,1⟩),(9,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,0⟩),(3,⟨16,4,0,4,0⟩),(7,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,1⟩),(3,⟨17,3,0,4,1⟩),(7,⟨17,4,0,3,1⟩),(9,⟨17,4,0,4,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,4,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,0,4,1⟩),(3,⟨16,3,0,4,1⟩),(7,⟨16,4,0,3,1⟩),(9,⟨16,4,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,3,0,4,1⟩ : DigitCounts).directMoves = [(1,⟨16,3,0,4,1⟩),(3,⟨17,2,0,4,1⟩),(7,⟨17,3,0,3,1⟩),(9,⟨17,3,0,4,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,1⟩),(3,⟨17,3,0,3,1⟩),(7,⟨17,4,0,2,1⟩),(9,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,0⟩),(3,⟨17,3,0,4,0⟩),(7,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,1⟩),(3,⟨17,4,0,3,1⟩),(7,⟨17,5,0,2,1⟩),(9,⟨17,5,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,3,1⟩),(3,⟨16,4,0,3,1⟩),(7,⟨16,5,0,2,1⟩),(9,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,1⟩),(3,⟨17,3,0,3,1⟩),(7,⟨17,4,0,2,1⟩),(9,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,2,1⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,2,1⟩),(3,⟨17,4,0,2,1⟩),(7,⟨17,5,0,1,1⟩),(9,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,0⟩),(3,⟨17,4,0,3,0⟩),(7,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,4,0⟩),(3,⟨17,4,0,4,0⟩),(7,⟨17,5,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    refine ⟨?_ ,?_ ,?_ ⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨16,5,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨15,5,0,4,0⟩),(3,⟨16,4,0,4,0⟩),(7,⟨16,5,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,4,0,4,0⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,4,0⟩),(3,⟨17,3,0,4,0⟩),(7,⟨17,4,0,3,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
    · apply splitLow_step _ (by decide +kernel)
      rw [show (⟨17,5,0,3,0⟩ : DigitCounts).directMoves = [(1,⟨16,5,0,3,0⟩),(3,⟨17,4,0,3,0⟩),(7,⟨17,5,0,2,0⟩)] by decide +kernel]
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_3_2_2 : splitLow (packedClearWith 19683 21609) ⟨16,4,1,1,1⟩ 8371769346801 915662272306 99999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨16,4,1,1,1⟩ : DigitCounts).directMoves = [(1,⟨15,4,1,1,1⟩),(3,⟨16,3,1,1,1⟩),(5,⟨16,4,0,1,1⟩),(7,⟨16,4,1,0,1⟩),(9,⟨16,4,1,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_4_1_4_2 : splitLow (splitLow (packedClearWith 19683 16807)) ⟨18,4,0,3,2⟩ 108444075976906677 81333056982680007 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,4,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,2⟩),(3,⟨18,3,0,3,2⟩),(7,⟨18,4,0,2,2⟩),(9,⟨18,4,0,3,1⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨17,4,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨16,4,0,3,2⟩),(3,⟨17,3,0,3,2⟩),(7,⟨17,4,0,2,2⟩),(9,⟨17,4,0,3,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,3,0,3,2⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,3,2⟩),(3,⟨18,2,0,3,2⟩),(7,⟨18,3,0,2,2⟩),(9,⟨18,3,0,3,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,4,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,2,2⟩),(3,⟨18,3,0,2,2⟩),(7,⟨18,4,0,1,2⟩),(9,⟨18,4,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,4,0,3,1⟩ : DigitCounts).directMoves = [(1,⟨17,4,0,3,1⟩),(3,⟨18,3,0,3,1⟩),(7,⟨18,4,0,2,1⟩),(9,⟨18,4,0,3,0⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_3_1_3_3 : splitLow (splitLow (packedClearWith 19683 16807)) ⟨19,3,0,2,3⟩ 21012210863876421 15759158147907315 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,3,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,2,3⟩),(3,⟨19,2,0,2,3⟩),(7,⟨19,3,0,1,3⟩),(9,⟨19,3,0,2,2⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨18,3,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨17,3,0,2,3⟩),(3,⟨18,2,0,2,3⟩),(7,⟨18,3,0,1,3⟩),(9,⟨18,3,0,2,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,2,0,2,3⟩ : DigitCounts).directMoves = [(1,⟨18,2,0,2,3⟩),(3,⟨19,1,0,2,3⟩),(7,⟨19,2,0,1,3⟩),(9,⟨19,2,0,2,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,3,0,1,3⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,1,3⟩),(3,⟨19,2,0,1,3⟩),(7,⟨19,3,0,0,3⟩),(9,⟨19,3,0,1,2⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · apply splitLow_step _ (by decide +kernel)
    rw [show (⟨19,3,0,2,2⟩ : DigitCounts).directMoves = [(1,⟨18,3,0,2,2⟩),(3,⟨19,2,0,2,2⟩),(7,⟨19,3,0,1,2⟩),(9,⟨19,3,0,2,1⟩)] by decide +kernel]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_2_1_2_4 : splitLow (packedClearWith 19683 14259) ⟨20,2,0,1,4⟩ 812061626639697 609046219979772 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,2,0,1,4⟩ : DigitCounts).directMoves = [(1,⟨19,2,0,1,4⟩),(3,⟨20,1,0,1,4⟩),(7,⟨20,2,0,0,4⟩),(9,⟨20,2,0,1,3⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_8_1_1_1 : splitLow (packedClearWith 19683 15309) ⟨18,8,0,0,1⟩ 170852435649 128139326736 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨18,8,0,0,1⟩ : DigitCounts).directMoves = [(1,⟨17,8,0,0,1⟩),(3,⟨18,7,0,0,1⟩),(9,⟨18,8,0,0,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_5_1_2_1 : splitLow (packedClearWith 19683 13181) ⟨20,5,0,1,1⟩ 3089171405061 2316878553795 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨20,5,0,1,1⟩ : DigitCounts).directMoves = [(1,⟨19,5,0,1,1⟩),(3,⟨20,4,0,1,1⟩),(7,⟨20,5,0,0,1⟩),(9,⟨20,5,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
abbrev family_29_6_1_3_0 : splitLow (packedClearWith 19683 16807) ⟨19,6,0,2,0⟩ 62523502209 46892626656 999999999999999999999999999 = true := by
  apply splitLow_step _ (by decide +kernel)
  rw [show (⟨19,6,0,2,0⟩ : DigitCounts).directMoves = [(1,⟨18,6,0,2,0⟩),(3,⟨19,5,0,2,0⟩),(7,⟨19,6,0,1,0⟩)] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Insolite98034

namespace Insolite98034

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
abbrev valid_table_29 : table29.valid :=
  ⟨⟨⟨⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,
  C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,
  ⟨B,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,B⟩⟩,
  ⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨B,
  B⟩,⟨B,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨B,B⟩,⟨B,
  B⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨C,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩,⟨⟨⟨C,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩,⟨⟨⟨⟨C,C⟩,⟨C,B⟩⟩,⟨⟨B,B⟩,⟨B,
  B⟩⟩⟩,⟨⟨⟨B,C⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,C⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,C⟩,⟨C,B⟩⟩,⟨⟨C,C⟩,⟨C,B⟩⟩⟩,⟨⟨⟨B,B⟩,⟨B,B⟩⟩,⟨⟨B,C⟩,
  ⟨(V (ps 19683 19453)),(V (S (ps 19683 16807)) family_29_8_1_4_1)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(V (S (ps 19683 11151)) family_29_9_1_1_3),B⟩,⟨C,C⟩⟩,⟨⟨C,C⟩,⟨C,B⟩⟩⟩,⟨⟨⟨B,B⟩,⟨B,B⟩⟩,⟨⟨B,B⟩,
  ⟨(V (S (ps 19683 21609)) family_29_6_3_2_2),(V (ps 19683 16807))⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,
  ⟨(V (S (ps 19683 20629)) family_29_7_2_1_3),(V (S (S (S (ps 19683 16807)))) family_29_7_1_3_2)⟩⟩,
  ⟨⟨C,C⟩,⟨C,B⟩⟩⟩,⟨⟨⟨B,(V (ps 19683 16807))⟩,⟨B,B⟩⟩,⟨⟨(V (ps 19683 16807)),B⟩,⟨(V (ps 19683 21021)),
  (V (S (ps 19683 16807)) family_29_5_2_3_2)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(V (S (S (S (ps 19683 16807)))) family_29_5_1_5_1),
  (V (S (S (ps 19683 21413))) family_29_6_1_2_3)⟩,⟨(V (S (ps 19683 10829)) family_29_9_1_2_0),B⟩⟩,⟨⟨C,
  B⟩,⟨B,B⟩⟩⟩,⟨⟨⟨(V (ps 19683 16807)),B⟩,⟨(V (ps 6561 16807)),
  (V (S (ps 81 16807)) family_29_3_1_7_0)⟩⟩,⟨⟨(V (S (ps 19683 13083)) family_29_4_2_2_3),
  (V (S (S (ps 19683 16807))) family_29_4_1_4_2)⟩,⟨(V (S (ps 19683 9681)) family_29_5_1_1_4),
  (V (S (ps 19683 15309)) family_29_8_1_1_1)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,B⟩,⟨B,(V (ps 19683 16807))⟩⟩,
  ⟨⟨(V (S (ps 729 16807)) family_29_2_1_6_1),(V (ps 19683 12663))⟩,
  ⟨(V (S (S (ps 19683 16807))) family_29_3_1_3_3),(V (ps 19683 15939))⟩⟩⟩,
  ⟨⟨⟨(V (S (ps 19683 16807)) family_29_6_1_3_0),B⟩,⟨(V (ps 19683 16807)),
  (V (S (ps 6561 16807)) family_29_1_1_5_2)⟩⟩,⟨⟨(V (S (ps 19683 14259)) family_29_2_1_2_4),B⟩,
  ⟨(V (S (ps 19683 13181)) family_29_5_1_2_1),(V (ps 19683 16807))⟩⟩⟩⟩,⟨⟨⟨⟨B,(V (ps 19683 10689))⟩,
  ⟨(V (ps 6561 13573)),(V (ps 81 16807))⟩⟩,⟨⟨(V (ps 19683 14357)),(V (S bs) family_29_0_1_6_0)⟩,
  ⟨(V (ps 19683 18963)),(V (ps 729 16807))⟩⟩⟩,⟨⟨⟨(V (S bs) family_29_0_1_5_0),(V (ps 6561 15533))⟩,
  ⟨B,B⟩⟩,⟨⟨B,B⟩,⟨C,C⟩⟩⟩⟩⟩⟩⟩⟩

end Insolite98034

namespace Insolite98034

def lengthTest : ℕ → PrefixTest
  | 23 => tableTest table23
  | 25 => tableTest table25
  | 27 => tableTest table27
  | 29 => tableTest table29
  | _ => clearProfile

theorem lengthTest_sound (L : ℕ) : SoundPrefixTest (lengthTest L) := by
  unfold lengthTest
  split
  · exact tableTest_sound _ valid_table_23
  · exact tableTest_sound _ valid_table_25
  · exact tableTest_sound _ valid_table_27
  · exact tableTest_sound _ valid_table_29
  · exact @clearProfile_sound

abbrev all_lengths_checked (L : ℕ) (hL : L ≤ 31) : testLength (lengthTest L) L = true := by
  interval_cases L
  · exact even_length_clear _ (by decide)
  · exact checked_length_1
  · exact even_length_clear _ (by decide)
  · exact checked_length_3
  · exact even_length_clear _ (by decide)
  · exact checked_length_5
  · exact even_length_clear _ (by decide)
  · exact checked_length_7
  · exact even_length_clear _ (by decide)
  · exact checked_length_9
  · exact even_length_clear _ (by decide)
  · exact checked_length_11
  · exact even_length_clear _ (by decide)
  · exact checked_length_13
  · exact even_length_clear _ (by decide)
  · exact checked_length_15
  · exact even_length_clear _ (by decide)
  · exact checked_length_17
  · exact even_length_clear _ (by decide)
  · exact checked_length_19
  · exact even_length_clear _ (by decide)
  · exact checked_length_21
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_23
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_25
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_27
  · exact even_length_clear _ (by decide)
  · exact checked_table_length_29
  · exact even_length_clear _ (by decide)
  · exact checked_length_31

end Insolite98034

theorem OMA.reusedTarget_oeis_a098034_R1 : type_of% @OMA.S_oeis_a098034.main :=
  Insolite98034.minimum_of_profile_checks_by_length _ Insolite98034.lengthTest_sound
    Insolite98034.witness_mem Insolite98034.all_lengths_checked

theorem OMA.solution : OMA.R_oeis_a098034_R1.H2 := by
  have T := OMA.reusedTarget_oeis_a098034_R1
  exact fun x hx => T.2 hx
