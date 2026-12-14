import OMAReductions.R_oeis_a400541_R1_H2_R1

-- Step oeis-a400541.R1.H2.R1.H2: projection of the merged root proof proofs/oeis-a400541.R1.H2.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_oeis_a400541_R1_H2.
/-!
# The Liouville–Goldbach theorem for the tail of A400541

Adapted from CaptainSude/Liouville-Goldbach, revision
da3c528c16975781e21f3b7270c61331e70da8d2.
https://github.com/CaptainSude/Liouville-Goldbach

The proof constructs an odd function on the prime field under the assumption
that a positive-sign pair is missing. Commuting dilations and descent force
multiplicativity, contradicting quadratic reciprocity.
-/

namespace LiouvilleGoldbach

/-- The local sign information used by the interval part of the argument. -/
structure IntervalSigns (p : ℕ) (f : ℕ → ℤ) : Prop where
  sign : ∀ n, 0 < n → n < 2 * p → f n = 1 ∨ f n = -1
  two : ∀ n, 0 < n → n < p → f (2 * n) = - f n
  three : ∀ n, 0 < n → 3 * n < 2 * p → f (3 * n) = - f n
  noPP : ∀ a b, 0 < a → 0 < b → a + b = 2 * p → ¬ (f a = 1 ∧ f b = 1)

namespace IntervalSigns

variable {p : ℕ} {f : ℕ → ℤ} (H : IntervalSigns p f)
include H

theorem noNN {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = p) :
    ¬ (f a = -1 ∧ f b = -1) := by
  intro h
  have h2a := H.two a ha (by omega)
  have h2b := H.two b hb (by omega)
  exact H.noPP (2 * a) (2 * b) (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩

theorem reflection {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    -f n ≤ f (p - n) := by
  have h := H.noNN hn (show 0 < p - n by omega) (show n + (p - n) = p by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - n) (by omega) (by omega) with h2 | h2 <;> omega

theorem translation {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    f (p + n) ≤ f n := by
  have hr := H.reflection hn hnp
  have h := H.noPP (p - n) (p + n) (by omega) (by omega) (by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p + n) (by omega) (by omega) with h2 | h2 <;>
    rcases H.sign (p - n) (by omega) (by omega) with h3 | h3 <;> omega

theorem four {n : ℕ} (hn : 0 < n) (hnp : 2 * n < p) : f (4 * n) = f n := by
  have h1 := H.two n hn (by omega)
  have h2 := H.two (2 * n) (by omega) hnp
  have he : 2 * (2 * n) = 4 * n := by omega
  rw [he] at h2
  omega

theorem doubleReflection {n : ℕ} (hn : 0 < n) (hnp : 2 * n < p) :
    f n ≤ f (p - 2 * n) := by
  have hf := H.four hn hnp
  have ht := H.two (p - 2 * n) (by omega) (by omega)
  have h := H.noPP (4 * n) (2 * (p - 2 * n)) (by omega) (by omega) (by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - 2 * n) (by omega) (by omega) with h2 | h2 <;> omega

/-- The two exact identities in the upper third of the central interval. -/
theorem upperBand {n : ℕ} (hlo : p < 3 * n) (hhi : 2 * n < p) :
    f n = f (p - 2 * n) ∧ f n = -f (3 * n - p) := by
  have hn : 0 < n := by omega
  have hu : 0 < p - 2 * n := by omega
  have hv : 0 < 3 * n - p := by omega
  have hnu := H.doubleReflection hn hhi
  have htv := H.translation hv (show 3 * n - p < p by omega)
  have h3n := H.three n hn (by omega)
  have hev : p + (3 * n - p) = 3 * n := by omega
  rw [hev, h3n] at htv
  have h3u := H.three (p - 2 * n) hu (by omega)
  have h2v := H.two (3 * n - p) hv (by omega)
  have hnn := H.noNN (show 0 < 3 * (p - 2 * n) by omega)
    (show 0 < 2 * (3 * n - p) by omega)
    (show 3 * (p - 2 * n) + 2 * (3 * n - p) = p by omega)
  rcases H.sign n hn (by omega) with h1 | h1 <;>
    rcases H.sign (p - 2 * n) hu (by omega) with h2 | h2 <;>
    rcases H.sign (3 * n - p) hv (by omega) with h3 | h3 <;>
    constructor <;> omega

end IntervalSigns

/-- Odd completion of a sign sequence on the lower half of a residue interval. -/
def oddCompletion (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  x.valMinAbs.sign * f x.valMinAbs.natAbs

theorem oddCompletion_zero (p : ℕ) (f : ℕ → ℤ) : oddCompletion p f 0 = 0 := by
  simp [oddCompletion]

theorem oddCompletion_nat {p n : ℕ} {f : ℕ → ℤ} (hn : 0 < n) (hhi : 2 * n < p) :
    oddCompletion p f (n : ZMod p) = f n := by
  have hc := ZMod.valMinAbs_natCast_of_le_half (show n ≤ p / 2 by omega)
  simp only [oddCompletion, hc, Int.natAbs_natCast]
  have hs : Int.sign (n : ℤ) = 1 := Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hn)
  rw [hs, one_mul]

theorem oddCompletion_one {p : ℕ} {f : ℕ → ℤ} (hp : 2 < p) (hf : f 1 = 1) :
    oddCompletion p f 1 = 1 := by
  simpa using (oddCompletion_nat (f := f) (p := p) (n := 1) (by omega) (by omega)).trans hf

theorem oddCompletion_neg {p : ℕ} {f : ℕ → ℤ} (hp2 : p % 2 = 1) (x : ZMod p) :
    oddCompletion p f (-x) = -oddCompletion p f x := by
  have hne : 2 * x.val ≠ p := by omega
  simp [oddCompletion, ZMod.valMinAbs_neg_of_ne_half hne, Int.sign_neg, neg_mul]

theorem centralRepresentative {p : ℕ} [NeZero p] (hp2 : p % 2 = 1)
    {x : ZMod p} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ 2 * n < p ∧ (x = (n : ZMod p) ∨ x = -(n : ZMod p)) := by
  have hv := x.val_lt
  have hv0 : x.val ≠ 0 := by simpa using hx
  by_cases h : 2 * x.val < p
  · exact ⟨x.val, by omega, h, Or.inl (ZMod.natCast_zmod_val x).symm⟩
  · refine ⟨p - x.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub (by omega : x.val ≤ p), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp

theorem oddCompletion_sign {p : ℕ} [NeZero p] {f : ℕ → ℤ}
    (H : IntervalSigns p f) (hp2 : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    oddCompletion p f x = 1 ∨ oddCompletion p f x = -1 := by
  obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
  · rw [h, oddCompletion_nat hn hhi]
    exact H.sign n hn (by omega)
  · rw [h, oddCompletion_neg hp2, oddCompletion_nat hn hhi]
    rcases H.sign n hn (show n < 2 * p by omega) with h1 | h1 <;> omega

theorem oddCompletion_short_mul {p a b : ℕ} {f : ℕ → ℤ}
    (hmul : ∀ a b, f (a * b) = f a * f b) (ha : 0 < a) (hb : 0 < b)
    (hhi : 2 * (a * b) < p) :
    oddCompletion p f ((a : ZMod p) * (b : ZMod p)) =
      oddCompletion p f (a : ZMod p) * oddCompletion p f (b : ZMod p) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have ha' : a ≤ a * b := by nlinarith
  have hb' : b ≤ a * b := by nlinarith
  rw [← Nat.cast_mul, oddCompletion_nat hab hhi,
    oddCompletion_nat ha (by omega), oddCompletion_nat hb (by omega), hmul]

end LiouvilleGoldbach

namespace LiouvilleGoldbach

def doubleDefect (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  oddCompletion p f (-2 * x) - oddCompletion p f x

def tripleDefect (p : ℕ) (f : ℕ → ℤ) (x : ZMod p) : ℤ :=
  oddCompletion p f (-3 * x) - oddCompletion p f x

variable {p : ℕ} {f : ℕ → ℤ}

theorem doubleDefect_zero : doubleDefect p f 0 = 0 := by simp [doubleDefect]
theorem tripleDefect_zero : tripleDefect p f 0 = 0 := by simp [tripleDefect]

theorem doubleDefect_neg (hp2 : p % 2 = 1) (x : ZMod p) :
    doubleDefect p f (-x) = -doubleDefect p f x := by
  simp only [doubleDefect, mul_neg, oddCompletion_neg hp2]
  ring

theorem tripleDefect_neg (hp2 : p % 2 = 1) (x : ZMod p) :
    tripleDefect p f (-x) = -tripleDefect p f x := by
  simp only [tripleDefect, mul_neg, oddCompletion_neg hp2]
  ring

/-- The two multiplicative transports commute. -/
theorem defect_commuting_square (x : ZMod p) :
    doubleDefect p f (-3 * x) + tripleDefect p f x =
      tripleDefect p f (-2 * x) + doubleDefect p f x := by
  simp only [doubleDefect, tripleDefect]
  have he : (-2 : ZMod p) * (-3 * x) = -3 * (-2 * x) := by ring
  rw [he]
  ring

namespace IntervalSigns

variable (H : IntervalSigns p f)
include H

theorem doubleDefect_small (hp2 : p % 2 = 1) {n : ℕ}
    (hn : 0 < n) (hhi : 4 * n < p) : doubleDefect p f n = 0 := by
  have he : (-2 : ZMod p) * n = -((2 * n : ℕ) : ZMod p) := by push_cast; ring
  rw [doubleDefect, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat hn (by omega),
    H.two n hn (by omega)]
  ring

omit H in
theorem doubleDefect_wrap {n : ℕ} (hlo : p < 4 * n) (hhi : 2 * n < p) :
    doubleDefect p f n = f (p - 2 * n) - f n := by
  have he : (-2 : ZMod p) * n = ((p - 2 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 2 * n ≤ p), ZMod.natCast_self]
    push_cast
    ring
  rw [doubleDefect, he, oddCompletion_nat (by omega) (by omega),
    oddCompletion_nat (by omega) hhi]

theorem doubleDefect_nonneg (hp2 : p % 2 = 1) {n : ℕ}
    (hn : 0 < n) (hhi : 2 * n < p) : 0 ≤ doubleDefect p f n := by
  by_cases hs : 4 * n < p
  · rw [H.doubleDefect_small hp2 hn hs]
  · rw [doubleDefect_wrap (by omega) hhi]
    have h := H.doubleReflection hn hhi
    omega

theorem doubleDefect_upper {n : ℕ} (hlo : p < 3 * n) (hhi : 2 * n < p) :
    doubleDefect p f n = 0 := by
  rw [doubleDefect_wrap (by omega) hhi, (H.upperBand hlo hhi).1]
  omega

theorem doubleDefect_support (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) (hd : 0 < doubleDefect p f n) :
    p < 4 * n ∧ 3 * n < p := by
  constructor
  · by_contra h
    have hs : 4 * n < p := by omega
    rw [H.doubleDefect_small hp2 hn hs] at hd
    omega
  · by_contra h
    have hs : p < 3 * n := by omega
    rw [H.doubleDefect_upper hs hhi] at hd
    omega

theorem tripleDefect_small (hp2 : p % 2 = 1) {n : ℕ}
    (hn : 0 < n) (hhi : 6 * n < p) : tripleDefect p f n = 0 := by
  have he : (-3 : ZMod p) * n = -((3 * n : ℕ) : ZMod p) := by push_cast; ring
  rw [tripleDefect, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat hn (by omega),
    H.three n hn (by omega)]
  ring

omit H in
theorem tripleDefect_middle {n : ℕ} (hlo : p < 6 * n) (hhi : 3 * n < p) :
    tripleDefect p f n = f (p - 3 * n) - f n := by
  have he : (-3 : ZMod p) * n = ((p - 3 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 3 * n ≤ p), ZMod.natCast_self]
    push_cast
    ring
  rw [tripleDefect, he, oddCompletion_nat (by omega) (by omega),
    oddCompletion_nat (by omega) (by omega)]

theorem tripleDefect_upper (hp2 : p % 2 = 1) {n : ℕ}
    (hlo : p < 3 * n) (hhi : 2 * n < p) : tripleDefect p f n = 0 := by
  have he : (-3 : ZMod p) * n = -((3 * n - p : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : p ≤ 3 * n), ZMod.natCast_self]
    push_cast
    ring
  rw [tripleDefect, he, oddCompletion_neg hp2,
    oddCompletion_nat (by omega) (by omega), oddCompletion_nat (by omega) hhi]
  have h := (H.upperBand hlo hhi).2
  omega

theorem tripleDefect_nonneg (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) : 0 ≤ tripleDefect p f n := by
  by_cases hs : 6 * n < p
  · rw [H.tripleDefect_small hp2 hn hs]
  by_cases hu : p < 3 * n
  · rw [H.tripleDefect_upper hp2 hu hhi]
  have hlo : p < 6 * n := by omega
  have hupper : 3 * n < p := by omega
  rw [tripleDefect_middle hlo hupper]
  have h := H.reflection (show 0 < 3 * n by omega) hupper
  rw [H.three n hn (by omega)] at h
  omega

theorem defects_equal_quarter {n : ℕ} (hlo : p < 4 * n) (hhi : 3 * n < p) :
    doubleDefect p f n = tripleDefect p f n := by
  rw [doubleDefect_wrap hlo (by omega), tripleDefect_middle (by omega) hhi]
  have hu := (H.upperBand (n := p - 2 * n) (by omega) (by omega)).2
  have he : 3 * (p - 2 * n) - p = 2 * (p - 3 * n) := by omega
  rw [he, H.two (p - 3 * n) (by omega) (by omega)] at hu
  omega

/-- The unused part of the tripling band disappears by a commuting square. -/
theorem tripleDefect_lower_middle (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hlo : p < 6 * n) (hhi : 4 * n < p) : tripleDefect p f n = 0 := by
  have hsq := defect_commuting_square (f := f) (p := p) (n : ZMod p)
  have he2 : (-2 : ZMod p) * n = -((2 * n : ℕ) : ZMod p) := by push_cast; ring
  have he3 : (-3 : ZMod p) * n = ((p - 3 * n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 3 * n ≤ p), ZMod.natCast_self]
    push_cast
    ring
  rw [he2, tripleDefect_neg hp2, H.tripleDefect_upper hp2 (n := 2 * n) (by omega) (by omega),
    H.doubleDefect_small hp2 (by omega) hhi, he3] at hsq
  have ha := H.doubleDefect_nonneg hp2 (n := p - 3 * n) (by omega) (by omega)
  have hb := H.tripleDefect_nonneg hp2 hp3 (n := n) (by omega) (by omega)
  omega

theorem defects_equal_nat (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    {n : ℕ} (hn : 0 < n) (hhi : 2 * n < p) :
    doubleDefect p f n = tripleDefect p f n := by
  by_cases hu : p < 3 * n
  · rw [H.doubleDefect_upper hu hhi, H.tripleDefect_upper hp2 hu hhi]
  have hthird : 3 * n < p := by omega
  by_cases hq : p < 4 * n
  · exact H.defects_equal_quarter hq hthird
  have hquarter : 4 * n < p := by omega
  rw [H.doubleDefect_small hp2 hn hquarter]
  by_cases hs : 6 * n < p
  · rw [H.tripleDefect_small hp2 hn hs]
  · rw [H.tripleDefect_lower_middle hp2 hp3 (by omega) hquarter]

theorem defects_equal [NeZero p] (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (x : ZMod p) : doubleDefect p f x = tripleDefect p f x := by
  by_cases hx : x = 0
  · simp [hx, doubleDefect_zero, tripleDefect_zero]
  obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
  · rw [h]
    exact H.defects_equal_nat hp2 hp3 hn hhi
  · rw [h, doubleDefect_neg hp2, tripleDefect_neg hp2,
      H.defects_equal_nat hp2 hp3 hn hhi]

theorem completion_two_eq_three [NeZero p] (hp2 : p % 2 = 1)
    (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (2 * x) = oddCompletion p f (3 * x) := by
  have h := H.defects_equal hp2 hp3 x
  simp only [doubleDefect, tripleDefect, neg_mul, oddCompletion_neg hp2] at h
  omega

theorem doubleDefect_two_eq_three [NeZero p] (hp2 : p % 2 = 1)
    (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    doubleDefect p f (2 * x) = doubleDefect p f (3 * x) := by
  have h1 := H.completion_two_eq_three hp2 hp3 x
  have h2 := H.completion_two_eq_three hp2 hp3 (-2 * x)
  have he2 : (2 : ZMod p) * (-2 * x) = -2 * (2 * x) := by ring
  have he3 : (3 : ZMod p) * (-2 * x) = -2 * (3 * x) := by ring
  rw [he2, he3] at h2
  simp only [doubleDefect]
  rw [h1, h2]

/-- An invariant positive defect cannot remain in the short quarter band. -/
theorem doubleDefect_eq_zero_nat [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {n : ℕ}
    (hn : 0 < n) (hhi : 2 * n < p) : doubleDefect p f n = 0 := by
  by_contra hne
  have hnonneg := H.doubleDefect_nonneg hp2 hn hhi
  have hd : 0 < doubleDefect p f n := by omega
  obtain ⟨hnlo, hnhi⟩ := H.doubleDefect_support hp2 hp3 hn hhi hd
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    simp only [ZMod.val_ofNat, ZMod.val_zero] at hv
    rw [Nat.mod_eq_of_lt hpgt] at hv
    omega
  let z : ZMod p := (n : ZMod p) / 3
  have hz : 3 * z = (n : ZMod p) := by dsimp [z]; field_simp
  have hd23 := H.doubleDefect_two_eq_three hp2 hp3 z
  rw [hz] at hd23
  have hdy : 0 < doubleDefect p f (2 * z) := by omega
  have hy : 2 * z ≠ 0 := by
    intro he
    rw [he, doubleDefect_zero] at hdy
    omega
  obtain ⟨m, hm, hmhi, he | he⟩ := centralRepresentative hp2 hy
  · rw [he] at hdy
    obtain ⟨hmlo, hmthird⟩ := H.doubleDefect_support hp2 hp3 hm hmhi hdy
    have hc : ((3 * m : ℕ) : ZMod p) = ((2 * n : ℕ) : ZMod p) := by
      push_cast
      calc
        (3 : ZMod p) * m = 3 * (2 * z) := by rw [he]
        _ = 2 * (3 * z) := by ring
        _ = 2 * (n : ZMod p) := by rw [hz]
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hmthird, Nat.mod_eq_of_lt hhi] at hv
    omega
  · rw [he, doubleDefect_neg hp2] at hdy
    have hnm := H.doubleDefect_nonneg hp2 hm hmhi
    omega

theorem doubleDefect_eq_zero [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    doubleDefect p f x = 0 := by
  by_cases hx : x = 0
  · simp [hx, doubleDefect_zero]
  obtain ⟨n, hn, hhi, h | h⟩ := centralRepresentative hp2 hx
  · rw [h]
    exact H.doubleDefect_eq_zero_nat hpgt hp2 hp3 hn hhi
  · rw [h, doubleDefect_neg hp2, H.doubleDefect_eq_zero_nat hpgt hp2 hp3 hn hhi]
    omega

/-- Exact doubling, obtained without division into residue classes modulo three. -/
theorem commuting_completion_two [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (2 * x) = -oddCompletion p f x := by
  have h := H.doubleDefect_eq_zero hpgt hp2 hp3 x
  simp only [doubleDefect, neg_mul, oddCompletion_neg hp2] at h
  omega

/-- Exact tripling follows simultaneously from the same commuting square. -/
theorem commuting_completion_three [Fact p.Prime] (hpgt : 3 < p)
    (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) (x : ZMod p) :
    oddCompletion p f (3 * x) = -oddCompletion p f x := by
  have h := (H.defects_equal hp2 hp3 x).symm.trans (H.doubleDefect_eq_zero hpgt hp2 hp3 x)
  simp only [tripleDefect, neg_mul, oddCompletion_neg hp2] at h
  omega

end IntervalSigns
end LiouvilleGoldbach

namespace LiouvilleGoldbach

/-- Multiplication by this residue is already known to be exact. -/
def IsGood {p : ℕ} (F : ZMod p → ℤ) (c : ZMod p) : Prop :=
  ∀ x, F (c * x) = F c * F x

theorem isGood_one {p : ℕ} {F : ZMod p → ℤ} (hF : F 1 = 1) : IsGood F 1 := by
  intro x
  simp [hF]

theorem isGood_mul {p : ℕ} {F : ZMod p → ℤ} {a b : ZMod p}
    (ha : IsGood F a) (hb : IsGood F b) : IsGood F (a * b) := by
  intro x
  calc
    F (a * b * x) = F a * F (b * x) := by simpa [mul_assoc] using ha (b * x)
    _ = F a * (F b * F x) := by rw [hb]
    _ = F (a * b) * F x := by rw [ha]; ring

/-- An exact nonvanishing multiplier preserves whether a multiplicativity
equation is true. -/
theorem exact_mul_iff {p : ℕ} {F : ZMod p → ℤ} {c q x : ZMod p}
    (hc : IsGood F c) (hFc : F c ≠ 0) :
    (F (q * (c * x)) = F q * F (c * x)) ↔
      (F (q * x) = F q * F x) := by
  rw [show q * (c * x) = c * (q * x) by ring, hc, hc]
  rw [show F q * (F c * F x) = F c * (F q * F x) by ring]
  constructor
  · exact mul_left_cancel₀ hFc
  · intro h
    rw [h]

theorem natCast_ne_zero_of_pos_lt {p n : ℕ} (hn : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hz)

end LiouvilleGoldbach

namespace LiouvilleGoldbach

/-- In the remaining narrow strip, one of the two odd multiples immediately
adjacent to `2*q` is divisible by three. Its distance from `p` is even and
less than `2*n`, so the same halving step handles both residue classes of `q`. -/
theorem uniform_even_descent (p q n : ℕ) (hq : 5 ≤ q)
    (hlo : (2 * q - 1) * n < p) (hhi : p < 2 * q * n)
    (hpodd : p % 2 = 1) (hnodd : n % 2 = 1)
    (hqmod : q % 3 = 1 ∨ q % 3 = 2) :
    ∃ j r : ℕ, 0 < j ∧ j < q ∧ 0 < r ∧ r < n ∧
      (3 * j * n = p + 2 * r ∨ p = 3 * j * n + 2 * r) := by
  have hn : 0 < n := by omega
  have hs : 2 * q - 1 + 1 = 2 * q := by omega
  rcases hqmod with hqm | hqm
  · let a := 2 * q + 1
    let j := a / 3
    let v := a * n - p
    have ha : a = 3 * j := by dsimp [a, j]; omega
    have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
    have hvpos : p < a * n := by dsimp [a]; nlinarith
    have hv : v + p = a * n := Nat.sub_add_cancel hvpos.le
    have hvbound : 0 < v ∧ v < 2 * n := by
      constructor
      · dsimp [v]; omega
      · dsimp [a] at hv; nlinarith
    have haodd : a % 2 = 1 := by dsimp [a]; omega
    have heven : v % 2 = 0 := by
      have hm := congrArg (fun t : ℕ => t % 2) hv
      rw [Nat.add_mod, Nat.mul_mod, hpodd, hnodd, haodd] at hm
      omega
    refine ⟨j, v / 2, hj.1, hj.2, by omega, by omega, Or.inl ?_⟩
    rw [← ha]
    omega
  · let a := 2 * q - 1
    let j := a / 3
    let v := p - a * n
    have ha : a = 3 * j := by dsimp [a, j]; omega
    have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
    have hvpos : a * n < p := hlo
    have hv : v + a * n = p := Nat.sub_add_cancel hvpos.le
    have hvbound : 0 < v ∧ v < n := by
      constructor
      · dsimp [v]; omega
      · dsimp [a] at hv; nlinarith
    have haodd : a % 2 = 1 := by dsimp [a]; omega
    have heven : v % 2 = 0 := by
      have hm := congrArg (fun t : ℕ => t % 2) hv
      rw [Nat.add_mod, Nat.mul_mod, hpodd, hnodd, haodd] at hm
      omega
    refine ⟨j, v / 2, hj.1, hj.2, by omega, by omega, Or.inr ?_⟩
    rw [← ha]
    omega

/-- A symmetric version of the descent certificate. The narrow strip uses
one halved odd remainder in both residue classes; outside it, an adjacent
even multiple gives a smaller remainder directly. -/
theorem extension_descent_certificate_symmetric
    (p q n : ℕ) (hq : 5 ≤ q) (hn : 1 < n)
    (hnsmall : 2 * n < p) (hshort : p < 2 * q * n)
    (hpodd : p % 2 = 1) (hnodd : n % 2 = 1)
    (hrem : p % n ≠ 0) (hqmod : q % 3 = 1 ∨ q % 3 = 2) :
    ∃ a b j r : ℕ,
      0 < j ∧ j < q ∧ 0 < r ∧ r < n ∧
      (a = 2 * j ∨ a = 3 * j) ∧ (b = 1 ∨ b = 2) ∧
      (a * n = p + b * r ∨ p = a * n + b * r) := by
  by_cases hstrip : (2 * q - 1) * n < p
  · obtain ⟨j, r, hj, hjq, hr, hrn, heq⟩ :=
      uniform_even_descent p q n hq hstrip hshort hpodd hnodd hqmod
    exact ⟨3 * j, 2, j, r, hj, hjq, hr, hrn, Or.inr rfl, Or.inr rfl, heq⟩
  · have hneq : (2 * q - 1) * n ≠ p := by
      intro heq
      apply hrem
      rw [← heq]
      simp
    have hlarge : p < (2 * q - 1) * n := by omega
    let t := p / n
    let s := p % n
    have hdiv : t * n + s = p := by
      dsimp [t, s]
      simpa [Nat.mul_comm] using Nat.div_add_mod p n
    have hspos : 0 < s := by dsimp [s]; omega
    have hslt : s < n := Nat.mod_lt p (by omega)
    have htlo : 2 ≤ t := by
      by_contra ht
      have ht' : t ≤ 1 := by omega
      nlinarith
    have hthi : t < 2 * q - 1 := by
      by_contra ht
      have ht' : 2 * q - 1 ≤ t := by omega
      nlinarith
    by_cases htmod : t % 2 = 0
    · let j := t / 2
      have ht : t = 2 * j := by dsimp [j]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j]; omega
      refine ⟨t, 1, j, s, hj.1, hj.2, hspos, hslt, Or.inl ht, Or.inl rfl,
        Or.inr ?_⟩
      omega
    · let a := t + 1
      let j := a / 2
      let r := n - s
      have htmod' : t % 2 = 1 := by omega
      have ha : a = 2 * j := by dsimp [a]; omega
      have hj : 0 < j ∧ j < q := by dsimp [j, a]; omega
      have hrpos : 0 < r := by dsimp [r]; omega
      have hrlt : r < n := by dsimp [r]; omega
      have hre : r + s = n := Nat.sub_add_cancel (Nat.le_of_lt hslt)
      refine ⟨a, 1, j, r, hj.1, hj.2, hrpos, hrlt, Or.inl ha, Or.inl rfl,
        Or.inl ?_⟩
      dsimp [a]
      nlinarith

end LiouvilleGoldbach

namespace LiouvilleGoldbach
/-- Every nonempty set of nonzero residues invariant under negation and
multipliers below `q` has a representative below `p / (2*q)`. For a subgroup
containing those multipliers, apply this to any multiplicative coset. -/
theorem short_representative_of_invariance
    (p q : ℕ) (hp : p.Prime) (hpgt : 3 < p)
    (hq : q.Prime) (hqge : 5 ≤ q) (hqp : 2 * q < p)
    (P : ZMod p → Prop)
    (hneg : ∀ x, P (-x) ↔ P x)
    (hsmall : ∀ j : ℕ, 0 < j → j < q → ∀ x,
      P ((j : ZMod p) * x) ↔ P x)
    (hex : ∃ x : ZMod p, x ≠ 0 ∧ P x) :
    ∃ n : ℕ, 0 < n ∧ 2 * (q * n) < p ∧ P (n : ZMod p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hm : q % 3 ≠ 0 := by
      intro hm
      have hd := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)
      omega
    omega
  have hexnat : ∃ n : ℕ, 0 < n ∧ 2 * n < p ∧ P (n : ZMod p) := by
    obtain ⟨x, hx, hPx⟩ := hex
    obtain ⟨n, hn, hnsmall, hrep⟩ := centralRepresentative hpodd hx
    refine ⟨n, hn, hnsmall, ?_⟩
    rcases hrep with rfl | rfl
    · exact hPx
    · exact (hneg _).mp hPx
  let n := Nat.find hexnat
  have hn : 0 < n ∧ 2 * n < p ∧ P (n : ZMod p) := Nat.find_spec hexnat
  have hminimal : ∀ r : ℕ, 0 < r → r < n → ¬ P (r : ZMod p) := by
    intro r hr hrlt hPr
    have hnr := Nat.find_min' hexnat ⟨hr, by omega, hPr⟩
    change n ≤ r at hnr
    omega
  refine ⟨n, hn.1, ?_, hn.2.2⟩
  by_contra hshort
  have hn1 : 1 < n := by
    have hne : n ≠ 1 := by
      intro he
      apply hshort
      simpa only [he, mul_one] using hqp
    omega
  have htwo : ∀ x, P ((2 : ZMod p) * x) ↔ P x := by
    simpa using hsmall 2 (by decide) (by omega)
  have hthree : ∀ x, P ((3 : ZMod p) * x) ↔ P x := by
    simpa using hsmall 3 (by decide) (by omega)
  have hnodd : n % 2 = 1 := by
    by_contra ho
    have heven : n % 2 = 0 := by omega
    have hcast : (2 : ZMod p) * (n / 2 : ℕ) = (n : ZMod p) := by
      have he : 2 * (n / 2) = n := by omega
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ZMod p)) he
    have hhalf : P ((n / 2 : ℕ) : ZMod p) := (htwo _).mp (by rw [hcast]; exact hn.2.2)
    exact hminimal (n / 2) (by omega) (by omega) hhalf
  have hshort' : p < 2 * q * n := by
    have hne : 2 * q * n ≠ p := by
      intro he
      have hm := congrArg (fun t : ℕ => t % 2) he
      simp [Nat.mul_mod, hpodd] at hm
    have hle : p ≤ 2 * q * n := by
      simpa only [mul_assoc] using Nat.le_of_not_gt hshort
    omega
  have hrem : p % n ≠ 0 := by
    intro hr
    have hd := hp.eq_one_or_self_of_dvd n (Nat.dvd_of_mod_eq_zero hr)
    omega
  obtain ⟨a, b, j, r, hjpos, hjlt, hrpos, hrlt, ha, hb, heq⟩ :=
    extension_descent_certificate_symmetric p q n hqge hn1 hn.2.1 hshort'
      hpodd hnodd hrem hqmod
  have haP : P ((a : ZMod p) * n) := by
    rcases ha with ha | ha
    · rw [ha, Nat.cast_mul, mul_assoc]
      exact (htwo _).mpr ((hsmall j hjpos hjlt _).mpr hn.2.2)
    · rw [ha, Nat.cast_mul, mul_assoc]
      exact (hthree _).mpr ((hsmall j hjpos hjlt _).mpr hn.2.2)
  have hbP : P ((b : ZMod p) * r) := by
    rcases heq with heq | heq
    · have hcast := congrArg (fun t : ℕ => (t : ZMod p)) heq
      simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at hcast
      rwa [hcast] at haP
    · have hcast := congrArg (fun t : ℕ => (t : ZMod p)) heq
      simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] at hcast
      have han : (a : ZMod p) * n = -(b * (r : ZMod p)) := by
        linear_combination -hcast
      rw [han] at haP
      exact (hneg _).mp haP
  apply hminimal r hrpos hrlt
  rcases hb with rfl | rfl
  · simpa using hbP
  · exact (htwo _).mp hbP

/-- The extension theorem proved through the short-representative principle.
The only descent is now contained in the invariant-set lemma. -/
theorem half_interval_extension_via_invariance
    (p : ℕ) (hp : p.Prime) (hpgt : 3 < p)
    (F : ZMod p → ℤ) (hFzero : F 0 = 0) (hFone : F 1 = 1)
    (hFnz : ∀ x, x ≠ 0 → F x ≠ 0)
    (hminus : IsGood F (-1)) (htwo : IsGood F 2) (hthree : IsGood F 3)
    (hlocal : ∀ a b : ℕ, 0 < a → 0 < b → 2 * (a * b) < p →
      F ((a * b : ℕ) : ZMod p) = F (a : ZMod p) * F (b : ZMod p)) :
    ∀ x y : ZMod p, F (x * y) = F x * F y := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hgood : ∀ q : ℕ, 0 < q → 2 * q < p → IsGood F (q : ZMod p) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hqpos hqp
      by_cases hq1 : q = 1
      · subst q
        simpa using isGood_one hFone
      by_cases hq2 : q = 2
      · subst q
        exact htwo
      by_cases hq3 : q = 3
      · subst q
        exact hthree
      by_cases hq : q.Prime
      · have hqge := hq.five_le_of_ne_two_of_ne_three hq2 hq3
        have hprev : ∀ j : ℕ, 0 < j → j < q → IsGood F (j : ZMod p) := by
          intro j hjpos hjlt
          exact ih j hjlt hjpos (by omega)
        intro x
        by_contra hx
        have hxnz : x ≠ 0 := by
          intro he
          subst x
          simp [hFzero] at hx
        let P : ZMod p → Prop := fun y => F ((q : ZMod p) * y) ≠ F q * F y
        have hneg : ∀ y, P (-y) ↔ P y := by
          intro y
          have he := exact_mul_iff (q := (q : ZMod p)) (x := y)
            hminus (hFnz (-1) (by simp))
          simpa only [neg_one_mul] using not_congr he
        have hsmall : ∀ j : ℕ, 0 < j → j < q → ∀ y,
            P ((j : ZMod p) * y) ↔ P y := by
          intro j hjpos hjlt y
          exact not_congr (exact_mul_iff (q := (q : ZMod p)) (x := y)
            (hprev j hjpos hjlt)
            (hFnz j (natCast_ne_zero_of_pos_lt hjpos (by omega))))
        obtain ⟨n, hn, hnshort, hnP⟩ :=
          short_representative_of_invariance p q hp hpgt hq hqge hqp
            P hneg hsmall ⟨x, hxnz, hx⟩
        apply hnP
        simpa only [Nat.cast_mul] using hlocal q n hqpos hn hnshort
      · obtain ⟨a, b, ha, hb, hab⟩ :=
          (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp hq
        have hapos : 0 < a := by nlinarith
        have hbpos : 0 < b := by nlinarith
        have haga := ih a ha hapos (by omega)
        have hagb := ih b hb hbpos (by omega)
        rw [← hab, Nat.cast_mul]
        exact isGood_mul haga hagb
  intro x y
  by_cases hx : x = 0
  · simp [hx, hFzero]
  obtain ⟨n, hn, hnsmall, hxrep⟩ := centralRepresentative hpodd hx
  rcases hxrep with rfl | rfl
  · exact hgood n hn hnsmall y
  · have hg := isGood_mul hminus (hgood n hn hnsmall)
    simpa using hg y

end LiouvilleGoldbach

namespace LiouvilleGoldbach.Final

abbrev liouville := ArithmeticFunction.liouville

theorem liouville_sign {n : ℕ} (hn : 0 < n) :
    liouville n = 1 ∨ liouville n = -1 := by
  rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt hn)]
  exact neg_one_pow_eq_or ℤ _

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

def NegativePair (N : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ liouville a = -1 ∧ liouville b = -1

def PositivePrimePairs : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = 2 * p ∧
      liouville a = 1 ∧ liouville b = 1

theorem NegativePair.scale {N c : ℕ} (h : NegativePair N)
    (hc : 0 < c) (hlam : liouville c = 1) : NegativePair (c * N) := by
  rcases h with ⟨a, b, ha, hb, hab, hlama, hlamb⟩
  refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_⟩
  · rw [← mul_add, hab]
  · rw [ArithmeticFunction.liouville_apply_mul, hlam, hlama, one_mul]
  · rw [ArithmeticFunction.liouville_apply_mul, hlam, hlamb, one_mul]

theorem negativePair_eight : NegativePair 8 := by
  refine ⟨3, 5, by omega, by omega, by omega, ?_, ?_⟩ <;>
    exact liouville_prime (by decide)

theorem negativePair_twelve : NegativePair 12 := by
  refine ⟨5, 7, by omega, by omega, by omega, ?_, ?_⟩ <;>
    exact liouville_prime (by decide)

theorem negativePair_eighteen : NegativePair 18 := by
  refine ⟨7, 11, by omega, by omega, by omega, ?_, ?_⟩ <;>
    exact liouville_prime (by decide)

theorem negativePair_of_large_prime (H : PositivePrimePairs) {m p : ℕ}
    (hm : 0 < m) (hlamm : liouville m = 1) (hp : p.Prime)
    (hplarge : 3 < p) (hpdvd : p ∣ m) : NegativePair (2 * m) := by
  rcases hpdvd with ⟨c, rfl⟩
  have hc : 0 < c := Nat.pos_of_mul_pos_left hm
  have hlamc : liouville c = -1 := by
    rw [ArithmeticFunction.liouville_apply_mul, liouville_prime hp] at hlamm
    linarith
  rcases H p hp hplarge with ⟨a, b, ha, hb, hab, hlama, hlamb⟩
  refine ⟨c * a, c * b, Nat.mul_pos hc ha, Nat.mul_pos hc hb, ?_, ?_, ?_⟩
  · calc
      c * a + c * b = c * (a + b) := by ring
      _ = c * (2 * p) := by rw [hab]
      _ = 2 * (p * c) := by ring
  · rw [ArithmeticFunction.liouville_apply_mul, hlamc, hlama, mul_one]
  · rw [ArithmeticFunction.liouville_apply_mul, hlamc, hlamb, mul_one]

/-- Two successive prime divisors suffice for the final reduction, avoiding
any separate factorization theorem for numbers supported on 2 and 3. -/
theorem all_even_of_positivePrimePairs (H : PositivePrimePairs) :
    ∀ N : ℕ, Even N → 2 < N → NegativePair N := by
  intro N hNeven hN
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 < m := by omega
  have hgoal : NegativePair (2 * m) := by
    rcases liouville_sign (by omega : 0 < m) with hlamm | hlamm
    · obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      by_cases hpbig : 3 < p
      · exact negativePair_of_large_prime H (by omega) hlamm hp hpbig hpdiv
      rcases hpdiv with ⟨c, hmc⟩
      have hc : 0 < c := by nlinarith
      have hlamc : liouville c = -1 := by
        rw [hmc, ArithmeticFunction.liouville_apply_mul, liouville_prime hp] at hlamm
        linarith
      have hc1 : c ≠ 1 := by
        intro heq
        rw [heq, ArithmeticFunction.liouville_apply_one] at hlamc
        norm_num at hlamc
      obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hc1
      by_cases hqbig : 3 < q
      · apply negativePair_of_large_prime H (by omega) hlamm hq hqbig
        exact dvd_trans hqdiv (by rw [hmc]; exact dvd_mul_left c p)
      rcases hqdiv with ⟨d, hcd⟩
      have hd : 0 < d := by nlinarith
      have hlamd : liouville d = 1 := by
        rw [hcd, ArithmeticFunction.liouville_apply_mul, liouville_prime hq] at hlamc
        linarith
      have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
      have hbase : NegativePair (2 * (p * q)) := by
        rcases hp23 with rfl | rfl <;> rcases hq23 with rfl | rfl
        · exact negativePair_eight
        · exact negativePair_twelve
        · exact negativePair_twelve
        · exact negativePair_eighteen
      convert hbase.scale hd hlamd using 1
      rw [hmc, hcd]
      ring
    · exact ⟨m, m, by omega, by omega, by omega, hlamm, hlamm⟩
  simpa only [two_mul] using hgoal

end LiouvilleGoldbach.Final

namespace LiouvilleGoldbach.Final

/-- Every prime `p > 3` congruent to three modulo four has a prime quadratic
residue strictly below its half interval. Any prime divisor of `(p+1)/4`
works, including the prime two. -/
theorem exists_prime_square_below_half {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 * ℓ < p ∧ IsSquare (ℓ : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let L := (p + 1) / 4
  have hL : 1 < L := by dsimp [L]; omega
  have hL4 : 4 * L = p + 1 := by dsimp [L]; omega
  obtain ⟨ℓ, hℓ, hℓL⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓbound : ℓ ≤ L := Nat.le_of_dvd (by omega) hℓL
  have hℓhalf : 2 * ℓ < p := by omega
  refine ⟨ℓ, hℓ, hℓhalf, ?_⟩
  by_cases hℓ2 : ℓ = 2
  · subst ℓ
    have hLmod : L % 2 = 0 := Nat.mod_eq_zero_of_dvd hℓL
    have hp8 : p % 8 = 7 := by omega
    exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr hp8)
  · have hℓdiv : ℓ ∣ p + 1 := by
      rw [← hL4]
      exact dvd_mul_of_dvd_right hℓL 4
    have hpcast : (p : ZMod ℓ) = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff (p + 1) ℓ).mpr hℓdiv
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hℓ4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
      have := (Nat.Prime.mod_two_eq_one_iff_ne_two hℓ).mpr hℓ2
      omega
    rcases hℓ4 with hℓ4 | hℓ4
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
        (p := ℓ) (q := p) hℓ4 (by omega : p ≠ 2)).mp
      rw [hpcast]
      apply ZMod.exists_sq_eq_neg_one_iff.mpr
      omega
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (p := p) (q := ℓ) hp4 hℓ4 (by omega)).mpr
      rw [hpcast]
      intro hs
      have := ZMod.exists_sq_eq_neg_one_iff.mp hs
      exact this hℓ4

/-- An odd function which is one on nonzero squares cannot agree with
Liouville on the full positive half interval. No condition at two is needed. -/
theorem no_square_character_agreement_of_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (F : ZMod p → ℤ)
    (hsq : ∀ x : ZMod p, x ≠ 0 → F (x * x) = 1)
    (hneg : F (-1) = -1)
    (hagree : ∀ n : ℕ, 0 < n → 2 * n < p → F n = liouville n) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hval : ∀ x : ZMod p, x ≠ 0 → IsSquare x → F x = 1 := by
    intro x hx hs
    obtain ⟨y, hy⟩ := hs
    have hy0 : y ≠ 0 := by
      intro heq
      apply hx
      simp [heq] at hy ⊢
      exact hy
    rw [hy]
    exact hsq y hy0
  have hnonsqneg : ¬ IsSquare (-1 : ZMod p) := by
    intro h
    have := hval (-1) (neg_ne_zero.mpr one_ne_zero) h
    omega
  have hp4 : p % 4 = 3 := by
    by_contra h
    exact hnonsqneg (ZMod.exists_sq_eq_neg_one_iff.mpr h)
  obtain ⟨ℓ, hℓ, hℓhalf, hℓsquare⟩ := exists_prime_square_below_half hp hp3 hp4
  have hℓ0 : (ℓ : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff ℓ p).mp hz
    have := Nat.le_of_dvd hℓ.pos hdvd
    omega
  have hone := hval ℓ hℓ0 hℓsquare
  rw [hagree ℓ hℓ.pos hℓhalf, liouville_prime hℓ] at hone
  norm_num at hone

/-- Odd multiplicativity alone supplies the final contradiction; neither
character classification nor a prescribed value at two is required. -/
theorem no_multiplicative_agreement_of_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (F : ZMod p → ℤ)
    (hmul : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → F (x * y) = F x * F y)
    (hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1)
    (hneg : F (-1) = -1)
    (hagree : ∀ n : ℕ, 0 < n → 2 * n < p → F n = liouville n) : False := by
  apply no_square_character_agreement_of_odd hp hp3 F ?_ hneg hagree
  intro x hx
  rw [hmul x x hx hx]
  rcases hsign x hx with h | h <;> rw [h] <;> norm_num

end LiouvilleGoldbach.Final

namespace LiouvilleGoldbach

open Final

theorem liouville_intervalSigns {p : ℕ}
    (h : ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = 2 * p ∧
      liouville a = 1 ∧ liouville b = 1) :
    IntervalSigns p liouville := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn _
    exact liouville_sign hn
  · intro n _ _
    rw [ArithmeticFunction.liouville_apply_mul,
      liouville_prime Nat.prime_two, neg_one_mul]
  · intro n _ _
    rw [ArithmeticFunction.liouville_apply_mul,
      liouville_prime Nat.prime_three, neg_one_mul]
  · intro a b ha hb hab hs
    exact h ⟨a, b, ha, hb, hab, hs.1, hs.2⟩

/-- Every prime greater than three has a positive-positive Liouville pair at twice the prime. -/
theorem positive_prime_pairs : PositivePrimePairs := by
  intro p hp hp3
  by_contra hpair
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpmod3 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have he := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
    omega
  have H := liouville_intervalSigns hpair
  let F := oddCompletion p liouville
  have hF0 : F 0 = 0 := oddCompletion_zero p liouville
  have hF1 : F 1 = 1 := by
    exact oddCompletion_one (by omega) ArithmeticFunction.liouville_apply_one
  have hFneg : ∀ x, F (-x) = -F x := oddCompletion_neg hpodd
  have hFtwo : ∀ x, F (2 * x) = -F x := H.commuting_completion_two hp3 hpodd hpmod3
  have hFthree : ∀ x, F (3 * x) = -F x := H.commuting_completion_three hp3 hpodd hpmod3
  have hm1 : F (-1) = -1 := by simpa [hF1] using hFneg 1
  have h2 : F 2 = -1 := by simpa [hF1] using hFtwo 1
  have h3 : F 3 = -1 := by simpa [hF1] using hFthree 1
  have hsign : ∀ x : ZMod p, x ≠ 0 → F x = 1 ∨ F x = -1 := by
    intro x hx
    exact oddCompletion_sign H hpodd hx
  have hFnz : ∀ x : ZMod p, x ≠ 0 → F x ≠ 0 := by
    intro x hx
    rcases hsign x hx with hs | hs <;> omega
  have hminus : IsGood F (-1) := by
    intro x
    simpa [hm1] using hFneg x
  have htwo : IsGood F 2 := by
    intro x
    simpa [h2] using hFtwo x
  have hthree : IsGood F 3 := by
    intro x
    simpa [h3] using hFthree x
  have hlocal : ∀ a b : ℕ, 0 < a → 0 < b → 2 * (a * b) < p →
      F ((a * b : ℕ) : ZMod p) = F a * F b := by
    intro a b ha hb hab
    simpa only [Nat.cast_mul] using
      oddCompletion_short_mul ArithmeticFunction.liouville_apply_mul ha hb hab
  have hmul := half_interval_extension_via_invariance p hp hp3 F hF0 hF1 hFnz
    hminus htwo hthree hlocal
  exact no_multiplicative_agreement_of_odd hp hp3 F (fun x y _ _ => hmul x y)
    hsign hm1 (fun n hn hnp => oddCompletion_nat hn hnp)

/-- Shusterman's Liouville-Goldbach assertion, with no analytic or conjectural hypothesis. -/
theorem liouville_goldbach (N : ℕ) (hEven : Even N) (hN : 2 < N) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧
      ArithmeticFunction.liouville a = -1 ∧ ArithmeticFunction.liouville b = -1 := by
  exact all_even_of_positivePrimePairs positive_prime_pairs N hEven hN

end LiouvilleGoldbach

private theorem odd_cardFactors_of_liouville_neg {n : ℕ} (hn : 0 < n)
    (h : ArithmeticFunction.liouville n = -1) : Odd (ArithmeticFunction.cardFactors n) := by
  rw [ArithmeticFunction.liouville_apply hn.ne'] at h
  exact (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)).mp h

theorem OMA.rootSolution_oeis_a400541_R1_H2 : OMA.R_oeis_a400541_R1.H2 := by
  intro n _ hn
  obtain ⟨x, y, hx, hy, hsum, hlx, hly⟩ :=
    LiouvilleGoldbach.liouville_goldbach (2 * n) ⟨n, two_mul n⟩ (by omega)
  exact ⟨x, y, hx, hy, hsum,
    odd_cardFactors_of_liouville_neg hx hlx, odd_cardFactors_of_liouville_neg hy hly⟩

theorem OMA.solution : OMA.R_oeis_a400541_R1_H2_R1.H2 :=
  fun n h1 h2 => OMA.rootSolution_oeis_a400541_R1_H2 n (by omega) h2
