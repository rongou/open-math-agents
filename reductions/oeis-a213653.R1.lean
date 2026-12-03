import OMAStatements.S_oeis_a213653

/-! Reduce the last-digit conjecture to two explicit semiprime tests and a
finite search over complementary decimal digits in each remaining width.
The single-deficit and double-deficit families cover every digit sum
through 260. Lucas certificates below verify the factors of the displayed
frontier witnesses. The unresolved hypotheses all start at k = 29.
The frontier search builds on the decimal-deficit observations of
@DomTheDeveloper in desk note 558777 and the multiples-of-nine observation
of @bepolabs in desk note 459121. -/

namespace OMA.R_oeis_a213653_R1

open ArithmeticFunction

/-- Check the units-8 cutoff when the target digit sum is coprime to 3. -/
def H1 : Prop :=
  ∀ k c : ℕ, 29 ≤ k → 3 ≤ c → c ≤ 10 → ¬(c = 5 ∨ c = 8) →
    ((c * 10^k - 2) / 2).Prime →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ cardFactors (c * 10^k - 1 - 10^j) = 2

/-- Check the units-7 cutoff when the target digit sum is a nonzero multiple of 3 modulo 9. -/
def H2 : Prop :=
  ∀ k c : ℕ, 29 ≤ k → (c = 5 ∨ c = 8) →
    (((c+1) * 10^k - 3) / 3).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) = 2

/-- Beyond the applicable cutoff, use only the unresolved arithmetic frontier. -/
def H3 : Prop :=
  ∀ k c : ℕ, 29 ≤ k → 3 ≤ c → c ≤ 10 →
    (if c = 5 ∨ c = 8 then
      (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k →
        cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) ≠ 2) ∧
      ¬ (((c+1) * 10^k - 3) / 3).Prime
    else
      (∀ j : ℕ, 1 ≤ j → j ≤ k → cardFactors (c * 10^k - 1 - 10^j) ≠ 2) ∧
      ¬ ((c * 10^k - 2) / 2).Prime) →
    ∀ L D : ℕ, 10^(L-1) ≤ 10^L-1-D → D < 10^L →
      (Nat.digits 10 D).sum + (9*k+c-2) = 9*L →
      (if c = 5 ∨ c = 8 then (c+1) * 10^k - 3 else c * 10^k - 2) < 10^L-1-D →
      D % 10 ≠ 0 → cardFactors (10^L-1-D) = 2 →
      ∃ E : ℕ, D < E ∧ E < 10^L ∧ (Nat.digits 10 E).sum = (Nat.digits 10 D).sum ∧
        E % 10 = 0 ∧ cardFactors (10^L-1-E) = 2


end OMA.R_oeis_a213653_R1

namespace OMA.T66Decimal

private lemma digitSum_div_mod (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.sum_cons]

/-- Complementing below a leading digit followed by nines complements the digit sum. -/
lemma decimal_complement_sum {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10) (k : ℕ)
    {s : ℕ} (hs : s < c * 10^k) :
    (Nat.digits 10 (c * 10^k - 1 - s)).sum + (Nat.digits 10 s).sum =
      c - 1 + 9 * k := by
  induction k generalizing s with
  | zero =>
      simp only [pow_zero, mul_one] at hs
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      have digit (n : ℕ) (hn : n < 10) : (Nat.digits 10 n).sum = n := by
        rw [digitSum_div_mod, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
        simp
      rw [digit _ (by omega), digit _ (by omega)]
      omega
  | succ k ih =>
      have hq : s / 10 < c * 10^k := by
        rw [pow_succ, ← mul_assoc] at hs
        omega
      have he : c * 10^(k+1) - 1 - s =
          (c * 10^k - 1 - s / 10) * 10 + (9 - s % 10) := by
        rw [pow_succ, ← mul_assoc]
        omega
      rw [digitSum_div_mod (c * 10^(k+1) - 1 - s), digitSum_div_mod s, he]
      have hr : (9 - s % 10) < 10 := by omega
      have hmod : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) % 10 =
          9 - s % 10 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hdiv : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) / 10 =
          c * 10^k - 1 - s / 10 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hr,
          Nat.zero_add]
      rw [hmod, hdiv]
      have hh := ih hq
      omega

private lemma digitSum_pos {n : ℕ} (hn : n ≠ 0) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  exact Nat.pos_of_ne_zero (fun hsum =>
    Nat.getLast_digit_ne_zero 10 hn
      ((List.sum_eq_zero_iff.mp hsum) _ (List.getLast_mem hne)))

private lemma decimal_sum_at_most_one {n : ℕ} (h : (Nat.digits 10 n).sum ≤ 1) :
    n = 0 ∨ ∃ j : ℕ, n = 10^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · exact Or.inl hn
      rw [digitSum_div_mod] at h
      have hn' : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rcases ih (n / 10) hn' (by omega) with hq | ⟨j, hq⟩
      · exact Or.inr ⟨0, by simp; omega⟩
      · have hp := digitSum_pos (n := n / 10) (by rw [hq]; positivity)
        have hz : n % 10 = 0 := by omega
        exact Or.inr ⟨j+1, by rw [pow_succ]; omega⟩

/-- A positive integer of decimal digit sum one is a power of ten. -/
lemma decimal_sum_one {n : ℕ} (h : (Nat.digits 10 n).sum = 1) :
    ∃ j : ℕ, n = 10^j := by
  rcases decimal_sum_at_most_one h.le with hz | hp
  · simp [hz] at h
  · exact hp

/-- The candidates up to the units-8 cutoff all have one unit of decimal deficit. -/
lemma below_units_eight {d h s : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hh' : h ≤ 8)
    (hs : s ≤ (11-h) * 10^(d-1) - 2) (hsum : (Nat.digits 10 s).sum = 9*d-h) :
    s = (11-h) * 10^(d-1) - 2 ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ d-1 ∧ s = (11-h) * 10^(d-1) - 1 - 10^j := by
  let c := 11-h
  let k := d-1
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hc' : c ≤ 10 := by dsimp [c]; omega
  have hc3 : 3 ≤ c := by dsimp [c]; omega
  have hp : 0 < 10^k := by positivity
  have hq : 3 ≤ c * 10^k := hc3.trans (Nat.le_mul_of_pos_right _ hp)
  change s ≤ c * 10^k - 2 at hs
  have hsum' := decimal_complement_sum hc hc' k (s := s) (by omega)
  have hcount : c - 1 + 9 * k = 9*d-h + 1 := by
    dsimp [c, k]
    omega
  have hcomp : (Nat.digits 10 (c * 10^k - 1 - s)).sum = 1 := by
    rw [hcount, hsum] at hsum'
    omega
  obtain ⟨j, he⟩ := decimal_sum_one hcomp
  by_cases hj : j = 0
  · left
    change s = c * 10^k - 2
    subst j
    simp only [pow_zero] at he
    omega
  · right
    have hb : 10^j < 10^(k+1) := by
      have hcap := Nat.mul_le_mul_right (10^k) hc'
      rw [pow_succ, mul_comm (10^k) 10]
      omega
    have hjk : j ≤ k := by
      by_contra! hle
      exact (not_le_of_gt hb) (Nat.pow_le_pow_right (by decide) hle)
    exact ⟨j, by omega, hjk, by change s = c * 10^k - 1 - 10^j; omega⟩

end OMA.T66Decimal

namespace OMA.T66Decimal

private lemma ofDigits_padded (k n : ℕ) : Nat.ofDigits 10 (Nat.digitsAppend 10 k n) = n := by
  rw [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

private lemma power_sum_leading {c k : ℕ} {a : ℕ} {ds : List ℕ} (ha : a < c)
    (hlen : ds.length = k) (hdig : ∀ x ∈ ds, x < 10) :
    a * 10^k + Nat.ofDigits 10 ds < c * 10^k := by
  have hlow := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdig
  rw [hlen] at hlow
  have htop := Nat.mul_le_mul_right (10^k) (show a+1 ≤ c by omega)
  rw [Nat.add_mul, one_mul] at htop
  omega

private lemma power_sum_digitSum {a : ℕ} {ds : List ℕ} (ha : a < 10)
    (hdig : ∀ x ∈ ds, x < 10) :
    (Nat.digits 10 (a * 10^ds.length + Nat.ofDigits 10 ds)).sum = a + ds.sum := by
  have hd : ∀ x ∈ ds ++ [a], x < 10 := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hdig x hx
    · exact ha
  have hh := Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10)
    (l := (ds ++ [a]).length) (L := ds ++ [a]) ⟨rfl, hd⟩
  simpa [Nat.ofDigits_append, List.sum_append, Nat.mul_comm, Nat.add_comm] using hh

/-- The leading deficit digit and the lower coefficients determine every bounded candidate. -/
lemma decimal_deficit_iff {c k h s : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10)
    (hs : s < c * 10^k) :
    (Nat.digits 10 s).sum + h = c - 1 + 9*k ↔
      ∃ a < c, ∃ ds : List ℕ, ds.length = k ∧
        (∀ x ∈ ds, x < 10) ∧ a + ds.sum = h ∧
        s = c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds) := by
  have hbase : 0 < (10 : ℕ)^k := by positivity
  let n := c * 10^k - 1 - s
  have hn : n < c * 10^k := by dsimp [n]; omega
  have hsum := decimal_complement_sum hc hc' k hs
  change (Nat.digits 10 n).sum + (Nat.digits 10 s).sum = c - 1 + 9*k at hsum
  constructor
  · intro h
    let a := n / 10^k
    let r := n % 10^k
    let ds := Nat.digitsAppend 10 k r
    have ha : a < c := (Nat.div_lt_iff_lt_mul hbase).2 hn
    have hr : r < 10^k := Nat.mod_lt _ hbase
    have hlen : ds.length = k := Nat.length_digitsAppend (by decide) k hr
    have hdig (x : ℕ) (hx : x ∈ ds) : x < 10 :=
      Nat.lt_of_mem_digitsAppend (by decide) k x hx
    have he : a * 10^k + Nat.ofDigits 10 ds = n := by
      rw [show ds = Nat.digitsAppend 10 k r from rfl, ofDigits_padded]
      simpa [a, r, Nat.add_comm] using Nat.mod_add_div' n (10^k)
    have hds := power_sum_digitSum (ha.trans_le hc') hdig
    rw [hlen, he] at hds
    refine ⟨a, ha, ds, hlen, hdig, by omega, ?_⟩
    rw [he]
    dsimp [n]
    omega
  · rintro ⟨a, ha, ds, hlen, hdig, hdef, he⟩
    have hlt := power_sum_leading ha hlen hdig
    have hn' : n = a * 10^k + Nat.ofDigits 10 ds := by
      dsimp only [n]
      omega
    have hds := power_sum_digitSum (ha.trans_le hc') hdig
    rw [hlen, ← hn', hdef] at hds
    omega

/-- Read the leading digit of a candidate directly from the leading deficit digit. -/
lemma leading_digit_of_deficit {c k a : ℕ} {ds : List ℕ}
    (ha : a < c) (hlen : ds.length = k) (hdig : ∀ x ∈ ds, x < 10) :
    (c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds)) / 10^k = c-1-a := by
  have hp : 0 < (10 : ℕ)^k := by positivity
  have hd := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdig
  rw [hlen] at hd
  have hmul : c * 10^k = (c-1-a) * 10^k + (a*10^k + 10^k) := by
    calc
      c * 10^k = (c-1-a + (a+1)) * 10^k := congrArg (· * 10^k) (by omega)
      _ = (c-1-a) * 10^k + (a*10^k + 10^k) := by simp [Nat.add_mul]
  rw [hmul, show (c - 1 - a) * 10 ^ k + (a * 10 ^ k + 10 ^ k) - 1 -
      (a * 10 ^ k + Nat.ofDigits 10 ds) =
      (10^k - 1 - Nat.ofDigits 10 ds) + (c-1-a)*10^k by omega,
    Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Bounds on the leading deficit digit for a cutoff enumeration. -/
lemma leading_deficit_bounds {c k h a : ℕ} {ds : List ℕ}
    (ha : a < c) (hlen : ds.length = k) (hdig : ∀ x ∈ ds, x < 10)
    (hdef : a + ds.sum = h) :
    h - 9 * k ≤ a ∧ a ≤ min h (c - 1) := by
  have hmax := List.sum_le_card_nsmul ds 9 (fun x hx =>
    show x ≤ 9 from by have := hdig x hx; omega)
  rw [hlen, smul_eq_mul] at hmax
  exact ⟨by omega, le_min (by omega) (by omega)⟩

/-- For at least one lower digit, ending in 9 is exactly zero units deficit. -/
lemma ends_nine_iff_zero_units_deficit {c k a : ℕ} {ds : List ℕ}
    (hk : 0 < k) (ha : a < c) (hlen : ds.length = k) (hdig : ∀ x ∈ ds, x < 10) :
    (c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds)) % 10 = 9 ↔ ds.head! = 0 := by
  have hlt := power_sum_leading ha hlen hdig
  have hpow : 10 ∣ (10 : ℕ)^k := by
    simpa only [pow_one] using Nat.pow_dvd_pow 10 (show 1 ≤ k by omega)
  have hcm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpow c)
  have ham := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpow a)
  have hh : c * 10^k =
      (c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds)) +
      (a * 10^k + Nat.ofDigits 10 ds) + 1 := by omega
  have hlast := congrArg (fun x : ℕ => x % 10) hh
  simp only [Nat.add_mod, hcm, ham, Nat.mod_mod, Nat.zero_add] at hlast
  have hhead : Nat.ofDigits 10 ds % 10 = ds.head! := by
    rw [Nat.ofDigits_mod_eq_head!]
    apply Nat.mod_eq_of_lt
    cases ds with
    | nil => decide
    | cons x xs => exact hdig x (by simp)
  rw [hhead] at hlast
  have hheadlt : ds.head! < 10 := by rw [← hhead]; exact Nat.mod_lt _ (by decide)
  omega

/-- Earlier witnesses can be searched by enumerating lower digit deficits, for any predicate. -/
lemma earlier_witness_iff_deficit {c k h T : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10)
    (hT : T ≤ c * 10^k) (P : ℕ → Prop) :
    (∃ s < T, (Nat.digits 10 s).sum + h = c - 1 + 9*k ∧ P s) ↔
      ∃ a < c, ∃ ds : List ℕ, ds.length = k ∧
        (∀ x ∈ ds, x < 10) ∧ a + ds.sum = h ∧
        c * 10^k - T ≤ a * 10^k + Nat.ofDigits 10 ds ∧
        P (c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds)) := by
  constructor
  · rintro ⟨s, hs, hsum, hP⟩
    obtain ⟨a, ha, ds, hlen, hdig, hdef, he⟩ :=
      (decimal_deficit_iff hc hc' (hs.trans_le hT)).1 hsum
    have hlt := power_sum_leading ha hlen hdig
    exact ⟨a, ha, ds, hlen, hdig, hdef, by omega, he ▸ hP⟩
  · rintro ⟨a, ha, ds, hlen, hdig, hdef, hbound, hP⟩
    let s := c * 10^k - 1 - (a * 10^k + Nat.ofDigits 10 ds)
    have hlt := power_sum_leading ha hlen hdig
    have hs : s < T := by dsimp [s]; omega
    exact ⟨s, hs, (decimal_deficit_iff hc hc' (hs.trans_le hT)).2
      ⟨a, ha, ds, hlen, hdig, hdef, rfl⟩, hP⟩

private lemma powers_of_digits (ds : List ℕ) :
    ∃ js : List ℕ, js.length = ds.sum ∧ (∀ j ∈ js, j < ds.length) ∧
      (js.map (10^·)).sum = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
      obtain ⟨js, hlen, hmax, hsum⟩ := ih
      refine ⟨List.replicate d 0 ++ js.map Nat.succ, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro j hj
        simp only [List.mem_append, List.mem_replicate, List.mem_map, List.length_cons] at hj ⊢
        rcases hj with ⟨_, rfl⟩ | ⟨i, hi, rfl⟩
        · omega
        · exact Nat.succ_lt_succ (hmax i hi)
      · simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append_nat,
          List.sum_replicate, smul_eq_mul, Nat.mul_one, List.map_map, Function.comp_def,
          pow_succ', List.sum_map_mul_left, hsum, Nat.ofDigits_cons]

/-- Deficit `h` gives exactly `h` powers of ten, with exponents at most `k`. -/
lemma decimal_deficit_powers {c k h s : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10)
    (hs : s < c * 10^k) (hsum : (Nat.digits 10 s).sum + h = c - 1 + 9*k) :
    ∃ js : List ℕ, js.length = h ∧ (∀ j ∈ js, j ≤ k) ∧
      s = c * 10^k - 1 - (js.map (10^·)).sum := by
  obtain ⟨a, _, ds, hdlen, _, hdef, he⟩ := (decimal_deficit_iff hc hc' hs).1 hsum
  obtain ⟨js, hjlen, hjmax, hjsum⟩ := powers_of_digits ds
  refine ⟨List.replicate a k ++ js, by simp [hjlen, hdef], ?_, ?_⟩
  · intro j hj
    simp only [List.mem_append, List.mem_replicate] at hj
    rcases hj with ⟨_, rfl⟩ | hj
    · exact le_rfl
    · simpa [hdlen] using (hjmax j hj).le
  · simpa [List.sum_append_nat, List.sum_replicate, smul_eq_mul, hjsum] using he

lemma decimal_digitSum_eq_zero_iff {s : ℕ} : (Nat.digits 10 s).sum = 0 ↔ s = 0 := by
  constructor
  · intro hs
    by_contra hn
    exact Nat.getLast_digit_ne_zero 10 hn
      ((List.sum_eq_zero_iff.mp hs) _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hn)))
  · rintro rfl
    simp

/-- Divisibility by 3 turns semiprimality into primality of the quotient. -/
lemma semiprime_iff_prime_third_of_digitSum {s : ℕ}
    (h : 3 ∣ (Nat.digits 10 s).sum) :
    ArithmeticFunction.cardFactors s = 2 ↔ (s / 3).Prime := by
  have hm : s % 3 = (Nat.digits 10 s).sum % 3 :=
    Nat.modEq_digits_sum 3 10 (by decide) s
  rw [Nat.mod_eq_zero_of_dvd h] at hm
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  by_cases hq : q = 0
  · simp [hq, Nat.not_prime_zero]
  rw [Nat.mul_div_right q (by decide), ArithmeticFunction.cardFactors_mul (by decide) hq,
    ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  omega

/-- A semiprime with digital sum divisible by 9 is 9 itself. -/
lemma semiprime_digitSum_dvd_nine {s : ℕ} (hs : ArithmeticFunction.cardFactors s = 2)
    (h : 9 ∣ (Nat.digits 10 s).sum) : s = 9 := by
  have hm : s % 9 = (Nat.digits 10 s).sum % 9 :=
    Nat.modEq_digits_sum 9 10 (by decide) s
  rw [Nat.mod_eq_zero_of_dvd h] at hm
  have hd : 9 ∣ s := Nat.dvd_of_mod_eq_zero hm
  obtain ⟨q, hq⟩ := hd
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hq0 : q ≠ 0 := by omega
  rw [hq, ArithmeticFunction.cardFactors_mul (by decide) hq0,
    show ArithmeticFunction.cardFactors 9 = 2 from
      ArithmeticFunction.cardFactors_apply_prime_pow (p := 3) (k := 2) (by decide)] at hs
  have hq1 := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp
    (show ArithmeticFunction.cardFactors q = 0 by omega)
  rcases hq1 with h0 | h1
  · exact (hq0 h0).elim
  · simp [hq, h1]

end OMA.T66Decimal

namespace OMA.T66UnitsSeven
open ArithmeticFunction OMA.T66Decimal


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma six_semiprime {s : ℕ} (h : cardFactors s = 2) (hd : 6 ∣ s) : s = 6 := by
  obtain ⟨u,rfl⟩ := hd
  have hu : u ≠ 0 := by intro he; simp [he] at h
  have eq : cardFactors (6*u) = 2 + cardFactors u := by
    rw [cardFactors_mul (by decide) hu]
    have h6 : cardFactors 6 = 2 := by decide +kernel
    rw [h6]
  rw [eq] at h
  have hz : cardFactors u = 0 := by omega
  have he := (cardFactors_eq_zero_iff_eq_zero_or_one.mp hz).resolve_left hu
  simp [he]

/- Digit-sum multiple of three forces a sufficiently large semiprime to be odd. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma not_even_of_sum {s : ℕ} (hf : cardFactors s = 2)
    (hdiv : 3 ∣ (Nat.digits 10 s).sum) (hsum : 6 < (Nat.digits 10 s).sum) : ¬2 ∣ s := by
  intro he
  have hthree : 3 ∣ s := Nat.three_dvd_iff s |>.mpr hdiv
  have hsix : 6 ∣ s := by omega
  have eq := six_semiprime hf hsix
  subst s
  have dd : (Nat.digits 10 6).sum = 6 := by decide +kernel
  omega

/- Below the units-7 cutoff, an odd semiprime either is the cutoff or ends in 9. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma below_units_seven {k c s : ℕ} (hk : 1 ≤ k) (hc : c = 5 ∨ c = 8)
    (hs : s ≤ (c+1)*10^k-3)
    (hsum : (Nat.digits 10 s).sum = 9*k+c-2)
    (hsemi : cardFactors s = 2) :
    s = (c+1)*10^k-3 ∨
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
        s = (c+1)*10^k-1-10^i-10^j := by
  have hp : 10 ≤ 10^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) hk)
  have hcmin : 1 ≤ c+1 := by omega
  have hcmax : c+1 ≤ 10 := by rcases hc with rfl | rfl <;> omega
  have ht : 3 ≤ (c+1)*10^k := by
    rcases hc with rfl | rfl <;> simp only [Nat.reduceAdd] <;> omega
  have hlt : s < (c+1)*10^k := by omega
  have hex : (Nat.digits 10 s).sum + 2 = (c+1)-1+9*k := by
    rw [hsum]; rcases hc with rfl | rfl <;> omega
  have hdiv : 3 ∣ (Nat.digits 10 s).sum := by
    rw [hsum]
    rcases hc with rfl | rfl
    · exact ⟨3*k+1, by omega⟩
    · exact ⟨3*k+2, by omega⟩
  have hbig : 6 < (Nat.digits 10 s).sum := by rw [hsum]; rcases hc with rfl | rfl <;> omega
  have hodd := not_even_of_sum hsemi hdiv hbig
  obtain ⟨js,hlen,hj,heq⟩ := decimal_deficit_powers hcmin hcmax hlt hex
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hlen
  have hi : i ≤ k := hj i (by simp)
  have hj' : j ≤ k := hj j (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hpi : 10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) hi
  have hpj : 10^j ≤ 10^k := Nat.pow_le_pow_right (by decide) hj'
  have whole : s + 1 + 10^i + 10^j = (c+1)*10^k := by
    rcases hc with h | h <;> subst c <;> simp only [Nat.reduceAdd] at * <;> omega
  by_cases zi : i=0
  · by_cases zj : j=0
    · left
      subst i; subst j
      simp only [pow_zero] at whole
      omega
    · have hm : 10 ∣ 10^j := by exact dvd_pow_self 10 (by omega)
      have ht10 : 10 ∣ (c+1)*10^k := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) _
      have h2 : 2 ∣ s := by
        obtain ⟨u,hu⟩ := hm
        obtain ⟨v,hv⟩ := ht10
        subst i
        simp only [pow_zero] at whole
        omega
      exact (hodd h2).elim
  · by_cases zj : j=0
    · have hm : 10 ∣ 10^i := by exact dvd_pow_self 10 (by omega)
      have ht10 : 10 ∣ (c+1)*10^k := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) _
      have h2 : 2 ∣ s := by
        obtain ⟨u,hu⟩ := hm
        obtain ⟨v,hv⟩ := ht10
        subst j
        simp only [pow_zero] at whole
        omega
      exact (hodd h2).elim
    · right
      refine ⟨i,j,by omega,hi,by omega,hj',?_⟩
      omega
end OMA.T66UnitsSeven

namespace OMA.T66SmallLight
open ArithmeticFunction


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma witness_good (n : ℕ) (hn : 1 ≤ n) (upper : n ≤ 26) (hne : n ≠ 18) :
    cardFactors (([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0) = 2 ∧ (Nat.digits 10 (([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0)).sum = n := by
  interval_cases n <;> first | omega | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma witness_bound (n : ℕ) (hn : n ≤ 26) (hne : n ≠ 2) : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 < 900 := by
  interval_cases n <;> first | omega | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma nine_semiprime {m : ℕ} (hm : cardFactors m = 2) (hd : 9 ∣ m) : m = 9 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := by intro h; simp [h] at hm
  have eq : cardFactors (9*k) = 2 + cardFactors k := by
    rw [cardFactors_mul (by decide) hk]
    have h9 : cardFactors 9 = 2 := by decide +kernel
    rw [h9]
  rw [eq] at hm
  have : cardFactors k = 0 := by omega
  have hk1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp this).resolve_left hk
  simp [hk1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma finite_small : ∀ m : Fin 900, 278 < m.val → cardFactors m.val = 2 →
    (Nat.digits 10 m.val).sum ≤ 26 → m.val % 10 ≠ 9 →
    ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD (Nat.digits 10 m.val).sum 0 < m.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma powers_of_digits (ds : List ℕ) :
    ∃ js : List ℕ, js.length = ds.sum ∧ (∀ j ∈ js, j < ds.length) ∧
      (js.map (10^·)).sum = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
      obtain ⟨js, hlen, hmax, hsum⟩ := ih
      refine ⟨List.replicate d 0 ++ js.map Nat.succ, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro j hj
        simp only [List.mem_append, List.mem_replicate, List.mem_map, List.length_cons] at hj ⊢
        rcases hj with ⟨_, rfl⟩ | ⟨i, hi, rfl⟩
        · omega
        · exact Nat.succ_lt_succ (hmax i hi)
      · simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append_nat,
          List.sum_replicate, smul_eq_mul, Nat.mul_one, List.map_map, Function.comp_def,
          pow_succ', List.sum_map_mul_left, hsum, Nat.ofDigits_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma sum_two_check : ∀ m : Fin 10001, (Nat.digits 10 m.val).sum = 2 →
    cardFactors m.val ≠ 2 := by
  intro m digit
  obtain ⟨js, hlen, _, hsum⟩ := powers_of_digits (Nat.digits 10 m.val)
  rw [digit] at hlen
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.ofDigits_digits] at hsum
  have id : m.val = 10^i + 10^j := hsum.symm
  have onei : 1 ≤ 10^i := Nat.one_le_pow i 10 (by decide)
  have onej : 1 ≤ 10^j := Nat.one_le_pow j 10 (by decide)
  have hi : i < 4 := by
    by_contra bad
    have lb : 10^4 ≤ 10^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := m.isLt
    norm_num at lb
    omega
  have hj : j < 4 := by
    by_contra bad
    have lb : 10^4 ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := m.isLt
    norm_num at lb
    omega
  have chk : cardFactors (10^i + 10^j) ≠ 2 := by
    interval_cases i <;> interval_cases j <;> decide +kernel
  simpa only [id] using chk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma base {n m : ℕ} (hn : n ≤ 26)
    (h : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (hm : 278 < m) (h10001 : m ≠ 10001) : m % 10 = 9 := by
  have fact : cardFactors m = 2 := h.1.1
  have dig : (Nat.digits 10 m).sum = n := h.1.2
  have npos : 1 ≤ n := by
    have hne : m ≠ 0 := by omega
    have hne' : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
    have nz := Nat.getLast_digit_ne_zero 10 hne
    have nzsum : 0 < (Nat.digits 10 m).sum := Nat.pos_of_ne_zero (fun z => nz (List.sum_eq_zero_iff.mp z _ (List.getLast_mem hne')))
    omega
  have n18 : n ≠ 18 := by
    intro eq
    have : 9 ∣ m := Nat.nine_dvd_iff m |>.mpr (by rw [dig, eq]; decide)
    have := nine_semiprime fact this
    omega
  have good := witness_good n npos hn n18
  have bound : m ≤ ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 := h.2 good
  by_cases n2 : n = 2
  · have hw : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 = 10001 := by simp [n2]
    have mlt : m < 10001 := by omega
    have bad := sum_two_check ⟨m,mlt⟩ (by simpa [dig] using n2)
    exact (bad fact).elim
  · have lt : m < 900 := lt_of_le_of_lt bound (witness_bound n hn n2)
    by_contra hmod
    have bad := finite_small ⟨m,lt⟩ hm fact (by simpa [dig] using hn) hmod
    have : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 < m := by simpa [dig] using bad
    omega
end OMA.T66SmallLight


namespace OMA.T66FrontTable
open ArithmeticFunction
lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
private lemma cert_2 : Nat.Prime 2 := by norm_num1
private lemma cert_3 : Nat.Prime 3 := by norm_num1
private lemma cert_5 : Nat.Prime 5 := by norm_num1
private lemma cert_7 : Nat.Prime 7 := by norm_num1
private lemma cert_11 : Nat.Prime 11 := by norm_num1
private lemma cert_13 : Nat.Prime 13 := by norm_num1
private lemma cert_17 : Nat.Prime 17 := by norm_num1
private lemma cert_19 : Nat.Prime 19 := by norm_num1
private lemma cert_23 : Nat.Prime 23 := by norm_num1
private lemma cert_29 : Nat.Prime 29 := by norm_num1
private lemma cert_31 : Nat.Prime 31 := by norm_num1
private lemma cert_37 : Nat.Prime 37 := by norm_num1
private lemma cert_41 : Nat.Prime 41 := by norm_num1
private lemma cert_43 : Nat.Prime 43 := by norm_num1
private lemma cert_47 : Nat.Prime 47 := by norm_num1
private lemma cert_53 : Nat.Prime 53 := by norm_num1
private lemma cert_59 : Nat.Prime 59 := by norm_num1
private lemma cert_61 : Nat.Prime 61 := by norm_num1
private lemma cert_67 : Nat.Prime 67 := by norm_num1
private lemma cert_71 : Nat.Prime 71 := by norm_num1
private lemma cert_73 : Nat.Prime 73 := by norm_num1
private lemma cert_79 : Nat.Prime 79 := by norm_num1
private lemma cert_83 : Nat.Prime 83 := by norm_num1
private lemma cert_89 : Nat.Prime 89 := by norm_num1
private lemma cert_97 : Nat.Prime 97 := by norm_num1
private lemma cert_101 : Nat.Prime 101 := by norm_num1
private lemma cert_103 : Nat.Prime 103 := by norm_num1
private lemma cert_107 : Nat.Prime 107 := by norm_num1
private lemma cert_109 : Nat.Prime 109 := by norm_num1
private lemma cert_113 : Nat.Prime 113 := by norm_num1
private lemma cert_127 : Nat.Prime 127 := by norm_num1
private lemma cert_131 : Nat.Prime 131 := by norm_num1
private lemma cert_137 : Nat.Prime 137 := by norm_num1
private lemma cert_139 : Nat.Prime 139 := by norm_num1
private lemma cert_149 : Nat.Prime 149 := by norm_num1
private lemma cert_151 : Nat.Prime 151 := by norm_num1
private lemma cert_157 : Nat.Prime 157 := by norm_num1
private lemma cert_163 : Nat.Prime 163 := by norm_num1
private lemma cert_167 : Nat.Prime 167 := by norm_num1
private lemma cert_173 : Nat.Prime 173 := by norm_num1
private lemma cert_179 : Nat.Prime 179 := by norm_num1
private lemma cert_181 : Nat.Prime 181 := by norm_num1
private lemma cert_191 : Nat.Prime 191 := by norm_num1
private lemma cert_193 : Nat.Prime 193 := by norm_num1
private lemma cert_197 : Nat.Prime 197 := by norm_num1
private lemma cert_199 : Nat.Prime 199 := by norm_num1
private lemma cert_211 : Nat.Prime 211 := by norm_num1
private lemma cert_223 : Nat.Prime 223 := by norm_num1
private lemma cert_229 : Nat.Prime 229 := by norm_num1
private lemma cert_233 : Nat.Prime 233 := by norm_num1
private lemma cert_239 : Nat.Prime 239 := by norm_num1
private lemma cert_241 : Nat.Prime 241 := by norm_num1
private lemma cert_251 : Nat.Prime 251 := by norm_num1
private lemma cert_257 : Nat.Prime 257 := by norm_num1
private lemma cert_263 : Nat.Prime 263 := by norm_num1
private lemma cert_269 : Nat.Prime 269 := by norm_num1
private lemma cert_271 : Nat.Prime 271 := by norm_num1
private lemma cert_277 : Nat.Prime 277 := by norm_num1
private lemma cert_281 : Nat.Prime 281 := by norm_num1
private lemma cert_283 : Nat.Prime 283 := by norm_num1
private lemma cert_293 : Nat.Prime 293 := by norm_num1
private lemma cert_307 : Nat.Prime 307 := by norm_num1
private lemma cert_311 : Nat.Prime 311 := by norm_num1
private lemma cert_313 : Nat.Prime 313 := by norm_num1
private lemma cert_317 : Nat.Prime 317 := by norm_num1
private lemma cert_331 : Nat.Prime 331 := by norm_num1
private lemma cert_337 : Nat.Prime 337 := by norm_num1
private lemma cert_347 : Nat.Prime 347 := by norm_num1
private lemma cert_353 : Nat.Prime 353 := by norm_num1
private lemma cert_359 : Nat.Prime 359 := by norm_num1
private lemma cert_367 : Nat.Prime 367 := by norm_num1
private lemma cert_373 : Nat.Prime 373 := by norm_num1
private lemma cert_379 : Nat.Prime 379 := by norm_num1
private lemma cert_383 : Nat.Prime 383 := by norm_num1
private lemma cert_389 : Nat.Prime 389 := by norm_num1
private lemma cert_397 : Nat.Prime 397 := by norm_num1
private lemma cert_401 : Nat.Prime 401 := by norm_num1
private lemma cert_409 : Nat.Prime 409 := by norm_num1
private lemma cert_421 : Nat.Prime 421 := by norm_num1
private lemma cert_433 : Nat.Prime 433 := by norm_num1
private lemma cert_439 : Nat.Prime 439 := by norm_num1
private lemma cert_443 : Nat.Prime 443 := by norm_num1
private lemma cert_449 : Nat.Prime 449 := by norm_num1
private lemma cert_457 : Nat.Prime 457 := by norm_num1
private lemma cert_461 : Nat.Prime 461 := by norm_num1
private lemma cert_463 : Nat.Prime 463 := by norm_num1
private lemma cert_467 : Nat.Prime 467 := by norm_num1
private lemma cert_487 : Nat.Prime 487 := by norm_num1
private lemma cert_491 : Nat.Prime 491 := by norm_num1
private lemma cert_499 : Nat.Prime 499 := by norm_num1
private lemma cert_503 : Nat.Prime 503 := by norm_num1
private lemma cert_509 : Nat.Prime 509 := by norm_num1
private lemma cert_521 : Nat.Prime 521 := by norm_num1
private lemma cert_523 : Nat.Prime 523 := by norm_num1
private lemma cert_541 : Nat.Prime 541 := by norm_num1
private lemma cert_547 : Nat.Prime 547 := by norm_num1
private lemma cert_557 : Nat.Prime 557 := by norm_num1
private lemma cert_563 : Nat.Prime 563 := by norm_num1
private lemma cert_569 : Nat.Prime 569 := by norm_num1
private lemma cert_587 : Nat.Prime 587 := by norm_num1
private lemma cert_593 : Nat.Prime 593 := by norm_num1
private lemma cert_599 : Nat.Prime 599 := by norm_num1
private lemma cert_601 : Nat.Prime 601 := by norm_num1
private lemma cert_607 : Nat.Prime 607 := by norm_num1
private lemma cert_613 : Nat.Prime 613 := by norm_num1
private lemma cert_617 : Nat.Prime 617 := by norm_num1
private lemma cert_647 : Nat.Prime 647 := by norm_num1
private lemma cert_653 : Nat.Prime 653 := by norm_num1
private lemma cert_661 : Nat.Prime 661 := by norm_num1
private lemma cert_673 : Nat.Prime 673 := by norm_num1
private lemma cert_677 : Nat.Prime 677 := by norm_num1
private lemma cert_683 : Nat.Prime 683 := by norm_num1
private lemma cert_691 : Nat.Prime 691 := by norm_num1
private lemma cert_701 : Nat.Prime 701 := by norm_num1
private lemma cert_709 : Nat.Prime 709 := by norm_num1
private lemma cert_727 : Nat.Prime 727 := by norm_num1
private lemma cert_733 : Nat.Prime 733 := by norm_num1
private lemma cert_739 : Nat.Prime 739 := by norm_num1
private lemma cert_743 : Nat.Prime 743 := by norm_num1
private lemma cert_761 : Nat.Prime 761 := by norm_num1
private lemma cert_797 : Nat.Prime 797 := by norm_num1
private lemma cert_829 : Nat.Prime 829 := by norm_num1
private lemma cert_853 : Nat.Prime 853 := by norm_num1
private lemma cert_857 : Nat.Prime 857 := by norm_num1
private lemma cert_859 : Nat.Prime 859 := by norm_num1
private lemma cert_863 : Nat.Prime 863 := by norm_num1
private lemma cert_881 : Nat.Prime 881 := by norm_num1
private lemma cert_953 : Nat.Prime 953 := by norm_num1
private lemma cert_983 : Nat.Prime 983 := by norm_num1
private lemma cert_1013 : Nat.Prime 1013 := by norm_num1
private lemma cert_1019 : Nat.Prime 1019 := by norm_num1
private lemma cert_1039 : Nat.Prime 1039 := by norm_num1
private lemma cert_1051 : Nat.Prime 1051 := by norm_num1
private lemma cert_1061 : Nat.Prime 1061 := by norm_num1
private lemma cert_1063 : Nat.Prime 1063 := by norm_num1
private lemma cert_1109 : Nat.Prime 1109 := by norm_num1
private lemma cert_1123 : Nat.Prime 1123 := by norm_num1
private lemma cert_1129 : Nat.Prime 1129 := by norm_num1
private lemma cert_1151 : Nat.Prime 1151 := by norm_num1
private lemma cert_1181 : Nat.Prime 1181 := by norm_num1
private lemma cert_1187 : Nat.Prime 1187 := by norm_num1
private lemma cert_1201 : Nat.Prime 1201 := by norm_num1
private lemma cert_1213 : Nat.Prime 1213 := by norm_num1
private lemma cert_1237 : Nat.Prime 1237 := by norm_num1
private lemma cert_1279 : Nat.Prime 1279 := by norm_num1
private lemma cert_1283 : Nat.Prime 1283 := by norm_num1
private lemma cert_1297 : Nat.Prime 1297 := by norm_num1
private lemma cert_1301 : Nat.Prime 1301 := by norm_num1
private lemma cert_1307 : Nat.Prime 1307 := by norm_num1
private lemma cert_1367 : Nat.Prime 1367 := by norm_num1
private lemma cert_1399 : Nat.Prime 1399 := by norm_num1
private lemma cert_1409 : Nat.Prime 1409 := by norm_num1
private lemma cert_1429 : Nat.Prime 1429 := by norm_num1
private lemma cert_1439 : Nat.Prime 1439 := by norm_num1
private lemma cert_1447 : Nat.Prime 1447 := by norm_num1
private lemma cert_1453 : Nat.Prime 1453 := by norm_num1
private lemma cert_1459 : Nat.Prime 1459 := by norm_num1
private lemma cert_1499 : Nat.Prime 1499 := by norm_num1
private lemma cert_1543 : Nat.Prime 1543 := by norm_num1
private lemma cert_1549 : Nat.Prime 1549 := by norm_num1
private lemma cert_1553 : Nat.Prime 1553 := by norm_num1
private lemma cert_1559 : Nat.Prime 1559 := by norm_num1
private lemma cert_1567 : Nat.Prime 1567 := by norm_num1
private lemma cert_1571 : Nat.Prime 1571 := by norm_num1
private lemma cert_1579 : Nat.Prime 1579 := by norm_num1
private lemma cert_1621 : Nat.Prime 1621 := by norm_num1
private lemma cert_1637 : Nat.Prime 1637 := by norm_num1
private lemma cert_1657 : Nat.Prime 1657 := by norm_num1
private lemma cert_1663 : Nat.Prime 1663 := by norm_num1
private lemma cert_1667 : Nat.Prime 1667 := by norm_num1
private lemma cert_1709 : Nat.Prime 1709 := by norm_num1
private lemma cert_1723 : Nat.Prime 1723 := by norm_num1
private lemma cert_1741 : Nat.Prime 1741 := by norm_num1
private lemma cert_1789 : Nat.Prime 1789 := by norm_num1
private lemma cert_1801 : Nat.Prime 1801 := by norm_num1
private lemma cert_1823 : Nat.Prime 1823 := by norm_num1
private lemma cert_1877 : Nat.Prime 1877 := by norm_num1
private lemma cert_1879 : Nat.Prime 1879 := by norm_num1
private lemma cert_1973 : Nat.Prime 1973 := by norm_num1
private lemma cert_1999 : Nat.Prime 1999 := by norm_num1
private lemma cert_2003 : Nat.Prime 2003 := by norm_num1
private lemma cert_2017 : Nat.Prime 2017 := by norm_num1
private lemma cert_2083 : Nat.Prime 2083 := by norm_num1
private lemma cert_2089 : Nat.Prime 2089 := by norm_num1
private lemma cert_2141 : Nat.Prime 2141 := by norm_num1
private lemma cert_2203 : Nat.Prime 2203 := by norm_num1
private lemma cert_2221 : Nat.Prime 2221 := by norm_num1
private lemma cert_2267 : Nat.Prime 2267 := by norm_num1
private lemma cert_2333 : Nat.Prime 2333 := by norm_num1
private lemma cert_2347 : Nat.Prime 2347 := by norm_num1
private lemma cert_2351 : Nat.Prime 2351 := by norm_num1
private lemma cert_2357 : Nat.Prime 2357 := by norm_num1
private lemma cert_2371 : Nat.Prime 2371 := by norm_num1
private lemma cert_2521 : Nat.Prime 2521 := by norm_num1
private lemma cert_2539 : Nat.Prime 2539 := by norm_num1
private lemma cert_2593 : Nat.Prime 2593 := by norm_num1
private lemma cert_2677 : Nat.Prime 2677 := by norm_num1
private lemma cert_2693 : Nat.Prime 2693 := by norm_num1
private lemma cert_2707 : Nat.Prime 2707 := by norm_num1
private lemma cert_2719 : Nat.Prime 2719 := by norm_num1
private lemma cert_2749 : Nat.Prime 2749 := by norm_num1
private lemma cert_2819 : Nat.Prime 2819 := by norm_num1
private lemma cert_2833 : Nat.Prime 2833 := by norm_num1
private lemma cert_2857 : Nat.Prime 2857 := by norm_num1
private lemma cert_2969 : Nat.Prime 2969 := by norm_num1
private lemma cert_2999 : Nat.Prime 2999 := by norm_num1
private lemma cert_3001 : Nat.Prime 3001 := by norm_num1
private lemma cert_3041 : Nat.Prime 3041 := by norm_num1
private lemma cert_3061 : Nat.Prime 3061 := by norm_num1
private lemma cert_3079 : Nat.Prime 3079 := by norm_num1
private lemma cert_3089 : Nat.Prime 3089 := by norm_num1
private lemma cert_3271 : Nat.Prime 3271 := by norm_num1
private lemma cert_3323 : Nat.Prime 3323 := by norm_num1
private lemma cert_3463 : Nat.Prime 3463 := by norm_num1
private lemma cert_3469 : Nat.Prime 3469 := by norm_num1
private lemma cert_3499 : Nat.Prime 3499 := by norm_num1
private lemma cert_3527 : Nat.Prime 3527 := by norm_num1
private lemma cert_3529 : Nat.Prime 3529 := by norm_num1
private lemma cert_3547 : Nat.Prime 3547 := by norm_num1
private lemma cert_3557 : Nat.Prime 3557 := by norm_num1
private lemma cert_3631 : Nat.Prime 3631 := by norm_num1
private lemma cert_3637 : Nat.Prime 3637 := by norm_num1
private lemma cert_3691 : Nat.Prime 3691 := by norm_num1
private lemma cert_3793 : Nat.Prime 3793 := by norm_num1
private lemma cert_3803 : Nat.Prime 3803 := by norm_num1
private lemma cert_3833 : Nat.Prime 3833 := by norm_num1
private lemma cert_3853 : Nat.Prime 3853 := by norm_num1
private lemma cert_3907 : Nat.Prime 3907 := by norm_num1
private lemma cert_3919 : Nat.Prime 3919 := by norm_num1
private lemma cert_3943 : Nat.Prime 3943 := by norm_num1
private lemma cert_4019 : Nat.Prime 4019 := by norm_num1
private lemma cert_4051 : Nat.Prime 4051 := by norm_num1
private lemma cert_4073 : Nat.Prime 4073 := by norm_num1
private lemma cert_4079 : Nat.Prime 4079 := by norm_num1
private lemma cert_4201 : Nat.Prime 4201 := by norm_num1
private lemma cert_4219 : Nat.Prime 4219 := by norm_num1
private lemma cert_4229 : Nat.Prime 4229 := by norm_num1
private lemma cert_4261 : Nat.Prime 4261 := by norm_num1
private lemma cert_4349 : Nat.Prime 4349 := by norm_num1
private lemma cert_4363 : Nat.Prime 4363 := by norm_num1
private lemma cert_4373 : Nat.Prime 4373 := by norm_num1
private lemma cert_4397 : Nat.Prime 4397 := by norm_num1
private lemma cert_4451 : Nat.Prime 4451 := by norm_num1
private lemma cert_4519 : Nat.Prime 4519 := by norm_num1
private lemma cert_4643 : Nat.Prime 4643 := by norm_num1
private lemma cert_4673 : Nat.Prime 4673 := by norm_num1
private lemma cert_4783 : Nat.Prime 4783 := by norm_num1
private lemma cert_4813 : Nat.Prime 4813 := by norm_num1
private lemma cert_4861 : Nat.Prime 4861 := by norm_num1
private lemma cert_4909 : Nat.Prime 4909 := by norm_num1
private lemma cert_4919 : Nat.Prime 4919 := by norm_num1
private lemma cert_5009 : Nat.Prime 5009 := by norm_num1
private lemma cert_5023 : Nat.Prime 5023 := by norm_num1
private lemma cert_5039 : Nat.Prime 5039 := by norm_num1
private lemma cert_5077 : Nat.Prime 5077 := by norm_num1
private lemma cert_5081 : Nat.Prime 5081 := by norm_num1
private lemma cert_5087 : Nat.Prime 5087 := by norm_num1
private lemma cert_5147 : Nat.Prime 5147 := by norm_num1
private lemma cert_5179 : Nat.Prime 5179 := by norm_num1
private lemma cert_5227 : Nat.Prime 5227 := by norm_num1
private lemma cert_5413 : Nat.Prime 5413 := by norm_num1
private lemma cert_5471 : Nat.Prime 5471 := by norm_num1
private lemma cert_5507 : Nat.Prime 5507 := by norm_num1
private lemma cert_5801 : Nat.Prime 5801 := by norm_num1
private lemma cert_5869 : Nat.Prime 5869 := by norm_num1
private lemma cert_5923 : Nat.Prime 5923 := by norm_num1
private lemma cert_6053 : Nat.Prime 6053 := by norm_num1
private lemma cert_6089 : Nat.Prime 6089 := by norm_num1
private lemma cert_6133 : Nat.Prime 6133 := by norm_num1
private lemma cert_6389 : Nat.Prime 6389 := by norm_num1
private lemma cert_6397 : Nat.Prime 6397 := by norm_num1
private lemma cert_6469 : Nat.Prime 6469 := by norm_num1
private lemma cert_6691 : Nat.Prime 6691 := by norm_num1
private lemma cert_6737 : Nat.Prime 6737 := by norm_num1
private lemma cert_6871 : Nat.Prime 6871 := by norm_num1
private lemma cert_6971 : Nat.Prime 6971 := by norm_num1
private lemma cert_7019 : Nat.Prime 7019 := by norm_num1
private lemma cert_7151 : Nat.Prime 7151 := by norm_num1
private lemma cert_7477 : Nat.Prime 7477 := by norm_num1
private lemma cert_7727 : Nat.Prime 7727 := by norm_num1
private lemma cert_7789 : Nat.Prime 7789 := by norm_num1
private lemma cert_7817 : Nat.Prime 7817 := by norm_num1
private lemma cert_7853 : Nat.Prime 7853 := by norm_num1
private lemma cert_7937 : Nat.Prime 7937 := by norm_num1
private lemma cert_8287 : Nat.Prime 8287 := by norm_num1
private lemma cert_8467 : Nat.Prime 8467 := by norm_num1
private lemma cert_8521 : Nat.Prime 8521 := by norm_num1
private lemma cert_8623 : Nat.Prime 8623 := by norm_num1
private lemma cert_8831 : Nat.Prime 8831 := by norm_num1
private lemma cert_8849 : Nat.Prime 8849 := by norm_num1
private lemma cert_8933 : Nat.Prime 8933 := by norm_num1
private lemma cert_8941 : Nat.Prime 8941 := by norm_num1
private lemma cert_9091 : Nat.Prime 9091 := by norm_num1
private lemma cert_9137 : Nat.Prime 9137 := by norm_num1
private lemma cert_9187 : Nat.Prime 9187 := by norm_num1
private lemma cert_9241 : Nat.Prime 9241 := by norm_num1
private lemma cert_9649 : Nat.Prime 9649 := by norm_num1
private lemma cert_9857 : Nat.Prime 9857 := by norm_num1
private lemma cert_10061 : Nat.Prime 10061 := by norm_num1
private lemma cert_10093 : Nat.Prime 10093 := by norm_num1
private lemma cert_10427 : Nat.Prime 10427 := by norm_num1
private lemma cert_10733 : Nat.Prime 10733 := by norm_num1
private lemma cert_10753 : Nat.Prime 10753 := by norm_num1
private lemma cert_10789 : Nat.Prime 10789 := by norm_num1
private lemma cert_10883 : Nat.Prime 10883 := by norm_num1
private lemma cert_10909 : Nat.Prime 10909 := by norm_num1
private lemma cert_10987 : Nat.Prime 10987 := by norm_num1
private lemma cert_11119 : Nat.Prime 11119 := by norm_num1
private lemma cert_11159 : Nat.Prime 11159 := by norm_num1
private lemma cert_11177 : Nat.Prime 11177 := by norm_num1
private lemma cert_11443 : Nat.Prime 11443 := by norm_num1
private lemma cert_11503 : Nat.Prime 11503 := by norm_num1
private lemma cert_11801 : Nat.Prime 11801 := by norm_num1
private lemma cert_11897 : Nat.Prime 11897 := by norm_num1
private lemma cert_12109 : Nat.Prime 12109 := by norm_num1
private lemma cert_12473 : Nat.Prime 12473 := by norm_num1
private lemma cert_12511 : Nat.Prime 12511 := by norm_num1
private lemma cert_12611 : Nat.Prime 12611 := by norm_num1
private lemma cert_12739 : Nat.Prime 12739 := by norm_num1
private lemma cert_12763 : Nat.Prime 12763 := by norm_num1
private lemma cert_13127 : Nat.Prime 13127 := by norm_num1
private lemma cert_13337 : Nat.Prime 13337 := by norm_num1
private lemma cert_13411 : Nat.Prime 13411 := by norm_num1
private lemma cert_13619 : Nat.Prime 13619 := by norm_num1
private lemma cert_13879 : Nat.Prime 13879 := by norm_num1
private lemma cert_13963 : Nat.Prime 13963 := by norm_num1
private lemma cert_14033 : Nat.Prime 14033 := by norm_num1
private lemma cert_14327 : Nat.Prime 14327 := by norm_num1
private lemma cert_14561 : Nat.Prime 14561 := by norm_num1
private lemma cert_15121 : Nat.Prime 15121 := by norm_num1
private lemma cert_15427 : Nat.Prime 15427 := by norm_num1
private lemma cert_15497 : Nat.Prime 15497 := by norm_num1
private lemma cert_15671 : Nat.Prime 15671 := by norm_num1
private lemma cert_15803 : Nat.Prime 15803 := by norm_num1
private lemma cert_15817 : Nat.Prime 15817 := by norm_num1
private lemma cert_16001 : Nat.Prime 16001 := by norm_num1
private lemma cert_16061 : Nat.Prime 16061 := by norm_num1
private lemma cert_16333 : Nat.Prime 16333 := by norm_num1
private lemma cert_16741 : Nat.Prime 16741 := by norm_num1
private lemma cert_16759 : Nat.Prime 16759 := by norm_num1
private lemma cert_16763 : Nat.Prime 16763 := by norm_num1
private lemma cert_16937 : Nat.Prime 16937 := by norm_num1
private lemma cert_17737 : Nat.Prime 17737 := by norm_num1
private lemma cert_17891 : Nat.Prime 17891 := by norm_num1
private lemma cert_18169 : Nat.Prime 18169 := by norm_num1
private lemma cert_18341 : Nat.Prime 18341 := by norm_num1
private lemma cert_18541 : Nat.Prime 18541 := by norm_num1
private lemma cert_18797 : Nat.Prime 18797 := by norm_num1
private lemma cert_19429 : Nat.Prime 19429 := by norm_num1
private lemma cert_19469 : Nat.Prime 19469 := by norm_num1
private lemma cert_19507 : Nat.Prime 19507 := by norm_num1
private lemma cert_19961 : Nat.Prime 19961 := by norm_num1
private lemma cert_20173 : Nat.Prime 20173 := by norm_num1
private lemma cert_20959 : Nat.Prime 20959 := by norm_num1
private lemma cert_20983 : Nat.Prime 20983 := by norm_num1
private lemma cert_21211 : Nat.Prime 21211 := by norm_num1
private lemma cert_21673 : Nat.Prime 21673 := by norm_num1
private lemma cert_22157 : Nat.Prime 22157 := by norm_num1
private lemma cert_22273 : Nat.Prime 22273 := by norm_num1
private lemma cert_22409 : Nat.Prime 22409 := by norm_num1
private lemma cert_23227 : Nat.Prime 23227 := by norm_num1
private lemma cert_23333 : Nat.Prime 23333 := by norm_num1
private lemma cert_24697 : Nat.Prime 24697 := by norm_num1
private lemma cert_25013 : Nat.Prime 25013 := by norm_num1
private lemma cert_25243 : Nat.Prime 25243 := by norm_num1
private lemma cert_25373 : Nat.Prime 25373 := by norm_num1
private lemma cert_26237 : Nat.Prime 26237 := by norm_num1
private lemma cert_27107 : Nat.Prime 27107 := by norm_num1
private lemma cert_27241 : Nat.Prime 27241 := by norm_num1
private lemma cert_27271 : Nat.Prime 27271 := by norm_num1
private lemma cert_27823 : Nat.Prime 27823 := by norm_num1
private lemma cert_28409 : Nat.Prime 28409 := by norm_num1
private lemma cert_29363 : Nat.Prime 29363 := by norm_num1
private lemma cert_29759 : Nat.Prime 29759 := by norm_num1
private lemma cert_29837 : Nat.Prime 29837 := by norm_num1
private lemma cert_30853 : Nat.Prime 30853 := by norm_num1
private lemma cert_30911 : Nat.Prime 30911 := by norm_num1
private lemma cert_31357 : Nat.Prime 31357 := by norm_num1
private lemma cert_31799 : Nat.Prime 31799 := by norm_num1
private lemma cert_31907 : Nat.Prime 31907 := by norm_num1
private lemma cert_32467 : Nat.Prime 32467 := by norm_num1
private lemma cert_32719 : Nat.Prime 32719 := by norm_num1
private lemma cert_33191 : Nat.Prime 33191 := by norm_num1
private lemma cert_34267 : Nat.Prime 34267 := by norm_num1
private lemma cert_35461 : Nat.Prime 35461 := by norm_num1
private lemma cert_35533 : Nat.Prime 35533 := by norm_num1
private lemma cert_35617 : Nat.Prime 35617 := by norm_num1
private lemma cert_36299 : Nat.Prime 36299 := by norm_num1
private lemma cert_36319 : Nat.Prime 36319 := by norm_num1
private lemma cert_36931 : Nat.Prime 36931 := by norm_num1
private lemma cert_37489 : Nat.Prime 37489 := by norm_num1
private lemma cert_37619 : Nat.Prime 37619 := by norm_num1
private lemma cert_38303 : Nat.Prime 38303 := by norm_num1
private lemma cert_38327 : Nat.Prime 38327 := by norm_num1
private lemma cert_39163 : Nat.Prime 39163 := by norm_num1
private lemma cert_40153 : Nat.Prime 40153 := by norm_num1
private lemma cert_40847 : Nat.Prime 40847 := by norm_num1
private lemma cert_42697 : Nat.Prime 42697 := by norm_num1
private lemma cert_42829 : Nat.Prime 42829 := by norm_num1
private lemma cert_43133 : Nat.Prime 43133 := by norm_num1
private lemma cert_43963 : Nat.Prime 43963 := by norm_num1
private lemma cert_46153 : Nat.Prime 46153 := by norm_num1
private lemma cert_46643 : Nat.Prime 46643 := by norm_num1
private lemma cert_46811 : Nat.Prime 46811 := by norm_num1
private lemma cert_47059 : Nat.Prime 47059 := by norm_num1
private lemma cert_47533 : Nat.Prime 47533 := by norm_num1
private lemma cert_49009 : Nat.Prime 49009 := by norm_num1
private lemma cert_49177 : Nat.Prime 49177 := by norm_num1
private lemma cert_49459 : Nat.Prime 49459 := by norm_num1
private lemma cert_49537 : Nat.Prime 49537 := by norm_num1
private lemma cert_51637 : Nat.Prime 51637 := by norm_num1
private lemma cert_51991 : Nat.Prime 51991 := by norm_num1
private lemma cert_52673 : Nat.Prime 52673 := by norm_num1
private lemma cert_52889 : Nat.Prime 52889 := by norm_num1
private lemma cert_54449 : Nat.Prime 54449 := by norm_num1
private lemma cert_54577 : Nat.Prime 54577 := by norm_num1
private lemma cert_54959 : Nat.Prime 54959 := by norm_num1
private lemma cert_56009 : Nat.Prime 56009 := by norm_num1
private lemma cert_56209 : Nat.Prime 56209 := by norm_num1
private lemma cert_56923 : Nat.Prime 56923 := by norm_num1
private lemma cert_57191 : Nat.Prime 57191 := by norm_num1
private lemma cert_58901 : Nat.Prime 58901 := by norm_num1
private lemma cert_59453 : Nat.Prime 59453 := by norm_num1
private lemma cert_60149 : Nat.Prime 60149 := by norm_num1
private lemma cert_61051 : Nat.Prime 61051 := by norm_num1
private lemma cert_61703 : Nat.Prime 61703 := by norm_num1
private lemma cert_62213 : Nat.Prime 62213 := by norm_num1
private lemma cert_63463 : Nat.Prime 63463 := by norm_num1
private lemma cert_65543 : Nat.Prime 65543 := by norm_num1
private lemma cert_67049 : Nat.Prime 67049 := by norm_num1
private lemma cert_67349 : Nat.Prime 67349 := by norm_num1
private lemma cert_67801 : Nat.Prime 67801 := by norm_num1
private lemma cert_68491 : Nat.Prime 68491 := by norm_num1
private lemma cert_70657 : Nat.Prime 70657 := by norm_num1
private lemma cert_73517 : Nat.Prime 73517 := by norm_num1
private lemma cert_74897 : Nat.Prime 74897 := by norm_num1
private lemma cert_75149 : Nat.Prime 75149 := by norm_num1
private lemma cert_75787 : Nat.Prime 75787 := by norm_num1
private lemma cert_78593 : Nat.Prime 78593 := by norm_num1
private lemma cert_80863 : Nat.Prime 80863 := by norm_num1
private lemma cert_80909 : Nat.Prime 80909 := by norm_num1
private lemma cert_82031 : Nat.Prime 82031 := by norm_num1
private lemma cert_85607 : Nat.Prime 85607 := by norm_num1
private lemma cert_85733 : Nat.Prime 85733 := by norm_num1
private lemma cert_90911 : Nat.Prime 90911 := by norm_num1
private lemma cert_92111 : Nat.Prime 92111 := by norm_num1
private lemma cert_94007 : Nat.Prime 94007 := by norm_num1
private lemma cert_95971 : Nat.Prime 95971 := by norm_num1
private lemma cert_97169 : Nat.Prime 97169 := by norm_num1
private lemma cert_100559 : Nat.Prime 100559 := by
  apply prime_certificate 100559 7 [(2,1,100558),(137,1,19408),(367,1,32031)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_137
  · exact cert_367
private lemma cert_101089 : Nat.Prime 101089 := by
  apply prime_certificate 101089 31 [(2,5,101088),(3,5,41592),(13,1,33370)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
private lemma cert_102433 : Nat.Prime 102433 := by
  apply prime_certificate 102433 5 [(2,5,102432),(3,1,94204),(11,1,100587),(97,1,62513)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_97
private lemma cert_104953 : Nat.Prime 104953 := by
  apply prime_certificate 104953 5 [(2,3,104952),(3,1,42999),(4373,1,5986)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4373
private lemma cert_108179 : Nat.Prime 108179 := by
  apply prime_certificate 108179 2 [(2,1,108178),(7,1,83322),(7727,1,16384)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_7727
private lemma cert_109073 : Nat.Prime 109073 := by
  apply prime_certificate 109073 3 [(2,4,109072),(17,1,63726),(401,1,43727)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_401
private lemma cert_112019 : Nat.Prime 112019 := by
  apply prime_certificate 112019 2 [(2,1,112018),(56009,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_56009
private lemma cert_112153 : Nat.Prime 112153 := by
  apply prime_certificate 112153 7 [(2,3,112152),(3,1,33734),(4673,1,76592)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4673
private lemma cert_113149 : Nat.Prime 113149 := by
  apply prime_certificate 113149 10 [(2,2,113148),(3,2,109328),(7,1,72529),(449,1,64242)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_449
private lemma cert_114031 : Nat.Prime 114031 := by
  apply prime_certificate 114031 6 [(2,1,114030),(3,2,103368),(5,1,14940),(7,1,8067),(181,1,71830)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_181
private lemma cert_115727 : Nat.Prime 115727 := by
  apply prime_certificate 115727 10 [(2,1,115726),(13,1,83237),(4451,1,85084)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_4451
private lemma cert_116107 : Nat.Prime 116107 := by
  apply prime_certificate 116107 2 [(2,1,116106),(3,1,31246),(37,1,24779),(523,1,55990)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_523
private lemma cert_120299 : Nat.Prime 120299 := by
  apply prime_certificate 120299 2 [(2,1,120298),(60149,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_60149
private lemma cert_121139 : Nat.Prime 121139 := by
  apply prime_certificate 121139 2 [(2,1,121138),(37,1,33776),(1637,1,115983)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_1637
private lemma cert_128861 : Nat.Prime 128861 := by
  apply prime_certificate 128861 3 [(2,2,128860),(5,1,57915),(17,1,64051),(379,1,107128)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_379
private lemma cert_131611 : Nat.Prime 131611 := by
  apply prime_certificate 131611 2 [(2,1,131610),(3,1,42880),(5,1,18244),(41,1,48841),(107,1,53608)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_41
  · exact cert_107
private lemma cert_133261 : Nat.Prime 133261 := by
  apply prime_certificate 133261 30 [(2,2,133260),(3,1,113906),(5,1,22121),(2221,1,103645)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_2221
private lemma cert_144409 : Nat.Prime 144409 := by
  apply prime_certificate 144409 13 [(2,3,144408),(3,1,13526),(11,1,28364),(547,1,116582)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_547
private lemma cert_146743 : Nat.Prime 146743 := by
  apply prime_certificate 146743 3 [(2,1,146742),(3,1,88248),(37,1,133573),(661,1,33895)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_661
private lemma cert_160243 : Nat.Prime 160243 := by
  apply prime_certificate 160243 14 [(2,1,160242),(3,1,97948),(17,1,94007),(1571,1,54418)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_1571
private lemma cert_164429 : Nat.Prime 164429 := by
  apply prime_certificate 164429 7 [(2,2,164428),(11,1,41770),(37,1,112317),(101,1,78888)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_37
  · exact cert_101
private lemma cert_165367 : Nat.Prime 165367 := by
  apply prime_certificate 165367 3 [(2,1,165366),(3,2,87651),(9187,1,130975)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_9187
private lemma cert_166667 : Nat.Prime 166667 := by
  apply prime_certificate 166667 2 [(2,1,166666),(167,1,74933),(499,1,80229)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_167
  · exact cert_499
private lemma cert_166871 : Nat.Prime 166871 := by
  apply prime_certificate 166871 43 [(2,1,166870),(5,1,116153),(11,1,33129),(37,1,160302),(41,1,123503)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_37
  · exact cert_41
private lemma cert_170047 : Nat.Prime 170047 := by
  apply prime_certificate 170047 5 [(2,1,170046),(3,3,148927),(47,1,152139),(67,1,25808)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_47
  · exact cert_67
private lemma cert_172619 : Nat.Prime 172619 := by
  apply prime_certificate 172619 2 [(2,1,172618),(17,1,1272),(5077,1,135828)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_5077
private lemma cert_177127 : Nat.Prime 177127 := by
  apply prime_certificate 177127 5 [(2,1,177126),(3,1,117713),(53,1,145849),(557,1,2705)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_53
  · exact cert_557
private lemma cert_180317 : Nat.Prime 180317 := by
  apply prime_certificate 180317 2 [(2,2,180316),(61,1,2901),(739,1,27496)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_61
  · exact cert_739
private lemma cert_191671 : Nat.Prime 191671 := by
  apply prime_certificate 191671 23 [(2,1,191670),(3,1,106308),(5,1,111103),(6389,1,128440)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_6389
private lemma cert_196663 : Nat.Prime 196663 := by
  apply prime_certificate 196663 3 [(2,1,196662),(3,1,180435),(73,1,169645),(449,1,54039)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_73
  · exact cert_449
private lemma cert_199999 : Nat.Prime 199999 := by
  apply prime_certificate 199999 3 [(2,1,199998),(3,2,110537),(41,1,187047),(271,1,189085)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_41
  · exact cert_271
private lemma cert_201119 : Nat.Prime 201119 := by
  apply prime_certificate 201119 7 [(2,1,201118),(100559,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_100559
private lemma cert_207869 : Nat.Prime 207869 := by
  apply prime_certificate 207869 2 [(2,2,207868),(157,1,42220),(331,1,65606)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_157
  · exact cert_331
private lemma cert_217027 : Nat.Prime 217027 := by
  apply prime_certificate 217027 2 [(2,1,217026),(3,3,134648),(4019,1,100997)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4019
private lemma cert_221587 : Nat.Prime 221587 := by
  apply prime_certificate 221587 3 [(2,1,221586),(3,1,78179),(36931,1,729)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_36931
private lemma cert_221723 : Nat.Prime 221723 := by
  apply prime_certificate 221723 2 [(2,1,221722),(59,1,94257),(1879,1,60726)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_59
  · exact cert_1879
private lemma cert_232259 : Nat.Prime 232259 := by
  apply prime_certificate 232259 2 [(2,1,232258),(13,1,30725),(8933,1,218272)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_8933
private lemma cert_238759 : Nat.Prime 238759 := by
  apply prime_certificate 238759 6 [(2,1,238758),(3,1,18328),(13,1,98624),(3061,1,193824)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_3061
private lemma cert_241567 : Nat.Prime 241567 := by
  apply prime_certificate 241567 5 [(2,1,241566),(3,1,4368),(13,1,186296),(19,1,52582),(163,1,87229)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_19
  · exact cert_163
private lemma cert_251197 : Nat.Prime 251197 := by
  apply prime_certificate 251197 2 [(2,2,251196),(3,1,132822),(11,2,153338),(173,1,108141)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_173
private lemma cert_252431 : Nat.Prime 252431 := by
  apply prime_certificate 252431 7 [(2,1,252430),(5,1,110487),(25243,1,4960)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_25243
private lemma cert_262909 : Nat.Prime 262909 := by
  apply prime_certificate 262909 18 [(2,2,262908),(3,2,179956),(67,1,102470),(109,1,184788)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_67
  · exact cert_109
private lemma cert_266051 : Nat.Prime 266051 := by
  apply prime_certificate 266051 2 [(2,1,266050),(5,2,165330),(17,1,36901),(313,1,222040)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_313
private lemma cert_266333 : Nat.Prime 266333 := by
  apply prime_certificate 266333 2 [(2,2,266332),(11,1,246600),(6053,1,244198)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_6053
private lemma cert_267857 : Nat.Prime 267857 := by
  apply prime_certificate 267857 3 [(2,4,267856),(16741,1,189601)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_16741
private lemma cert_270749 : Nat.Prime 270749 := by
  apply prime_certificate 270749 2 [(2,2,270748),(113,1,131367),(599,1,103954)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_113
  · exact cert_599
private lemma cert_285767 : Nat.Prime 285767 := by
  apply prime_certificate 285767 5 [(2,1,285766),(13,1,158915),(29,1,125195),(379,1,159702)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_29
  · exact cert_379
private lemma cert_290393 : Nat.Prime 290393 := by
  apply prime_certificate 290393 3 [(2,3,290392),(36299,1,6561)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_36299
private lemma cert_294149 : Nat.Prime 294149 := by
  apply prime_certificate 294149 2 [(2,2,294148),(151,1,187560),(487,1,262919)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_151
  · exact cert_487
private lemma cert_304979 : Nat.Prime 304979 := by
  apply prime_certificate 304979 6 [(2,1,304978),(31,1,167925),(4919,1,270706)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_4919
private lemma cert_310559 : Nat.Prime 310559 := by
  apply prime_certificate 310559 7 [(2,1,310558),(31,1,282339),(5009,1,217370)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_5009
private lemma cert_325379 : Nat.Prime 325379 := by
  apply prime_certificate 325379 2 [(2,1,325378),(37,1,166980),(4397,1,204909)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_4397
private lemma cert_333667 : Nat.Prime 333667 := by
  apply prime_certificate 333667 2 [(2,1,333666),(3,3,332666),(37,1,204267),(167,1,31315)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_167
private lemma cert_341303 : Nat.Prime 341303 := by
  apply prime_certificate 341303 5 [(2,1,341302),(13,1,96365),(13127,1,147756)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_13127
private lemma cert_343583 : Nat.Prime 343583 := by
  apply prime_certificate 343583 5 [(2,1,343582),(37,1,86332),(4643,1,135112)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_4643
private lemma cert_343817 : Nat.Prime 343817 := by
  apply prime_certificate 343817 3 [(2,3,343816),(11,1,184435),(3907,1,70013)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_3907
private lemma cert_346763 : Nat.Prime 346763 := by
  apply prime_certificate 346763 2 [(2,1,346762),(13,1,314724),(13337,1,183605)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_13337
private lemma cert_374761 : Nat.Prime 374761 := by
  apply prime_certificate 374761 47 [(2,3,374760),(3,3,180380),(5,1,352482),(347,1,350208)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_347
private lemma cert_382747 : Nat.Prime 382747 := by
  apply prime_certificate 382747 12 [(2,1,382746),(3,1,315739),(7,1,310729),(13,1,39213),(701,1,36233)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_13
  · exact cert_701
private lemma cert_412831 : Nat.Prime 412831 := by
  apply prime_certificate 412831 3 [(2,1,412830),(3,3,170906),(5,1,208108),(11,1,284897),(139,1,225523)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_139
private lemma cert_427309 : Nat.Prime 427309 := by
  apply prime_certificate 427309 2 [(2,2,427308),(3,1,204988),(7,1,277649),(5087,1,288904)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_5087
private lemma cert_429007 : Nat.Prime 429007 := by
  apply prime_certificate 429007 3 [(2,1,429006),(3,1,393018),(127,1,161017),(563,1,17693)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_127
  · exact cert_563
private lemma cert_433673 : Nat.Prime 433673 := by
  apply prime_certificate 433673 3 [(2,3,433672),(151,1,112053),(359,1,187053)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_151
  · exact cert_359
private lemma cert_443089 : Nat.Prime 443089 := by
  apply prime_certificate 443089 7 [(2,4,443088),(3,2,10461),(17,1,30067),(181,1,112831)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_181
private lemma cert_445187 : Nat.Prime 445187 := by
  apply prime_certificate 445187 2 [(2,1,445186),(7,1,413825),(31799,1,16384)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_31799
private lemma cert_451901 : Nat.Prime 451901 := by
  apply prime_certificate 451901 2 [(2,2,451900),(5,2,131260),(4519,1,405384)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_4519
private lemma cert_468421 : Nat.Prime 468421 := by
  apply prime_certificate 468421 2 [(2,2,468420),(3,1,456312),(5,1,314993),(37,1,362579),(211,1,19624)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_37
  · exact cert_211
private lemma cert_477511 : Nat.Prime 477511 := by
  apply prime_certificate 477511 6 [(2,1,477510),(3,1,138654),(5,1,91936),(11,1,51429),(1447,1,31217)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_1447
private lemma cert_481837 : Nat.Prime 481837 := by
  apply prime_certificate 481837 2 [(2,2,481836),(3,1,73987),(40153,1,4096)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_40153
private lemma cert_497171 : Nat.Prime 497171 := by
  apply prime_certificate 497171 2 [(2,1,497170),(5,1,234048),(83,1,489741),(599,1,339457)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_83
  · exact cert_599
private lemma cert_507347 : Nat.Prime 507347 := by
  apply prime_certificate 507347 5 [(2,1,507346),(7,2,374899),(31,1,387359),(167,1,107231)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_31
  · exact cert_167
private lemma cert_508229 : Nat.Prime 508229 := by
  apply prime_certificate 508229 10 [(2,2,508228),(7,2,39281),(2593,1,310903)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_2593
private lemma cert_512101 : Nat.Prime 512101 := by
  apply prime_certificate 512101 6 [(2,2,512100),(3,2,206112),(5,2,268438),(569,1,152597)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_569
private lemma cert_550457 : Nat.Prime 550457 := by
  apply prime_certificate 550457 3 [(2,3,550456),(83,1,78083),(829,1,478212)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_83
  · exact cert_829
private lemma cert_580787 : Nat.Prime 580787 := by
  apply prime_certificate 580787 2 [(2,1,580786),(290393,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_290393
private lemma cert_650759 : Nat.Prime 650759 := by
  apply prime_certificate 650759 7 [(2,1,650758),(325379,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_325379
private lemma cert_664997 : Nat.Prime 664997 := by
  apply prime_certificate 664997 2 [(2,2,664996),(83,1,521332),(2003,1,68169)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_83
  · exact cert_2003
private lemma cert_672043 : Nat.Prime 672043 := by
  apply prime_certificate 672043 7 [(2,1,672042),(3,1,233531),(7,1,236256),(16001,1,211059)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_16001
private lemma cert_679123 : Nat.Prime 679123 := by
  apply prime_certificate 679123 3 [(2,1,679122),(3,2,145467),(29,1,110046),(1301,1,675529)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_1301
private lemma cert_723589 : Nat.Prime 723589 := by
  apply prime_certificate 723589 6 [(2,2,723588),(3,1,683699),(17,1,223818),(3547,1,364585)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_3547
private lemma cert_769091 : Nat.Prime 769091 := by
  apply prime_certificate 769091 2 [(2,1,769090),(5,1,189449),(7,1,745253),(10987,1,38078)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_10987
private lemma cert_816941 : Nat.Prime 816941 := by
  apply prime_certificate 816941 2 [(2,2,816940),(5,1,533220),(40847,1,231635)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_40847
private lemma cert_842857 : Nat.Prime 842857 := by
  apply prime_certificate 842857 5 [(2,3,842856),(3,1,690194),(7,1,348916),(29,1,509861),(173,1,415549)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_29
  · exact cert_173
private lemma cert_905491 : Nat.Prime 905491 := by
  apply prime_certificate 905491 2 [(2,1,905490),(3,2,124808),(5,1,86407),(10061,1,781494)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_10061
private lemma cert_926183 : Nat.Prime 926183 := by
  apply prime_certificate 926183 11 [(2,1,926182),(47,1,392794),(59,1,407671),(167,1,254889)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_47
  · exact cert_59
  · exact cert_167
private lemma cert_938537 : Nat.Prime 938537 := by
  apply prime_certificate 938537 3 [(2,3,938536),(17,1,473527),(67,1,594399),(103,1,590872)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_67
  · exact cert_103
private lemma cert_962237 : Nat.Prime 962237 := by
  apply prime_certificate 962237 2 [(2,2,962236),(11,1,640788),(19,1,499041),(1151,1,615803)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_19
  · exact cert_1151
private lemma cert_1001087 : Nat.Prime 1001087 := by
  apply prime_certificate 1001087 5 [(2,1,1001086),(317,1,465367),(1579,1,341433)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_317
  · exact cert_1579
private lemma cert_1021697 : Nat.Prime 1021697 := by
  apply prime_certificate 1021697 3 [(2,8,1021696),(13,1,303683),(307,1,310546)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_307
private lemma cert_1077233 : Nat.Prime 1077233 := by
  apply prime_certificate 1077233 3 [(2,4,1077232),(13,1,728885),(5179,1,528717)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_5179
private lemma cert_1096553 : Nat.Prime 1096553 := by
  apply prime_certificate 1096553 3 [(2,3,1096552),(113,1,854339),(1213,1,355407)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_113
  · exact cert_1213
private lemma cert_1100051 : Nat.Prime 1100051 := by
  apply prime_certificate 1100051 2 [(2,1,1100050),(5,2,961324),(7,2,1010959),(449,1,1073767)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_449
private lemma cert_1105333 : Nat.Prime 1105333 := by
  apply prime_certificate 1105333 5 [(2,2,1105332),(3,1,962268),(92111,1,967365)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_92111
private lemma cert_1133191 : Nat.Prime 1133191 := by
  apply prime_certificate 1133191 3 [(2,1,1133190),(3,4,577464),(5,1,141628),(1399,1,370985)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_1399
private lemma cert_1189061 : Nat.Prime 1189061 := by
  apply prime_certificate 1189061 2 [(2,2,1189060),(5,1,143813),(59453,1,1048576)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_59453
private lemma cert_1240387 : Nat.Prime 1240387 := by
  apply prime_certificate 1240387 2 [(2,1,1240386),(3,1,1191042),(7,2,1133478),(4219,1,285222)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_4219
private lemma cert_1245973 : Nat.Prime 1245973 := by
  apply prime_certificate 1245973 2 [(2,2,1245972),(3,1,1029070),(7,2,1226223),(13,1,1169720),(163,1,889533)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_13
  · exact cert_163
private lemma cert_1298027 : Nat.Prime 1298027 := by
  apply prime_certificate 1298027 2 [(2,1,1298026),(241,1,817698),(2693,1,980940)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_241
  · exact cert_2693
private lemma cert_1309397 : Nat.Prime 1309397 := by
  apply prime_certificate 1309397 2 [(2,2,1309396),(11,1,654515),(29759,1,10818)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_29759
private lemma cert_1316099 : Nat.Prime 1316099 := by
  apply prime_certificate 1316099 2 [(2,1,1316098),(7,1,1150322),(94007,1,16384)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_94007
private lemma cert_1360367 : Nat.Prime 1360367 := by
  apply prime_certificate 1360367 5 [(2,1,1360366),(7,1,659256),(97169,1,909263)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_97169
private lemma cert_1406849 : Nat.Prime 1406849 := by
  apply prime_certificate 1406849 3 [(2,7,1406848),(29,1,307400),(379,1,1066310)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_29
  · exact cert_379
private lemma cert_1429523 : Nat.Prime 1429523 := by
  apply prime_certificate 1429523 2 [(2,1,1429522),(19,1,431840),(37619,1,647366)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_37619
private lemma cert_1509439 : Nat.Prime 1509439 := by
  apply prime_certificate 1509439 6 [(2,1,1509438),(3,1,200802),(7,1,467504),(83,1,1427228),(433,1,193410)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_83
  · exact cert_433
private lemma cert_1543067 : Nat.Prime 1543067 := by
  apply prime_certificate 1543067 2 [(2,1,1543066),(7,1,280381),(19,1,901030),(5801,1,434832)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_5801
private lemma cert_1645157 : Nat.Prime 1645157 := by
  apply prime_certificate 1645157 2 [(2,2,1645156),(59,1,430742),(6971,1,1189282)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_59
  · exact cert_6971
private lemma cert_1700059 : Nat.Prime 1700059 := by
  apply prime_certificate 1700059 3 [(2,1,1700058),(3,1,15808),(67,1,923151),(4229,1,1247453)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_67
  · exact cert_4229
private lemma cert_1841849 : Nat.Prime 1841849 := by
  apply prime_certificate 1841849 3 [(2,3,1841848),(17,1,1751205),(29,1,672144),(467,1,1322893)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_29
  · exact cert_467
private lemma cert_1872001 : Nat.Prime 1872001 := by
  apply prime_certificate 1872001 7 [(2,7,1872000),(3,2,349740),(5,3,386041),(13,1,578976)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_13
private lemma cert_1884109 : Nat.Prime 1884109 := by
  apply prime_certificate 1884109 2 [(2,2,1884108),(3,1,1636544),(197,1,262019),(797,1,258654)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_197
  · exact cert_797
private lemma cert_1963333 : Nat.Prime 1963333 := by
  apply prime_certificate 1963333 2 [(2,2,1963332),(3,3,767221),(7,3,270204),(53,1,109229)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_53
private lemma cert_2041891 : Nat.Prime 2041891 := by
  apply prime_certificate 2041891 3 [(2,1,2041890),(3,1,766018),(5,1,103609),(29,1,1739358),(2347,1,673041)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_29
  · exact cert_2347
private lemma cert_2142857 : Nat.Prime 2142857 := by
  apply prime_certificate 2142857 3 [(2,3,2142856),(267857,1,6561)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_267857
private lemma cert_2143943 : Nat.Prime 2143943 := by
  apply prime_certificate 2143943 5 [(2,1,2143942),(59,1,680998),(18169,1,1562940)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_59
  · exact cert_18169
private lemma cert_2411041 : Nat.Prime 2411041 := by
  apply prime_certificate 2411041 7 [(2,5,2411040),(3,1,459512),(5,1,2025066),(5023,1,1886479)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_5023
private lemma cert_2525219 : Nat.Prime 2525219 := by
  apply prime_certificate 2525219 2 [(2,1,2525218),(43,1,1232169),(29363,1,2084786)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_43
  · exact cert_29363
private lemma cert_2631457 : Nat.Prime 2631457 := by
  apply prime_certificate 2631457 5 [(2,5,2631456),(3,2,1569912),(9137,1,106949)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_9137
private lemma cert_2633333 : Nat.Prime 2633333 := by
  apply prime_certificate 2633333 2 [(2,2,2633332),(13,1,2304405),(89,1,846084),(569,1,514233)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_89
  · exact cert_569
private lemma cert_2826281 : Nat.Prime 2826281 := by
  apply prime_certificate 2826281 3 [(2,3,2826280),(5,1,314233),(70657,1,960002)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_70657
private lemma cert_2859047 : Nat.Prime 2859047 := by
  apply prime_certificate 2859047 5 [(2,1,2859046),(1429523,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_1429523
private lemma cert_2859551 : Nat.Prime 2859551 := by
  apply prime_certificate 2859551 7 [(2,1,2859550),(5,2,2602930),(57191,1,2782073)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_57191
private lemma cert_2906161 : Nat.Prime 2906161 := by
  apply prime_certificate 2906161 7 [(2,4,2906160),(3,1,2806160),(5,1,1624544),(12109,1,2055858)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_12109
private lemma cert_2952479 : Nat.Prime 2952479 := by
  apply prime_certificate 2952479 29 [(2,1,2952478),(59,1,1093704),(131,1,866497),(191,1,949288)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_59
  · exact cert_131
  · exact cert_191
private lemma cert_3092783 : Nat.Prime 3092783 := by
  apply prime_certificate 3092783 7 [(2,1,3092782),(7,2,1754038),(11,1,931532),(19,1,282998),(151,1,2085437)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_11
  · exact cert_19
  · exact cert_151
private lemma cert_3166921 : Nat.Prime 3166921 := by
  apply prime_certificate 3166921 11 [(2,3,3166920),(3,2,1808081),(5,1,247105),(19,1,2668577),(463,1,1019917)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_19
  · exact cert_463
private lemma cert_3415463 : Nat.Prime 3415463 := by
  apply prime_certificate 3415463 5 [(2,1,3415462),(191,1,1272210),(8941,1,323569)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_191
  · exact cert_8941
private lemma cert_3447931 : Nat.Prime 3447931 := by
  apply prime_certificate 3447931 7 [(2,1,3447930),(3,1,231527),(5,1,2351059),(19,1,2886149),(23,1,68283),(263,1,892030)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_19
  · exact cert_23
  · exact cert_263
private lemma cert_3568403 : Nat.Prime 3568403 := by
  apply prime_certificate 3568403 2 [(2,1,3568402),(17,1,3138798),(104953,1,1577142)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_104953
private lemma cert_3757451 : Nat.Prime 3757451 := by
  apply prime_certificate 3757451 2 [(2,1,3757450),(5,2,975928),(75149,1,1170573)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_75149
private lemma cert_4002001 : Nat.Prime 4002001 := by
  apply prime_certificate 4002001 7 [(2,4,4002000),(3,1,4000000),(5,3,2846006),(23,1,3526283),(29,1,3936809)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_29
private lemma cert_4024357 : Nat.Prime 4024357 := by
  apply prime_certificate 4024357 5 [(2,2,4024356),(3,1,3124145),(7,1,586658),(23,1,779915),(2083,1,127758)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_23
  · exact cert_2083
private lemma cert_4142857 : Nat.Prime 4142857 := by
  apply prime_certificate 4142857 5 [(2,3,4142856),(3,1,1779153),(172619,1,1437560)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_172619
private lemma cert_4188559 : Nat.Prime 4188559 := by
  apply prime_certificate 4188559 3 [(2,1,4188558),(3,1,364311),(11,1,3168134),(63463,1,626718)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_63463
private lemma cert_4254277 : Nat.Prime 4254277 := by
  apply prime_certificate 4254277 5 [(2,2,4254276),(3,1,1081078),(13,1,2694219),(27271,1,763617)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_27271
private lemma cert_4287887 : Nat.Prime 4287887 := by
  apply prime_certificate 4287887 5 [(2,1,4287886),(2143943,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_2143943
private lemma cert_4406431 : Nat.Prime 4406431 := by
  apply prime_certificate 4406431 3 [(2,1,4406430),(3,1,2086750),(5,1,4067159),(7,1,559301),(20983,1,1609852)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_20983
private lemma cert_4601323 : Nat.Prime 4601323 := by
  apply prime_certificate 4601323 2 [(2,1,4601322),(3,2,1880330),(11,1,1266766),(17,1,2100128),(1367,1,2654226)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_17
  · exact cert_1367
private lemma cert_4799213 : Nat.Prime 4799213 := by
  apply prime_certificate 4799213 2 [(2,2,4799212),(11,1,633623),(109073,1,3702309)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_109073
private lemma cert_4813439 : Nat.Prime 4813439 := by
  apply prime_certificate 4813439 7 [(2,1,4813438),(7,1,3929107),(343817,1,4704310)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_343817
private lemma cert_4999999 : Nat.Prime 4999999 := by
  apply prime_certificate 4999999 3 [(2,1,4999998),(3,1,4869672),(191,1,1966166),(4363,1,357806)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_191
  · exact cert_4363
private lemma cert_5002001 : Nat.Prime 5002001 := by
  apply prime_certificate 5002001 3 [(2,4,5002000),(5,3,176258),(41,1,1416837),(61,1,706255)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_41
  · exact cert_61
private lemma cert_5127709 : Nat.Prime 5127709 := by
  apply prime_certificate 5127709 2 [(2,2,5127708),(3,1,3025605),(427309,1,4096)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_427309
private lemma cert_5204077 : Nat.Prime 5204077 := by
  apply prime_certificate 5204077 2 [(2,2,5204076),(3,1,4244079),(433673,1,4096)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_433673
private lemma cert_5292817 : Nat.Prime 5292817 := by
  apply prime_certificate 5292817 5 [(2,4,5292816),(3,1,4335936),(31,1,5160110),(3557,1,4058188)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_31
  · exact cert_3557
private lemma cert_5336003 : Nat.Prime 5336003 := by
  apply prime_certificate 5336003 2 [(2,1,5336002),(7,2,3138769),(54449,1,492074)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_54449
private lemma cert_5457701 : Nat.Prime 5457701 := by
  apply prime_certificate 5457701 2 [(2,2,5457700),(5,2,2421704),(54577,1,5001237)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_54577
private lemma cert_5548841 : Nat.Prime 5548841 := by
  apply prime_certificate 5548841 3 [(2,3,5548840),(5,1,3718360),(11,1,4303019),(12611,1,2424352)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_12611
private lemma cert_5779649 : Nat.Prime 5779649 := by
  apply prime_certificate 5779649 6 [(2,6,5779648),(7,2,5242698),(19,1,614368),(97,1,2424513)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_97
private lemma cert_5781599 : Nat.Prime 5781599 := by
  apply prime_certificate 5781599 13 [(2,1,5781598),(17,1,2134643),(170047,1,5158722)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_170047
private lemma cert_5904959 : Nat.Prime 5904959 := by
  apply prime_certificate 5904959 7 [(2,1,5904958),(2952479,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_2952479
private lemma cert_6000481 : Nat.Prime 6000481 := by
  apply prime_certificate 6000481 23 [(2,5,6000480),(3,4,1032410),(5,1,5034248),(463,1,3888863)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_463
private lemma cert_6185567 : Nat.Prime 6185567 := by
  apply prime_certificate 6185567 5 [(2,1,6185566),(3092783,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_3092783
private lemma cert_6449021 : Nat.Prime 6449021 := by
  apply prime_certificate 6449021 3 [(2,2,6449020),(5,1,941895),(29,1,2732571),(11119,1,3385514)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_29
  · exact cert_11119
private lemma cert_6494539 : Nat.Prime 6494539 := by
  apply prime_certificate 6494539 2 [(2,1,6494538),(3,1,987660),(97,1,2648393),(11159,1,358835)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_97
  · exact cert_11159
private lemma cert_6605297 : Nat.Prime 6605297 := by
  apply prime_certificate 6605297 3 [(2,4,6605296),(412831,1,3414939)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_412831
private lemma cert_6618463 : Nat.Prime 6618463 := by
  apply prime_certificate 6618463 6 [(2,1,6618462),(3,1,3426286),(79,1,1562149),(13963,1,2270663)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_79
  · exact cert_13963
private lemma cert_6871661 : Nat.Prime 6871661 := by
  apply prime_certificate 6871661 2 [(2,2,6871660),(5,1,1609437),(343583,1,1048576)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_343583
private lemma cert_6917327 : Nat.Prime 6917327 := by
  apply prime_certificate 6917327 5 [(2,1,6917326),(13,1,5717536),(266051,1,6494362)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_266051
private lemma cert_7070153 : Nat.Prime 7070153 := by
  apply prime_certificate 7070153 3 [(2,3,7070152),(233,1,2059696),(3793,1,1766058)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_233
  · exact cert_3793
private lemma cert_7096651 : Nat.Prime 7096651 := by
  apply prime_certificate 7096651 2 [(2,1,7096650),(3,1,78620),(5,2,2251032),(11,2,6505199),(17,1,921968),(23,1,4202443)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_17
  · exact cert_23
private lemma cert_7873937 : Nat.Prime 7873937 := by
  apply prime_certificate 7873937 3 [(2,4,7873936),(7,1,2702236),(229,1,224677),(307,1,4041102)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_229
  · exact cert_307
private lemma cert_8092033 : Nat.Prime 8092033 := by
  apply prime_certificate 8092033 5 [(2,7,8092032),(3,1,7216883),(13,1,4690232),(1621,1,2439849)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_1621
private lemma cert_8213497 : Nat.Prime 8213497 := by
  apply prime_certificate 8213497 5 [(2,3,8213496),(3,1,3446169),(29,1,1182124),(11801,1,7353307)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_11801
private lemma cert_9118541 : Nat.Prime 9118541 := by
  apply prime_certificate 9118541 2 [(2,2,9118540),(5,1,1647557),(107,1,4805595),(4261,1,4083584)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_107
  · exact cert_4261
private lemma cert_9587261 : Nat.Prime 9587261 := by
  apply prime_certificate 9587261 2 [(2,2,9587260),(5,1,8390361),(137,1,622061),(3499,1,7236545)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_137
  · exact cert_3499
private lemma cert_9598427 : Nat.Prime 9598427 := by
  apply prime_certificate 9598427 2 [(2,1,9598426),(4799213,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_4799213
private lemma cert_10003001 : Nat.Prime 10003001 := by
  apply prime_certificate 10003001 3 [(2,3,10003000),(5,3,7646979),(7,1,380320),(1429,1,9573496)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_1429
private lemma cert_10695467 : Nat.Prime 10695467 := by
  apply prime_certificate 10695467 2 [(2,1,10695466),(1039,1,4893230),(5147,1,8052107)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1039
  · exact cert_5147
private lemma cert_10843253 : Nat.Prime 10843253 := by
  apply prime_certificate 10843253 2 [(2,2,10843252),(7,1,1461593),(271,1,4497820),(1429,1,2293471)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_271
  · exact cert_1429
private lemma cert_12012197 : Nat.Prime 12012197 := by
  apply prime_certificate 12012197 3 [(2,2,12012196),(7,1,8618119),(429007,1,7719750)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_429007
private lemma cert_12383233 : Nat.Prime 12383233 := by
  apply prime_certificate 12383233 5 [(2,10,12383232),(3,1,3389159),(29,1,6999032),(139,1,6452970)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_139
private lemma cert_12808843 : Nat.Prime 12808843 := by
  apply prime_certificate 12808843 5 [(2,1,12808842),(3,1,824455),(191,1,2973739),(11177,1,4022562)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_191
  · exact cert_11177
private lemma cert_12898043 : Nat.Prime 12898043 := by
  apply prime_certificate 12898043 2 [(2,1,12898042),(6449021,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_6449021
private lemma cert_13413679 : Nat.Prime 13413679 := by
  apply prime_certificate 13413679 3 [(2,1,13413678),(3,1,2495958),(43,1,11683490),(51991,1,11431022)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_43
  · exact cert_51991
private lemma cert_13683259 : Nat.Prime 13683259 := by
  apply prime_certificate 13683259 3 [(2,1,13683258),(3,2,8961921),(41,1,4926954),(18541,1,6079689)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_41
  · exact cert_18541
private lemma cert_13959587 : Nat.Prime 13959587 := by
  apply prime_certificate 13959587 2 [(2,1,13959586),(127,1,1196717),(54959,1,2111067)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_127
  · exact cert_54959
private lemma cert_14015219 : Nat.Prime 14015219 := by
  apply prime_certificate 14015219 2 [(2,1,14015218),(7,1,3401707),(1001087,1,16384)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_1001087
private lemma cert_14933819 : Nat.Prime 14933819 := by
  apply prime_certificate 14933819 2 [(2,1,14933818),(337,1,7140232),(22157,1,3141581)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_337
  · exact cert_22157
private lemma cert_15018161 : Nat.Prime 15018161 := by
  apply prime_certificate 15018161 3 [(2,4,15018160),(5,1,4037287),(347,1,2965305),(541,1,13687839)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_347
  · exact cert_541
private lemma cert_15788743 : Nat.Prime 15788743 := by
  apply prime_certificate 15788743 11 [(2,1,15788742),(3,1,15686584),(2631457,1,1771561)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2631457
private lemma cert_16024243 : Nat.Prime 16024243 := by
  apply prime_certificate 16024243 2 [(2,1,16024242),(3,1,13173650),(13,2,12874925),(15803,1,6840791)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_15803
private lemma cert_16633333 : Nat.Prime 16633333 := by
  apply prime_certificate 16633333 5 [(2,2,16633332),(3,2,5144703),(131,1,9006569),(3527,1,12766432)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_131
  · exact cert_3527
private lemma cert_17534851 : Nat.Prime 17534851 := by
  apply prime_certificate 17534851 2 [(2,1,17534850),(3,1,10252430),(5,2,2539961),(29,2,10137664),(139,1,11579467)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_29
  · exact cert_139
private lemma cert_17559517 : Nat.Prime 17559517 := by
  apply prime_certificate 17559517 2 [(2,2,17559516),(3,1,5520548),(13,1,616321),(31,1,6584003),(3631,1,17309553)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_31
  · exact cert_3631
private lemma cert_17722703 : Nat.Prime 17722703 := by
  apply prime_certificate 17722703 5 [(2,1,17722702),(79,1,9802123),(223,1,1639970),(503,1,10325872)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_79
  · exact cert_223
  · exact cert_503
private lemma cert_17866559 : Nat.Prime 17866559 := by
  apply prime_certificate 17866559 7 [(2,1,17866558),(17,2,7573455),(30911,1,7837499)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_30911
private lemma cert_17950969 : Nat.Prime 17950969 := by
  apply prime_certificate 17950969 17 [(2,3,17950968),(3,2,12096573),(7,1,4341328),(35617,1,3091083)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_35617
private lemma cert_19978943 : Nat.Prime 19978943 := by
  apply prime_certificate 19978943 5 [(2,1,19978942),(31,1,5292974),(79,1,19469428),(4079,1,16322538)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_79
  · exact cert_4079
private lemma cert_21010921 : Nat.Prime 21010921 := by
  apply prime_certificate 21010921 19 [(2,3,21010920),(3,1,3535041),(5,1,2504782),(7,1,14033909),(25013,1,5957407)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_25013
private lemma cert_23076923 : Nat.Prime 23076923 := by
  apply prime_certificate 23076923 5 [(2,1,23076922),(11,1,15081743),(17,1,143991),(61703,1,17631919)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_17
  · exact cert_61703
private lemma cert_23305081 : Nat.Prime 23305081 := by
  apply prime_certificate 23305081 11 [(2,3,23305080),(3,1,1324566),(5,1,18660943),(157,1,9873228),(1237,1,23169587)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_157
  · exact cert_1237
private lemma cert_23441437 : Nat.Prime 23441437 := by
  apply prime_certificate 23441437 2 [(2,2,23441436),(3,2,18259780),(17,1,9020744),(38303,1,13452626)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_38303
private lemma cert_23641403 : Nat.Prime 23641403 := by
  apply prime_certificate 23641403 2 [(2,1,23641402),(239,1,15283237),(49459,1,22040705)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_239
  · exact cert_49459
private lemma cert_24664813 : Nat.Prime 24664813 := by
  apply prime_certificate 24664813 2 [(2,2,24664812),(3,1,19086449),(19,1,4197305),(108179,1,20076300)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_19
  · exact cert_108179
private lemma cert_25968559 : Nat.Prime 25968559 := by
  apply prime_certificate 25968559 3 [(2,1,25968558),(3,1,4899982),(7,1,21293616),(11,1,25739494),(56209,1,19134472)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_11
  · exact cert_56209
private lemma cert_26663333 : Nat.Prime 26663333 := by
  apply prime_certificate 26663333 2 [(2,2,26663332),(89,1,18342194),(74897,1,19020667)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_89
  · exact cert_74897
private lemma cert_26711221 : Nat.Prime 26711221 := by
  apply prime_certificate 26711221 6 [(2,2,26711220),(3,1,14351492),(5,1,15925409),(445187,1,10842708)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_445187
private lemma cert_27754423 : Nat.Prime 27754423 := by
  apply prime_certificate 27754423 3 [(2,1,27754422),(3,1,9056802),(23,1,808941),(201119,1,6957360)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_23
  · exact cert_201119
private lemma cert_29102641 : Nat.Prime 29102641 := by
  apply prime_certificate 29102641 29 [(2,4,29102640),(3,1,4792707),(5,1,16176019),(7,1,6895391),(17,1,14254383),(1019,1,15472415)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_17
  · exact cert_1019
private lemma cert_29743559 : Nat.Prime 29743559 := by
  apply prime_certificate 29743559 31 [(2,1,29743558),(13,1,27447382),(73,1,1703334),(15671,1,7855998)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_73
  · exact cert_15671
private lemma cert_29999999 : Nat.Prime 29999999 := by
  apply prime_certificate 29999999 7 [(2,1,29999998),(7,1,4930018),(2142857,1,13095456)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_2142857
private lemma cert_30000001 : Nat.Prime 30000001 := by
  apply prime_certificate 30000001 14 [(2,7,30000000),(3,1,13428344),(5,7,18544125)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
private lemma cert_30288007 : Nat.Prime 30288007 := by
  apply prime_certificate 30288007 3 [(2,1,30288006),(3,5,22722002),(7,1,27895280),(29,1,25224481),(307,1,12392303)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_29
  · exact cert_307
private lemma cert_31448033 : Nat.Prime 31448033 := by
  apply prime_certificate 31448033 3 [(2,5,31448032),(7,1,3472925),(11,1,24989261),(12763,1,20533851)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_11
  · exact cert_12763
private lemma cert_34746739 : Nat.Prime 34746739 := by
  apply prime_certificate 34746739 3 [(2,1,34746738),(3,1,5888523),(13,2,17555579),(34267,1,32955127)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_34267
private lemma cert_35733119 : Nat.Prime 35733119 := by
  apply prime_certificate 35733119 7 [(2,1,35733118),(17866559,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_17866559
private lemma cert_36537121 : Nat.Prime 36537121 := by
  apply prime_certificate 36537121 21 [(2,5,36537120),(3,2,34663267),(5,1,6716092),(25373,1,13860465)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_25373
private lemma cert_37177157 : Nat.Prime 37177157 := by
  apply prime_certificate 37177157 2 [(2,2,37177156),(37,1,33857188),(251197,1,37105622)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_251197
private lemma cert_39932969 : Nat.Prime 39932969 := by
  apply prime_certificate 39932969 3 [(2,3,39932968),(23,1,35276027),(217027,1,11549178)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_23
  · exact cert_217027
private lemma cert_39957887 : Nat.Prime 39957887 := by
  apply prime_certificate 39957887 5 [(2,1,39957886),(19978943,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_19978943
private lemma cert_45453943 : Nat.Prime 45453943 := by
  apply prime_certificate 45453943 3 [(2,1,45453942),(3,2,2923140),(2525219,1,23788945)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2525219
private lemma cert_45760861 : Nat.Prime 45760861 := by
  apply prime_certificate 45760861 2 [(2,2,45760860),(3,2,39726590),(5,1,41306964),(37,1,28889197),(6871,1,11406554)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_37
  · exact cert_6871
private lemma cert_48111851 : Nat.Prime 48111851 := by
  apply prime_certificate 48111851 2 [(2,1,48111850),(5,2,39682063),(962237,1,33506308)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_962237
private lemma cert_48207967 : Nat.Prime 48207967 := by
  apply prime_certificate 48207967 6 [(2,1,48207966),(3,1,44708341),(37,2,3777928),(5869,1,15841703)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_5869
private lemma cert_52290631 : Nat.Prime 52290631 := by
  apply prime_certificate 52290631 14 [(2,1,52290630),(3,3,3629189),(5,1,3808945),(7,1,8141086),(73,1,44621804),(379,1,31914595)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_73
  · exact cert_379
private lemma cert_57050641 : Nat.Prime 57050641 := by
  apply prime_certificate 57050641 13 [(2,4,57050640),(3,2,11880664),(5,1,39920225),(17,1,19951106),(59,1,21115966),(79,1,18801484)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_17
  · exact cert_59
  · exact cert_79
private lemma cert_57921767 : Nat.Prime 57921767 := by
  apply prime_certificate 57921767 10 [(2,1,57921766),(7,1,45899086),(19,1,47231998),(41,1,26409615),(47,1,10629525),(113,1,43512647)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_41
  · exact cert_47
  · exact cert_113
private lemma cert_62602889 : Nat.Prime 62602889 := by
  apply prime_certificate 62602889 3 [(2,3,62602888),(31,1,2073324),(252431,1,25227883)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_252431
private lemma cert_64516129 : Nat.Prime 64516129 := by
  apply prime_certificate 64516129 13 [(2,5,64516128),(3,1,6552955),(672043,1,63380314)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_672043
private lemma cert_70568539 : Nat.Prime 70568539 := by
  apply prime_certificate 70568539 2 [(2,1,70568538),(3,1,41277961),(331,1,42964293),(35533,1,48532086)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_331
  · exact cert_35533
private lemma cert_82219009 : Nat.Prime 82219009 := by
  apply prime_certificate 82219009 13 [(2,12,82219008),(3,1,49600151),(6691,1,34253214)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_6691
private lemma cert_82647847 : Nat.Prime 82647847 := by
  apply prime_certificate 82647847 3 [(2,1,82647846),(3,2,10719616),(17,1,9418389),(163,1,2934449),(1657,1,80521450)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_163
  · exact cert_1657
private lemma cert_85127407 : Nat.Prime 85127407 := by
  apply prime_certificate 85127407 5 [(2,1,85127406),(3,1,41172672),(7,2,32512405),(13,1,28990256),(22273,1,60337242)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_13
  · exact cert_22273
private lemma cert_86477371 : Nat.Prime 86477371 := by
  apply prime_certificate 86477371 3 [(2,1,86477370),(3,1,41614675),(5,1,36456634),(7,1,48993228),(239,1,51448763),(1723,1,66963474)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_239
  · exact cert_1723
private lemma cert_86730661 : Nat.Prime 86730661 := by
  apply prime_certificate 86730661 6 [(2,2,86730660),(3,2,45214615),(5,1,8914469),(481837,1,9643843)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_481837
private lemma cert_88244701 : Nat.Prime 88244701 := by
  apply prime_certificate 88244701 2 [(2,2,88244700),(3,1,60809302),(5,2,59350713),(294149,1,13808157)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_294149
private lemma cert_88364027 : Nat.Prime 88364027 := by
  apply prime_certificate 88364027 2 [(2,1,88364026),(1409,1,69025419),(31357,1,54612611)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1409
  · exact cert_31357
private lemma cert_96223703 : Nat.Prime 96223703 := by
  apply prime_certificate 96223703 5 [(2,1,96223702),(48111851,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_48111851
private lemma cert_100126307 : Nat.Prime 100126307 := by
  apply prime_certificate 100126307 2 [(2,1,100126306),(7,2,38885696),(1021697,1,46083556)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_1021697
private lemma cert_100944839 : Nat.Prime 100944839 := by
  apply prime_certificate 100944839 7 [(2,1,100944838),(23,2,72366637),(73,1,45266253),(1307,1,59657878)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_23
  · exact cert_73
  · exact cert_1307
private lemma cert_104635133 : Nat.Prime 104635133 := by
  apply prime_certificate 104635133 2 [(2,2,104635132),(7,1,39798128),(29,1,29795803),(128861,1,36898528)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_29
  · exact cert_128861
private lemma cert_116759029 : Nat.Prime 116759029 := by
  apply prime_certificate 116759029 6 [(2,2,116759028),(3,1,81118798),(19,1,114371591),(512101,1,2583001)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_19
  · exact cert_512101
private lemma cert_116901703 : Nat.Prime 116901703 := by
  apply prime_certificate 116901703 3 [(2,1,116901702),(3,2,6885174),(6494539,1,36715380)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_6494539
private lemma cert_120410111 : Nat.Prime 120410111 := by
  apply prime_certificate 120410111 31 [(2,1,120410110),(5,1,102436561),(1453,1,80619722),(8287,1,100598735)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_1453
  · exact cert_8287
private lemma cert_128585209 : Nat.Prime 128585209 := by
  apply prime_certificate 128585209 29 [(2,3,128585208),(3,1,93425279),(53,1,50560245),(101089,1,91681531)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_53
  · exact cert_101089
private lemma cert_138736079 : Nat.Prime 138736079 := by
  apply prime_certificate 138736079 11 [(2,1,138736078),(13,1,78249611),(5336003,1,704783)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_5336003
private lemma cert_141767273 : Nat.Prime 141767273 := by
  apply prime_certificate 141767273 3 [(2,3,141767272),(173,1,78867232),(102433,1,9431777)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_173
  · exact cert_102433
private lemma cert_141833609 : Nat.Prime 141833609 := by
  apply prime_certificate 141833609 3 [(2,3,141833608),(7,1,64800845),(43,1,38861541),(58901,1,133399883)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_43
  · exact cert_58901
private lemma cert_143902439 : Nat.Prime 143902439 := by
  apply prime_certificate 143902439 7 [(2,1,143902438),(47,1,88099480),(173,1,48167112),(8849,1,123116765)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_47
  · exact cert_173
  · exact cert_8849
private lemma cert_144296749 : Nat.Prime 144296749 := by
  apply prime_certificate 144296749 2 [(2,2,144296748),(3,3,139195964),(17,1,119452570),(78593,1,106096224)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_78593
private lemma cert_157197917 : Nat.Prime 157197917 := by
  apply prime_certificate 157197917 2 [(2,2,157197916),(23,1,94099933),(113,1,85735222),(15121,1,60533639)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_23
  · exact cert_113
  · exact cert_15121
private lemma cert_168406871 : Nat.Prime 168406871 := by
  apply prime_certificate 168406871 29 [(2,1,168406870),(5,1,21397226),(3499,1,129916459),(4813,1,4904228)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_3499
  · exact cert_4813
private lemma cert_181815773 : Nat.Prime 181815773 := by
  apply prime_certificate 181815773 2 [(2,2,181815772),(45453943,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_45453943
private lemma cert_199333333 : Nat.Prime 199333333 := by
  apply prime_certificate 199333333 2 [(2,2,199333332),(3,3,29517118),(11,1,10814917),(19,1,186748142),(8831,1,162717441)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_19
  · exact cert_8831
private lemma cert_203840111 : Nat.Prime 203840111 := by
  apply prime_certificate 203840111 13 [(2,1,203840110),(5,1,201688784),(41,1,47528158),(497171,1,8402872)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_41
  · exact cert_497171
private lemma cert_222324863 : Nat.Prime 222324863 := by
  apply prime_certificate 222324863 5 [(2,1,222324862),(59,1,26892718),(1884109,1,143239281)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_59
  · exact cert_1884109
private lemma cert_230998777 : Nat.Prime 230998777 := by
  apply prime_certificate 230998777 10 [(2,3,230998776),(3,1,121006915),(127,1,225491931),(75787,1,195913059)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_127
  · exact cert_75787
private lemma cert_232693033 : Nat.Prime 232693033 := by
  apply prime_certificate 232693033 5 [(2,3,232693032),(3,1,216722385),(11,1,51999155),(13,1,61174716),(67801,1,224810734)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_13
  · exact cert_67801
private lemma cert_233961289 : Nat.Prime 233961289 := by
  apply prime_certificate 233961289 29 [(2,3,233961288),(3,1,200374189),(11,1,14534660),(19,1,207999529),(46643,1,219634348)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_19
  · exact cert_46643
private lemma cert_242918353 : Nat.Prime 242918353 := by
  apply prime_certificate 242918353 7 [(2,4,242918352),(3,5,99544857),(43,1,199212413),(1453,1,121596032)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_43
  · exact cert_1453
private lemma cert_266633333 : Nat.Prime 266633333 := by
  apply prime_certificate 266633333 2 [(2,2,266633332),(7,1,193128634),(41,1,2062169),(232259,1,76738222)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_41
  · exact cert_232259
private lemma cert_277472159 : Nat.Prime 277472159 := by
  apply prime_certificate 277472159 17 [(2,1,277472158),(138736079,1,289)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_138736079
private lemma cert_277771577 : Nat.Prime 277771577 := by
  apply prime_certificate 277771577 3 [(2,3,277771576),(197,1,6292509),(337,1,236758700),(523,1,17707652)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_197
  · exact cert_337
  · exact cert_523
private lemma cert_280202137 : Nat.Prime 280202137 := by
  apply prime_certificate 280202137 5 [(2,3,280202136),(3,1,31210234),(521,1,80773233),(22409,1,106740386)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_521
  · exact cert_22409
private lemma cert_297279223 : Nat.Prime 297279223 := by
  apply prime_certificate 297279223 3 [(2,1,297279222),(3,1,1457619),(4909,1,232937245),(10093,1,202819306)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4909
  · exact cert_10093
private lemma cert_299621557 : Nat.Prime 299621557 := by
  apply prime_certificate 299621557 2 [(2,2,299621556),(3,2,282260393),(13,1,225151902),(499,1,226551717),(1283,1,69504260)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_499
  · exact cert_1283
private lemma cert_307412233 : Nat.Prime 307412233 := by
  apply prime_certificate 307412233 5 [(2,3,307412232),(3,1,111739225),(12808843,1,285455786)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_12808843
private lemma cert_321928297 : Nat.Prime 321928297 := by
  apply prime_certificate 321928297 10 [(2,3,321928296),(3,1,93186821),(13413679,1,126170101)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13413679
private lemma cert_349231693 : Nat.Prime 349231693 := by
  apply prime_certificate 349231693 6 [(2,2,349231692),(3,1,175007732),(29102641,1,81392178)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29102641
private lemma cert_361395721 : Nat.Prime 361395721 := by
  apply prime_certificate 361395721 13 [(2,3,361395720),(3,2,121041471),(5,1,88496115),(7,1,105645764),(61,1,256504117),(2351,1,275674662)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_61
  · exact cert_2351
private lemma cert_381267739 : Nat.Prime 381267739 := by
  apply prime_certificate 381267739 3 [(2,1,381267738),(3,2,97085682),(17,1,100391804),(1245973,1,347793854)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_1245973
private lemma cert_384857771 : Nat.Prime 384857771 := by
  apply prime_certificate 384857771 2 [(2,1,384857770),(5,1,319173500),(11,1,285931730),(859,1,180067549),(4073,1,9472034)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_859
  · exact cert_4073
private lemma cert_389376209 : Nat.Prime 389376209 := by
  apply prime_certificate 389376209 3 [(2,4,389376208),(13,1,33513787),(1872001,1,373885109)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_1872001
private lemma cert_393944867 : Nat.Prime 393944867 := by
  apply prime_certificate 393944867 2 [(2,1,393944866),(7,1,157238705),(53,1,145060168),(241,1,119289239),(2203,1,224219651)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_53
  · exact cert_241
  · exact cert_2203
private lemma cert_432809599 : Nat.Prime 432809599 := by
  apply prime_certificate 432809599 17 [(2,1,432809598),(3,1,380846250),(13,1,313306535),(5548841,1,260325415)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_5548841
private lemma cert_467036117 : Nat.Prime 467036117 := by
  apply prime_certificate 467036117 2 [(2,2,467036116),(116759029,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_116759029
private lemma cert_484379237 : Nat.Prime 484379237 := by
  apply prime_certificate 484379237 2 [(2,2,484379236),(11,1,477000448),(19,1,379929580),(73,1,194634122),(7937,1,385176245)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_19
  · exact cert_73
  · exact cert_7937
private lemma cert_488639351 : Nat.Prime 488639351 := by
  apply prime_certificate 488639351 7 [(2,1,488639350),(5,2,73546674),(503,1,50906078),(19429,1,266726643)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_503
  · exact cert_19429
private lemma cert_521784503 : Nat.Prime 521784503 := by
  apply prime_certificate 521784503 5 [(2,1,521784502),(17,1,453024711),(137,1,124040724),(112019,1,59365703)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_137
  · exact cert_112019
private lemma cert_540548977 : Nat.Prime 540548977 := by
  apply prime_certificate 540548977 7 [(2,4,540548976),(3,1,13826072),(11,1,125975018),(89,1,22052659),(11503,1,145923783)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_89
  · exact cert_11503
private lemma cert_567513893 : Nat.Prime 567513893 := by
  apply prime_certificate 567513893 2 [(2,2,567513892),(11,1,545931932),(12898043,1,390389202)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_12898043
private lemma cert_582216559 : Nat.Prime 582216559 := by
  apply prime_certificate 582216559 3 [(2,1,582216558),(3,1,334756718),(7,1,530542800),(11,1,197538414),(197,1,441312908),(6397,1,399971682)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_11
  · exact cert_197
  · exact cert_6397
private lemma cert_587989057 : Nat.Prime 587989057 := by
  apply prime_certificate 587989057 11 [(2,6,587989056),(3,1,443563311),(71,1,122975540),(43133,1,35995700)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_71
  · exact cert_43133
private lemma cert_595774477 : Nat.Prime 595774477 := by
  apply prime_certificate 595774477 2 [(2,2,595774476),(3,2,465629050),(11,2,9757154),(233,1,109751285),(587,1,292348889)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_233
  · exact cert_587
private lemma cert_611467057 : Nat.Prime 611467057 := by
  apply prime_certificate 611467057 5 [(2,4,611467056),(3,4,600259333),(271,1,27725095),(1741,1,392083034)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_271
  · exact cert_1741
private lemma cert_615826709 : Nat.Prime 615826709 := by
  apply prime_certificate 615826709 2 [(2,2,615826708),(7,2,276687760),(19,1,260580360),(165367,1,532191950)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_165367
private lemma cert_699152431 : Nat.Prime 699152431 := by
  apply prime_certificate 699152431 6 [(2,1,699152430),(3,1,547991229),(5,1,165042027),(23305081,1,199836713)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23305081
private lemma cert_706335347 : Nat.Prime 706335347 := by
  apply prime_certificate 706335347 2 [(2,1,706335346),(17,1,514871359),(53,1,197601280),(593,1,123616581),(661,1,23597306)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_53
  · exact cert_593
  · exact cert_661
private lemma cert_719423741 : Nat.Prime 719423741 := by
  apply prime_certificate 719423741 2 [(2,2,719423740),(5,1,347502616),(7,1,682546982),(1571,1,470064418),(3271,1,109351469)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_1571
  · exact cert_3271
private lemma cert_772759153 : Nat.Prime 772759153 := by
  apply prime_certificate 772759153 5 [(2,4,772759152),(3,2,640689677),(11,1,686986441),(23,1,47602912),(21211,1,307713041)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_23
  · exact cert_21211
private lemma cert_778752419 : Nat.Prime 778752419 := by
  apply prime_certificate 778752419 2 [(2,1,778752418),(389376209,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_389376209
private lemma cert_893565721 : Nat.Prime 893565721 := by
  apply prime_certificate 893565721 7 [(2,3,893565720),(3,2,665124851),(5,1,865851981),(199,1,425649777),(12473,1,705624101)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_199
  · exact cert_12473
private lemma cert_928097627 : Nat.Prime 928097627 := by
  apply prime_certificate 928097627 2 [(2,1,928097626),(17,1,703565062),(47,1,185778045),(580787,1,218921563)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_47
  · exact cert_580787
private lemma cert_1023039389 : Nat.Prime 1023039389 := by
  apply prime_certificate 1023039389 3 [(2,2,1023039388),(7,1,414197531),(36537121,1,608677532)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_36537121
private lemma cert_1024186073 : Nat.Prime 1024186073 := by
  apply prime_certificate 1024186073 3 [(2,3,1024186072),(7,1,225577780),(13,1,343005101),(1406849,1,884404635)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_13
  · exact cert_1406849
private lemma cert_1037835523 : Nat.Prime 1037835523 := by
  apply prime_certificate 1037835523 2 [(2,1,1037835522),(3,2,290844074),(1213,1,95338641),(47533,1,532724298)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1213
  · exact cert_47533
private lemma cert_1042402171 : Nat.Prime 1042402171 := by
  apply prime_certificate 1042402171 2 [(2,1,1042402170),(3,1,899392642),(5,1,332752421),(34746739,1,31339653)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_34746739
private lemma cert_1126852003 : Nat.Prime 1126852003 := by
  apply prime_certificate 1126852003 2 [(2,1,1126852002),(3,2,473866919),(62602889,1,262144)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_62602889
private lemma cert_1135027787 : Nat.Prime 1135027787 := by
  apply prime_certificate 1135027787 2 [(2,1,1135027786),(567513893,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_567513893
private lemma cert_1231653419 : Nat.Prime 1231653419 := by
  apply prime_certificate 1231653419 2 [(2,1,1231653418),(615826709,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_615826709
private lemma cert_1329394387 : Nat.Prime 1329394387 := by
  apply prime_certificate 1329394387 2 [(2,1,1329394386),(3,1,355840469),(37,1,73727846),(73,1,737274186),(82031,1,17126457)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_73
  · exact cert_82031
private lemma cert_1410100723 : Nat.Prime 1410100723 := by
  apply prime_certificate 1410100723 2 [(2,1,1410100722),(3,2,1337555901),(53,1,185354839),(137,1,377603757),(10789,1,151612519)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_53
  · exact cert_137
  · exact cert_10789
private lemma cert_1471325593 : Nat.Prime 1471325593 := by
  apply prime_certificate 1471325593 7 [(2,3,1471325592),(3,1,435381889),(11,1,885885748),(389,1,678350658),(14327,1,400100297)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_389
  · exact cert_14327
private lemma cert_1533799303 : Nat.Prime 1533799303 := by
  apply prime_certificate 1533799303 11 [(2,1,1533799302),(3,1,1414476290),(7,1,1048276797),(587,1,547621472),(62213,1,233783150)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_587
  · exact cert_62213
private lemma cert_1663333333 : Nat.Prime 1663333333 := by
  apply prime_certificate 1663333333 2 [(2,2,1663333332),(3,1,37166697),(113,1,1193863515),(313,1,48673614),(3919,1,1049805062)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_113
  · exact cert_313
  · exact cert_3919
private lemma cert_1679245283 : Nat.Prime 1679245283 := by
  apply prime_certificate 1679245283 6 [(2,1,1679245282),(11,1,1635042821),(13,1,1598872282),(41,1,1582748244),(71,1,791920792),(2017,1,900522383)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_13
  · exact cert_41
  · exact cert_71
  · exact cert_2017
private lemma cert_1724137931 : Nat.Prime 1724137931 := by
  apply prime_certificate 1724137931 2 [(2,1,1724137930),(5,1,139292618),(139,1,462232229),(1240387,1,1373312670)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_139
  · exact cert_1240387
private lemma cert_1725436387 : Nat.Prime 1725436387 := by
  apply prime_certificate 1725436387 2 [(2,1,1725436386),(3,2,1077207142),(17,1,1350456568),(2083,1,1385256326),(2707,1,879792939)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_2083
  · exact cert_2707
private lemma cert_1944151961 : Nat.Prime 1944151961 := by
  apply prime_certificate 1944151961 3 [(2,3,1944151960),(5,1,1223087969),(17,1,480456252),(2859047,1,648770133)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_2859047
private lemma cert_2130536717 : Nat.Prime 2130536717 := by
  apply prime_certificate 2130536717 2 [(2,2,2130536716),(7,1,1949154498),(11,1,1020372056),(6917327,1,73957345)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_11
  · exact cert_6917327
private lemma cert_2383567397 : Nat.Prime 2383567397 := by
  apply prime_certificate 2383567397 2 [(2,2,2383567396),(7,1,556615237),(85127407,1,268435456)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_85127407
private lemma cert_2384739737 : Nat.Prime 2384739737 := by
  apply prime_certificate 2384739737 3 [(2,3,2384739736),(17,1,673397576),(17534851,1,713198999)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_17534851
private lemma cert_2526198881 : Nat.Prime 2526198881 := by
  apply prime_certificate 2526198881 6 [(2,5,2526198880),(5,1,2332965817),(15788743,1,2057331163)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_15788743
private lemma cert_2735671907 : Nat.Prime 2735671907 := by
  apply prime_certificate 2735671907 5 [(2,1,2735671906),(11,1,1414878347),(29,1,205674022),(4287887,1,386168772)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_29
  · exact cert_4287887
private lemma cert_2966633333 : Nat.Prime 2966633333 := by
  apply prime_certificate 2966633333 2 [(2,2,2966633332),(13,1,1280874831),(57050641,1,1030676524)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_57050641
private lemma cert_3291278113 : Nat.Prime 3291278113 := by
  apply prime_certificate 3291278113 5 [(2,5,3291278112),(3,2,934334874),(101,1,533927581),(113149,1,3274802510)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_101
  · exact cert_113149
private lemma cert_3650876819 : Nat.Prime 3650876819 := by
  apply prime_certificate 3650876819 2 [(2,1,3650876818),(103,1,575446059),(17722703,1,3609834434)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_103
  · exact cert_17722703
private lemma cert_3652963619 : Nat.Prime 3652963619 := by
  apply prime_certificate 3652963619 2 [(2,1,3652963618),(27241,1,1717165653),(67049,1,179804457)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_27241
  · exact cert_67049
private lemma cert_4049612383 : Nat.Prime 4049612383 := by
  apply prime_certificate 4049612383 3 [(2,1,4049612382),(3,1,3159119186),(59,1,1251978455),(853,1,1256735853),(13411,1,1177185230)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_59
  · exact cert_853
  · exact cert_13411
private lemma cert_4620969601 : Nat.Prime 4620969601 := by
  apply prime_certificate 4620969601 7 [(2,7,4620969600),(3,1,1278711269),(5,2,2655265255),(13,1,943764827),(61,1,2469584566),(607,1,2278096740)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_13
  · exact cert_61
  · exact cert_607
private lemma cert_5451078949 : Nat.Prime 5451078949 := by
  apply prime_certificate 5451078949 6 [(2,2,5451078948),(3,1,3440205516),(7,1,1816585666),(19,1,2740717274),(3415463,1,3386307641)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_19
  · exact cert_3415463
private lemma cert_5879890571 : Nat.Prime 5879890571 := by
  apply prime_certificate 5879890571 2 [(2,1,5879890570),(5,1,3921736897),(587989057,1,1024)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_587989057
private lemma cert_5882352941 : Nat.Prime 5882352941 := by
  apply prime_certificate 5882352941 2 [(2,2,5882352940),(5,1,658739445),(14033,1,2539397601),(20959,1,460025784)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_14033
  · exact cert_20959
private lemma cert_6360522709 : Nat.Prime 6360522709 := by
  apply prime_certificate 6360522709 2 [(2,2,6360522708),(3,1,1061840825),(1553,1,4801326637),(341303,1,1153792481)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1553
  · exact cert_341303
private lemma cert_6669745891 : Nat.Prime 6669745891 := by
  apply prime_certificate 6669745891 2 [(2,1,6669745890),(3,1,1337942793),(5,1,3956779504),(222324863,1,1073741824)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_222324863
private lemma cert_7159912159 : Nat.Prime 7159912159 := by
  apply prime_certificate 7159912159 3 [(2,1,7159912158),(3,1,5152389362),(7,1,6999869214),(19,1,376074746),(131,1,842249701),(68491,1,6144810951)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_19
  · exact cert_131
  · exact cert_68491
private lemma cert_8356545961 : Nat.Prime 8356545961 := by
  apply prime_certificate 8356545961 29 [(2,3,8356545960),(3,1,5365050462),(5,1,1859426564),(7,1,7243828931),(367,1,6923500098),(27107,1,1681077867)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_367
  · exact cert_27107
private lemma cert_8369211443 : Nat.Prime 8369211443 := by
  apply prime_certificate 8369211443 2 [(2,1,8369211442),(29,1,3292580122),(144296749,1,6658000834)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_29
  · exact cert_144296749
private lemma cert_8910891089 : Nat.Prime 8910891089 := by
  apply prime_certificate 8910891089 6 [(2,4,8910891088),(11,2,5573391687),(17,1,8771650569),(270749,1,2032453467)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_17
  · exact cert_270749
private lemma cert_9104922839 : Nat.Prime 9104922839 := by
  apply prime_certificate 9104922839 11 [(2,1,9104922838),(11,1,6945121936),(139,1,2372988899),(193,1,4815427175),(15427,1,976581670)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_139
  · exact cert_193
  · exact cert_15427
private lemma cert_9857142857 : Nat.Prime 9857142857 := by
  apply prime_certificate 9857142857 3 [(2,3,9857142856),(11,1,8273066596),(1709,1,6110900748),(65543,1,7786218741)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_1709
  · exact cert_65543
private lemma cert_10053322943 : Nat.Prime 10053322943 := by
  apply prime_certificate 10053322943 5 [(2,1,10053322942),(13,2,5678063157),(29743559,1,6988774726)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_29743559
private lemma cert_10183299389 : Nat.Prime 10183299389 := by
  apply prime_certificate 10183299389 2 [(2,2,10183299388),(43,1,2757252874),(3041,1,9703273560),(19469,1,3651656134)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_43
  · exact cert_3041
  · exact cert_19469
private lemma cert_10390381327 : Nat.Prime 10390381327 := by
  apply prime_certificate 10390381327 5 [(2,1,10390381326),(3,3,4074458786),(13,1,2639922436),(281,1,6677041149),(52673,1,9041951070)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_281
  · exact cert_52673
private lemma cert_12121212121 : Nat.Prime 12121212121 := by
  apply prime_certificate 12121212121 13 [(2,3,12121212120),(3,1,4739065202),(5,1,3956800692),(41,1,2932767940),(271,1,1644224698),(9091,1,5572744827)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_41
  · exact cert_271
  · exact cert_9091
private lemma cert_12291707201 : Nat.Prime 12291707201 := by
  apply prime_certificate 12291707201 13 [(2,6,12291707200),(5,2,9193469082),(17,1,1132805094),(451901,1,10518647415)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_451901
private lemma cert_12614340929 : Nat.Prime 12614340929 := by
  apply prime_certificate 12614340929 3 [(2,6,12614340928),(7,1,7610913051),(383,1,7515423828),(73517,1,12377320255)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_383
  · exact cert_73517
private lemma cert_15318029773 : Nat.Prime 15318029773 := by
  apply prime_certificate 15318029773 6 [(2,2,15318029772),(3,3,15086548022),(141833609,1,12451511649)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_141833609
private lemma cert_16633333333 : Nat.Prime 16633333333 := by
  apply prime_certificate 16633333333 13 [(2,2,16633333332),(3,2,16269130736),(7,1,2951391987),(11,1,413308616),(6000481,1,1384932042)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_11
  · exact cert_6000481
private lemma cert_17017208413 : Nat.Prime 17017208413 := by
  apply prime_certificate 17017208413 2 [(2,2,17017208412),(3,1,11970731390),(19,1,6521553013),(53,1,5875020616),(73,1,4034398767),(101,1,3420394681),(191,1,15717872696)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_19
  · exact cert_53
  · exact cert_73
  · exact cert_101
  · exact cert_191
private lemma cert_18209845679 : Nat.Prime 18209845679 := by
  apply prime_certificate 18209845679 7 [(2,1,18209845678),(9104922839,1,49)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_9104922839
private lemma cert_18814015453 : Nat.Prime 18814015453 := by
  apply prime_certificate 18814015453 2 [(2,2,18814015452),(3,1,17224352967),(953,1,18741131315),(1645157,1,12310867315)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_953
  · exact cert_1645157
private lemma cert_19308743689 : Nat.Prime 19308743689 := by
  apply prime_certificate 19308743689 29 [(2,3,19308743688),(3,1,17151864872),(13,1,14939181869),(41,1,1375393989),(1509439,1,6952830923)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_41
  · exact cert_1509439
private lemma cert_20106645887 : Nat.Prime 20106645887 := by
  apply prime_certificate 20106645887 5 [(2,1,20106645886),(10053322943,1,25)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_10053322943
private lemma cert_22823916733 : Nat.Prime 22823916733 := by
  apply prime_certificate 22823916733 2 [(2,2,22823916732),(3,2,118341399),(113,1,12801287765),(131,1,1721508488),(42829,1,17270861815)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_113
  · exact cert_131
  · exact cert_42829
private lemma cert_23333333333 : Nat.Prime 23333333333 := by
  apply prime_certificate 23333333333 2 [(2,2,23333333332),(31,1,1320216188),(617,1,9402199864),(304979,1,4498946515)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_617
  · exact cert_304979
private lemma cert_24633068381 : Nat.Prime 24633068381 := by
  apply prime_certificate 24633068381 2 [(2,2,24633068380),(5,1,14234775512),(1231653419,1,1048576)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_1231653419
private lemma cert_25411343471 : Nat.Prime 25411343471 := by
  apply prime_certificate 25411343471 13 [(2,1,25411343470),(5,1,12599634784),(17,1,1702354173),(19,1,670917187),(733,1,25306714521),(10733,1,2737700747)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_19
  · exact cert_733
  · exact cert_10733
private lemma cert_26560027657 : Nat.Prime 26560027657 := by
  apply prime_certificate 26560027657 5 [(2,3,26560027656),(3,4,5048104454),(17,1,22778535504),(2411041,1,26557073422)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_2411041
private lemma cert_31368927179 : Nat.Prime 31368927179 := by
  apply prime_certificate 31368927179 2 [(2,1,31368927178),(163,1,26505513891),(96223703,1,13287325354)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_163
  · exact cert_96223703
private lemma cert_35294117647 : Nat.Prime 35294117647 := by
  apply prime_certificate 35294117647 3 [(2,1,35294117646),(3,1,10042499956),(5882352941,1,729)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5882352941
private lemma cert_39980986127 : Nat.Prime 39980986127 := by
  apply prime_certificate 39980986127 5 [(2,1,39980986126),(29,1,5919686545),(1801,1,28675370737),(382747,1,10310791355)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_29
  · exact cert_1801
  · exact cert_382747
private lemma cert_40000200001 : Nat.Prime 40000200001 := by
  apply prime_certificate 40000200001 7 [(2,6,40000200000),(3,1,200000),(5,5,1691747308),(163,1,31001174975),(409,1,8517558850)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_163
  · exact cert_409
private lemma cert_41717706103 : Nat.Prime 41717706103 := by
  apply prime_certificate 41717706103 3 [(2,1,41717706102),(3,3,20481464538),(587,1,20344577208),(1316099,1,17111042531)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_587
  · exact cert_1316099
private lemma cert_46904315197 : Nat.Prime 46904315197 := by
  apply prime_certificate 46904315197 2 [(2,2,46904315196),(3,1,26058968994),(23,1,21828262231),(223,1,4227984584),(269,1,38316307010),(2833,1,4245261220)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_23
  · exact cert_223
  · exact cert_269
  · exact cert_2833
private lemma cert_60965574647 : Nat.Prime 60965574647 := by
  apply prime_certificate 60965574647 5 [(2,1,60965574646),(131,1,55775330697),(232693033,1,19140047340)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_131
  · exact cert_232693033
private lemma cert_63683989601 : Nat.Prime 63683989601 := by
  apply prime_certificate 63683989601 6 [(2,5,63683989600),(5,2,45169384419),(7,1,43545590449),(11,1,57728600287),(71,1,11887639639),(14561,1,19033367890)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_11
  · exact cert_71
  · exact cert_14561
private lemma cert_75748295639 : Nat.Prime 75748295639 := by
  apply prime_certificate 75748295639 7 [(2,1,75748295638),(19,1,58120378319),(103,1,72964553310),(317,1,23236196741),(61051,1,9321617327)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_103
  · exact cert_317
  · exact cert_61051
private lemma cert_98814229249 : Nat.Prime 98814229249 := by
  apply prime_certificate 98814229249 29 [(2,8,98814229248),(3,1,33617206399),(7,1,90325632708),(647,1,93539704351),(28409,1,54271383085)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_647
  · exact cert_28409
private lemma cert_103534600019 : Nat.Prime 103534600019 := by
  apply prime_certificate 103534600019 2 [(2,1,103534600018),(47059,1,11884306056),(1100051,1,16450849877)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_47059
  · exact cert_1100051
private lemma cert_130981510537 : Nat.Prime 130981510537 := by
  apply prime_certificate 130981510537 5 [(2,3,130981510536),(3,1,14822101507),(33191,1,71191581081),(164429,1,7449979805)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_33191
  · exact cert_164429
private lemma cert_135502253543 : Nat.Prime 135502253543 := by
  apply prime_certificate 135502253543 5 [(2,1,135502253542),(73,1,3248011770),(928097627,1,58337127707)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_73
  · exact cert_928097627
private lemma cert_139303877821 : Nat.Prime 139303877821 := by
  apply prime_certificate 139303877821 2 [(2,2,139303877820),(3,1,119518216858),(5,1,7647387816),(23,1,42000864265),(100944839,1,88539260562)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_100944839
private lemma cert_148573551263 : Nat.Prime 148573551263 := by
  apply prime_certificate 148573551263 5 [(2,1,148573551262),(31,1,65957524629),(239,1,84001044622),(647,1,64665811607),(15497,1,38816474804)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_239
  · exact cert_647
  · exact cert_15497
private lemma cert_166303894177 : Nat.Prime 166303894177 := by
  apply prime_certificate 166303894177 5 [(2,5,166303894176),(3,4,40670895479),(7,2,45100817364),(1309397,1,83276104179)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_1309397
private lemma cert_166666333333 : Nat.Prime 166666333333 := by
  apply prime_certificate 166666333333 2 [(2,2,166666333332),(3,1,72031396613),(167,1,14153568102),(499,1,71945743625),(166667,1,1208150212)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_167
  · exact cert_499
  · exact cert_166667
private lemma cert_179321583569 : Nat.Prime 179321583569 := by
  apply prime_certificate 179321583569 3 [(2,4,179321583568),(193,1,78026079660),(1549,1,21112407421),(37489,1,110528622603)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_193
  · exact cert_1549
  · exact cert_37489
private lemma cert_182777102693 : Nat.Prime 182777102693 := by
  apply prime_certificate 182777102693 2 [(2,2,182777102692),(17,1,115315659942),(113,1,122268759432),(727,1,94661877250),(32719,1,151805931251)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_113
  · exact cert_727
  · exact cert_32719
private lemma cert_224371721659 : Nat.Prime 224371721659 := by
  apply prime_certificate 224371721659 2 [(2,1,224371721658),(3,1,115828134052),(7,1,105541147595),(19,1,93982470823),(23,1,146814499211),(109,1,208559645837),(112153,1,68742564175)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_19
  · exact cert_23
  · exact cert_109
  · exact cert_112153
private lemma cert_246955403983 : Nat.Prime 246955403983 := by
  apply prime_certificate 246955403983 3 [(2,1,246955403982),(3,1,133646710963),(7,1,123271194368),(5879890571,1,186490160744)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_5879890571
private lemma cert_266666666663 : Nat.Prime 266666666663 := by
  apply prime_certificate 266666666663 5 [(2,1,266666666662),(11,1,154730278832),(12121212121,1,185791048405)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_12121212121
private lemma cert_281896600327 : Nat.Prime 281896600327 := by
  apply prime_certificate 281896600327 3 [(2,1,281896600326),(3,1,23525766751),(11,1,203484251038),(739,1,169568955964),(5779649,1,280191983095)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_739
  · exact cert_5779649
private lemma cert_366026123839 : Nat.Prime 366026123839 := by
  apply prime_certificate 366026123839 3 [(2,1,366026123838),(3,1,117702594064),(11897,1,125741553999),(5127709,1,160196692840)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11897
  · exact cert_5127709
private lemma cert_368245303493 : Nat.Prime 368245303493 := by
  apply prime_certificate 368245303493 2 [(2,2,368245303492),(11,1,58790916881),(8369211443,1,284656780245)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_8369211443
private lemma cert_371401389041 : Nat.Prime 371401389041 := by
  apply prime_certificate 371401389041 3 [(2,4,371401389040),(5,1,46679307713),(11,1,137189612472),(23,1,175965327911),(743,1,95601747779),(24697,1,291627055373)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_23
  · exact cert_743
  · exact cert_24697
private lemma cert_394252672157 : Nat.Prime 394252672157 := by
  apply prime_certificate 394252672157 2 [(2,2,394252672156),(7,1,201204028640),(191,1,206656576135),(5413,1,33122795019),(13619,1,202339674048)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_191
  · exact cert_5413
  · exact cert_13619
private lemma cert_436388280019 : Nat.Prime 436388280019 := by
  apply prime_certificate 436388280019 3 [(2,1,436388280018),(3,1,125951882149),(109,1,86470330334),(113,1,401911425706),(5904959,1,165973303889)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_109
  · exact cert_113
  · exact cert_5904959
private lemma cert_445236589631 : Nat.Prime 445236589631 := by
  apply prime_certificate 445236589631 7 [(2,1,445236589630),(5,1,206824035054),(7,1,151582622438),(6360522709,1,306083905001)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_6360522709
private lemma cert_458659051637 : Nat.Prime 458659051637 := by
  apply prime_certificate 458659051637 2 [(2,2,458659051636),(373,1,256580822077),(307412233,1,140477977308)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_373
  · exact cert_307412233
private lemma cert_487724597177 : Nat.Prime 487724597177 := by
  apply prime_certificate 487724597177 3 [(2,3,487724597176),(60965574647,1,6561)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_60965574647
private lemma cert_523861873387 : Nat.Prime 523861873387 := by
  apply prime_certificate 523861873387 3 [(2,1,523861873386),(3,1,479681590088),(229,1,420349397453),(381267739,1,154099586215)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_229
  · exact cert_381267739
private lemma cert_690808694089 : Nat.Prime 690808694089 := by
  apply prime_certificate 690808694089 14 [(2,3,690808694088),(3,1,481291553225),(4349,1,419992461519),(6618463,1,571297595593)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4349
  · exact cert_6618463
private lemma cert_793700738021 : Nat.Prime 793700738021 := by
  apply prime_certificate 793700738021 2 [(2,2,793700738020),(5,1,239400840932),(23,1,8972941821),(1725436387,1,60753614391)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_23
  · exact cert_1725436387
private lemma cert_1041594173731 : Nat.Prime 1041594173731 := by
  apply prime_certificate 1041594173731 2 [(2,1,1041594173730),(3,4,164986627718),(5,1,987763887259),(11,1,431031447277),(116901703,1,242442893191)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_116901703
private lemma cert_1532735119897 : Nat.Prime 1532735119897 := by
  apply prime_certificate 1532735119897 5 [(2,3,1532735119896),(3,1,1070673600444),(3637,1,564732537480),(17559517,1,719707521778)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_3637
  · exact cert_17559517
private lemma cert_1578947368421 : Nat.Prime 1578947368421 := by
  apply prime_certificate 1578947368421 2 [(2,2,1578947368420),(5,1,1302055365543),(29,1,82949891291),(47,1,733403913686),(57921767,1,968510147581)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_29
  · exact cert_47
  · exact cert_57921767
private lemma cert_1629255929827 : Nat.Prime 1629255929827 := by
  apply prime_certificate 1629255929827 2 [(2,1,1629255929826),(3,1,399621516961),(7,1,862647792872),(439,1,1353205719303),(88364027,1,320614069634)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_439
  · exact cert_88364027
private lemma cert_1954958940491 : Nat.Prime 1954958940491 := by
  apply prime_certificate 1954958940491 2 [(2,1,1954958940490),(5,1,1073738770752),(5471,1,1646390285586),(35733119,1,1054095049797)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_5471
  · exact cert_35733119
private lemma cert_1966663333333 : Nat.Prime 1966663333333 := by
  apply prime_certificate 1966663333333 2 [(2,2,1966663333332),(3,3,331992687108),(18209845679,1,120132474630)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_18209845679
private lemma cert_1978752117269 : Nat.Prime 1978752117269 := by
  apply prime_certificate 1978752117269 2 [(2,2,1978752117268),(439,1,45493882797),(1126852003,1,1843587479414)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_439
  · exact cert_1126852003
private lemma cert_2230296254891 : Nat.Prime 2230296254891 := by
  apply prime_certificate 2230296254891 6 [(2,1,2230296254890),(5,1,1037754049840),(11,1,1826671447024),(29,1,105240304281),(699152431,1,2226967889869)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_29
  · exact cert_699152431
private lemma cert_2267954841013 : Nat.Prime 2267954841013 := by
  apply prime_certificate 2267954841013 6 [(2,2,2267954841012),(3,1,851963858771),(7,1,918884802641),(41,1,1224135773075),(233,1,1094989211184),(2826281,1,1595240724650)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_41
  · exact cert_233
  · exact cert_2826281
private lemma cert_2408809407181 : Nat.Prime 2408809407181 := by
  apply prime_certificate 2408809407181 6 [(2,2,2408809407180),(3,1,2269688755270),(5,1,929234781080),(11,1,454451190190),(151,1,616073491572),(457,1,1742248520533),(52889,1,1953724834372)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_11
  · exact cert_151
  · exact cert_457
  · exact cert_52889
private lemma cert_2419905747817 : Nat.Prime 2419905747817 := by
  apply prime_certificate 2419905747817 7 [(2,3,2419905747816),(3,3,2364093812597),(31,1,301702271556),(361395721,1,2298789883569)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_31
  · exact cert_361395721
private lemma cert_2633333333333 : Nat.Prime 2633333333333 := by
  apply prime_certificate 2633333333333 2 [(2,2,2633333333332),(13,1,398984068023),(19,1,530760046638),(461,1,2592499488507),(5781599,1,1670186620676)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_19
  · exact cert_461
  · exact cert_5781599
private lemma cert_3080599690073 : Nat.Prime 3080599690073 := by
  apply prime_certificate 3080599690073 3 [(2,3,3080599690072),(1667,1,78753055092),(230998777,1,1422279085857)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1667
  · exact cert_230998777
private lemma cert_3816844468747 : Nat.Prime 3816844468747 := by
  apply prime_certificate 3816844468747 2 [(2,1,3816844468746),(3,1,541264123720),(2719,1,3341886560676),(233961289,1,1895596564169)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2719
  · exact cert_233961289
private lemma cert_3960287398621 : Nat.Prime 3960287398621 := by
  apply prime_certificate 3960287398621 14 [(2,2,3960287398620),(3,4,1448238598194),(5,1,1982615122871),(7,1,3550148197009),(349231693,1,1803798730750)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_349231693
private lemma cert_4142857142857 : Nat.Prime 4142857142857 := by
  apply prime_certificate 4142857142857 10 [(2,3,4142857142856),(3,1,1658295510521),(160243,1,3101759352242),(1077233,1,4085792722287)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_160243
  · exact cert_1077233
private lemma cert_4728835511159 : Nat.Prime 4728835511159 := by
  apply prime_certificate 4728835511159 7 [(2,1,4728835511158),(11,1,3290966356862),(17,1,2916722685059),(47,1,2035806468022),(73,1,254751107217),(1109,1,3089333724317),(3323,1,2468635527500)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_17
  · exact cert_47
  · exact cert_73
  · exact cert_1109
  · exact cert_3323
private lemma cert_4956290494283 : Nat.Prime 4956290494283 := by
  apply prime_certificate 4956290494283 2 [(2,1,4956290494282),(79,1,4915037955816),(31368927179,1,1601124313889)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_79
  · exact cert_31368927179
private lemma cert_5476373350141 : Nat.Prime 5476373350141 := by
  apply prime_certificate 5476373350141 2 [(2,2,5476373350140),(3,1,4009202435605),(5,1,2300902663846),(7,1,4040585561652),(11,1,3937441170016),(283,1,94876122834),(4188559,1,1699541502362)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_11
  · exact cert_283
  · exact cert_4188559
private lemma cert_5832344790431 : Nat.Prime 5832344790431 := by
  apply prime_certificate 5832344790431 11 [(2,1,5832344790430),(5,1,2806313600312),(31,1,2631795831230),(18814015453,1,1055993097182)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_31
  · exact cert_18814015453
private lemma cert_6086248789889 : Nat.Prime 6086248789889 := by
  apply prime_certificate 6086248789889 3 [(2,7,6086248789888),(47,1,1868680725264),(12511,1,5366942054767),(80863,1,1765010462322)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_47
  · exact cert_12511
  · exact cert_80863
private lemma cert_6225639748459 : Nat.Prime 6225639748459 := by
  apply prime_certificate 6225639748459 12 [(2,1,6225639748458),(3,1,4950717598230),(13,1,2783728550841),(113,1,4894119011142),(706335347,1,1807877983557)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_113
  · exact cert_706335347
private lemma cert_7142857142857 : Nat.Prime 7142857142857 := by
  apply prime_certificate 7142857142857 5 [(2,3,7142857142856),(3,1,1878887558775),(19,1,3083868202586),(191,1,696324491933),(4363,1,5555004722151),(18797,1,2474695534486)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_19
  · exact cert_191
  · exact cert_4363
  · exact cert_18797
private lemma cert_8158401320011 : Nat.Prime 8158401320011 := by
  apply prime_certificate 8158401320011 2 [(2,1,8158401320010),(3,1,2650361324697),(5,1,262734491323),(23,1,61950875082),(113,1,5045254425477),(104635133,1,4994764584407)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_113
  · exact cert_104635133
private lemma cert_8695652173913 : Nat.Prime 8695652173913 := by
  apply prime_certificate 8695652173913 3 [(2,3,8695652173912),(11,1,2637365330818),(98814229249,1,6339542914560)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_98814229249
private lemma cert_8893970214851 : Nat.Prime 8893970214851 := by
  apply prime_certificate 8893970214851 6 [(2,1,8893970214850),(5,2,2486256325472),(7,1,4991211779083),(25411343471,1,5888556463020)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_7
  · exact cert_25411343471
private lemma cert_9262816640867 : Nat.Prime 9262816640867 := by
  apply prime_certificate 9262816640867 2 [(2,1,9262816640866),(166871,1,4658916826980),(27754423,1,1216090526712)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_166871
  · exact cert_27754423
private lemma cert_11985318626233 : Nat.Prime 11985318626233 := by
  apply prime_certificate 11985318626233 5 [(2,3,11985318626232),(3,1,3206229997502),(7,1,9090688028260),(1559,1,3161631100332),(45760861,1,3257147004229)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_1559
  · exact cert_45760861
private lemma cert_16666333333333 : Nat.Prime 16666333333333 := by
  apply prime_certificate 16666333333333 5 [(2,2,16666333333332),(3,1,10981981774444),(881,1,12380600832974),(1741,1,8893087457251),(905491,1,3834031276168)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_881
  · exact cert_1741
  · exact cert_905491
private lemma cert_18348623853211 : Nat.Prime 18348623853211 := by
  apply prime_certificate 18348623853211 7 [(2,1,18348623853210),(3,4,11338653118917),(5,1,16113521806947),(7,2,10966803721897),(443,1,13400388734281),(521,1,16346291403448),(2003,1,4461911021988)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_443
  · exact cert_521
  · exact cert_2003
private lemma cert_29666666666333 : Nat.Prime 29666666666333 := by
  apply prime_certificate 29666666666333 2 [(2,2,29666666666332),(17,1,3913922970422),(449,1,1374265318195),(8521,1,3397814909064),(114031,1,23568050570523)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_449
  · exact cert_8521
  · exact cert_114031
private lemma cert_30968571463001 : Nat.Prime 30968571463001 := by
  apply prime_certificate 30968571463001 3 [(2,3,30968571463000),(5,3,22626694280456),(1297,1,6330688046580),(3691,1,5246558765021),(6469,1,15228724845010)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_1297
  · exact cert_3691
  · exact cert_6469
private lemma cert_35270820896401 : Nat.Prime 35270820896401 := by
  apply prime_certificate 35270820896401 7 [(2,4,35270820896400),(3,2,4960909521550),(5,2,2802731115393),(12739,1,6942785211894),(769091,1,7910479945990)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_12739
  · exact cert_769091
private lemma cert_55172064169213 : Nat.Prime 55172064169213 := by
  apply prime_certificate 55172064169213 2 [(2,2,55172064169212),(3,1,21905228774124),(761,1,28817889154770),(5081,1,51780356675382),(1189061,1,50464451309260)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_761
  · exact cert_5081
  · exact cert_1189061
private lemma cert_91103667583783 : Nat.Prime 91103667583783 := by
  apply prime_certificate 91103667583783 5 [(2,1,91103667583782),(3,1,67940859389400),(7,2,68188145119834),(401,1,44285562184638),(772759153,1,77712051293921)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_401
  · exact cert_772759153
private lemma cert_91453971735251 : Nat.Prime 91453971735251 := by
  apply prime_certificate 91453971735251 6 [(2,1,91453971735250),(5,3,50320590365522),(29,1,38713066714395),(12614340929,1,35261119012658)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_29
  · exact cert_12614340929
private lemma cert_111350009036867 : Nat.Prime 111350009036867 := by
  apply prime_certificate 111350009036867 2 [(2,1,111350009036866),(19,1,22626663883573),(664997,1,61464247948348),(4406431,1,53858476553056)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_664997
  · exact cert_4406431
private lemma cert_114342530449913 : Nat.Prime 114342530449913 := by
  apply prime_certificate 114342530449913 3 [(2,3,114342530449912),(17,1,65935348425289),(53,1,70601995337796),(397,1,19638833405473),(39957887,1,25582575948974)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_53
  · exact cert_397
  · exact cert_39957887
private lemma cert_130188679245283 : Nat.Prime 130188679245283 := by
  apply prime_certificate 130188679245283 2 [(2,1,130188679245282),(3,1,4113827457034),(7,1,111768791706333),(10427,1,23695186732462),(297279223,1,121429550190018)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_10427
  · exact cert_297279223
private lemma cert_161107257960511 : Nat.Prime 161107257960511 := by
  apply prime_certificate 161107257960511 6 [(2,1,161107257960510),(3,1,124398051770376),(5,1,43060239342822),(41,1,88576180667506),(130981510537,1,134470960958377)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_41
  · exact cert_130981510537
private lemma cert_191864527496269 : Nat.Prime 191864527496269 := by
  apply prime_certificate 191864527496269 2 [(2,2,191864527496268),(3,1,120468266977413),(11,1,107577551710726),(16759,1,115653842262404),(86730661,1,22482792318280)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_16759
  · exact cert_86730661
private lemma cert_196666666666333 : Nat.Prime 196666666666333 := by
  apply prime_certificate 196666666666333 2 [(2,2,196666666666332),(3,1,177452778023349),(18341,1,9807158699619),(893565721,1,102962889604899)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_18341
  · exact cert_893565721
private lemma cert_266666633333333 : Nat.Prime 266666633333333 := by
  apply prime_certificate 266666633333333 2 [(2,2,266666633333332),(85607,1,110367855853339),(778752419,1,62800175240295)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_85607
  · exact cert_778752419
private lemma cert_295271703820531 : Nat.Prime 295271703820531 := by
  apply prime_certificate 295271703820531 2 [(2,1,295271703820530),(3,3,59739964143770),(5,1,99353392846693),(23,1,117710656803905),(31,1,119144399084560),(1533799303,1,218257351056991)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_31
  · exact cert_1533799303
private lemma cert_423371411275213 : Nat.Prime 423371411275213 := by
  apply prime_certificate 423371411275213 2 [(2,2,423371411275212),(3,2,140486521225370),(1877,1,49800058280696),(42697,1,261645996963825),(146743,1,164822089232587)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1877
  · exact cert_42697
  · exact cert_146743
private lemma cert_452894438138479 : Nat.Prime 452894438138479 := by
  apply prime_certificate 452894438138479 7 [(2,1,452894438138478),(3,1,187642471622010),(7,1,161859396232456),(29,1,294120350888885),(197,1,229343485423087),(257,1,3823229938670),(683,1,221412496173697),(10753,1,30764583848644)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_29
  · exact cert_197
  · exact cert_257
  · exact cert_683
  · exact cert_10753
private lemma cert_471060311829599 : Nat.Prime 471060311829599 := by
  apply prime_certificate 471060311829599 7 [(2,1,471060311829598),(23,2,453359612515770),(445236589631,1,123591007179950)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_23
  · exact cert_445236589631
private lemma cert_555256076241487 : Nat.Prime 555256076241487 := by
  apply prime_certificate 555256076241487 3 [(2,1,555256076241486),(3,1,369223975093511),(181,1,278498017493843),(31907,1,25199708249572),(16024243,1,6129977558921)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_181
  · exact cert_31907
  · exact cert_16024243
private lemma cert_657738043246861 : Nat.Prime 657738043246861 := by
  apply prime_certificate 657738043246861 2 [(2,2,657738043246860),(3,1,298999912213008),(5,1,456934076541047),(2707,1,163598547073431),(4049612383,1,280445009140816)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_2707
  · exact cert_4049612383
private lemma cert_778076597832829 : Nat.Prime 778076597832829 := by
  apply prime_certificate 778076597832829 10 [(2,2,778076597832828),(3,1,651887702701429),(7,1,506656604206677),(9262816640867,1,566663509959984)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_9262816640867
private lemma cert_846262341325811 : Nat.Prime 846262341325811 := by
  apply prime_certificate 846262341325811 2 [(2,1,846262341325810),(5,1,32790348294391),(113,1,412597514976370),(509,1,682324231950742),(1471325593,1,728155951186027)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_113
  · exact cert_509
  · exact cert_1471325593
private lemma cert_1057342761912761 : Nat.Prime 1057342761912761 := by
  apply prime_certificate 1057342761912761 3 [(2,3,1057342761912760),(5,1,956452397983434),(19,1,940854963215975),(653,1,1009181757139784),(2130536717,1,549225699502747)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_19
  · exact cert_653
  · exact cert_2130536717
private lemma cert_1333333333333333 : Nat.Prime 1333333333333333 := by
  apply prime_certificate 1333333333333333 5 [(2,2,1333333333333332),(3,2,1298923697606674),(31,1,293510161718184),(37,1,1201673631463073),(41,1,605742180842043),(271,1,366044266496326),(2906161,1,158116185938921)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_31
  · exact cert_37
  · exact cert_41
  · exact cert_271
  · exact cert_2906161
private lemma cert_1615502816371439 : Nat.Prime 1615502816371439 := by
  apply prime_certificate 1615502816371439 7 [(2,1,1615502816371438),(17,1,832589744690137),(31,1,915407772120996),(1532735119897,1,941312174400869)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_31
  · exact cert_1532735119897
private lemma cert_1916066697868693 : Nat.Prime 1916066697868693 := by
  apply prime_certificate 1916066697868693 2 [(2,2,1916066697868692),(3,4,271427689717949),(29,1,58300762935901),(421,1,37927441078431),(484379237,1,4565988927547)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_29
  · exact cert_421
  · exact cert_484379237
private lemma cert_1939657176994177 : Nat.Prime 1939657176994177 := by
  apply prime_certificate 1939657176994177 5 [(2,7,1939657176994176),(3,3,16438549222730),(97,1,633835852757118),(43963,1,886384691478083),(131611,1,850440985988065)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_97
  · exact cert_43963
  · exact cert_131611
private lemma cert_2255125284738041 : Nat.Prime 2255125284738041 := by
  apply prime_certificate 2255125284738041 17 [(2,3,2255125284738040),(5,1,880857905508765),(11,1,405083888464363),(13,1,1670787540863864),(394252672157,1,116574513883112)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_11
  · exact cert_13
  · exact cert_394252672157
private lemma cert_2608695652173913 : Nat.Prime 2608695652173913 := by
  apply prime_certificate 2608695652173913 5 [(2,3,2608695652173912),(3,2,1725910214642024),(7,1,2260323812807038),(19,1,620234463282667),(739,1,956699404816747),(1187,1,1537090020885360),(310559,1,2459507096720887)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_19
  · exact cert_739
  · exact cert_1187
  · exact cert_310559
private lemma cert_2631578947368421 : Nat.Prime 2631578947368421 := by
  apply prime_certificate 2631578947368421 2 [(2,2,2631578947368420),(3,1,2350681093999550),(5,1,684223844285119),(7,1,1232855398190180),(23,1,2126102950356602),(739,1,1328046183552829),(1187,1,1405050463011658),(310559,1,2469217106771337)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_23
  · exact cert_739
  · exact cert_1187
  · exact cert_310559
private lemma cert_2663333333333333 : Nat.Prime 2663333333333333 := by
  apply prime_certificate 2663333333333333 2 [(2,2,2663333333333332),(11,1,2238260203176070),(43,1,1833969799079192),(53,1,931600211613606),(26560027657,1,1648754667523680)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_43
  · exact cert_53
  · exact cert_26560027657
private lemma cert_2737500572956021 : Nat.Prime 2737500572956021 := by
  apply prime_certificate 2737500572956021 2 [(2,2,2737500572956020),(3,1,875299196150772),(5,1,654304580299629),(1999,1,1335506624856054),(22823916733,1,542313326354628)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_1999
  · exact cert_22823916733
private lemma cert_2965634280865507 : Nat.Prime 2965634280865507 := by
  apply prime_certificate 2965634280865507 2 [(2,1,2965634280865506),(3,1,204785152701457),(229,1,520917371373659),(507347,1,500306649321382),(4254277,1,206219895267933)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_229
  · exact cert_507347
  · exact cert_4254277
private lemma cert_3511883646683221 : Nat.Prime 3511883646683221 := by
  apply prime_certificate 3511883646683221 11 [(2,2,3511883646683220),(3,1,2696203168261074),(5,1,516830476640479),(19,1,3233779981195575),(3080599690073,1,191308250993822)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_19
  · exact cert_3080599690073
private lemma cert_6798544793087767 : Nat.Prime 6798544793087767 := by
  apply prime_certificate 6798544793087767 5 [(2,1,6798544793087766),(3,1,2521235058841583),(17,1,5665176390758784),(181,1,2393588348385505),(368245303493,1,5696137019255391)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_17
  · exact cert_181
  · exact cert_368245303493
private lemma cert_12401411560462303 : Nat.Prime 12401411560462303 := by
  apply prime_certificate 12401411560462303 5 [(2,1,12401411560462302),(3,1,11327404846416098),(7,1,9588308392758737),(295271703820531,1,6087285205349503)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_295271703820531
private lemma cert_12608695652173913 : Nat.Prime 12608695652173913 := by
  apply prime_certificate 12608695652173913 3 [(2,3,12608695652173912),(8623,1,827654975643869),(182777102693,1,1971520795007182)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_8623
  · exact cert_182777102693
private lemma cert_15241370805907669 : Nat.Prime 15241370805907669 := by
  apply prime_certificate 15241370805907669 2 [(2,2,15241370805907668),(3,2,14904947845018172),(423371411275213,1,68719476736)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_423371411275213
private lemma cert_19666666633333333 : Nat.Prime 19666666633333333 := by
  apply prime_certificate 19666666633333333 2 [(2,2,19666666633333332),(3,1,14631448332993686),(281,1,16994707713597917),(5832344790431,1,11439302843182477)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_281
  · exact cert_5832344790431
private lemma cert_23333333333333333 : Nat.Prime 23333333333333333 := by
  apply prime_certificate 23333333333333333 2 [(2,2,23333333333333332),(53,1,13302564934431279),(46153,1,17764279584683611),(2384739737,1,890094426494599)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_53
  · exact cert_46153
  · exact cert_2384739737
private lemma cert_31683079579113353 : Nat.Prime 31683079579113353 := by
  apply prime_certificate 31683079579113353 3 [(2,3,31683079579113352),(13,1,2080182267628031),(17,1,12324543725261080),(139,1,19476449885191816),(5227,1,9812997580987918),(24664813,1,22773454211089734)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_17
  · exact cert_139
  · exact cert_5227
  · exact cert_24664813
private lemma cert_40791268758526603 : Nat.Prime 40791268758526603 := by
  apply prime_certificate 40791268758526603 2 [(2,1,40791268758526602),(3,1,3061041128608055),(6798544793087767,1,64)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_6798544793087767
private lemma cert_49991115941682943 : Nat.Prime 49991115941682943 := by
  apply prime_certificate 49991115941682943 3 [(2,1,49991115941682942),(3,1,42245434776094738),(13,1,24680510760407229),(17,1,42613389604667795),(103,1,48977918907057320),(366026123839,1,39511666150395422)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_17
  · exact cert_103
  · exact cert_366026123839
private lemma cert_55555486111111111 : Nat.Prime 55555486111111111 := by
  apply prime_certificate 55555486111111111 3 [(2,1,55555486111111110),(3,1,26792897251885630),(5,1,33420614869103398),(17,1,2978656689425922),(67,1,15323439206147805),(223,1,51619709336410199),(1061,1,35169864521912226),(6871661,1,48194405014075946)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_17
  · exact cert_67
  · exact cert_223
  · exact cert_1061
  · exact cert_6871661
private lemma cert_58208955223880597 : Nat.Prime 58208955223880597 := by
  apply prime_certificate 58208955223880597 2 [(2,2,58208955223880596),(29837,1,15316467136721687),(487724597177,1,43970426698384745)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_29837
  · exact cert_487724597177
private lemma cert_79217605802356559 : Nat.Prime 79217605802356559 := by
  apply prime_certificate 79217605802356559 13 [(2,1,79217605802356558),(1279,1,66995845382015105),(30968571463001,1,24618360767425894)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_1279
  · exact cert_30968571463001
private lemma cert_80909090909090909 : Nat.Prime 80909090909090909 := by
  apply prime_certificate 80909090909090909 2 [(2,2,80909090909090908),(1019,1,10455149563227906),(7817,1,67067183971939657),(49177,1,45476203501067229),(51637,1,72247314238997817)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_1019
  · exact cert_7817
  · exact cert_49177
  · exact cert_51637
private lemma cert_139534883488372093 : Nat.Prime 139534883488372093 := by
  apply prime_certificate 139534883488372093 2 [(2,2,139534883488372092),(3,1,86384317585918442),(7,1,103802989628249220),(47,1,507603305593161),(983,1,132684473500100844),(3943,1,105108861081057136),(9118541,1,126070759479520519)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_47
  · exact cert_983
  · exact cert_3943
  · exact cert_9118541
private lemma cert_166666333333333333 : Nat.Prime 166666333333333333 := by
  apply prime_certificate 166666333333333333 2 [(2,2,166666333333333332),(3,1,64803746041897106),(7019,1,47510779799805408),(1978752117269,1,165632339388541249)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7019
  · exact cert_1978752117269
private lemma cert_266666666633333333 : Nat.Prime 266666666633333333 := by
  apply prime_certificate 266666666633333333 2 [(2,2,266666666633333332),(7853,1,104546157535978276),(120299,1,10424305642125615),(70568539,1,178254220055992627)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7853
  · exact cert_120299
  · exact cert_70568539
private lemma cert_272500046982766721 : Nat.Prime 272500046982766721 := by
  apply prime_certificate 272500046982766721 7 [(2,7,272500046982766720),(5,1,187567645383848881),(13,1,141225390121177112),(23227,1,12413667295736384),(1410100723,1,20182794160698914)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_13
  · exact cert_23227
  · exact cert_1410100723
private lemma cert_282512477587343441 : Nat.Prime 282512477587343441 := by
  apply prime_certificate 282512477587343441 6 [(2,4,282512477587343440),(5,1,266483257325926506),(29,1,238760482802800200),(2203,1,204475078979856024),(7789,1,31275622125335364),(7096651,1,268892025913250340)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_29
  · exact cert_2203
  · exact cert_7789
  · exact cert_7096651
private lemma cert_306896551724137931 : Nat.Prime 306896551724137931 := by
  apply prime_certificate 306896551724137931 6 [(2,1,306896551724137930),(5,1,253599482712340249),(4601323,1,28148958169264033),(6669745891,1,163978163279528662)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_4601323
  · exact cert_6669745891
private lemma cert_374478330658105939 : Nat.Prime 374478330658105939 := by
  apply prime_certificate 374478330658105939 2 [(2,1,374478330658105938),(3,1,27850407764997648),(11,1,357255943800294992),(1973,1,36928403683959626),(15817,1,347664531286130063),(181815773,1,234435841453389232)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_1973
  · exact cert_15817
  · exact cert_181815773
private lemma cert_443563114107586943 : Nat.Prime 443563114107586943 := by
  apply prime_certificate 443563114107586943 5 [(2,1,443563114107586942),(7,1,374994064076664418),(31683079579113353,1,6103515625)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_31683079579113353
private lemma cert_446140881376096763 : Nat.Prime 446140881376096763 := by
  apply prime_certificate 446140881376096763 2 [(2,1,446140881376096762),(37,1,186340298161444983),(38327,1,168991211617946046),(285767,1,185797853406803575),(550457,1,137266116697738327)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_38327
  · exact cert_285767
  · exact cert_550457
private lemma cert_463087248322147651 : Nat.Prime 463087248322147651 := by
  apply prime_certificate 463087248322147651 3 [(2,1,463087248322147650),(3,4,228682332360493369),(5,2,102491642989247938),(114342530449913,1,373880293550188549)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_114342530449913
private lemma cert_488987912884405807 : Nat.Prime 488987912884405807 := by
  apply prime_certificate 488987912884405807 3 [(2,1,488987912884405806),(3,4,478032570946295322),(3803,1,40175357624228043),(793700738021,1,8038908268640375)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_3803
  · exact cert_793700738021
private lemma cert_575539568345323741 : Nat.Prime 575539568345323741 := by
  apply prime_certificate 575539568345323741 6 [(2,2,575539568345323740),(3,1,353533075426511860),(5,1,437464303805844412),(4024357,1,532195092920421081),(2383567397,1,313324543282178282)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_4024357
  · exact cert_2383567397
private lemma cert_666665833333333333 : Nat.Prime 666665833333333333 := by
  apply prime_certificate 666665833333333333 5 [(2,2,666665833333333332),(3,1,9654559292852838),(55555486111111111,1,244140625)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_55555486111111111
private lemma cert_907828790424713819 : Nat.Prime 907828790424713819 := by
  apply prime_certificate 907828790424713819 2 [(2,1,907828790424713818),(541,1,250739609803942912),(21010921,1,425615060067891333),(39932969,1,331310151157521023)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_541
  · exact cert_21010921
  · exact cert_39932969
private lemma cert_913989226626187729 : Nat.Prime 913989226626187729 := by
  apply prime_certificate 913989226626187729 7 [(2,4,913989226626187728),(3,1,3772311830468843),(1237,1,781935648894043169),(508229,1,556838155885950670),(30288007,1,715260762896900604)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1237
  · exact cert_508229
  · exact cert_30288007
private lemma cert_1251251251001001001 : Nat.Prime 1251251251001001001 := by
  apply prime_certificate 1251251251001001001 13 [(2,3,1251251251001001000),(3,3,894707274930868431),(5,3,847158290843836667),(107,1,1028122382422067416),(333667,1,44492668225700194),(1298027,1,1040400173084755)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_107
  · exact cert_333667
  · exact cert_1298027
private lemma cert_1635000281896600327 : Nat.Prime 1635000281896600327 := by
  apply prime_certificate 1635000281896600327 6 [(2,1,1635000281896600326),(3,1,1497535619393732785),(272500046982766721,1,46656)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_272500046982766721
private lemma cert_1666333333333333333 : Nat.Prime 1666333333333333333 := by
  apply prime_certificate 1666333333333333333 2 [(2,2,1666333333333333332),(3,2,181715162359792137),(37,1,353626008972544482),(43,1,212228618175977414),(53,1,1207576296100174056),(4861,1,967800512083405553),(8467,1,922880808010641426),(13337,1,468275161378883858)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_43
  · exact cert_53
  · exact cert_4861
  · exact cert_8467
  · exact cert_13337
private lemma cert_2516910546055687627 : Nat.Prime 2516910546055687627 := by
  apply prime_certificate 2516910546055687627 2 [(2,1,2516910546055687626),(3,1,2241614735257245042),(13,1,824880179303263892),(67,1,354092407716942516),(5457701,1,163788279978432207),(88244701,1,470437351016598408)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_67
  · exact cert_5457701
  · exact cert_88244701
private lemma cert_2666663333333333333 : Nat.Prime 2666663333333333333 := by
  apply prime_certificate 2666663333333333333 2 [(2,2,2666663333333333332),(666665833333333333,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_666665833333333333
private lemma cert_4623406720741599073 : Nat.Prime 4623406720741599073 := by
  apply prime_certificate 4623406720741599073 5 [(2,5,4623406720741599072),(3,1,4267899647189177660),(41,1,3906885014340505275),(193,1,3994604757858167955),(6086248789889,1,3407969845270559900)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_41
  · exact cert_193
  · exact cert_6086248789889
private lemma cert_5712857142857142857 : Nat.Prime 5712857142857142857 := by
  apply prime_certificate 5712857142857142857 3 [(2,3,5712857142857142856),(180317,1,3137935668771651212),(3960287398621,1,2873682202628558942)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_180317
  · exact cert_3960287398621
private lemma cert_6431131121933290453 : Nat.Prime 6431131121933290453 := by
  apply prime_certificate 6431131121933290453 5 [(2,2,6431131121933290452),(3,1,2194438352569605964),(4813,1,5501789650615303714),(111350009036867,1,1001166917212183159)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_4813
  · exact cert_111350009036867
private lemma cert_15968272107873129949 : Nat.Prime 15968272107873129949 := by
  apply prime_certificate 15968272107873129949 2 [(2,2,15968272107873129948),(3,2,9278862011456274849),(443563114107586943,1,68719476736)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_443563114107586943
private lemma cert_16633333333333333333 : Nat.Prime 16633333333333333333 := by
  apply prime_certificate 16633333333333333333 2 [(2,2,16633333333333333332),(3,2,4249182000403916712),(47,1,548076346937528337),(9598427,1,5883534863795525587),(1024186073,1,16353865027678087023)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_47
  · exact cert_9598427
  · exact cert_1024186073
private lemma cert_17325729136586774473 : Nat.Prime 17325729136586774473 := by
  apply prime_certificate 17325729136586774473 5 [(2,3,17325729136586774472),(3,1,14214483451746097755),(443089,1,11478908422480840844),(1629255929827,1,4341821896665355959)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_443089
  · exact cert_1629255929827
private lemma cert_23076923076923076923 : Nat.Prime 23076923076923076923 := by
  apply prime_certificate 23076923076923076923 2 [(2,1,23076923076923076922),(11,1,8603944182113563268),(1499,1,9810814429852145970),(191671,1,20130339085439697041),(3650876819,1,9808260150488246911)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_1499
  · exact cert_191671
  · exact cert_3650876819
private lemma cert_23803856224470364199 : Nat.Prime 23803856224470364199 := by
  apply prime_certificate 23803856224470364199 11 [(2,1,23803856224470364198),(13,1,12094866901978216174),(277,1,23494475973409084631),(1700059,1,5672250033051641215),(1944151961,1,16223670739763516311)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_277
  · exact cert_1700059
  · exact cert_1944151961
private lemma cert_24434941905925473427 : Nat.Prime 24434941905925473427 := by
  apply prime_certificate 24434941905925473427 3 [(2,1,24434941905925473426),(3,1,8394490387857067335),(7,1,16222025096975918982),(43,1,947387092901438514),(71,1,21151745088611665662),(241,1,15197928463202483400),(221587,1,7356867321931832341),(3568403,1,4035663157900970656)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_43
  · exact cert_71
  · exact cert_241
  · exact cert_221587
  · exact cert_3568403
private lemma cert_26666666663333333333 : Nat.Prime 26666666663333333333 := by
  apply prime_certificate 26666666663333333333 2 [(2,2,26666666663333333332),(37177157,1,23255898936179730317),(179321583569,1,23213635648425208717)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_37177157
  · exact cert_179321583569
private lemma cert_28533268013864071621 : Nat.Prime 28533268013864071621 := by
  apply prime_certificate 28533268013864071621 10 [(2,2,28533268013864071620),(3,1,10568036409769409153),(5,1,555331094693901724),(2859551,1,19806906925694056492),(166303894177,1,10914535436558062892)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_2859551
  · exact cert_166303894177
private lemma cert_32362459546925566343 : Nat.Prime 32362459546925566343 := by
  apply prime_certificate 32362459546925566343 5 [(2,1,32362459546925566342),(149,1,849721821735858613),(3079,1,6889905161380420460),(35270820896401,1,6098141073846842812)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_149
  · exact cert_3079
  · exact cert_35270820896401
private lemma cert_46153846076923076923 : Nat.Prime 46153846076923076923 := by
  apply prime_certificate 46153846076923076923 5 [(2,1,46153846076923076922),(3,2,13334069937925601359),(43,1,2903099703204658270),(17891,1,11100099343363094688),(238759,1,40433882254544105282),(13959587,1,1434004812112766778)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_43
  · exact cert_17891
  · exact cert_238759
  · exact cert_13959587
private lemma cert_52862141955640069277 : Nat.Prime 52862141955640069277 := by
  apply prime_certificate 52862141955640069277 2 [(2,2,52862141955640069276),(7,1,30963129253869208779),(19,1,16180696543008530902),(67,1,30927013872453130496),(5292817,1,41359827132799851347),(280202137,1,26513200513332809377)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_67
  · exact cert_5292817
  · exact cert_280202137
private lemma cert_60265897155978654221 : Nat.Prime 60265897155978654221 := by
  apply prime_certificate 60265897155978654221 2 [(2,2,60265897155978654220),(5,1,43464973457436167981),(3527,1,52816319935201622064),(6133,1,46517284703082400229),(139303877821,1,39996008579488827123)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_3527
  · exact cert_6133
  · exact cert_139303877821
private lemma cert_62518885913452918069 : Nat.Prime 62518885913452918069 := by
  apply prime_certificate 62518885913452918069 6 [(2,2,62518885913452918068),(3,2,42587801832911115874),(7,1,55969233189962332132),(197,1,7071144992415905670),(1823,1,16341091670710768933),(690808694089,1,38524797007737638169)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_197
  · exact cert_1823
  · exact cert_690808694089
private lemma cert_78640449438202247191 : Nat.Prime 78640449438202247191 := by
  apply prime_certificate 78640449438202247191 12 [(2,1,78640449438202247190),(3,1,78548045744944784467),(5,1,4518692943151803083),(7,1,47786020200321059440),(374478330658105939,1,66484283798488329323)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_374478330658105939
private lemma cert_127142857142857142857 : Nat.Prime 127142857142857142857 := by
  apply prime_certificate 127142857142857142857 5 [(2,3,127142857142857142856),(3,2,9278860281157762020),(127,1,122083130765285506507),(2539,1,59733460192548829637),(5476373350141,1,74426774829234152771)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_127
  · exact cert_2539
  · exact cert_5476373350141
private lemma cert_142857142842857142857 : Nat.Prime 142857142842857142857 := by
  apply prime_certificate 142857142842857142857 3 [(2,3,142857142842857142856),(13,1,12949718810382861143),(23,1,1582129605907783777),(23641403,1,5823944747268349835),(2526198881,1,104024760391273841254)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_23
  · exact cert_23641403
  · exact cert_2526198881
private lemma cert_146341463390243902439 : Nat.Prime 146341463390243902439 := by
  apply prime_certificate 146341463390243902439 14 [(2,1,146341463390243902438),(7,1,134338413876158100521),(37,1,52576072604119573286),(282512477587343441,1,144387250669558426267)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_37
  · exact cert_282512477587343441
private lemma cert_166633333333333333333 : Nat.Prime 166633333333333333333 := by
  apply prime_certificate 166633333333333333333 2 [(2,2,166633333333333333332),(3,1,14931591156765255239),(19,1,135912658452913106069),(193,1,16711199230044402203),(26711221,1,33535678143415999985),(141767273,1,16427365801214139070)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_19
  · exact cert_193
  · exact cert_26711221
  · exact cert_141767273
private lemma cert_217436617570775395367 : Nat.Prime 217436617570775395367 := by
  apply prime_certificate 217436617570775395367 5 [(2,1,217436617570775395366),(7,1,121418927912428680145),(19961,1,185413803439099911116),(778076597832829,1,70081875699314112668)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19961
  · exact cert_778076597832829
private lemma cert_266666666663333333333 : Nat.Prime 266666666663333333333 := by
  apply prime_certificate 266666666663333333333 5 [(2,2,266666666663333333332),(13,1,138387772159697054861),(139,1,160795836204040876742),(229,1,65699890001793910399),(161107257960511,1,196889148031992120580)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_139
  · exact cert_229
  · exact cert_161107257960511
private lemma cert_734094616639477977161 : Nat.Prime 734094616639477977161 := by
  apply prime_certificate 734094616639477977161 3 [(2,3,734094616639477977160),(5,1,507682479720722504427),(8092033,1,110093335316070735968),(2267954841013,1,223190269980888844154)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_8092033
  · exact cert_2267954841013
private lemma cert_776699029126213592233 : Nat.Prime 776699029126213592233 := by
  apply prime_certificate 776699029126213592233 15 [(2,3,776699029126213592232),(3,1,600432323122267897197),(32362459546925566343,1,351368038399705819498)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_32362459546925566343
private lemma cert_1210429150777797954119 : Nat.Prime 1210429150777797954119 := by
  apply prime_certificate 1210429150777797954119 7 [(2,1,1210429150777797954118),(263,1,1065160933061660967275),(1201,1,522099596964657445922),(1916066697868693,1,549756698792759344947)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_263
  · exact cert_1201
  · exact cert_1916066697868693
private lemma cert_1222854526826294677339 : Nat.Prime 1222854526826294677339 := by
  apply prime_certificate 1222854526826294677339 2 [(2,1,1222854526826294677338),(3,1,618325819387931479888),(467036117,1,532827628439887454460),(436388280019,1,863328763097139178008)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_467036117
  · exact cert_436388280019
private lemma cert_1339778370002434569043 : Nat.Prime 1339778370002434569043 := by
  apply prime_certificate 1339778370002434569043 2 [(2,1,1339778370002434569042),(3,1,734558260346762316086),(11,1,167249878076490546685),(1063,1,598720900438331828858),(3853,1,5238199126068746680),(4956290494283,1,428986708587751199771)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_11
  · exact cert_1063
  · exact cert_3853
  · exact cert_4956290494283
private lemma cert_1388888888611111111111 : Nat.Prime 1388888888611111111111 := by
  apply prime_certificate 1388888888611111111111 30 [(2,1,1388888888611111111110),(3,1,624861248279722286772),(5,1,370272455070778863724),(37,1,671547958962361218714),(1251251251001001001,1,628472745740360091254)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_37
  · exact cert_1251251251001001001
private lemma cert_1468189233278955954323 : Nat.Prime 1468189233278955954323 := by
  apply prime_certificate 1468189233278955954323 2 [(2,1,1468189233278955954322),(734094616639477977161,1,4)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_734094616639477977161
private lemma cert_1666666666633333333333 : Nat.Prime 1666666666633333333333 := by
  apply prime_certificate 1666666666633333333333 2 [(2,2,1666666666633333333332),(3,1,1250048098665971052782),(7,1,381810227045831934294),(13,1,368404481939302575095),(1543,1,302832344549154366985),(7477,1,108975068618250577874),(85733,1,1643823894875330613895),(1543067,1,894037880709668542027)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_13
  · exact cert_1543
  · exact cert_7477
  · exact cert_85733
  · exact cert_1543067
private lemma cert_2666666633333333333333 : Nat.Prime 2666666633333333333333 := by
  apply prime_certificate 2666666633333333333333 2 [(2,2,2666666633333333333332),(7,1,270330144810936777475),(19,1,159693161164597883088),(1129,1,1719942768585288092231),(8213497,1,1189115712773351338390),(540548977,1,144750895892594242415)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_19
  · exact cert_1129
  · exact cert_8213497
  · exact cert_540548977
private lemma cert_2844909609895337773549 : Nat.Prime 2844909609895337773549 := by
  apply prime_certificate 2844909609895337773549 6 [(2,2,2844909609895337773548),(3,1,860988828500945581193),(73,1,644451944912996710442),(595774477,1,1443675972971740096241),(5451078949,1,127569562760674218040)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_73
  · exact cert_595774477
  · exact cert_5451078949
private lemma cert_3409090871212121212121 : Nat.Prime 3409090871212121212121 := by
  apply prime_certificate 3409090871212121212121 3 [(2,3,3409090871212121212120),(5,1,1741875824761154112016),(1567,1,3383903036050236510675),(1360367,1,1337370681249537514079),(39980986127,1,1240070888525998028719)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_1567
  · exact cert_1360367
  · exact cert_39980986127
private lemma cert_5613692764530753357569 : Nat.Prime 5613692764530753357569 := by
  apply prime_certificate 5613692764530753357569 3 [(2,8,5613692764530753357568),(31,1,1059358150413108373135),(679123,1,2321291376167634434137),(1041594173731,1,3721709424752503959724)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_31
  · exact cert_679123
  · exact cert_1041594173731
private lemma cert_11864406779661016779661 : Nat.Prime 11864406779661016779661 := by
  apply prime_certificate 11864406779661016779661 2 [(2,2,11864406779661016779660),(3,2,4351817558064338516602),(5,1,8633942965646902807680),(7,1,6378830086768734000978),(11,1,3490893034107561760423),(29,1,7882295604074565963414),(199,1,2003384460234215040614),(2693,1,8041820793025691389843),(11443,1,3758794399247706059756),(4813439,1,6976832992048211600225)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_11
  · exact cert_29
  · exact cert_199
  · exact cert_2693
  · exact cert_11443
  · exact cert_4813439
private lemma cert_16666666663333333333333 : Nat.Prime 16666666663333333333333 := by
  apply prime_certificate 16666666663333333333333 2 [(2,2,16666666663333333333332),(3,1,15226686599247818386150),(1388888888611111111111,1,4096)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1388888888611111111111
private lemma cert_20454545227272727272727 : Nat.Prime 20454545227272727272727 := by
  apply prime_certificate 20454545227272727272727 6 [(2,1,20454545227272727272726),(3,1,8719924495267380537738),(3409090871212121212121,1,46656)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_3409090871212121212121
private lemma cert_23333333333333333333333 : Nat.Prime 23333333333333333333333 := by
  apply prime_certificate 23333333333333333333333 2 [(2,2,23333333333333333333332),(19,1,18026089731420834463322),(47,1,13623935606124972415025),(48207967,1,16966713391325786096493),(135502253543,1,2075876010682312169180)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_47
  · exact cert_48207967
  · exact cert_135502253543
private lemma cert_38032170827168335812011 : Nat.Prime 38032170827168335812011 := by
  apply prime_certificate 38032170827168335812011 2 [(2,1,38032170827168335812010),(5,1,17506163321378608517849),(3529,1,10042524388848709008374),(393944867,1,13286206027397974319368),(2735671907,1,27538335576163317603182)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_3529
  · exact cert_393944867
  · exact cert_2735671907
private lemma cert_81818180909090909090909 : Nat.Prime 81818180909090909090909 := by
  apply prime_certificate 81818180909090909090909 2 [(2,2,81818180909090909090908),(20454545227272727272727,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_20454545227272727272727
private lemma cert_86376018562206389018153 : Nat.Prime 86376018562206389018153 := by
  apply prime_certificate 86376018562206389018153 3 [(2,3,86376018562206389018152),(281,1,10042307855861712284444),(2521,1,8993823658942145282910),(15241370805907669,1,63712436676716077810631)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_281
  · exact cert_2521
  · exact cert_15241370805907669
private lemma cert_115852481173971809229581 : Nat.Prime 115852481173971809229581 := by
  apply prime_certificate 115852481173971809229581 2 [(2,2,115852481173971809229580),(5,1,76971429358232530446489),(17,1,96780873997591670891800),(191,1,60738585503139853870922),(19507,1,8738334913981863702623),(91453971735251,1,80389301603018663875651)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_17
  · exact cert_191
  · exact cert_19507
  · exact cert_91453971735251
private lemma cert_130434782608695652173913 : Nat.Prime 130434782608695652173913 := by
  apply prime_certificate 130434782608695652173913 5 [(2,3,130434782608695652173912),(3,1,83335649041096188532169),(7,1,118899115818133868710170),(21673,1,65865062622945860891708),(241567,1,17923070400762824234025),(310559,1,101377513896587139178613),(477511,1,65892665562739654316333)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_21673
  · exact cert_241567
  · exact cert_310559
  · exact cert_477511
private lemma cert_166666666666666666633333 : Nat.Prime 166666666666666666633333 := by
  apply prime_certificate 166666666666666666633333 2 [(2,2,166666666666666666633332),(3,1,68389812635071764230269),(2141,1,95818927507259461335561),(12383233,1,53141697189094637176216),(523861873387,1,67100601643713620422247)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_2141
  · exact cert_12383233
  · exact cert_523861873387
private lemma cert_225806129032258064516129 : Nat.Prime 225806129032258064516129 := by
  apply prime_certificate 225806129032258064516129 3 [(2,5,225806129032258064516128),(7,2,156859085501605106624275),(67,1,5433381241226541787240),(107,1,67669500055950483526001),(127,2,160646636878964363998605),(1307,1,165282360817672967256203),(26237,1,100933503553127517720179),(36319,1,194762424847804697648655)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_67
  · exact cert_107
  · exact cert_127
  · exact cert_1307
  · exact cert_26237
  · exact cert_36319
private lemma cert_266666666333333333333333 : Nat.Prime 266666666333333333333333 := by
  apply prime_certificate 266666666333333333333333 3 [(2,2,266666666333333333333332),(11,1,234681001930180612412881),(41,1,44825947713011825952487),(49537,1,70097434357846666814978),(121139,1,69213483674485764883501),(24633068381,1,137660086319733352979945)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_41
  · exact cert_49537
  · exact cert_121139
  · exact cert_24633068381
private lemma cert_399201546906187624750499 : Nat.Prime 399201546906187624750499 := by
  apply prime_certificate 399201546906187624750499 2 [(2,1,399201546906187624750498),(29,2,33608003693466894381843),(12291707201,1,285786296478495540167680),(19308743689,1,137217113145378516233046)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_29
  · exact cert_12291707201
  · exact cert_19308743689
private lemma cert_509460147919118809620013 : Nat.Prime 509460147919118809620013 := by
  apply prime_certificate 509460147919118809620013 6 [(2,2,509460147919118809620012),(3,1,87827872604854309912489),(13,1,37520138637640826333346),(23,1,180619884771174425114727),(4783,1,30778376107497923334238),(25013,1,460356332721163391816421),(374761,1,28297142205420013386273),(3166921,1,426638769416381038452762)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_23
  · exact cert_4783
  · exact cert_25013
  · exact cert_374761
  · exact cert_3166921
private lemma cert_1285714285714285714142857 : Nat.Prime 1285714285714285714142857 := by
  apply prime_certificate 1285714285714285714142857 5 [(2,3,1285714285714285714142856),(3,3,1201477056627602575948143),(7,1,1117440767091157528804638),(11,1,859779451848238508572637),(13,1,912888133143712310784008),(37,1,630101559486011557053383),(2371,1,566599756053636809164175),(7070153,1,743958741997091744017714),(9587261,1,901397616004839909061815)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_11
  · exact cert_13
  · exact cert_37
  · exact cert_2371
  · exact cert_7070153
  · exact cert_9587261
private lemma cert_1666666666666666333333333 : Nat.Prime 1666666666666666333333333 := by
  apply prime_certificate 1666666666666666333333333 13 [(2,2,1666666666666666333333332),(3,2,1214441794407869247781978),(37,3,589508811529216339273093),(913989226626187729,1,802312275328472195459702)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_913989226626187729
private lemma cert_1875058668919553177508683 : Nat.Prime 1875058668919553177508683 := by
  apply prime_certificate 1875058668919553177508683 2 [(2,1,1875058668919553177508682),(13,1,1518147232334364920945210),(31,1,970125707505560967629284),(173,1,1324621153514019904575901),(1123,1,780011444134993778630234),(4051,1,342061126257551931478895),(5077,1,1309699553426589379157159),(582216559,1,596011601671387796469559)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_31
  · exact cert_173
  · exact cert_1123
  · exact cert_4051
  · exact cert_5077
  · exact cert_582216559
private lemma cert_2093023255813953488372093 : Nat.Prime 2093023255813953488372093 := by
  apply prime_certificate 2093023255813953488372093 2 [(2,2,2093023255813953488372092),(6605297,1,159269702562187961747477),(79217605802356559,1,1091501267662958521631007)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_6605297
  · exact cert_79217605802356559
private lemma cert_2633333333333333333333333 : Nat.Prime 2633333333333333333333333 := by
  apply prime_certificate 2633333333333333333333333 2 [(2,2,2633333333333333333333332),(13,1,2249075309511797273431694),(17,1,1993017567111928468428305),(61,1,805630678464102041122845),(223,1,2531058587893898753635658),(90911,1,115542501771238824732811),(2408809407181,1,1127292011564933086777541)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_13
  · exact cert_17
  · exact cert_61
  · exact cert_223
  · exact cert_90911
  · exact cert_2408809407181
private lemma cert_4201680567226890756302521 : Nat.Prime 4201680567226890756302521 := by
  apply prime_certificate 4201680567226890756302521 7 [(2,3,4201680567226890756302520),(3,1,1580322453720685207502424),(5,1,2205341352838459654469613),(19,1,2461658067743595497717153),(27823,1,3156088513773124951345650),(144409,1,2862087782446760609467728),(458659051637,1,357257673915590157357461)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_19
  · exact cert_27823
  · exact cert_144409
  · exact cert_458659051637
private lemma cert_8181809090909090909090909 : Nat.Prime 8181809090909090909090909 := by
  apply prime_certificate 8181809090909090909090909 2 [(2,2,8181809090909090909090908),(709,1,7103606990575876453390495),(52290631,1,4528002977268694172714178),(55172064169213,1,1794396493020032795159977)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_709
  · exact cert_52290631
  · exact cert_55172064169213
private lemma cert_16666666663333333333333333 : Nat.Prime 16666666663333333333333333 := by
  apply prime_certificate 16666666663333333333333333 2 [(2,2,16666666663333333333333332),(3,1,8775745519578377573132459),(7,1,432758231237995035635738),(938537,1,2896279292235047214534286),(2041891,1,4762316389387161064330892),(103534600019,1,4427473325750109988268311)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_938537
  · exact cert_2041891
  · exact cert_103534600019
private lemma cert_26663333333333333333333333 : Nat.Prime 26663333333333333333333333 := by
  apply prime_certificate 26663333333333333333333333 2 [(2,2,26663333333333333333333332),(5507,1,20579413981800646289856465),(1210429150777797954119,1,7165376751562482588171399)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_5507
  · exact cert_1210429150777797954119
private lemma cert_166633333333333333333333333 : Nat.Prime 166633333333333333333333333 := by
  apply prime_certificate 166633333333333333333333333 2 [(2,2,166633333333333333333333332),(3,1,90030090710357700645556925),(277771577,1,118893471089053422288335651),(49991115941682943,1,51276412467219713228415402)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_277771577
  · exact cert_49991115941682943
private lemma cert_223076923076923076923076923 : Nat.Prime 223076923076923076923076923 := by
  apply prime_certificate 223076923076923076923076923 2 [(2,1,223076923076923076923076922),(3,1,90550402998266534730289335),(37,1,220961459507778384126862032),(179,1,178024132109736208315621991),(5613692764530753357569,1,30526793917262338460779538)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_37
  · exact cert_179
  · exact cert_5613692764530753357569
private lemma cert_266666633333333333333333333 : Nat.Prime 266666633333333333333333333 := by
  apply prime_certificate 266666633333333333333333333 2 [(2,2,266666633333333333333333332),(167,1,96545058824154659551079667),(399201546906187624750499,1,49375360159820943724641847)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_167
  · exact cert_399201546906187624750499
private lemma cert_571428557142857142857142857 : Nat.Prime 571428557142857142857142857 := by
  apply prime_certificate 571428557142857142857142857 3 [(2,3,571428557142857142857142856),(17,1,157554441459674582057999695),(4201680567226890756302521,1,420687445969106387306007881)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_17
  · exact cert_4201680567226890756302521
private lemma cert_638297872340425531914893617 : Nat.Prime 638297872340425531914893617 := by
  apply prime_certificate 638297872340425531914893617 7 [(2,4,638297872340425531914893616),(3,2,189748516281192465374247134),(13,1,17309066314948059912621621),(41,1,79834246214341966829741695),(35461,1,78477756772312602540031203),(4999999,1,279843063411525905031262124),(46904315197,1,258627448506941840596751135)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_13
  · exact cert_41
  · exact cert_35461
  · exact cert_4999999
  · exact cert_46904315197
private lemma cert_741666665833333333333333333 : Nat.Prime 741666665833333333333333333 := by
  apply prime_certificate 741666665833333333333333333 5 [(2,2,741666665833333333333333332),(3,1,153830361770517035308967210),(73,1,418232271676947682867082364),(293,1,363963211148225466467719695),(5204077,1,130569956338078762166117836),(555256076241487,1,302194679810131554296668104)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_73
  · exact cert_293
  · exact cert_5204077
  · exact cert_555256076241487
private lemma cert_809090909090909090909090909 : Nat.Prime 809090909090909090909090909 := by
  apply prime_certificate 809090909090909090909090909 2 [(2,2,809090909090909090909090908),(19,1,309935466040979343729434209),(101,1,772409674710377926271657064),(116107,1,386064630832397899215063853),(907828790424713819,1,621789020698757852192774521)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_19
  · exact cert_101
  · exact cert_116107
  · exact cert_907828790424713819
private lemma cert_999999857142857142857142857 : Nat.Prime 999999857142857142857142857 := by
  apply prime_certificate 999999857142857142857142857 3 [(2,3,999999857142857142857142856),(79,1,422553103377591696676201682),(1181,1,37906203116342078233207559),(1339778370002434569043,1,731596086527041940861473762)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_79
  · exact cert_1181
  · exact cert_1339778370002434569043
private lemma cert_1666666666633333333333333333 : Nat.Prime 1666666666633333333333333333 := by
  apply prime_certificate 1666666666633333333333333333 2 [(2,2,1666666666633333333333333332),(3,1,714956365706052784804362018),(7,1,403960878560826251317889614),(13,1,1225244077446104582863696084),(79,1,207862333309570321698587498),(211,1,1081030617747614438620371663),(30853,1,38101368333920272123146421),(10695467,1,296558634807497520121466006),(277472159,1,514446010989182536686648003)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_7
  · exact cert_13
  · exact cert_79
  · exact cert_211
  · exact cert_30853
  · exact cert_10695467
  · exact cert_277472159
private lemma cert_2966666663333333333333333333 : Nat.Prime 2966666663333333333333333333 := by
  apply prime_certificate 2966666663333333333333333333 2 [(2,2,2966666663333333333333333332),(741666665833333333333333333,1,16)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_741666665833333333333333333
private lemma cert_3444827586206896551724137931 : Nat.Prime 3444827586206896551724137931 := by
  apply prime_certificate 3444827586206896551724137931 2 [(2,1,3444827586206896551724137930),(3,1,2321517058821673774223806426),(5,1,1859210023977632416350783495),(107,1,2711914519892755155920145144),(1657,1,124788179755635668270209064),(5039,1,191647249915422998498400181),(17950969,1,1073819952818493498766022045),(7159912159,1,2425627713116630374525910486)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_107
  · exact cert_1657
  · exact cert_5039
  · exact cert_17950969
  · exact cert_7159912159
private lemma cert_16333333333333333333333333333 : Nat.Prime 16333333333333333333333333333 := by
  apply prime_certificate 16333333333333333333333333333 2 [(2,2,16333333333333333333333333332),(3,1,10654263807668563938821958409),(1999,1,612371891938288729358794295),(2677,1,3551683671583612209939505762),(221723,1,15951985575105463582183280616),(1105333,1,8767629974445284482874374672),(1037835523,1,13639983224090168719962894653)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1999
  · exact cert_2677
  · exact cert_221723
  · exact cert_1105333
  · exact cert_1037835523
private lemma cert_26633333333333333333333333333 : Nat.Prime 26633333333333333333333333333 := by
  apply prime_certificate 26633333333333333333333333333 2 [(2,2,26633333333333333333333333332),(53,1,20483566511082006233819042599),(67,1,21029781655367519773007012763),(1875058668919553177508683,1,24444052855062085106000024557)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_53
  · exact cert_67
  · exact cert_1875058668919553177508683

private lemma two_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : cardFactors (p*q)=2 := by
  rw [cardFactors_mul hp.ne_zero hq.ne_zero]
  simp only [cardFactors_eq_one_iff_prime.mpr hp, cardFactors_eq_one_iff_prime.mpr hq]

private lemma window_3 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ 1 ≤ j ∧ j ≤ 3 ∧ cardFactors ((c+1)*10^3-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ cardFactors (c*10^3-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨2, by decide, by decide, two_factors cert_13 cert_223⟩
  · exact ⟨2, by decide, by decide, two_factors cert_7 cert_557⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1663⟩
  · exact ⟨2, by decide, by decide, two_factors cert_17 cert_347⟩
  · exact ⟨3, by decide, by decide, two_factors cert_7 cert_857⟩
  · exact ⟨3, 3, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2333⟩
  · exact ⟨3, by decide, by decide, two_factors cert_19 cert_421⟩
  · exact ⟨2, by decide, by decide, two_factors cert_19 cert_521⟩

private lemma window_4 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ 1 ≤ j ∧ j ≤ 4 ∧ cardFactors ((c+1)*10^4-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ cardFactors (c*10^4-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨4, by decide, by decide, two_factors cert_7 cert_2857⟩
  · exact ⟨4, by decide, by decide, two_factors cert_131 cert_229⟩
  · exact ⟨4, 3, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16333⟩
  · exact ⟨3, by decide, by decide, two_factors cert_41 cert_1439⟩
  · exact ⟨3, by decide, by decide, two_factors cert_7 cert_9857⟩
  · exact ⟨4, 4, by decide, by decide, by decide, by decide, two_factors cert_3 cert_23333⟩
  · exact ⟨3, by decide, by decide, two_factors cert_61 cert_1459⟩
  · exact ⟨2, by decide, by decide, two_factors cert_283 cert_353⟩

private lemma window_5 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 5 ∧ 1 ≤ j ∧ j ≤ 5 ∧ cardFactors ((c+1)*10^5-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ cardFactors (c*10^5-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨2, by decide, by decide, two_factors cert_499 cert_601⟩
  · exact ⟨3, by decide, by decide, two_factors cert_191 cert_2089⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by decide, two_factors cert_3 cert_196663⟩
  · exact ⟨4, by decide, by decide, two_factors cert_191 cert_3089⟩
  · exact ⟨4, by decide, by decide, two_factors cert_251 cert_2749⟩
  · exact ⟨5, 3, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266333⟩
  · exact ⟨4, by decide, by decide, two_factors cert_11 cert_80909⟩
  · exact ⟨5, by decide, by decide, two_factors cert_397 cert_2267⟩

private lemma window_6 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ 1 ≤ j ∧ j ≤ 6 ∧ cardFactors ((c+1)*10^6-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ cardFactors (c*10^6-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨5, by decide, by decide, two_factors cert_173 cert_16763⟩
  · exact ⟨5, by decide, by decide, two_factors cert_281 cert_13879⟩
  · exact ⟨5, 4, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1963333⟩
  · exact ⟨5, by decide, by decide, two_factors cert_7 cert_842857⟩
  · exact ⟨6, by decide, by decide, two_factors cert_1013 cert_5923⟩
  · exact ⟨6, 5, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2633333⟩
  · exact ⟨5, by decide, by decide, two_factors cert_19 cert_468421⟩
  · exact ⟨6, by decide, by decide, two_factors cert_2999 cert_3001⟩

private lemma window_7 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 7 ∧ 1 ≤ j ∧ j ≤ 7 ∧ cardFactors ((c+1)*10^7-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ cardFactors (c*10^7-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨6, by decide, by decide, two_factors cert_7 cert_4142857⟩
  · exact ⟨6, by decide, by decide, two_factors cert_337 cert_115727⟩
  · exact ⟨7, 5, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16633333⟩
  · exact ⟨4, by decide, by decide, two_factors cert_173 cert_346763⟩
  · exact ⟨6, by decide, by decide, two_factors cert_7151 cert_9649⟩
  · exact ⟨7, 4, by decide, by decide, by decide, by decide, two_factors cert_3 cert_26663333⟩
  · exact ⟨7, by decide, by decide, two_factors cert_1709 cert_46811⟩
  · exact ⟨4, by decide, by decide, two_factors cert_29 cert_3447931⟩

private lemma window_8 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 8 ∧ 1 ≤ j ∧ j ≤ 8 ∧ cardFactors ((c+1)*10^8-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8 ∧ cardFactors (c*10^8-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨2, by decide, by decide, two_factors cert_461 cert_650759⟩
  · exact ⟨8, by decide, by decide, two_factors cert_13 cert_23076923⟩
  · exact ⟨6, 6, by decide, by decide, by decide, by decide, two_factors cert_3 cert_199333333⟩
  · exact ⟨8, by decide, by decide, two_factors cert_691 cert_723589⟩
  · exact ⟨8, by decide, by decide, two_factors cert_97 cert_6185567⟩
  · exact ⟨8, 5, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266633333⟩
  · exact ⟨4, by decide, by decide, two_factors cert_83 cert_10843253⟩
  · exact ⟨4, by decide, by decide, two_factors cert_127 cert_7873937⟩

private lemma window_9 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧ cardFactors ((c+1)*10^9-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 9 ∧ cardFactors (c*10^9-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨9, by decide, by decide, two_factors cert_31 cert_64516129⟩
  · exact ⟨9, by decide, by decide, two_factors cert_16937 cert_177127⟩
  · exact ⟨9, 7, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1663333333⟩
  · exact ⟨8, by decide, by decide, two_factors cert_41 cert_143902439⟩
  · exact ⟨8, by decide, by decide, two_factors cert_6089 cert_1133191⟩
  · exact ⟨8, 5, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2966633333⟩
  · exact ⟨9, by decide, by decide, two_factors cert_1999 cert_4002001⟩
  · exact ⟨6, by decide, by decide, two_factors cert_1999 cert_5002001⟩

private lemma window_10 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 10 ∧ 1 ≤ j ∧ j ≤ 10 ∧ cardFactors ((c+1)*10^10-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10 ∧ cardFactors (c*10^10-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨6, by decide, by decide, two_factors cert_2999 cert_10003001⟩
  · exact ⟨7, by decide, by decide, two_factors cert_311 cert_128585209⟩
  · exact ⟨10, 8, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16633333333⟩
  · exact ⟨10, by decide, by decide, two_factors cert_29 cert_1724137931⟩
  · exact ⟨9, by decide, by decide, two_factors cert_7 cert_9857142857⟩
  · exact ⟨10, 10, by decide, by decide, by decide, by decide, two_factors cert_3 cert_23333333333⟩
  · exact ⟨9, by decide, by decide, two_factors cert_53 cert_1679245283⟩
  · exact ⟨5, by decide, by decide, two_factors cert_139 cert_719423741⟩

private lemma window_11 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 11 ∧ 1 ≤ j ∧ j ≤ 11 ∧ cardFactors ((c+1)*10^11-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 11 ∧ cardFactors (c*10^11-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨7, by decide, by decide, two_factors cert_3469 cert_86477371⟩
  · exact ⟨10, by decide, by decide, two_factors cert_32467 cert_12012197⟩
  · exact ⟨11, 6, by decide, by decide, by decide, by decide, two_factors cert_3 cert_166666333333⟩
  · exact ⟨11, by decide, by decide, two_factors cert_2969 cert_168406871⟩
  · exact ⟨11, by decide, by decide, two_factors cert_17 cert_35294117647⟩
  · exact ⟨11, 1, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666666663⟩
  · exact ⟨1, by decide, by decide, two_factors cert_101 cert_8910891089⟩
  · exact ⟨11, by decide, by decide, two_factors cert_677 cert_1329394387⟩

private lemma window_12 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 12 ∧ 1 ≤ j ∧ j ≤ 12 ∧ cardFactors ((c+1)*10^12-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 12 ∧ cardFactors (c*10^12-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨12, by decide, by decide, two_factors cert_3833 cert_521784503⟩
  · exact ⟨12, by decide, by decide, two_factors cert_359 cert_8356545961⟩
  · exact ⟨11, 7, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1966663333333⟩
  · exact ⟨12, by decide, by decide, two_factors cert_491 cert_10183299389⟩
  · exact ⟨12, by decide, by decide, two_factors cert_1823 cert_3291278113⟩
  · exact ⟨12, 11, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2633333333333⟩
  · exact ⟨11, by decide, by decide, two_factors cert_523 cert_17017208413⟩
  · exact ⟨10, by decide, by decide, two_factors cert_49009 cert_203840111⟩

private lemma window_13 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 13 ∧ 1 ≤ j ∧ j ≤ 13 ∧ cardFactors ((c+1)*10^13-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧ cardFactors (c*10^13-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨12, by decide, by decide, two_factors cert_7 cert_4142857142857⟩
  · exact ⟨13, by decide, by decide, two_factors cert_19 cert_1578947368421⟩
  · exact ⟨13, 9, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16666333333333⟩
  · exact ⟨13, by decide, by decide, two_factors cert_7 cert_7142857142857⟩
  · exact ⟨6, by decide, by decide, two_factors cert_6737 cert_10390381327⟩
  · exact ⟨12, 3, by decide, by decide, by decide, by decide, two_factors cert_3 cert_29666666666333⟩
  · exact ⟨13, by decide, by decide, two_factors cert_207869 cert_384857771⟩
  · exact ⟨10, by decide, by decide, two_factors cert_673 cert_148573551263⟩

private lemma window_14 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 14 ∧ 1 ≤ j ∧ j ≤ 14 ∧ cardFactors ((c+1)*10^14-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 14 ∧ cardFactors (c*10^14-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨14, by decide, by decide, two_factors cert_23 cert_8695652173913⟩
  · exact ⟨13, by decide, by decide, two_factors cert_15018161 cert_25968559⟩
  · exact ⟨13, 3, by decide, by decide, by decide, by decide, two_factors cert_3 cert_196666666666333⟩
  · exact ⟨11, by decide, by decide, two_factors cert_39163 cert_15318029773⟩
  · exact ⟨10, by decide, by decide, two_factors cert_9241 cert_75748295639⟩
  · exact ⟨14, 8, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666633333333⟩
  · exact ⟨8, by decide, by decide, two_factors cert_1841849 cert_488639351⟩
  · exact ⟨14, by decide, by decide, two_factors cert_29999999 cert_30000001⟩

private lemma window_15 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ 1 ≤ j ∧ j ≤ 15 ∧ cardFactors ((c+1)*10^15-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ cardFactors (c*10^15-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨15, by decide, by decide, two_factors cert_109 cert_18348623853211⟩
  · exact ⟨13, by decide, by decide, two_factors cert_1789 cert_2230296254891⟩
  · exact ⟨15, 15, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1333333333333333⟩
  · exact ⟨15, by decide, by decide, two_factors cert_17737 cert_281896600327⟩
  · exact ⟨14, by decide, by decide, two_factors cert_53 cert_130188679245283⟩
  · exact ⟨15, 13, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2663333333333333⟩
  · exact ⟨15, by decide, by decide, two_factors cert_199999 cert_40000200001⟩
  · exact ⟨14, by decide, by decide, two_factors cert_82219009 cert_120410111⟩

private lemma window_16 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 16 ∧ 1 ≤ j ∧ j ≤ 16 ∧ cardFactors ((c+1)*10^16-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ cardFactors (c*10^16-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨14, by decide, by decide, two_factors cert_133261 cert_224371721659⟩
  · exact ⟨16, by decide, by decide, two_factors cert_100126307 cert_299621557⟩
  · exact ⟨15, 8, by decide, by decide, by decide, by decide, two_factors cert_3 cert_19666666633333333⟩
  · exact ⟨16, by decide, by decide, two_factors cert_19 cert_2631578947368421⟩
  · exact ⟨16, by decide, by decide, two_factors cert_23 cert_2608695652173913⟩
  · exact ⟨16, 16, by decide, by decide, by decide, by decide, two_factors cert_3 cert_23333333333333333⟩
  · exact ⟨15, by decide, by decide, two_factors cert_10909 cert_8158401320011⟩
  · exact ⟨13, by decide, by decide, two_factors cert_16061 cert_6225639748459⟩

private lemma window_17 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 17 ∧ 1 ≤ j ∧ j ≤ 17 ∧ cardFactors ((c+1)*10^17-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 17 ∧ cardFactors (c*10^17-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨16, by decide, by decide, two_factors cert_23 cert_12608695652173913⟩
  · exact ⟨15, by decide, by decide, two_factors cert_881 cert_452894438138479⟩
  · exact ⟨17, 12, by decide, by decide, by decide, by decide, two_factors cert_3 cert_166666333333333333⟩
  · exact ⟨15, by decide, by decide, two_factors cert_67349 cert_8893970214851⟩
  · exact ⟨17, by decide, by decide, two_factors cert_709 cert_846262341325811⟩
  · exact ⟨17, 8, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666666633333333⟩
  · exact ⟨16, by decide, by decide, two_factors cert_11 cert_80909090909090909⟩
  · exact ⟨16, by decide, by decide, two_factors cert_439 cert_2255125284738041⟩

private lemma window_18 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 18 ∧ 1 ≤ j ∧ j ≤ 18 ∧ cardFactors ((c+1)*10^18-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 18 ∧ cardFactors (c*10^18-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨18, by decide, by decide, two_factors cert_432809599 cert_4620969601⟩
  · exact ⟨17, by decide, by decide, two_factors cert_67 cert_58208955223880597⟩
  · exact ⟨18, 15, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1666333333333333333⟩
  · exact ⟨10, by decide, by decide, two_factors cert_43 cert_139534883488372093⟩
  · exact ⟨16, by decide, by decide, two_factors cert_2357 cert_2965634280865507⟩
  · exact ⟨18, 13, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2666663333333333333⟩
  · exact ⟨17, by decide, by decide, two_factors cert_29 cert_306896551724137931⟩
  · exact ⟨17, by decide, by decide, two_factors cert_2819 cert_3511883646683221⟩

private lemma window_19 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 19 ∧ 1 ≤ j ∧ j ≤ 19 ∧ cardFactors ((c+1)*10^19-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 19 ∧ cardFactors (c*10^19-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨17, by decide, by decide, two_factors cert_733 cert_40791268758526603⟩
  · exact ⟨16, by decide, by decide, two_factors cert_7 cert_5712857142857142857⟩
  · exact ⟨19, 17, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16633333333333333333⟩
  · exact ⟨16, by decide, by decide, two_factors cert_242918353 cert_246955403983⟩
  · exact ⟨18, by decide, by decide, two_factors cert_149 cert_463087248322147651⟩
  · exact ⟨19, 10, by decide, by decide, by decide, by decide, two_factors cert_3 cert_26666666663333333333⟩
  · exact ⟨19, by decide, by decide, two_factors cert_139 cert_575539568345323741⟩
  · exact ⟨17, by decide, by decide, two_factors cert_1096553 cert_91103667583783⟩

private lemma window_20 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 20 ∧ 1 ≤ j ∧ j ≤ 20 ∧ cardFactors ((c+1)*10^20-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 20 ∧ cardFactors (c*10^20-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨20, by decide, by decide, two_factors cert_82647847 cert_2419905747817⟩
  · exact ⟨20, by decide, by decide, two_factors cert_13 cert_23076923076923076923⟩
  · exact ⟨20, 17, by decide, by decide, by decide, by decide, two_factors cert_3 cert_166633333333333333333⟩
  · exact ⟨12, by decide, by decide, two_factors cert_13 cert_46153846076923076923⟩
  · exact ⟨20, by decide, by decide, two_factors cert_157197917 cert_3816844468747⟩
  · exact ⟨20, 10, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666666663333333333⟩
  · exact ⟨19, by decide, by decide, two_factors cert_7 cert_127142857142857142857⟩
  · exact ⟨11, by decide, by decide, two_factors cert_7 cert_142857142842857142857⟩

private lemma window_21 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 21 ∧ 1 ≤ j ∧ j ≤ 21 ∧ cardFactors ((c+1)*10^21-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 21 ∧ cardFactors (c*10^21-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨21, by decide, by decide, two_factors cert_1023039389 cert_1954958940491⟩
  · exact ⟨19, by decide, by decide, two_factors cert_863 cert_4623406720741599073⟩
  · exact ⟨21, 11, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1666666666633333333333⟩
  · exact ⟨12, by decide, by decide, two_factors cert_41 cert_146341463390243902439⟩
  · exact ⟨18, by decide, by decide, two_factors cert_89 cert_78640449438202247191⟩
  · exact ⟨21, 14, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2666666633333333333333⟩
  · exact ⟨11, by decide, by decide, two_factors cert_13683259 cert_657738043246861⟩
  · exact ⟨21, by decide, by decide, two_factors cert_20173 cert_446140881376096763⟩

private lemma window_22 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 22 ∧ 1 ≤ j ∧ j ≤ 22 ∧ cardFactors ((c+1)*10^22-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 22 ∧ cardFactors (c*10^22-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨21, by decide, by decide, two_factors cert_17737 cert_1635000281896600327⟩
  · exact ⟨14, by decide, by decide, two_factors cert_1637 cert_24434941905925473427⟩
  · exact ⟨22, 13, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16666666663333333333333⟩
  · exact ⟨18, by decide, by decide, two_factors cert_3463 cert_17325729136586774473⟩
  · exact ⟨19, by decide, by decide, two_factors cert_10883 cert_6431131121933290453⟩
  · exact ⟨22, 22, by decide, by decide, by decide, by decide, two_factors cert_3 cert_23333333333333333333333⟩
  · exact ⟨22, by decide, by decide, two_factors cert_103 cert_776699029126213592233⟩
  · exact ⟨12, by decide, by decide, two_factors cert_4201 cert_23803856224470364199⟩

private lemma window_23 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 23 ∧ 1 ≤ j ∧ j ≤ 23 ∧ cardFactors ((c+1)*10^23-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 23 ∧ cardFactors (c*10^23-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨23, by decide, by decide, two_factors cert_1042402171 cert_191864527496269⟩
  · exact ⟨22, by decide, by decide, two_factors cert_31448033 cert_12401411560462303⟩
  · exact ⟨23, 5, by decide, by decide, by decide, by decide, two_factors cert_3 cert_166666666666666666633333⟩
  · exact ⟨23, by decide, by decide, two_factors cert_41717706103 cert_11985318626233⟩
  · exact ⟨7, by decide, by decide, two_factors cert_59 cert_11864406779661016779661⟩
  · exact ⟨23, 15, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666666333333333333333⟩
  · exact ⟨16, by decide, by decide, two_factors cert_11 cert_81818180909090909090909⟩
  · exact ⟨23, by decide, by decide, two_factors cert_613 cert_1468189233278955954323⟩

private lemma window_24 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 24 ∧ 1 ≤ j ∧ j ≤ 24 ∧ cardFactors ((c+1)*10^24-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 24 ∧ cardFactors (c*10^24-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨22, by decide, by decide, two_factors cert_1051 cert_2844909609895337773549⟩
  · exact ⟨24, by decide, by decide, two_factors cert_23 cert_130434782608695652173913⟩
  · exact ⟨24, 9, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1666666666666666333333333⟩
  · exact ⟨10, by decide, by decide, two_factors cert_95971 cert_62518885913452918069⟩
  · exact ⟨19, by decide, by decide, two_factors cert_31 cert_225806129032258064516129⟩
  · exact ⟨24, 23, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2633333333333333333333333⟩
  · exact ⟨6, by decide, by decide, two_factors cert_7 cert_1285714285714285714142857⟩
  · exact ⟨19, by decide, by decide, two_factors cert_3652963619 cert_2737500572956021⟩

private lemma window_25 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 25 ∧ 1 ≤ j ∧ j ≤ 25 ∧ cardFactors ((c+1)*10^25-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 25 ∧ cardFactors (c*10^25-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨21, by decide, by decide, two_factors cert_63683989601 cert_471060311829599⟩
  · exact ⟨24, by decide, by decide, two_factors cert_20106645887 cert_1939657176994177⟩
  · exact ⟨25, 16, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16666666663333333333333333⟩
  · exact ⟨24, by decide, by decide, two_factors cert_23441437 cert_2516910546055687627⟩
  · exact ⟨25, by decide, by decide, two_factors cert_3757451 cert_15968272107873129949⟩
  · exact ⟨25, 22, by decide, by decide, by decide, by decide, two_factors cert_3 cert_26663333333333333333333333⟩
  · exact ⟨20, by decide, by decide, two_factors cert_11 cert_8181809090909090909090909⟩
  · exact ⟨25, by decide, by decide, two_factors cert_43 cert_2093023255813953488372093⟩

private lemma window_26 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 26 ∧ 1 ≤ j ∧ j ≤ 26 ∧ cardFactors ((c+1)*10^26-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 26 ∧ cardFactors (c*10^26-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨24, by decide, by decide, two_factors cert_611467057 cert_488987912884405807⟩
  · exact ⟨23, by decide, by decide, two_factors cert_14015219 cert_28533268013864071621⟩
  · exact ⟨26, 23, by decide, by decide, by decide, by decide, two_factors cert_3 cert_166633333333333333333333333⟩
  · exact ⟨19, by decide, by decide, two_factors cert_371401389041 cert_1615502816371439⟩
  · exact ⟨26, by decide, by decide, two_factors cert_5179 cert_115852481173971809229581⟩
  · exact ⟨26, 20, by decide, by decide, by decide, by decide, two_factors cert_3 cert_266666633333333333333333333⟩
  · exact ⟨10, by decide, by decide, two_factors cert_14933819 cert_60265897155978654221⟩
  · exact ⟨24, by decide, by decide, two_factors cert_816941 cert_1222854526826294677339⟩

private lemma window_27 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 27 ∧ 1 ≤ j ∧ j ≤ 27 ∧ cardFactors ((c+1)*10^27-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 27 ∧ cardFactors (c*10^27-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨26, by decide, by decide, two_factors cert_13 cert_223076923076923076923076923⟩
  · exact ⟨20, by decide, by decide, two_factors cert_7 cert_571428557142857142857142857⟩
  · exact ⟨27, 17, by decide, by decide, by decide, by decide, two_factors cert_3 cert_1666666666633333333333333333⟩
  · exact ⟨27, by decide, by decide, two_factors cert_4728835511159 cert_1057342761912761⟩
  · exact ⟨21, by decide, by decide, two_factors cert_7 cert_999999857142857142857142857⟩
  · exact ⟨26, 19, by decide, by decide, by decide, by decide, two_factors cert_3 cert_2966666663333333333333333333⟩
  · exact ⟨26, by decide, by decide, two_factors cert_11 cert_809090909090909090909090909⟩
  · exact ⟨24, by decide, by decide, two_factors cert_262909 cert_38032170827168335812011⟩

private lemma window_28 (c : ℕ) (h : 3 ≤ c) (u : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 28 ∧ 1 ≤ j ∧ j ≤ 28 ∧ cardFactors ((c+1)*10^28-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 28 ∧ cardFactors (c*10^28-1-10^j) = 2 := by
  interval_cases c
  · exact ⟨27, by decide, by decide, two_factors cert_56923 cert_509460147919118809620013⟩
  · exact ⟨28, by decide, by decide, two_factors cert_47 cert_638297872340425531914893617⟩
  · exact ⟨28, 27, by decide, by decide, by decide, by decide, two_factors cert_3 cert_16333333333333333333333333333⟩
  · exact ⟨16, by decide, by decide, two_factors cert_1135027787 cert_52862141955640069277⟩
  · exact ⟨24, by decide, by decide, two_factors cert_321928297 cert_217436617570775395367⟩
  · exact ⟨28, 26, by decide, by decide, by decide, by decide, two_factors cert_3 cert_26633333333333333333333333333⟩
  · exact ⟨28, by decide, by decide, two_factors cert_926183 cert_86376018562206389018153⟩
  · exact ⟨26, by decide, by decide, two_factors cert_29 cert_3444827586206896551724137931⟩

lemma front_covered {k c : ℕ} (low : 3 ≤ k) (high : k < 29) (hc : 3 ≤ c) (hu : c ≤ 10) :
    if c = 5 ∨ c = 8 then
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧ cardFactors ((c+1)*10^k-1-10^i-10^j) = 2
    else
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ cardFactors (c*10^k-1-10^j) = 2 := by
  interval_cases k
  · exact window_3 c hc hu
  · exact window_4 c hc hu
  · exact window_5 c hc hu
  · exact window_6 c hc hu
  · exact window_7 c hc hu
  · exact window_8 c hc hu
  · exact window_9 c hc hu
  · exact window_10 c hc hu
  · exact window_11 c hc hu
  · exact window_12 c hc hu
  · exact window_13 c hc hu
  · exact window_14 c hc hu
  · exact window_15 c hc hu
  · exact window_16 c hc hu
  · exact window_17 c hc hu
  · exact window_18 c hc hu
  · exact window_19 c hc hu
  · exact window_20 c hc hu
  · exact window_21 c hc hu
  · exact window_22 c hc hu
  · exact window_23 c hc hu
  · exact window_24 c hc hu
  · exact window_25 c hc hu
  · exact window_26 c hc hu
  · exact window_27 c hc hu
  · exact window_28 c hc hu
end OMA.T66FrontTable

namespace OMA.R_oeis_a213653_R1

open ArithmeticFunction

private lemma mod_pow10 {i : ℕ} (hi : 0 < i) : 10^i % 10 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [pow_succ]

private lemma pow_sum_one (j : ℕ) : (Nat.digits 10 (10^j)).sum = 1 := by
  rw [← mul_one (10^j), Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 1)]
  simp

private lemma one_add_pow_sum_two (j : ℕ) : (Nat.digits 10 (1+10^j)).sum = 2 := by
  cases j with
  | zero => decide
  | succ j =>
    rw [pow_succ', Nat.digits_add 10 (by decide) 1 (10^j) (by decide) (Or.inl (by decide)),
      List.sum_cons, pow_sum_one]

private lemma pair_sum_two (i j : ℕ) : (Nat.digits 10 (10^i+10^j)).sum = 2 := by
  induction i generalizing j with
  | zero => simpa only [pow_zero] using one_add_pow_sum_two j
  | succ i ih =>
    cases j with
    | zero => simpa only [pow_zero, Nat.add_comm (10^(i+1))] using one_add_pow_sum_two (i+1)
    | succ j =>
      rw [pow_succ', pow_succ', ← Nat.mul_add,
        Nat.digits_base_mul (by decide : 1 < 10) (by positivity)]
      simpa using ih j

private lemma front_digits {c k j : ℕ} (hc : 3 ≤ c) (hc' : c ≤ 10) (hj : j ≤ k) :
    (Nat.digits 10 (c*10^k-1-10^j)).sum = 9*k+c-2 := by
  have v : 10^j ≤ 10^k := Nat.pow_le_pow_right (by decide) hj
  have cap : 10^j < c*10^k := by
    have := Nat.mul_le_mul_right (10^k) hc
    have hp : 0 < 10^k := by positivity
    omega
  have h := OMA.T66Decimal.decimal_complement_sum (by omega : 1 ≤ c) hc' k cap
  rw [pow_sum_one] at h
  omega

private lemma front_pair_digits {c k i j : ℕ} (hc : 3 ≤ c) (hc' : c+1 ≤ 10)
    (hi : i ≤ k) (hj : j ≤ k) :
    (Nat.digits 10 ((c+1)*10^k-1-10^i-10^j)).sum = 9*k+c-2 := by
  have vi : 10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) hi
  have vj : 10^j ≤ 10^k := Nat.pow_le_pow_right (by decide) hj
  have cap : 10^i+10^j < (c+1)*10^k := by
    have := Nat.mul_le_mul_right (10^k) (show 4 ≤ c+1 by omega)
    have hp : 0 < 10^k := by positivity
    omega
  have h := OMA.T66Decimal.decimal_complement_sum (by omega : 1 ≤ c+1) hc' k cap
  rw [pair_sum_two] at h
  rw [Nat.sub_sub]
  omega

private lemma half (u : ℕ) (hu : 2 ≤ u) (even : u % 2 = 0) :
    cardFactors u = 2 ↔ (u/2).Prime := by
  have e : 2 * (u/2) = u := by omega
  have h := cardFactors_mul (m:=2) (n:=u/2) (by decide) (by omega)
  rw [e, cardFactors_eq_one_iff_prime.mpr Nat.prime_two] at h
  rw [← cardFactors_eq_one_iff_prime]
  omega

private lemma tail_finish {n m cut : ℕ}
    (least : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (large : 278 < m) (after : cut < m)
    (tail : ∀ L D : ℕ, 10^(L-1) ≤ 10^L-1-D → D < 10^L →
      (Nat.digits 10 D).sum+n = 9*L → cut < 10^L-1-D →
      D % 10 ≠ 0 → cardFactors (10^L-1-D) = 2 →
      ∃ E : ℕ, D < E ∧ E < 10^L ∧ (Nat.digits 10 E).sum = (Nat.digits 10 D).sum ∧
        E % 10 = 0 ∧ cardFactors (10^L-1-E) = 2) : m % 10 = 9 := by
  obtain ⟨hcard,hdigit⟩ := least.1
  by_contra bad
  let L := Nat.log 10 m + 1
  have cap : m < 10^L := Nat.lt_pow_succ_log_self (by decide) m
  have lower : 10^(L-1) ≤ m := by
    simpa [L] using Nat.pow_log_le_self 10 (by omega : m ≠ 0)
  let D := 10^L-1-m
  have cD : D < 10^L := by dsimp [D]; omega
  have back : 10^L-1-D=m := by dsimp [D]; omega
  have complement {x : ℕ} (hx : x < 10^L) :
      (Nat.digits 10 (10^L-1-x)).sum + (Nat.digits 10 x).sum = 9*L := by
    simpa using OMA.T66Decimal.decimal_complement_sum (c:=1) (by decide) (by decide) L (by simpa)
  have es := complement cD
  rw [back,hdigit] at es
  have modL := mod_pow10 (i:=L) (by dsimp [L]; omega)
  have dlast : D % 10 ≠ 0 := by dsimp [D]; omega
  obtain ⟨E,he,hE,hds,_,hpr⟩ := tail L D (by omega) cD (by omega) (by omega) dlast (back ▸ hcard)
  have ht := complement hE
  rw [hds] at ht
  have earlier := least.2 (show 10^L-1-E ∈ {s : ℕ | cardFactors s=2 ∧
    (Nat.digits 10 s).sum=n} from ⟨hpr,by omega⟩)
  omega

/-- Hasler's final-digit assertion holds unconditionally for digit sums at most 260. -/
lemma finite_260 {n m : ℕ} (hn : n ≤ 260)
    (least : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (large : 278 < m) (except : m ≠ 10001) : m % 10 = 9 := by
  by_cases hsmall : n ≤ 26
  · exact OMA.T66SmallLight.base hsmall least large except
  obtain ⟨hcard,hdigit⟩ := least.1
  by_cases hnine : 9 ∣ n
  · have hm := OMA.T66Decimal.semiprime_digitSum_dvd_nine hcard (hdigit ▸ hnine)
    omega
  let k := n/9
  let c := n%9+2
  have hkl : 3 ≤ k := by dsimp [k]; omega
  have hku : k < 29 := by dsimp [k]; omega
  have kp : 1 ≤ k := by omega
  have hc : 3 ≤ c := by dsimp [c]; omega
  have hu : c ≤ 10 := by dsimp [c]; omega
  have neq : 9*k+c-2 = n := by dsimp [c,k]; omega
  have mp := mod_pow10 kp
  have low (i : ℕ) (hi : 1 ≤ i) : 10 ≤ 10^i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi
  have high (i : ℕ) (hi : i ≤ k) : 10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) hi
  have row := OMA.T66FrontTable.front_covered hkl hku hc hu
  by_cases special : c = 5 ∨ c = 8
  · rw [if_pos special] at row
    obtain ⟨i,j,hi,hik,hj,hjk,hpr⟩ := row
    have hc9 : c+1 ≤ 10 := by rcases special with h | h <;> omega
    have hcap : 4*10^k ≤ (c+1)*10^k := Nat.mul_le_mul_right _ (by omega)
    have hmod : (c+1)*10^k % 10 = 0 := by simp [Nat.mul_mod, mp]
    have hle := least.2 (show (c+1)*10^k-1-10^i-10^j ∈
      {s : ℕ | cardFactors s=2 ∧ (Nat.digits 10 s).sum=n} from
      ⟨hpr,(front_pair_digits hc hc9 hik hjk).trans neq⟩)
    have before : m < (c+1)*10^k-3 := by
      have := low i hi
      have := low j hj
      have := low k kp
      omega
    rcases OMA.T66UnitsSeven.below_units_seven kp special before.le
        (hdigit.trans neq.symm) hcard with heq | ⟨a,b,ha,hak,hb,hbk,heq⟩
    · omega
    · have hma := mod_pow10 ha
      have hmb := mod_pow10 hb
      have := high a hak
      have := high b hbk
      have := low k kp
      omega
  · rw [if_neg special] at row
    obtain ⟨j,hj,hjk,hpr⟩ := row
    have hcap : 3*10^k ≤ c*10^k := Nat.mul_le_mul_right _ hc
    have hmod : c*10^k % 10 = 0 := by simp [Nat.mul_mod, mp]
    have hle := least.2 (show c*10^k-1-10^j ∈
      {s : ℕ | cardFactors s=2 ∧ (Nat.digits 10 s).sum=n} from
      ⟨hpr,(front_digits hc hu hjk).trans neq⟩)
    have before : m < c*10^k-2 := by
      have := low j hj
      have := low k kp
      omega
    have dr : n = 9*(k+1)-(11-c) := by omega
    have cls := OMA.T66Decimal.below_units_eight (d:=k+1) (h:=11-c) (s:=m)
      (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at cls
    rw [show 11-(11-c) = c by omega] at cls
    rcases cls before.le (hdigit.trans dr) with heq | ⟨a,ha,hak,heq⟩
    · omega
    · have hma := mod_pow10 ha
      have := high a hak
      have := low k kp
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a213653.main := by
  intro near pair tail
  intro n m least large except
  by_cases hn : n ≤ 260
  · exact finite_260 hn least large except
  obtain ⟨hcard,hdigit⟩ := least.1
  by_cases dn : 9 ∣ n
  · have h := OMA.T66Decimal.semiprime_digitSum_dvd_nine hcard (hdigit ▸ dn)
    omega
  let k := n/9
  let c := n%9+2
  have hk : 29 ≤ k := by dsimp [k]; omega
  have kp : 1 ≤ k := by omega
  have hc : 3 ≤ c := by dsimp [c]; omega
  have hu : c ≤ 10 := by dsimp [c]; omega
  have neq : 9*k+c-2 = n := by dsimp [c,k]; omega
  have mp := mod_pow10 kp
  have low (i : ℕ) (hi : 1 ≤ i) : 10 ≤ 10^i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi
  have high (i : ℕ) (hi : i ≤ k) : 10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) hi
  by_cases special : c = 5 ∨ c = 8
  · let V := (c+1)*10^k-3
    have hc9 : c+1 ≤ 10 := by rcases special with h | h <;> omega
    have h3 : 3 ∣ n := by rw [← neq]; rcases special with h | h <;> rw [h] <;> omega
    have hcap : 4*10^k ≤ (c+1)*10^k := Nat.mul_le_mul_right _ (by omega)
    have hmod : (c+1)*10^k % 10 = 0 := by simp [Nat.mul_mod, mp]
    have early (i j : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
        (hpr : cardFactors ((c+1)*10^k-1-10^i-10^j) = 2) : m < V := by
      have hle := least.2 (show (c+1)*10^k-1-10^i-10^j ∈
        {s : ℕ | cardFactors s=2 ∧ (Nat.digits 10 s).sum=n} from
        ⟨hpr,(front_pair_digits hc hc9 hik hjk).trans neq⟩)
      have := low i hi
      have := low j hj
      have := low k kp
      dsimp [V]
      omega
    by_cases before : m ≤ V
    · rcases OMA.T66UnitsSeven.below_units_seven kp special before
        (hdigit.trans neq.symm) hcard with eq | ⟨i,j,hi,hik,hj,hjk,eq⟩
      · have p := (OMA.T66Decimal.semiprime_iff_prime_third_of_digitSum (hdigit ▸ h3)).1 hcard
        obtain ⟨i,j,hi,hik,hj,hjk,hpr⟩ := pair k c hk special (eq ▸ p)
        exact False.elim ((not_lt_of_ge (show V ≤ m from eq.ge)) (early i j hi hik hj hjk hpr))
      · have hmi := mod_pow10 hi
        have hmj := mod_pow10 hj
        have := high i hik
        have := high j hjk
        have := low k kp
        omega
    · have empty (i j : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
          cardFactors ((c+1)*10^k-1-10^i-10^j) ≠ 2 :=
        fun hpr => before (early i j hi hik hj hjk hpr).le
      have nprime : ¬ (V/3).Prime := by
        intro hpr
        obtain ⟨i,j,hi,hik,hj,hjk,hpr'⟩ := pair k c hk special hpr
        exact empty i j hi hik hj hjk hpr'
      have next := tail k c hk hc hu (by rw [if_pos special]; exact ⟨empty,nprime⟩)
      apply tail_finish (cut:=V) least large (Nat.lt_of_not_ge before)
      simpa only [if_pos special, neq, V] using next
  · let M := c*10^k-2
    have hcap : 3*10^k ≤ c*10^k := Nat.mul_le_mul_right _ hc
    have hmod : c*10^k % 10 = 0 := by simp [Nat.mul_mod, mp]
    have hMge : 2 ≤ M := by have := low k kp; dsimp [M]; omega
    have hMeven : M % 2 = 0 := by dsimp [M]; omega
    have early (j : ℕ) (hi : 1 ≤ j) (hjk : j ≤ k)
        (hpr : cardFactors (c*10^k-1-10^j) = 2) : m < M := by
      have hle := least.2 (show c*10^k-1-10^j ∈
        {s : ℕ | cardFactors s=2 ∧ (Nat.digits 10 s).sum=n} from
        ⟨hpr,(front_digits hc hu hjk).trans neq⟩)
      have := low j hi
      have := low k kp
      dsimp [M]
      omega
    by_cases before : m ≤ M
    · have dr : n = 9*(k+1)-(11-c) := by omega
      have cls := OMA.T66Decimal.below_units_eight (d:=k+1) (h:=11-c) (s:=m)
        (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at cls
      rw [show 11-(11-c) = c by omega] at cls
      rcases cls before (hdigit.trans dr) with eq | ⟨j,hj,hjk,eq⟩
      · change m = M at eq
        have p := (half M hMge hMeven).1 (eq ▸ hcard)
        obtain ⟨j,hj,hjk,hpr⟩ := near k c hk hc hu special p
        exact False.elim ((not_lt_of_ge (show M ≤ m from eq.ge)) (early j hj hjk hpr))
      · have hmp := mod_pow10 hj
        have := high j hjk
        have := low k kp
        omega
    · have empty (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
          cardFactors (c*10^k-1-10^j) ≠ 2 :=
        fun hpr => before (early j hj hjk hpr).le
      have nprime : ¬ (M/2).Prime := by
        intro hpr
        obtain ⟨j,hj,hjk,hpr'⟩ := near k c hk hc hu special hpr
        exact empty j hj hjk hpr'
      have next := tail k c hk hc hu (by rw [if_neg special]; exact ⟨empty,nprime⟩)
      apply tail_finish (cut:=M) least large (Nat.lt_of_not_ge before)
      simpa only [if_neg special, neq, M] using next


end OMA.R_oeis_a213653_R1
