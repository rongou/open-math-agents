import OMAStatements.S_oeis_a369022

namespace A369022Proof

open OMA.S_oeis_a369022

-- Lucas certificate helpers adapted from the local A289629 proof.

/-- Binary modular exponentiation, using one unit of fuel per bit of the exponent. -/
private def modPow (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r
  | f + 1, b, e, r =>
      modPow m f (b * b % m) (e / 2) (if e % 2 = 1 then r * b % m else r)

private theorem modPow_cast (m : ℕ) : ∀ f b e r : ℕ, e < 2 ^ f →
    (modPow m f b e r : ZMod m) = (r : ZMod m) * (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e r he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPow]
  | succ f ih =>
    intro b e r he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    simp only [modPow]
    rw [ih _ _ _ he2]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [if_neg (show ¬ (e % 2 = 1) by omega)]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [← Nat.div_add_mod e 2, h, add_zero, pow_mul]
      ring
    · rw [if_pos h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [← Nat.div_add_mod e 2, h, pow_add, pow_mul, pow_one]
      ring

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ r ∈ l, Nat.Prime r) → q ∣ l.prod → q ∈ l
  | [], _, h => by
    rw [List.prod_nil] at h
    exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | r :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with hr | ht
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hl r List.mem_cons_self)).mp hr))
    · exact List.mem_cons.mpr (Or.inr
        (mem_of_prime_dvd_prod hq l (fun s hs => hl s (List.mem_cons_of_mem r hs)) ht))

/-- Lucas's test with a complete list of the prime factors of p - 1. -/
private theorem prime_of_lucas_certificate (p b fuel : ℕ) (factors : List ℕ)
    (hprime : ∀ q ∈ factors, Nat.Prime q)
    (hprod : factors.prod = p - 1) (hfuel : p - 1 < 2 ^ fuel)
    (hfull : modPow p fuel b (p - 1) 1 % p = 1 % p)
    (hproper : ∀ q ∈ factors, modPow p fuel b ((p - 1) / q) 1 % p ≠ 1 % p) :
    p.Prime := by
  refine lucas_primality p (b : ZMod p) ?_ ?_
  · have heq := modPow_cast p fuel b (p - 1) 1 hfuel
    rw [Nat.cast_one, one_mul] at heq
    rw [← heq]
    have h := (ZMod.natCast_eq_natCast_iff' (modPow p fuel b (p - 1) 1) 1 p).mpr hfull
    simpa only [Nat.cast_one] using h
  · intro q hq hd hpow
    have hmem : q ∈ factors :=
      mem_of_prime_dvd_prod hq factors hprime (by rwa [hprod])
    have hle : (p - 1) / q < 2 ^ fuel := (Nat.div_le_self _ _).trans_lt hfuel
    have heq := modPow_cast p fuel b ((p - 1) / q) 1 hle
    rw [Nat.cast_one, one_mul, hpow] at heq
    have hcast : (modPow p fuel b ((p - 1) / q) 1 : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rwa [Nat.cast_one]
    exact hproper q hmem ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp hcast)

private theorem emax_le_iff {m k : ℕ} : emax m ≤ k ↔ ∀ p, m.factorization p ≤ k := by
  rw [emax, Finset.sup_le_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ m.factorization.support
    · exact h p hp
    · rw [Finsupp.notMem_support_iff.mp hp]
      exact Nat.zero_le k
  · exact fun h p _ => h p

private theorem emax_prime_pow {p k : ℕ} (hp : p.Prime) : emax (p ^ k) = k := by
  apply le_antisymm
  · rw [emax_le_iff, hp.factorization_pow]
    intro q
    by_cases h : q = p
    · subst q
      simp
    · simp [Finsupp.single_eq_of_ne h]
  · have h := emax_le_iff.mp (le_refl (emax (p ^ k))) p
    simpa [hp.factorization_pow] using h

private theorem emax_mul_of_coprime {x y : ℕ} (hxy : x.Coprime y) :
    emax (x * y) = max (emax x) (emax y) := by
  apply le_antisymm
  · rw [emax_le_iff]
    intro p
    rw [Nat.factorization_mul_apply_of_coprime hxy]
    by_cases hx : x.factorization p = 0
    · rw [hx, zero_add]
      exact (emax_le_iff.mp (le_refl (emax y)) p).trans (le_max_right _ _)
    · have hy : y.factorization p = 0 := by
        by_contra h
        have hxmem : p ∈ x.primeFactors :=
          Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hx
        have hymem : p ∈ y.primeFactors :=
          Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr h
        obtain ⟨hp, hpx, _⟩ := Nat.mem_primeFactors.mp hxmem
        have hpy := (Nat.mem_primeFactors.mp hymem).2.1
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpy⟩) hxy
      rw [hy, add_zero]
      exact (emax_le_iff.mp (le_refl (emax x)) p).trans (le_max_left _ _)
  · have h := emax_le_iff.mp (le_refl (emax (x * y)))
    rw [max_le_iff, emax_le_iff, emax_le_iff]
    constructor
    · intro p
      have hp := h p
      rw [Nat.factorization_mul_apply_of_coprime hxy] at hp
      omega
    · intro p
      have hp := h p
      rw [Nat.factorization_mul_apply_of_coprime hxy] at hp
      omega

private theorem emax_mul_prime_pow {m p k : ℕ} (hp : p.Prime)
    (hc : (p ^ k).Coprime m) : emax (p ^ k * m) = max k (emax m) := by
  rw [emax_mul_of_coprime hc, emax_prime_pow hp]

-- The large primes and their recursive Lucas certificates.

private theorem prime_10177 : Nat.Prime 10177 := by norm_num

private theorem prime_11437 : Nat.Prime 11437 := by norm_num

private theorem prime_30367 : Nat.Prime 30367 := by norm_num

private theorem prime_39749 : Nat.Prime 39749 := by norm_num

private theorem prime_43051 : Nat.Prime 43051 := by norm_num

private theorem prime_77477 : Nat.Prime 77477 := by norm_num

private theorem prime_116531 : Nat.Prime 116531 := by norm_num

private theorem prime_130651 : Nat.Prime 130651 := by norm_num

private theorem prime_136399 : Nat.Prime 136399 := by norm_num

private theorem prime_824833 : Nat.Prime 824833 := by norm_num

private theorem prime_1558289 : Nat.Prime 1558289 := by norm_num

private theorem prime_3092581 : Nat.Prime 3092581 := by norm_num

private theorem prime_5166121 : Nat.Prime 5166121 := by norm_num

private theorem prime_62962517 : Nat.Prime 62962517 :=
  prime_of_lucas_certificate 62962517 2 26 [2, 2, 47, 53, 71, 89]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_110637157 : Nat.Prime 110637157 :=
  prime_of_lucas_certificate 110637157 2 27 [2, 2, 3, 7, 17, 77477]
    (by intro q hq; fin_cases hq <;> first | exact prime_77477 | norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_423621923 : Nat.Prime 423621923 :=
  prime_of_lucas_certificate 423621923 2 29 [2, 41, 5166121]
    (by intro q hq; fin_cases hq <;> first | exact prime_5166121 | norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_50666322673 : Nat.Prime 50666322673 :=
  prime_of_lucas_certificate 50666322673 5 36 [2, 2, 2, 2, 3, 3, 7, 211, 211, 1129]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_113203380253 : Nat.Prime 113203380253 :=
  prime_of_lucas_certificate 113203380253 6 37 [2, 2, 3, 11437, 824833]
    (by intro q hq; fin_cases hq <;> first | exact prime_11437 | exact prime_824833 | norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2537176362601 : Nat.Prime 2537176362601 :=
  prime_of_lucas_certificate 2537176362601 7 42 [2, 2, 2, 3, 5, 5, 11, 47, 2753, 2971]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_22107686235523813 : Nat.Prime 22107686235523813 :=
  prime_of_lucas_certificate 22107686235523813 2 55 [2, 2, 3, 3, 7, 11, 1471, 39749, 136399]
    (by intro q hq; fin_cases hq <;> first | exact prime_39749 | exact prime_136399 | norm_num)
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_58953829961396833 : Nat.Prime 58953829961396833 :=
  prime_of_lucas_certificate 58953829961396833 13 56 [2, 2, 2, 2, 2, 3, 7, 11, 1471, 39749, 136399]
    (by intro q hq; fin_cases hq <;> first | exact prime_39749 | exact prime_136399 | norm_num)
    (by decide) (by decide) (by decide) (by decide)

-- The ten factorizations in order, including both neighbors of the run.

private theorem exponent_left : emax 176861489884190499 = 1 := by
  rw [show (176861489884190499 : ℕ) =
      3 ^ 1 * 58953829961396833 ^ 1 by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 3) (by decide),
    emax_prime_pow prime_58953829961396833]
  decide

private theorem exponent_0 : emax 176861489884190500 = 3 := by
  rw [show (176861489884190500 : ℕ) =
      2 ^ 2 * (5 ^ 3 * (43 ^ 1 * (130651 ^ 1 * 62962517 ^ 1))) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 2) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 5) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 43) (by decide),
    emax_mul_prime_pow prime_130651 (by decide),
    emax_prime_pow prime_62962517]
  decide

private theorem exponent_1 : emax 176861489884190501 = 3 := by
  rw [show (176861489884190501 : ℕ) =
      13 ^ 3 * (47 ^ 1 * (71 ^ 1 * (113 ^ 1 * (137 ^ 1 * 1558289 ^ 1)))) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 13) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 47) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 71) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 113) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 137) (by decide),
    emax_prime_pow prime_1558289]
  decide

private theorem exponent_2 : emax 176861489884190502 = 3 := by
  rw [show (176861489884190502 : ℕ) =
      2 ^ 1 * (3 ^ 1 * (17 ^ 3 * (53 ^ 1 * 113203380253 ^ 1))) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 2) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 3) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 17) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 53) (by decide),
    emax_prime_pow prime_113203380253]
  decide

private theorem exponent_3 : emax 176861489884190503 = 3 := by
  rw [show (176861489884190503 : ℕ) =
      7 ^ 3 * (10177 ^ 1 * 50666322673 ^ 1) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 7) (by decide),
    emax_mul_prime_pow prime_10177 (by decide),
    emax_prime_pow prime_50666322673]
  decide

private theorem exponent_4 : emax 176861489884190504 = 3 := by
  rw [show (176861489884190504 : ℕ) =
      2 ^ 3 * 22107686235523813 ^ 1 by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 2) (by decide),
    emax_prime_pow prime_22107686235523813]
  decide

private theorem exponent_5 : emax 176861489884190505 = 3 := by
  rw [show (176861489884190505 : ℕ) =
      3 ^ 3 * (5 ^ 1 * (3092581 ^ 1 * 423621923 ^ 1)) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 3) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 5) (by decide),
    emax_mul_prime_pow prime_3092581 (by decide),
    emax_prime_pow prime_423621923]
  decide

private theorem exponent_6 : emax 176861489884190506 = 3 := by
  rw [show (176861489884190506 : ℕ) =
      2 ^ 1 * (19 ^ 3 * (116531 ^ 1 * 110637157 ^ 1)) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 2) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 19) (by decide),
    emax_mul_prime_pow prime_116531 (by decide),
    emax_prime_pow prime_110637157]
  decide

private theorem exponent_7 : emax 176861489884190507 = 3 := by
  rw [show (176861489884190507 : ℕ) =
      11 ^ 3 * (947 ^ 1 * (1459 ^ 1 * (3167 ^ 1 * 30367 ^ 1))) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 11) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 947) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 1459) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 3167) (by decide),
    emax_prime_pow prime_30367]
  decide

private theorem exponent_right : emax 176861489884190508 = 2 := by
  rw [show (176861489884190508 : ℕ) =
      2 ^ 2 * (3 ^ 1 * (37 ^ 1 * (157 ^ 1 * 2537176362601 ^ 1))) by decide,
    emax_mul_prime_pow (by norm_num : Nat.Prime 2) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 3) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 37) (by decide),
    emax_mul_prime_pow (by norm_num : Nat.Prime 157) (by decide),
    emax_prime_pow prime_2537176362601]
  decide

private def start : ℕ := 176861489884190500

private theorem exponent_interior : ∀ i < 8, emax (start + i) = 3 := by
  intro i hi
  interval_cases i
  · exact exponent_0
  · exact exponent_1
  · exact exponent_2
  · exact exponent_3
  · exact exponent_4
  · exact exponent_5
  · exact exponent_6
  · exact exponent_7

private theorem exact_run : IsExactRun 8 start := by
  have hstart : emax start = 3 := exponent_0
  refine ⟨by decide, by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    exact (exponent_interior i hi).trans hstart.symm
  · have hleft : emax (start - 1) = 1 := exponent_left
    rw [hleft, hstart]
    decide
  · have hright : emax (start + 8) = 2 := exponent_right
    rw [hright, hstart]
    decide

end A369022Proof

open A369022Proof OMA.S_oeis_a369022 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369022.main := by
  classical
  have hexists : ∃ s, IsExactRun 8 s := ⟨start, exact_run⟩
  have hmin : Nat.find hexists ≤ start := Nat.find_min' hexists exact_run
  have hbound : Nat.find hexists ≤ 1770019255373287038727484868192109228824 :=
    hmin.trans (by decide)
  change a 8 ≠ -1 ∧ a 8 ≤ 1770019255373287038727484868192109228824
  rw [a, dif_pos hexists]
  exact ⟨by omega, by exact_mod_cast hbound⟩
