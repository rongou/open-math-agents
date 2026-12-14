import OMAReductions.R_mo_303141_R1

-- Reduction mo-303141.R1.H2.R1 of step mo-303141.R1.H2
-- Credit: @pRizz

/-! Split the two-sixth-power case into its sum and difference equations.
Factor each into cyclotomic factors and transfer the prime-exponent bounds to those factors. -/

namespace OMA.R_mo_303141_R1_H2_R1

open Finset

private def SixFull (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, 6 ≤ n.factorization p

private def AwaySixFull (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → 6 ≤ n.factorization p

private theorem transfer_at_prime {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : p ∈ a.primeFactors) (hn : ¬ p ∣ b) (h : SixFull (a * b)) :
    6 ≤ a.factorization p := by
  have hmem : p ∈ (a * b).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) b, mul_ne_zero ha hb⟩
  simpa only [Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero] using h p hmem

private theorem not_both_zero {x y p : ℕ} (hp : p.Prime) (hc : Nat.Coprime x y)
    (hx : (x : ZMod p) = 0) (hy : (y : ZMod p) = 0) : False := by
  have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd
    ((ZMod.natCast_eq_zero_iff x p).mp hx) ((ZMod.natCast_eq_zero_iff y p).mp hy)
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

private theorem plus_bound (x y : ℕ) : x ^ 2 * y ^ 2 ≤ x ^ 4 + y ^ 4 := by
  rcases le_total x y with h | h
  · have h' : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h 2
    have hh := Nat.mul_le_mul_right (y ^ 2) h'
    nlinarith
  · have h' : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h 2
    have hh := Nat.mul_le_mul_left (x ^ 2) h'
    nlinarith

theorem plus_factorization (x y : ℕ) :
    (x ^ 2 + y ^ 2) * (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) = x ^ 6 + y ^ 6 := by
  apply Nat.add_right_cancel (m := (x ^ 2 + y ^ 2) * (x ^ 2 * y ^ 2))
  rw [← mul_add, Nat.sub_add_cancel (plus_bound x y)]
  ring

private theorem square_eq_zero {K : Type*} [Field K] {x : K} (h : x ^ 2 = 0) :
    x = 0 := by
  rw [pow_two, mul_eq_zero] at h
  exact h.elim id id

private theorem sum_squares_mod_three :
    ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide

private theorem plus_factors_coprime {x y : ℕ} (hc : Nat.Coprime x y) :
    Nat.Coprime (x ^ 2 + y ^ 2) (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) := by
  by_contra h
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have : Fact p.Prime := ⟨hp⟩
  have hsq : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr h1
  by_cases hp3 : p = 3
  · subst p
    have e := sum_squares_mod_three _ _ hsq
    exact not_both_zero hp hc e.1 e.2
  have ht : ((x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h2
  have hq : (x : ZMod p) ^ 4 + (y : ZMod p) ^ 4 -
      (x : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_sub (plus_bound x y), Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using ht
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hdiv).resolve_left hp.ne_one)
  have hprod : (3 : ZMod p) * (x : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    linear_combination congrArg (fun z : ZMod p => z ^ 2) hsq - hq
  have hor : (x : ZMod p) = 0 ∨ (y : ZMod p) = 0 := by
    simpa [mul_eq_zero, hthree] using hprod
  rcases hor with hx | hy
  · have hyy : (y : ZMod p) ^ 2 = 0 := by simpa [hx] using hsq
    exact not_both_zero hp hc hx (square_eq_zero hyy)
  · have hxx : (x : ZMod p) ^ 2 = 0 := by simpa [hy] using hsq
    exact not_both_zero hp hc (square_eq_zero hxx) hy

theorem plus_filters {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y)
    (hf : SixFull (x ^ 6 + y ^ 6)) :
    SixFull (x ^ 2 + y ^ 2) ∧ SixFull (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) := by
  have h := plus_factorization x y
  have hpos : 0 < (x ^ 2 + y ^ 2) * (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) := by
    rw [h]
    positivity
  have h1 : x ^ 2 + y ^ 2 ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have h2 : x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2 ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hc' := plus_factors_coprime hc
  constructor
  · intro p hp
    have hpn := Nat.prime_of_mem_primeFactors hp
    exact transfer_at_prime h1 h2 hp
      (OMA.R_mo_303141_R1.not_dvd_of_coprime hpn (Nat.dvd_of_mem_primeFactors hp) hc'.gcd_eq_one)
      (h ▸ hf)
  · intro p hp
    have hpn := Nat.prime_of_mem_primeFactors hp
    have hswap : (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) * (x ^ 2 + y ^ 2) = x ^ 6 + y ^ 6 := by
      rwa [mul_comm]
    exact transfer_at_prime h2 h1 hp
      (OMA.R_mo_303141_R1.not_dvd_of_coprime hpn (Nat.dvd_of_mem_primeFactors hp) hc'.symm.gcd_eq_one)
      (hswap ▸ hf)

theorem plus_opposite_parity {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y)
    (hf : SixFull (x ^ 6 + y ^ 6)) : Odd (x + y) := by
  rcases Nat.even_or_odd x with hx2 | hx2 <;> rcases Nat.even_or_odd y with hy2 | hy2
  · have d : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (even_iff_two_dvd.mp hx2) (even_iff_two_dvd.mp hy2)
    rw [hc.gcd_eq_one] at d
    omega
  · exact hx2.add_odd hy2
  · exact hx2.add_even hy2
  · have h1 := (plus_filters hx hy hc hf).1
    obtain ⟨u, rfl⟩ := hx2
    obtain ⟨v, rfl⟩ := hy2
    have eq : (2 * u + 1) ^ 2 + (2 * v + 1) ^ 2 = 4 * (u ^ 2 + u + v ^ 2 + v) + 2 := by ring
    have hd : 2 ∣ (2 * u + 1) ^ 2 + (2 * v + 1) ^ 2 := by rw [eq]; omega
    have hm : 2 ∈ ((2 * u + 1) ^ 2 + (2 * v + 1) ^ 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by positivity⟩
    have h64 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (h1 2 hm)
    have h4 := (show 4 ∣ 2 ^ 6 by decide).trans h64
    rw [eq] at h4
    omega

theorem plus_factor_prime_mod_four {x y p : ℕ} (hxy : Nat.Coprime x y)
    (hodd : Odd (x + y)) (hp : p ∈ (x ^ 2 + y ^ 2).primeFactors) : p % 4 = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (n := x ^ 2 + y ^ 2) rfl hxy
  have hns := ZMod.exists_sq_eq_neg_one_iff.mp
    (ZMod.isSquare_neg_one_of_dvd (Nat.dvd_of_mem_primeFactors hp) hs)
  have h2 : p ≠ 2 := by
    rintro rfl
    have h : Even (x ^ 2 + y ^ 2) := even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    simp [Nat.even_add, Nat.even_pow] at h
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_add.mpr h)
  have he := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
  omega

theorem difference_factorization (x d : ℕ) :
    (x + d) ^ 6 =
      x ^ 6 + d * (2 * x + d) * (x ^ 2 + x * d + d ^ 2) *
        (3 * x ^ 2 + 3 * x * d + d ^ 2) := by
  ring

private theorem diff_support_field {K : Type*} [Field K] {x d : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hne : ¬ (x = 0 ∧ d = 0)) :
    (d = 0 → (2 * x + d ≠ 0 ∧ x ^ 2 + x * d + d ^ 2 ≠ 0 ∧
      3 * x ^ 2 + 3 * x * d + d ^ 2 ≠ 0)) ∧
    (2 * x + d = 0 → (x ^ 2 + x * d + d ^ 2 ≠ 0 ∧
      3 * x ^ 2 + 3 * x * d + d ^ 2 ≠ 0)) ∧
    (x ^ 2 + x * d + d ^ 2 = 0 → 3 * x ^ 2 + 3 * x * d + d ^ 2 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hx : x ≠ 0 := fun e => hne ⟨e, hd⟩
    simp [hd, h2, h3, hx]
  · intro hs
    have hd : d = -(2 * x) := by linear_combination hs
    have hx : x ≠ 0 := by
      intro hx
      exact hne ⟨hx, by simp [hd, hx]⟩
    constructor
    · intro hm
      have h : 3 * x ^ 2 = 0 := by
        rw [hd] at hm
        linear_combination hm
      exact (mul_ne_zero h3 (pow_ne_zero _ hx)) h
    · intro hp
      have h : x ^ 2 = 0 := by
        rw [hd] at hp
        linear_combination hp
      exact (pow_ne_zero _ hx) h
  · intro hm hp
    have h : (2 * x) * (x + d) = 0 := by linear_combination hp - hm
    have hxOr : x = 0 ∨ x + d = 0 := by simpa [mul_eq_zero, h2] using h
    rcases hxOr with e | e
    · have hd : d ^ 2 = 0 := by simpa [e] using hm
      exact hne ⟨e, square_eq_zero hd⟩
    · have hd : d = -x := by linear_combination e
      have hx : x ^ 2 = 0 := by
        rw [hd] at hm
        linear_combination hm
      have hx0 := square_eq_zero hx
      exact hne ⟨hx0, by simp [hd, hx0]⟩

theorem difference_filters {x d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hc : Nat.Coprime x (x + d)) (hf : SixFull ((x + d) ^ 6 - x ^ 6)) :
    AwaySixFull d ∧ AwaySixFull (2 * x + d) ∧ AwaySixFull (x ^ 2 + x * d + d ^ 2) ∧
      AwaySixFull (3 * x ^ 2 + 3 * x * d + d ^ 2) := by
  let s := 2 * x + d
  let q := x ^ 2 + x * d + d ^ 2
  let r := 3 * x ^ 2 + 3 * x * d + d ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have heq : (x + d) ^ 6 - x ^ 6 = d * s * q * r := by
    rw [difference_factorization, Nat.add_sub_cancel_left]
  rw [heq] at hf
  have support (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      (p ∣ d → ¬p ∣ s ∧ ¬p ∣ q ∧ ¬p ∣ r) ∧
      (p ∣ s → ¬p ∣ d ∧ ¬p ∣ q ∧ ¬p ∣ r) ∧
      (p ∣ q → ¬p ∣ d ∧ ¬p ∣ s ∧ ¬p ∣ r) ∧
      (p ∣ r → ¬p ∣ d ∧ ¬p ∣ s ∧ ¬p ∣ q) := by
    have : Fact p.Prime := ⟨hp⟩
    have neq2 : (2 : ZMod p) ≠ 0 := fun hz => h2
      (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz)).resolve_left hp.ne_one)
    have neq3 : (3 : ZMod p) ≠ 0 := fun hz => h3
      (((Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp hz)).resolve_left hp.ne_one)
    have nzero : ¬ ((x : ZMod p) = 0 ∧ (d : ZMod p) = 0) := by
      rintro ⟨hxZ, hdZ⟩
      exact not_both_zero hp hc hxZ (by push_cast; rw [hxZ, hdZ, add_zero])
    have h := diff_support_field neq2 neq3 nzero
    simp only [← ZMod.natCast_eq_zero_iff]
    dsimp [s, q, r]
    push_cast
    tauto
  have transfer {a b : ℕ} {p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ∈ a.primeFactors)
      (hnd : ¬p ∣ b) (he : a * b = d * s * q * r) : 6 ≤ a.factorization p :=
    transfer_at_prime ha hb hp hnd (he ▸ hf)
  change AwaySixFull d ∧ AwaySixFull s ∧ AwaySixFull q ∧ AwaySixFull r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    obtain ⟨hs', hq', hr'⟩ := (support p hp h2 h3).1 (Nat.dvd_of_mem_primeFactors hm)
    exact transfer (b := s * q * r) hd.ne' (by positivity) hm (by simp [hp.dvd_mul, hs', hq', hr']) (by ring)
  · intro p hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    obtain ⟨hd', hq', hr'⟩ := (support p hp h2 h3).2.1 (Nat.dvd_of_mem_primeFactors hm)
    exact transfer (b := d * q * r) hs.ne' (by positivity) hm (by simp [hp.dvd_mul, hd', hq', hr']) (by ring)
  · intro p hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    obtain ⟨hd', hs', hr'⟩ := (support p hp h2 h3).2.2.1 (Nat.dvd_of_mem_primeFactors hm)
    exact transfer (b := d * s * r) hq.ne' (by positivity) hm (by simp [hp.dvd_mul, hd', hs', hr']) (by ring)
  · intro p hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    obtain ⟨hd', hs', hq'⟩ := (support p hp h2 h3).2.2.2 (Nat.dvd_of_mem_primeFactors hm)
    exact transfer (b := d * s * q) hr.ne' (by positivity) hm (by simp [hp.dvd_mul, hd', hs', hq']) (by ring)



private theorem quartic_mod_two :
    ∀ u v : ZMod 2, u ^ 4 + v ^ 4 - u ^ 2 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide

private theorem quartic_mod_three :
    ∀ u v : ZMod 3, u ^ 4 + v ^ 4 - u ^ 2 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide

theorem plus_quartic_prime_mod_twelve {x y p : ℕ} (hc : Nat.Coprime x y)
    (hp : p ∈ (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2).primeFactors) : p % 12 = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have hle : x ^ 2 * y ^ 2 ≤ x ^ 4 + y ^ 4 := by
    rcases le_total x y with h | h
    · have ht := Nat.mul_le_mul_right (y ^ 2) (Nat.pow_le_pow_left h 2)
      nlinarith
    · have ht := Nat.mul_le_mul_left (x ^ 2) (Nat.pow_le_pow_left h 2)
      nlinarith
  have ht : (x : ZMod p) ^ 4 + (y : ZMod p) ^ 4 - (x : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      using (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
  have notboth : ¬ ((x : ZMod p) = 0 ∧ (y : ZMod p) = 0) := by
    rintro ⟨hx, hy⟩
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx) ((ZMod.natCast_eq_zero_iff _ _).mp hy)
    rw [hc.gcd_eq_one] at hd
    exact pp.not_dvd_one hd
  have hp2 : p ≠ 2 := by rintro rfl; exact notboth (quartic_mod_two _ _ ht)
  have hp3 : p ≠ 3 := by rintro rfl; exact notboth (quartic_mod_three _ _ ht)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro e
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp e)).resolve_left pp.ne_one)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro e
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp e)).resolve_left pp.ne_one)
  have hy : (y : ZMod p) ≠ 0 := by
    intro hz
    apply notboth
    refine ⟨?_, hz⟩
    by_contra hx
    exact (pow_ne_zero 4 hx) (by simpa [hz] using ht)
  let w : ZMod p := (x : ZMod p) / y
  have hw : w ^ 4 - w ^ 2 + 1 = 0 := by
    dsimp [w]
    rw [div_pow, div_pow]
    field_simp
    linear_combination ht
  have h6 : w ^ 6 = -1 := by linear_combination (w ^ 2 + 1) * hw
  have h12 : w ^ 12 = 1 := by
    rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul, h6]
    norm_num
  have h6ne : w ^ 6 ≠ 1 := by
    intro h
    exact h2 (by linear_combination h6 - h)
  have h4ne : w ^ 4 ≠ 1 := by
    intro h
    have hsq : w ^ 2 = 2 := by linear_combination h - hw
    exact h3 (by linear_combination h - congrArg (fun v : ZMod p => v ^ 2) hsq)
  have hord : orderOf w = 12 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h12 ?_
    intro q hq hqd
    rw [show 12 = 2 * 2 * 3 by decide, hq.dvd_mul, hq.dvd_mul] at hqd
    rcases hqd with (h | h) | h
    · rwa [((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one]
    · rwa [((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one]
    · rwa [((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hq.ne_one]
  have hwn : w ≠ 0 := by
    intro e
    simp [e] at h12
  have hdiv : 12 ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hwn
  obtain ⟨k, hk⟩ := hdiv
  have hpp := pp.pos
  omega

theorem sum_not_cube {x y t : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 6 + y ^ 6 = t ^ 3) :
    False := by
  have ht : t ≠ 0 := by
    rintro rfl
    norm_num at h
    exact hx.ne' h.1
  have he : (x ^ 2) ^ 3 + (y ^ 2) ^ 3 = t ^ 3 := by
    simpa only [← pow_mul, show 2 * 3 = 6 by decide] using h
  exact fermatLastTheoremThree _ _ _ (by positivity) (by positivity) ht he

theorem difference_not_cube {x d t : ℕ} (hx : 0 < x) (hd : 0 < d)
    (h : (x + d) ^ 6 - x ^ 6 = t ^ 3) : False := by
  have hdif : x ^ 6 < (x + d) ^ 6 := Nat.pow_lt_pow_left (by omega) (by decide)
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have he : (x ^ 2) ^ 3 + t ^ 3 = ((x + d) ^ 2) ^ 3 := by
    rw [← h, ← pow_mul, ← pow_mul, show 2 * 3 = 6 by decide]
    omega
  exact fermatLastTheoremThree _ _ _ (by positivity) ht (by positivity) he

theorem exceptional_exponent_of_not_cube {n : ℕ} (hn : n ≠ 0) (hf : SixFull n)
    (he : ¬ ∃ t : ℕ, n = t ^ 3) :
    ∃ p ∈ n.primeFactors, 7 ≤ n.factorization p ∧ ¬ 3 ∣ n.factorization p := by
  by_contra! h
  have h3 (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ∣ n.factorization p := by
    have ht := hf p hp
    by_contra hd
    have h7 : 7 ≤ n.factorization p := by
      by_contra! hlt
      have h6 : n.factorization p = 6 := by omega
      exact hd (h6 ▸ (by decide : 3 ∣ 6))
    exact hd (h p hp h7)
  apply he
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      rw [← Finset.prod_pow]
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h3 p hp)]



/-- The sum branch has two separately 6-full cyclotomic factors with restricted prime
classes. The sum must contain an exponent at least 7 that is not divisible by 3. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y → Odd (x + y) →
    SixFull (x ^ 2 + y ^ 2) → SixFull (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2) →
    (∀ p ∈ (x ^ 2 + y ^ 2).primeFactors, p % 4 = 1) →
    (∀ p ∈ (x ^ 4 + y ^ 4 - x ^ 2 * y ^ 2).primeFactors, p % 12 = 1) →
    (∃ p ∈ (x ^ 6 + y ^ 6).primeFactors,
      7 ≤ (x ^ 6 + y ^ 6).factorization p ∧ ¬ 3 ∣ (x ^ 6 + y ^ 6).factorization p) →
    False

/-- In the difference branch, write the larger base as x + d. All four factors
are 6-full away from 2 and 3, whose valuations are tested in the whole difference. -/
def H2 : Prop :=
  ∀ x d : ℕ, 0 < x → 0 < d → Nat.Coprime x (x + d) →
    AwaySixFull d → AwaySixFull (2 * x + d) →
    AwaySixFull (x ^ 2 + x * d + d ^ 2) →
    AwaySixFull (3 * x ^ 2 + 3 * x * d + d ^ 2) →
    (∀ p ∈ ({2, 3} : Finset ℕ), p ∣ (x + d) ^ 6 - x ^ 6 →
      6 ≤ ((x + d) ^ 6 - x ^ 6).factorization p) →
    (∃ p ∈ ((x + d) ^ 6 - x ^ 6).primeFactors,
      7 ≤ ((x + d) ^ 6 - x ^ 6).factorization p ∧
        ¬ 3 ∣ ((x + d) ^ 6 - x ^ 6).factorization p) →
    False

theorem main : H1 → H2 → OMA.R_mo_303141_R1.H2 := by
  have root_positive {n z : ℕ} (hn : 0 < n) (he : n = z ^ 6) : 0 < z := by
    by_contra! bad
    have hz : z = 0 := by omega
    simp [he, hz] at hn
  have roots_coprime {x y : ℕ} (hc : Nat.gcd (x ^ 6) (y ^ 6) = 1) : Nat.Coprime x y := by
    have h : Nat.Coprime (x ^ 6) (y ^ 6) := hc
    simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 6), Nat.coprime_pow_right_iff
      (by decide : 0 < 6)] using h
  intro hsum hdiff A B C ha hb hab hg hA hB hC hcases
  obtain ⟨hAB, hAC, hBC⟩ := OMA.R_mo_303141_R1.pairwise_coprime hab hg
  have diff_case {x y : ℕ} (hx : 0 < x) (hc : Nat.Coprime x y)
      (hlt : x ^ 6 < y ^ 6) (hf : SixFull (y ^ 6 - x ^ 6)) : False := by
    have hxy : x < y := by
      by_contra! c
      exact hlt.not_ge (Nat.pow_le_pow_left c _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy.le
    have hd : 0 < d := by omega
    obtain ⟨hd', hs, hq, hr⟩ := difference_filters hx hd hc hf
    have not_cube : ¬ ∃ t : ℕ, (x + d) ^ 6 - x ^ 6 = t ^ 3 :=
      fun ⟨t, ht⟩ => difference_not_cube hx hd ht
    have ex := exceptional_exponent_of_not_cube (Nat.sub_pos_of_lt hlt).ne' hf not_cube
    refine hdiff x d hx hd hc hd' hs hq hr ?_ ex
    intro p hp hpd
    have hprime : p.Prime := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    exact hf p (Nat.mem_primeFactors.mpr ⟨hprime, hpd, (Nat.sub_pos_of_lt hlt).ne'⟩)
  rcases hcases with ⟨⟨x, ex⟩, ⟨y, ey⟩, _⟩ |
      ⟨⟨x, ex⟩, _, ⟨y, ey⟩⟩ | ⟨_, ⟨x, ex⟩, ⟨y, ey⟩⟩
  · have hx := root_positive ha ex
    have hy := root_positive hb ey
    have hc : Nat.Coprime x y := roots_coprime (by simpa only [ex, ey] using hAB)
    have heC : C = x ^ 6 + y ^ 6 := by simpa only [ex, ey] using hab.symm
    have hfull : SixFull (x ^ 6 + y ^ 6) := heC ▸ hC
    obtain ⟨hs, hq⟩ := plus_filters hx hy hc hfull
    have hodd := plus_opposite_parity hx hy hc hfull
    have exc := exceptional_exponent_of_not_cube (by positivity) hfull
      (fun ⟨t, ht⟩ => sum_not_cube hx hy ht)
    exact hsum x y hx hy hc hodd hs hq (fun p hp => plus_factor_prime_mod_four hc hodd hp)
      (fun p hp => plus_quartic_prime_mod_twelve hc hp) exc
  · have hc : Nat.Coprime x y := roots_coprime (by simpa only [ex, ey] using hAC)
    have hlt : x ^ 6 < y ^ 6 := by omega
    have heB : B = y ^ 6 - x ^ 6 := by omega
    exact diff_case (root_positive ha ex) hc hlt (heB ▸ hB)
  · have hc : Nat.Coprime x y := roots_coprime (by simpa only [ex, ey] using hBC)
    have hlt : x ^ 6 < y ^ 6 := by omega
    have heA : A = y ^ 6 - x ^ 6 := by omega
    exact diff_case (root_positive hb ex) hc hlt (heA ▸ hA)

end OMA.R_mo_303141_R1_H2_R1
