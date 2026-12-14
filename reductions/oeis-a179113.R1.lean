import OMAStatements.S_oeis_a179113

-- Credit: @LudovicTuncay
-- Extends the sparse Mersenne criterion of Mariusz Skałba (2004).
open Finset OMA.S_oeis_a179113

namespace OMA.R_oeis_a179113_R1

/-- Reducing the exponent modulo m preserves a power of two modulo 2^m-1. -/
theorem pow_two_exp_mod_mersenne (m t : ℕ) :
    2^t ≡ 2^(t%m) [MOD 2^m-1] := by
  have h : 2^m ≡ 1 [MOD 2^m-1] := Nat.modEq_sub (Nat.one_le_two_pow)
  calc
    2^t = 2^(t%m) * (2^m)^(t/m) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(t%m) * 1^(t/m) [MOD 2^m-1] := (h.pow (t/m)).mul_left _
    _ = _ := by simp

/-- All cyclic shifts of one exponent contribute one full binary period. -/
theorem sum_cyclic_binary (m : ℕ) (hm : 0 < m) (e : ℕ) :
    ∑ j : Fin m, 2^((e+j.val)%m) = 2^m-1 := by
  let : NeZero m := ⟨hm.ne'⟩
  let a : Fin m := ⟨e%m,Nat.mod_lt _ hm⟩
  have he := Equiv.sum_comp (Equiv.addLeft a) (fun j : Fin m => 2^j.val)
  change ∑ j : Fin m, 2^(a+j).val = ∑ j : Fin m, 2^j.val at he
  simp only [Fin.val_add, a, Nat.mod_add_mod] at he
  rw [he, Fin.sum_univ_eq_sum_range (fun j => 2^j)]
  have h := geom_sum_mul_add (1:ℕ) m
  simp only [one_add_one_eq_two, mul_one] at h
  omega

/-- A nonempty sum of L powers of two divisible by 2^m-1 has L ≥ m. -/
theorem mersenne_dvd_sum_list_length {m : ℕ} (hm : 0 < m) (es : List ℕ)
    (hes : es ≠ []) (hd : 2^m-1 ∣ (es.map (fun e => 2^e)).sum) : m ≤ es.length := by
  let S (j : Fin m) (xs : List ℕ) := (xs.map (fun e => 2^((e+j.val)%m))).sum
  have hcong (j : Fin m) (xs : List ℕ) :
      2^j.val * (xs.map (fun e => 2^e)).sum ≡ S j xs [MOD 2^m-1] := by
    induction xs with
    | nil => simp [S, Nat.ModEq]
    | cons e xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      change _ ≡ 2^((e+j.val)%m) + S j xs [MOD 2^m-1]
      apply Nat.ModEq.add _ ih
      rw [←pow_add, Nat.add_comm]
      exact pow_two_exp_mod_mersenne m _
  have hbound (j : Fin m) : 2^m-1 ≤ S j es := by
    have hpos : 0 < S j es := by
      cases es with
      | nil => contradiction
      | cons e xs =>
        simp only [S, List.map_cons, List.sum_cons]
        positivity
    apply Nat.le_of_dvd hpos
    apply Nat.modEq_zero_iff_dvd.mp
    apply (hcong j es).symm.trans
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).mul_left (2^j.val)
  have htotal (xs : List ℕ) : ∑ j : Fin m, S j xs = xs.length*(2^m-1) := by
    induction xs with
    | nil => simp [S]
    | cons e xs ih =>
      simp only [List.length_cons, Nat.add_mul, one_mul]
      change ∑ j : Fin m, (2^((e+j.val)%m)+S j xs) = _
      rw [Finset.sum_add_distrib, sum_cyclic_binary m hm e, ih, add_comm]
  apply Nat.le_of_mul_le_mul_right (c := 2^m-1)
  · have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound j)
    simpa [htotal] using hb
  · have := Nat.one_lt_pow (a := 2) hm.ne' (by decide)
    omega

private theorem translate_power_sum (E : List ℕ) (s : ℕ) :
    ((E.map (fun e => s+e)).map (fun e => 2^e)).sum = 2^s * (E.map (fun e => 2^e)).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp only [List.map_cons, List.sum_cons, pow_add, ih, Nat.mul_add]

/-- Multiplication by one trinomial concatenates three translated exponent lists.
Repeating a factor of the modulus repeats its corresponding trinomial. -/
theorem list_trinomial_product (F : List ℕ)
    (h : ∀ p ∈ F, ∃ a b : ℕ, p ∣ 2^a+2^b+1) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^F.length ∧ F.prod ∣ (E.map (fun e => 2^e)).sum := by
  induction F with
  | nil => exact ⟨[0], by decide, rfl, one_dvd _⟩
  | cons p F ih =>
    obtain ⟨a,b,hp⟩ := h p (by simp)
    obtain ⟨E,hE,hlen,hd⟩ := ih (fun q hq => h q (by simp [hq]))
    let A := E.map (fun e => a+e)
    let B := E.map (fun e => b+e)
    refine ⟨A ++ B ++ E, by simp [hE], ?_, ?_⟩
    · simp [A,B,hlen,pow_succ]
      omega
    · have hmul := Nat.mul_dvd_mul hp hd
      simp only [List.prod_cons, List.map_append, List.sum_append]
      rw [show (A.map (fun e => 2^e)).sum = _ from translate_power_sum E a,
          show (B.map (fun e => 2^e)).sum = _ from translate_power_sum E b]
      convert hmul using 1
      ring

/-- A modulus has a multiple representable by `3^Ω(N)` powers of two when every prime factor
has a trinomial multiple. Here the number of prime factors counts multiplicities. -/
theorem prime_factor_trinomial_product (N : ℕ) (hN : N ≠ 0)
    (h : ∀ p ∈ N.primeFactors, ∃ a b : ℕ, p ∣ 2^a+2^b+1) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^N.primeFactorsList.length ∧
      N ∣ (E.map (fun e => 2^e)).sum := by
  simpa only [Nat.prod_primeFactorsList hN] using list_trinomial_product N.primeFactorsList
    (fun p hp => h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))

theorem mersenne_trinomial_product (m : ℕ) (hm : 0 < m)
    (h : ∀ p ∈ (2^m-1 : ℕ).primeFactors, ∃ a b : ℕ, p ∣ 2^a+2^b+1) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^(2^m-1 : ℕ).primeFactorsList.length ∧
      (2^m-1) ∣ (E.map (fun e => 2^e)).sum := by
  apply prime_factor_trinomial_product _ _ h
  have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hm.ne'
  omega

/-- Multiplication by `1+2+⋯+2^(d-1)` replaces each original power with a block of length `d`. -/
private theorem block_expand (d : ℕ) (es : List ℕ) :
    ∃ ys : List ℕ, ys.length = d*es.length ∧
      (ys.map (fun e => 2^e)).sum = (∑ j ∈ range d, 2^j) * (es.map (fun e => 2^e)).sum := by
  induction d with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨ys,hy,hs⟩ := ih
    refine ⟨ys ++ es.map (fun e => j+e), ?_, ?_⟩
    · simp [hy, Nat.succ_mul]
    · rw [List.map_append, List.sum_append, hs, translate_power_sum, sum_range_succ, Nat.add_mul]

/-- If a block geometric sum divides a nonempty sum of powers of two, there must be at least `q`
summands. Multiplying by the all-ones block converts the modulus to `2^(d*q)-1`. -/
theorem block_dvd_sum_list_length
    (carry : ∀ {m : ℕ}, 0 < m → ∀ E : List ℕ, E ≠ [] →
      2^m-1 ∣ (E.map (fun e => 2^e)).sum → m ≤ E.length)
    {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (E : List ℕ) (hE : E ≠ [])
    (h : (∑ i ∈ range q, (2^d)^i) ∣ (E.map (fun e => 2^e)).sum) : q ≤ E.length := by
  obtain ⟨ys, hlen, hsum⟩ := block_expand d E
  have hy : ys ≠ [] := by
    have hl := Nat.mul_pos hd (List.length_pos_iff.mpr hE)
    exact List.length_pos_iff.mp (hlen ▸ hl)
  have hdgeom : (∑ j ∈ range d, 2^j) = 2^d-1 := by
    have h₁ := geom_sum_mul_add (1:ℕ) d
    simp only [one_add_one_eq_two, mul_one] at h₁
    omega
  have hblock : (∑ i ∈ range q, (2^d)^i) * (2^d-1) = 2^(d*q)-1 := by
    have h₁ := geom_sum_mul_add (2^d-1 : ℕ) q
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul] at h₁
    omega
  have hdvd : 2^(d*q)-1 ∣ (ys.map (fun e => 2^e)).sum := by
    rw [← hblock, hsum, hdgeom, Nat.mul_comm (2^d-1)]
    exact Nat.mul_dvd_mul h dvd_rfl
  have hl := carry (Nat.mul_pos hd hq) ys hy hdvd
  rw [hlen] at hl
  exact Nat.le_of_mul_le_mul_left hl hd

/-- Every prime divisor of a Mersenne number with prime exponent has that
exponent as the multiplicative order of two. -/
theorem orderOf_two_eq_mersenne_prime_exponent {q p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hd : p ∣ 2 ^ q - 1) : orderOf (2 : ZMod p) = q := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
  have hcast := (ZMod.natCast_eq_zero_iff (2 ^ q - 1) p).2 hd
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero] at hcast
  apply orderOf_eq_prime hcast
  intro h
  have hbad : (1 : ZMod p) = 0 := by linear_combination h
  exact one_ne_zero hbad

theorem prime_exponent_dvd_factor_sub_one {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : p ∣ 2 ^ q - 1) : q ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hord := orderOf_two_eq_mersenne_prime_exponent hq hp hd
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hpow : (2 : ZMod p) ^ q = 1 := hord ▸ pow_orderOf_eq_one _
    simp [h, hq.ne_zero] at hpow
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one htwo

theorem prime_exponent_lt_factor {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : p ∣ 2 ^ q - 1) : q < p := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    (prime_exponent_dvd_factor_sub_one hq hp hd)
  exact lt_of_le_of_lt h (Nat.sub_lt hp.pos Nat.zero_lt_one)

/-- At a prime divisor of a geometric sum of prime length, the base either
reduces to one and the divisor equals that length, or has order that length. -/
theorem geom_sum_prime_factor_cases {q p b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : p ∣ ∑ i ∈ Finset.range q, b ^ i) :
    p = q ∨ (orderOf (b : ZMod p) = q ∧ q ∣ p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum : (∑ i ∈ Finset.range q, (b : ZMod p) ^ i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
  by_cases hb : (b : ZMod p) = 1
  · have hq0 : (q : ZMod p) = 0 := by simpa [hb] using hsum
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).1 ((ZMod.natCast_eq_zero_iff q p).1 hq0))
  · have hgeom := geom_sum_mul (b : ZMod p) q
    rw [hsum, zero_mul] at hgeom
    have hpow := sub_eq_zero.mp hgeom.symm
    have hord := orderOf_eq_prime hpow hb
    have hb0 : (b : ZMod p) ≠ 0 := by
      intro hz
      simp [hz, hq.ne_zero] at hpow
    exact Or.inr ⟨hord, hord ▸ ZMod.orderOf_dvd_card_sub_one hb0⟩

theorem prime_exponent_le_geom_sum_factor {q p b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : p ∣ ∑ i ∈ Finset.range q, b ^ i) : q ≤ p := by
  rcases geom_sum_prime_factor_cases hq hp hd with h | ⟨_, h⟩
  · exact h.ge
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h).trans (Nat.sub_le _ _)

theorem multiply_exponent_lists (A B : List ℕ) :
    ∃ E : List ℕ, E.length = A.length * B.length ∧ (E.map (fun e => 2^e)).sum =
      (A.map (fun e => 2^e)).sum * (B.map (fun e => 2^e)).sum := by
  induction A with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a A ih =>
    obtain ⟨T,htlen,htsum⟩ := ih
    refine ⟨B.map (fun e => a+e) ++ T, ?_, ?_⟩
    · simp [htlen, Nat.succ_mul, Nat.add_comm]
    · rw [List.map_append, List.sum_append, translate_power_sum, htsum]
      simp [Nat.add_mul]

/-- Multiplication adds the exponents in power-of-three bounds for binary representations. -/
theorem combine_prime_power_lists (S : Finset ℕ) (factor cost : ℕ → ℕ)
    (h : ∀ p ∈ S, ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^(cost p) ∧
      factor p ∣ (E.map (fun e => 2^e)).sum) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^(∑ p ∈ S, cost p) ∧
      (∏ p ∈ S, factor p) ∣ (E.map (fun e => 2^e)).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[0], by decide, by simp, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨A,hA,hAlen,hAfac⟩ := h p (by simp)
    obtain ⟨B,hB,hBlen,hBfac⟩ := ih (fun q hq => h q (by simp [hq]))
    obtain ⟨E,hlen,hsum⟩ := multiply_exponent_lists A B
    refine ⟨E, List.length_pos_iff.mp ?_, ?_, ?_⟩
    · rw [hlen]
      exact Nat.mul_pos (List.length_pos_iff.mpr hA) (List.length_pos_iff.mpr hB)
    · rw [Finset.sum_insert hp, pow_add, hlen, hAlen, hBlen]
    · rw [Finset.prod_insert hp, hsum]
      exact Nat.mul_dvd_mul hAfac hBfac

/-- The local cap is the smaller of the multiplicity in `N` and the multiplicity in `2^(p-1)-1`. -/
theorem capped_trinomial_product (N : ℕ) (hN : N ≠ 0)
    (h : ∀ p ∈ N.primeFactors, ∃ E : List ℕ, E ≠ [] ∧
      E.length = 3^(min (N.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) ∧
      p^(N.factorization p) ∣ (E.map (fun e => 2^e)).sum) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^(∑ p ∈ N.primeFactors,
      min (N.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) ∧
      N ∣ (E.map (fun e => 2^e)).sum := by
  simpa only [← Nat.prod_primeFactors_pow_factorization hN] using
    combine_prime_power_lists N.primeFactors (fun p => p^(N.factorization p))
      (fun p => min (N.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) h

theorem block_sum_ne_zero {d q : ℕ} (hq : 0 < q) :
    (∑ i ∈ range q, (2^d : ℕ)^i) ≠ 0 := by
  apply Nat.ne_of_gt
  exact Finset.sum_pos (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hq⟩

theorem no_trinomial_is_term {p : ℕ} (hp : p.Prime)
    (h : ¬ ∃ a b : ℕ, p ∣ 2^a + 2^b + 1) : IsTerm p := by
  refine ⟨hp, hp.odd_of_ne_two ?_, fun a b hab => h ⟨a,b,hab⟩⟩
  rintro rfl
  exact h ⟨0,1,by decide⟩

/-- Block form of Skałba's strict sparse-factor criterion, counting multiplicities. -/
theorem sparse_block_has_exceptional_prime {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hs : 3^(∑ i ∈ range q, (2^d : ℕ)^i).primeFactorsList.length < q) :
    ∃ p ∈ (∑ i ∈ range q, (2^d : ℕ)^i).primeFactors, IsTerm p := by
  classical
  let B := ∑ i ∈ range q, (2^d : ℕ)^i
  by_contra! h
  have hw (p : ℕ) (hp : p ∈ B.primeFactors) : ∃ a b : ℕ, p ∣ 2^a+2^b+1 := by
    by_contra hn
    exact h p hp (no_trinomial_is_term (Nat.prime_of_mem_primeFactors hp) hn)
  obtain ⟨E,hE,hlen,hm⟩ := prime_factor_trinomial_product B (block_sum_ne_zero hq) hw
  have hmin := block_dvd_sum_list_length @mersenne_dvd_sum_list_length hd hq E hE hm
  exact (Nat.not_lt_of_ge (hlen ▸ hmin)) hs

/-- The arithmetic sparsity hypothesis for unbounded prime block lengths. Each local
multiplicity is capped at the Fermat quotient valuation of its prime. -/
def H1 : Prop := ∀ n : ℕ, ∃ q d : ℕ, n < q ∧ q.Prime ∧ 0 < d ∧
  let B := ∑ i ∈ range q, (2^d : ℕ)^i
  3^(∑ p ∈ B.primeFactors, min (B.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) < q

/-- At the Fermat quotient valuation, a single binary summand can be varied
to lift an arbitrary congruence to every higher prime power. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ a C : ℕ,
  p^((2^(p-1)-1 : ℕ).factorization p) ∣ 2^a+C →
  ∀ e : ℕ, ∃ A : ℕ, p^e ∣ 2^A+C

theorem capped_prime_power_witness (lift : H2) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (e a b : ℕ) (hw : p ∣ 2^a+2^b+1) :
    ∃ E : List ℕ, E ≠ [] ∧ E.length = 3^(min e ((2^(p-1)-1 : ℕ).factorization p)) ∧
      p^e ∣ (E.map (fun x => 2^x)).sum := by
  let k := (2^(p-1)-1 : ℕ).factorization p
  let s := min e k
  obtain ⟨E,hE,hlen,hd⟩ := list_trinomial_product (List.replicate s p) (by
    intro x hx
    have := List.eq_of_mem_replicate hx
    subst x
    exact ⟨a,b,hw⟩)
  simp only [List.length_replicate] at hlen
  have hdiv : p^s ∣ (E.map (fun x => 2^x)).sum := by simpa using hd
  by_cases he : e ≤ k
  · exact ⟨E,hE,hlen,by simpa [s,min_eq_left he] using hdiv⟩
  have hs : s = k := min_eq_right (by omega)
  cases E with
  | nil => exact False.elim (hE rfl)
  | cons x xs =>
    obtain ⟨A,hA⟩ := lift p hp hp2 x (xs.map (fun i => 2^i)).sum
      (by change p^k ∣ _; simpa [← hs] using hdiv) e
    exact ⟨A :: xs, by simp, hlen, by simpa using hA⟩

/-- The locally capped prime-factor count suffices at each individual prime block length. -/
theorem capped_block_has_exceptional_prime (lift : H2) {q d : ℕ} (hprime : q.Prime)
    (hq : 2 < q) (hd : 0 < d) (hs : let B := ∑ i ∈ range q, (2^d : ℕ)^i
      3^(∑ p ∈ B.primeFactors, min (B.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) < q) :
    ∃ p ∈ (∑ i ∈ range q, (2^d : ℕ)^i).primeFactors, q ≤ p ∧ IsTerm p := by
  classical
  let B := ∑ i ∈ range q, (2^d : ℕ)^i
  have hsize (p : ℕ) (hp : p ∈ B.primeFactors) : q ≤ p :=
    prime_exponent_le_geom_sum_factor hprime (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  by_contra! h
  have hw (p : ℕ) (hp : p ∈ B.primeFactors) : ∃ a b : ℕ, p ∣ 2^a+2^b+1 := by
    by_contra hn
    exact h p hp (hsize p hp) (no_trinomial_is_term (Nat.prime_of_mem_primeFactors hp) hn)
  obtain ⟨E,hE,hlen,hm⟩ := capped_trinomial_product B (block_sum_ne_zero hprime.pos) (by
    intro p hp
    obtain ⟨a,b,hab⟩ := hw p hp
    exact capped_prime_power_witness lift (Nat.prime_of_mem_primeFactors hp)
      (lt_of_lt_of_le hq (hsize p hp)) _ a b hab)
  have hmin := block_dvd_sum_list_length @mersenne_dvd_sum_list_length hd hprime.pos E hE hm
  exact (Nat.not_lt_of_ge (hlen ▸ hmin)) hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179113.main := by
  intro sparse lift
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨q,d,hq,hprime,hd,hs⟩ := sparse (max n 2)
  obtain ⟨p,_,hp,ht⟩ := capped_block_has_exceptional_prime lift hprime
    (lt_of_le_of_lt (le_max_right n 2) hq) hd hs
  exact ⟨p,ht,by omega⟩

end OMA.R_oeis_a179113_R1
