import OMAReductions.R_oeis_a260947_R1

/-!
For a safe prime p = 2q+1, an element with q-th power −1 is primitive
if it differs from −1. Dividing p by floor(sqrt(p))+1 gives a small scale
with q-th power −1. Two scales of the triple (9,16,25) ensure a positive
sum below p and avoid −1 in the product. Six fixed pairs supply the bounded
safe-prime cases, with every arithmetic check verified by the kernel.

The remaining primes split at the factor 5 of p−1, where the four primitive-root
requirements can exclude all but one residue class of the scaling exponent.

Source: OEIS A260947, Zhi-Wei Sun's conjecture. Credit: @Ho2ru.
-/


namespace A260947

theorem half_power_ne_zero {p q : ℕ} [Fact p.Prime] {x : ZMod p}
    (hq : q ≠ 0) (hx : x ^ q = -1) : x ≠ 0 := by
  intro h
  rw [h, zero_pow hq] at hx
  exact (neg_ne_zero.mpr one_ne_zero) hx.symm

/-- For a safe prime, a nonresidue other than minus one has full multiplicative order. -/
theorem primitive_of_half_power {p q : ℕ} [Fact p.Prime] (hpq : p = 2 * q + 1)
    (hq : q.Prime) (hqbig : 3 < q) {x : ZMod p} (hx : x ^ q = -1)
    (hne : x ≠ -1) : IsPrimitiveRoot x (p - 1) := by
  let _ : Fact (2 < p) := ⟨by omega⟩
  have hn : p - 1 = 2 * q := by omega
  have hx0 := half_power_ne_zero hq.ne_zero hx
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one hx0) ?_
  intro r hr hrd
  rw [hn] at hrd ⊢
  rcases hr.dvd_mul.mp hrd with hr2 | hrq
  · have e : r = 2 :=
      (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
    subst r
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), hx]
    exact ZMod.neg_one_ne_one
  · have e : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    subst r
    rw [Nat.mul_div_cancel 2 hq.pos]
    intro hs
    have hs' : x ^ 2 = (1 : ZMod p) ^ 2 := by simpa only [one_pow] using hs
    rcases eq_or_eq_neg_of_sq_eq_sq x 1 hs' with hone | hneg
    · rw [hone, one_pow] at hx
      exact ZMod.neg_one_ne_one hx.symm
    · exact hne hneg

/-- Multiplying by a nonzero square preserves the half-power. -/
theorem square_mul_half_power {p q : ℕ} [Fact p.Prime] (hpq : p = 2 * q + 1)
    {s x : ZMod p} (hs : s ≠ 0) : (s ^ 2 * x) ^ q = x ^ q := by
  have hn : p - 1 = 2 * q := by omega
  rw [mul_pow, ← pow_mul, ← hn, ZMod.pow_card_sub_one_eq_one hs, one_mul]

end A260947


namespace A260947

/-- An elementary square-root bound for a witness whose half-power is minus one. -/
theorem exists_small_half_power {p q : ℕ} [Fact p.Prime]
    (hpq : p = 2 * q + 1) (hqo : Odd q) (hlarge : 16384 ≤ p) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Nat.sqrt p + 1 ∧ (t : ZMod p) ^ q = -1 := by
  have hp : p.Prime := Fact.out
  let k := Nat.sqrt p + 1
  have hs : 2 ≤ Nat.sqrt p := Nat.le_sqrt'.mpr (by omega)
  have hk₂ : 2 ≤ k := by dsimp [k]; omega
  have hkp : k < p := by
    have hdouble : 2 * Nat.sqrt p ≤ p :=
      (Nat.mul_le_mul_right (Nat.sqrt p) hs).trans (Nat.sqrt_le p)
    dsimp [k]
    omega
  have hperiod : p - 1 = 2 * q := by omega
  by_contra hnone
  have hone (t : ℕ) (htpos : 0 < t) (htk : t ≤ k) : (t : ZMod p) ^ q = 1 := by
    have htlt : t < p := lt_of_le_of_lt htk hkp
    have htnz : (t : ZMod p) ≠ 0 := by
      intro hz
      exact (Nat.not_dvd_of_pos_of_lt htpos htlt) ((ZMod.natCast_eq_zero_iff t p).mp hz)
    have hsq : ((t : ZMod p) ^ q) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm q 2, ← hperiod]
      exact ZMod.pow_card_sub_one_eq_one htnz
    exact (sq_eq_one_iff.mp hsq).resolve_right (fun ht => hnone ⟨t, htpos, htk, ht⟩)
  let l := p / k
  let r := p % k
  have hkpos : 0 < k := by omega
  have hlpos : 0 < l := Nat.div_pos hkp.le hkpos
  have hll : l < k := Nat.div_lt_of_lt_mul (show p < k * k from Nat.lt_succ_sqrt p)
  have hrl : r < k := Nat.mod_lt p hkpos
  have hrpos : 0 < r := by
    by_contra! hnpos
    have hzero : r = 0 := by omega
    have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hzero
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  have hdecomp : r + k * l = p := Nat.mod_add_div p k
  have hsum := congrArg (fun n : ℕ => (n : ZMod p)) hdecomp
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] at hsum
  have hz : (k : ZMod p) * (l : ZMod p) = -(r : ZMod p) := by
    linear_combination hsum
  have hpow := congrArg (fun z : ZMod p => z ^ q) hz
  change ((k : ZMod p) * (l : ZMod p)) ^ q = (-(r : ZMod p)) ^ q at hpow
  rw [mul_pow, hqo.neg_pow, hone k hkpos le_rfl, hone l hlpos hll.le, hone r hrpos hrl.le,
    one_mul] at hpow
  let _ : Fact (2 < p) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one hpow.symm

end A260947

namespace A260947

private def NaturalWitness (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b < p ∧
    IsPrimitiveRoot (a : ZMod p) (p - 1) ∧
    IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
    IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

private theorem cast_ne_neg_one {p n : ℕ} [Fact p.Prime] (hn : n < p - 1) :
    (n : ZMod p) ≠ -1 := by
  intro h
  have hz : ((n + 1 : ℕ) : ZMod p) = 0 := by
    simp only [Nat.cast_add, Nat.cast_one, h, neg_add_cancel]
  have hd := (ZMod.natCast_eq_zero_iff (n + 1) p).mp hz
  have := Nat.le_of_dvd (by omega : 0 < n + 1) hd
  omega

private theorem field_of_natural {p : ℕ} (h : NaturalWitness p) :
    ∃ a b : ZMod p,
      (a ≠ b ∧ IsPrimitiveRoot a (p - 1) ∧ IsPrimitiveRoot b (p - 1) ∧
        IsPrimitiveRoot (a + b) (p - 1) ∧ IsPrimitiveRoot (a * b * (a + b)) (p - 1)) ∧
      a.val + b.val < p := by
  obtain ⟨a,b,ha,hab,hs,haRoot,hbRoot,hsRoot,hpRoot⟩ := h
  have haVal : (a : ZMod p).val = a := ZMod.val_natCast_of_lt (by omega)
  have hbVal : (b : ZMod p).val = b := ZMod.val_natCast_of_lt (by omega)
  have hne : (a : ZMod p) ≠ b := by
    intro h
    have hv := congrArg ZMod.val h
    rw [haVal, hbVal] at hv
    omega
  refine ⟨a,b,⟨hne,haRoot,hbRoot,?_,?_⟩,?_⟩
  · simpa only [Nat.cast_add] using hsRoot
  · simpa only [Nat.cast_mul, Nat.cast_add] using hpRoot
  · rwa [haVal, hbVal]

end A260947

namespace A260947

private def scaledProduct (p t : ℕ) : ZMod p :=
  ((9 * t * (16 * t) * (25 * t) : ℕ) : ZMod p)

private theorem scaledPower {p q : ℕ} [Fact p.Prime] (hpq : p = 2 * q + 1)
    (s t : ℕ) (hs : 0 < s) (hsp : s < p) (ht : (t : ZMod p) ^ q = -1) :
    ((((s * s) * t : ℕ) : ZMod p) ^ q) = -1 := by
  have hs0 : (s : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff s p).mp h
    exact (not_le_of_gt hsp) (Nat.le_of_dvd hs this)
  simpa only [Nat.cast_mul, pow_two, ht] using
    (square_mul_half_power hpq (s := (s : ZMod p)) (x := (t : ZMod p)) hs0)

private theorem witness_at_scale {p q : ℕ} [Fact p.Prime]
    (hpq : p = 2 * q + 1) (hq : q.Prime) (h37 : 37 ≤ p)
    {t : ℕ} (ht0 : 0 < t) (htp : 25 * t < p - 1) (ht : (t : ZMod p) ^ q = -1)
    (hproduct : scaledProduct p t ≠ -1) : NaturalWitness p := by
  have hq3 : 3 < q := by omega
  have ha : ((9 * t : ℕ) : ZMod p) ^ q = -1 := scaledPower hpq 3 t (by decide) (by omega) ht
  have hb : ((16 * t : ℕ) : ZMod p) ^ q = -1 := scaledPower hpq 4 t (by decide) (by omega) ht
  have hc : ((25 * t : ℕ) : ZMod p) ^ q = -1 := scaledPower hpq 5 t (by decide) (by omega) ht
  have hd : scaledProduct p t ^ q = -1 := by
    unfold scaledProduct
    let a : ℕ := 9 * t
    let b : ℕ := 16 * t
    let c : ℕ := 25 * t
    change (((a * b * c : ℕ) : ZMod p) ^ q) = -1
    simp only [Nat.cast_mul, mul_pow, show (a : ZMod p) ^ q = -1 from ha,
      show (b : ZMod p) ^ q = -1 from hb, show (c : ZMod p) ^ q = -1 from hc,
      neg_mul_neg, one_mul]
  have hs : 9 * t + 16 * t = 25 * t := by omega
  refine ⟨9 * t, 16 * t, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact primitive_of_half_power hpq hq hq3 ha (cast_ne_neg_one (by omega))
  · exact primitive_of_half_power hpq hq hq3 hb (cast_ne_neg_one (by omega))
  · rw [hs]
    exact primitive_of_half_power hpq hq hq3 hc (cast_ne_neg_one htp)
  · rw [hs]
    exact primitive_of_half_power hpq hq hq3 hd hproduct

private theorem safe_large {p q : ℕ} [Fact p.Prime]
    (hpq : p = 2 * q + 1) (hq : q.Prime) (hlarge : 16384 ≤ p) :
    NaturalWitness p := by
  have hqOdd := hq.odd_of_ne_two (by omega)
  obtain ⟨t, ht0, ht, hpow⟩ := exists_small_half_power hpq hqOdd hlarge
  have hsqrt : 128 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsize : 128 * p.sqrt ≤ p :=
    (Nat.mul_le_mul_right p.sqrt hsqrt).trans (Nat.le_sqrt.mp le_rfl)
  have htBig : 100 * t < p - 1 := by omega
  have h37 : 37 ≤ p := by omega
  by_cases hbad : scaledProduct p t = -1
  · have hscaled : scaledProduct p (4 * t) = (64 : ZMod p) * scaledProduct p t := by
      unfold scaledProduct
      push_cast
      ring
    have hgood : scaledProduct p (4 * t) ≠ -1 := by
      intro h
      rw [hscaled, hbad] at h
      have hzero : ((63 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -h
      have hd := (ZMod.natCast_eq_zero_iff 63 p).mp hzero
      have := Nat.le_of_dvd (by decide : 0 < 63) hd
      omega
    have hpowScaled : ((4 * t : ℕ) : ZMod p) ^ q = -1 :=
      scaledPower hpq 2 t (by decide) (by omega) hpow
    exact witness_at_scale hpq hq h37 (by omega) (by omega) hpowScaled hgood
  · exact witness_at_scale hpq hq h37 ht0 (by omega) hpow hbad

end A260947


namespace A260947

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def passesTrialDivisors (n : ℕ) : Bool :=
  trialDivisors.all fun d => decide (d = n ∨ ¬ d ∣ n)

private theorem passesTrialDivisors_of_prime {n : ℕ} (hn : n.Prime) :
    passesTrialDivisors n = true := by
  have htrial : ∀ d ∈ trialDivisors, 2 ≤ d := by decide +kernel
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_cases hdvd : d ∣ n
  · exact Or.inl ((Nat.dvd_prime_two_le hn (htrial d hd)).mp hdvd)
  · exact Or.inr hdvd

/-- Bounded repeated squaring keeps all intermediate values reduced modulo `p`. -/
private def residuePow (p x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel + 1, e =>
      let half := residuePow p x fuel (e / 2)
      let square := (half * half) % p
      if e % 2 = 0 then square else (square * (x % p)) % p

private theorem residuePow_spec (p x fuel e : ℕ) (he : e < 2 ^ fuel) :
    residuePow p x fuel e = x ^ e % p := by
  induction fuel generalizing e with
  | zero =>
      simp only [pow_zero] at he
      have : e = 0 := by omega
      subst e
      simp [residuePow]
  | succ fuel ih =>
      have hh : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      simp only [residuePow, ih _ hh]
      by_cases h : e % 2 = 0
      · simp only [h, if_true]
        rw [← Nat.mul_mod (x ^ (e / 2)) (x ^ (e / 2)) p]
        conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]
      · simp only [h, if_false]
        rw [← Nat.mul_mod (x ^ (e / 2)) (x ^ (e / 2)) p,
          ← Nat.mul_mod (x ^ (e / 2) * x ^ (e / 2)) x p]
        conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]

private def checkedPair (q : ℕ) (ab : ℕ × ℕ) : Bool :=
  let (a, b) := ab
  let p := 2 * q + 1
  decide (0 < a ∧ a < b ∧ a + b < p) &&
    [a, b, a + b, a * b * (a + b)].all fun x =>
      decide (x % p < 2 * q ∧ residuePow p x 13 q = 2 * q)

private def witnessPairs : List (ℕ × ℕ) :=
  [(5, 15), (13, 39), (17, 51), (19, 57), (23, 69), (7, 14)]

private def checkedAt (q : ℕ) : Bool :=
  if decide (18 ≤ q) && passesTrialDivisors q && passesTrialDivisors (2 * q + 1) then
    witnessPairs.any (checkedPair q)
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem checkedBlock : ∀ (i : Fin 32) (j : Fin 256),
    checkedAt (256 * i.val + j.val) = true := by
  intro i
  fin_cases i <;> decide +kernel

private theorem checkedAt_eq_true (q : ℕ) (hq : q < 8192) : checkedAt q = true := by
  have h := checkedBlock ⟨q / 256, by omega⟩ ⟨q % 256, Nat.mod_lt _ (by decide)⟩
  change checkedAt (256 * (q / 256) + q % 256) = true at h
  simpa only [Nat.div_add_mod] using h

/-- The bounded complementary range of the safe-prime argument. -/
theorem safe_small {p q : ℕ} [Fact p.Prime] (hpq : p = 2 * q + 1)
    (h37 : 37 ≤ p) (hpBound : p < 16384) (hq : q.Prime) : NaturalWitness p := by
  subst p
  have hqBound : q < 8192 := by omega
  have hqLower : 18 ≤ q := by omega
  have hmain := checkedAt_eq_true q hqBound
  have hpass : witnessPairs.any (checkedPair q) = true := by
    simpa [checkedAt, hqLower, passesTrialDivisors_of_prime hq,
      passesTrialDivisors_of_prime (Fact.out : (2 * q + 1).Prime)] using hmain
  obtain ⟨⟨a, b⟩, _, hab⟩ := List.any_eq_true.mp hpass
  change (decide (0 < a ∧ a < b ∧ a + b < 2 * q + 1) &&
    [a, b, a + b, a * b * (a + b)].all (fun x =>
      decide (x % (2 * q + 1) < 2 * q ∧ residuePow (2 * q + 1) x 13 q = 2 * q))) = true at hab
  rw [Bool.and_eq_true] at hab
  obtain ⟨ha, hb, hs⟩ := of_decide_eq_true hab.1
  have hneg : (((2 * q : ℕ) : ZMod (2 * q + 1))) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (2 * q + 1)
  have hprim (x : ℕ) (hx : x ∈ [a, b, a + b, a * b * (a + b)]) :
      IsPrimitiveRoot (x : ZMod (2 * q + 1)) (2 * q + 1 - 1) := by
    obtain ⟨hlt, hpower⟩ := of_decide_eq_true (List.all_eq_true.mp hab.2 x hx)
    rw [residuePow_spec (2 * q + 1) x 13 q hqBound] at hpower
    have hpow : (x : ZMod (2 * q + 1)) ^ q = -1 := calc
      (x : ZMod (2 * q + 1)) ^ q = ((x ^ q % (2 * q + 1) : ℕ) : ZMod (2 * q + 1)) := by
        rw [ZMod.natCast_mod, Nat.cast_pow]
      _ = ((2 * q : ℕ) : ZMod (2 * q + 1)) := by rw [hpower]
      _ = -1 := hneg
    have hne : (x : ZMod (2 * q + 1)) ≠ -1 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_neg_one] at hv
      exact (Nat.ne_of_lt hlt) hv
    exact primitive_of_half_power rfl hq (by omega) hpow hne
  exact ⟨a, b, ha, hb, hs, hprim a (by simp), hprim b (by simp),
    hprim (a + b) (by simp), hprim (a * b * (a + b)) (by simp)⟩

end A260947

namespace OMA.R_oeis_a260947_R1_H2_R1

/-- Remaining primes whose group order has the factor five. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 4 = 3 → ¬ 3 ∣ p - 1 →
    ¬ ((p - 1) / 2).Prime → 5 ∣ p - 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b < p ∧
      IsPrimitiveRoot (a : ZMod p) (p - 1) ∧
      IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

/-- Remaining primes whose group order has no factor three or five. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p → p % 4 = 3 → ¬ 3 ∣ p - 1 →
    ¬ ((p - 1) / 2).Prime → ¬ 5 ∣ p - 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b < p ∧
      IsPrimitiveRoot (a : ZMod p) (p - 1) ∧
      IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260947_R1.H2 := by
  intro hFive hOther p hp hp37 hp4 hp3
  let _ : Fact p.Prime := ⟨hp⟩
  apply A260947.field_of_natural
  by_cases hsafe : ((p - 1) / 2).Prime
  · have hpq : p = 2 * ((p - 1) / 2) + 1 := by omega
    by_cases hsmall : p < 16384
    · exact A260947.safe_small hpq hp37 hsmall hsafe
    · exact A260947.safe_large hpq hsafe (le_of_not_gt hsmall)
  · by_cases h5 : 5 ∣ p - 1
    · exact hFive p hp hp37 hp4 hp3 hsafe h5
    · exact hOther p hp hp37 hp4 hp3 hsafe h5

end OMA.R_oeis_a260947_R1_H2_R1
