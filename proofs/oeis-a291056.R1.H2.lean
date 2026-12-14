import OMAReductions.R_oeis_a291056_R1
import Mathlib

/-!
# Prescribed fiber sizes of A076734

Write `Ω(m)` for the number of prime factors of `m`, counted with multiplicity.
Between consecutive squarefree integers of a given `Ω`, the value of A077618
at the right endpoint counts the integers of that same `Ω` in the half-open interval.

Chinese remaindering gives a progression of base points `x` for which positions
other than the prime offsets `x + p` have too many prime factors in every relevant
dilation. Averaging over the progression gives a base point where all the prime
offsets are squarefree and many have the same `Ω`. Multiplying by the product of the
interior prime offsets then makes exactly those interior candidates nonsquarefree.
-/

namespace OMA.P_oeis_a291056_R1_H2

open OMA.S_oeis_a291056
open Finset
open scoped ArithmeticFunction.Omega

/-- For any `m` and `r`, there exists a squarefree `s ≥ m` with `Ω(s) = r`
(for `r = 0` when `m ≤ 1`, and for all `m` when `r ≥ 1`). -/
private lemma exists_squarefree_ge_of_pos_omega (m : ℕ) :
    ∀ r : ℕ, 1 ≤ r → ∃ s : ℕ, m ≤ s ∧ Squarefree s ∧ (Nat.primeFactorsList s).length = r := by
  intro r hr
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
      refine ⟨p, hmp, hp.squarefree, ?_⟩
      simp [Nat.primeFactorsList_prime hp]
    · obtain ⟨s, hms, hsq, hlen⟩ := ih m (Nat.pos_of_ne_zero hr0)
      obtain ⟨p, hsp, hp⟩ := Nat.exists_infinite_primes (max s m + 1)
      have hlt : s < p := by omega
      have hndvd : ¬ p ∣ s := by
        intro hdvd
        have hspos : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hsq)
        exact absurd (Nat.le_of_dvd hspos hdvd) (not_le_of_gt hlt)
      have hcop : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hndvd
      refine ⟨p * s, ?_, ?_, ?_⟩
      · have hspos : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hsq)
        have : m ≤ p := by omega
        exact le_trans this (Nat.le_mul_of_pos_right p hspos)
      · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩
      · have hs0 : s ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hs0
        rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
          List.length_singleton, hlen]
        omega

/-- For any `m ≥ 1`, the defining set of `A076734 m` is nonempty. -/
private lemma A076734_set_nonempty {m : ℕ} (hm : 0 < m) :
    {s : ℕ | m ≤ s ∧ Squarefree s ∧
      (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}.Nonempty := by
  rcases eq_or_ne (Nat.primeFactorsList m).length 0 with h0 | hne
  · have hm1 : m = 1 := by
      rcases eq_or_ne m 1 with rfl | h1
      · rfl
      · exfalso
        have hnil : Nat.primeFactorsList m = [] := List.eq_nil_of_length_eq_zero h0
        have := Nat.prod_primeFactorsList (Nat.ne_of_gt hm)
        rw [hnil, List.prod_nil] at this
        exact h1 this.symm
    subst hm1
    exact ⟨1, le_rfl, squarefree_one, rfl⟩
  · exact exists_squarefree_ge_of_pos_omega m _ (Nat.pos_of_ne_zero hne)

/-- `A076734 m` belongs to its defining set for `m ≥ 1`. -/
private lemma A076734_mem {m : ℕ} (hm : 0 < m) :
    m ≤ A076734 m ∧ Squarefree (A076734 m) ∧
      (Nat.primeFactorsList (A076734 m)).length = (Nat.primeFactorsList m).length :=
  Nat.sInf_mem (A076734_set_nonempty hm)

/-- `A076734 m` is the least element of its defining set. -/
private lemma A076734_le {m s : ℕ} (hms : m ≤ s) (hsq : Squarefree s)
    (hlen : (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length) :
    A076734 m ≤ s :=
  Nat.sInf_le ⟨hms, hsq, hlen⟩

/-- Characterization of `A076734 m = k` for `m ≥ 1`. -/
private lemma A076734_eq_iff {m k : ℕ} (hm : 0 < m) :
    A076734 m = k ↔
      m ≤ k ∧ Squarefree k ∧
      (Nat.primeFactorsList m).length = (Nat.primeFactorsList k).length ∧
      ∀ s, m ≤ s → s < k → Squarefree s →
        (Nat.primeFactorsList s).length ≠ (Nat.primeFactorsList k).length := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := A076734_mem hm
    refine ⟨h1, h2, h3.symm, ?_⟩
    intro s hms hsk hsq hs_len
    have hle : A076734 m ≤ s := A076734_le hms hsq (hs_len.trans h3)
    omega
  · rintro ⟨hmk, hsq, hlen, hmin⟩
    apply le_antisymm
    · exact A076734_le hmk hsq hlen.symm
    · by_contra hlt
      push Not at hlt
      obtain ⟨h1, h2, h3⟩ := A076734_mem hm
      exact hmin (A076734 m) h1 hlt h2 (h3.trans hlen)

/-- If `k' < k` are consecutive squarefree integers with `Ω(k') = Ω(k) = r`,
then the fiber `{m > 0 | A076734 m = k}` is precisely the set of integers in
`(k', k]` with `Ω(m) = r`. -/
private lemma fiber_eq_Ioc {r k' k : ℕ} (hkk : k' < k)
    (hsq' : Squarefree k') (hlen' : (Nat.primeFactorsList k').length = r)
    (hsq : Squarefree k) (hlen : (Nat.primeFactorsList k).length = r)
    (hgap : ∀ s, k' < s → s < k → Squarefree s → (Nat.primeFactorsList s).length ≠ r) :
    {m : ℕ | 0 < m ∧ A076734 m = k} =
      ↑((Finset.Ioc k' k).filter (fun m => (Nat.primeFactorsList m).length = r)) := by
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hm, hA⟩
    rw [A076734_eq_iff hm] at hA
    obtain ⟨hmk, _, hmlen, hmin⟩ := hA
    refine ⟨⟨?_, hmk⟩, hmlen.trans hlen⟩
    by_contra hle
    push Not at hle
    exact hmin k' hle hkk hsq' (hlen'.trans hlen.symm)
  · rintro ⟨⟨hk'm, hmk⟩, hmlen⟩
    have hm : 0 < m := by omega
    refine ⟨hm, (A076734_eq_iff hm).mpr ⟨hmk, hsq, hmlen.trans hlen.symm, ?_⟩⟩
    intro s hms hsk hsqs hs_len
    exact hgap s (lt_of_lt_of_le hk'm hms) hsk hsqs (hs_len.trans hlen)

/-- Exact formula for `A077618 k` when `k' < k` are consecutive squarefree
`r`-almost-primes. -/
private lemma A077618_eq_card_Ioc {r k' k : ℕ} (hkk : k' < k)
    (hsq' : Squarefree k') (hlen' : (Nat.primeFactorsList k').length = r)
    (hsq : Squarefree k) (hlen : (Nat.primeFactorsList k).length = r)
    (hgap : ∀ s, k' < s → s < k → Squarefree s → (Nat.primeFactorsList s).length ≠ r) :
    A077618 k = ((Finset.Ioc k' k).filter (fun m => (Nat.primeFactorsList m).length = r)).card := by
  unfold A077618
  rw [fiber_eq_Ioc hkk hsq' hlen' hsq hlen hgap, Set.ncard_coe_finset]

/-- A logarithmic bound for the weighted prime reciprocal sum, by Legendre's formula.
The factorial identities follow the Mertens argument in
`proofs/Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound.R1.H1.lean`. -/
private lemma sum_log_div_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) ≤ 2 * Real.log N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfact :
      Real.log (N.factorial : ℝ) =
        ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
    · intro p _
      simp
  have hupper : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    exact_mod_cast Nat.factorial_le_pow N
  have hmain : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤
      2 * Real.log (N.factorial : ℝ) := by
    rw [hfact, mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    have hdiv : N / p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (Nat.lt_add_one (Nat.log p N))]
      have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
        have := Nat.log_pos hprime.one_lt hpn
        exact mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
    have hdpos : 1 ≤ N / p := Nat.div_pos hpn hprime.pos
    have hfloor : N < (N / p) * p + p := Nat.lt_div_mul_add (a := N) hprime.pos
    have htwo : N ≤ 2 * N.factorial.factorization p * p := by
      calc
        N ≤ (N / p) * p + p := hfloor.le
        _ ≤ ((N / p) + (N / p)) * p := by
          rw [add_mul]
          exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right p hdpos) _
        _ ≤ _ := Nat.mul_le_mul_right p (by omega)
    have hpr : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have ht : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ hpr).mpr
      exact_mod_cast htwo
    calc
      (N : ℝ) * (Real.log p / p) = (N : ℝ) / p * Real.log p := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log p :=
        mul_le_mul_of_nonneg_right ht hl
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hNr
  linarith

private def tower (d : ℕ) : ℕ := 2 ^ (2 ^ d)

private lemma tower_ge_two (d : ℕ) : 2 ≤ tower d := by
  unfold tower
  exact le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by positivity)

private lemma log_tower (d : ℕ) : Real.log (tower d) = (2 : ℝ) ^ d * Real.log 2 := by
  simp [tower, Real.log_pow]

private lemma reciprocal_bound (d : ℕ) :
    ∑ p ∈ Nat.primesLE (tower d), (1 : ℝ) / p ≤ 4 * (d : ℝ) + 1 := by
  induction d with
  | zero =>
    have h : Nat.primesLE (tower 0) = {2} := by decide
    rw [h]
    norm_num
  | succ d ih =>
    let A := Nat.primesLE (tower d)
    let B := Nat.primesLE (tower (d + 1))
    have hAB : A ⊆ B := by
      apply Nat.primesLE_mono
      unfold tower
      gcongr <;> omega
    have htail : ∑ p ∈ B \ A, (1 : ℝ) / p ≤ 4 := by
      have hl : 0 < Real.log (tower d) := Real.log_pos (by exact_mod_cast tower_ge_two d)
      apply le_of_mul_le_mul_left _ hl
      calc
        Real.log (tower d) * (∑ p ∈ B \ A, (1 : ℝ) / p)
            ≤ ∑ p ∈ B \ A, Real.log p / (p : ℝ) := by
          rw [mul_sum]
          apply sum_le_sum
          intro p hp
          have hpB := (mem_sdiff.mp hp).1
          have hA : tower d < p := by
            by_contra! h
            exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primesLE.mp hpB).2⟩)
          rw [mul_one_div]
          have ht : (0 : ℝ) < tower d := by exact_mod_cast (show 0 < tower d by have := tower_ge_two d; omega)
          refine div_le_div_of_nonneg_right (Real.log_le_log ht ?_) (by positivity)
          exact_mod_cast hA.le
        _ ≤ ∑ p ∈ B, Real.log p / (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg sdiff_subset
          intro p hp _
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
            (by positivity)
        _ ≤ 2 * Real.log (tower (d + 1)) := sum_log_div_le _ (by have := tower_ge_two (d + 1); omega)
        _ = 4 * Real.log (tower d) := by rw [log_tower, log_tower, pow_succ]; ring
        _ = Real.log (tower d) * 4 := by ring
    change ∑ p ∈ B, (1 : ℝ) / p ≤ _
    rw [← sum_sdiff hAB]
    push_cast
    linarith

/-- The number of primes below `2^b` exceeds any fixed linear function of `b`. -/
private lemma many_primes (L : ℕ) : ∃ b : ℕ, 4 ≤ b ∧
    L * (b + 1) < (Nat.primesLE (2 ^ b)).card := by
  open Filter in
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
  open Filter in
  have hev : ∀ᶠ b : ℕ in atTop, (4 * (L : ℝ) + 4) * (b : ℝ) ^ 2 ≤ (2 : ℝ) ^ b := by
    have he := ht.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * (L : ℝ) + 4) by positivity))
    filter_upwards [he] with b hb
    have h₁ : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h₂ : (0 : ℝ) < 4 * (L : ℝ) + 4 := by positivity
    nlinarith [(div_le_div_iff₀ h₁ h₂).mp hb]
  obtain ⟨b, hb, hpow⟩ := ((Filter.eventually_ge_atTop (4 : ℕ)).and hev).exists
  refine ⟨b, hb, ?_⟩
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < (b : ℝ) * Real.log 2 := by positivity
  have h := Chebyshev.pi_ge (2 ^ b)
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  push_cast at h
  rw [Real.log_pow] at h
  have hlog : Real.log ((2 : ℝ) ^ b + 1) ≤ ((b : ℝ) + 1) * Real.log 2 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (b + 1)) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        linarith
      _ = _ := by rw [Real.log_pow, Nat.cast_succ]
  have hlarge : (L : ℝ) * (b + 1) * b + (b + 1) < (2 : ℝ) ^ b := by
    have h₁ : (L : ℝ) * (b + 1) * b ≤ 2 * (L : ℝ) * (b : ℝ) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (show (b : ℝ) + 1 ≤ 2 * b by linarith)
        (show 0 ≤ (L : ℝ) * b by positivity)
      linarith
    have h₂ : (b : ℝ) + 1 < 4 * (b : ℝ) ^ 2 := by nlinarith
    have h₃ : 0 ≤ (L : ℝ) * (b : ℝ) ^ 2 := by positivity
    linarith
  have hle := (div_le_iff₀ hlogb).mp h
  have hlt : (L : ℝ) * (b + 1) < ((Nat.primesLE (2 ^ b)).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hlogb.le
    calc
      _ = ((L : ℝ) * (b + 1) * b) * Real.log 2 := by ring
      _ < (2 : ℝ) ^ b * Real.log 2 - ((b : ℝ) + 1) * Real.log 2 := by
        linarith [mul_lt_mul_of_pos_right hlarge hlog2]
      _ ≤ _ := by linarith
  exact_mod_cast hlt

private lemma omega_dvd_le {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    Ω a ≤ Ω b := by
  obtain ⟨c, rfl⟩ := hab
  rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact Nat.le_add_right _ _

private lemma eq_of_dvd_add_of_lt {p a b c : ℕ} (hb : b < p) (hc : c < p)
    (hab : p ∣ a + b) (hac : p ∣ a + c) : b = c := by
  have h := (hab.modEq_zero_nat.trans hac.zero_modEq_nat).add_left_cancel' a
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h

private lemma exists_dvd_mul_add {m c h : ℕ} (hm : m ≠ 0) (hcop : c.Coprime m) :
    ∃ a : ℕ, m ∣ c * a + h := by
  let : NeZero m := ⟨hm⟩
  let u := ZMod.unitOfCoprime c hcop
  let v : ZMod m := (↑u⁻¹ : ZMod m) * -(h : ZMod m)
  refine ⟨v.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime c hcop]
  dsimp only [v]
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, neg_add_cancel]

/-- A progression which excludes all unmarked positions in each of the dilated intervals. -/
private lemma progression (P n : ℕ) (hP : 16 ≤ P) (hn : 0 < n) :
    ∃ D x₀ : ℕ, x₀ < D ∧ D ≤ 2 ^ ((P ^ (2 * n + 2)) ^ 6) ∧
      (∀ z p, p ∈ Nat.primesLE P → p ∣ x₀ + D * z) ∧
      (∀ z p, p ∈ Nat.primesLE P → ∀ q, q.Prime → q ∣ D →
        q ∣ x₀ + D * z + p → q = p) ∧
      (∀ z p, p ∈ Nat.primesLE P → ∀ q ≤ 8 * P, q.Prime →
        ¬q ^ 2 ∣ x₀ + D * z + p) ∧
      (∀ z c h, 0 < c → c ≤ P ^ n → 0 < h → h ≤ P ^ (n + 1) →
        (¬∃ p ∈ Nat.primesLE P, h = c * p) → P ≤ Ω (c * (x₀ + D * z) + h)) := by
  classical
  let H := P ^ (2 * n + 2)
  let F := H.factorial
  let Q := F ^ 2
  let U := (Icc 1 (P ^ n) ×ˢ Icc 1 (P ^ (n + 1))).filter
    (fun u : ℕ × ℕ => ¬∃ p ∈ Nat.primesLE P, u.2 = u.1 * p)
  have hPH : P ≤ H := le_self_pow₀ (by omega) (by omega)
  have hH8 : 8 * P ≤ H := by
    have hh : P ^ 2 ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hHH : P ^ (n + 1) ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hHn : P ^ n ≤ H := (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans hHH
  have hF : 0 < F := Nat.factorial_pos H
  have hU : U.card ≤ H := by
    calc
      U.card ≤ (Icc 1 (P ^ n) ×ˢ Icc 1 (P ^ (n + 1))).card := card_filter_le _ _
      _ = P ^ (2 * n + 1) := by
        rw [card_product, Nat.card_Icc, Nat.card_Icc]
        simp only [Nat.add_sub_cancel]
        rw [← pow_add]
        congr 1
        omega
      _ ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  let i (u : ℕ × ℕ) := if hu : u ∈ U then (U.equivFin ⟨u, hu⟩).val + 1 else 0
  let q (u : ℕ × ℕ) := F * i u + 1
  let M (u : ℕ × ℕ) := q u ^ P
  have hi {u} (hu : u ∈ U) : 0 < i u ∧ i u ≤ H := by
    have hi' := (U.equivFin ⟨u, hu⟩).isLt
    simp only [i, dif_pos hu]
    omega
  have hi_inj : Set.InjOn i (↑U : Set (ℕ × ℕ)) := by
    intro u hu v hv he
    change u ∈ U at hu
    change v ∈ U at hv
    simp only [i, dif_pos hu, dif_pos hv, Nat.add_right_cancel_iff] at he
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext he))
  have hq_one {u} (hu : u ∈ U) : 1 < q u :=
    Nat.lt_add_of_pos_left (Nat.mul_pos hF (hi hu).1)
  have hqF (u) : (q u).Coprime F := by
    simp [q, mul_comm F]
  have hq_large {u p} (hp : p.Prime) (hd : p ∣ q u) : H < p := by
    by_contra! h
    have hpf := hp.dvd_factorial.mpr h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpf _)).mpr hd)
  have hqpair {u v} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) : (q u).Coprime (q v) := by
    apply Nat.coprime_of_dvd'
    intro p hp hpu hpv
    have hpl := hq_large hp hpu
    have hnF : ¬p ∣ F := fun hf => (not_le_of_gt hpl) (hp.dvd_factorial.mp hf)
    have hmod : i u ≡ i v [MOD p] := by
      have h := (hpu.modEq_zero_nat.trans hpv.zero_modEq_nat).add_right_cancel' 1
      exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hnF) h
    have he : i u = i v := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt ((hi hu).2.trans_lt hpl),
        Nat.mod_eq_of_lt ((hi hv).2.trans_lt hpl)] using hmod
    exact False.elim (hne (hi_inj hu hv he))
  have hM0 : ∀ u ∈ U, M u ≠ 0 := fun u _ => pow_ne_zero _ (by dsimp [q]; omega)
  have hpair : (↑U : Set (ℕ × ℕ)).Pairwise (Function.onFun Nat.Coprime M) := by
    intro u hu v hv huv
    exact ((hqpair hu hv huv).pow_left _).pow_right _
  have hcop {u} (hu : u ∈ U) : u.1.Coprime (M u) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_of_dvd
    intro p hp hpdiv hqu
    have hm := mem_Icc.mp (mem_product.mp (mem_filter.mp hu).1).1
    exact (not_le_of_gt (hq_large hp hqu)) ((Nat.le_of_dvd (by omega) hpdiv).trans
      (hm.2.trans hHn))
  have hres : ∀ u ∈ U, ∃ a, M u ∣ u.1 * a + u.2 :=
    fun u hu => exists_dvd_mul_add (hM0 u hu) (hcop hu)
  let a (u : ℕ × ℕ) := if hu : u ∈ U then Classical.choose (hres u hu) else 0
  have ha (u) (hu : u ∈ U) : M u ∣ u.1 * a u + u.2 := by
    simpa only [a, dif_pos hu] using Classical.choose_spec (hres u hu)
  let T := ∏ u ∈ U, M u
  have hT : T ≠ 0 := prod_ne_zero_iff.mpr hM0
  have hQ : Q ≠ 0 := pow_ne_zero _ hF.ne'
  have hQT : Q.Coprime T := by
    apply Nat.coprime_prod_right_iff.mpr
    intro u _
    exact (((hqF u).symm.pow_left 2).pow_right P)
  let t₀ := Nat.chineseRemainderOfFinset a M U hM0 hpair
  let x₀ := Nat.chineseRemainder hQT 0 t₀
  let D := Q * T
  have hbase : (x₀ : ℕ) < D := Nat.chineseRemainder_lt_mul hQT 0 t₀ hQ hT
  have hdivQ (z : ℕ) : Q ∣ (x₀ : ℕ) + D * z :=
    dvd_add (Nat.modEq_zero_iff_dvd.mp x₀.property.1)
      (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
  have hdiv (z : ℕ) (u : ℕ × ℕ) (hu : u ∈ U) :
      M u ∣ u.1 * ((x₀ : ℕ) + D * z) + u.2 := by
    have hMT : M u ∣ T := dvd_prod_of_mem M hu
    have hmD : M u ∣ D := dvd_mul_of_dvd_right hMT _
    have hx : ((x₀ : ℕ) + D * z) ≡ a u [MOD M u] := by
      simpa only [Nat.add_zero] using
        (((x₀.property.2.of_dvd hMT).trans (t₀.property u hu)).add
          ((dvd_mul_of_dvd_left hmD z).modEq_zero_nat))
    exact Nat.modEq_zero_iff_dvd.mp
      (((hx.mul_left u.1).add_right u.2).trans (ha u hu).modEq_zero_nat)
  have hD : D ≤ 2 ^ (H ^ 6) := by
    have hH : 3 ≤ H := by omega
    have hFbound : F ≤ 2 ^ (H ^ 2) := calc
      F ≤ H ^ H := Nat.factorial_le_pow _
      _ ≤ (2 ^ H) ^ H := Nat.pow_le_pow_left (show H < 2 ^ H from Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul, pow_two]
    have hqbound (u) (hu : u ∈ U) : q u ≤ 2 ^ (H ^ 3) := calc
      q u ≤ F * (H + 1) := by
        have hmul := Nat.mul_le_mul_left F (hi hu).2
        dsimp [q]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 ^ (H ^ 2) * 2 ^ (H + 1) :=
        Nat.mul_le_mul hFbound (show H + 1 < 2 ^ (H + 1) from Nat.lt_two_pow_self).le
      _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
    have hQbound : Q ≤ 2 ^ (H ^ 3) := calc
      Q ≤ (2 ^ (H ^ 2)) ^ 2 := Nat.pow_le_pow_left hFbound _
      _ ≤ _ := by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); nlinarith
    have hTbound : T ≤ 2 ^ (H ^ 5) := calc
      T ≤ ((2 ^ (H ^ 3)) ^ P) ^ U.card :=
        prod_le_pow_card _ _ _ fun u hu => Nat.pow_le_pow_left (hqbound u hu) _
      _ ≤ ((2 ^ (H ^ 3)) ^ H) ^ H := by
        exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by positivity) hPH) _).trans
          (Nat.pow_le_pow_right (by positivity) hU)
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc
      D ≤ 2 ^ (H ^ 3) * 2 ^ (H ^ 5) := Nat.mul_le_mul hQbound hTbound
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have h35 : H ^ 3 ≤ H ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          H ^ 3 + H ^ 5 ≤ 2 * H ^ 5 := by omega
          _ ≤ H * H ^ 5 := Nat.mul_le_mul_right _ (by omega)
          _ = H ^ 6 := by ring
  refine ⟨D, x₀, hbase, hD, ?_, ?_, ?_, ?_⟩
  · intro z p hp
    have hpf := (Nat.mem_primesLE.mp hp).2.dvd_factorial.mpr
      ((Nat.mem_primesLE.mp hp).1.trans hPH)
    exact (hpf.trans (by dsimp [Q]; rw [pow_two]; exact Nat.dvd_mul_right _ _)).trans (hdivQ z)
  · intro z p hp l hl hlD hlx
    have hpP := (Nat.mem_primesLE.mp hp).1
    rcases hl.dvd_mul.mp hlD with hlQ | hlT
    · have hlf := hl.dvd_of_dvd_pow hlQ
      have hlX : l ∣ (x₀ : ℕ) + D * z :=
        (hlf.trans (by dsimp [Q]; rw [pow_two]; exact Nat.dvd_mul_right _ _)).trans (hdivQ z)
      exact ((Nat.mem_primesLE.mp hp).2.dvd_iff_eq hl.ne_one).mp
        ((Nat.dvd_add_iff_right hlX).mpr hlx) |>.symm
    · obtain ⟨u, hu, hlu⟩ := (hl.prime.dvd_finsetProd_iff _).mp hlT
      have hlq := hl.dvd_of_dvd_pow hlu
      have hlarge := hq_large hl hlq
      have hUu := mem_filter.mp hu
      have hb := mem_product.mp hUu.1
      have hm : u.1 * p ≤ P ^ (n + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul (mem_Icc.mp hb.1).2 hpP
      have ha' : l ∣ u.1 * ((x₀ : ℕ) + D * z) + u.2 := hlu.trans (hdiv z u hu)
      have hb' : l ∣ u.1 * ((x₀ : ℕ) + D * z) + u.1 * p := by
        rw [← mul_add]
        exact dvd_mul_of_dvd_right hlx _
      exact False.elim (hUu.2 ⟨p, hp, eq_of_dvd_add_of_lt
        (((mem_Icc.mp hb.2).2.trans hHH).trans_lt hlarge) ((hm.trans hHH).trans_lt hlarge) ha' hb'⟩)
  · intro z p hp l hlP hl hld
    have hlf := hl.dvd_factorial.mpr (hlP.trans hH8)
    have hlX : l ^ 2 ∣ (x₀ : ℕ) + D * z := (pow_dvd_pow_of_dvd hlf 2).trans (hdivQ z)
    exact Nat.squarefree_iff_prime_squarefree.mp (Nat.mem_primesLE.mp hp).2.squarefree
      l hl (by simpa only [pow_two] using (Nat.dvd_add_iff_right hlX).mpr hld)
  · intro z c h hc hcn hh hhn hgap
    let u : ℕ × ℕ := (c, h)
    have hu : u ∈ U := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hc, hcn⟩, mem_Icc.mpr ⟨hh, hhn⟩⟩, hgap⟩
    have hd := omega_dvd_le (show c * ((x₀ : ℕ) + D * z) + h ≠ 0 by omega) (hdiv z u hu)
    have hqpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hq_one hu)
    have hPq : P ≤ P * Ω (q u) := Nat.le_mul_of_pos_right _ hqpos
    exact le_trans (by simpa only [M, ArithmeticFunction.cardFactors_pow] using hPq) hd

private lemma primes_card_le (N : ℕ) : (Nat.primesLE N).card ≤ N := by
  have h : (Icc 1 N).card = N := by simp [Nat.card_Icc]
  calc
    (Nat.primesLE N).card ≤ (Icc 1 N).card := card_le_card fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_lt.le, (Nat.mem_primesLE.mp hp).1⟩
    _ = N := h

/-- Count a residue class by injecting it into the possible quotients.
This is the quotient argument in `proofs/Erdos1141.erdos_1141.variants.pollack_1_3.R1.H1.lean`. -/
private lemma affine_dvd_count (N a b m : ℕ) (hm : 0 < m) (hcop : m.Coprime a) :
    (((range N).filter (fun x => m ∣ b + a * x)).card : ℝ) ≤ (N : ℝ) / m + 1 := by
  let s := (range N).filter (fun x => m ∣ b + a * x)
  have hc : s.card ≤ N / m + 1 := by
    rw [← card_range (N / m + 1)]
    apply card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      change x ∈ s at hx
      change x / m ∈ range (N / m + 1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy he
      change x ∈ s at hx
      change y ∈ s at hy
      have hh := ((mem_filter.mp hx).2.modEq_zero_nat.trans
        (mem_filter.mp hy).2.zero_modEq_nat).add_left_cancel' b
      have hxy := Nat.ModEq.cancel_left_of_coprime hcop hh
      change x / m = y / m at he
      calc
        x = m * (x / m) + x % m := (Nat.div_add_mod _ _).symm
        _ = m * (y / m) + y % m := by rw [he, show x % m = y % m from hxy]
        _ = y := Nat.div_add_mod _ _
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m :=
    (le_div_iff₀ (by exact_mod_cast hm)).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
  have hcr : (s.card : ℝ) ≤ ((N / m : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  change (s.card : ℝ) ≤ _
  linarith

private lemma sum_inv_sq_Ioc {L M : ℕ} (hL : 0 < L) (hLM : L ≤ M) :
    ∑ q ∈ Ioc L M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  have H (M : ℕ) (h : L ≤ M) :
      ∑ q ∈ Ioc L M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (L : ℝ) - 1 / (M : ℝ) := by
    induction M, h using Nat.le_induction with
    | base => simp
    | succ M h ih =>
      rw [sum_Ioc_succ_top h]
      have hMr : (0 : ℝ) < M := by exact_mod_cast hL.trans_le h
      push_cast
      have hs : (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) := by
        calc
          _ ≤ (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      linarith
  exact (H M hLM).trans (sub_le_self _ (by positivity))

private lemma omega_eq_card_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Ω m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
  exact (List.toFinset_card_of_nodup hm.nodup_primeFactorsList).symm

private lemma card_large_factors {Y m : ℕ} (hY : 2 ≤ Y) (hm : 0 < m) (hbound : m ≤ Y ^ 6) :
    ((m.primeFactors).filter (Y < ·)).card ≤ 6 := by
  let s := m.primeFactors.filter (Y < ·)
  have hdvd : (∏ p ∈ s, p) ∣ m :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < Y)).mp
  calc
    Y ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod _ _ _
      (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ m := Nat.le_of_dvd hm hdvd
    _ ≤ Y ^ 6 := hbound

set_option maxHeartbeats 1200000 in
/-- Average the prime-factor counts along the progression and remove the shifts
at which some candidate has a repeated prime factor. -/
private lemma equal_count_candidates (P d n D x₀ : ℕ)
    (hP : 16 ≤ P) (hY : 8 * P ≤ tower d) (hD : D ≤ tower d) (hbase : x₀ < D)
    (hsize : 2 * n * (4 * (4 * d + 9) + 1) < (Nat.primesLE P).card)
    (hfactor : ∀ z p, p ∈ Nat.primesLE P → ∀ q, q.Prime → q ∣ D →
      q ∣ x₀ + D * z + p → q = p)
    (hsquares : ∀ z p, p ∈ Nat.primesLE P → ∀ q ≤ 8 * P, q.Prime →
      ¬q ^ 2 ∣ x₀ + D * z + p) :
    ∃ z r : ℕ, r ≤ 4 * (4 * d + 9) ∧
      (∀ p ∈ Nat.primesLE P, Squarefree (x₀ + D * z + p)) ∧
      n < ((Nat.primesLE P).filter (fun p => Ω (x₀ + D * z + p) = r)).card := by
  classical
  let Y := tower d
  let N := Y ^ 4
  let A := range N
  let s := Nat.primesLE P
  let f (z p : ℕ) := x₀ + D * z + p
  let K := 4 * d + 9
  let R := 4 * K
  have hPY : P ≤ Y := by omega
  have h2Y : 2 ≤ Y := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  have hpr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hYleN : Y ≤ N := le_self_pow₀ (by omega) (by decide)
  have hY3 : Y ≤ Y ^ 3 := le_self_pow₀ (by omega) (by decide)
  have hbound {z p} (hz : z ∈ A) (hp : p ∈ s) : f z p ≤ Y ^ 6 := by
    have hz' : z + 1 ≤ N := mem_range.mp hz
    have hxp : x₀ + D * z ≤ Y ^ 5 := by
      calc
        x₀ + D * z ≤ D * (z + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ Y * N := Nat.mul_le_mul hD hz'
        _ = Y ^ 5 := by dsimp [N]; ring
    have hle : p ≤ Y ^ 5 := ((Nat.mem_primesLE.mp hp).1.trans hPY).trans
      (le_self_pow₀ (by omega) (by decide))
    calc
      f z p ≤ 2 * Y ^ 5 := by dsimp [f]; omega
      _ ≤ Y * Y ^ 5 := Nat.mul_le_mul_right _ h2Y
      _ = Y ^ 6 := by ring
  have hpos {z p} (hp : p ∈ s) : 0 < f z p := by
    have := (Nat.mem_primesLE.mp hp).2.pos
    dsimp [f]; omega
  let bad (p : ℕ) := A.filter (fun z => ¬ Squarefree (f z p))
  let good := A.filter (fun z => ∀ p ∈ s, Squarefree (f z p))
  have hbad {p} (hp : p ∈ s) : ((bad p).card : ℝ) ≤ (N : ℝ) / (4 * P) := by
    let B := (Ioc (8 * P) (Y ^ 3)).filter (fun q => q.Prime ∧ ¬q ∣ D)
    let aq (q : ℕ) := A.filter (fun z => q ^ 2 ∣ f z p)
    have hsub : bad p ⊆ B.biUnion aq := by
      intro z hz
      have ⟨hzA, hns⟩ := mem_filter.mp hz
      rw [Nat.squarefree_iff_prime_squarefree] at hns
      push Not at hns
      obtain ⟨q, hq, hdiv⟩ := hns
      rw [← pow_two] at hdiv
      have hqP : 8 * P < q := by
        by_contra! h
        exact hsquares z p hp q h hq hdiv
      have hqD : ¬q ∣ D := by
        intro hqd
        have hqp := hfactor z p hp q hq hqd ((dvd_pow_self _ (by decide)).trans hdiv)
        have := (Nat.mem_primesLE.mp hp).1
        omega
      have hqY : q ≤ Y ^ 3 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        calc
          q ^ 2 ≤ f z p := Nat.le_of_dvd (hpos hp) hdiv
          _ ≤ Y ^ 6 := hbound hzA hp
          _ = (Y ^ 3) ^ 2 := by rw [← pow_mul]
      exact mem_biUnion.mpr
        ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqP, hqY⟩, hq, hqD⟩,
          mem_filter.mpr ⟨hzA, hdiv⟩⟩
    have hcard : (bad p).card ≤ ∑ q ∈ B, (aq q).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hBcard : B.card ≤ Y ^ 3 := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hsum : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (8 * (P : ℝ)) := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      have hh := sum_inv_sq_Ioc (show 0 < 8 * P by omega) (hY.trans hY3)
      push_cast at hh
      exact hh
    have hsum' : ∑ q ∈ B, ((aq q).card : ℝ) ≤
        (N : ℝ) * (∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 2) + (B.card : ℝ) := by
      have hcst : (∑ _ ∈ B, (1 : ℝ)) = B.card := by simp
      rw [mul_sum, ← hcst, ← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      obtain ⟨hqprime, hqD⟩ := (mem_filter.mp hq).2
      have hcop := (hqprime.coprime_iff_not_dvd.mpr hqD).pow_left 2
      have hh := affine_dvd_count N D (x₀ + p) (q ^ 2) (pow_pos hqprime.pos _) hcop
      push_cast at hh
      simpa only [aq, A, f, add_right_comm, mul_one_div] using hh
    have herror : (Y : ℝ) ^ 3 ≤ (N : ℝ) / (8 * (P : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : (8 : ℝ) * P ≤ Y := by exact_mod_cast hY
      have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ (Y : ℝ) ^ 3 by positivity)
      simpa only [N, Nat.cast_pow, pow_succ (↑Y : ℝ) 3] using hmul
    have hBc : (B.card : ℝ) ≤ (Y : ℝ) ^ 3 := by exact_mod_cast hBcard
    have hc : ((bad p).card : ℝ) ≤ ∑ q ∈ B, ((aq q).card : ℝ) := by exact_mod_cast hcard
    calc
      _ ≤ _ := hc.trans hsum'
      _ ≤ (N : ℝ) * (1 / (8 * (P : ℝ))) + (Y : ℝ) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hBc
      _ ≤ (N : ℝ) / (4 * (P : ℝ)) := by
        calc
          _ ≤ (N : ℝ) * (1 / (8 * (P : ℝ))) + (N : ℝ) / (8 * (P : ℝ)) :=
            add_le_add_right herror _
          _ = _ := by ring
  have hgcard : (N : ℝ) / 2 ≤ (good.card : ℝ) := by
    have hbi : A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p)) ⊆ s.biUnion bad := by
      intro z hz
      obtain ⟨hzA, hzbad⟩ := mem_filter.mp hz
      push Not at hzbad
      obtain ⟨p, hp, hn⟩ := hzbad
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hzA, hn⟩⟩
    have hcc : (((A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p))).card : ℕ) : ℝ) ≤
        ∑ p ∈ s, ((bad p).card : ℝ) := by
      exact_mod_cast ((card_le_card hbi).trans card_biUnion_le)
    have hsum : ∑ p ∈ s, ((bad p).card : ℝ) ≤ (N : ℝ) / 4 := by
      calc
        _ ≤ ∑ _ ∈ s, (N : ℝ) / (4 * P) := sum_le_sum fun p hp => hbad hp
        _ = (s.card : ℝ) * ((N : ℝ) / (4 * P)) := by simp
        _ ≤ (P : ℝ) * ((N : ℝ) / (4 * P)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast primes_card_le P) (by positivity)
        _ = _ := by field_simp
    have hall := card_filter_add_card_filter_not (s := A) (fun z => ∀ p ∈ s, Squarefree (f z p))
    have hallr : (good.card : ℝ) +
        (((A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p))).card : ℕ) : ℝ) = N := by
      exact_mod_cast (show good.card + _ = N from hall.trans (card_range _))
    linarith [hcc.trans hsum]
  have hsumP {p} (hp : p ∈ s) :
      ∑ z ∈ A, ((f z p).primeFactors.card : ℝ) ≤ (N : ℝ) * K := by
    let S := (Nat.primesLE Y).erase p
    have hone (z) (hz : z ∈ A) :
        (f z p).primeFactors.card ≤ (S.filter (fun q => q ∣ f z p)).card + 7 := by
      let F := (f z p).primeFactors
      have hc := card_filter_add_card_filter_not (s := F) (fun q => Y < q)
      have hsmall : (F.filter (fun q => ¬ Y < q)).card ≤
          (S.filter (fun q => q ∣ f z p)).card + 1 := by
        refine (card_le_card (t := insert p (S.filter (fun q => q ∣ f z p))) ?_).trans
          (card_insert_le _ _)
        intro q hq
        have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
        by_cases he : q = p
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr
            ⟨mem_erase.mpr ⟨he, Nat.mem_primesLE.mpr ⟨by have := (mem_filter.mp hq).2; omega,
              hprime⟩⟩, hdvd⟩))
      have hlarge := card_large_factors h2Y (hpos (z := z) hp) (hbound hz hp)
      change (F.filter (Y < ·)).card ≤ 6 at hlarge
      change F.card ≤ _
      omega
    have hswap :
        ∑ z ∈ A, ((S.filter (fun q => q ∣ f z p)).card : ℝ) =
          ∑ q ∈ S, ((A.filter (fun z => q ∣ f z p)).card : ℝ) := by
      simp only [← sum_boole]
      rw [sum_comm]
    have hnum {q} (hq : q ∈ S) :
        (((A.filter (fun z => q ∣ f z p)).card : ℕ) : ℝ) ≤ (N : ℝ) / q + 1 := by
      have hprime := (Nat.mem_primesLE.mp (mem_erase.mp hq).2).2
      by_cases hqd : q ∣ D
      · have he : A.filter (fun z => q ∣ f z p) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro z _ hdiv
          exact (mem_erase.mp hq).1 (hfactor z p hp q hprime hqd hdiv)
        rw [he]
        simp only [card_empty, Nat.cast_zero]
        positivity
      · have hh := affine_dvd_count N D (x₀ + p) q hprime.pos
          (hprime.coprime_iff_not_dvd.mpr hqd)
        simpa only [A, f, add_right_comm] using hh
    have hsS : ∑ q ∈ S, (1 : ℝ) / q ≤ 4 * (d : ℝ) + 1 :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
        (reciprocal_bound d)
    have hSc : (S.card : ℝ) ≤ N := by
      exact_mod_cast ((card_le_card (erase_subset p (Nat.primesLE Y))).trans
        ((primes_card_le Y).trans hYleN))
    calc
      _ ≤ ∑ z ∈ A, (((S.filter (fun q => q ∣ f z p)).card : ℕ) : ℝ) + (N : ℝ) * 7 := by
        rw [← card_range N, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        exact_mod_cast (hone z hz)
      _ ≤ (∑ q ∈ S, ((N : ℝ) / q + 1)) + (N : ℝ) * 7 := by
        rw [hswap]
        exact add_le_add_left (sum_le_sum fun q hq => hnum hq) _
      _ = (N : ℝ) * (∑ q ∈ S, (1 : ℝ) / q) + S.card + (N : ℝ) * 7 := by
        rw [sum_add_distrib, mul_sum]
        simp only [mul_one_div, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hsS (show (0 : ℝ) ≤ N by positivity)
        dsimp only [K]
        push_cast
        linarith
  let weight (z : ℕ) : ℝ := ∑ p ∈ s, ((f z p).primeFactors.card : ℝ)
  have hweight : ∑ z ∈ good, weight z ≤ ∑ _ ∈ good, (s.card : ℝ) * (2 * K) := by
    calc
      _ ≤ ∑ z ∈ A, weight z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = ∑ p ∈ s, ∑ z ∈ A, ((f z p).primeFactors.card : ℝ) := sum_comm
      _ ≤ (s.card : ℝ) * ((N : ℝ) * K) := by
        simpa using sum_le_sum (s := s) (fun p hp => hsumP hp)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        have hh := mul_le_mul_of_nonneg_right hgcard
          (show (0 : ℝ) ≤ (s.card : ℝ) * (2 * K) by positivity)
        linarith
  have hng : good.Nonempty := by
    apply card_pos.mp
    have hh : (0 : ℝ) < (good.card : ℝ) :=
      (by positivity : 0 < (N : ℝ) / 2).trans_le hgcard
    exact_mod_cast hh
  obtain ⟨z, hz, hzsum⟩ := exists_le_of_sum_le hng hweight
  have hzsf := (mem_filter.mp hz).2
  have hsumNat : (∑ p ∈ s, (f z p).primeFactors.card) ≤ s.card * (2 * K) := by
    dsimp only [weight] at hzsum
    exact_mod_cast hzsum
  let small := s.filter (fun p => Ω (f z p) ≤ R)
  let large := s.filter (fun p => ¬ Ω (f z p) ≤ R)
  have hsplit : small.card + large.card = s.card := card_filter_add_card_filter_not _
  have hlarge : large.card * R ≤ s.card * (2 * K) := by
    refine le_trans ?_ hsumNat
    calc
      _ = ∑ _ ∈ large, R := by simp
      _ ≤ ∑ p ∈ large, (f z p).primeFactors.card := by
        apply sum_le_sum
        intro p hp
        have ⟨hps, hl⟩ := mem_filter.mp hp
        have he := omega_eq_card_of_squarefree (hzsf p hps)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hK : 0 < 2 * K := by dsimp [K]; omega
  have hlarge' : 2 * large.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_right (c := 2 * K) _ hK
    calc
      (2 * large.card) * (2 * K) = large.card * R := by dsimp [R]; ring
      _ ≤ _ := hlarge
  have hsmall : n * (R + 1) < small.card := by
    change 2 * n * (R + 1) < s.card at hsize
    rw [mul_assoc] at hsize
    omega
  have hclass : small.card = ∑ r ∈ range (R + 1), (small.filter (fun p => Ω (f z p) = r)).card := by
    apply card_eq_sum_card_fiberwise
    intro p hp
    change p ∈ small at hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  have hclasses :
      ∑ _ ∈ range (R + 1), n <
        ∑ r ∈ range (R + 1), (small.filter (fun p => Ω (f z p) = r)).card := by
    rw [← hclass]
    simpa [Nat.mul_comm] using hsmall
  obtain ⟨r, hr, hcard⟩ := exists_lt_of_sum_lt hclasses
  refine ⟨z, r, Nat.le_of_lt_succ (mem_range.mp hr), hzsf, hcard.trans_le ?_⟩
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩

/-- Cut out an interval containing exactly `n` members of a finite ordered set,
with both endpoints in the set. -/
private lemma ordered_interval (s : Finset ℕ) {n : ℕ} (hn : 0 < n) (hs : n < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ (s.filter (fun p => a < p ∧ p ≤ b)).card = n := by
  classical
  let e := s.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨n, hs⟩
  let g (j : Fin n) := e ⟨j.val + 1, by have := j.isLt; omega⟩
  have ha : a ∈ s := s.orderEmbOfFin_mem rfl _
  have hb : b ∈ s := s.orderEmbOfFin_mem rfl _
  have hab : a < b := e.lt_iff_lt.mpr hn
  refine ⟨a, ha, b, hb, hab, ?_⟩
  have hfilter : s.filter (fun p => a < p ∧ p ≤ b) = univ.image g := by
    ext p
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hp, hap, hpb⟩
      have hmem : p ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hp
      obtain ⟨i, rfl⟩ := hmem
      have hi : 0 < i.val := e.lt_iff_lt.mp hap
      have hle : i.val ≤ n := e.le_iff_le.mp hpb
      refine ⟨⟨i.val - 1, by omega⟩, mem_univ _, ?_⟩
      apply congrArg e
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    · rintro ⟨i, _, rfl⟩
      refine ⟨s.orderEmbOfFin_mem rfl _, e.lt_iff_lt.mpr ?_, e.le_iff_le.mpr ?_⟩
      · change 0 < i.val + 1
        omega
      · exact i.isLt
  have hg : Function.Injective g := by
    intro i j hij
    have he := Fin.ext_iff.mp (e.injective hij)
    exact Fin.ext (Nat.add_right_cancel he)
  rw [hfilter, card_image_of_injective _ hg, card_univ, Fintype.card_fin]

end OMA.P_oeis_a291056_R1_H2

open OMA.P_oeis_a291056_R1_H2 Finset in
open scoped ArithmeticFunction.Omega in
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a291056_R1.H2 := by
  intro n htail _
  have hn : 0 < n := by omega
  classical
  let e := 6 * (2 * n + 2)
  let L := 2 * n * (16 * e + 37)
  obtain ⟨b, hb, hmany⟩ := many_primes L
  let P := 2 ^ b
  let d := e * b
  let R := 4 * (4 * d + 9)
  have hP : 16 ≤ P := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
  have hY : 8 * P ≤ tower d := by
    have hbd : b + 3 ≤ d := by
      have he : 2 ≤ e := by dsimp [e]; omega
      have hmul := Nat.mul_le_mul_right b he
      omega
    calc
      8 * P = (2 : ℕ) ^ (b + 3) := by dsimp [P]; rw [pow_add]; ring
      _ ≤ tower d := Nat.pow_le_pow_right (by decide) (hbd.trans Nat.lt_two_pow_self.le)
  have hsize : 2 * n * (R + 1) < (Nat.primesLE P).card := by
    refine lt_of_le_of_lt ?_ hmany
    have hcoef : R + 1 ≤ (16 * e + 37) * (b + 1) := by
      dsimp [R, d]
      nlinarith
    calc
      2 * n * (R + 1) ≤ 2 * n * ((16 * e + 37) * (b + 1)) := Nat.mul_le_mul_left _ hcoef
      _ = L * (b + 1) := by dsimp [L]; ring
  have hRn : R + n < P := by
    have hmul := Nat.mul_le_mul_left R (show 1 ≤ n by omega)
    have hcoef : R + n ≤ 2 * n * (R + 1) := by nlinarith
    exact (hcoef.trans_lt hsize).trans_le (primes_card_le P)
  obtain ⟨D, x₀, hx, hD, hdiv, hfactor, hsquares, hexclude⟩ := progression P n hP hn
  have hDy : D ≤ tower d := by
    convert hD using 1
    dsimp [tower, d, P, e]
    rw [← pow_mul, ← pow_mul]
    congr 2
    ring
  obtain ⟨z, r, hr, hsf, hc⟩ :=
    equal_count_candidates P d n D x₀ hP hY hDy hx hsize hfactor hsquares
  let x := x₀ + D * z
  let s := (Nat.primesLE P).filter (fun p => Ω (x + p) = r)
  obtain ⟨a, ha, b', hb', hab, hcard⟩ := ordered_interval s hn hc
  let I := s.filter (fun p => a < p ∧ p < b')
  let J := s.filter (fun p => a < p ∧ p ≤ b')
  let C := ∏ p ∈ I, p
  let k (p : ℕ) := C * (x + p)
  let r' := Ω C + r
  have hI : I ⊆ J := by
    intro p hp
    obtain ⟨hps, hl, hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hps, hl, hh.le⟩
  have hprime {p} (hp : p ∈ s) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hpP {p} (hp : p ∈ s) : p ≤ P := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
  have hCsf : Squarefree C := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (hprime (mem_filter.mp hp).1) (hprime (mem_filter.mp hq).1)).mpr hpq)
    · intro p hp
      exact (hprime (mem_filter.mp hp).1).squarefree
  have hCpos : 0 < C := Nat.pos_of_ne_zero hCsf.ne_zero
  have hCr : Ω C ≤ n := by
    rw [omega_eq_card_of_squarefree hCsf, Nat.primeFactors_prod
      (fun p hp => hprime (mem_filter.mp hp).1)]
    exact (card_le_card hI).trans hcard.le
  have hCP : C ≤ P ^ n :=
    (prod_le_pow_card _ _ _ (fun p hp => hpP (mem_filter.mp hp).1)).trans
      (Nat.pow_le_pow_right (by omega) ((card_le_card hI).trans hcard.le))
  have hr' : r' < P := by
    change r ≤ R at hr
    dsimp [r']
    omega
  have hkmono : StrictMono k := fun p q hpq =>
    Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hpq x) hCpos
  have hkr {p} (hp : p ∈ s) : Ω (k p) = r' := by
    have hxp : x + p ≠ 0 := by have := (hprime hp).pos; omega
    change Ω (C * (x + p)) = Ω C + r
    rw [ArithmeticFunction.cardFactors_mul hCsf.ne_zero hxp, (mem_filter.mp hp).2]
  have hksf {p} (hp : p ∈ s) : Squarefree (k p) ↔ p ∉ I := by
    constructor
    · intro hsq hpi
      have hdvd : p ∣ x + p := dvd_add (hdiv z p (mem_filter.mp hp).1) dvd_rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hsq p (hprime hp)
        (mul_dvd_mul (dvd_prod_of_mem id hpi) hdvd)
    · intro hpi
      apply (Nat.squarefree_mul ?_).mpr ⟨hCsf, hsf p (mem_filter.mp hp).1⟩
      apply Nat.coprime_prod_left_iff.mpr
      intro q hq
      have hqs := (mem_filter.mp hq).1
      apply (hprime hqs).coprime_iff_not_dvd.mpr
      intro hqdiv
      have hh := (Nat.dvd_add_iff_right (hdiv z q (mem_filter.mp hqs).1)).mpr hqdiv
      have he := (hprime hp).dvd_iff_eq (hprime hqs).ne_one |>.mp hh
      exact hpi (he.symm ▸ hq)
  have hsaf := (hksf ha).mpr (fun hh => (lt_irrefl a) (mem_filter.mp hh).2.1)
  have hsbf := (hksf hb').mpr (fun hh => (lt_irrefl b') (mem_filter.mp hh).2.2)
  have hclassified {m} (hmlo : k a < m) (hmhi : m ≤ k b') (hmr : Ω m = r') :
      ∃ p ∈ J, m = k p := by
    have hml : C * x < m := by
      have hle : C * x ≤ k a := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact hle.trans_lt hmlo
    let h := m - C * x
    have hm : C * x + h = m := Nat.add_sub_of_le hml.le
    have hh : 0 < h := Nat.sub_pos_of_lt hml
    have hbnd : h ≤ P ^ (n + 1) := by
      calc
        h ≤ C * b' := by
          change m ≤ C * (x + b') at hmhi
          rw [Nat.mul_add] at hmhi
          omega
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul hCP (hpP hb')
    have hmatch : ∃ p ∈ Nat.primesLE P, h = C * p := by
      by_contra hnone
      have hbig : P ≤ Ω (C * x + h) := hexclude z C h hCpos hCP hh hbnd hnone
      rw [hm, hmr] at hbig
      omega
    obtain ⟨p, hp, he⟩ := hmatch
    have hmk : m = k p := by
      calc
        m = C * x + h := hm.symm
        _ = k p := by
          change C * x + h = C * (x + p)
          rw [he]
          exact (Nat.mul_add _ _ _).symm
    have hxp : x + p ≠ 0 := by have := (Nat.mem_primesLE.mp hp).2.pos; omega
    have hlen : Ω (x + p) = r := by
      rw [hmk] at hmr
      change Ω (C * (x + p)) = r' at hmr
      rw [ArithmeticFunction.cardFactors_mul hCsf.ne_zero hxp] at hmr
      dsimp [r'] at hmr
      omega
    refine ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hlen⟩, ?_, ?_⟩, hmk⟩
    · exact hkmono.lt_iff_lt.mp (hmk ▸ hmlo)
    · exact hkmono.le_iff_le.mp (hmk ▸ hmhi)
  have hgap (m : ℕ) (hmlo : k a < m) (hmhi : m < k b') (hsm : Squarefree m) :
      Ω m ≠ r' := by
    intro hmr
    obtain ⟨p, hp, rfl⟩ := hclassified hmlo hmhi.le hmr
    exact (hksf (mem_filter.mp hp).1).mp hsm
      (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, hkmono.lt_iff_lt.mp hmhi⟩)
  have hset : ((Ioc (k a) (k b')).filter (fun m => Ω m = r')) = J.image k := by
    ext m
    rw [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hmlo, hmhi⟩, hmr⟩
      obtain ⟨p, hp, he⟩ := hclassified hmlo hmhi hmr
      exact ⟨p, hp, he.symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hps, hlo, hhi⟩ := mem_filter.mp hp
      exact ⟨⟨hkmono hlo, hkmono.monotone hhi⟩, hkr hps⟩
  refine ⟨k b', by have := hkmono hab; omega, ?_⟩
  rw [A077618_eq_card_Ioc (hkmono hab) hsaf (hkr ha) hsbf (hkr hb') hgap]
  change ((Ioc (k a) (k b')).filter (fun m => Ω m = r')).card = n
  rwa [hset, card_image_of_injective _ hkmono.injective]
