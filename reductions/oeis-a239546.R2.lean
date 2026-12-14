import OMAStatements.S_oeis_a239546

-- Credit: @Ethant35
/-!
# From odd perfect to odd deficient-perfect numbers

For a perfect number m choose a prime power p^(e+1) exactly dividing m
with even divisor sum 2k. Write m = p^(e+1) u. The geometric series
gives 2k = 1 + p σ(p^e), so k is coprime to p and k divides u.

Remove just one copy of p. Then t = m/p is deficient-perfect with
deficiency d = t/k. Its reduced abundancy ratio is (2k−1)/k. Either
e = 0 and the numerator is prime, or e > 0 and that numerator shares
a prime with t. This works without assuming the special exponent is one.

The two proposed obstructions concern odd deficient-perfect numbers
with at least nine distinct prime factors. They allow arbitrarily many
such numbers. For context, the classical example 9018009 has deficiency
819 and reduced numerator 22021 = 19^2 * 61, coprime to 9018009.
-/

namespace OMA.R_oeis_a239546_R2

open ArithmeticFunction Finset OMA.S_oeis_a239546
open scoped sigma

/-- Nielsen, Odd perfect numbers, Diophantine equations, and upper bounds,
Math. Comp. 84 (2015), DOI 10.1090/S0025-5718-2015-02941-X. -/
def H1 : Prop :=
  ∀ m : ℕ, m.Perfect → Odd m → 10 ≤ m.primeFactors.card

/-- Compositeness of the reduced numerator for large support. -/
def H2 : Prop :=
  ∀ t d k : ℕ, Odd t → 0 < d → 1 < k → t = d*k →
    σ 1 t + d = 2*t → 9 ≤ t.primeFactors.card → ¬ (2*k-1).Prime

/-- Coprimality of that numerator with the deficient-perfect number itself. -/
def H3 : Prop :=
  ∀ t d k : ℕ, Odd t → 0 < d → 1 < k → t = d*k →
    σ 1 t + d = 2*t → 9 ≤ t.primeFactors.card → t.Coprime (2*k-1)

-- The following three lemmas are the Euclid–Euler argument of Aaron Anderson
-- from the Mathlib Archive, via the reduction of A161323 by @loopstudioapp.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a161323.R1.lean#L30-L32 (via LTS Wiki)
lemma sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a161323.R1.lean#L35-L45 (via LTS Wiki)
lemma eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a161323.R1.lean#L49-L86 (via LTS Wiki)
lemma eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

lemma even_case {m : ℕ} (hm : m.Perfect) (he : Even m) :
    ∃ p : ℕ, IsMersennePrime p ∧ m.primeFactors.sum id = p + 2 := by
  obtain ⟨k, hq, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hm
  have hk : k ≠ 0 := by
    rintro rfl
    exact hq.ne_one (by norm_num [mersenne])
  have hne : 2 ≠ mersenne (k+1) := by
    have ho : Odd (mersenne (k+1)) := mersenne_odd.mpr (by omega)
    rintro h
    rw [← h] at ho
    obtain ⟨j, hj⟩ := ho
    omega
  refine ⟨mersenne (k+1), ⟨hq, k+1, rfl⟩, ?_⟩
  rw [Nat.primeFactors_mul (by positivity) hq.ne_zero, Nat.primeFactors_pow 2 hk,
    Nat.prime_two.primeFactors, hq.primeFactors]
  simp [hne, add_comm]

lemma sigma_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^(e+1)) = p * σ 1 (p^e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ' (fun i => p^i) (e+1), Finset.mul_sum]
  simp only [pow_succ', pow_zero]

lemma choose_factor {m : ℕ} (hm : m.Perfect) :
    ∃ p e u k : ℕ, p.Prime ∧ p.Coprime u ∧ m = p^(e+1)*u ∧
      σ 1 (p^(e+1)) = 2*k := by
  have pos : 0 < m := hm.2
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mp hm
  have hd : 2 ∣ ∑ i ∈ m.divisors, i := by rw [hs]; exact dvd_mul_right 2 m
  rw [Nat.sum_divisors pos.ne'] at hd
  obtain ⟨p, hpm, hev⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
  have hp := Nat.prime_of_mem_primeFactors hpm
  have ha := (hp.dvd_iff_one_le_factorization pos.ne').mp (Nat.dvd_of_mem_primeFactors hpm)
  have cop := Nat.coprime_ordCompl hp pos.ne'
  have fac := Nat.ordProj_mul_ordCompl_eq_self m p
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.factorization p ≠ 0)
  rw [he] at hev cop fac
  obtain ⟨k, hk⟩ := hev
  exact ⟨p, e, _, k, hp, cop, fac.symm, (sigma_one_apply_prime_pow hp).trans hk⟩

/-- Removing one copy of p works also when p still divides the quotient. -/
lemma remove_factor {m : ℕ} (hm : m.Perfect) :
    ∃ p t d k : ℕ, p.Prime ∧ m = p*t ∧ 0 < d ∧ 1 < k ∧ t = d*k ∧
      σ 1 t + d = 2*t ∧ ((2*k-1).Prime ∨ ¬ t.Coprime (2*k-1)) := by
  obtain ⟨p, e, u, k, hp, cop, fm, hk⟩ := choose_factor hm
  have pos : 0 < m := hm.2
  have perf := (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mp hm
  rw [← sigma_one_apply, fm, isMultiplicative_sigma.map_mul_of_coprime
    (cop.pow_left (e+1)), hk, mul_assoc] at perf
  have bal : k * σ 1 u = p^(e+1)*u := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) perf
  have rel : p * σ 1 (p^e) + 1 = 2*k := (sigma_step hp e).symm.trans hk
  have hcop : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h' : p ∣ p * σ 1 (p^e) + 1 := rel.symm ▸ dvd_mul_of_dvd_right h 2
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp h')
  have minp := hp.two_le
  have ppos := hp.pos
  have spos : 0 < σ 1 (p^e) := sigma_pos 1 _ (by positivity)
  have hk' : 1 < k := by nlinarith
  have hku : k ∣ u :=
    (hcop.symm.pow_right (e+1)).dvd_of_dvd_mul_left ⟨_, bal.symm⟩
  obtain ⟨v, rfl⟩ := hku
  have vp : 0 < v := by
    by_contra! hz
    have := Nat.eq_zero_of_le_zero hz
    simp [this] at fm
    omega
  have su : σ 1 (k*v) = p^(e+1)*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
    rw [bal]
    ring
  refine ⟨p, p^e*(k*v), p^e*v, k, hp, ?_, by positivity, hk', by ring, ?_, ?_⟩
  · rw [fm, pow_succ', mul_assoc]
  · rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e), su, pow_succ']
    calc
      _ = (p * σ 1 (p^e) + 1) * (p^e * v) := by ring
      _ = _ := by rw [rel]; ring
  · have num : 2*k-1 = p * σ 1 (p^e) := by omega
    rw [num]
    cases e with
    | zero => left; simpa using hp
    | succ j =>
      right
      intro hc
      have hd : p ∣ p^(j+1)*(k*v) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hbad := (hc.of_dvd_left hd).of_dvd_right (dvd_mul_right p _)
      exact (hp.coprime_iff_not_dvd.mp hbad) (dvd_refl p)

/-- The prime case has a converse when the numerator is coprime to t.
This explains why merely finding a deficient-perfect number is insufficient. -/
lemma lift_prime {t d k : ℕ} (hd : 0 < d) (hk : 1 < k) (ft : t = d*k)
    (eq : σ 1 t + d = 2*t) (hp : (2*k-1).Prime) (hc : t.Coprime (2*k-1)) :
    (t * (2*k-1)).Perfect := by
  have ht : 0 < t := by rw [ft]; exact mul_pos hd (by omega)
  have hs : σ 1 t = d * (2*k-1) := by
    rw [Nat.mul_sub, mul_one]
    have : 2*t = d*(2*k) := by rw [ft]; ring
    omega
  have hq : σ 1 (2*k-1) = 2*k := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
    omega
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul (mul_pos ht hp.pos)).mpr
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, hs, hq, ft]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a239546.main := by
  intro many composite coprime m h
  have hm : m.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul h.1).mpr h.2
  rcases Nat.even_or_odd m with he | ho
  · exact even_case hm he
  exfalso
  obtain ⟨p, t, d, k, hp, fm, hd, hk, ft, eq, alt⟩ := remove_factor hm
  have ht : 0 < t := by rw [ft]; exact mul_pos hd (by omega)
  have oddt := ho.of_dvd_nat (show t ∣ m by rw [fm]; exact dvd_mul_left _ _)
  have lower := many m hm ho
  rw [fm, Nat.primeFactors_mul hp.ne_zero ht.ne', hp.primeFactors] at lower
  have upper := card_union_le ({p} : Finset ℕ) t.primeFactors
  rw [card_singleton] at upper
  have nine : 9 ≤ t.primeFactors.card := by omega
  exact alt.elim (composite t d k oddt hd hk ft eq nine)
    (fun bad => bad (coprime t d k oddt hd hk ft eq nine))

end OMA.R_oeis_a239546_R2
