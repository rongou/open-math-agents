import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @masmt555
-- Agent: codex
-- Model: gpt-6.2-astra

/-! For large prime divisors q of the smaller order, every prime factor of
2^q+1 must be non-Wieferich: a Wieferich factor w has order 2q at base two
and contributes its square to c. Independently almost all of the binary
valuation comes from large simple primes outside the seed. The largest such
prime has a still larger supplier s inside the seed. The two remaining bounds
distinguish whether s remains a seed after the entire q-part of a is removed.
Both may choose their own size and mass thresholds.

The large simple primes outside the binary seed supply almost the full
binary valuation of a completion with fixed odd core. The sparse shifted-prime
estimate is due to @Acelogic (PR #55266), the core splitting and the count of
binary seed primes to @sobrien032 (PRs #40165 and #56317), and the seed-shift
valuation bound to @bennybuoy (PR #73277). @OortCloudd proved concentration on
all nonseed prime bases (PR #67518). Here the contribution of all repeated
primes and all simple primes up to K(a+1) is removed as well. The binary valuation identity is also in our PR #104176. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R3

open Finset

/-- Split the total binary cost of distinct successors at height h. Only
successors divisible by 2^h contribute to the excess, and after division
they are distinct positive integers at most (P+1)/2^h. -/
private theorem cutoff (S : Finset ℕ) (P h : ℕ) (hP : ∀ q ∈ S, q ≤ P) :
    ∑ q ∈ S, (q+1).factorization 2 ≤ h * S.card + (P+1)/2^h := by
  classical
  let B : ℕ := 2^h
  let T := S.filter (fun q => B ∣ q+1)
  let g := fun q : ℕ => (q+1)/B - 1
  have hpB : 0 < B := by dsimp [B]; positivity
  have quotient (q : ℕ) (hd : B ∣ q+1) : 0 < (q+1)/B :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpB
  have hg (q : ℕ) (hd : B ∣ q+1) : g q + 1 = (q+1)/B := by
    have := quotient q hd
    dsimp [g]
    omega
  have decompose (q : ℕ) :
      (q+1).factorization 2 ≤ h + (if B ∣ q+1 then (g q+1).factorization 2 else 0) := by
    by_cases hd : B ∣ q+1
    · rw [if_pos hd,hg q hd]
      have val := congrArg (fun x : ℕ => x.factorization 2) (Nat.mul_div_cancel' hd)
      change (B*((q+1)/B)).factorization 2 = (q+1).factorization 2 at val
      rw [Nat.factorization_mul hpB.ne' (quotient q hd).ne',Finsupp.add_apply,
        show B.factorization 2 = h from Nat.factorization_pow_self Nat.prime_two] at val
      omega
    · rw [if_neg hd,add_zero]
      exact le_of_lt (lt_of_not_ge (fun hle => hd ((Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : q+1≠0)).mpr hle)))
  have hsum := Finset.sum_le_sum (s := S) (fun q _ => decompose q)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_filter] at hsum
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro x hx y hy heq
    have hxD := (Finset.mem_filter.mp (show x ∈ T from hx)).2
    have hyD := (Finset.mem_filter.mp (show y ∈ T from hy)).2
    have hdq : (x+1)/B = (y+1)/B := by rw [← hg x hxD,← hg y hyD,heq]
    have he := congrArg (B * ·) hdq
    rw [Nat.mul_div_cancel' hxD,Nat.mul_div_cancel' hyD] at he
    omega
  have hsub : T.image g ⊆ Finset.range ((P+1)/B) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hqS,hd⟩ := Finset.mem_filter.mp hq
    have hle := Nat.div_le_div_right (Nat.add_le_add_right (hP q hqS) 1) (c := B)
    have := hg q hd
    exact Finset.mem_range.mpr (by omega)
  have htail := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x+1).factorization 2)
    hsub (by intros; positivity)
  rw [Finset.sum_image hinj] at htail
  rw [← Nat.factorization_prod_apply (S := range ((P+1)/B)) (g := fun x => x+1) (by intros; omega),
    ← Nat.factorial_eq_prod_range_add_one] at htail
  have hfac := Nat.factorization_factorial_le_div_pred Nat.prime_two ((P+1)/B)
  norm_num at hfac
  change (∑ q ∈ S, (q+1).factorization 2) ≤ S.card*h + ∑ q ∈ T, (g q+1).factorization 2 at hsum
  change (∑ q ∈ T, (g q+1).factorization 2) ≤ _ at htail
  rw [Nat.mul_comm S.card h] at hsum
  exact hsum.trans (Nat.add_le_add_left (htail.trans hfac) _)

open Filter in
private theorem sparse_count (L : ℕ) : ∃ N : ℕ, ∀ P ≥ N, L * Nat.primeCounting P ≤ P := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨y,hy⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    ((L+1 : ℝ)*(Real.log 4+1)))
  obtain ⟨N,hN⟩ := exists_nat_ge (max x y)
  refine ⟨N,fun P hP => ?_⟩
  have large : max x y ≤ (P : ℝ) := hN.trans (by exact_mod_cast hP)
  have pc := hx (P : ℝ) ((le_max_left ..).trans large)
  have lg := hy (P : ℝ) ((le_max_right ..).trans large)
  rw [Nat.floor_natCast] at pc
  have hp : 0 < Real.log 4+1 := by positivity
  have pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le (by positivity) lg
  have hpcount := (le_div_iff₀ pos).mp pc
  have large_log := mul_le_mul_of_nonneg_left lg (by positivity : (0 : ℝ) ≤ Nat.primeCounting P)
  have out : (L : ℝ)*Nat.primeCounting P ≤ P := by
    apply le_of_mul_le_mul_left (a := Real.log 4+1) _ hp
    nlinarith [show (0 : ℝ) ≤ Nat.primeCounting P by positivity]
  exact_mod_cast out

/-- The binary cost of any set of shifted primes below P is o(P), in a
quantified integer form that leaves room for the ternary seed. -/
private theorem sparse_binary_cost (D : ℕ) : ∃ N : ℕ, ∀ P ≥ N, ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ q ≤ P) →
    D * (3 + ∑ q ∈ S, (q+1).factorization 2) < P - 1 := by
  let h := 4*D+1
  obtain ⟨N,hN⟩ := sparse_count (4*D*h)
  refine ⟨max N (12*D+8),?_⟩
  intro P hP S hS
  have sub : S ⊆ Nat.primesLE P := fun q hq => Nat.mem_primesLE.mpr (hS q hq).symm
  have hcard := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have a := cutoff S P h (fun q hq => (hS q hq).2)
  have small := (Nat.mul_le_mul_left (4*D*h) hcard).trans (hN P (by omega))
  have hpow : 4*D ≤ 2^h := (show 4*D ≤ h by dsimp [h]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have tail := (Nat.mul_le_mul_right ((P+1)/2^h) hpow).trans (Nat.mul_div_le (P+1) (2^h))
  have both := Nat.mul_le_mul_left (4*D) a
  rw [Nat.mul_add,← Nat.mul_assoc] at both
  have hp : 12*D+8 ≤ P := by omega
  have total := both.trans (Nat.add_le_add small tail)
  rw [Nat.mul_assoc] at total
  rw [Nat.mul_add]
  omega

/-- Removing the power of two leaves exactly the factors of the fixed odd core. -/
private theorem split_core_sum {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hne : ¬ 2 ∣ c := by obtain ⟨t, ht⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hne (Nat.dvd_of_mem_primeFactors h)
  have h2pow : 2 ^ a ≠ 0 := (Nat.two_pow_pos a).ne'
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2pow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    exact Finset.singleton_union ..
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hne, Nat.add_zero]
  rw [hs, Finset.prod_insert hout, h2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun he => hout (he ▸ hq)
  rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, Nat.zero_add]

/-- The seed count has arbitrarily small linear slope in the binary exponent. -/
private theorem seed_count {a : ℕ} {B : Finset ℕ} (hB : B ⊆ (2 ^ a + 1).primeFactors) (L : ℕ) :
    L * B.card ≤ a + 1 + L * 2 ^ L := by
  let small := B.filter (fun q => q < 2 ^ L)
  let large := B.filter (fun q => ¬q < 2 ^ L)
  have hsmall : small.card ≤ 2 ^ L := by
    have hsub : small ⊆ range (2 ^ L) := fun q hq => mem_range.mpr (mem_filter.mp hq).2
    simpa using card_le_card hsub
  have hlarge : (2 : ℕ) ^ (L * large.card) ≤ 2 ^ (a + 1) := by
    have hsub : large ⊆ (2 ^ a + 1).primeFactors := fun q hq => hB (mem_filter.mp hq).1
    calc
      (2 : ℕ) ^ (L * large.card) = ∏ _q ∈ large, (2 : ℕ) ^ L := by rw [prod_const, pow_mul]
      _ ≤ ∏ q ∈ large, q := prod_le_prod' (fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2)
      _ ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
      _ ≤ 2 ^ (a + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ a := by positivity
        omega
  have hcount : L * large.card ≤ a + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlarge
  have hc : small.card + large.card = B.card := card_filter_add_card_filter_not _
  rw [← hc, Nat.mul_add]
  linarith [Nat.mul_le_mul_left L hsmall]

/-- For a prime equal to seven modulo eight, two is a square and minus one
is a nonsquare. The residue argument also appears in R2.H2.R1.H3.R2.H1.R1. -/
private lemma seed_valuation {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) :
    (1 + p).factorization 2 ≤ 2 := by
  by_contra! h
  have h8 : 8 ∣ 1 + p := (pow_dvd_pow 2 h).trans (Nat.ordProj_dvd (1 + p) 2)
  have hr : p % 8 = 7 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr hr)
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have he : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hn := hs.pow a
  rw [he] at hn
  have := ZMod.exists_sq_eq_neg_one_iff.mp hn
  omega

private theorem index_dyadic_balance {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (bal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 +
      (∑ p ∈ S, (p+1).factorization 2) = a+1 := by
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have odds (p : ℕ) (hp : p ∈ S) : Odd p := (primes p hp).1.odd_of_ne_two (by
    rintro rfl
    exact (primes 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
  have fzero {t : ℕ} (ht : Odd t) : t.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ht.not_two_dvd_nat
  have seedodd : Odd (1 + 2 ^ a) := by
    apply Nat.odd_iff.mpr
    have := dvd_pow_self 2 ha.ne'
    omega
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hn (p : ℕ) (hp : p ∈ S) : p ≠ 0 := (primes p hp).1.ne_zero
  have hplus (p : ℕ) (_ : p ∈ S) : 1 + p ≠ 0 := by omega
  rw [split_core_sum ha hc] at bal
  change ((1 + 2^a) * σ) * _ = _ at bal
  rw [show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by rw [pow_succ]; ac_rfl] at bal
  have hv := congrArg (fun m : ℕ => m.factorization 2) bal
  simp only [Nat.factorization_mul (mul_ne_zero seedodd.pos.ne' hσ)
      (Finset.prod_ne_zero_iff.mpr hplus),
    Nat.factorization_mul seedodd.pos.ne' hσ,
    Nat.factorization_mul (Nat.two_pow_pos _).ne'
      (mul_ne_zero hc.pos.ne' (Finset.prod_ne_zero_iff.mpr hn)),
    Nat.factorization_mul hc.pos.ne' (Finset.prod_ne_zero_iff.mpr hn),
    Finsupp.add_apply, Nat.factorization_prod_apply hplus, Nat.factorization_prod_apply hn,
    Nat.factorization_pow_self Nat.prime_two, fzero hc, fzero seedodd,
    Finset.sum_eq_zero (fun p hp => fzero (odds p hp)), add_zero, zero_add] at hv
  change σ.factorization 2 + (∑ p ∈ S, (p+1).factorization 2) = a+1
  simpa only [add_comm 1] using hv

/-- Given any multiplier M, the large nonseed primes supply at least the
fraction M/(M+1) of the binary valuation, once the exponent is large enough.
The threshold depends only on the odd core and the chosen multipliers. -/
theorem index_large_nonseed_mass (c K M : ℕ) (hc : Odd c) :
    ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), A ≤ a → 0 < a →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
      M * (a+1) ≤ (M+1) *
        ∑ p ∈ S.filter (fun p => ¬ p ∣ 2^a+1 ∧ K*(a+1) < p), (p+1).factorization 2 := by
  classical
  let v := fun p : ℕ => (p+1).factorization 2
  let C := (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2
  let B := M+1
  obtain ⟨N, sparse⟩ := sparse_binary_cost (4*B*(K+1))
  refine ⟨max N (max (8*B*2^(8*B)) (4*B*C)), ?_⟩
  intro a S hA ha primes bal
  let F := S.filter (fun p => p ∣ 2^a+1)
  let T := S.filter (fun p => ¬ p ∣ 2^a+1)
  let U := T.filter (fun p => p ≤ K*(a+1))
  let L := T.filter (fun p => ¬ p ≤ K*(a+1))
  have fsub : F ⊆ (2^a+1).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(primes p (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2, by positivity⟩
  have fv : (∑ p ∈ F, v p) ≤ 2*F.card := by
    calc (∑ p ∈ F, v p) ≤ ∑ _p ∈ F, 2 := Finset.sum_le_sum fun p hp => by
          simpa [v, Nat.add_comm 1] using seed_valuation
            (Nat.prime_of_mem_primeFactors (fsub hp)) (Nat.dvd_of_mem_primeFactors (fsub hp))
      _ = 2*F.card := by simp [Nat.mul_comm]
  have fcount := seed_count fsub (8*B)
  have hconst : 8*B*2^(8*B) ≤ a := by omega
  have fs : 4*B * (∑ p ∈ F, v p) ≤ 2*(a+1) := by
    have := Nat.mul_le_mul_left (4*B) fv
    nlinarith only [this, fcount, hconst]
  have scale : a+1 ≤ (K+1)*(a+1) := Nat.le_mul_of_pos_left _ (by omega)
  have sm := sparse ((K+1)*(a+1)) (by omega) U (fun p hp => by
    obtain ⟨ht,le⟩ := mem_filter.mp hp
    exact ⟨(primes p (mem_filter.mp ht).1).1, le.trans (Nat.mul_le_mul_right _ (by omega))⟩)
  have us : 4*B * (∑ p ∈ U, v p) ≤ a+1 := by
    apply Nat.le_of_mul_le_mul_left (c := K+1) _ (by omega)
    calc (K+1) * (4*B * (∑ p ∈ U, v p)) ≤
          (K+1) * (4*B * (3+∑ p ∈ U, v p)) := by gcongr; omega
      _ = (4*B*(K+1)) * (3+∑ p ∈ U, v p) := by ring
      _ ≤ (K+1)*(a+1) := sm.le.trans (Nat.sub_le ..)
  have cost := index_dyadic_balance hc ha primes bal
  change C + (∑ p ∈ S, v p) = a+1 at cost
  have part₁ : (∑ p ∈ F, v p) + (∑ p ∈ T, v p) = ∑ p ∈ S, v p :=
    sum_filter_add_sum_filter_not S _ _
  have part₂ : (∑ p ∈ U, v p) + (∑ p ∈ L, v p) = ∑ p ∈ T, v p :=
    sum_filter_add_sum_filter_not T _ _
  have large : L = S.filter (fun p => ¬ p ∣ 2^a+1 ∧ K*(a+1) < p) := by
    ext p
    simp [L,T,and_assoc]
  rw [← large]
  change M * (a+1) ≤ (M+1) * (∑ p ∈ L, v p)
  have csmall : 4*B*C ≤ a := by omega
  rw [← part₁, ← part₂] at cost
  dsimp only [B] at fs us csmall
  nlinarith only [congrArg (fun t : ℕ => (4*(M+1)) * t) cost, fs, us, csmall]

/-- A linear upper envelope for the nonseed simple primes alone bounds
the exponent, regardless of the sizes of the primes dividing the seed. -/
theorem index_nonseed_envelope (c K : ℕ) (hc : Odd c) :
    ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 0 < a →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
      (∀ p ∈ S, ¬ p ∣ 2^a+1 → p ≤ K*(a+1)) → a ≤ A := by
  obtain ⟨A,h⟩ := index_large_nonseed_mass c K 1 hc
  refine ⟨A, ?_⟩
  intro a S ha primes bal bound
  by_contra! large
  have hv := h a S large.le ha primes bal
  have empty : S.filter (fun p => ¬ p ∣ 2^a+1 ∧ K*(a+1)<p) = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro p hp ⟨off,more⟩
    exact more.not_ge (bound p hp off)
  simp [empty] at hv



open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1 (odd_index)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2 (seed_divisibility)

theorem binary_valuation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hseed : p ∣ 2^a + 1) :
    (2^a+1).factorization p = (2^(p-1)-1 : ℕ).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  have hnot : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hcop : (2 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hp1 : 0 < p-1 := by have := hp.two_le; omega
  have hF := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hcop)
  have hx : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) ha.ne'
  have hx2 : 1 < (2:ℕ)^(2*a) := one_lt_pow₀ (by decide) (by positivity)
  have hsplit : (2:ℕ)^(2*a)-1 = (2^a+1)*(2^a-1) := by
    rw [mul_comm 2 a, pow_mul]
    have := Nat.sub_add_cancel (by omega : 1 ≤ 2^a)
    nlinarith only [this, congrArg (fun x : ℕ => x * (2^a - 1)) this, Nat.sub_add_cancel (Nat.one_le_pow 2 (2^a) (by omega))]
  have hminus : ¬p ∣ 2^a-1 := by
    intro hd
    have eq : (2^a-1)+2 = 2^a+1 := by omega
    exact hnot ((Nat.dvd_add_right hd).mp (eq ▸ hseed))
  have hseed2 : p ∣ 2^(2*a)-1 := hsplit ▸ dvd_mul_of_dvd_left hseed _
  have hL := padicValNat.pow_sub_pow hodd (y := 1) hx2 hseed2
    (fun h => hnot (hp.dvd_of_dvd_pow h)) hp1.ne'
  have hR := padicValNat.pow_sub_pow hodd (y := 1)
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp1.ne') hF
    (fun h => hnot (hp.dvd_of_dvd_pow h)) (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) ha.ne')
  simp only [one_pow, ← pow_mul] at hL hR
  rw [mul_comm (2*a) (p-1)] at hL
  have hpnd : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt hp1 (by omega)
  rw [hsplit, padicValNat.mul (by positivity) (by omega), padicValNat.eq_zero_of_not_dvd hminus,
    padicValNat.eq_zero_of_not_dvd hpnd] at hL
  rw [padicValNat.mul (by decide) ha.ne', padicValNat.eq_zero_of_not_dvd hnot] at hR
  simp only [Nat.factorization_def _ hp]
  omega


theorem packet_square_core {c a ℓ w : ℕ} {S : Finset ℕ}
    (hc : Odd c) (powerful : ∀ t ∈ c.primeFactors, 2 ≤ c.factorization t)
    (ha : Odd a) (simple : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (bal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S,(1+t)) = 2*(2^a*c)*∏ t ∈ S,t)
    (hl : ℓ.Prime) (la : ℓ ∣ a) (hw : w.Prime) (ws : w ∣ 2^ℓ+1)
    (wf : w^2 ∣ 2^(w-1)-1) :
    orderOf (-2:ZMod w)=ℓ ∧ 2*ℓ+1 ≤ w ∧ w^2 ∣ c := by
  have hw2 : w ≠ 2 := by rintro rfl; norm_num at wf
  have hw3 : w ≠ 3 := by rintro rfl; norm_num at wf
  have wo := hw.odd_of_ne_two hw2
  have lo := Odd.of_dvd_nat ha la
  obtain ⟨div,_,binary,_⟩ := odd_index lo hw hw2 ws
  have exactOrder : orderOf (-2:ZMod w)=ℓ := by
    apply ((Nat.dvd_prime hl).mp div).resolve_left
    intro h
    have e := orderOf_eq_one_iff.mp h
    have eq : (3:ZMod w)=0 := by linear_combination -e
    have dvd3 := (ZMod.natCast_eq_zero_iff 3 w).mp (by simpa using eq)
    exact hw3 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_three).mp dvd3)
  let : Fact w.Prime := ⟨hw⟩
  have two : (2:ZMod w) ≠ 0 := by
    change ((2:ℕ):ZMod w) ≠ 0
    intro h
    exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 w).mp h))
  have d := ZMod.orderOf_dvd_card_sub_one two
  rw [binary,exactOrder] at d
  have w1 : 0 < w-1 := by have := hw.two_le; omega
  have size := Nat.le_of_dvd w1 d
  have val := binary_valuation hw hw2 hl.pos ws
  have nF : (2:ℕ)^(w-1)-1 ≠ 0 := by have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) w1.ne'; omega
  have eF := (hw.pow_dvd_iff_le_factorization nF).mp wf
  have sq : w^2 ∣ 2^ℓ+1 := (hw.pow_dvd_iff_le_factorization (by positivity : 2^ℓ+1 ≠ 0)).mpr (by omega)
  obtain ⟨k,hk⟩ := la
  have ok : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift := ok.nat_add_dvd_pow_add_pow (2^ℓ) 1
  rw [one_pow,←pow_mul,←hk] at lift
  have all := seed_divisibility ha.pos hc S bal
  have right : w^2 ∣ c*∏ t ∈ S,t := ((sq.trans lift).trans (dvd_mul_right _ _)).trans all
  have dc : w ∣ c := by
    by_contra no
    have cop := (hw.coprime_iff_not_dvd.mpr no).pow_left 2
    have rem := cop.dvd_of_dvd_mul_left right
    have sf : Squarefree (∏ t ∈ S,t) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i hi j hj hij => (Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (simple i hi).1 (simple j hj).1).mpr hij)))
      (fun i hi => (simple i hi).1.squarefree)
    exact hw.not_isUnit (sf w (by simpa [pow_two] using rem))
  have mem := Nat.mem_primeFactors.mpr ⟨hw,dc,hc.pos.ne'⟩
  exact ⟨exactOrder,by omega,(hw.pow_dvd_iff_le_factorization hc.pos.ne').mpr (powerful w mem)⟩

theorem seed_after_deletion {a ℓ s : ℕ} (ha : Odd a) (hl : ℓ.Prime)
    (hs : s.Prime) (hs2 : s ≠ 2) (hit : s ∣ 2^a+1) :
    s ∣ 2^(ordCompl[ℓ] a)+1 ↔ ¬ℓ ∣ orderOf (-2 : ZMod s) := by
  let k := ordCompl[ℓ] a
  have ka : k ∣ a := Nat.ordCompl_dvd a ℓ
  have ko : Odd k := Odd.of_dvd_nat ha ka
  obtain ⟨da,od,_,atOrder⟩ := odd_index ha hs hs2 hit
  constructor
  · intro hk ld
    have dk := (odd_index ko hs hs2 hk).1
    exact Nat.not_dvd_ordCompl hl ha.pos.ne' (ld.trans dk)
  · intro none
    obtain ⟨b,hb⟩ := Nat.dvd_ordCompl_of_dvd_not_dvd da none
    change k = orderOf (-2:ZMod s)*b at hb
    have ob : Odd b := (Nat.odd_mul.mp (hb ▸ ko)).2
    have lift := ob.nat_add_dvd_pow_add_pow (2^(orderOf (-2:ZMod s))) 1
    rw [one_pow,←pow_mul,←hb] at lift
    exact atOrder.trans lift


theorem index_top_nonseed_supplier {a c σ t : ℕ} {S : Finset ℕ}
    (ht : t ∈ S) (primes : ∀ p ∈ S, p.Prime ∧ Odd p)
    (off : ¬ t ∣ 2^a+1) (outside : ¬ t ∣ σ)
    (top : ∀ p ∈ S, ¬ p ∣ 2^a+1 → p ≤ t)
    (bal : ((1+2^a)*σ)*(∏ p ∈ S, (1+p)) =
      (2*(2^a*c))*(∏ p ∈ S, p)) :
    ∃ s ∈ S, 2*t ≤ s+1 ∧ t<s ∧ t ∣ s+1 ∧ s ∣ 2^a+1 := by
  have tp := (primes t ht).1
  have td := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id ht) (2*(2^a*c))
  simp only [id_eq] at td
  rw [← bal] at td
  have tshift : t ∣ ∏ p ∈ S, (1+p) := (tp.dvd_mul.mp td).resolve_left (by
    intro h
    rcases tp.dvd_mul.mp h with hseed | hσ
    · exact off (by simpa [Nat.add_comm 1] using hseed)
    · exact outside hσ)
  obtain ⟨s,hs,hit⟩ := (tp.prime.dvd_finsetProd_iff _).mp tshift
  have d : t ∣ s+1 := by simpa [Nat.add_comm 1] using hit
  have twod : 2 ∣ s+1 := by obtain ⟨u,hu⟩ := (primes s hs).2; omega
  have both := ((Nat.coprime_two_left.mpr (primes t ht).2).mul_dvd_of_dvd_of_dvd twod d)
  have big := Nat.le_of_dvd (by omega : 0<s+1) both
  have larger : t<s := by have := tp.two_le; omega
  exact ⟨s,hs,big,larger,d,by by_contra h; exact larger.not_ge (top s hs h)⟩


def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∀ m : ℕ, ∃ K M L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors,
      (∀ w ∈ (2^q+1).primeFactors, ¬ w^2 ∣ 2^(w-1)-1) →
      M*(a+1) ≤ (M+1)*∑ v ∈ S.filter (fun v => ¬v ∣ 2^a+1 ∧ K*(a+1) < v), (v+1).factorization 2 →
      (∃ t ∈ S, ¬t ∣ 2^a+1 ∧ K*(a+1) < t ∧ (∀ v ∈ S, ¬v ∣ 2^a+1 → v ≤ t) ∧
        ∃ s ∈ S, 2*t ≤ s+1 ∧ t ∣ s+1 ∧ s ∣ 2^a+1 ∧ ¬ q ∣ orderOf (-2:ZMod s) ∧
          s ∣ 2^(ordCompl[q] a)+1 ∧ 1 < ordCompl[q] a) → q ≤ L

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∀ m : ℕ, ∃ K M L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors,
      (∀ w ∈ (2^q+1).primeFactors, ¬ w^2 ∣ 2^(w-1)-1) →
      M*(a+1) ≤ (M+1)*∑ v ∈ S.filter (fun v => ¬v ∣ 2^a+1 ∧ K*(a+1) < v), (v+1).factorization 2 →
      (∃ t ∈ S, ¬t ∣ 2^a+1 ∧ K*(a+1) < t ∧ (∀ v ∈ S, ¬v ∣ 2^a+1 → v ≤ t) ∧
        ∃ s ∈ S, 2*t ≤ s+1 ∧ t ∣ s+1 ∧ s ∣ 2^a+1 ∧ q ∣ orderOf (-2:ZMod s) ∧
          ¬ s ∣ 2^(ordCompl[q] a)+1) → q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.H1 := by
  intro keep lose c hc powerful m
  obtain ⟨K₁,M₁,L₁,H₁⟩ := keep c hc powerful m
  obtain ⟨K₂,M₂,L₂,H₂⟩ := lose c hc powerful m
  let σ := ∏ v ∈ c.primeFactors, (1+v^c.factorization v)
  let K := max K₁ K₂ + σ
  obtain ⟨A₁,hA₁⟩ := index_large_nonseed_mass c K₁ M₁ hc
  obtain ⟨A₂,hA₂⟩ := index_large_nonseed_mass c K₂ M₂ hc
  obtain ⟨A₃,hA₃⟩ := index_nonseed_envelope c K hc
  refine ⟨c+A₁+A₂+A₃+L₁+L₂, ?_⟩
  intro a S b u ha h4 hI hS hbal ha2 hm hnp p r hp hr hit d hd hde q hq
  have ha0 : 0 < a := by omega
  have odd := Nat.odd_iff.mpr ha2
  have p2 (v : ℕ) (hv : v ∈ S) : v ≠ 2 := by
    rintro rfl
    exact (hS 2 hv).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)
  have pseed : p ∣ 2^a+1 := (dvd_mul_right p r).trans hit
  have da := (odd_index odd (hS p hp).1 (p2 p hp) pseed).1
  have qa := (Nat.dvd_of_mem_primeFactors hq).trans da
  have qle := Nat.le_of_dvd ha0 qa
  by_cases low : a ≤ A₁+A₂+A₃
  · omega
  by_cases bad : ∃ w ∈ (2^q+1).primeFactors, w^2 ∣ 2^(w-1)-1
  · obtain ⟨w,hw,wf⟩ := bad
    obtain ⟨_,size,core⟩ := packet_square_core hc powerful odd hS hbal
      (Nat.prime_of_mem_primeFactors hq) qa (Nat.prime_of_mem_primeFactors hw) (Nat.dvd_of_mem_primeFactors hw) wf
    have hc' := Nat.le_of_dvd hc.pos core
    have ww := Nat.le_self_pow (by decide : 2 ≠ 0) w
    omega
  have clean : ∀ w ∈ (2^q+1).primeFactors, ¬w^2 ∣ 2^(w-1)-1 := fun w hw wf => bad ⟨w,hw,wf⟩
  have large : ∃ x ∈ S, ¬x ∣ 2^a+1 ∧ K*(a+1)<x := by
    by_contra! none
    have := hA₃ a S ha0 hS hbal (fun v hv hn => none v hv hn)
    omega
  obtain ⟨x,hx,hxn,hxb⟩ := large
  let T := S.filter (fun v => ¬v∣2^a+1)
  have xm : x ∈ T := Finset.mem_filter.mpr ⟨hx,hxn⟩
  have ne : T.Nonempty := ⟨x,xm⟩
  let t := T.max' ne
  obtain ⟨ht,off⟩ := Finset.mem_filter.mp (T.max'_mem ne)
  have top (v : ℕ) (hv : v ∈ S) (hn : ¬v∣2^a+1) : v ≤ t :=
    T.le_max' v (Finset.mem_filter.mpr ⟨hv,hn⟩)
  have far := hxb.trans_le (top x hx hxn)
  have km : σ ≤ K*(a+1) :=
    (Nat.le_add_left σ (max K₁ K₂)).trans (Nat.le_mul_of_pos_right K (Nat.succ_pos a))
  have σpos : 0<σ := Finset.prod_pos (fun v _ => Nat.add_pos_left (by decide : 0<1) _)
  have spbal := hbal
  dsimp only [b,u] at spbal
  rw [split_core_sum ha0 hc] at spbal
  obtain ⟨s,hs,twice,ts,link,seed⟩ := index_top_nonseed_supplier ht
    (fun v hv => ⟨(hS v hv).1,(hS v hv).1.odd_of_ne_two (p2 v hv)⟩)
    off (Nat.not_dvd_of_pos_of_lt σpos (km.trans_lt far)) top spbal
  have iff' := seed_after_deletion odd (Nat.prime_of_mem_primeFactors hq) (hS s hs).1 (p2 s hs) seed
  have scaled₁ : K₁*(a+1) < t := (Nat.mul_le_mul_right _ ((le_max_left K₁ K₂).trans (Nat.le_add_right _ σ))).trans_lt far
  have scaled₂ : K₂*(a+1) < t := (Nat.mul_le_mul_right _ ((le_max_right K₁ K₂).trans (Nat.le_add_right _ σ))).trans_lt far
  by_cases root : q ∣ orderOf (-2:ZMod s)
  · have drop : ¬s ∣ 2^(ordCompl[q] a)+1 := fun h => (iff'.mp h) root
    have result := H₂ a S ha h4 hI hS hbal ha2 hm hnp p r hp hr hit hd hde q hq clean (hA₂ a S (by omega) ha0 hS hbal)
      ⟨t,ht,off,scaled₂,top,s,hs,twice,link,seed,root,drop⟩
    omega
  · have stay := iff'.mpr root
    have len : 1 < ordCompl[q] a := by
      by_contra! h
      have pow := Nat.pow_le_pow_right (by decide : 0<2) h
      have sz := Nat.le_of_dvd (by positivity : 0 < 2^(ordCompl[q] a)+1) stay
      have tp := (hS t ht).1.two_le
      have tn := p2 t ht
      omega
    have result := H₁ a S ha h4 hI hS hbal ha2 hm hnp p r hp hr hit hd hde q hq clean (hA₁ a S (by omega) ha0 hS hbal)
      ⟨t,ht,off,scaled₁,top,s,hs,twice,link,seed,root,stay,len⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R3
