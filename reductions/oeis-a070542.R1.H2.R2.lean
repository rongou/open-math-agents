import OMAReductions.R_oeis_a070542_R1

-- Reduction oeis-a070542.R1.H2.R2 of step oeis-a070542.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a070542_R1_H2_R2

open Finset ArithmeticFunction
open scoped Omega

/- Sieve the complements q = 2n - p of primes carrying in the units place.
The cube cutoff permits two prime factors with multiplicity. On this set
the Liouville function is exactly +1 for composites and -1 for primes. -/

/-- A lower bound at the scale n / log² n, using binary digit length. -/
def H1 : Prop := ∀ n : ℕ, 1024 ≤ n →
  (∀ p : ℕ, p.Prime → p^2 ≤ 2*n → p ≤ 2 * (n % p) → ¬ (2*n-p).Prime) →
  let S := (range n).filter fun p => p.Prime ∧ 2*n < p^2 ∧ p ≤ 2 * (n % p) ∧
    2*n - p < (2*n - p).minFac ^ 3
  n ≤ (Nat.log 2 n + 1)^2 * S.card

/-- A one-sided bound on the parity bias of the sifted complements. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n →
  (∀ p : ℕ, p.Prime → p^2 ≤ 2*n → p ≤ 2 * (n % p) → ¬ (2*n-p).Prime) →
  let S := (range n).filter fun p => p.Prime ∧ 2*n < p^2 ∧ p ≤ 2 * (n % p) ∧
    2*n - p < (2*n - p).minFac ^ 3
  3 * (∑ p ∈ S, liouville (2*n - p)) ≤ (S.card : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a129515.R1.lean#L23-L48 (via LTS Wiki)
theorem dvd_centralBinom_iff_carry {n p : ℕ} (hp : p.Prime) :
    p ∣ n.centralBinom ↔ ∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * (n % p ^ i) := by
  have hf := Nat.factorization_choose (b := Nat.log p (2 * n) + 1) hp
    (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)
  rw [show 2 * n - n = n by omega] at hf
  simp only [← two_mul] at hf
  change n.centralBinom.factorization p =
    ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ 2 * (n % p ^ i))).card at hf
  constructor
  · intro hd
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hd
    rw [hf] at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hrange, hcarry⟩ := Finset.mem_filter.mp hi
    exact ⟨i, (Finset.mem_Ico.mp hrange).1, hcarry⟩
  · rintro ⟨i, hi, hcarry⟩
    have hpow : p ^ i ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
    have hcard : 0 < ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_of_le hlog⟩, hcarry⟩⟩
    apply Nat.dvd_of_factorization_pos
    rw [hf]
    exact hcard.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA232174.conjecture.R2.lean#L40-L66 (via LTS Wiki)
lemma pow_length_le_prod_of_le (p : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, p ≤ a) :
    p ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma prime_or_liouville_eq_one {m : ℕ} (hm : 1 < m) (hs : m < m.minFac ^ 3) :
    m.Prime ∨ liouville m = 1 := by
  have hzero : m ≠ 0 := by omega
  have hprod : m.minFac ^ Ω m ≤ m := by
    have h := pow_length_le_prod_of_le m.minFac m.primeFactorsList fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    simpa only [cardFactors_apply, Nat.prod_primeFactorsList hzero] using h
  have htwo : Ω m ≤ 2 := by
    by_contra! h
    have hprime := Nat.minFac_prime (show m ≠ 1 by omega)
    have hbound : m.minFac ^ 3 ≤ m.minFac ^ Ω m :=
      Nat.pow_le_pow_right (by have := hprime.two_le; omega) (by omega)
    exact hs.not_ge (hbound.trans hprod)
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  rcases (show Ω m = 1 ∨ Ω m = 2 by omega) with h | h
  · exact Or.inl (cardFactors_eq_one_iff_prime.mp h)
  · exact Or.inr (by rw [liouville_apply hzero, h]; norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a400541.lean#L22-L25 (via LTS Wiki)
theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

/-- For a complementary prime above n, the units carry is automatic. -/
lemma pair_of_carry {n p : ℕ} (h : p < n) (hp : p.Prime) (hq : (2*n-p).Prime)
    (hc : ∃ k : ℕ, 0 < k ∧ p^k ≤ 2 * (n % p^k)) :
    p ∣ Nat.choose (2*n) n ∧ 2*n-p ∣ Nat.choose (2*n) n := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  refine ⟨(dvd_centralBinom_iff_carry hp).2 hc,
    (dvd_centralBinom_iff_carry hq).2 ⟨1, by decide, ?_⟩⟩
  rw [pow_one, Nat.mod_eq_of_lt (show n < 2*n-p by omega)]
  omega

/-- Split any even residue into two reduced residue classes. Offset the
midpoint by the product of the prime divisors of M that miss it. -/
lemma split_residue (a M : ℕ) (hM : 0 < M) :
    ∃ u v : ℕ, u.Coprime M ∧ v.Coprime M ∧ u + v ≡ 2*a [MOD M] := by
  let T := M.primeFactors.filter fun r => ¬ r ∣ a
  let d := ∏ r ∈ T, r
  have had : a.Coprime d := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    obtain ⟨hrM, hra⟩ := mem_filter.mp hr
    exact ((Nat.prime_of_mem_primeFactors hrM).coprime_iff_not_dvd.mpr hra).symm
  have hit (r : ℕ) (hr : r.Prime) (hrM : r ∣ M) (hra : ¬ r ∣ a) : r ∣ d :=
    dvd_prod_of_mem id (show r ∈ T from mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr, hrM, hM.ne'⟩, hra⟩)
  let v := a + M*d - d
  have hv : v + d = a + M*d :=
    Nat.sub_add_cancel (by have := Nat.mul_le_mul_right d hM; simp at this; omega)
  refine ⟨a + d, v, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, ?_⟩
  · intro r hr hrx hrM
    by_cases hra : r ∣ a
    · exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt hra ((Nat.dvd_add_right hra).mp hrx) had
    · exact hra ((Nat.dvd_add_left (hit r hr hrM hra)).mp hrx)
  · intro r hr hrv hrM
    have he : r ∣ d ↔ r ∣ a := by
      rw [← Nat.dvd_add_right hrv, hv, Nat.dvd_add_left (dvd_mul_of_dvd_left hrM d)]
    by_cases hra : r ∣ a
    · exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt hra (he.mpr hra) had
    · exact hra (he.mp (hit r hr hrM hra))
  · rw [show a + d + v = M*d + 2*a by omega]
    exact Nat.ModEq.modulus_mul_add

/-- Unconditionally, even after prescribing the residue of n and a lower
bound on both primes, a small-prime witness occurs arbitrarily far out.
Choose q congruent to 1 modulo p to force a units carry. -/
theorem witnesses_in_progressions (a m B : ℕ) (hm : 0 < m) :
    ∃ n p q : ℕ, B < p ∧ p < n ∧ n < q ∧ n ≡ a [MOD m] ∧ p^2 ≤ 2*n ∧
      p.Prime ∧ q.Prime ∧ p + q = 2*n ∧ p ≤ 2*(n%p) ∧
      p ∣ Nat.choose (2*n) n ∧ q ∣ Nat.choose (2*n) n := by
  obtain ⟨u,v,hu,hv,huv⟩ := split_residue a (2*m) (by omega)
  obtain ⟨p,hpb,hp,hpu⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B+2*m) (by omega : 2*m ≠ 0) hu
  have hcop : (2*m).Coprime p := by
    apply Nat.Coprime.symm
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      (show 2*m < p by omega).not_ge (Nat.le_of_dvd (by omega) hd)
  obtain ⟨w, hwv, hw1⟩ := Nat.chineseRemainder hcop v 1
  have hw : w.Coprime (2*m*p) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, hwv.gcd_eq,
      Nat.coprime_iff_gcd_eq_one, hw1.gcd_eq]
    exact ⟨hv, Nat.coprime_one_left p⟩
  obtain ⟨q,hqb,hq,hqw⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (p^2+p) (by have := hp.pos; positivity : 2*m*p ≠ 0) hw
  have hsum := (hpu.add ((hqw.of_mul_right p).trans hwv)).trans huv
  have hdiv : 2 ∣ p+q := ((hsum.of_mul_right m).dvd_iff (dvd_refl 2)).mpr (by simp)
  obtain ⟨n, hn⟩ := hdiv
  rw [hn] at hsum
  have hc : p ≤ 2*(n%p) := by
    have hmod : 2*n ≡ 1 [MOD p] := by
      rw [← hn]
      simpa using (Nat.modulus_modEq_zero (n := p)).add ((hqw.of_mul_left (2*m)).trans hw1)
    change (2*n)%p = 1%p at hmod
    by_contra! h
    rw [two_mul, Nat.add_mod, Nat.mod_eq_of_lt (by omega : n%p + n%p < p),
      Nat.mod_eq_of_lt hp.one_lt] at hmod
    omega
  have hlt : p < n := by omega
  have eq : 2*n-p = q := by omega
  have hd := pair_of_carry hlt hp (show (2*n-p).Prime by rw [eq]; exact hq)
    ⟨1, by decide, by simpa using hc⟩
  rw [eq] at hd
  exact ⟨n,p,q,by omega,hlt,by omega,Nat.ModEq.mul_left_cancel' (by decide) hsum,
    by omega,hp,hq,hn,hc,hd⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a346979.R1.lean#L134-L141 (via LTS Wiki)
-- Use a single factorial throughout the table, since 2048 < 46².
lemma prime_check {x : ℕ}
    (h : (x ≤ 45 ∧ x.Prime) ∨ (45 < x ∧ x < 2048 ∧ x.gcd (Nat.factorial 45) = 1)) :
    x.Prime := by
  rcases h with ⟨_, hx⟩ | ⟨hlo, hhi, hg⟩
  · exact hx
  apply Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro r hr hs hd
  have bound : x.sqrt < 46 := Nat.sqrt_lt.mpr (by omega)
  have common := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < r) (by omega : r ≤ 45))
  rw [hg, Nat.dvd_one] at common
  omega

/- Each entry gives the smaller prime for its index. Check one of the
two lowest digit carries, skipping only zero and the ten exceptions. -/
lemma verify_table (cert : List ℕ)
    (check : cert.zipIdx.all (fun e =>
      let p := e.1
      let m := e.2
      let test := fun x : ℕ =>
        (x ≤ 45 ∧ x.Prime) ∨ (45 < x ∧ x < 2048 ∧ x.gcd (Nat.factorial 45) = 1)
      decide (m ∈ ([0,1,2,3,4,6,10,15,26,28,64] : List ℕ) ∨
        (p < m ∧ test p ∧ test (2*m-p) ∧
          (p ≤ 2*(m%p) ∨ p^2 ≤ 2*(m%p^2))))) = true)
    (n : ℕ) (hn : 0 < n) (hlt : n < cert.length)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2*n) n ∧
      q ∣ Nat.choose (2*n) n ∧ p + q = 2*n) :
    n ∈ ({1, 2, 3, 4, 6, 10, 15, 26, 28, 64} : Set ℕ) := by
  have he := List.forall_mem_zipIdx'.mp (List.all_eq_true.mp check) n hlt
  rcases of_decide_eq_true he with hexc | ⟨hltp,hp,hq,hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hexc.resolve_left hn.ne'
  · replace hp := prime_check hp
    replace hq := prime_check hq
    obtain ⟨hd,hd'⟩ := pair_of_carry hltp hp hq (by
      rcases hc with h | h
      · exact ⟨1, by decide, by simpa using h⟩
      · exact ⟨2, by decide, h⟩)
    exact (hno ⟨_, _, hp, hq, by omega, hd, hd', by omega⟩).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma finite_range (n : ℕ) (hn : 0 < n) (hlt : n < 1024)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2*n) n ∧
      q ∣ Nat.choose (2*n) n ∧ p + q = 2*n) :
    n ∈ ({1, 2, 3, 4, 6, 10, 15, 26, 28, 64} : Set ℕ) := by
  refine verify_table [
    0, 0, 0, 0, 0, 3, 0, 3, 3, 5, 0, 3, 7, 7, 5, 0, 3, 3, 5, 7,
    3, 5, 13, 3, 5, 3, 0, 7, 0, 5, 7, 19, 3, 5, 7, 3, 13, 7, 3, 5,
    7, 3, 5, 3, 5, 7, 13, 5, 7, 19, 3, 13, 3, 3, 5, 7, 3, 31, 37, 5,
    7, 13, 11, 13, 0, 3, 5, 7, 5, 7, 3, 3, 5, 19, 11, 11, 13, 3, 5, 7,
    3, 11, 7, 3, 5, 7, 23, 7, 3, 5, 7, 19, 3, 5, 7, 11, 11, 3, 3, 5,
    37, 3, 7, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 7, 5,
    11, 13, 3, 5, 7, 71, 13, 13, 5, 7, 19, 11, 7, 3, 5, 7, 73, 3, 5, 7,
    3, 5, 3, 3, 5, 7, 41, 13, 13, 5, 17, 19, 11, 13, 31, 3, 41, 43, 3, 5,
    3, 11, 11, 13, 11, 13, 19, 3, 5, 61, 3, 5, 7, 29, 11, 37, 3, 7, 3, 5,
    7, 13, 11, 7, 19, 3, 19, 7, 3, 5, 7, 3, 5, 7, 5, 7, 3, 5, 17, 19,
    3, 19, 7, 5, 11, 13, 3, 13, 7, 17, 11, 43, 3, 5, 7, 11, 11, 13, 3, 5,
    19, 3, 5, 3, 5, 7, 19, 11, 7, 19, 3, 13, 3, 3, 5, 7, 11, 7, 19, 11,
    17, 3, 5, 7, 31, 3, 5, 31, 5, 7, 37, 3, 17, 19, 5, 19, 13, 53, 7, 19,
    11, 13, 67, 3, 5, 7, 23, 13, 13, 17, 17, 19, 3, 5, 7, 3, 29, 7, 47, 17,
    13, 41, 7, 19, 5, 7, 3, 3, 5, 7, 3, 5, 7, 23, 11, 3, 5, 23, 19, 5,
    7, 31, 3, 5, 31, 3, 11, 7, 3, 5, 13, 3, 7, 7, 11, 11, 13, 3, 5, 7,
    23, 11, 3, 3, 5, 7, 11, 7, 13, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5,
    3, 5, 7, 43, 5, 13, 19, 3, 5, 7, 17, 11, 61, 5, 7, 19, 3, 23, 73, 41,
    11, 13, 23, 7, 37, 3, 5, 43, 3, 5, 7, 3, 5, 7, 5, 7, 13, 3, 5, 7,
    3, 11, 7, 5, 7, 13, 3, 13, 7, 5, 7, 31, 11, 29, 19, 3, 5, 7, 23, 29,
    13, 29, 17, 37, 11, 23, 61, 3, 5, 61, 23, 13, 3, 3, 5, 19, 3, 5, 7, 17,
    17, 3, 5, 7, 61, 11, 13, 31, 3, 5, 3, 3, 7, 7, 5, 7, 13, 11, 13, 67,
    3, 5, 97, 3, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 29, 3, 5, 7,
    13, 3, 13, 43, 17, 11, 3, 5, 7, 19, 3, 5, 7, 5, 7, 3, 11, 7, 37, 5,
    7, 103, 11, 13, 31, 3, 19, 7, 5, 7, 13, 5, 13, 3, 5, 7, 73, 3, 5, 31,
    3, 11, 7, 23, 11, 13, 3, 17, 7, 5, 7, 3, 3, 5, 31, 11, 11, 13, 3, 5,
    7, 3, 5, 7, 17, 11, 19, 3, 5, 7, 29, 13, 13, 3, 5, 7, 3, 11, 7, 17,
    17, 13, 23, 17, 19, 3, 5, 3, 3, 5, 7, 11, 7, 13, 5, 13, 3, 11, 7, 31,
    3, 19, 31, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 53, 29, 31, 3, 5,
    7, 11, 11, 3, 5, 7, 19, 3, 5, 61, 17, 11, 3, 5, 7, 19, 5, 13, 43, 5,
    7, 31, 3, 5, 79, 17, 19, 13, 3, 5, 3, 29, 11, 13, 5, 7, 19, 3, 5, 7,
    3, 5, 7, 17, 11, 13, 3, 17, 7, 29, 29, 13, 71, 7, 19, 11, 13, 43, 17, 19,
    31, 3, 5, 7, 5, 11, 3, 3, 5, 7, 3, 13, 13, 3, 5, 3, 11, 7, 13, 11,
    13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 29, 29, 31, 53, 29, 31,
    41, 41, 3, 5, 7, 43, 11, 13, 79, 5, 7, 79, 3, 5, 139, 17, 11, 13, 29, 31,
    19, 3, 23, 79, 47, 11, 31, 107, 17, 19, 11, 13, 43, 3, 5, 7, 3, 5, 3, 5,
    7, 19, 5, 7, 67, 3, 13, 3, 3, 5, 7, 3, 11, 7, 17, 11, 13, 3, 5, 7,
    29, 29, 31, 3, 5, 3, 3, 5, 7, 5, 13, 13, 17, 7, 19, 11, 19, 31, 5, 19,
    31, 29, 13, 3, 5, 7, 43, 3, 5, 7, 17, 19, 13, 3, 5, 7, 3, 11, 7, 5,
    7, 3, 53, 7, 37, 3, 13, 31, 5, 7, 13, 3, 5, 19, 5, 7, 13, 11, 13, 31,
    3, 23, 7, 5, 7, 13, 3, 13, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 17, 11,
    13, 5, 7, 37, 11, 13, 31, 17, 19, 31, 3, 53, 7, 3, 5, 3, 3, 7, 7, 11,
    11, 13, 17, 17, 31, 23, 23, 31, 3, 5, 31, 3, 7, 7, 11, 11, 13, 17, 7, 97,
    23, 23, 3, 3, 5, 7, 11, 11, 13, 5, 7, 19, 3, 5, 7, 3, 11, 7, 3, 5,
    7, 3, 17, 13, 47, 23, 19, 41, 23, 19, 3, 5, 31, 3, 5, 7, 3, 5, 37, 11,
    11, 43, 3, 5, 19, 23, 23, 3, 5, 7, 19, 11, 23, 37, 5, 7, 31, 3, 5, 7,
    29, 11, 13, 23, 37, 3, 29, 7, 67, 11, 13, 31, 3, 5, 37, 3, 11, 7, 3, 5,
    13, 3, 5, 7, 11, 11, 13, 5, 17, 19, 11, 13, 3, 5, 19, 31, 11, 7, 37, 5,
    7, 43, 11, 13, 61, 17, 19, 61, 3, 5, 7, 41, 13, 13, 41, 19, 19, 3, 5, 7,
    29, 13, 13, 17, 17, 19, 23, 23, 3, 5, 31, 31, 5, 7, 37, 3, 5, 43, 3, 5,
    7, 3, 17, 13, 5, 7, 13, 3, 5, 7, 3, 11, 7, 23, 17, 3, 3, 5, 7, 11,
    11, 13, 5, 7] ?_ n hn ?_ hno
  · decide +kernel
  · exact hlt

/-- Exact parity identity on an arbitrary set of sifted complements. -/
lemma parity_identity (n : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, 1 < 2*n-p ∧ 2*n-p < (2*n-p).minFac ^ 3) :
    (∑ p ∈ S, liouville (2*n-p)) =
      (S.card : ℤ) - 2 * ((S.filter fun p => (2*n-p).Prime).card : ℤ) := by
  calc
    _ = ∑ p ∈ S, ((1 : ℤ) - 2 * (if (2*n-p).Prime then 1 else 0)) := by
      refine sum_congr rfl fun p hp => ?_
      by_cases h : (2*n-p).Prime
      · rw [if_pos h, liouville_prime h]
        norm_num
      · rw [if_neg h, (prime_or_liouville_eq_one (hs p hp).1 (hs p hp).2).resolve_left h]
        norm_num
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp

/-- Count actual unordered witness pairs by their smaller prime. -/
theorem many_pairs (hlower : H1) (hbias : H2) (n : ℕ) (hn : 1024 ≤ n)
    (miss : ∀ p : ℕ, p.Prime → p^2 ≤ 2*n → p ≤ 2 * (n % p) → ¬ (2*n-p).Prime) :
    n ≤ (Nat.log 2 n + 1)^2 * (3 * ((range n).filter fun p =>
      p.Prime ∧ (2*n-p).Prime ∧ p ∣ Nat.choose (2*n) n ∧
        2*n-p ∣ Nat.choose (2*n) n).card) := by
  let S := (range n).filter fun p => p.Prime ∧ 2*n < p^2 ∧ p ≤ 2*(n%p) ∧
    2*n-p < (2*n-p).minFac ^ 3
  have hb : 3 * (∑ p ∈ S, liouville (2*n-p)) ≤ (S.card : ℤ) := hbias n hn miss
  have hs : ∀ p ∈ S, 1 < 2*n-p ∧ 2*n-p < (2*n-p).minFac ^ 3 := by
    intro p hp
    obtain ⟨hr, _, _, _, h⟩ := mem_filter.mp hp
    have := mem_range.mp hr
    exact ⟨by omega, h⟩
  rw [parity_identity n S hs] at hb
  have hthird : S.card ≤ 3 * (S.filter fun p => (2*n-p).Prime).card := by omega
  refine (hlower n hn miss).trans (Nat.mul_le_mul_left _ (hthird.trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))))
  intro p hp
  obtain ⟨hmem, hq⟩ := mem_filter.mp hp
  obtain ⟨hr, hprime, _, hc, _⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨hr, hprime, hq, pair_of_carry (mem_range.mp hr)
    hprime hq ⟨1, by decide, by simpa using hc⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a070542_R1.H2 := by
  rintro h1 h2 n ⟨hn, hno⟩
  by_cases h : n < 1024
  · exact finite_range n hn h hno
  have miss : ∀ p : ℕ, p.Prime → p^2 ≤ 2*n → p ≤ 2 * (n % p) → ¬ (2*n-p).Prime := by
    intro p hp hs hc hq
    have hlt : p < n := by nlinarith
    obtain ⟨hd, hd'⟩ := pair_of_carry hlt hp hq ⟨1, by decide, by simpa using hc⟩
    exact hno ⟨p, 2*n-p, hp, hq, by omega, hd, hd', by omega⟩
  have hcount := many_pairs h1 h2 n (by omega) miss
  exfalso
  have hempty : ((range n).filter fun p =>
      p.Prime ∧ (2*n-p).Prime ∧ p ∣ Nat.choose (2*n) n ∧
        2*n-p ∣ Nat.choose (2*n) n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hr, hprime, hq, hd, hd'⟩ := mem_filter.mp hp
    have := mem_range.mp hr
    exact hno ⟨p, 2*n-p, hprime, hq, by omega, hd, hd', by omega⟩
  rw [hempty, card_empty, mul_zero, mul_zero] at hcount
  omega

end OMA.R_oeis_a070542_R1_H2_R2
