import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2
-- Credit: @SeokhunEom

/-!
A growth condition on whole orbits and a separate question about
finite systems of polynomial equations in primes.

The first hypothesis asks for an arbitrarily small ratio to the fifth
power of the index. The second asks for a sublinear list of signed
differences meeting all chains of a fixed length. The latter question
does not involve the divisor function or iteration.

For a fixed pair of differences (h,k), a suitable signed divisor of
  (1-k)(h^2-h+1)^2-(2h-1)^2
recovers the starting value. The two square factors have different
prime roots congruent to 2 modulo 3. This keeps the displayed integer
nonzero. A divisor bound therefore turns the list into fewer than N
possible starting values at scale N.

A slow block below N^5 cannot have a divisor in (1,N]. Consecutive
terms in such a block must have the form a*r^2 with a and r distinct
primes. In particular, a fourth-degree square is impossible since its
successor would be even. Blocking around a first low record for the
quintic ratio now forces more visits to the list than strict increase
allows. See quintic_floor for the conditional lower bound.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- The ratio x(j) / j^5 has infimum zero on the positive indices. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    ∀ C : ℕ, ∃ j : ℕ, C * x j < j^5

/-- A small set of pairs of differences meets every chain of a fixed
length in the indicated boxes. This only involves finite systems of
polynomial equations in prime numbers. -/
def H2 : Prop :=
  ∃ L d N₀ : ℕ, 0 < L ∧ 0 < d ∧ ∀ N ≥ N₀, ∃ S : Finset (ℤ × ℤ),
    S.card^(d+1) ≤ N^d ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, ((r (i+1):ℤ)-r i, (a (i+1):ℤ)-a i) ∈ S

-- The normal form was also used in the square-entry reduction by the same author.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262203
theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega


theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega


theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

/- Two consecutive terms with no small divisor force a prime times a prime square below the fifth power cutoff. -/

lemma step_formula {a r : ℕ} (pa : a.Prime) (pr : r.Prime) (cp : a.Coprime r) :
    σ 1 (a*r^2) = (a+1)*(r^2+r+1) := by
  have aa : σ 1 a = a+1 := by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (a^1) = ∑ k ∈ range (1+1), a^k from sigma_one_apply_prime_pow pa)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right 2),aa,
    sigma_one_apply_prime_pow pr]
  simp [sum_range_succ]
  ring

lemma prime_root {n N a r : ℕ} (cap : n ≤ N^5) (na : N<a) (rg : 1<r)
    (large : ∀ q : ℕ, 1<q → q ∣ n → N<q) (e : n=a*r^2) : r.Prime := by
  by_contra bad
  obtain ⟨q,⟨s,h⟩,qg,qs⟩ := Nat.exists_dvd_of_not_prime2 rg bad
  have sg : 1<s := by
    by_contra! small
    have := Nat.mul_le_mul_left q small
    omega
  have rd : r∣n := by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self r (by decide)) _
  have nq := large q qg ((show q ∣ r from ⟨s,h⟩).trans rd)
  have ns := large s sg ((show s ∣ r from ⟨q,h.trans (mul_comm _ _)⟩).trans rd)
  have rp : N^2 < r := by rw [sq,h]; exact Nat.mul_lt_mul_of_lt_of_lt nq ns
  have l := Nat.mul_lt_mul_of_lt_of_lt na (Nat.pow_lt_pow_left rp (by decide : 2≠0))
  rw [e] at cap
  rw [← pow_mul,←pow_succ'] at l
  exact (Nat.not_lt_of_le cap) l

lemma prime_pair {n N : ℕ} (np : 3 ≤ N) (ng : 1<n) (cap : n ≤ N^5)
    (curr : ∀ a b : ℕ, n = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (nxt : ∀ a b : ℕ, σ 1 n-1 = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ¬ Squarefree n) (large : ∀ q : ℕ, 1<q → q∣n → N<q)
    (odd : ¬ 2 ∣ σ 1 n-1) :
    ∃ a r : ℕ, a.Prime ∧ r.Prime ∧ a≠r ∧ a%12=1 ∧ r%3=2 ∧
      N<a ∧ N<r ∧ n=a*r^2 := by
  have nz : n≠0 := by omega
  have nonsq : ¬ IsSquare n := by
    rintro ⟨t,ht⟩
    rw [←sq] at ht
    have tp : 0<t := Nat.pos_of_ne_zero (by intro z; simp [z] at ht; omega)
    rw [ht] at odd
    exact odd (even_iff_two_dvd.mp (even_step_square tp))
  obtain ⟨a,e,r,pa,ar,er,cp,eq,_,oe⟩ := normal_form nz curr nxt nonsq
  have ep := oe.pos
  have na := large a pa.one_lt (by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self a ep.ne') _)
  have ee : e=1 := by
    by_contra ne
    have d : 5≤e := by omega
    have w : N^5<a^e := (Nat.pow_lt_pow_left na (by decide : 5≠0)).trans_le
      (Nat.pow_le_pow_right pa.pos d)
    have rp : 0<r := Nat.pos_of_ne_zero (by intro z; simp [z] at eq; omega)
    have := w.trans_le (Nat.le_mul_of_pos_right _ (pow_pos rp 2))
    omega
  rw [ee,pow_one] at eq
  have rg : 1<r := by
    by_contra! bad
    interval_cases r
    · simp at eq; omega
    · simp at eq; exact ns (eq.symm ▸ pa.squarefree)
  have pr := prime_root cap na rg large eq
  have nr := large r rg (by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  have ne : a≠r := fun h => pa.coprime_iff_not_dvd.mp cp (h ▸ dvd_refl _)
  refine ⟨a,r,pa,pr,ne,ar,?_,na,nr,eq⟩
  have nt : ¬3∣r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h
    omega
  by_contra b
  have m : r%3=1 := by omega
  apply no_three nz nxt
  rw [eq,step_formula pa pr cp]
  apply dvd_mul_of_dvd_right
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (r^2) r,Nat.pow_mod,m]

/- For each pair of signed offsets a nonzero resultant gives a short list of sources. -/

namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · rw [filter_singleton, if_pos hsmall, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · rw [filter_singleton, if_neg hsmall, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting


private theorem identity {a r h k : ℤ}
    (e : a*((2*h-1)*r+h^2-1)=r^2+r-k*(r+h)^2) : ((2*h-1)*r+h^2-1) ∣ ((1-k)*(h^2-h+1)^2-(2*h-1)^2) := by
  refine ⟨(2*h-1)^2*a-(1-k)*((2*h-1)*r+h^2-1)+2*(1-k)*(h^2-1)-(1-2*k*h)*(2*h-1),?_⟩
  linear_combination -(2*h-1)^2*e

private theorem nonzero (h k : ℤ) (far : 3 ≤ |h|) : ((1-k)*(h^2-h+1)^2-(2*h-1)^2)≠0 := by
  have sep : |2*h-1| < h^2-h+1 := by
    rw [abs_lt]
    rcases le_total 0 h with pos|neg
    · rw [abs_of_nonneg pos] at far
      constructor <;> nlinarith only [mul_nonneg (show 0 ≤ h-3 by omega) pos,far]
    · rw [abs_of_nonpos neg] at far
      constructor <;> nlinarith only [mul_nonneg (show 0 ≤  -h-3 by omega) (show 0 ≤  -h by omega),far]
  have pos : 0 < (2*h-1)^2 := sq_pos_of_ne_zero (by omega)
  have big : (2*h-1)^2 < (h^2-h+1)^2 := by
    have p := mul_self_lt_mul_self (abs_nonneg (2*h-1)) sep
    simpa only [←sq, sq_abs] using p
  intro z
  by_cases lk : k ≤ 0
  · have q := mul_le_mul_of_nonneg_right (show 1 ≤ 1-k by omega) (sq_nonneg (h^2-h+1))
    nlinarith only [z,q,big]
  · have q := mul_nonpos_of_nonpos_of_nonneg (show 1-k ≤ 0 by omega) (sq_nonneg (h^2-h+1))
    nlinarith only [z,q,pos]

private theorem triangle (a b : ℤ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a 0 b

lemma resBound {h k : ℤ} (far : 3 ≤ |h|) :
    |((1-k)*(h^2-h+1)^2-(2*h-1)^2)| ≤ 5*(1+|k|)*|h|^4 := by
  let H := |h|
  let K := 1+|k|
  let Q := h^2-h+1
  let L := 2*h-1
  have hp : 3 ≤ H := far
  have kp : 1 ≤ K := by dsimp [K]; have := abs_nonneg k; omega
  have hh : h^2=H^2 := (sq_abs h).symm
  have hs : H*3 ≤ H^2 := by nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤H by omega)]
  have q : |Q| ≤ 2*H^2 := by
    apply abs_le.mpr; dsimp [Q]
    have a : -H ≤ h := neg_abs_le h
    have b : h ≤ H := le_abs_self h
    constructor <;> nlinarith only [a,b,hh,hs,hp]
  have l : |L| ≤ 3*H := by
    apply abs_le.mpr; dsimp [L]
    have a : -H ≤ h := neg_abs_le h
    have b : h ≤ H := le_abs_self h
    constructor <;> omega
  have k1 : |1-k| ≤ K := by simpa [K] using triangle 1 k
  have useq := mul_self_le_mul_self (abs_nonneg Q) q
  have usel := mul_self_le_mul_self (abs_nonneg L) l
  have main : |(1-k)*Q^2| ≤ K*(4*H^4) := by
    rw [abs_mul,abs_pow]; apply mul_le_mul k1 _ (by positivity) (by omega)
    nlinarith only [useq]
  have extra : |L^2| ≤ 9*H^2 := by rw [abs_pow]; nlinarith only [usel]
  have nine : 9 ≤ H^2 := by nlinarith only [hs,hp]
  have cap : 9*H^2 ≤ K*H^4 := by
    have a := mul_le_mul_of_nonneg_right nine (sq_nonneg H)
    have b := mul_le_mul_of_nonneg_right kp (show 0≤H^4 by positivity)
    nlinarith only [a,b]
  have raw := triangle ((1-k)*Q^2) (L^2)
  change |(1-k)*Q^2-L^2| ≤ 5*K*H^4
  nlinarith only [raw,main,extra,cap]


lemma offset_range {N a r b s : ℕ} (pa : a.Prime) (pr : r.Prime) (ne : a≠r)
    (rr : r%3=2) (sr : s%3=2) (u : a*r^2≤N^5) (v : b*s^2≤N^5) (bp : 0<b)
    (eq : b*s^2+1=(a+1)*(r^2+r+1)) :
    3≤|(s:ℤ)-r| ∧ |(s:ℤ)-r|≤(N:ℤ)^5 ∧ |(b:ℤ)-a|≤(N:ℤ)^5 := by
  have rs : r≠s := by
    intro e
    rw [←e] at eq
    have dv : r∣a := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h := congrArg (fun n : ℕ => (n:ZMod r)) eq
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination -h
    exact ne ((Nat.prime_dvd_prime_iff_eq pr pa).mp dv).symm
  have rp := pr.pos
  have sp : 0<s := by omega
  have rn := (Nat.le_self_pow (by decide : 2≠0) r).trans
    ((Nat.le_mul_of_pos_left _ pa.pos).trans u)
  have sn := (Nat.le_self_pow (by decide : 2≠0) s).trans
    ((Nat.le_mul_of_pos_left _ bp).trans v)
  have an := (Nat.le_mul_of_pos_right _ (pow_pos rp 2)).trans u
  have bn := (Nat.le_mul_of_pos_right _ (pow_pos sp 2)).trans v
  have nn : (N:ℤ)^5 = ↑(N^5) := by push_cast; rfl
  rw [nn]
  refine ⟨?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · rcases le_total (r:ℤ) s with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
  all_goals constructor <;> omega

lemma offset_sources {C w N : ℕ} (bound : ∀ m : ℕ, m.divisors.card ^ w ≤ C*m)
    (p : 0<w) (np : 0<N) (v : ℤ × ℤ) :
    ∃ T : Finset ℕ, T.card ^ w ≤ 2^w*C*10*N^25 ∧
      ∀ a r b s : ℕ, a.Prime → r.Prime → a ≠ r → r%3=2 → s%3=2 →
        a*r^2 ≤ N^5 → b*s^2 ≤ N^5 → 0<a → 0<b →
        b*s^2+1=(a+1)*(r^2+r+1) →
        ((s:ℤ)-r,(b:ℤ)-a)=v → a*r^2∈T := by
  obtain ⟨h,k⟩ := v
  by_cases ok : 3≤|h| ∧ |h|≤(N:ℤ)^5 ∧ |k|≤(N:ℤ)^5
  case neg =>
    refine ⟨∅, by simp [p.ne'], ?_⟩
    rintro a r b s pa pr ne rr sr u v _ bp eq e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (ok (offset_range pa pr ne rr sr u v bp eq)).elim
  let R := (1-k)*(h^2-h+1)^2-(2*h-1)^2
  have nz : R≠0 := nonzero h k ok.1
  have cap : R.natAbs≤10*N^25 := by
    have lo : (1:ℤ)≤(N:ℤ)^5 := by exact_mod_cast (Nat.one_le_pow 5 N np)
    have q : |R| ≤ 10*(N:ℤ)^25 := by
      calc
        _ ≤ 5*(1+|k|)*|h|^4 := resBound ok.1
        _ ≤ 5*((N:ℤ)^5+N^5)*((N:ℤ)^5)^4 := by
          have u := ok.2.1
          have t := ok.2.2
          gcongr
        _ = _ := by ring
    exact_mod_cast (show (R.natAbs:ℤ) ≤ 10*(N:ℤ)^25 by simpa using q)
  let src (d : ℤ) : ℕ :=
    let r := (d-h^2+1)/(2*h-1)
    let a := (r^2+r-k*(r+h)^2)/d
    a.toNat*r.toNat^2
  let D := R.natAbs.divisors
  let T := D.image (fun (d:ℕ) => src d) ∪ D.image (fun (d:ℕ) => src (-(d:ℤ)))
  refine ⟨T, ?_, ?_⟩
  · have t : T.card ≤ 2*D.card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    apply (Nat.pow_le_pow_left t w).trans
    rw [mul_pow]
    have f : D.card^w ≤ C*(10*N^25) := (bound _).trans (Nat.mul_le_mul_left _ cap)
    exact (Nat.mul_le_mul_left _ f).trans (le_of_eq (by ring))
  intro a r b s _ _ _ _ _ _ _ _ _ eq e
  obtain ⟨dh,dk⟩ := Prod.mk.inj e
  have l : (b:ℤ)*s^2+1=(a+1)*(r^2+(r:ℤ)+1) := by exact_mod_cast eq
  let d := (2*h-1)*(r:ℤ)+h^2-1
  have f : (a:ℤ)*d=(r:ℤ)^2+r-k*(r+h)^2 := by
    unfold d
    rw [←dh,←dk]
    linear_combination l
  have dvd : d∣R := identity f
  have dn : d≠0 := fun z => nz (zero_dvd_iff.mp (z ▸ dvd))
  have md : d.natAbs∈D := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr dvd,Int.natAbs_ne_zero.mpr nz⟩
  have val : src d=a*r^2 := by
    have w : d-h^2+1=(2*h-1)*r := by unfold d; ring
    simp only [src,w,Int.mul_ediv_cancel_left _ (by omega : 2*h-1≠0),
      ←f,Int.mul_ediv_cancel _ dn,Int.toNat_natCast]
  apply mem_union.mpr
  rcases Int.natAbs_eq d with e|e
  · exact Or.inl (mem_image.mpr ⟨d.natAbs,md,by rw [←e,val]⟩)
  · exact Or.inr (mem_image.mpr ⟨d.natAbs,md,by rw [←e,val]⟩)

/- Replace a sublinear list of displacements by fewer than N sources that meet all the same chains. -/

theorem thin_sources (d : ℕ) :
    ∃ A : ℕ, ∀ N ≥ A, ∀ S : Finset (ℤ × ℤ), S.card^(d+1) ≤ N^d →
      ∃ T : Finset ℕ, T.card < N ∧
      ∀ a r b s : ℕ, a.Prime → r.Prime → a ≠ r → r%3=2 → s%3=2 →
        a*r^2 ≤ N^5 → b*s^2 ≤ N^5 → 0<a → 0<b →
        b*s^2+1=(a+1)*(r^2+r+1) →
        ((s:ℤ)-r,(b:ℤ)-a)∈S → a*r^2∈T := by
  let w := 30 * (d+1)
  have wp : 1 ≤ w := by unfold w; omega
  obtain ⟨C,_,bound⟩ := FactorCounting.exists_card_divisors_pow_le wp
  let B := 2^w*C*10
  refine ⟨B+1, ?_⟩
  intro N hN S ss
  have np : 0<N := by omega
  choose T small cover using offset_sources bound wp np
  refine ⟨S.biUnion T,?_,?_⟩
  · rcases S.eq_empty_or_nonempty with e|f
    · simp [e,np]
    obtain ⟨v,_,high⟩ := S.exists_max_image (fun k => (T k).card) f
    have c : (S.biUnion T).card ≤ S.card * (T v).card := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (g:=fun _ => (T v).card) high
    apply lt_of_le_of_lt c
    have k : S.card^w ≤ N^(30*d) := by
      rw [show w=(d+1)*30 by unfold w; ring, pow_mul,mul_comm 30 d,pow_mul]
      exact Nat.pow_le_pow_left ss 30
    have l : (T v).card^w < N^30 := by
      have b : B < N^5 := (show B<N from hN).trans_le (Nat.le_self_pow (by decide) _)
      apply (small v).trans_lt
      exact (Nat.mul_lt_mul_of_pos_right b (pow_pos np 25)).trans_eq (by rw [←pow_add])
    have z : (S.card*(T v).card)^w < N^w := by
      rw [mul_pow]
      apply (Nat.mul_le_mul_right _ k).trans_lt
      exact (Nat.mul_lt_mul_of_pos_left l (pow_pos np _)).trans_eq
        (by rw [←pow_add,show w=30*d+30 by unfold w; ring])
    exact lt_of_not_ge (fun ge => z.not_ge (Nat.pow_le_pow_left ge w))
  intro a r b s pa pr ne rr sr u v ap bp e mem
  exact mem_biUnion.mpr ⟨_,mem,cover _ a r b s pa pr ne rr sr u v ap bp e rfl⟩

lemma chain_sources (h : H2) :
    ∃ L A : ℕ, 0<L ∧ ∀ N ≥ A, ∃ T : Finset ℕ, T.card<N ∧
      ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, a i * r i^2 ∈ T := by
  obtain ⟨L,d,N₀,lp,_,chains⟩ := h
  obtain ⟨A,counts⟩ := thin_sources d
  refine ⟨L,A+N₀,lp,?_⟩
  intro N hN
  obtain ⟨S,ss,hit⟩ := chains N (by omega)
  obtain ⟨T,ts,cover⟩ := counts N (by omega) S ss
  refine ⟨T,ts,?_⟩
  intro a r rows eq
  obtain ⟨i,hi,off⟩ := hit a r rows eq
  obtain ⟨pa,pr,ne,_,rr,_,_,u⟩ := rows i hi.le
  obtain ⟨pb,_,_,_,sr,_,_,v⟩ := rows (i+1) hi
  exact ⟨i,hi,cover _ _ _ _ pa pr ne rr sr u v pa.pos pb.pos (eq i hi) off⟩

/- A slow block has a polynomial chain. The extra step at its end excludes a terminal square. -/

lemma gain_of_dvd {x y q : ℕ} (xp : 1 < x) (xy : x<y) (st : y+1=σ 1 x)
    (ql : 1 < q) (dvd : q∣x) : x ≤ q*(y-x) := by
  obtain ⟨d,eq⟩ := dvd
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have lt : d<x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right ql dp
  suffices d≤y-x from eq.le.trans (Nat.mul_le_mul_left _ this)
  by_cases one : d=1
  · omega
  have sub : ({1,d,x} : Finset ℕ) ⊆ x.divisors := by
    have dvd : d∣x := by rw [eq]; exact dvd_mul_left _ _
    simp [insert_subset_iff,Nat.mem_divisors,dvd,show x≠0 by omega]
  have l := sum_le_sum_of_subset (f:=id) sub
  simp [Ne.symm one,show 1≠x by omega,lt.ne,←sigma_one_apply] at l
  omega

lemma short_chain {x : ℕ → ℕ} {N L b : ℕ} (np : 3≤N)
    (mono : StrictMono x) (pos : ∀ i, 1 < x i) (st : ∀ i, x (i+1)+1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ∀ i, ¬ Squarefree (x i))
    (cap : x (b+(L+2))≤N^5) (slow : N*(x (b+(L+2))-x b)<x b) :
    ∃ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) ∧
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) ∧
      (∀ i ≤ L, x (b+i) = a i * r i^2) := by
  have step (i : ℕ) : σ 1 (x i)-1 = x (i+1) := by rw [←st,Nat.add_sub_cancel]
  have large (i : ℕ) (hi : i≤L+1) (q : ℕ) (hq : 1<q) (dvd : q∣x (b+i)) :
      N<q := by
    by_contra! small
    have u := mono.monotone (show b ≤ b+i by omega)
    have v := mono.monotone (show (b+i).succ ≤ b+(L+2) by omega)
    have g := gain_of_dvd (pos _) (mono (Nat.lt_succ_self _)) (st _) hq dvd
    exact slow.not_ge (u.trans (g.trans (Nat.mul_le_mul small (by omega))))
  have pairs (i : ℕ) : ∃ a r : ℕ, i≤L →
      a.Prime ∧ r.Prime ∧ a≠r ∧ a%12=1 ∧ r%3=2 ∧
        N<a ∧ N<r ∧ x (b+i) = a*r^2 := by
    by_cases h : i≤L
    · have e := prime_pair np (pos (b+i))
        ((mono.monotone (by omega : b+i ≤ b+(L+2))).trans cap) (ok _)
        (by rw [step]; exact ok _) (ns _) (large _ (by omega))
        (by rw [step,add_assoc]; intro d; have := large (i+1) (by omega) 2 (by decide) d; omega)
      obtain ⟨a,r,t⟩ := e
      exact ⟨a,r,fun _ => t⟩
    exact ⟨0,0,fun e => (h e).elim⟩
  choose a r row using pairs
  refine ⟨a,r,?_,?_,fun i hi => (row i hi).2.2.2.2.2.2.2⟩
  · intro i hi
    obtain ⟨pa,pr,ne,res,rr,na,nr,e⟩ := row i hi
    exact ⟨pa,pr,ne,res,rr,na,nr,e ▸ (mono.monotone (by omega : b+i≤b+(L+2))).trans cap⟩
  intro i hi
  obtain ⟨pa,pr,ne,_,_,_,_,e⟩ := row i hi.le
  have cp := pa.coprime_iff_not_dvd.mpr fun h => ne ((Nat.prime_dvd_prime_iff_eq pa pr).mp h)
  have f := (row (i+1) hi).2.2.2.2.2.2.2
  rw [←f,←add_assoc,st,e,step_formula pa pr cp]

lemma meet_or_jump {x : ℕ → ℕ} {N L b : ℕ} {T : Finset ℕ} (np : 3≤N)
    (mono : StrictMono x) (pos : ∀ i, 1 < x i) (st : ∀ i, x (i+1)+1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ∀ i, ¬ Squarefree (x i))
    (hit : ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, a i * r i^2 ∈ T)
    (cap : x (b+(L+2))≤N^5) :
    (∃ i<L+2, x (b+i)∈T) ∨ x b ≤ N*(x (b+(L+2))-x b) := by
  by_cases h : x b ≤ N*(x (b+(L+2))-x b)
  · exact Or.inr h
  obtain ⟨a,r,rows,links,vals⟩ := short_chain np mono pos st ok ns cap (lt_of_not_ge h)
  obtain ⟨i,hi,t⟩ := hit a r rows links
  exact Or.inl ⟨i,by omega,by rw [vals i hi.le]; exact t⟩

/- Blocking and monotonicity force a factor of 1024 growth on the second half of a long slow interval. -/

theorem many_blocks {x : ℕ → ℕ} {b D N M : ℕ} {T : Finset ℕ}
    (mono : StrictMono x) (ts : T.card<N)
    (hit : ∀ j < M, (∃ i<D, x (b+D*j+i)∈T) ∨ x (b+D*j) ≤ N*(x (b+D*j+D)-x (b+D*j))) :
    (M-N)*x b ≤ N*(x (b+D*M)-x b) := by
  let y (j : ℕ) := x (b+D*j)
  have ym : Monotone y := fun i j h => mono.monotone (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  let P (j : ℕ) := N*(y (j+1)-y j)<x b
  let S := (range M).filter P
  have small (j : ℕ) (hj : j∈S) : ∃ i<D, x (b+D*j+i)∈T := by
    obtain ⟨u,v⟩ := mem_filter.mp hj
    apply (hit j (mem_range.mp u)).resolve_right
    intro h
    dsimp [P,y] at v
    rw [Nat.mul_succ,←Nat.add_assoc] at v
    exact v.not_ge ((mono.monotone (Nat.le_add_right _ _)).trans h)
  choose! g hg using small
  have order {i j : ℕ} (hi : i∈S) (ij : i<j) : b+D*i+g i < b+D*j+g j := by
    have u := (hg i hi).1
    have l := Nat.mul_le_mul_left D (show i+1≤j from ij)
    rw [Nat.mul_succ] at l
    omega
  have sc : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun j => x (b+D*j+g j))
    · exact fun j hj => (hg j hj).2
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((mono (order hi h)).ne eq).elim
    · exact h
    · exact ((mono (order hj h)).ne eq.symm).elim
  let U := (range M).filter (fun j => ¬ P j)
  have c : S.card+U.card=M := (card_filter_add_card_filter_not (s:=range M) P).trans (card_range M)
  have u : M-N ≤ U.card := by omega
  have lower : ∑ _i ∈ U, x b ≤ ∑ i ∈ U, N*(y (i+1)-y i) := by
    exact sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at lower
  apply ((Nat.mul_le_mul_right _ u).trans lower).trans
  apply (sum_le_sum_of_subset (filter_subset _ (range M))).trans
  rw [←Finset.mul_sum, sum_range_tsub ym]
  simp [y]

lemma growth_test {x : ℕ → ℕ} {N L : ℕ} {T : Finset ℕ} (np : 3≤N)
    (mono : StrictMono x) (pos : ∀ i, 1 < x i) (st : ∀ i, x (i+1)+1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ∀ i, ¬ Squarefree (x i))
    (ts : T.card<N)
    (hit : ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, a i * r i^2 ∈ T)
    (b : ℕ) (size : b=(L+2)*(2048*N))
    (cap : x (b+b) ≤ N^5) : 1024*x b ≤ x (b+b) := by
  have h (j : ℕ) (hj : j < 2048*N) :
      (∃ i<L+2, x (b+(L+2)*j+i)∈T) ∨
      x (b+(L+2)*j) ≤ N*(x (b+(L+2)*j+(L+2))-x (b+(L+2)*j)) := by
    apply meet_or_jump np mono pos st ok ns hit
    apply le_trans _ cap
    apply mono.monotone
    have p := Nat.mul_le_mul_left (L+2) (show j+1 ≤ 2048*N from hj)
    rw [Nat.mul_succ,← size] at p
    omega
  have a := many_blocks mono ts h
  rw [←size,show 2048*N-N=N*2047 by omega,mul_assoc] at a
  have q := Nat.le_of_mul_le_mul_left a (by omega : 0<N)
  have := mono.monotone (show b≤b+b by omega)
  omega

/- A first record for the quintic ratio supplies the contradicting interval. -/

lemma record_interval {x : ℕ → ℕ} (pos : ∀ i, 1 < x i) (mono : StrictMono x)
    (low : ∀ C : ℕ, ∃ j : ℕ, C*x j < j^5) (L A : ℕ) :
    ∃ N b : ℕ, A≤N ∧ 3≤N ∧ b=(L+2)*(2048*N) ∧
      x (b+b) ≤ N^5 ∧ x (b+b)<1024*x b := by
  let D := 4096*(L+2)
  let U := D*(A+4)
  have dp : 0<D := by unfold D; omega
  have up : 0<U := by unfold U; positivity
  let j := Nat.find (low (U^5))
  have hj : U^5*x j<j^5 := Nat.find_spec (low (U^5))
  have uj : U<j := by
    by_contra! t
    have l := Nat.pow_le_pow_left t 5
    have r := Nat.le_mul_of_pos_right (U^5) (by have := pos j; omega : 0<x j)
    omega
  let N := j/D
  have an : A+4 ≤ N := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact uj.le)
  have nj : D*N ≤ j := Nat.mul_div_le _ _
  have jn : j ≤ 2*D*N := by
    have lt : j < D*(N+1) := Nat.lt_mul_div_succ _ dp
    rw [mul_comm 2, mul_assoc]
    exact lt.le.trans (Nat.mul_le_mul_left _ (by omega))
  let b := (L+2)*(2048*N)
  have bn : b+b = D*N := by unfold b D; ring
  have bj : b+b≤j := by omega
  have jb : j ≤ 4*b := by rw [mul_assoc,←bn] at jn; omega
  have lt : b<j := by omega
  have high : j ≤ U*N := by
    apply jn.trans
    unfold U
    rw [mul_comm 2 D]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e := mono.monotone bj
  refine ⟨N,b,by omega,by omega,rfl,e.trans ?_,e.trans_lt ?_⟩
  · have h := hj.trans_le (Nat.pow_le_pow_left high 5)
    rw [mul_pow U N 5] at h
    exact (lt_of_mul_lt_mul_left h (by positivity)).le
  have prev : b^5 ≤ U^5*x b := le_of_not_gt (Nat.find_min (low (U^5)) lt)
  have a := hj.trans_le (Nat.pow_le_pow_left jb 5)
  rw [mul_pow 4 b 5] at a
  have c := a.trans_le (Nat.mul_le_mul_left (4^5) prev)
  rw [mul_left_comm (4^5)] at c
  exact lt_of_mul_lt_mul_left c (by positivity)

theorem quintic_floor (h : H2) {x : ℕ → ℕ}
    (mono : StrictMono x) (pos : ∀ i, 1 < x i) (st : ∀ i, x (i+1)+1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ∀ i, ¬ Squarefree (x i)) :
    ∃ C : ℕ, ∀ j : ℕ, j^5 ≤ C*x j := by
  by_contra! low
  obtain ⟨L,A,_,hit⟩ := chain_sources h
  obtain ⟨N,b,na,np,size,cap,bad⟩ := record_interval pos mono low L A
  obtain ⟨T,ts,t⟩ := hit N na
  exact bad.not_ge (growth_test np mono pos st ok ns ts t b size cap)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H2 := by
  intro growth chains n hn allowed
  by_contra! miss
  let x (i : ℕ) := (fun m : ℕ => σ 1 m - 1)^[i] n
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' _ _ _
  have ns (i : ℕ) : ¬Squarefree (x i) := miss i
  have comp (i : ℕ) : ¬(x i).Prime := fun p => ns i p.squarefree
  have pos (i : ℕ) : 1<x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (comp i))
  have mono : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (pos i) (comp i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (by have := pos i; omega : x i≠0))]
  obtain ⟨C,q⟩ := quintic_floor chains mono pos st allowed ns
  obtain ⟨j,h⟩ := growth x hn st allowed C
  exact h.not_ge (q j)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3
