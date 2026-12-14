import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2
-- Credit: @SeokhunEom

/-!
There are two ways a sequence can escape a short list of primes. The
product of individually small prime powers might be large, or large
prime powers might keep appearing at different primes. The first
hypothesis controls the former one term at a time. The second concerns
only the primes carrying the large prime powers over intervals.

Two unconditional results make this sufficient.

* A positive power of a prime in a constrained orbit must itself be prime.
  The key square-repunit lemma is proved here by elementary descent.
* For any k, in every sufficiently late interval of a fixed length in
  any strictly increasing orbit, there is a term with a large part
  outside any given k primes. The primes may change from one interval
  to the next. The proof counts distinct outputs in a height range,
  using an integer separation bound instead of a unit equation theorem.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

/-- The product of the individually small prime powers is small.
The cutoff E may depend on the requested precision D and the orbit. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∀ D : ℕ, 0 < D → ∃ E N : ℕ, 0 < E ∧ ∀ j ≥ N,
      (∏ p ∈ (x j).primeFactors.filter (fun p =>
        (p ^ (x j).factorization p) ^ E ≤ x j), p ^ (x j).factorization p) ^ D ≤ x j

/-- Arbitrarily late, arbitrarily long intervals exist where every large
prime power is based at one of k primes. Only k is fixed across intervals. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    ∃ k : ℕ, ∀ L E N : ℕ, 0 < E → ∃ n ≥ N, ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, Nat.Prime p) ∧ ∀ j ∈ Finset.Icc n (n+L),
        ∀ p ∈ (x j).primeFactors \ P, (p ^ (x j).factorization p) ^ E ≤ x j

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


open Finset

section

/- The equation pX² - (p-1)Y² = 1 with X a power of p. -/

variable {p : ℤ} {X Y : ℕ → ℤ}

theorem descent (hp : 5 ≤ p) (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (x y : ℤ) (xp : 0 < x) (yp : 0 < y)
    (eq : p*x^2 - (p-1)*y^2 = 1) : ∃ i, X i = x ∧ Y i = y := by
  induction hx : x.toNat using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases small : x = 1
    · subst x
      refine ⟨0, x0, y0.trans ?_⟩
      by_contra ne
      have ht : 1 < y := by omega
      nlinarith only [eq, mul_pos (show 0 < p-1 by omega)
        (show 0 < y^2-1 by nlinarith)]
    have xg : 1 < x := by omega
    have xy : x < y := by
      by_contra! le
      have d : 0 ≤ (p-1) * (x^2-y^2) := mul_nonneg (by omega) (by nlinarith)
      nlinarith only [eq, d, show 1 < x^2 by nlinarith]
    let a := (2*p-1)*x - 2*(p-1)*y
    let b := (2*p-1)*y - 2*p*x
    have ap : 0 < a := by
      have q : x*a = 1+(p-1)*(y-x)^2 := by
        dsimp [a]; linear_combination eq
      apply pos_of_mul_pos_right _ xp.le
      rw [q]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by omega) (sq_nonneg _))
    have bp : 0 < b := by
      have q : y*b = p*(y-x)^2-1 := by
        dsimp [b]; linear_combination -eq
      apply pos_of_mul_pos_right _ yp.le
      rw [q]
      have lo : (1 : ℤ) ≤ (y-x)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ p by omega), hp]
    have alt : a < x := by
      dsimp [a]; nlinarith only [mul_pos (show 0 < p-1 by omega) (sub_pos.mpr xy)]
    have new : p*a^2 - (p-1)*b^2 = 1 := by
      dsimp [a,b]; linear_combination eq
    obtain ⟨i, xi, yi⟩ := ih a.toNat (by omega) a b ap bp new rfl
    refine ⟨i+1, ?_, ?_⟩
    · rw [xs, xi, yi]; dsimp [a,b]; ring
    · rw [ys, xi, yi]; dsimp [a,b]; ring

theorem grows (hp : 5 ≤ p) (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (i : ℕ) : 1 ≤ X i ∧ 1 ≤ Y i ∧ (i ≠ 0 → p < X i) := by
  induction i with
  | zero => simp [x0, y0]
  | succ i ih =>
    have a := mul_nonneg (show 0 ≤ 2*p-1 by omega) (sub_nonneg.mpr ih.1)
    have b := mul_nonneg (show 0 ≤ 2*(p-1) by omega) (sub_nonneg.mpr ih.2.1)
    have c := mul_nonneg (show 0 ≤ 2*p by omega) (sub_nonneg.mpr ih.1)
    have d := mul_nonneg (show 0 ≤ 2*p-1 by omega) (sub_nonneg.mpr ih.2.1)
    rw [xs, ys]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> nlinarith only [a,b,c,d,hp]

theorem reflection
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (d : ℤ) (i j : ℕ) (center : d ∣ X (i+j)) :
    d ∣ X (i+j+j) + X i ∧ d ∣ Y (i+j+j) - Y i := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.add_zero] at *
    exact ⟨dvd_add center center, by simp⟩
  | succ j ih =>
    rw [show i + (j+1) = i+1+j by omega] at center
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih (i+1) center
    rw [show i+(j+1)+(j+1) = i+1+j+j+1 by omega, xs, ys]
    rw [xs i] at hs
    rw [ys i] at ht
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht

theorem shift (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (k i : ℕ) : X k ∣ X (2*k+1+i) + X i ∧ X k ∣ Y (2*k+1+i) + Y i := by
  induction i with
  | zero =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := reflection xs ys (X k) 0 k (by simp)
    rw [Nat.zero_add, x0] at hs
    rw [Nat.zero_add, y0] at ht
    rw [Nat.add_zero, two_mul, xs, ys, x0, y0]
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht
  | succ i ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    rw [← Nat.add_assoc, xs, ys, xs i, ys i]
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht

theorem sequence_dvd (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (k n : ℕ) (div : 2*k+1 ∣ 2*n+1) : X k ∣ X n := by
  obtain ⟨r, hr⟩ := div
  obtain ⟨j, rfl⟩ : Odd r := (Nat.odd_mul.mp (hr ▸ show Odd (2*n+1) from ⟨n,rfl⟩)).2
  have h : n = (2*k+1)*j+k := by nlinarith only [hr]
  rw [h]
  clear h hr
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ (2*k+1)]
    exact (dvd_add_left ih).mp (shift x0 y0 xs ys k _).1

theorem residue (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (n : ℕ) :
    p^2 ∣ 3*(-1:ℤ)^n * X n - (2*(n:ℤ)+1)*(3-2*p*n*(n+1)) ∧
    p^2 ∣ 3*(-1:ℤ)^n * Y n - (3-6*p*n*(n+1)) := by
  induction n with
  | zero => simp [x0, y0]
  | succ n ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    rw [xs, ys, pow_succ, Nat.cast_succ]
    constructor
    · refine ⟨(1-2*p)*s + (2-2*p)*t + 8*n*(n+1)*(n+2), ?_⟩
      linear_combination (1-2*p)*hs + (2-2*p)*ht
    · refine ⟨-2*p*s + (1-2*p)*t + 8*n*(n+1)*(n+2), ?_⟩
      linear_combination -2*p*hs + (1-2*p)*ht

theorem index_divisible (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (pr : Prime p) (large : 5 ≤ p) (n : ℕ) (div : p ∣ X n) : p ∣ 2*(n:ℤ)+1 := by
  obtain ⟨s, hs⟩ := (residue x0 y0 xs ys n).1
  obtain ⟨t, ht⟩ := div
  have mul : p ∣ (2*(n:ℤ)+1)*3 := by
    refine ⟨3*(-1:ℤ)^n*t + 2*n*(n+1)*(2*(n:ℤ)+1) - p*s, ?_⟩
    linear_combination -hs + 3*(-1:ℤ)^n*ht
  exact (pr.dvd_or_dvd mul).resolve_right
    (fun h => (Int.le_of_dvd (by decide : (0 : ℤ) < 3) h).not_gt (by omega))

theorem first_exact (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (large : 5 ≤ p) (k : ℕ) (base : 2*(k:ℤ)+1=p) : ¬ p^2 ∣ X k := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := (residue x0 y0 xs ys k).1
  rw [base, ht] at hs
  have mul : p ∣ 3 := by
    refine ⟨3*(-1:ℤ)^k*t + 2*k*(k+1) - s, ?_⟩
    apply mul_left_cancel₀ (show p ≠ 0 by omega)
    linear_combination -hs
  exact (Int.le_of_dvd (by decide : (0 : ℤ) < 3) mul).not_gt (by omega)

theorem no_power {q h : ℕ} (pr : q.Prime) (large : 5 ≤ q) (hh : 0 < h)
    (y : ℤ) (yp : 0 < y) (eq : (q:ℤ)*((q:ℤ)^h)^2 - (q-1)*y^2 = 1) : False := by
  let z : ℤ := q
  have big : (5:ℤ) ≤ z := by dsimp only [z]; exact_mod_cast large
  have pp : Prime z := Nat.prime_iff_prime_int.mp pr
  let S : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (1,1)
    (fun _ t => ((2*z-1)*t.1 + 2*(z-1)*t.2, 2*z*t.1 + (2*z-1)*t.2))
  let A : ℕ → ℤ := fun i => (S i).1
  let B : ℕ → ℤ := fun i => (S i).2
  have a : A 0 = 1 := rfl
  have b : B 0 = 1 := rfl
  have sa (i : ℕ) : A (i+1) = (2*z-1)*A i + 2*(z-1)*B i := rfl
  have sb (i : ℕ) : B (i+1) = 2*z*A i + (2*z-1)*B i := rfl
  obtain ⟨n, an, _⟩ := descent big a b sa sb (z^h) y (pow_pos (by omega) _) yp eq
  have dn : z ∣ A n := an.symm ▸ dvd_pow_self z hh.ne'
  have index : q ∣ 2*n+1 := by
    have hz := index_divisible a b sa sb pp big n dn
    dsimp only [z] at hz
    exact_mod_cast hz
  let k := q/2
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have base : 2*k+1 = q := by dsimp [k]; omega
  have dk : A k ∣ A n := sequence_dvd a b sa sb k n (by rw [base]; exact index)
  have ak := (grows big a b sa sb k).2.2 (by omega)
  let d := (A k).toNat
  have cast : (d:ℤ) = A k := Int.toNat_of_nonneg (by omega)
  have small : q < d := by dsimp [z] at ak; omega
  have factor : d ∣ q^h := by
    rw [an, ← cast] at dk
    dsimp only [z] at dk
    exact_mod_cast dk
  obtain ⟨r, _, Hr⟩ := (Nat.dvd_prime_pow pr).mp factor
  have high : 2 ≤ r := by
    by_contra! low
    interval_cases r <;> simp at Hr <;> omega
  apply first_exact a b sa sb big k (by dsimp only [z]; exact_mod_cast base)
  rw [← cast, Hr, Nat.cast_pow]
  exact pow_dvd_pow z high

theorem odd_repunit {q m : ℕ} (pr : q.Prime) (large : 5 ≤ q) (odd : Odd m)
    (sq : IsSquare (∑ j ∈ Finset.range m, q^j)) : m = 1 := by
  obtain ⟨h, rfl⟩ := odd
  obtain ⟨y, hy⟩ := sq
  have g := geom_sum_mul_add (q-1) (2*h+1)
  rw [Nat.sub_add_cancel pr.one_le, hy, pow_succ', Nat.mul_comm 2 h, pow_mul] at g
  by_contra he
  have hg : 0 < h := by omega
  have yp : 0 < y := by
    by_contra! small
    have gt := Nat.one_lt_pow (by omega : 2*h+1 ≠ 0) pr.one_lt
    rw [pow_succ', Nat.mul_comm 2 h, pow_mul] at gt
    simp [show y=0 by omega] at g
    omega
  apply no_power pr large hg y (by exact_mod_cast yp)
  have v := congrArg (Nat.cast (R := ℤ)) g
  push_cast [Nat.cast_sub pr.one_le] at v
  linarith only [v]

end

/- Elementary descent for the even lengths of a geometric square. -/

theorem factor_square {a b : ℕ} (cop : a.Coprime b) (sq : IsSquare (a*b)) :
    IsSquare a := by
  obtain ⟨c, hc⟩ := sq
  have uni : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [cop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow uni (hc.trans (pow_two c).symm)
  exact ⟨d, hd.trans (pow_two d)⟩

theorem coprime_neighbor {u v : ℕ} (odd : Odd u) (diff : 2*u = v+2) :
    v.Coprime u := by
  have div : u.gcd v ∣ 2 := by
    have l : u.gcd v ∣ 2*u := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) _
    rw [diff] at l
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right u v)).mp l
  have c := (Nat.coprime_two_left.mpr odd).symm
  have h : (u.gcd v).Coprime 2 := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left u v) c
  exact show v.gcd u = 1 by
    rw [Nat.gcd_comm]
    exact Nat.eq_one_of_dvd_coprimes h (dvd_refl _) div

theorem fourth_impossible {w l : ℕ} (big : 1 < w) (odd : Odd w)
    (he : 2*(w^4 - 1) = l^2) : False := by
  have ls : 2 ∣ l := Nat.prime_two.dvd_of_dvd_pow (he ▸ dvd_mul_right _ _)
  obtain ⟨k, rfl⟩ := ls
  let u := (w^2+1)/2
  let v := w^2-1
  have mod4 : w^2 % 4 = 1 := by
    obtain ⟨m, rfl⟩ := odd
    rw [show (2*m+1)^2 = 1+4*(m^2+m) by ring, Nat.add_mul_mod_self_left]
  have hu : 2*u = w^2+1 := by dsimp [u]; omega
  have hv : v+1 = w^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have cop : v.Coprime u := coprime_neighbor (Nat.odd_iff.mpr (by dsimp [u]; omega)) (by omega)
  have hmul : v*u = k^2 := by
    have near : w^4-1+1=w^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    nlinarith only [he, near, congrArg (fun x => v*x) hu, congrArg (fun x => x*(w^2+1)) hv]
  obtain ⟨t, ht⟩ := factor_square cop ⟨k, hmul.trans (pow_two k)⟩
  have lt : t < w := by nlinarith
  nlinarith only [hv, ht, Nat.pow_le_pow_left (show t+1 ≤ w by omega) 2, big,
    show (0:ℕ) ≤ t from Nat.zero_le _]

theorem two_halves {p a b : ℕ} (gt : 1 < p) (res : p % 4 = 1)
    (ha : p+1 = 2*a^2) (hb : p^2+1 = 2*b^2) : False := by
  have hi : b < p := by nlinarith
  have lo : p+1 < 2*b := by
    by_contra! small
    nlinarith [Nat.pow_le_pow_left small 2]
  have bmod : b % 2 = 1 := by
    have odd : Odd p := Nat.odd_iff.mpr (by omega)
    have mod4 : p^2 % 4 = 1 := by
      obtain ⟨m, rfl⟩ := odd
      rw [show (2*m+1)^2 = 1+4*(m^2+m) by ring, Nat.add_mul_mod_self_left]
    have sq : b^2 % 2 = 1 := by omega
    exact Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_iff.mpr sq))
  let c := b - (p-1)/2
  let d := p - b
  have cval : 2*c+p = 2*b+1 := by dsimp [c]; omega
  have dval : d+b=p := by dsimp [d]; omega
  have big : 1 < c := by omega
  have odd : Odd c := Nat.odd_iff.mpr (by omega)
  have cop : c.Coprime (2*(c-1)) := by
    apply Nat.Coprime.mul_right (Nat.coprime_two_left.mpr odd).symm
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ c)).mpr (by simp)
  have hmul : c*(2*(c-1)) = d^2 := by
    have pred := Nat.sub_add_cancel (show 1 ≤ c by omega)
    linarith only [hb, cval, congrArg (fun x => x^2) cval, congrArg (fun x => x^2) dval,
      congrArg (fun x => c*x) pred, congrArg (fun x => p*x) cval,
      congrArg (fun x => b*x) dval]
  have sq : IsSquare (c*(2*(c-1))) := ⟨d, hmul.trans (pow_two _)⟩
  obtain ⟨t, ht⟩ := factor_square cop sq
  obtain ⟨l, hl⟩ := factor_square cop.symm (by rw [mul_comm]; exact sq)
  have de : d = t*l := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change d^2 = (t*l)^2
    rw [← hmul, hl, ht, mul_pow, pow_two, pow_two]
  have ct : t.Coprime l :=
    Nat.Coprime.of_dvd_right (show l ∣ 2*(c-1) by rw [hl]; exact dvd_mul_right ..)
      (Nat.Coprime.of_dvd_left (show t ∣ c by rw [ht]; exact dvd_mul_right ..) cop)
  have aeq : c+d = a^2 := by omega
  have eq : t*(t+l) = a^2 := by rw [mul_add, ← ht, ← de, aeq]
  obtain ⟨w, hw⟩ := factor_square (Nat.coprime_self_add_right.mpr ct) ⟨a, eq.trans (pow_two _)⟩
  have cw : c = w^4 := by rw [ht, hw]; ring
  have wo : Odd w := by rw [cw] at odd; exact (Nat.odd_pow_iff (by decide : 4 ≠ 0)).mp odd
  have wg : 1 < w := by
    by_contra! h
    interval_cases w <;> norm_num at cw <;> omega
  apply fourth_impossible (l := l) wg wo
  rw [← cw, hl, pow_two]


theorem split_repunit {p m k : ℕ} (hp : 1 < p) (res : p % 4 = 1)
    (sq : IsSquare (2^k * (∑ j ∈ range (m+m), p^j))) :
    IsSquare (2^(k+1) * (∑ j ∈ range m, p^j)) ∧
    IsSquare ((p^m+1)/2) := by
  let r := ∑ j ∈ range m, p^j
  let a := (p^m+1)/2
  have mod4 : p^m % 4 = 1 := by
    rw [Nat.pow_mod, res, one_pow]; decide
  have val : 2*a = p^m+1 := by dsimp [a]; omega
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp [a]; omega)
  have diff := geom_sum_mul_add (p-1) m
  rw [Nat.sub_add_cancel hp.le] at diff
  change r*(p-1)+1 = p^m at diff
  have cop : r.Coprime a := by
    have h : (r*(p-1)).Coprime a := coprime_neighbor odd (by omega)
    exact Nat.Coprime.of_dvd_left (dvd_mul_right ..) h
  have full : (2^(k+1)*r).Coprime a :=
    Nat.Coprime.mul_left ((Nat.coprime_two_left.mpr odd).pow_left _) cop
  have split : (∑ j ∈ range (m+m), p^j) = r*(2*a) := by
    rw [sum_range_add, val]
    simp only [pow_add, ← mul_sum]
    dsimp only [r]
    ring
  rw [split, show 2^k*(r*(2*a)) = 2^(k+1)*r*a by ring] at sq
  exact ⟨factor_square full sq, factor_square full.symm (by rw [mul_comm]; exact sq)⟩

theorem small_length {p m : ℕ} (pr : p.Prime) (big : 5 ≤ p) (res : p % 4 = 1)
    (pos : 0 < m) (k : ℕ) (sq : IsSquare (2^k * (∑ j ∈ range m, p^j))) :
    m ≤ 2 ∧ (m = 2 → IsSquare ((p+1)/2)) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | odd
    · obtain ⟨sub, half⟩ := split_repunit pr.one_lt res sq
      obtain ⟨le, pair⟩ := ih n (by omega) (by omega) (k+1) sub
      by_cases hn : n = 1
      · subst n
        exact ⟨by decide, fun _ => by simpa only [pow_one] using half⟩
      have two : n = 2 := by omega
      subst n
      obtain ⟨a, ha⟩ := pair rfl
      obtain ⟨b, hb⟩ := half
      have mm : p^2 % 4 = 1 := by rw [Nat.pow_mod, res]
      rw [← pow_two] at ha hb
      exact False.elim (two_halves pr.one_lt res (a:=a) (b:=b) (by omega) (by omega))
    · have h : Odd (∑ j ∈ range m, p^j) := by
        have c : (p:ZMod 2) = 1 := by
          rw [← ZMod.natCast_mod p 2, show p % 2 = 1 by omega]
          rfl
        have o : (m:ZMod 2) = 1 := by rw [← ZMod.natCast_mod m 2, Nat.odd_iff.mp odd]; rfl
        have z : ((∑ j ∈ range m, p^j : ℕ):ZMod 2) = 1 := by
          simp [c, o]
        exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff _ 1 2).mp z)
      have cop := ((Nat.coprime_two_left.mpr h).pow_left k).symm
      have one := odd_repunit pr big odd (factor_square cop (by rw [mul_comm]; exact sq))
      omega

theorem repunit {p m : ℕ} (pr : p.Prime) (res : p % 4 = 1) (pos : 0 < m)
    (sq : IsSquare (∑ j ∈ range m, p^j)) : m = 1 := by
  have big : 5 ≤ p := by have := pr.one_lt; omega
  have le := (small_length pr big res pos 0 (by simpa using sq)).1
  by_contra ne
  obtain ⟨a, h⟩ := sq
  rw [show m = 2 by omega] at h
  simp [sum_range_succ] at h
  have v := congrArg (fun z : ℕ => z % 4) h
  change (1+p)%4 = (a*a)%4 at v
  rw [Nat.mul_mod] at v
  have bound := Nat.mod_lt a (show 0 < 4 by decide)
  interval_cases a%4 <;> omega

/- A prime power in the exceptional orbit is already a prime. -/

theorem pure_term {p e : ℕ} (pr : p.Prime) (pos : 0 < e)
    (form : IsSquare (σ 1 (p^e)-1) ∨
       ∃ q v : ℕ, q.Prime ∧ q % 12 = 1 ∧ σ 1 (p^e)-1 = q*v^2) : e = 1 := by
  let r := ∑ j ∈ range e, p^j
  have val : σ 1 (p^e)-1 = p*r := by
    rw [sigma_one_apply_prime_pow pr, geom_sum_succ]
    exact Nat.add_sub_cancel _ _
  have miss : ¬ p ∣ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    dsimp only [r]
    rw [geom_sum_succ]
    exact fun d => pr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right ..)).mp d)
  have once : ¬ p^2 ∣ p*r := by rw [pow_two, Nat.mul_dvd_mul_iff_left pr.pos]; exact miss
  have div := dvd_mul_right p r
  rw [val] at form
  rcases form with ⟨u,h⟩ | ⟨q,v,qp,res,h⟩
  · rw [h] at div once
    have d := (pr.dvd_mul.mp div).elim id id
    exact False.elim (once (by simpa [pow_two] using Nat.mul_dvd_mul d d))
  · rw [h] at div once
    rcases pr.dvd_mul.mp div with dv | dv
    · have he := (Nat.prime_dvd_prime_iff_eq pr qp).mp dv
      subst q
      apply repunit pr (by omega) pos
      exact ⟨v, (Nat.eq_of_mul_eq_mul_left pr.pos h).trans (pow_two v)⟩
    · exact False.elim (once (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow dv) 2) _))

theorem prime_at_power {x : ℕ → ℕ}
    (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    (shape : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (i : ℕ) (power : IsPrimePow (x i)) : (x i).Prime := by
  obtain ⟨p,e,pr,pos,eq⟩ := (isPrimePow_nat_iff _).mp power
  have atNext : σ 1 (p^e)-1 = x (i+1) := by rw [eq, ← step, Nat.add_sub_cancel]
  have one : e = 1 := by
    apply pure_term pr pos
    rw [atNext]
    rcases shape (i+1) with sq | ⟨q,f,u,hq,res,ex,_,val⟩
    · exact Or.inl sq
    · have odd : Odd f := Nat.odd_iff.mpr (by omega)
      obtain ⟨k,hk⟩ := odd
      refine Or.inr ⟨q,q^k*u,hq,res,?_⟩
      rw [val, hk, pow_succ, pow_mul]
      ring
  rw [← eq, one, pow_one]
  exact pr

/- Integer bounds on the error in dropping the lower terms of a product. -/

theorem product_loss {s : Finset ℕ} {a : ℕ → ℕ} {m : ℕ}
    (pos : ∀ p ∈ s, 0 < a p) (big : ∀ p ∈ s, m ≤ a p) :
    m * ∏ p ∈ s, a p ≤ m * (∏ p ∈ s, (a p - 1)) + s.card * ∏ p ∈ s, a p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have u := pos p (mem_insert_self ..)
    have v := big p (mem_insert_self ..)
    have h := ih (fun q hq => pos q (mem_insert_of_mem hq))
      (fun q hq => big q (mem_insert_of_mem hq))
    have g : (∏ q ∈ s, (a q - 1)) ≤ ∏ q ∈ s, a q :=
      Finset.prod_le_prod' (fun _ _ => Nat.sub_le ..)
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    calc
      _ = a p * (m * ∏ q ∈ s, a q) := by ring
      _ ≤ a p * (m * (∏ q ∈ s, (a q - 1)) + s.card * ∏ q ∈ s, a q) :=
        Nat.mul_le_mul_left _ h
      _ = m * ((a p - 1) * ∏ q ∈ s, (a q - 1)) + s.card * (a p * ∏ q ∈ s, a q)
          + m * (∏ q ∈ s, (a q - 1)) := by
        generalize ∏ q ∈ s, (a q - 1) = b
        generalize ∏ q ∈ s, a q = c
        have e : a p - 1 + 1 = a p := by omega
        nlinarith only [congrArg (fun z => m * z * b) e]
      _ ≤ _ := by
        rw [Nat.succ_mul, ← add_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul v g) _

theorem product_gap {s : Finset ℕ} {a : ℕ → ℕ} {q : ℕ} (hq : q ∈ s) (pos : 0 < a q) :
    a q * (∏ p ∈ s, (a p - 1)) + (∏ p ∈ s, a p) ≤ a q * ∏ p ∈ s, a p := by
  have g : (∏ p ∈ s.erase q, (a p - 1)) ≤ ∏ p ∈ s.erase q, a p :=
    Finset.prod_le_prod' (fun _ _ => Nat.sub_le ..)
  rw [← s.prod_erase_mul (fun p => a p - 1) hq, ← s.prod_erase_mul a hq]
  calc
    _ ≤ a q * ((∏ p ∈ s.erase q, a p) * (a q - 1)) + (∏ p ∈ s.erase q, a p) * a q :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)) _
    _ = ((∏ p ∈ s.erase q, a p) * a q) * (a q - 1 + 1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel pos, mul_comm _ (a q)]

/- Bounds for a single row of the product equation. -/

theorem product_den {s : Finset ℕ} {e : ℕ → ℕ} {d c m : ℕ}
    (ne : s.Nonempty) (bd : c ≤ d * ∏ p ∈ s, p)
    (pos : ∀ p ∈ s, 1 < p) (big : ∀ p ∈ s, m ≤ p ^ e p) :
    m * c ≤ d * ∏ p ∈ s, p ^ (e p + 1) := by
  obtain ⟨p, hp⟩ := ne
  have g : m ≤ ∏ q ∈ s, q ^ e q := by
    rw [← s.prod_erase_mul (fun q => q ^ e q) hp]
    have u : 0 < ∏ q ∈ s.erase p, q ^ e q :=
      Finset.prod_pos fun q hq => pow_pos (lt_trans Nat.zero_lt_one (pos q (mem_erase.mp hq).2)) _
    exact (big p hp).trans (Nat.le_mul_of_pos_left _ u)
  simp only [pow_succ, prod_mul_distrib]
  rw [mul_left_comm d]
  exact Nat.mul_le_mul g bd

theorem row_upper {s : Finset ℕ} {e : ℕ → ℕ} {d c m y : ℕ}
    (ne : s.Nonempty) (bd : c ≤ d * ∏ p ∈ s, p)
    (pos : ∀ p ∈ s, 1 < p) (big : ∀ p ∈ s, m ≤ p ^ e p)
    (eqn : c * (y + 1) = d * ∏ p ∈ s, (p ^ (e p + 1) - 1)) :
    m * (d * ∏ p ∈ s, p ^ (e p + 1)) ≤
      m * (c * y) + (s.card + 1) * (d * ∏ p ∈ s, p ^ (e p + 1)) := by
  have cp := product_den ne bd pos big
  have h := product_loss (s:=s) (a:=fun p => p^(e p+1)) (m:=m)
    (fun p hp => pow_pos (lt_trans Nat.zero_lt_one (pos p hp)) _)
    (fun p hp => (big p hp).trans (Nat.pow_le_pow_right (by have := pos p hp; omega) (by omega)))
  have u := Nat.mul_le_mul_left d h
  rw [Nat.mul_add, mul_left_comm d m, mul_left_comm d m, ← eqn, mul_left_comm d s.card,
    Nat.mul_succ, Nat.mul_add] at u
  rw [Nat.succ_mul, ← add_assoc]
  omega

theorem row_lower {s : Finset ℕ} {e : ℕ → ℕ} {d c y q : ℕ} (hq : q ∈ s)
    (pos : 1 < q)
    (eqn : c * (y + 1) = d * ∏ p ∈ s, (p ^ (e p + 1) - 1)) :
    q ^ (e q + 1) * (c * y) + (d * ∏ p ∈ s, p ^ (e p + 1)) ≤
      q ^ (e q + 1) * (d * ∏ p ∈ s, p ^ (e p + 1)) := by
  have h := product_gap (a:=fun p => p^(e p+1)) hq (pow_pos (by omega) _)
  have g := Nat.mul_le_mul_left d h
  rw [Nat.mul_add, mul_left_comm d, ← eqn, mul_left_comm d, Nat.mul_succ] at g
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) g

theorem incompatible {m k c y z d f : ℕ} (dp : 0 < d) (fp : 0 < f)
    (eqn : y * f = z * d)
    (sep : m * (c * y) + d ≤ m * d)
    (tight : (m * (k + 1)) * f ≤ (m * (k + 1)) * (c * z) + k * f) :
    False := by
  have u := Nat.mul_le_mul_right f sep
  rw [add_mul, mul_assoc, mul_assoc c, eqn] at u
  have v := Nat.mul_le_mul_right d tight
  nlinarith only [Nat.mul_le_mul_left (k+1) u, v, Nat.mul_pos dp fp]

/- In a family with the same normalized ratio one exponent must lie
in a short interval, chosen independently of the row. -/

theorem exponent_code {a b p m k : ℕ} (hp : 1 < p)
    (lb : m ≤ p ^ (b+1)) (ua : p ^ a < m * (k+2))
    (code : a % (k+3) = b % (k+3)) : a ≤ b := by
  by_contra! h
  have hq : b / (k+3) < a / (k+3) := by
    by_contra! hq
    have := Nat.mul_le_mul_left (k+3) hq
    have := Nat.mod_add_div a (k+3)
    have := Nat.mod_add_div b (k+3)
    omega
  have gap : b+1+(k+2) ≤ a := by
    have u := Nat.mul_le_mul_left (k+3) hq
    rw [Nat.mul_succ] at u
    have := Nat.mod_add_div a (k+3)
    have := Nat.mod_add_div b (k+3)
    omega
  have v : k+2 ≤ p ^ (k+2) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp _)
  have t := Nat.mul_le_mul lb v
  rw [← pow_add] at t
  exact (not_lt_of_ge (t.trans (Nat.pow_le_pow_right (by omega) gap))) ua

theorem denominator_pos {s : Finset ℕ} {e : ℕ → ℕ} {d c : ℕ} (cp : 0 < c)
    (bd : c ≤ d * ∏ p ∈ s, p) (pos : ∀ p ∈ s, 1 < p) :
    0 < d * ∏ p ∈ s, p ^ (e p + 1) := by
  have dp : 0 < d := Nat.pos_of_mul_pos_right (cp.trans_le bd)
  exact Nat.mul_pos dp (Finset.prod_pos fun p hp => pow_pos (by have := pos p hp; omega) _)

theorem small_coordinate {ι : Type*} {I : Finset ι} {s : Finset ℕ}
    {e : ι → ℕ → ℕ} {d y : ι → ℕ} {c : ℕ}
    (ni : I.Nonempty) (ne : s.Nonempty) (pos : ∀ p ∈ s, 1 < p) (cp : 0 < c)
    (bd : ∀ i ∈ I, c ≤ d i * ∏ p ∈ s, p)
    (eqn : ∀ i ∈ I, c * (y i + 1) = d i * ∏ p ∈ s, (p ^ (e i p + 1) - 1))
    (rat : ∀ i ∈ I, ∀ j ∈ I, y i * (d j * ∏ p ∈ s, p ^ (e j p+1)) =
        y j * (d i * ∏ p ∈ s, p ^ (e i p+1))) :
    ∃ m : ℕ, (∀ i ∈ I, ∀ p ∈ s, m ≤ p ^ (e i p + 1)) ∧
      ∀ i ∈ I, ∃ p ∈ s, p ^ e i p < m * (s.card+2) := by
  obtain ⟨⟨i,p⟩, mem, low⟩ := (I ×ˢ s).exists_min_image
    (fun x => x.2 ^ (e x.1 x.2 + 1)) (ni.product ne)
  obtain ⟨hi,hp⟩ := mem_product.mp mem
  refine ⟨p ^ (e i p + 1), fun j hj q hq => low (j,q) (mem_product.mpr ⟨hj,hq⟩), ?_⟩
  intro j hj
  by_contra! large
  exact incompatible (k:=s.card+1)
    (denominator_pos cp (bd i hi) pos) (denominator_pos cp (bd j hj) pos)
    (rat i hi j hj) (row_lower hp (pos p hp) (eqn i hi))
    (row_upper ne (bd j hj) pos large (eqn j hj))

/- A bound depending only on the number of bases for rows with one fixed ratio. -/

theorem shrink {p t : ℕ} (hp : 1 < p) (ht : 0 < t) :
    p ≤ p ^ (t+1) - 1 := by
  have h := Nat.pow_lt_pow_right hp (show 1 < t+1 by omega)
  rw [pow_one] at h
  omega

theorem smaller_bound {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    (s ×ˢ range (s.card+3)).card * ((s.erase p).card+3)^(2*(s.erase p).card)
      ≤ (s.card+3)^(2*s.card) := by
  rw [card_product, card_range]
  have h : (s.erase p).card + 1 = s.card := card_erase_add_one hp
  calc
    _ ≤ (s.card+3)^2 * (s.card+3)^(2*(s.erase p).card) :=
      Nat.mul_le_mul (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_add, show 2+2*(s.erase p).card=2*s.card by omega]

theorem fixed_bound {ι : Type*} {I : Finset ι} {s : Finset ℕ}
    {e : ι → ℕ → ℕ} {d y : ι → ℕ} {c : ℕ}
    (pos : ∀ p ∈ s, 1 < p) (cp : 0 < c) (ep : ∀ i ∈ I, ∀ p ∈ s, 0 < e i p)
    (bd : ∀ i ∈ I, c ≤ d i * ∏ p ∈ s, p)
    (eqn : ∀ i ∈ I, c * (y i + 1) = d i * ∏ p ∈ s, (p ^ (e i p + 1) - 1))
    (rat : ∀ i ∈ I, ∀ j ∈ I, y i * (d j * ∏ p ∈ s, p ^ (e j p+1)) =
        y j * (d i * ∏ p ∈ s, p ^ (e i p+1)))
    (inj : Set.InjOn y I) : I.card ≤ (s.card+3)^(2*s.card) := by
  classical
  induction s using Finset.strongInductionOn generalizing I d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp only [card_empty, mul_zero, pow_zero]
      apply card_le_one.mpr
      intro i hi j hj
      have h := rat i hi j hj
      have h₁ := eqn i hi
      have h₂ := eqn j hj
      simp only [prod_empty, mul_one] at h h₁ h₂
      apply inj hi hj
      apply Nat.eq_of_mul_eq_mul_left cp
      rw [← h₁, ← h₂] at h
      nlinarith only [h]
    rcases I.eq_empty_or_nonempty with rfl | ni
    · simp
    obtain ⟨m, low, pick⟩ := small_coordinate ni ne pos cp bd eqn rat
    choose! q hq hit using pick
    let f := fun i => (q i, e i (q i) % (s.card+3))
    have maps : ∀ i ∈ I, f i ∈ s ×ˢ range (s.card+3) :=
      fun i hi => mem_product.mpr ⟨hq i hi, mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    by_contra! huge
    have hn : 0 < s.card := card_pos.mpr ne
    have mul : (s ×ˢ range (s.card+3)).card * (s.card-1+3)^(2*(s.card-1)) < I.card := by
      obtain ⟨p,hp⟩ := ne
      simpa only [card_erase_of_mem hp] using (smaller_bound hp).trans_lt huge
    obtain ⟨⟨p,r⟩, mem, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps mul
    have hp := (mem_product.mp mem).1
    let J := I.filter (fun i => f i = (p,r))
    have row (i : ι) (hi : i ∈ J) :
        i ∈ I ∧ e i p % (s.card+3) = r ∧ p ^ e i p < m * (s.card+2) := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      obtain ⟨ha,hb⟩ := Prod.mk.inj h2
      change q i = p at ha
      subst p
      exact ⟨h1,hb,hit i h1⟩
    have small (i : ι) (hi : i ∈ J) (j : ι) (hj : j ∈ J) : e i p ≤ e j p :=
      exponent_code (pos _ hp) (low j (row j hj).1 p hp) (row i hi).2.2
        ((row i hi).2.1.trans (row j hj).2.1.symm)
    let g := fun i => d i * (p ^ (e i p+1) - 1)
    apply (not_le.mpr many)
    rw [← card_erase_of_mem hp]
    refine ih (s.erase p) (erase_ssubset hp) (I:=J) (d:=g)
      (fun q hq => pos q (mem_erase.mp hq).2) ?_ ?_ ?_ ?_
      (fun {_} hi {_} hj => inj (row _ hi).1 (row _ hj).1)
    · exact fun i hi q hq => ep i (row i hi).1 q (mem_erase.mp hq).2
    · intro i hi
      have b := bd i (row i hi).1
      rw [← s.mul_prod_erase _ hp, ← mul_assoc] at b
      exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (shrink (pos p hp) (ep i (row i hi).1 p hp))))
    · intro i hi
      rw [eqn i (row i hi).1, ← s.mul_prod_erase _ hp, ← mul_assoc]
    · intro i hi j hj
      have h := rat i (row i hi).1 j (row j hj).1
      have same := le_antisymm (small i hi j hj) (small j hj i hi)
      rw [← s.mul_prod_erase (fun a => a^(e j a+1)) hp,
        ← s.mul_prod_erase (fun a => a^(e i a+1)) hp, same] at h
      dsimp only [g]
      rw [same]
      have pp := pow_pos (show 0 < p by have := pos p hp; omega) (e j p+1)
      apply Nat.eq_of_mul_eq_mul_left pp
      linear_combination (p ^ (e j p+1) - 1) * h

/- An elementary separation estimate forces exact equality of two ratios.
The numerators and denominators have large common factors. -/

theorem row_close {s : Finset ℕ} {e : ℕ → ℕ} {d c v y : ℕ}
    (ne : s.Nonempty) (bd : c ≤ d * ∏ p ∈ s, p) (cp : 0 < c)
    (pos : ∀ p ∈ s, 1 < p) (big : ∀ p ∈ s, v * (s.card+2) ≤ p ^ e p)
    (eqn : c * (y + 1) = d * ∏ p ∈ s, (p ^ (e p + 1) - 1)) :
    v * (d * ∏ p ∈ s, p ^ (e p + 1)) <
      v * (c * y) + (d * ∏ p ∈ s, p ^ (e p + 1)) := by
  have up := row_upper ne bd pos big eqn
  have dp := denominator_pos (e:=e) cp bd pos
  by_contra! no
  nlinarith only [Nat.mul_le_mul_left (s.card+2) no, up, dp]

theorem row_below {s : Finset ℕ} {e : ℕ → ℕ} {d c y : ℕ}
    (eqn : c * (y + 1) = d * ∏ p ∈ s, (p ^ (e p + 1) - 1)) :
    c * y ≤ d * ∏ p ∈ s, p ^ (e p + 1) := by
  calc
    _ ≤ c * (y+1) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := eqn
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun _ _ => Nat.sub_le ..)

theorem ratio_le {d f y z v w c : ℕ} (fp : 0 < f) (wp : 0 < w)
    (close : w * d < w * (c * y) + d) (bound : c * z ≤ f)
    (link : (y * f) * w = (z * d) * v) : z * d ≤ y * f := by
  by_contra! bad
  have h : v < w := by
    by_contra! le
    exact (ne_of_lt ((Nat.mul_lt_mul_of_pos_right bad wp).trans_le
      (Nat.mul_le_mul_left _ le))) link
  have u : w * (c * y) ≤ v * d := by
    apply Nat.le_of_mul_le_mul_left _ fp
    calc
      _ = c * (y*f*w) := by ring
      _ = c * (z*d*v) := by rw [link]
      _ = (c*z) * (v*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  have l := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at l
  omega

theorem common_ratio {s : Finset ℕ} {e g : ℕ → ℕ} {d f c y z L K a b u v W : ℕ}
    (ne : s.Nonempty) (pos : ∀ p ∈ s, 1 < p) (cp : 0 < c)
    (bd : c ≤ d * ∏ p ∈ s, p) (bf : c ≤ f * ∏ p ∈ s, p)
    (eqy : c * (y + 1) = d * ∏ p ∈ s, (p ^ (e p + 1) - 1))
    (eqz : c * (z + 1) = f * ∏ p ∈ s, (p ^ (g p + 1) - 1))
    (yl : y = L*a) (zl : z = L*b) (yp : 0 < y) (zp : 0 < z)
    (dk : d * (∏ p ∈ s, p ^ (e p + 1)) = K*u)
    (fk : f * (∏ p ∈ s, p ^ (g p + 1)) = K*v)
    (bu : b*u ≤ W) (av : a*v ≤ W)
    (be : ∀ p ∈ s, W * (s.card+2) ≤ p ^ e p)
    (bg : ∀ p ∈ s, W * (s.card+2) ≤ p ^ g p) :
    y * (f * ∏ p ∈ s, p ^ (g p + 1)) = z * (d * ∏ p ∈ s, p ^ (e p + 1)) := by
  have dp := denominator_pos (e:=e) cp bd pos
  have fp := denominator_pos (e:=g) cp bf pos
  have bp : 0 < b*u := Nat.mul_pos (Nat.pos_of_mul_pos_left (zl ▸ zp : 0 < L*b))
    (Nat.pos_of_mul_pos_left (dk ▸ dp : 0 < K*u))
  have ap : 0 < a*v := Nat.mul_pos (Nat.pos_of_mul_pos_left (yl ▸ yp : 0 < L*a))
    (Nat.pos_of_mul_pos_left (fk ▸ fp : 0 < K*v))
  have link : y * (f * ∏ p ∈ s, p ^ (g p + 1)) * (b*u) =
      z * (d * ∏ p ∈ s, p ^ (e p + 1)) * (a*v) := by rw [dk,fk,yl,zl]; ring
  exact le_antisymm
    (ratio_le dp ap (row_close ne bf cp pos
      (fun p hp => (Nat.mul_le_mul_right _ av).trans (bg p hp)) eqz) (row_below eqy) link.symm)
    (ratio_le fp bp (row_close ne bd cp pos
      (fun p hp => (Nat.mul_le_mul_right _ bu).trans (be p hp)) eqy) (row_below eqz) link)

/- Prime power products in the same logarithmic bins have large common factors. -/

theorem bin_power {p e g B : ℕ} (hb : 1 < B) (hp : 1 < p)
    (same : Nat.log B (p^e) = Nat.log B (p^g)) : p ^ (e - min e g) ≤ B := by
  rcases le_total e g with h | h
  · simpa only [min_eq_left h, Nat.sub_self, pow_zero] using (show 1 ≤ B by omega)
  rw [min_eq_right h]
  have big := Nat.lt_pow_succ_log_self hb (p^e)
  rw [same, pow_succ] at big
  have pp := pow_pos (show 0 < p by omega) g
  apply Nat.le_of_mul_le_mul_left _ pp
  rw [← pow_add, Nat.add_sub_of_le h]
  exact big.le.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ pp.ne'))

theorem split_powers {s : Finset ℕ} {e g : ℕ → ℕ} {B : ℕ} (hb : 1 < B)
    (pos : ∀ p ∈ s, 1 < p)
    (same : ∀ p ∈ s, Nat.log B (p^e p) = Nat.log B (p^g p)) :
    ∃ L a b : ℕ, (∏ p ∈ s, p ^ e p) = L*a ∧ (∏ p ∈ s, p ^ g p) = L*b ∧
      a ≤ B ^ s.card ∧ b ≤ B ^ s.card := by
  refine ⟨∏ p ∈ s, p ^ min (e p) (g p), ∏ p ∈ s, p ^ (e p - min (e p) (g p)),
    ∏ p ∈ s, p ^ (g p - min (e p) (g p)), ?_, ?_, ?_, ?_⟩
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by rw [← pow_add, Nat.add_sub_of_le (min_le_left ..)]
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by rw [← pow_add, Nat.add_sub_of_le (min_le_right ..)]
  · exact Finset.prod_le_pow_card _ _ _ fun p hp => bin_power hb (pos p hp) (same p hp)
  · exact Finset.prod_le_pow_card _ _ _ fun p hp => by
      rw [min_comm]
      exact bin_power hb (pos p hp) (same p hp).symm

theorem split_full {s : Finset ℕ} {e g : ℕ → ℕ} {B H d f : ℕ} (hb : 1 < B)
    (pos : ∀ p ∈ s, 1 < p)
    (same : ∀ p ∈ s, Nat.log B (p^e p) = Nat.log B (p^g p)) (hd : d ≤ H) (hf : f ≤ H) :
    ∃ K a b : ℕ, d * (∏ p ∈ s, p ^ (e p+1)) = K*a ∧ f * (∏ p ∈ s, p ^ (g p+1)) = K*b ∧
      a ≤ H * B ^ s.card ∧ b ≤ H * B ^ s.card := by
  obtain ⟨L,a,b,h₁,h₂,ha,hb⟩ := split_powers hb pos same
  refine ⟨L * (∏ p ∈ s, p), d*a, f*b, ?_, ?_, Nat.mul_le_mul hd ha, Nat.mul_le_mul hf hb⟩
  · simp only [pow_succ, prod_mul_distrib, h₁]
    ring
  · simp only [pow_succ, prod_mul_distrib, h₂]
    ring

theorem split_core {s : Finset ℕ} {e g : ℕ → ℕ} {B d f : ℕ} (hb : 1 < B)
    (pos : ∀ p ∈ s, 1 < p)
    (same : ∀ p ∈ s, Nat.log B (p^e p) = Nat.log B (p^g p)) (hd : d ≤ B) (hf : f ≤ B) :
    ∃ L a b : ℕ, d * (∏ p ∈ s, p ^ e p) = L*a ∧ f * (∏ p ∈ s, p ^ g p) = L*b ∧
      a ≤ B ^ (s.card+1) ∧ b ≤ B ^ (s.card+1) := by
  obtain ⟨L,a,b,h₁,h₂,ha,hb⟩ := split_powers hb pos same
  rw [pow_succ']
  exact ⟨L,d*a,f*b, by rw [h₁, mul_left_comm], by rw [h₂, mul_left_comm],
    Nat.mul_le_mul hd ha, Nat.mul_le_mul hf hb⟩

/- Choose a scale separating small prime powers and the large ones. -/

theorem empty_interval (s : Finset ℕ) (v : ℕ → ℕ) {R : ℕ} (rp : 0 < R) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ s.card ∧ ∀ p ∈ s, v p < t ∨ t * R ≤ v p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ q ∈ s, R ^ s.card ≤ v q
    · obtain ⟨q,hq,large⟩ := h
      obtain ⟨t,tp,bound,cut⟩ := ih (s.erase q) (erase_ssubset hq)
      have next : t * R ≤ R ^ s.card := by
        have h := Nat.mul_le_mul_right R bound
        rwa [← pow_succ, card_erase_add_one hq] at h
      refine ⟨t,tp,(Nat.le_mul_of_pos_right t rp).trans next, ?_⟩
      intro p hp
      by_cases same : p = q
      · exact Or.inr (next.trans (same.symm ▸ large))
      · exact cut p (mem_erase.mpr ⟨same,hp⟩)
    · push Not at h
      exact ⟨_,pow_pos rp _,le_rfl,fun p hp => Or.inl (h p hp)⟩

theorem separation_size {B t k l : ℕ} (hb : 1 < B) (tp : 0 < t) (lk : l ≤ k) :
    B^(k+1) * ((B^t)^(2*(k+1)) * B^l) * (l+2) ≤ B ^ (t * (5*k+5)) := by
  let H := B^t
  have h : B ≤ H := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ t from tp)
  have u : l+2 ≤ H^(k+2) :=
    (show l+2 ≤ k+2 by omega).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  have r : B^l ≤ H^k := (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega) lk)
  rw [pow_mul B t]
  calc
    _ ≤ H^(k+1) * (H^(2*(k+1)) * H^k) * H^(k+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.mul_le_mul_left _ r)) u
    _ = _ := by
      change _ = H ^ (5*k+5)
      simp only [← pow_add]
      congr 1
      omega

theorem core_size {H u : ℕ} {P s : Finset ℕ} {e : ℕ → ℕ}
    (hp : 0 < H) (hu : u ≤ H) (small : ∀ p ∈ P \ s, p ^ e p < H) :
    u * (∏ p ∈ P \ s, p ^ e p) ≤ H^(P.card+1) := by
  rw [pow_succ']
  apply Nat.mul_le_mul hu
  exact (Finset.prod_le_pow_card _ _ _ (fun p hp => (small p hp).le)).trans
    (Nat.pow_le_pow_right hp (card_le_card sdiff_subset))

theorem big_nonempty {P s : Finset ℕ} {e : ℕ → ℕ} {B u t R : ℕ}
    (hb : 1 < B) (tp : 0 < t) (lim : t ≤ R^P.card) (hu : u ≤ B)
    (small : ∀ p ∈ P \ s, p ^ e p < B^t)
    (large : B^(R^P.card*(P.card+1)) < u * ∏ p ∈ P, p ^ e p) : s.Nonempty := by
  by_contra! empty
  have h := core_size (pow_pos (show 0 < B by omega) t)
    (hu.trans (show B ≤ B^t by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ t from tp))) small
  rw [empty, sdiff_empty, ← pow_mul] at h
  exact not_lt_of_ge (h.trans (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_right _ lim))) large

/- Convert a divisor-sum transition with a small cofactor into a product equation. -/

theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)

theorem sigma_equation {s : Finset ℕ} {e : ℕ → ℕ} {u y : ℕ}
    (prime : ∀ p ∈ s, Nat.Prime p) (cop : ∀ p ∈ s, u.Coprime p)
    (step : y+1 = σ 1 (u * ∏ p ∈ s, p ^ e p)) :
    (∏ p ∈ s, (p-1)) * (y+1) = σ 1 u * ∏ p ∈ s, (p ^ (e p+1) - 1) := by
  have cp : u.Coprime (∏ p ∈ s, p ^ e p) :=
    Nat.Coprime.prod_right fun p hp => (cop p hp).pow_right _
  have hprod : σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
    apply isMultiplicative_sigma.map_prod
    intro p hp q hq hne
    exact ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne).pow _ _
  rw [step, isMultiplicative_sigma.map_mul_of_coprime cp, hprod, mul_left_comm, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [mul_comm, sigma_one_apply_prime_pow (prime p hp), geom_sum_mul_of_one_le (prime p hp).pos]

theorem sigma_trim {P s : Finset ℕ} {e : ℕ → ℕ} {B t u y : ℕ}
    (hb : 1 < B) (tp : 0 < t) (hu : 0 < u) (hu' : u ≤ B) (sub : s ⊆ P)
    (prime : ∀ p ∈ P, Nat.Prime p) (cop : ∀ p ∈ P, u.Coprime p)
    (small : ∀ p ∈ P \ s, p ^ e p < B^t)
    (step : y+1 = σ 1 (u * ∏ p ∈ P, p ^ e p)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (B^t) ^ (2*(P.card+1)) ∧
      (∏ p ∈ s, (p-1)) * (y+1) = d * ∏ p ∈ s, (p ^ (e p+1) - 1) := by
  let w := u * ∏ p ∈ P \ s, p ^ e p
  have wp : 0 < w :=
    Nat.mul_pos hu (prod_pos fun p hp => pow_pos (prime p (mem_sdiff.mp hp).1).pos _)
  have hw : w ≤ (B^t)^(P.card+1) :=
    core_size (pow_pos (by omega) _) (hu'.trans (show B ≤ B^t by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ t from tp))) small
  have wc : ∀ p ∈ s, w.Coprime p := by
    intro p hp
    apply Nat.Coprime.mul_left (cop p (sub hp))
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hq,hns⟩ := mem_sdiff.mp hq
    exact ((Nat.coprime_primes (prime q hq) (prime p (sub hp))).mpr
      (fun h => hns (h.symm ▸ hp))).pow_left _
  refine ⟨σ 1 w, sigma_pos 1 w wp.ne', ?_, sigma_equation (fun p hp => prime p (sub hp)) wc ?_⟩
  · rw [mul_comm 2, pow_mul]
    exact (sigma_sq_bound w).trans (Nat.pow_le_pow_left hw _)
  · dsimp [w]
    rw [mul_assoc, prod_sdiff sub, step]

/- A common logarithmic profile gives a common normalized ratio on the large powers. -/

theorem denom_upper {s : Finset ℕ} (d : ℕ) (dp : 0 < d) :
    (∏ p ∈ s, (p-1)) ≤ d * ∏ p ∈ s, p :=
  (Finset.prod_le_prod' (s:=s) (g:=fun p => p) (f:=fun p => p-1)
    (fun _ _ => Nat.sub_le ..)).trans (Nat.le_mul_of_pos_left _ dp)

theorem profile_bound {ι : Type*} {I : Finset ι} {P : Finset ℕ}
    {e g : ι → ℕ → ℕ} {u v y : ι → ℕ} {B : ℕ}
    (hb : 1 < B) (pr : ∀ p ∈ P, Nat.Prime p)
    (up : ∀ i ∈ I, 0 < u i) (us : ∀ i ∈ I, u i ≤ B)
    (vs : ∀ i ∈ I, v i ≤ B) (yp : ∀ i ∈ I, 0 < y i)
    (cop : ∀ i ∈ I, ∀ p ∈ P, (u i).Coprime p)
    (step : ∀ i ∈ I, y i+1 = σ 1 (u i * ∏ p ∈ P, p ^ e i p))
    (out : ∀ i ∈ I, y i = v i * ∏ p ∈ P, p ^ g i p)
    (large : ∀ i ∈ I, B ^ ((5*P.card+5)^P.card * (P.card+1)) < u i * ∏ p ∈ P, p ^ e i p)
    (same : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ P, Nat.log B (p^e i p) = Nat.log B (p^e j p))
    (same' : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ P, Nat.log B (p^g i p) = Nat.log B (p^g j p))
    (inj : Set.InjOn y I) :
    I.card ≤ (P.card+3)^(2*P.card) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨r,hr⟩
  · simp
  let k := P.card
  let R := 5*k+5
  obtain ⟨t,tp,limit,split⟩ := empty_interval P (fun p => Nat.log B (p^e r p))
    (show 0 < R by dsimp [R]; omega)
  let s := P.filter fun p => t ≤ Nat.log B (p^e r p)
  have sub : s ⊆ P := filter_subset _ _
  have small (i : ι) (hi : i ∈ I) (p : ℕ) (hp : p ∈ P \ s) : p ^ e i p < B^t := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    apply (Nat.log_lt_iff_lt_pow hb (pow_pos (pr p hp).pos _).ne').mp
    rw [same i hi r hr p hp]
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  have ne := big_nonempty hb tp limit (us r hr) (small r hr) (large r hr)
  have big (i : ι) (hi : i ∈ I) (p : ℕ) (hp : p ∈ s) : B^(t*R) ≤ p ^ e i p := by
    obtain ⟨hp,low⟩ := mem_filter.mp hp
    apply le_of_not_gt
    rw [← Nat.log_lt_iff_lt_pow hb (pow_pos (pr p hp).pos _).ne', same i hi r hr p hp]
    exact not_lt_of_ge ((split p hp).resolve_left (not_lt_of_ge low))
  have ep (i : ι) (hi : i ∈ I) (p : ℕ) (hp : p ∈ s) : 0 < e i p := by
    by_contra! h
    have z := big i hi p hp
    have hz := Nat.one_lt_pow (show t * R ≠ 0 by dsimp [R]; positivity) hb
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at z
    exact (not_lt_of_ge z) hz
  have prime : ∀ p ∈ P, 1 < p := fun p hp => (pr p hp).one_lt
  have pos : ∀ p ∈ s, 1 < p := fun p hp => prime p (sub hp)
  have cp : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (pos p hp)
  have rows := fun i hi => sigma_trim hb tp (up i hi) (us i hi) sub pr (cop i hi)
    (small i hi) (step i hi)
  choose! d dp ds eqn using rows
  have bd := fun i hi => denom_upper (s:=s) (d i) (dp i hi)
  have sk := card_le_card sub
  have rat (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      y i * (d j * ∏ p ∈ s, p ^ (e j p+1)) = y j * (d i * ∏ p ∈ s, p ^ (e i p+1)) := by
    obtain ⟨L,a,b,ya,yb,ba,bb⟩ := split_core hb prime (same' i hi j hj) (vs i hi) (vs j hj)
    obtain ⟨K,m,n,dm,dn,bm,bn⟩ := split_full hb pos
      (fun p hp => same i hi j hj p (sub hp)) (ds i hi) (ds j hj)
    have h := separation_size hb tp sk
    exact common_ratio ne pos cp (bd i hi) (bd j hj) (eqn i hi) (eqn j hj)
      ((out i hi).trans ya) ((out j hj).trans yb) (yp i hi) (yp j hj) dm dn
      (Nat.mul_le_mul bb bm) (Nat.mul_le_mul ba bn)
      (fun p hp => h.trans (big i hi p hp)) (fun p hp => h.trans (big j hj p hp))
  exact (fixed_bound pos cp ep bd eqn rat inj).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right sk 3) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ sk)))

/- Uniform bound on distinct outputs of the divisor-sum shift in a height interval.
Both endpoints may have an arbitrary small cofactor outside the prescribed primes. -/

theorem log_profile {P : Finset ℕ} {e : ℕ → ℕ} {B M u : ℕ} (hb : 1 < B)
    (pr : ∀ p ∈ P, Nat.Prime p) (up : 0 < u)
    (hi : u * (∏ p ∈ P, p ^ e p) ≤ B^M) (p : ℕ) (hp : p ∈ P) :
    Nat.log B (p ^ e p) ≤ M := by
  have part : p ^ e p ≤ ∏ q ∈ P, q ^ e q := by
    rw [← P.prod_erase_mul (fun q => q ^ e q) hp]
    exact Nat.le_mul_of_pos_left _ (prod_pos fun q hq => pow_pos (pr q (mem_erase.mp hq).2).pos _)
  have h := (part.trans (Nat.le_mul_of_pos_left _ up)).trans hi
  simpa only [Nat.log_pow hb] using Nat.log_mono_right (b:=B) h

theorem packing {ι : Type*} {I : Finset ι} {P : Finset ℕ}
    {x y : ι → ℕ} {B M : ℕ} (hb : 1 < B) (pr : ∀ p ∈ P, Nat.Prime p)
    (large : ∀ i ∈ I, B ^ ((5*P.card+5)^P.card * (P.card+1)) < x i)
    (upper : ∀ i ∈ I, x i ≤ B^M) (last : ∀ i ∈ I, y i ≤ B^M)
    (yp : ∀ i ∈ I, 0 < y i) (step : ∀ i ∈ I, y i+1 = σ 1 (x i))
    (left : ∀ i ∈ I, ∃ (u : ℕ) (e : ℕ → ℕ), u ≤ B ∧
      (∀ p ∈ P, u.Coprime p) ∧ x i = u * ∏ p ∈ P, p ^ e p)
    (right : ∀ i ∈ I, ∃ (v : ℕ) (g : ℕ → ℕ), v ≤ B ∧ y i = v * ∏ p ∈ P, p ^ g p)
    (inj : Set.InjOn y I) :
    I.card ≤ ((M+1)*(M+1))^P.card * (P.card+3)^(2*P.card) := by
  classical
  choose! u e us cop hx using left
  choose! v g vs hy using right
  have up (i : ι) (hi : i ∈ I) : 0 < u i := by
    have l := large i hi
    rw [hx i hi] at l
    exact Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) l)
  have vp (i : ι) (hi : i ∈ I) : 0 < v i := by
    have l := yp i hi
    rw [hy i hi] at l
    exact Nat.pos_of_mul_pos_right l
  let f : ι → (P → Fin (M+1) × Fin (M+1)) := fun i p =>
    (⟨(Nat.log B (p.val ^ e i p.val)) % (M+1), Nat.mod_lt _ (by omega)⟩,
     ⟨(Nat.log B (p.val ^ g i p.val)) % (M+1), Nat.mod_lt _ (by omega)⟩)
  have sig (i : ι) (hi : i ∈ I) (p : ℕ) (hp : p ∈ P) :
      ((f i ⟨p,hp⟩).1.val, (f i ⟨p,hp⟩).2.val) =
      (Nat.log B (p ^ e i p), Nat.log B (p ^ g i p)) := by
    have b := upper i hi
    have c := last i hi
    rw [hx i hi] at b
    rw [hy i hi] at c
    exact Prod.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (log_profile hb pr (up i hi) b p hp)))
      (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (log_profile hb pr (vp i hi) c p hp)))
  by_contra! bad
  have h : (univ : Finset (P → Fin (M+1) × Fin (M+1))).card *
      (P.card+3)^(2*P.card) < I.card := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe] using bad
  obtain ⟨a,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun _ _ => mem_univ _) h
  let J := I.filter (fun i => f i = a)
  have sub : J ⊆ I := filter_subset _ _
  have same (i : ι) (hi : i ∈ J) (j : ι) (hj : j ∈ J) (p : ℕ) (hp : p ∈ P) :
      (Nat.log B (p ^ e i p), Nat.log B (p ^ g i p)) =
      (Nat.log B (p ^ e j p), Nat.log B (p ^ g j p)) := by
    rw [← sig i (sub hi) p hp, ← sig j (sub hj) p hp, (mem_filter.mp hi).2, (mem_filter.mp hj).2]
  exact not_lt_of_ge (profile_bound (I:=J) (u:=u) (v:=v) (e:=e) (g:=g) hb pr
    (fun i hi => up i (sub hi)) (fun i hi => us i (sub hi)) (fun i hi => vs i (sub hi))
    (fun i hi => yp i (sub hi)) (fun i hi => cop i (sub hi))
    (fun i hi => by rw [← hx i (sub hi), step i (sub hi)]) (fun i hi => hy i (sub hi))
    (fun i hi => by rw [← hx i (sub hi)]; exact large i (sub hi))
    (fun i hi j hj p hp => (Prod.mk.inj (same i hi j hj p hp)).1)
    (fun i hi j hj p hp => (Prod.mk.inj (same i hi j hj p hp)).2)
    (inj.mono (show (J : Set ι) ⊆ I from sub))) many

/- Growth of a term whose prime powers outside a finite set form a small cofactor. -/

theorem prime_abundancy {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    σ 1 (p ^ e) ≤ 2 * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt)
  rw [geom_sum_mul_of_one_le hp.pos, pow_succ]
  have l : p ≤ 2*(p-1) := by have := hp.two_le; omega
  exact (Nat.sub_le _ _).trans (by
    rw [mul_comm 2 (p ^ e), mul_assoc]
    exact Nat.mul_le_mul_left _ l)

theorem sigma_upper {P : Finset ℕ} {e : ℕ → ℕ} {u : ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (cop : ∀ p ∈ P, u.Coprime p) :
    σ 1 (u * ∏ p ∈ P, p ^ e p) ≤ u * 2^P.card * (u * ∏ p ∈ P, p ^ e p) := by
  have cp : u.Coprime (∏ p ∈ P, p ^ e p) :=
    Nat.Coprime.prod_right fun p hp => (cop p hp).pow_right _
  have h : σ 1 (∏ p ∈ P, p ^ e p) ≤ ∏ p ∈ P, 2 * p ^ e p := by
    rw [isMultiplicative_sigma.map_prod (fun p => p ^ e p) P]
    · exact Finset.prod_le_prod' fun p hp => prime_abundancy (prime p hp) _
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne).pow _ _
  rw [isMultiplicative_sigma.map_mul_of_coprime cp]
  apply (Nat.mul_le_mul (sigma_sq_bound u) h).trans
  rw [prod_mul_distrib, prod_const]
  exact le_of_eq (by ring)

theorem dyadic_height {b E n : ℕ} (bp : 1 < b) (ep : 0 < E) (large : b^E ≤ n) :
    ∃ A ≥ b, A ^ E ≤ n ∧ n ≤ A ^ (2 * E) := by
  let j := Nat.log (b^E) n
  have r : 1 < b^E := Nat.one_lt_pow ep.ne' bp
  have jp : 0 < j := Nat.log_pos r large
  refine ⟨b^j, ?_, ?_, ?_⟩
  · simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ j from jp)
  · rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_log_le_self _ (show n ≠ 0 by omega)
  · refine (Nat.lt_pow_succ_log_self r n).le.trans ?_
    change (b^E)^(j+1) ≤ _
    rw [← pow_mul, ← pow_mul, show j*(2*E)=E*(2*j) by ring]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem interval_growth {P : Finset ℕ} {x : ℕ → ℕ} {A T L : ℕ} (ap : 1 < A)
    (pr : ∀ p ∈ P, Nat.Prime p) (ca : 2^P.card ≤ A)
    (first : x 0 ≤ A^T) (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    (exp : 0 < T+2*L)
    (small : ∀ i ≤ L, ∃ (u : ℕ) (e : ℕ → ℕ), u ^ (T+2*L) ≤ x i ∧
      (∀ p ∈ P, u.Coprime p) ∧ x i = u * ∏ p ∈ P, p ^ e p) :
    ∀ i ≤ L, x i ≤ A^(T+2*i) := by
  intro i
  induction i with
  | zero => simpa using fun _ : 0 ≤ L => first
  | succ i ih =>
    intro hi
    have h : i ≤ L := by omega
    obtain ⟨u,e,b,c,fac⟩ := small i h
    have st := sigma_upper (e:=e) pr c
    rw [← fac, ← step] at st
    have ub : u ≤ A := (Nat.pow_le_pow_iff_left exp.ne').mp
      ((b.trans (ih h)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    calc
      _ ≤ x (i+1)+1 := by omega
      _ ≤ u * 2^P.card * x i := st
      _ ≤ A * A * A^(T+2*i) := Nat.mul_le_mul (Nat.mul_le_mul ub ca) (ih h)
      _ = _ := by rw [← pow_two, ← pow_add, show 2+(T+2*i) = T+2*(i+1) by omega]

/- Fixed-length blocks of increasing sigma orbits cannot have small
cofactors outside a bounded number of primes, even if the primes vary by block. -/

theorem block_bound {P : Finset ℕ} {x : ℕ → ℕ} {D L A : ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) (inc : StrictMono x)
    (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    (Dval : D = (5*P.card+5)^P.card * (P.card+1)) (lp : 0 < L)
    (ap : 1 < A) (pa : 2^P.card ≤ A)
    (low : A^(L*(D+1)) ≤ x 0) (first : x 0 ≤ A^(2*(L*(D+1))))
    (small : ∀ i ≤ L, ∃ (u : ℕ) (e : ℕ → ℕ), u ^ (2*(L*(D+1))+2*L) ≤ x i ∧
      (∀ p ∈ P, u.Coprime p) ∧ x i = u * ∏ p ∈ P, p ^ e p) :
    L ≤ ((2*(D+1)+2+1)*(2*(D+1)+2+1))^P.card * (P.card+3)^(2*P.card) := by
  have bp : 1 < A^L := Nat.one_lt_pow lp.ne' ap
  have large (i : ℕ) : (A^L)^D < x i := by
    rw [pow_mul] at low
    exact (Nat.pow_lt_pow_right bp (Nat.lt_succ_self D)).trans_le
      (low.trans (inc.monotone (Nat.zero_le i)))
  have exp : 0 < 2*(L*(D+1))+2*L := by omega
  have hg := interval_growth ap pr pa first step exp small
  have grow (i : ℕ) (hi : i ≤ L) : x i ≤ A ^ (2*(L*(D+1))+2*L) :=
    (hg i hi).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have upper (i : ℕ) (hi : i ≤ L) : x i ≤ (A^L)^(2*(D+1)+2) := by
    rw [← pow_mul, show L*(2*(D+1)+2) = 2*(L*(D+1))+2*L by ring]
    exact grow i hi
  have parts (i : ℕ) (hi : i ≤ L) :
      ∃ (u : ℕ) (e : ℕ → ℕ), u ≤ A^L ∧ (∀ p ∈ P, u.Coprime p) ∧
        x i = u * ∏ p ∈ P, p ^ e p := by
    obtain ⟨u,e,bd,c,t⟩ := small i hi
    refine ⟨u,e,?_,c,t⟩
    have ua := (Nat.pow_le_pow_iff_left exp.ne').mp (bd.trans (grow i hi))
    exact ua.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < A by omega) (show 1 ≤ L from lp))
  have nxt (i : ℕ) (hi : i ∈ range L) : i+1 ≤ L := mem_range.mp hi
  have bound := packing (I:=range L) (x:=x) (y:=fun i => x (i+1)) bp pr
    (fun i _ => Dval ▸ large i)
    (fun i hi => upper i (Nat.le_of_lt (mem_range.mp hi)))
    (fun i hi => upper (i+1) (nxt i hi))
    (fun i _ => (Nat.zero_le _).trans_lt (large (i+1))) (fun i _ => step i)
    (fun i hi => parts i (Nat.le_of_lt (mem_range.mp hi)))
    (fun i hi => by
      obtain ⟨u,e,h,_,out⟩ := parts (i+1) (nxt i hi)
      exact ⟨u,e,h,out⟩)
    (fun {_} _ {_} _ h => Nat.succ.inj (inc.injective h))
  rwa [card_range] at bound

theorem escape (k : ℕ) : ∃ L E N : ℕ, 0 < L ∧ 0 < E ∧
    ∀ (P : Finset ℕ) (x : ℕ → ℕ), P.card = k → (∀ p ∈ P, Nat.Prime p) →
    StrictMono x → (∀ i, x (i+1)+1 = σ 1 (x i)) → N ≤ x 0 →
    ∃ i ≤ L, ∀ (u : ℕ) (e : ℕ → ℕ), (∀ p ∈ P, u.Coprime p) →
      x i = u * (∏ p ∈ P, p ^ e p) → x i < u ^ E := by
  let D := (5*k+5)^k * (k+1)
  let M := 2*(D+1)+2
  let L := ((M+1)*(M+1))^k * (k+3)^(2*k)+1
  let b := 2^k+1
  have bp : 1 < b := by dsimp [b]; have := Nat.two_pow_pos k; omega
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨L,2*(L*(D+1))+2*L,b^(L*(D+1)),lp,by omega,?_⟩
  intro P x size pr inc step start
  obtain ⟨A,ab,low,first⟩ := dyadic_height bp (show 0 < L*(D+1) by positivity) start
  by_contra! small
  have pa : 2 ^ P.card ≤ A := by rw [size]; exact le_trans (Nat.le_succ _) ab
  have ds : D = (5*P.card+5)^P.card * (P.card+1) := by rw [size]
  have h := block_bound pr inc step ds lp (bp.trans_le ab) pa low first (by
    intro i hi
    obtain ⟨u,e,c,f,t⟩ := small i hi
    exact ⟨u,e,t,c,f⟩)
  rw [size] at h
  exact (Nat.not_succ_le_self _) h

/- Outside any prescribed set of k primes, a uniformly significant part
of a term is seen in every sufficiently late block of a fixed length. -/

theorem remove_primes {P : Finset ℕ} {x : ℕ} (pr : ∀ p ∈ P, Nat.Prime p) (xp : 0 < x) :
    let u := ∏ p ∈ x.primeFactors \ P, p ^ x.factorization p
    (∀ p ∈ P, u.Coprime p) ∧ x = u * ∏ p ∈ P, p ^ x.factorization p := by
  dsimp only
  constructor
  · intro p hp
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁) (pr p hp)).mpr
      (fun h => h₂ (h.symm ▸ hp))).pow_left _
  · have part : (∏ p ∈ x.primeFactors ∩ P, p ^ x.factorization p) =
        ∏ p ∈ P, p ^ x.factorization p := by
      apply prod_subset inter_subset_right
      intro p hp hnp
      have miss : ¬ p ∣ x := fun h => hnp (mem_inter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pr p hp,h,xp.ne'⟩,hp⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd miss, pow_zero]
    rw [← part, mul_comm, prod_inter_mul_prod_sdiff]
    exact Nat.prod_primeFactors_pow_factorization xp.ne'

theorem escape_height (k : ℕ) : ∃ L E N : ℕ, 0 < L ∧ 0 < E ∧
    ∀ x : ℕ → ℕ, StrictMono x → (∀ i, x (i+1)+1 = σ 1 (x i)) →
    ∀ n ≥ N, ∀ P : Finset ℕ, P.card = k → (∀ p ∈ P, Nat.Prime p) →
    ∃ j ∈ Icc n (n+L), x j < (∏ p ∈ (x j).primeFactors \ P, p ^ (x j).factorization p) ^ E := by
  obtain ⟨L,E,N,lp,ep,esc⟩ := escape k
  refine ⟨L,E,N+1,lp,ep,?_⟩
  intro x inc step n hn P size pr
  have id (j : ℕ) : j ≤ x j := inc.id_le _
  obtain ⟨i,hi,h⟩ := esc P (fun i => x (n+i)) size pr
    (fun _ _ h => inc (Nat.add_lt_add_left h _)) (fun i => step (n+i))
    (by simpa only [add_zero] using (show N ≤ n by omega).trans (id n))
  have hx := remove_primes pr (show 0 < x (n+i) from lt_of_lt_of_le (by omega) (id (n+i)))
  exact ⟨n+i,mem_Icc.mpr ⟨by omega, by omega⟩,h _ _ hx.1 hx.2⟩

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H2 := by
  intro small windows n hn allowed
  let x : ℕ → ℕ := fun i => (fun m : ℕ => σ 1 m - 1)^[i] n
  change ∃ i, Squarefree (x i)
  by_contra! no
  have notprime (i : ℕ) : ¬ (x i).Prime := fun h => no i h.squarefree
  have step (i : ℕ) : x (i+1) = σ 1 (x i) - 1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (notprime i))
  have nz (i : ℕ) : x i ≠ 0 := (Nat.zero_lt_of_lt (gt i)).ne'
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (gt i) (notprime i)
  have edge (i : ℕ) : x (i+1) + 1 = σ 1 (x i) := by
    rw [step, Nat.sub_add_cancel (sigma_pos 1 _ (nz i))]
  have rows (i : ℕ) (ns : ¬ IsSquare (x i)) :=
    normal_form (nz i) (allowed i) ((step i) ▸
      (show ∀ a b : ℕ, x (i+1) = a*b → a.Coprime b →
        a % 12 ∈ ({0,1,4,9} : Finset ℕ) from allowed (i+1))) ns
  have form (i : ℕ) : IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2 := by
    by_cases sq : IsSquare (x i)
    · exact Or.inl sq
    obtain ⟨p, e, u, pr, res, ex, cp, val, _⟩ := rows i sq
    exact Or.inr ⟨p,e,u,pr,res,ex,cp,val⟩
  have mixed (i : ℕ) (pow : IsPrimePow (x i)) : False :=
    notprime i (prime_at_power edge form i pow)
  obtain ⟨k, cover⟩ := windows x inc gt edge mixed form
  obtain ⟨L,D,N,_,dp,esc⟩ := escape_height k
  obtain ⟨E,T,ep,h⟩ := small x inc gt edge mixed form D dp
  obtain ⟨a,ha,P,pk,pr,thin⟩ := cover L E (max N T) ep
  obtain ⟨j,hj,high⟩ := esc x inc edge a ((le_max_left ..).trans ha) P pk pr
  have jt : T ≤ j := (le_max_right ..).trans (ha.trans (Finset.mem_Icc.mp hj).1)
  have sub : (x j).primeFactors \ P ⊆ (x j).primeFactors.filter
      (fun p => (p ^ (x j).factorization p) ^ E ≤ x j) :=
    fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, thin j hj p hp⟩
  apply (not_lt_of_ge _ high)
  apply le_trans _ (h j jt)
  apply Nat.pow_le_pow_left
  apply Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
  intro p hp _
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2
