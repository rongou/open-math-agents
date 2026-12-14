import OMAStatements.S_mo_348562
import Mathlib

/-!
# Skeleton for mo-348562 (Sun: S(n)/T(n) → 1 over p = s² + t², s odd, t even)

Route: Hecke equidistribution for ℤ[i], qualitative. Plan and paper proofs: PLAN.md next to this file.

* Part 1 (`OWNER: part1`): reduction of S, T to the weighted sums `W h n` over pairs, the final ratio.
* Part 2 (`OWNER: part2`): odd polynomial approximation and the moment step (Weyl, finitely many k).
* Part 3 (`OWNER: part3`): from the Hecke prime number theorem to prime sums over pairs, Abel summation.
* Part 4 (`OWNER: part4`): Gaussian arithmetic: the coefficients `heckeCoeff` (a Dirichlet
  convolution of two completely multiplicative functions) equal the lattice sums; uniqueness of
  pairs; the logarithmic derivative; the 3-4-1 inequality.
* Part 5 (`OWNER: part5`): lattice-point estimate.
* Part 6 (`OWNER: part6`): continuation `heckeEnt`, non-vanishing on `re s ≥ 1`.
* Part 7 (`OWNER: part7`): Wiener–Ikehara (port of the checked file
  `proofs/Erdos969.erdos_969.variants.prime_number_theorem.lean`, sections up to `end PNTX_Wiener`,
  from PrimeNumberTheoremAnd, Apache 2.0, keep attribution) and the Hecke prime number theorem.
-/

namespace OMA.Hecke348562

open Complex Filter Topology Finset

/-! ## Definitions -/

/-- The pairs `(s, t)` of positive integers with `s` odd, `t` even and `s ^ 2 + t ^ 2 = m`. -/
def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m) ×ˢ (Icc 1 m)).filter
    (fun q => q.1 % 2 = 1 ∧ q.2 % 2 = 0 ∧ q.1 ^ 2 + q.2 ^ 2 = m)

/-- The primes `p ≤ n`. -/
def primesUpTo (n : ℕ) : Finset ℕ := (range (n + 1)).filter Nat.Prime

/-- `cos 2θ = (s² - t²)/(s² + t²)` for the pair `q = (s, t)`. -/
noncomputable def cosArg (q : ℕ × ℕ) : ℝ :=
  ((q.1 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2) / ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)

/-- `u = (s + i t)² / (s² + t²) = e^{2iθ}` for the pair `q = (s, t)`. -/
noncomputable def uChar (q : ℕ × ℕ) : ℂ :=
  ((q.1 : ℂ) + (q.2 : ℂ) * I) ^ 2 / ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2)

/-- The weighted sum `W h n = ∑_{p ≤ n prime} ∑_{(s,t) pair of p} √p h(cos 2θ)`. -/
noncomputable def W (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, ∑ q ∈ pairs p, Real.sqrt p * h (cosArg q)

/-- `s / √p` as a function of `cos 2θ`. -/
noncomputable def hS (c : ℝ) : ℝ := Real.sqrt ((1 + c) / 2)

/-- `t / √p` as a function of `cos 2θ`. -/
noncomputable def hT (c : ℝ) : ℝ := Real.sqrt ((1 - c) / 2)

/-- The local parameter `α_k(p)`: `u^k` for the pair of `p ≡ 1 mod 4`, `1` for `p ≡ 3 mod 4`. -/
noncomputable def alpha (k p : ℕ) : ℂ :=
  (∑ q ∈ pairs p, uChar q ^ k) + if p % 4 = 3 then 1 else 0

/-- The local parameter `β_k(p)`: `conj(u)^k` for `p ≡ 1 mod 4`, `-1` for `p ≡ 3 mod 4`. -/
noncomputable def beta (k p : ℕ) : ℂ :=
  (∑ q ∈ pairs p, (starRingEnd ℂ (uChar q)) ^ k) - if p % 4 = 3 then 1 else 0

/-- The completely multiplicative function with values `g p` at primes. -/
noncomputable def cmulAF (g : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p e => g p ^ e, if_pos rfl⟩

/-- Coefficients of the Hecke L-function `L(s, λ_k)` of `ℚ(i)` (odd part):
`a_k = α_k^• ⋆ β_k^•`. -/
noncomputable def heckeCoeff (k : ℕ) : ArithmeticFunction ℂ :=
  cmulAF (alpha k) * cmulAF (beta k)

/-- Von Mangoldt function of `L(s, λ_k)`: `(α_k^m + β_k^m) log p` at `p^m` (a real number). -/
noncomputable def heckeLam (k n : ℕ) : ℝ :=
  (cmulAF (alpha k) n + cmulAF (beta k) n).re * ArithmeticFunction.vonMangoldt n

/-- Lattice form of the coefficients: `½ ∑_{a odd, b even, a²+b²=n} ((a+bi)²/n)^k`. -/
noncomputable def latticeCoeff (k n : ℕ) : ℂ :=
  (1 / 2 : ℂ) * ∑ a ∈ Icc (-(n : ℤ)) n, ∑ b ∈ Icc (-(n : ℤ)) n,
    if a % 2 = 1 ∧ b % 2 = 0 ∧ a ^ 2 + b ^ 2 = n then
      (((a : ℂ) + (b : ℂ) * I) ^ 2 / (n : ℂ)) ^ k else 0

/-- Remainder of the partial sums of `heckeCoeff k` after the main term `π t / 8` (only `k = 0`). -/
noncomputable def heckeErr (k : ℕ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, heckeCoeff k n) - if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * t else 0

/-- The continuation: `L(s, λ_k)` for `k ≠ 0`, and `(s - 1) L(s, λ_0)` for `k = 0`, on `re s > 1/2`. -/
noncomputable def heckeEnt (k : ℕ) (s : ℂ) : ℂ :=
  (if k = 0 then s - 1 else 1) * s * (∫ t in Set.Ioi (1 : ℝ), heckeErr k t * (t : ℂ) ^ (-(s + 1)))
    + if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * s else 0

/-! ## Part 4: Gaussian arithmetic -/

lemma h4_pairs_mem {m : ℕ} {q : ℕ × ℕ} : q ∈ pairs m ↔
    ((1 ≤ q.1 ∧ q.1 ≤ m) ∧ 1 ≤ q.2 ∧ q.2 ≤ m) ∧ q.1 % 2 = 1 ∧ q.2 % 2 = 0 ∧ q.1 ^ 2 + q.2 ^ 2 = m := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]

lemma h4_two_sq {a b c d p : ℕ} (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p)
    (hX : p ∣ a * c + b * d) (ha : 1 ≤ a) (hc : 1 ≤ c) : a = c ∧ b = d := by
  obtain ⟨m, hm⟩ := hX
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  have hcd' : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = p := by exact_mod_cast hcd
  have hm' : (a : ℤ) * c + b * d = p * m := by exact_mod_cast hm
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hb' : (0 : ℤ) ≤ b := by positivity
  have hd' : (0 : ℤ) ≤ d := by positivity
  have hsq : ((a : ℤ) * c + b * d) ^ 2 + ((a : ℤ) * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * hab' + (p : ℤ) * hcd'
  have hp1 : (1 : ℤ) ≤ p := by nlinarith
  have hX : (a : ℤ) * c + b * d = p := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · simp only [Nat.cast_zero, mul_zero] at hm'
        nlinarith
      · simpa using hm'
    · exfalso
      have h2 : (2 : ℤ) ≤ m := by exact_mod_cast h
      have e : ((p : ℤ) * m) ^ 2 ≤ (p : ℤ) ^ 2 := by
        rw [← hm']; nlinarith [sq_nonneg ((a : ℤ) * d - b * c)]
      have e2 : 2 * (p : ℤ) ≤ p * m := by nlinarith
      have e3 := pow_le_pow_left₀ (by linarith) e2 2
      nlinarith
  have h2 : (a : ℤ) * d = b * c := by
    have : ((a : ℤ) * d - b * c) ^ 2 = 0 := by rw [hX] at hsq; linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h3 : ((a : ℤ) ^ 2 - c ^ 2) * p = 0 := by
    linear_combination (-(a : ℤ) ^ 2) * hcd' + (c : ℤ) ^ 2 * hab' + ((a : ℤ) * d + b * c) * h2
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have h4 : a ^ 2 = c ^ 2 := by
    have := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hp0)
    exact_mod_cast this
  have hac : a = c := Nat.pow_left_injective two_ne_zero h4
  subst hac
  have hbd : b ^ 2 = d ^ 2 := by omega
  exact ⟨rfl, Nat.pow_left_injective two_ne_zero hbd⟩

-- OWNER: part4
/-- A prime has at most one pair (uniqueness of `p = s² + t²`, `s` odd, `t` even). -/
lemma pairs_card_le_one {p : ℕ} (hp : p.Prime) : (pairs p).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨⟨⟨ha1, -⟩, hb1, -⟩, ha, hb, hab⟩ := h4_pairs_mem.1 hx
  obtain ⟨⟨⟨hc1, -⟩, hd1, -⟩, hc, hd, hcd⟩ := h4_pairs_mem.1 hy
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only at *
  have key : p ∣ (a * c + b * d) * (a * d + b * c) :=
    ⟨c * d + a * b, by
      calc _ = c * d * (a ^ 2 + b ^ 2) + a * b * (c ^ 2 + d ^ 2) := by ring
        _ = _ := by rw [hab, hcd]; ring⟩
  rcases (Nat.Prime.dvd_mul hp).1 key with h | h
  · obtain ⟨e1, e2⟩ := h4_two_sq hab hcd h ha1 hc1
    rw [e1, e2]
  · obtain ⟨e1, -⟩ := h4_two_sq hab (by rw [add_comm]; exact hcd) h ha1 hd1
    omega

lemma h4_cm_def (g : ℕ → ℂ) (n : ℕ) :
    cmulAF g n = if n = 0 then 0 else n.factorization.prod fun p e => g p ^ e := rfl

lemma h4_cm_ppow (g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (m : ℕ) : cmulAF g (p ^ m) = g p ^ m := by
  rw [h4_cm_def, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

lemma h4_cm_one (g : ℕ → ℂ) : cmulAF g 1 = 1 := by
  simpa using h4_cm_ppow g Nat.prime_two 0

lemma h4_cm_mul (g : ℕ → ℂ) (a b : ℕ) : cmulAF g (a * b) = cmulAF g a * cmulAF g b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [h4_cm_def, h4_cm_def, h4_cm_def, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb,
    Nat.factorization_mul ha hb,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma h4_pairs_mod {m : ℕ} {q : ℕ × ℕ} (hq : q ∈ pairs m) : m % 4 = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := h4_pairs_mem.1 hq
  obtain ⟨a, ha⟩ : ∃ a, q.1 = 2 * a + 1 := ⟨q.1 / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q.2 = 2 * b := ⟨q.2 / 2, by omega⟩
  have : m = 4 * (a ^ 2 + a + b ^ 2) + 1 := by rw [← h3, ha, hb]; ring
  rw [this, Nat.mul_add_mod]

lemma h4_pairs_ne {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) (h2 : p ≠ 2) : (pairs p).Nonempty := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
  have hsq : ∀ x : ℕ, x ^ 2 ≠ p := fun x hx => absurd ((hp.pow_eq_iff).1 hx).2 (by norm_num)
  have hpar : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := fun x => by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  have hla := Nat.le_self_pow two_ne_zero a
  have hlb := Nat.le_self_pow two_ne_zero b
  have hpa := hpar a
  have hpb := hpar b
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have hb : b % 2 = 1 := by omega
    have ha0 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; exact absurd (by simpa using hab) (hsq b)
      · exact h
    exact ⟨(b, a), h4_pairs_mem.2 ⟨⟨⟨by omega, by omega⟩, ha0, by omega⟩, hb, ha, by rw [add_comm]; exact hab⟩⟩
  · have hb : b % 2 = 0 := by omega
    have hb0 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; exact absurd (by simpa using hab) (hsq a)
      · exact h
    exact ⟨(a, b), h4_pairs_mem.2 ⟨⟨⟨by omega, by omega⟩, hb0, by omega⟩, ha, hb, hab⟩⟩

lemma h4_tri {p : ℕ} (hp : p.Prime) :
    (p = 2 ∧ ∀ k, alpha k p = 0 ∧ beta k p = 0) ∨
    (p % 4 = 3 ∧ pairs p = ∅ ∧ ∀ k, alpha k p = 1 ∧ beta k p = -1) ∨
    (∃ q ∈ pairs p, pairs p = {q} ∧ ∀ k, alpha k p = uChar q ^ k ∧
      beta k p = starRingEnd ℂ (uChar q) ^ k) := by
  by_cases h3 : p % 4 = 3
  · have he : pairs p = ∅ :=
      Finset.eq_empty_of_forall_notMem fun q hq => by have := h4_pairs_mod hq; omega
    exact Or.inr (Or.inl ⟨h3, he, fun k => by simp [alpha, beta, he, h3]⟩)
  by_cases h2 : p = 2
  · subst h2
    have he : pairs 2 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun q hq => by have := h4_pairs_mod hq; omega
    exact Or.inl ⟨rfl, fun k => by simp [alpha, beta, he]⟩
  obtain ⟨q, hq⟩ := h4_pairs_ne hp h3 h2
  have hs : pairs p = {q} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hq, fun x hx => Finset.card_le_one.1 (pairs_card_le_one hp) x hx q hq⟩
  exact Or.inr (Or.inr ⟨q, hq, hs, fun k => by simp [alpha, beta, hs, h3]⟩)

lemma h4_uChar_norm {q : ℕ × ℕ} (hq : 1 ≤ q.1) : ‖uChar q‖ = 1 := by
  have h1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by positivity
  have e1 : ((q.1 : ℂ) + (q.2 : ℂ) * I) = ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I := by simp
  have e2 : ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) = (((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ) : ℂ) := by simp
  rw [uChar, e1, e2, norm_div, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I,
    Complex.norm_of_nonneg hpos.le, div_self hpos.ne']

lemma h4_hmul (k : ℕ) : (heckeCoeff k).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.mul ⟨h4_cm_one _, fun {m n} _ => h4_cm_mul _ m n⟩
    ⟨h4_cm_one _, fun {m n} _ => h4_cm_mul _ m n⟩

lemma h4_hppow (k : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    heckeCoeff k (p ^ j) = ∑ i ∈ range (j + 1), alpha k p ^ i * beta k p ^ (j - i) := by
  rw [heckeCoeff, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => cmulAF (alpha k) x * cmulAF (beta k) y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hp.pos, h4_cm_ppow _ hp,
    h4_cm_ppow _ hp]

lemma h4_geom (x y : ℂ) (j : ℕ) : ∑ i ∈ range (j + 1 + 1), x ^ i * y ^ (j + 1 - i) =
    y * ∑ i ∈ range (j + 1), x ^ i * y ^ (j - i) + x ^ (j + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show j + 1 - i = j - i + 1 by have := Finset.mem_range.1 hi; omega, pow_succ]
  ring

lemma h4_Nrec (k : ℕ) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    heckeCoeff k n = (alpha k p + beta k p) * heckeCoeff k (n / p) -
      alpha k p * beta k p * if p ^ 2 ∣ n then heckeCoeff k (n / p ^ 2) else 0 := by
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hmul : ∀ j, heckeCoeff k (p ^ j * m) = heckeCoeff k (p ^ j) * heckeCoeff k m := fun j =>
    (h4_hmul k).map_mul_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).pow_left j)
  obtain _ | j := e
  · simp at hpn
    exact absurd hpn hpm
  have e1 : p ^ (j + 1) * m / p = p ^ j * m := by
    rw [pow_succ, mul_comm (p ^ j) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [e1, hmul, hmul, h4_hppow k hp, h4_hppow k hp]
  obtain _ | j := j
  · have : ¬ p ^ 2 ∣ p ^ (0 + 1) * m := fun h => hpm (by
      rw [pow_two, zero_add, pow_one] at h
      exact (Nat.mul_dvd_mul_iff_left hp.pos).1 h)
    rw [if_neg this]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      pow_zero, pow_one, one_mul, mul_one]
    ring
  · have hd : p ^ 2 ∣ p ^ (j + 1 + 1) * m := ⟨p ^ j * m, by ring⟩
    have e2 : p ^ (j + 1 + 1) * m / p ^ 2 = p ^ j * m := by
      rw [show p ^ (j + 1 + 1) * m = p ^ 2 * (p ^ j * m) by ring,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    rw [if_pos hd, e2, hmul, h4_hppow k hp, h4_geom _ _ (j + 1), h4_geom _ _ j]
    ring

lemma h4_A_mul (c w : GaussianInt) (hc1 : c.re % 2 = 1) (hc2 : c.im % 2 = 0) :
    (c * w).re % 2 = w.re % 2 ∧ (c * w).im % 2 = w.im % 2 := by
  obtain ⟨a, ha⟩ : ∃ a, c.re = 2 * a + 1 := ⟨c.re / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, c.im = 2 * b := ⟨c.im / 2, by omega⟩
  have e1 : (c * w).re = w.re + 2 * (a * w.re - b * w.im) := by
    rw [Zsqrtd.re_mul, ha, hb]; ring
  have e2 : (c * w).im = w.im + 2 * (a * w.im + b * w.re) := by
    rw [Zsqrtd.im_mul, ha, hb]; ring
  rw [e1, e2, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]
  exact ⟨rfl, rfl⟩

lemma h4_normA (z : GaussianInt) (h1 : z.re % 2 = 1) (h2 : z.im % 2 = 0) : z.norm % 4 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, z.re = 2 * a + 1 := ⟨z.re / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by omega⟩
  have : z.norm = 1 + 4 * (a ^ 2 + a + b ^ 2) := by rw [Zsqrtd.norm_def, ha, hb]; ring
  simp [this, Int.add_mul_emod_self_left]

lemma h4_dvd_star {c z : GaussianInt} (h : c ∣ star z) : star c ∣ z := by
  obtain ⟨w, hw⟩ := h
  exact ⟨star w, by rw [← star_star z, hw, star_mul']⟩

lemma h4_prime {c : GaussianInt} {p : ℕ} (hp : p.Prime) (hc : c.norm = p) : Prime c := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.2 hu
    rw [hc] at this
    simp at this
    exact hp.ne_one this
  · have h1 : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hc]
      simp
    rcases Nat.prime_mul_iff.1 (by rw [h1]; exact hp) with ⟨-, hb⟩ | ⟨-, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.1 hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 ha)

open scoped Classical in
lemma h4_M (S : ℕ → Finset GaussianInt)
    (hS : ∀ n z, z ∈ S n ↔ z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n)
    (f : GaussianInt → ℂ) (hf : ∀ z w, f (z * w) = f z * f w) (c : GaussianInt)
    (hc1 : c.re % 2 = 1) (hc2 : c.im % 2 = 0) (n : ℕ) :
    ∑ z ∈ (S n).filter (fun z => c ∣ z), f z =
      if c.norm.natAbs ∣ n then f c * ∑ w ∈ S (n / c.norm.natAbs), f w else 0 := by
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc1; simp at hc1
  have hN : (c.norm.natAbs : ℤ) = c.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg c)
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    rw [hm, Nat.mul_div_cancel_left _ (Int.natAbs_pos.2 (GaussianInt.norm_pos.2 hc0).ne'),
      Finset.mul_sum]
    have hnm : ((c.norm.natAbs * m : ℕ) : ℤ) = c.norm * m := by rw [Nat.cast_mul, hN]
    refine Finset.sum_nbij' (fun z => z / c) (fun w => c * w) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz1, w, rfl⟩ := Finset.mem_filter.1 hz
      rw [mul_div_cancel_left₀ _ hc0]
      obtain ⟨h1, h2, h3⟩ := (hS _ _).1 hz1
      have := h4_A_mul c w hc1 hc2
      refine (hS _ _).2 ⟨by omega, by omega, ?_⟩
      rw [Zsqrtd.norm_mul, hnm] at h3
      exact mul_left_cancel₀ (GaussianInt.norm_pos.2 hc0).ne' h3
    · intro w hw
      obtain ⟨h1, h2, h3⟩ := (hS _ _).1 hw
      have := h4_A_mul c w hc1 hc2
      refine Finset.mem_filter.2 ⟨(hS _ _).2 ⟨by omega, by omega, ?_⟩, dvd_mul_right c w⟩
      rw [Zsqrtd.norm_mul, h3, hnm]
    · intro z hz
      exact EuclideanDomain.mul_div_cancel' hc0 (Finset.mem_filter.1 hz).2
    · intro w _
      exact mul_div_cancel_left₀ w hc0
    · intro z hz
      obtain ⟨-, w, rfl⟩ := Finset.mem_filter.1 hz
      rw [mul_div_cancel_left₀ _ hc0, hf]
  · refine Finset.sum_eq_zero fun z hz => absurd ?_ hd
    obtain ⟨hz1, w, rfl⟩ := Finset.mem_filter.1 hz
    obtain ⟨-, -, h3⟩ := (hS _ _).1 hz1
    refine ⟨w.norm.natAbs, ?_⟩
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, h3]
    simp

open scoped Classical in
lemma h4_split (S : ℕ → Finset GaussianInt)
    (hS : ∀ n z, z ∈ S n ↔ z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n)
    (f : GaussianInt → ℂ) (hf : ∀ z w, f (z * w) = f z * f w) {p n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) {q : ℕ × ℕ} (hq : q ∈ pairs p) :
    ∑ z ∈ S n, f z = f ⟨q.1, q.2⟩ * ∑ z ∈ S (n / p), f z + f ⟨q.1, -q.2⟩ * ∑ z ∈ S (n / p), f z -
      if p ^ 2 ∣ n then f p * ∑ z ∈ S (n / p ^ 2), f z else 0 := by
  obtain ⟨⟨⟨hs1, -⟩, ht1, -⟩, hs, ht, hst⟩ := h4_pairs_mem.1 hq
  have hp4 := h4_pairs_mod hq
  have hs2 := Nat.le_self_pow two_ne_zero q.1
  have ht2 := Nat.le_self_pow two_ne_zero q.2
  rw [← Zsqrtd.star_mk]
  generalize hπ : (⟨q.1, q.2⟩ : GaussianInt) = π
  have hNπ : π.norm = p := by
    rw [← hπ, Zsqrtd.norm_def, ← hst]
    dsimp only
    push_cast
    ring
  have hπ1 : π.re % 2 = 1 := by rw [← hπ]; dsimp only; omega
  have hπ2 : π.im % 2 = 0 := by rw [← hπ]; dsimp only; omega
  have hπ1' : (star π).re % 2 = 1 := by rw [← hπ, Zsqrtd.star_mk]; dsimp only; omega
  have hπ2' : (star π).im % 2 = 0 := by rw [← hπ, Zsqrtd.star_mk]; dsimp only; omega
  have hpπ : (p : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hNπ, Int.cast_natCast]
  have hP := h4_prime hp hNπ
  have hP' := h4_prime hp (by rw [Zsqrtd.norm_conj, hNπ])
  have hnd : ¬ star π ∣ π := by
    intro h
    have e : π + star π = ((2 * q.1 : ℤ) : GaussianInt) := by
      rw [← hπ, Zsqrtd.star_mk]
      ext <;> simp
      ring
    obtain ⟨w, hw⟩ : star π ∣ ((2 * q.1 : ℤ) : GaussianInt) := e ▸ dvd_add h dvd_rfl
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_intCast, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hNπ] at this
    have hd : (p : ℤ) ∣ ((2 * q.1 * (2 * q.1) : ℕ) : ℤ) := ⟨w.norm, by push_cast; linarith⟩
    rw [Int.natCast_dvd_natCast] at hd
    have hp2 := hp.two_le
    rcases hp.dvd_mul.1 hd with h3 | h3 <;> rcases hp.dvd_mul.1 h3 with h4 | h4
    all_goals first
      | have := Nat.le_of_dvd two_pos h4; omega
      | have := Nat.le_of_dvd hs1 h4; omega
  have hzn : ∀ z ∈ S n, π ∣ z ∨ star π ∣ z := fun z hz => by
    obtain ⟨-, -, h3⟩ := (hS n z).1 hz
    have e : (n : GaussianInt) = z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, h3, Int.cast_natCast]
    have h1 : π ∣ (p : GaussianInt) := hpπ ▸ dvd_mul_right π (star π)
    have : π ∣ z * star z := by rw [← e]; exact h1.trans (Nat.cast_dvd_cast hpn)
    rcases hP.dvd_or_dvd this with h | h
    · exact Or.inl h
    · exact Or.inr (h4_dvd_star h)
  have hb : ∀ z, π ∣ z → star π ∣ z → (p : GaussianInt) ∣ z := fun z h1 h2 => by
    obtain ⟨w, rfl⟩ := h1
    rcases hP'.dvd_or_dvd h2 with h | h
    · exact absurd h hnd
    · rw [hpπ]; exact mul_dvd_mul_left π h
  have hc : ∀ z, (p : GaussianInt) ∣ z → π ∣ z ∧ star π ∣ z := fun z h => by
    rw [hpπ] at h
    exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  have hIE : ∑ z ∈ S n, f z = ∑ z ∈ (S n).filter (fun z => π ∣ z), f z +
      ∑ z ∈ (S n).filter (fun z => star π ∣ z), f z -
      ∑ z ∈ (S n).filter (fun z => (p : GaussianInt) ∣ z), f z := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases h1 : π ∣ z <;> by_cases h2 : star π ∣ z
    · rw [if_pos h1, if_pos h2, if_pos (hb z h1 h2)]; ring
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 (hc z h).2]; ring
    · rw [if_neg h1, if_pos h2, if_neg fun h => h1 (hc z h).1]; ring
    · exact absurd (hzn z hz) (by tauto)
  have e1 : π.norm.natAbs = p := by rw [hNπ]; simp
  have e2 : (star π).norm.natAbs = p := by rw [Zsqrtd.norm_conj, e1]
  have e3 : (p : GaussianInt).norm.natAbs = p ^ 2 := by
    rw [Zsqrtd.norm_natCast, Int.natAbs_mul]; simp [sq]
  rw [hIE, h4_M S hS f hf π hπ1 hπ2, h4_M S hS f hf (star π) hπ1' hπ2',
    h4_M S hS f hf (p : GaussianInt) (by rw [Zsqrtd.re_natCast]; omega) (by simp), e1, e2, e3,
    if_pos hpn, if_pos hpn]

open scoped Classical in
lemma h4_Grec (S : ℕ → Finset GaussianInt)
    (hS : ∀ n z, z ∈ S n ↔ z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n)
    (f : GaussianInt → ℂ) (hf : ∀ z w, f (z * w) = f z * f w) (k : ℕ) {p n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hfp : f p = 1)
    (hfq : ∀ q ∈ pairs p, f ⟨q.1, q.2⟩ = alpha k p ∧ f ⟨q.1, -q.2⟩ = beta k p) :
    ∑ z ∈ S n, f z = (alpha k p + beta k p) * ∑ z ∈ S (n / p), f z -
      alpha k p * beta k p * if p ^ 2 ∣ n then ∑ z ∈ S (n / p ^ 2), f z else 0 := by
  have e3 : (p : GaussianInt).norm.natAbs = p ^ 2 := by
    rw [Zsqrtd.norm_natCast, Int.natAbs_mul]; simp [sq]
  rcases h4_tri hp with ⟨rfl, h⟩ | ⟨h3, -, h⟩ | ⟨q, hq, -, h⟩
  · rw [(h k).1, (h k).2]
    simp only [add_zero, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := (hS n z).1 hz
    have h4 := h4_normA z h1 h2
    obtain ⟨m, rfl⟩ := hpn
    rw [h3] at h4
    push_cast at h4
    omega
  · have := Fact.mk hp
    have hP := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
    have hall : ∀ z ∈ S n, (p : GaussianInt) ∣ z := fun z hz => by
      obtain ⟨-, -, h3⟩ := (hS n z).1 hz
      have e : (n : GaussianInt) = z * star z := by
        rw [← Zsqrtd.norm_eq_mul_conj, h3, Int.cast_natCast]
      have : (p : GaussianInt) ∣ z * star z := by rw [← e]; exact Nat.cast_dvd_cast hpn
      rcases hP.dvd_or_dvd this with h | h
      · exact h
      · simpa [star_natCast] using h4_dvd_star h
    rw [← Finset.filter_true_of_mem hall,
      h4_M S hS f hf _ (by rw [Zsqrtd.re_natCast]; omega) (by simp) n, e3, hfp, one_mul,
      (h k).1, (h k).2]
    split_ifs <;> ring
  · obtain ⟨hA, hB⟩ := hfq q hq
    have hu := h4_uChar_norm (h4_pairs_mem.1 hq).1.1.1
    have hab : alpha k p * beta k p = 1 := by
      rw [(h k).1, (h k).2, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp
    rw [h4_split S hS f hf hp hpn hq, hA, hB, hfp, hab]
    split_ifs <;> ring

lemma h4_ind (S : ℕ → Finset GaussianInt)
    (hS : ∀ n z, z ∈ S n ↔ z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n)
    (f : GaussianInt → ℂ) (hf : ∀ z w, f (z * w) = f z * f w) (k : ℕ)
    (h1 : ∑ z ∈ S 1, f z = 2) (hfp : ∀ p : ℕ, p.Prime → f p = 1)
    (hfq : ∀ p : ℕ, p.Prime → ∀ q ∈ pairs p, f ⟨q.1, q.2⟩ = alpha k p ∧ f ⟨q.1, -q.2⟩ = beta k p)
    (n : ℕ) : 0 < n → ∑ z ∈ S n, f z = 2 * heckeCoeff k n := by
  refine Nat.strong_induction_on n fun n ih hn => ?_
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [h1, (h4_hmul k).map_one, mul_one]
  have hp := Nat.minFac_prime hn1
  have hpn := Nat.minFac_dvd n
  rw [h4_Grec S hS f hf k hp hpn (hfp _ hp) (hfq _ hp), h4_Nrec k hp hn hpn,
    ih _ (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)]
  split_ifs with h2
  · rw [ih _ (Nat.div_lt_self hn (by nlinarith [hp.two_le]))
      (Nat.div_pos (Nat.le_of_dvd hn h2) (pow_pos hp.pos 2))]
    ring
  · ring

-- OWNER: part4
/-- The Euler-product coefficients equal the lattice sums (unique factorisation in `ℤ[i]`). -/
lemma heckeCoeff_eq_latticeCoeff (k n : ℕ) (hn : 0 < n) : heckeCoeff k n = latticeCoeff k n := by
  let S : ℕ → Finset GaussianInt := fun n =>
    ((Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).image
      (fun x : ℤ × ℤ => (⟨x.1, x.2⟩ : GaussianInt))).filter
      (fun z => z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n)
  let f : GaussianInt → ℂ := fun z => (GaussianInt.toComplex z ^ 2 / (z.norm : ℂ)) ^ k
  have hS : ∀ n z, z ∈ S n ↔ z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ z.norm = n := by
    intro n z
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩, h⟩⟩ <;>
    · have hN : z.re ^ 2 + z.im ^ 2 = n := by rw [← h.2.2, Zsqrtd.norm_def]; ring
      dsimp only
      nlinarith [Int.le_self_sq z.re, Int.le_self_sq (-z.re), Int.le_self_sq z.im,
        Int.le_self_sq (-z.im), sq_nonneg z.re, sq_nonneg z.im]
  have hf : ∀ z w, f (z * w) = f z * f w := by
    intro z w
    simp only [f, map_mul, Zsqrtd.norm_mul, Int.cast_mul]
    rw [← mul_pow]
    congr 1
    ring
  have hstar : ∀ z, f (star z) = starRingEnd ℂ (f z) := by
    intro z
    simp only [f, GaussianInt.toComplex_star, Zsqrtd.norm_conj, map_pow, map_div₀, map_intCast]
  have hL : latticeCoeff k n = (1 / 2) * ∑ z ∈ S n, f z := by
    rw [latticeCoeff]
    congr 1
    simp only [S, Finset.sum_filter]
    rw [Finset.sum_image (fun x _ y _ h => by simpa [Prod.ext_iff] using h), Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hN : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by rw [Zsqrtd.norm_def]; ring
    dsimp only [f]
    rw [hN, GaussianInt.toComplex_def']
    split_ifs with h
    · rw [h.2.2, Int.cast_natCast]
    · rfl
  have h1 : ∑ z ∈ S 1, f z = 2 := by
    have e : S 1 = {1, -1} := by
      ext z
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hN : z.re * z.re + z.im * z.im = 1 := by
          rw [Zsqrtd.norm_def] at h3; push_cast at h3; linarith
        have him1 : z.im * z.im ≤ 1 := by nlinarith [mul_self_nonneg z.re]
        have him : z.im = 0 := by
          have : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
          omega
        rw [him, mul_zero, add_zero, Int.mul_eq_one_iff_eq_one_or_neg_one] at hN
        rcases hN with ⟨hr, -⟩ | ⟨hr, -⟩
        · left; ext <;> simp [hr, him]
        · right; ext <;> simp [hr, him]
      · rintro (rfl | rfl) <;> norm_num [Zsqrtd.norm_def]
    have hne : (1 : GaussianInt) ≠ -1 := fun h => by
      have := congrArg Zsqrtd.re h
      norm_num at this
    rw [e, Finset.sum_pair hne]
    simp [f, Zsqrtd.norm_def]
    norm_num
  have hfp : ∀ p : ℕ, p.Prime → f p = 1 := by
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [f, map_natCast, Zsqrtd.norm_natCast]
    push_cast
    rw [← sq, div_self (pow_ne_zero 2 hp0), one_pow]
  have hfq : ∀ p : ℕ, p.Prime → ∀ q ∈ pairs p,
      f ⟨q.1, q.2⟩ = alpha k p ∧ f ⟨q.1, -q.2⟩ = beta k p := by
    intro p hp q hq
    rcases h4_tri hp with ⟨rfl, -⟩ | ⟨-, he, -⟩ | ⟨q0, -, hs, h⟩
    · exact absurd (h4_pairs_mod hq) (by norm_num)
    · rw [he] at hq
      simp at hq
    · rw [hs, Finset.mem_singleton] at hq
      subst hq
      have e1 : f ⟨q.1, q.2⟩ = uChar q ^ k := by
        simp only [f, uChar, GaussianInt.toComplex_def', Zsqrtd.norm_def]
        push_cast
        congr 2
        ring
      rw [(h k).1, (h k).2, ← map_pow, ← e1, ← hstar, Zsqrtd.star_mk]
      exact ⟨rfl, rfl⟩
  rw [hL, h4_ind S hS f hf k h1 hfp hfq n hn]
  ring

-- OWNER: part4
/-- The value of `heckeLam` at a prime (no uniqueness needed: it is `α_k(p) + β_k(p)`). -/
lemma heckeLam_prime (k : ℕ) {p : ℕ} (hp : p.Prime) :
    heckeLam k p = 2 * (∑ q ∈ pairs p, (uChar q ^ k).re) * Real.log p := by
  have hc : ∀ g : ℕ → ℂ, cmulAF g p = g p := by
    intro g
    simp [cmulAF, hp.ne_zero, hp.factorization, Finsupp.prod_single_index]
  rw [heckeLam, hc, hc, ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [alpha, beta, add_re, sub_re, re_sum, ← map_pow, conj_re]
  split_ifs <;> simp <;> left <;> ring

lemma h4_lam_ppow (k : ℕ) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    heckeLam k (p ^ m) = (alpha k p ^ m + beta k p ^ m).re * Real.log p := by
  rw [heckeLam, h4_cm_ppow _ hp, h4_cm_ppow _ hp, ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]

lemma h4_lam_np (k : ℕ) {n : ℕ} (hn : ¬ IsPrimePow n) : heckeLam k n = 0 := by
  rw [heckeLam, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn, mul_zero]

lemma h4_pp_re (k : ℕ) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    |(alpha k p ^ m + beta k p ^ m).re| ≤ (alpha 0 p ^ m + beta 0 p ^ m).re ∧
    (alpha 0 p ^ m + beta 0 p ^ m).re ≤ 2 ∧ (alpha k p ^ m + beta k p ^ m).im = 0 := by
  rcases h4_tri hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨q, hq, -, h⟩
  · simp [h, zero_pow hm.ne']
  · simp only [(h k).1, (h k).2, (h 0).1, (h 0).2]
    rcases neg_one_pow_eq_or ℂ m with e | e <;> rw [e] <;> norm_num
  · have hu := h4_uChar_norm (h4_pairs_mem.1 hq).1.1.1
    have e : ∀ j, alpha j p ^ m + beta j p ^ m = ((2 * (uChar q ^ (j * m)).re : ℝ) : ℂ) :=
      fun j => by rw [(h j).1, (h j).2, ← pow_mul, ← pow_mul, ← map_pow, Complex.add_conj]
    have h1 := Complex.abs_re_le_norm (uChar q ^ (k * m))
    rw [norm_pow, hu, one_pow] at h1
    rw [e, e, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, pow_zero,
      Complex.one_re]
    refine ⟨?_, by norm_num, rfl⟩
    rw [abs_mul, abs_two]
    linarith

-- OWNER: part4
/-- `|Λ_k| ≤ Λ_0`. -/
lemma abs_heckeLam_le (k n : ℕ) : |heckeLam k n| ≤ heckeLam 0 n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).1 hn
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [h4_lam_ppow k hp hm, h4_lam_ppow 0 hp hm, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (h4_pp_re k hp hm).1 hl
  · simp [h4_lam_np _ hn]

-- OWNER: part4
/-- `0 ≤ Λ_0 ≤ 2 Λ` (uses `pairs_card_le_one`). -/
lemma heckeLam_zero_bounds (n : ℕ) :
    0 ≤ heckeLam 0 n ∧ heckeLam 0 n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).1 hn
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    obtain ⟨h1, h2, -⟩ := h4_pp_re 0 hp hm
    rw [h4_lam_ppow 0 hp hm, ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact ⟨mul_nonneg ((abs_nonneg _).trans h1) hl, mul_le_mul_of_nonneg_right h2 hl⟩
  · rw [h4_lam_np 0 hn, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn]
    simp

lemma h4_cm_norm (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) (n : ℕ) : ‖cmulAF g n‖ ≤ 1 := by
  rw [h4_cm_def]
  split_ifs
  · simp
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p hp => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg p (Nat.prime_of_mem_primeFactors (by simpa using hp)))

lemma h4_ab_norm (k : ℕ) {p : ℕ} (hp : p.Prime) : ‖alpha k p‖ ≤ 1 ∧ ‖beta k p‖ ≤ 1 := by
  rcases h4_tri hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨q, hq, -, h⟩
  · simp [h k]
  · simp [h k]
  · rw [(h k).1, (h k).2, norm_pow, norm_pow, Complex.norm_conj,
      h4_uChar_norm (h4_pairs_mem.1 hq).1.1.1, one_pow]
    exact ⟨le_rfl, le_rfl⟩

lemma h4_summ (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => cmulAF g n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => h4_cm_norm g hg n) hs

-- OWNER: part4
/-- Absolute convergence of `L(s, λ_k)` on `re s > 1`. -/
lemma heckeCoeff_summable (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => heckeCoeff k n) s :=
  ArithmeticFunction.LSeriesSummable_mul (h4_summ _ (fun _ hp => (h4_ab_norm k hp).1) hs)
    (h4_summ _ (fun _ hp => (h4_ab_norm k hp).2) hs)

lemma h4_absc (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n => cmulAF g n) < s.re := by
  refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
    fun y hy => h4_summ g hg (by simpa using hy)) ?_
  exact_mod_cast hs

lemma h4_L_exp (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => cmulAF g n) s = exp (∑' p : Nat.Primes, -log (1 - g p * (p : ℂ) ^ (-s))) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => cmulAF g n * (n : ℂ) ^ (-s)
      map_zero' := by simp
      map_one' := by simp [h4_cm_one]
      map_mul' := fun a b => by
        simp only [h4_cm_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
        ring }
  have ht : ∀ n, LSeries.term (fun n => cmulAF g n) s n = f n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · simp [f, LSeries.term_of_ne_zero hn, div_eq_mul_inv, cpow_neg]
  have hsum : Summable (fun n => ‖f n‖) := summable_norm_iff.2 (Summable.congr (h4_summ g hg hs) ht)
  have h1 : ∀ p : ℕ, p.Prime → cmulAF g p = g p := fun p hp => by simpa using h4_cm_ppow g hp 1
  have hp : ∀ p : Nat.Primes, f p = g p * (p : ℂ) ^ (-s) := fun p => by
    show cmulAF g p * (p : ℂ) ^ (-s) = _
    rw [h1 _ p.prop]
  rw [LSeries, tsum_congr ht, ← EulerProduct.exp_tsum_primes_log_eq_tsum hsum]
  simp only [hp]

lemma h4_L_ne (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => cmulAF g n) s ≠ 0 := by
  rw [h4_L_exp g hg hs]
  exact Complex.exp_ne_zero _

lemma h4_Lmul (k : ℕ) {s : ℂ} (hs : 1 < s.re) : LSeries (fun n => heckeCoeff k n) s =
    LSeries (fun n => cmulAF (alpha k) n) s * LSeries (fun n => cmulAF (beta k) n) s :=
  ArithmeticFunction.LSeries_mul' (h4_summ _ (fun _ hp => (h4_ab_norm k hp).1) hs)
    (h4_summ _ (fun _ hp => (h4_ab_norm k hp).2) hs)

lemma h4_summL (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ((fun n => cmulAF g n) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have h1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [LSeriesSummable, ← summable_norm_iff] at h1 ⊢
  exact h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => LSeries.norm_term_le s (by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h4_cm_norm g hg n))

lemma h4_logderiv (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n => cmulAF g n) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv (LSeries fun n => cmulAF g n) s / LSeries (fun n => cmulAF g n) s := by
  have hd : ∀ f h : ℕ → ℂ, LSeries.convolution ((fun n => cmulAF g n) * f)
      ((fun n => cmulAF g n) * h) = (fun n => cmulAF g n) * LSeries.convolution f h := by
    intro f h
    ext n
    simp only [Pi.mul_apply, LSeries.convolution_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, h4_cm_mul]
    ring
  have hconv := hd (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 1
  rw [mul_one, ArithmeticFunction.convolution_vonMangoldt_const_one] at hconv
  rw [eq_div_iff (h4_L_ne g hg hs), ← LSeries_convolution' (h4_summL g hg hs) (h4_summ g hg hs),
    hconv, LSeries_deriv (h4_absc g hg hs), neg_neg]
  exact LSeries_congr (fun _ => by simp [mul_comm, LSeries.logMul]) s

lemma h4_lam_split (k : ℕ) : (fun n => (heckeLam k n : ℂ)) =
    (fun n => cmulAF (alpha k) n) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) +
    (fun n => cmulAF (beta k) n) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) := by
  funext n
  simp only [Pi.add_apply, Pi.mul_apply]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).1 hn
    rw [heckeLam, h4_cm_ppow _ hp, h4_cm_ppow _ hp, ← add_mul]
    push_cast
    congr 1
    exact Complex.ext (by simp) (by simp [(h4_pp_re k hp hm).2.2])
  · rw [h4_lam_np k hn, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn]
    simp

-- OWNER: part4
/-- `L(s, λ_k) ≠ 0` and `-L'/L(s, λ_k) = ∑ Λ_k(n) n^{-s}` on `re s > 1`. -/
lemma LSeries_heckeLam (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => heckeCoeff k n) s ≠ 0 ∧
    LSeries (fun n => (heckeLam k n : ℂ)) s =
      -deriv (LSeries (fun n => heckeCoeff k n)) s / LSeries (fun n => heckeCoeff k n) s := by
  have gA : ∀ p, p.Prime → ‖alpha k p‖ ≤ 1 := fun _ hp => (h4_ab_norm k hp).1
  have gB : ∀ p, p.Prime → ‖beta k p‖ ≤ 1 := fun _ hp => (h4_ab_norm k hp).2
  have hev : (LSeries fun n => heckeCoeff k n) =ᶠ[𝓝 s]
      (LSeries fun n => cmulAF (alpha k) n) * (LSeries fun n => cmulAF (beta k) n) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact h4_Lmul k hz
  have hdA := (LSeries_hasDerivAt (h4_absc _ gA hs)).differentiableAt
  have hdB := (LSeries_hasDerivAt (h4_absc _ gB hs)).differentiableAt
  have hA := h4_L_ne _ gA hs
  have hB := h4_L_ne _ gB hs
  refine ⟨by rw [h4_Lmul k hs]; exact mul_ne_zero hA hB, ?_⟩
  rw [hev.deriv_eq, deriv_mul hdA hdB, h4_Lmul k hs, h4_lam_split k,
    LSeries_add (h4_summL _ gA hs) (h4_summL _ gB hs), h4_logderiv _ gA hs, h4_logderiv _ gB hs]
  field_simp
  ring

lemma h4_E_summ (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => -log (1 - g p * (p : ℂ) ^ (-s)) := by
  have (p : Nat.Primes) : ‖g p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s).re := by
    simpa only [norm_mul, norm_natCast_cpow_of_re_ne_zero _ <| re_neg_ne_zero_of_one_lt_re hs]
      using mul_le_of_le_one_left (by positivity) (hg p p.prop)
  refine (Nat.Primes.summable_rpow.mpr ?_).of_nonneg_of_le (fun _ => norm_nonneg _) this
    |>.of_norm.clog_one_sub.neg
  simp only [neg_re, neg_lt_neg_iff, hs]

lemma h4_normL (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ∃ r : ℝ, HasSum (fun p : Nat.Primes => (-log (1 - alpha k p * (p : ℂ) ^ (-s))).re +
      (-log (1 - beta k p * (p : ℂ) ^ (-s))).re) r ∧
      ‖LSeries (fun n => heckeCoeff k n) s‖ = Real.exp r := by
  have gA : ∀ p, p.Prime → ‖alpha k p‖ ≤ 1 := fun _ hp => (h4_ab_norm k hp).1
  have gB : ∀ p, p.Prime → ‖beta k p‖ ≤ 1 := fun _ hp => (h4_ab_norm k hp).2
  refine ⟨_, (Complex.hasSum_re (h4_E_summ _ gA hs).hasSum).add
    (Complex.hasSum_re (h4_E_summ _ gB hs).hasSum), ?_⟩
  rw [h4_Lmul k hs, h4_L_exp _ gA hs, h4_L_exp _ gB hs, ← Complex.exp_add, Complex.norm_exp,
    Complex.add_re]

lemma h4_C_hasSum (a : ℝ) (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    HasSum (fun n : ℕ => a ^ n / n * (2 * ((w ^ n).re + 1) ^ 2))
      (3 * (-log (1 - (a : ℂ))).re + 4 * (-log (1 - a * w)).re + (-log (1 - a * w ^ 2)).re) := by
  have h0 : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(a : ℂ) * w‖ < 1 := by rwa [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(a : ℂ) * w ^ 2‖ < 1 := by
    rwa [norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have H := (((Complex.hasSum_re (hasSum_taylorSeries_neg_log h0)).mul_left 3).add
    ((Complex.hasSum_re (hasSum_taylorSeries_neg_log h1)).mul_left 4)).add
    (Complex.hasSum_re (hasSum_taylorSeries_neg_log h2))
  have e : (fun n : ℕ => a ^ n / n * (2 * ((w ^ n).re + 1) ^ 2)) = fun n : ℕ =>
      3 * ((a : ℂ) ^ n / n).re + 4 * (((a : ℂ) * w) ^ n / n).re + (((a : ℂ) * w ^ 2) ^ n / n).re := by
    funext n
    have hn : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
    have hsq := Complex.sq_norm (w ^ n)
    rw [hn, Complex.normSq_apply] at hsq
    rw [mul_pow, mul_pow, pow_right_comm w 2 n]
    simp only [div_natCast_re, ← ofReal_pow, ofReal_re, ofReal_im, sq, mul_re, zero_mul, sub_zero]
    linear_combination (-(a ^ n / n : ℝ)) * hsq
  rw [e]
  exact H

lemma h4_C_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ 3 * (-log (1 - (a : ℂ))).re + 4 * (-log (1 - a * w)).re + (-log (1 - a * w ^ 2)).re :=
  (h4_C_hasSum a (by rw [abs_of_nonneg ha0]; exact ha1) hw).nonneg fun n =>
    mul_nonneg (div_nonneg (pow_nonneg ha0 n) n.cast_nonneg) (by positivity)

lemma h4_C_pm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ 3 * ((-log (1 - (a : ℂ))).re + (-log (1 - -(a : ℂ))).re) +
      4 * ((-log (1 - a * w)).re + (-log (1 - -(a * w))).re) +
      ((-log (1 - a * w ^ 2)).re + (-log (1 - -(a * w ^ 2))).re) := by
  have h1 := h4_C_hasSum a (by rw [abs_of_nonneg ha0]; exact ha1) hw
  have h2 := h4_C_hasSum (-a) (by rw [abs_neg, abs_of_nonneg ha0]; exact ha1) hw
  simp only [ofReal_neg, neg_mul] at h2
  have := (h1.add h2).nonneg fun n => by
    show 0 ≤ a ^ n / n * (2 * ((w ^ n).re + 1) ^ 2) + (-a) ^ n / n * (2 * ((w ^ n).re + 1) ^ 2)
    rcases n.even_or_odd with he | ho
    · rw [he.neg_pow]
      have := mul_nonneg (div_nonneg (he.pow_nonneg a) n.cast_nonneg)
        (show 0 ≤ 2 * ((w ^ n).re + 1) ^ 2 by positivity)
      linarith
    · have e : (-a) ^ n / n * (2 * ((w ^ n).re + 1) ^ 2) =
          -(a ^ n / n * (2 * ((w ^ n).re + 1) ^ 2)) := by rw [ho.neg_pow]; ring
      linarith
  linarith

lemma h4_T_nonneg (k : ℕ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * ((-log (1 - alpha 0 p * (p : ℂ) ^ (-(σ : ℂ)))).re +
        (-log (1 - beta 0 p * (p : ℂ) ^ (-(σ : ℂ)))).re) +
      4 * ((-log (1 - alpha k p * (p : ℂ) ^ (-((σ : ℂ) + t * I)))).re +
        (-log (1 - beta k p * (p : ℂ) ^ (-((σ : ℂ) + t * I)))).re) +
      ((-log (1 - alpha (2 * k) p * (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)))).re +
        (-log (1 - beta (2 * k) p * (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)))).re) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have e0 : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast, ofReal_neg]
  have e1 : (p : ℂ) ^ (-((σ : ℂ) + t * I)) =
      (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * (p : ℂ) ^ (-(t * I)) := by
    rw [neg_add, cpow_add _ _ hp0, e0]
  have e2 : (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) =
      (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * ((p : ℂ) ^ (-(t * I))) ^ 2 := by
    rw [neg_add, cpow_add _ _ hp0, e0, ← cpow_nat_mul]
    congr 2
    push_cast
    ring
  have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hz : ‖(p : ℂ) ^ (-(t * I))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos)]
    simp
  rw [e0, e1, e2]
  generalize (p : ℝ) ^ (-σ) = x at hx0 hx1 ⊢
  generalize (p : ℂ) ^ (-(t * I)) = z at hz ⊢
  rcases h4_tri hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨q, hq, -, h⟩
  · simp [h]
  · simp only [(h 0).1, (h 0).2, (h k).1, (h k).2, (h (2 * k)).1, (h (2 * k)).2, one_mul,
      neg_one_mul]
    exact h4_C_pm hx0 hx1 hz
  · have hu := h4_uChar_norm (h4_pairs_mem.1 hq).1.1.1
    simp only [(h 0).1, (h 0).2, (h k).1, (h k).2, (h (2 * k)).1, (h (2 * k)).2, pow_zero,
      one_mul]
    have r1 : ∀ v : ℂ, v ^ k * ((x : ℂ) * z) = x * (v ^ k * z) := fun v => by ring
    have r2 : ∀ v : ℂ, v ^ (2 * k) * ((x : ℂ) * z ^ 2) = x * (v ^ k * z) ^ 2 := fun v => by ring
    rw [r1, r1, r2, r2]
    have c1 := h4_C_nonneg hx0 hx1 (w := uChar q ^ k * z) (by rw [norm_mul, norm_pow, hu, hz]; simp)
    have c2 := h4_C_nonneg hx0 hx1 (w := starRingEnd ℂ (uChar q) ^ k * z)
      (by rw [norm_mul, norm_pow, Complex.norm_conj, hu, hz]; simp)
    linarith

-- OWNER: part4
/-- The 3-4-1 inequality: `|L(σ, λ_0)|³ |L(σ+it, λ_k)|⁴ |L(σ+2it, λ_{2k})| ≥ 1` for `σ > 1`. -/
lemma three_four_one (k : ℕ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (fun n => heckeCoeff 0 n) σ‖ ^ 3 *
      ‖LSeries (fun n => heckeCoeff k n) (σ + t * I)‖ ^ 4 *
      ‖LSeries (fun n => heckeCoeff (2 * k) n) (σ + 2 * t * I)‖ := by
  obtain ⟨r0, h0, e0⟩ := h4_normL 0 (s := (σ : ℂ)) (by simpa using hσ)
  obtain ⟨r1, h1, e1⟩ := h4_normL k (s := (σ : ℂ) + t * I) (by simpa using hσ)
  obtain ⟨r2, h2, e2⟩ := h4_normL (2 * k) (s := (σ : ℂ) + 2 * t * I) (by simpa using hσ)
  rw [e0, e1, e2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  push_cast
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg fun p => h4_T_nonneg k p.prop hσ t

/-! ## Part 5: lattice points -/

lemma h56_ne (k : ℕ) (hk : k ≠ 0) : (1 + 2 * I : ℂ) ^ (2 * k) ≠ (1 - 2 * I) ^ (2 * k) := by
  intro h
  have e1 : ((⟨1, 2⟩ : GaussianInt) : ℂ) = 1 + 2 * I := by simp [GaussianInt.toComplex_def']
  have e2 : ((⟨1, -2⟩ : GaussianInt) : ℂ) = 1 - 2 * I := by simp [GaussianInt.toComplex_def']; ring
  rw [← e1, ← e2, ← map_pow, ← map_pow, GaussianInt.toComplex_inj] at h
  have := congrArg (Zsqrtd.lift (⟨2, by decide⟩ : {r : ZMod 5 // r * r = ↑(-1 : ℤ)})) h
  simp only [map_pow, Zsqrtd.lift_apply_apply] at this
  have h0 : ((1 : ℤ) : ZMod 5) + ((2 : ℤ) : ZMod 5) * 2 = 0 := by decide
  have h1 : ((1 : ℤ) : ZMod 5) + ((-2 : ℤ) : ZMod 5) * 2 = 2 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  rw [h0, h1, zero_pow (by omega)] at this
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact pow_ne_zero (2 * k) h2 this.symm

lemma h56_sqle (a : ℤ) (N : ℕ) (h : a ^ 2 ≤ N) : -(Nat.sqrt N : ℤ) ≤ a ∧ a ≤ Nat.sqrt N := by
  have h1 : a.natAbs ≤ Nat.sqrt N := Nat.le_sqrt.2 (by zify; rw [abs_mul_abs_self, ← sq]; exact h)
  rcases Int.natAbs_eq a with h2 | h2 <;> omega

lemma h56_conj (p : ℤ × ℤ → Prop) [DecidablePred p] (hp : ∀ a b, p (a, -b) ↔ p (a, b)) (L k : ℕ) :
    starRingEnd ℂ (∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter p, ((z.1 : ℂ) + z.2 * I) ^ (2 * k)) =
      ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter p, ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun z => (z.1, -z.2)) (fun z => (z.1, -z.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, by omega, by omega⟩, (hp _ _).2 hz.2⟩
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, by omega, by omega⟩, (hp _ _).2 hz.2⟩
  · intro z _; simp
  · intro z _; simp
  · intro z _
    rw [map_pow]
    congr 1
    simp

lemma h56_bij (k N L : ℕ) (hL : Nat.sqrt N ≤ L) :
    ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) =
    (1 + 2 * I) ^ (2 * k) * ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ =>
      z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ 5 * (z.1 ^ 2 + z.2 ^ 2) ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun w => (w.1 - 2 * w.2, 2 * w.1 + w.2))
    (fun z => ((z.1 + 2 * z.2) / 5, (z.2 - 2 * z.1) / 5)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    obtain ⟨-, h1, h2, h3⟩ := h
    have e : (a - 2 * b) ^ 2 + (2 * a + b) ^ 2 = 5 * (a ^ 2 + b ^ 2) := by ring
    have q1 := h56_sqle (a - 2 * b) N (by nlinarith)
    have q2 := h56_sqle (2 * a + b) N (by nlinarith)
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by linarith, by omega⟩
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    obtain ⟨-, h1, h2, h3, h4⟩ := h
    have ec : c = (c + 2 * d) / 5 - 2 * ((d - 2 * c) / 5) := by omega
    have ed : d = 2 * ((c + 2 * d) / 5) + (d - 2 * c) / 5 := by omega
    generalize (c + 2 * d) / 5 = m at ec ed ⊢
    generalize (d - 2 * c) / 5 = n at ec ed ⊢
    subst ec ed
    have q1 := h56_sqle m N (by nlinarith)
    have q2 := h56_sqle n N (by nlinarith)
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by nlinarith⟩
  · rintro ⟨a, b⟩ _
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_filter] at h
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨a, b⟩ _
    rw [← mul_pow]
    congr 1
    push_cast
    linear_combination (2 * (b : ℂ)) * I_sq

lemma h56_part (k N L : ℕ) :
    ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) =
    ∑ j ∈ range 5, ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ =>
      z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 - 2 * (j : ℤ) + 2 * z.2) % 5 = 0),
        ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hp : z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)
  · obtain ⟨h1, h2, h3⟩ := hp
    simp only [h1, h2, h3, true_and, if_true, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    clear h1 h2 h3
    split_ifs <;> first | (exfalso; omega) | simp
  · rw [if_neg hp]
    exact (Finset.sum_eq_zero fun j _ => if_neg fun ⟨a, b, c, _⟩ => hp ⟨a, b, c⟩).symm

lemma h56_shifteq (k N L : ℕ) (hL : L = Nat.sqrt N + 8) (h : ℤ) (h0 : 0 ≤ h) (h8 : h ≤ 8) :
    ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 - h + 2 * z.2) % 5 = 0), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) =
    ∑ z ∈ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L, if ((z.1 + h) % 2 = 1 ∧ z.2 % 2 = 0 ∧
      (z.1 + h) ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0) then
        (((z.1 + h : ℤ) : ℂ) + z.2 * I) ^ (2 * k) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => (z.1 - h, z.2)) (fun z => (z.1 + h, z.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    obtain ⟨⟨-, hb⟩, h1, h2, h3, h4⟩ := hz
    have q := h56_sqle a N (by nlinarith)
    refine ⟨⟨⟨by omega, by omega⟩, hb⟩, by simpa using h1, h2, by simpa using h3, by omega⟩
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    obtain ⟨⟨-, hb⟩, h1, h2, h3, h4⟩ := hz
    have q := h56_sqle (a + h) N (by nlinarith)
    refine ⟨⟨⟨by omega, by omega⟩, hb⟩, h1, h2, h3, by omega⟩
  · intro z _; simp
  · intro z _; simp
  · intro z _; simp

lemma h56_powsub (x y : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1) * ‖x - y‖ * M ^ n := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
        x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by ring
    rw [e]
    calc _ ≤ ‖x ^ (n + 1)‖ * ‖x - y‖ + ‖x ^ (n + 1) - y ^ (n + 1)‖ * ‖y‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ M ^ (n + 1) * ‖x - y‖ + ((n + 1) * ‖x - y‖ * M ^ n) * M := by
          gcongr
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
      _ = _ := by push_cast; ring

lemma h56_gnorm (a d : ℤ) (L : ℕ) (ha : -(2 * L : ℤ) ≤ a ∧ a ≤ 2 * L) (hd : -(L : ℤ) ≤ d ∧ d ≤ L) :
    ‖(a : ℂ) + d * I‖ ≤ 3 * L := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
  have h1 : |(a : ℝ)| ≤ 2 * L := abs_le.2 ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  have h2 : |(d : ℝ)| ≤ L := abs_le.2 ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩
  linarith

lemma h56_ite (P Q T : Prop) [Decidable P] [Decidable Q] [Decidable T] (x y : ℂ) (A G : ℝ)
    (hA : ‖x - y‖ ≤ A) (hx : ‖x‖ ≤ G) (hy : ‖y‖ ≤ G) (hT : ¬(P ↔ Q) → T) :
    ‖(if P then x else 0) - (if Q then y else 0)‖ ≤ A + if T then G else 0 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hx
  by_cases hP : P <;> by_cases hQ : Q
  · simp only [hP, hQ, if_true]; split_ifs <;> linarith
  · simp only [hP, hQ, if_true, if_false, sub_zero, hT (by tauto)]; linarith
  · simp only [hP, hQ, if_true, if_false, zero_sub, norm_neg, hT (by tauto)]; linarith
  · simp only [hP, hQ, if_false, sub_zero, norm_zero]; split_ifs <;> linarith

lemma h56_sqiff (a Y : ℤ) (hY : 0 ≤ Y) :
    a ^ 2 ≤ Y ↔ -(Nat.sqrt Y.toNat : ℤ) ≤ a ∧ a ≤ Nat.sqrt Y.toNat := by
  constructor
  · intro h; exact h56_sqle a Y.toNat (by rw [Int.toNat_of_nonneg hY]; exact h)
  · rintro ⟨h1, h2⟩
    have h4 : ((Nat.sqrt Y.toNat ^ 2 : ℕ) : ℤ) ≤ (Y.toNat : ℤ) := by exact_mod_cast Nat.sqrt_le' Y.toNat
    rw [Int.toNat_of_nonneg hY] at h4
    push_cast at h4
    nlinarith

lemma h56_xor (S : Finset ℤ) (Y h : ℤ) (hh : 0 ≤ h) :
    (S.filter (fun a => ¬((a + h) ^ 2 ≤ Y ↔ a ^ 2 ≤ Y))).card ≤ 2 * h.toNat := by
  rcases lt_or_ge Y 0 with hY | hY
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro a _
      have h1 : ¬ (a + h) ^ 2 ≤ Y := by nlinarith [sq_nonneg (a + h)]
      have h2 : ¬ a ^ 2 ≤ Y := by nlinarith [sq_nonneg a]
      simp [h1, h2]
  · calc _ ≤ (Icc (-(Nat.sqrt Y.toNat : ℤ) - h) (-(Nat.sqrt Y.toNat : ℤ) - 1) ∪
          Icc ((Nat.sqrt Y.toNat : ℤ) - h + 1) (Nat.sqrt Y.toNat : ℤ)).card := by
          refine Finset.card_le_card fun a ha => ?_
          simp only [Finset.mem_filter] at ha
          rw [h56_sqiff _ _ hY, h56_sqiff _ _ hY] at ha
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
      _ ≤ _ := (Finset.card_union_le _ _).trans (by simp only [Int.card_Icc]; omega)

lemma h56_shiftb (k N L : ℕ) (hk : k ≠ 0) (hL : L = Nat.sqrt N + 8) (h h' : ℤ) (h0 : 0 ≤ h)
    (h8 : h ≤ 8) (he : h % 2 = 0) (hh' : h' = 0) :
    ‖∑ z ∈ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L, ((if ((z.1 + h) % 2 = 1 ∧ z.2 % 2 = 0 ∧
      (z.1 + h) ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0) then
        (((z.1 + h : ℤ) : ℂ) + z.2 * I) ^ (2 * k) else 0) - (if ((z.1 + h') % 2 = 1 ∧ z.2 % 2 = 0 ∧
      (z.1 + h') ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0) then
        (((z.1 + h' : ℤ) : ℂ) + z.2 * I) ^ (2 * k) else 0))‖ ≤ 16 * (k + 1) * (3 * L) ^ (2 * k + 1) := by
  subst hh'
  simp only [add_zero]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by ring
  rw [e2]
  set M : ℝ := 3 * L with hM
  have hL8 : (8 : ℝ) ≤ L := by rw [hL]; push_cast; linarith [(Nat.sqrt N).cast_nonneg (α := ℝ)]
  have hM0 : 0 ≤ M := by positivity
  set G : ℝ := M ^ (2 * k' + 1 + 1)
  set A : ℝ := (2 * k' + 1 + 1) * 8 * M ^ (2 * k' + 1)
  have hpt : ∀ z ∈ Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L,
      ‖(if ((z.1 + h) % 2 = 1 ∧ z.2 % 2 = 0 ∧ (z.1 + h) ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0)
        then (((z.1 + h : ℤ) : ℂ) + z.2 * I) ^ (2 * k' + 1 + 1) else 0) -
        (if (z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0)
        then ((z.1 : ℂ) + z.2 * I) ^ (2 * k' + 1 + 1) else 0)‖ ≤
      A + if ¬((z.1 + h) ^ 2 ≤ N - z.2 ^ 2 ↔ z.1 ^ 2 ≤ N - z.2 ^ 2) then G else 0 := by
    rintro ⟨a, d⟩ hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    have n1 := h56_gnorm (a + h) d L ⟨by omega, by omega⟩ hz.2
    have n2 := h56_gnorm a d L ⟨by omega, by omega⟩ hz.2
    refine h56_ite _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · refine (h56_powsub _ _ M n1 n2 _).trans ?_
      have : ((((a + h : ℤ) : ℂ) + d * I) - ((a : ℂ) + d * I)) = ((h : ℤ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_intCast]
      have hh : |(h : ℝ)| ≤ 8 := abs_le.2 ⟨by have : (0 : ℝ) ≤ h := by exact_mod_cast h0
                                              linarith, by exact_mod_cast h8⟩
      calc _ ≤ (((2 * k' + 1 : ℕ) : ℝ) + 1) * 8 * M ^ (2 * k' + 1) := by gcongr
        _ = A := by simp only [A]; push_cast; ring
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) n1 _
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) n2 _
    · intro hPQ hT
      apply hPQ
      constructor
      · rintro ⟨p1, p2, p3, p4⟩
        exact ⟨by omega, p2, by linarith [hT.1 (by linarith)], p4⟩
      · rintro ⟨p1, p2, p3, p4⟩
        exact ⟨by omega, p2, by linarith [hT.2 (by linarith)], p4⟩
  have hG : 0 ≤ G := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_product_right]
  have hrow : ∀ d ∈ Icc (-(L : ℤ)) L, ∑ a ∈ Icc (-(L : ℤ)) L,
      (if ¬((a + h) ^ 2 ≤ N - d ^ 2 ↔ a ^ 2 ≤ N - d ^ 2) then G else 0) ≤ 16 * G := by
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := h56_xor (Icc (-(L : ℤ)) L) (N - d ^ 2) h h0
    have h16 : ((Icc (-(L : ℤ)) L).filter (fun a => ¬((a + h) ^ 2 ≤ N - d ^ 2 ↔ a ^ 2 ≤ N - d ^ 2))).card
      ≤ 16 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h16) hG
  refine (add_le_add le_rfl (Finset.sum_le_sum hrow)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]
  have hB : ((Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
    rw [Int.card_Icc]
    have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
    rw [this]; push_cast; ring
  push_cast
  rw [hB]
  have hc : 2 * (L : ℝ) + 1 ≤ M := by simp only [hM]; linarith
  have hA : 0 ≤ A := by positivity
  calc (2 * (L : ℝ) + 1) * (2 * L + 1) * A + (2 * L + 1) * (16 * G) ≤ M * M * A + M * (16 * G) := by
        gcongr
    _ = _ := by simp only [A, G]; ring

lemma h56_E (k N L : ℕ) (hk : k ≠ 0) (hL : L = Nat.sqrt N + 8) :
    ‖∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) -
    5 * ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)‖ ≤
    80 * (k + 1) * (3 * L) ^ (2 * k + 1) := by
  have e0 : ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
      z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 + 2 * z.2) % 5 = 0), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) =
    ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
      z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 - 2 * ((0 : ℕ) : ℤ) + 2 * z.2) % 5 = 0),
        ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := by
    simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [e0, h56_part k N L]
  have e1 : ∀ c : ℂ, ∀ f : ℕ → ℂ, ∑ j ∈ range 5, f j - 5 * c = ∑ j ∈ range 5, (f j - c) := by
    intro c f; rw [Finset.sum_sub_distrib]; simp
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  have hj : ∀ j ∈ range 5, ‖∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ =>
      z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 - 2 * (j : ℤ) + 2 * z.2) % 5 = 0),
        ((z.1 : ℂ) + z.2 * I) ^ (2 * k) -
      ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
      z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ) ∧ (z.1 - 2 * ((0 : ℕ) : ℤ) + 2 * z.2) % 5 = 0),
        ((z.1 : ℂ) + z.2 * I) ^ (2 * k)‖ ≤ 16 * (k + 1) * (3 * L) ^ (2 * k + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [h56_shifteq k N L hL (2 * (j : ℤ)) (by positivity) (by omega),
      h56_shifteq k N L hL (2 * ((0 : ℕ) : ℤ)) (by simp) (by simp), ← Finset.sum_sub_distrib]
    exact h56_shiftb k N L hk hL _ _ (by positivity) (by omega) (by omega) (by simp)
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

lemma h56_n5 (k : ℕ) : ‖(1 + 2 * I : ℂ) ^ (2 * k)‖ = 5 ^ k ∧ ‖(1 - 2 * I : ℂ) ^ (2 * k)‖ = 5 ^ k := by
  have h1 : ‖(1 + 2 * I : ℂ)‖ ^ 2 = 5 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have h2 : ‖(1 - 2 * I : ℂ)‖ ^ 2 = 5 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  rw [norm_pow, norm_pow, pow_mul, pow_mul, h1, h2]
  exact ⟨rfl, rfl⟩

lemma h56_PC (k : ℕ) (hk : k ≠ 0) : ∃ K : ℝ, ∀ N L : ℕ, L = Nat.sqrt N + 8 → 1 ≤ N →
    ‖∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)‖ ≤ K * N ^ k * Real.sqrt N := by
  set δ := ‖(1 - 2 * I : ℂ) ^ (2 * k) - (1 + 2 * I) ^ (2 * k)‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (h56_ne k hk).symm)
  refine ⟨2 * 5 ^ k / δ * (80 * (k + 1) * 27 ^ (2 * k + 1)), fun N L hL hN => ?_⟩
  have hE := h56_E k N L hk hL
  rw [h56_bij k N L (by omega)] at hE
  have hc1 := h56_conj (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ))
    (fun a b => by simp only [neg_sq]; omega) L k
  have hc2 := h56_conj (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ 5 * (z.1 ^ 2 + z.2 ^ 2) ≤ (N : ℤ))
    (fun a b => by simp only [neg_sq]; omega) L k
  set P := ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
    z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)
  set S := ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
    z.2 % 2 = 0 ∧ 5 * (z.1 ^ 2 + z.2 ^ 2) ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)
  have hb : starRingEnd ℂ ((1 + 2 * I) ^ (2 * k)) = (1 - 2 * I) ^ (2 * k) := by
    rw [map_pow]; congr 1; rw [map_add, map_one, map_mul, conj_I, map_ofNat]; ring
  have key : ((1 - 2 * I) ^ (2 * k) - (1 + 2 * I) ^ (2 * k)) * P =
      (1 - 2 * I) ^ (2 * k) * (P - 5 * ((1 + 2 * I) ^ (2 * k) * S)) -
        (1 + 2 * I) ^ (2 * k) * starRingEnd ℂ (P - 5 * ((1 + 2 * I) ^ (2 * k) * S)) := by
    rw [map_sub, map_mul, map_mul, hc1, hc2, hb, map_ofNat]; ring
  have hn := h56_n5 k
  have h1 : δ * ‖P‖ ≤ 2 * 5 ^ k * (80 * (k + 1) * (3 * L) ^ (2 * k + 1)) := by
    rw [← norm_mul, key]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, hn.1, hn.2]
    have := mul_le_mul_of_nonneg_left hE (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) k)
    linarith
  have hL9 : (3 * L : ℝ) ≤ 27 * Real.sqrt N := by
    have := Real.nat_sqrt_le_real_sqrt (a := N)
    have h1N : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    rw [hL]; push_cast; linarith
  have hpow : (3 * L : ℝ) ^ (2 * k + 1) ≤ 27 ^ (2 * k + 1) * (N ^ k * Real.sqrt N) := by
    calc (3 * L : ℝ) ^ (2 * k + 1) ≤ (27 * Real.sqrt N) ^ (2 * k + 1) := by gcongr
      _ = _ := by
        have : Real.sqrt N ^ (2 * k + 1) = N ^ k * Real.sqrt N := by
          rw [pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
        rw [mul_pow, this]
  have h2 : ‖P‖ ≤ 2 * 5 ^ k / δ * (80 * (k + 1) * (3 * L) ^ (2 * k + 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  refine h2.trans ?_
  calc _ ≤ 2 * 5 ^ k / δ * (80 * (k + 1) * (27 ^ (2 * k + 1) * (N ^ k * Real.sqrt N))) := by gcongr
    _ = _ := by ring

lemma h56_lc (k n : ℕ) : latticeCoeff k n = 1 / 2 * ((∑ z ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter
    (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)),
      ((z.1 : ℂ) + z.2 * I) ^ (2 * k)) / (n : ℂ) ^ k) := by
  rw [latticeCoeff, Finset.sum_filter, Finset.sum_product, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [div_pow, pow_mul]

lemma h56_fib (k N L : ℕ) (hL : Nat.sqrt N ≤ L) :
    ∑ n ∈ Icc 1 N, ∑ z ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun z : ℤ × ℤ =>
      z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) =
    ∑ z ∈ (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := fun z : ℤ × ℤ => (z.1 ^ 2 + z.2 ^ 2).toNat)
    (t := Icc 1 N) ?_ _)
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have sa := sq_nonneg a
    have sb := sq_nonneg b
    have hs1 := Nat.sqrt_le_self n
    have hs2 := Nat.sqrt_le_sqrt hn.2
    constructor
    · rintro ⟨-, h1, h2, h3⟩
      have q1 := h56_sqle a n (by omega)
      have q2 := h56_sqle b n (by omega)
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨h1, h2, by omega⟩, by omega⟩
    · rintro ⟨-, ⟨h1, h2, h3⟩, h4⟩
      have q1 := h56_sqle a n (by omega)
      have q2 := h56_sqle b n (by omega)
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h2, by omega⟩
  · rintro ⟨a, b⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz ⊢
    have h0 : a ≠ 0 := by omega
    have := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h0))
    have := sq_nonneg b
    omega

lemma h56_abel_id (c w : ℕ → ℂ) (N : ℕ) : ∑ n ∈ Icc 1 N, c n * w n =
    (∑ m ∈ Icc 1 N, c m) * w (N + 1) + ∑ n ∈ Icc 1 N, (∑ m ∈ Icc 1 n, c m) * (w n - w (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rw [ih]
    ring

lemma h56_R1 (k n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ k * (1 / (n : ℝ) ^ k - 1 / ((n : ℝ) + 1) ^ k) ≤ k / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hb := one_add_mul_le_pow (a := -1 / ((n : ℝ) + 1)) (by rw [neg_div]; linarith) k
  have e : 1 + -1 / ((n : ℝ) + 1) = n / (n + 1) := by field_simp; ring
  rw [e, div_pow] at hb
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  rw [mul_sub, mul_one_div_cancel hnk.ne', mul_one_div]
  have h2 : (k : ℝ) / (n + 1) ≤ k / n := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have e2 : (k : ℝ) * (-1 / ((n : ℝ) + 1)) = -(k / (n + 1)) := by ring
  linarith

lemma h56_R2 (N : ℕ) : ∑ n ∈ Icc 1 N, Real.sqrt n / n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hx2 := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hy2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have hy : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    push_cast
    have eq : 2 * (Real.sqrt (N + 1) - Real.sqrt N) * (N + 1) - Real.sqrt (N + 1) =
        Real.sqrt (N + 1) * (Real.sqrt (N + 1) - Real.sqrt N) ^ 2 := by
      linear_combination (-Real.sqrt (N + 1) + 2 * Real.sqrt N) * hy2 + (-Real.sqrt (N + 1)) * hx2
    have key : Real.sqrt (N + 1) / (N + 1) ≤ 2 * (Real.sqrt (N + 1) - Real.sqrt N) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hy.le (sq_nonneg (Real.sqrt (N + 1) - Real.sqrt N))]
    linarith

lemma h56_abel (c : ℕ → ℂ) (K : ℝ) (k : ℕ)
    (hp : ∀ n, 1 ≤ n → ‖∑ m ∈ Icc 1 n, c m‖ ≤ K * n ^ k * Real.sqrt n) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, c n / (n : ℂ) ^ k‖ ≤ (K + 2 * K * k) * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hp 1 le_rfl); simpa using this
  have e := h56_abel_id c (fun n => 1 / (n : ℂ) ^ k) N
  simp only [← div_eq_mul_one_div] at e
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(∑ m ∈ Icc 1 N, c m) / ((N + 1 : ℕ) : ℂ) ^ k‖ ≤ K * Real.sqrt N := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hN1 : (N : ℝ) ^ k ≤ ((N + 1 : ℕ) : ℝ) ^ k := by gcongr; linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ k := by positivity
    calc _ ≤ K * N ^ k * Real.sqrt N / ((N + 1 : ℕ) : ℝ) ^ k :=
          div_le_div_of_nonneg_right (hp N hN) hpos.le
      _ = K * Real.sqrt N * (N ^ k / ((N + 1 : ℕ) : ℝ) ^ k) := by ring
      _ ≤ K * Real.sqrt N * 1 := by gcongr; exact (div_le_one hpos).2 hN1
      _ = _ := mul_one _
  have h2 : ∀ n ∈ Icc 1 N, ‖(∑ m ∈ Icc 1 n, c m) * (1 / (n : ℂ) ^ k - 1 / ((n + 1 : ℕ) : ℂ) ^ k)‖ ≤
      K * k * (Real.sqrt n / n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hd : (1 / (n : ℂ) ^ k - 1 / ((n + 1 : ℕ) : ℂ) ^ k) =
        (((1 / (n : ℝ) ^ k - 1 / ((n : ℝ) + 1) ^ k) : ℝ) : ℂ) := by push_cast; ring
    have dnn : 0 ≤ 1 / (n : ℝ) ^ k - 1 / ((n : ℝ) + 1) ^ k :=
      sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by gcongr; linarith))
    rw [norm_mul, hd, Complex.norm_real, Real.norm_of_nonneg dnn]
    calc _ ≤ K * n ^ k * Real.sqrt n * (1 / (n : ℝ) ^ k - 1 / ((n : ℝ) + 1) ^ k) :=
          mul_le_mul_of_nonneg_right (hp n hn.1) dnn
      _ = K * Real.sqrt n * ((n : ℝ) ^ k * (1 / (n : ℝ) ^ k - 1 / ((n : ℝ) + 1) ^ k)) := by ring
      _ ≤ K * Real.sqrt n * (k / n) := by gcongr; exact h56_R1 k n hn.1
      _ = _ := by ring
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum h2)
  rw [← Finset.mul_sum] at h3
  have h4 := h56_R2 N
  have h5 : K * k * ∑ n ∈ Icc 1 N, Real.sqrt n / n ≤ K * k * (2 * Real.sqrt N) := by gcongr
  linarith


open MeasureTheory in
lemma h56_count (N L : ℕ) (hL : Nat.sqrt N ≤ L) :
    |4 * (((Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ))).card : ℝ) - Real.pi * N| ≤ 4 * Real.pi * (Real.sqrt N + 1) := by
  set F := (Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧
      z.1 ^ 2 + z.2 ^ 2 ≤ (N : ℤ)) with hF
  set Q : ℤ × ℤ → Set ℂ := fun z => Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico ((z.1 : ℝ) - 1) (z.1 + 1) ×ˢ Set.Ico ((z.2 : ℝ) - 1) (z.2 + 1)) with hQ
  have hQm : ∀ z, MeasurableSet (Q z) := fun z =>
    Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
  have hQv : ∀ z, volume (Q z) = ENNReal.ofReal 4 := by
    intro z
    rw [hQ, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hmem : ∀ z w, w ∈ Q z ↔ ((z.1 : ℝ) - 1 ≤ w.re ∧ w.re < z.1 + 1) ∧
      ((z.2 : ℝ) - 1 ≤ w.im ∧ w.im < z.2 + 1) := by
    intro z w; simp [hQ, Complex.measurableEquivRealProd_apply]
  have hcn : ∀ x y : ℝ, ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hdist : ∀ a b : ℤ, ∀ w, w ∈ Q (a, b) → ‖w - ((a : ℝ) + (b : ℝ) * I)‖ ≤ 2 := by
    intro a b w hw
    rw [hmem] at hw
    dsimp only at hw
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
    have h1 : |w.re - ((a : ℝ) + ((b : ℝ) * 0 - 0 * 1))| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |w.im - (0 + ((b : ℝ) * 1 + 0 * 0))| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hdisj : Set.PairwiseDisjoint (↑F) Q := by
    intro z hz z' hz' hne
    refine Set.disjoint_left.2 fun w h1 h2 => hne ?_
    rw [hmem] at h1 h2
    simp only [hF, Finset.mem_coe, Finset.mem_filter] at hz hz'
    have a1 : ((z.1 - z'.1 : ℤ) : ℝ) < 2 := by push_cast; linarith
    have a2 : ((z'.1 - z.1 : ℤ) : ℝ) < 2 := by push_cast; linarith
    have a3 : ((z.2 - z'.2 : ℤ) : ℝ) < 2 := by push_cast; linarith
    have a4 : ((z'.2 - z.2 : ℤ) : ℝ) < 2 := by push_cast; linarith
    have b1 : z.1 - z'.1 < 2 := by exact_mod_cast a1
    have b2 : z'.1 - z.1 < 2 := by exact_mod_cast a2
    have b3 : z.2 - z'.2 < 2 := by exact_mod_cast a3
    have b4 : z'.2 - z.2 < 2 := by exact_mod_cast a4
    have c1 := hz.2.1; have c2 := hz.2.2.1; have c3 := hz'.2.1; have c4 := hz'.2.2.1
    exact Prod.ext (by omega) (by omega)
  have hU : volume (⋃ z ∈ F, Q z) = ENNReal.ofReal (4 * F.card) := by
    rw [measure_biUnion_finset hdisj (fun z _ => hQm z)]
    simp only [hQv, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by norm_num), mul_comm, ENNReal.ofReal_natCast]
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  have hup : 4 * (F.card : ℝ) ≤ (Real.sqrt N + 2) ^ 2 * Real.pi := by
    have hsub : (⋃ z ∈ F, Q z) ⊆ Metric.closedBall 0 (Real.sqrt N + 2) := by
      intro w hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨z, hz, hwz⟩ := hw
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [hF, Finset.mem_filter] at hz
      have hc : ‖((z.1 : ℝ) : ℂ) + (z.2 : ℝ) * I‖ ≤ Real.sqrt N := by
        rw [Real.le_sqrt (norm_nonneg _) (by positivity), hcn]
        exact_mod_cast hz.2.2.2
      have := hdist z.1 z.2 w hwz
      have := norm_le_norm_add_norm_sub' w (((z.1 : ℝ) : ℂ) + (z.2 : ℝ) * I)
      linarith
    have hm := measure_mono (μ := volume) hsub
    have hfin : volume (Metric.closedBall (0 : ℂ) (Real.sqrt N + 2)) ≠ ⊤ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have h := ENNReal.toReal_mono hfin hm
    rw [hU, ENNReal.toReal_ofReal (by positivity), Complex.volume_closedBall] at h
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt N + 2)] using h
  have hlow : 2 ≤ Real.sqrt N → (Real.sqrt N - 2) ^ 2 * Real.pi ≤ 4 * (F.card : ℝ) := by
    intro h2
    have hsub : Metric.ball 0 (Real.sqrt N - 2) ⊆ (⋃ z ∈ F, Q z) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have f1 := Int.floor_le (w.re / 2)
      have f2 := Int.lt_floor_add_one (w.re / 2)
      have f3 := Int.floor_le ((w.im + 1) / 2)
      have f4 := Int.lt_floor_add_one ((w.im + 1) / 2)
      have hw' : w ∈ Q (2 * ⌊w.re / 2⌋ + 1, 2 * ⌊(w.im + 1) / 2⌋) := by
        rw [hmem]; dsimp only; push_cast
        refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine Set.mem_iUnion₂.2 ⟨_, ?_, hw'⟩
      have := hdist _ _ w hw'
      have hc : ‖(((2 * ⌊w.re / 2⌋ + 1 : ℤ) : ℝ) : ℂ) + ((2 * ⌊(w.im + 1) / 2⌋ : ℤ) : ℝ) * I‖ <
          Real.sqrt N := by
        have h' := norm_le_norm_add_norm_sub' ((((2 * ⌊w.re / 2⌋ + 1 : ℤ) : ℝ) : ℂ) +
          ((2 * ⌊(w.im + 1) / 2⌋ : ℤ) : ℝ) * I) w
        rw [norm_sub_rev] at h'
        linarith
      have hc' := pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero
      rw [hcn, hsq] at hc'
      have hlt : (((2 * ⌊w.re / 2⌋ + 1) ^ 2 + (2 * ⌊(w.im + 1) / 2⌋) ^ 2 : ℤ) : ℝ) < ((N : ℤ) : ℝ) := by
        push_cast at hc' ⊢; exact hc'
      have hle : (2 * ⌊w.re / 2⌋ + 1) ^ 2 + (2 * ⌊(w.im + 1) / 2⌋) ^ 2 ≤ (N : ℤ) := by
        have := Int.cast_lt.1 hlt
        omega
      have q1 := h56_sqle (2 * ⌊w.re / 2⌋ + 1) N (by nlinarith [sq_nonneg (2 * ⌊(w.im + 1) / 2⌋)])
      have q2 := h56_sqle (2 * ⌊(w.im + 1) / 2⌋) N (by nlinarith [sq_nonneg (2 * ⌊w.re / 2⌋ + 1)])
      simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, hle⟩
    have hm := measure_mono (μ := volume) hsub
    have h := ENNReal.toReal_mono (by rw [hU]; exact ENNReal.ofReal_ne_top) hm
    rw [hU, ENNReal.toReal_ofReal (by positivity), Complex.volume_ball] at h
    simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ Real.sqrt N - 2)] using h
  rw [abs_le]
  have hpi := Real.pi_pos
  have e1 : (Real.sqrt N - 2) ^ 2 * Real.pi = Real.pi * N - 4 * (Real.pi * Real.sqrt N) + 4 * Real.pi := by
    rw [sub_sq, hsq]; ring
  have e2 : (Real.sqrt N + 2) ^ 2 * Real.pi = Real.pi * N + 4 * (Real.pi * Real.sqrt N) + 4 * Real.pi := by
    rw [add_sq, hsq]; ring
  have hps : 0 ≤ Real.pi * Real.sqrt N := by positivity
  constructor
  · rcases le_or_gt 2 (Real.sqrt N) with h2 | h2
    · have := hlow h2
      linarith
    · have : (0 : ℝ) ≤ F.card := by positivity
      have h3 : Real.sqrt N ^ 2 ≤ 2 * Real.sqrt N := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hpi.le
      rw [hsq] at h4
      linarith
  · linarith

-- OWNER: part5
/-- Lattice-point estimate: `∑_{n ≤ X} a_k(n) = δ_{k0} π X / 8 + O(√X)`. -/
lemma latticeCoeff_sum (k : ℕ) : ∃ M : ℝ, ∀ X : ℝ, 1 ≤ X →
    ‖(∑ n ∈ Icc 1 ⌊X⌋₊, latticeCoeff k n) - if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * X else 0‖
      ≤ M * Real.sqrt X := by
  have hsum : ∀ N : ℕ, ∑ n ∈ Icc 1 N, latticeCoeff k n = 1 / 2 * ∑ n ∈ Icc 1 N,
      (fun n : ℕ => ∑ z ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun z : ℤ × ℤ =>
        z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)) n /
          (n : ℂ) ^ k := by
    intro N; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => h56_lc k n
  have hp : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n,
      (fun n : ℕ => ∑ z ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun z : ℤ × ℤ =>
        z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k)) m =
      ∑ z ∈ (Icc (-((Nat.sqrt n + 8 : ℕ) : ℤ)) (Nat.sqrt n + 8 : ℕ) ×ˢ
        Icc (-((Nat.sqrt n + 8 : ℕ) : ℤ)) (Nat.sqrt n + 8 : ℕ)).filter (fun z : ℤ × ℤ => z.1 % 2 = 1 ∧
          z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (n : ℤ)), ((z.1 : ℂ) + z.2 * I) ^ (2 * k) := fun n _ =>
    h56_fib k n _ (by omega)
  by_cases hk : k = 0
  · subst hk
    refine ⟨2 * Real.pi, fun X hX => ?_⟩
    have hN1 : 1 ≤ ⌊X⌋₊ := Nat.one_le_floor_iff _ |>.2 hX
    have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hXN : X < ⌊X⌋₊ + 1 := Nat.lt_floor_add_one X
    have hc := h56_count ⌊X⌋₊ (Nat.sqrt ⌊X⌋₊ + 8) (by omega)
    have e1 := hp ⌊X⌋₊ hN1
    simp only [mul_zero, pow_zero, div_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum e1
    rw [hsum, e1, if_pos rfl]
    set F := ((Icc (-((Nat.sqrt ⌊X⌋₊ + 8 : ℕ) : ℤ)) (Nat.sqrt ⌊X⌋₊ + 8 : ℕ) ×ˢ
        Icc (-((Nat.sqrt ⌊X⌋₊ + 8 : ℕ) : ℤ)) (Nat.sqrt ⌊X⌋₊ + 8 : ℕ)).filter (fun z : ℤ × ℤ =>
          z.1 % 2 = 1 ∧ z.2 % 2 = 0 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (⌊X⌋₊ : ℤ))).card
    have e2 : 1 / 2 * (F : ℂ) - ((Real.pi / 8 : ℝ) : ℂ) * X = (((F : ℝ) / 2 - Real.pi * X / 8 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs]
    have hs1 : Real.sqrt ⌊X⌋₊ ≤ Real.sqrt X := Real.sqrt_le_sqrt hNX
    have hs2 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.2 hX
    have hpi := Real.pi_pos
    have a1 := mul_le_mul_of_nonneg_left hs1 hpi.le
    have a2 := mul_le_mul_of_nonneg_left hs2 hpi.le
    have a3 : Real.pi * (X - ⌊X⌋₊) ≤ Real.pi := by nlinarith
    have a4 : 0 ≤ Real.pi * (X - ⌊X⌋₊) := by nlinarith
    rw [abs_le] at hc ⊢
    constructor <;> nlinarith
  · obtain ⟨K, hK⟩ := h56_PC k hk
    have hK0 : 0 ≤ K := by
      have := (norm_nonneg _).trans (hK 1 9 rfl le_rfl)
      simpa using this
    refine ⟨(K + 2 * K * k) / 2, fun X hX => ?_⟩
    rw [if_neg hk, sub_zero, hsum, norm_mul]
    have h := h56_abel _ K k (fun n hn => by rw [hp n hn]; exact hK n _ rfl hn) ⌊X⌋₊
    have hs1 : Real.sqrt ⌊X⌋₊ ≤ Real.sqrt X := Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    have h2 : (K + 2 * K * k) * Real.sqrt ⌊X⌋₊ ≤ (K + 2 * K * k) * Real.sqrt X := by gcongr
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    beta_reduce
    linarith

/-! ## Part 6: continuation and non-vanishing -/

-- OWNER: part6
/-- `heckeErr k t = O(√t)` (from `latticeCoeff_sum` and `heckeCoeff_eq_latticeCoeff`). -/
lemma heckeErr_bound (k : ℕ) : ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → ‖heckeErr k t‖ ≤ M * Real.sqrt t := by
  obtain ⟨M, hM⟩ := latticeCoeff_sum k
  refine ⟨M, fun t ht => ?_⟩
  rw [heckeErr, Finset.sum_congr rfl fun n hn => heckeCoeff_eq_latticeCoeff k n (Finset.mem_Icc.1 hn).1]
  exact hM t ht

lemma h56_meas (k : ℕ) : Measurable (heckeErr k) := by
  unfold heckeErr
  refine Measurable.sub ((measurable_from_nat (f := fun m : ℕ => ∑ n ∈ Icc 1 m, heckeCoeff k n)).comp
    Nat.measurable_floor) ?_
  by_cases hk : k = 0 <;> simp only [hk, if_true, if_false] <;> fun_prop

lemma h56_gb (k : ℕ) : ∃ M : ℝ, ∀ t : ℝ, ‖(Set.Ioi (1 : ℝ)).indicator (heckeErr k) t‖ ≤ M * Real.sqrt t := by
  obtain ⟨M, hM⟩ := heckeErr_bound k
  refine ⟨|M|, fun t => ?_⟩
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht]
    exact (hM t (le_of_lt ht)).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _))
  · simp only [ht, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
    positivity


open MeasureTheory in
lemma h56_loc (k : ℕ) : LocallyIntegrableOn ((Set.Ioi (1 : ℝ)).indicator (heckeErr k)) (Set.Ioi 0) := by
  obtain ⟨M, hM⟩ := h56_gb k
  refine (LocallyIntegrable.mono (f := fun t : ℝ => M * Real.sqrt t)
    (by fun_prop : Continuous _).locallyIntegrable ?_ ?_).locallyIntegrableOn _
  · exact ((h56_meas k).indicator measurableSet_Ioi).aestronglyMeasurable
  · exact Eventually.of_forall fun t => (hM t).trans (Real.le_norm_self _)

lemma h56_top (k : ℕ) :
    (Set.Ioi (1 : ℝ)).indicator (heckeErr k) =O[atTop] (· ^ (-(-1 / 2 : ℝ))) := by
  obtain ⟨M, hM⟩ := h56_gb k
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (by positivity), show (-(-1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact hM t

lemma h56_bot (k : ℕ) (b : ℝ) :
    (Set.Ioi (1 : ℝ)).indicator (heckeErr k) =O[𝓝[>] 0] (· ^ (-b)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have : t ∉ Set.Ioi (1 : ℝ) := fun h => by simp only [Set.mem_Ioi] at h; linarith [ht.2]
  simp [this]


open MeasureTheory in
lemma h56_int (k : ℕ) (s : ℂ) : (∫ t in Set.Ioi (1 : ℝ), heckeErr k t * (t : ℂ) ^ (-(s + 1))) =
    mellin ((Set.Ioi (1 : ℝ)).indicator (heckeErr k)) (-s) := by
  rw [mellin]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (Set.Ioi (1 : ℝ)).indicator (heckeErr k) t =
      (Set.Ioi (1 : ℝ)).indicator (fun t => heckeErr k t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
    · simp [ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one)]

lemma h56_mconv (k : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent ((Set.Ioi (1 : ℝ)).indicator (heckeErr k)) (-s) ∧
    DifferentiableAt ℂ (mellin ((Set.Ioi (1 : ℝ)).indicator (heckeErr k))) (-s) := by
  have h1 : (-s).re < -1 / 2 := by rw [neg_re]; linarith
  have h2 : -s.re - 1 < (-s).re := by rw [neg_re]; linarith
  exact ⟨mellinConvergent_of_isBigO_rpow (h56_loc k) (h56_top k) h1 (h56_bot k _) h2,
    mellin_differentiableAt_of_isBigO_rpow (h56_loc k) (h56_top k) h1 (h56_bot k _) h2⟩

-- OWNER: part6
/-- On `re s > 1`, `heckeEnt k s` is `L(s, λ_k)`, times `s - 1` if `k = 0`
(`LSeries_eq_mul_integral` with `r = 1/2`). -/
lemma heckeEnt_eq (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    heckeEnt k s = (if k = 0 then s - 1 else 1) * LSeries (fun n => heckeCoeff k n) s := by
  obtain ⟨M, hM⟩ := heckeErr_bound k
  have hO : (fun n : ℕ => ∑ j ∈ Icc 1 n, heckeCoeff k j) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (|M| + Real.pi / 8) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ∑ j ∈ Icc 1 n, heckeCoeff k j =
        heckeErr k n + if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * ((n : ℝ) : ℂ) else 0 := by
      simp [heckeErr, Nat.floor_natCast]
    have h3 : ‖(if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * ((n : ℝ) : ℂ) else 0)‖ ≤ Real.pi / 8 * n := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
      · simp only [norm_zero]; positivity
    have h4 : Real.sqrt n ≤ n := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    rw [h2, Real.rpow_one, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ‖heckeErr k n‖ + ‖(if k = 0 then ((Real.pi / 8 : ℝ) : ℂ) * ((n : ℝ) : ℂ) else 0)‖ :=
          norm_add_le _ _
      _ ≤ |M| * n + Real.pi / 8 * n := by
          gcongr
          exact (hM n hn').trans (by gcongr; exact le_abs_self M)
      _ = _ := by ring
  have hL := LSeries_eq_mul_integral _ zero_le_one hs (heckeCoeff_summable k hs) hO
  by_cases hk : k = 0
  · subst hk
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have hI1 : MeasureTheory.IntegrableOn (fun t : ℝ => heckeErr 0 t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
      have := (h56_mconv 0 (s := s) (by linarith)).1
      unfold MellinConvergent at this
      refine (this.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      rw [Set.indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
    have hI2 : MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hJ : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
      rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
      have : -s + 1 = -(s - 1) := by ring
      rw [this]
      simp only [ofReal_one, one_cpow]
      rw [div_neg, neg_div, neg_neg]
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), (∑ j ∈ Icc 1 ⌊t⌋₊, heckeCoeff 0 j) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), heckeErr 0 t * (t : ℂ) ^ (-(s + 1))) +
          ((Real.pi / 8 : ℝ) : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (by simp only [Set.mem_Ioi] at ht; linarith)
      have : (t : ℂ) ^ (-s) = t * (t : ℂ) ^ (-(s + 1)) := by
        rw [show -s = 1 + -(s + 1) by ring, cpow_add _ _ ht0, cpow_one]
      simp only [heckeErr, if_true, this]
      ring
    simp only [heckeEnt, if_true]
    rw [hL, hsplit, hJ]
    field_simp
  · simp only [heckeEnt, heckeErr, hk, if_false, sub_zero, add_zero, one_mul]
    exact hL.symm

-- OWNER: part6
/-- `heckeEnt k` is holomorphic on `re s > 1/2`. -/
lemma heckeEnt_differentiableAt (k : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (heckeEnt k) s := by
  have hm : DifferentiableAt ℂ (fun z => mellin ((Set.Ioi (1 : ℝ)).indicator (heckeErr k)) (-z)) s :=
    (h56_mconv k hs).2.comp s differentiableAt_id.neg
  by_cases hk : k = 0
  · subst hk
    have he : heckeEnt 0 = fun z => (z - 1) * z * mellin ((Set.Ioi (1 : ℝ)).indicator (heckeErr 0)) (-z) +
        ((Real.pi / 8 : ℝ) : ℂ) * z := by
      funext z
      simp only [heckeEnt, h56_int, if_true]
    rw [he]
    exact (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul hm).add
      (differentiableAt_id.const_mul _)
  · have he : heckeEnt k = fun z => z * mellin ((Set.Ioi (1 : ℝ)).indicator (heckeErr k)) (-z) := by
      funext z
      simp only [heckeEnt, h56_int, hk, if_false, one_mul, add_zero]
    rw [he]
    exact differentiableAt_id.mul hm

lemma h56_Lle (j : ℕ) (u σ : ℝ) (hσ : 1 < σ) :
    ‖LSeries (fun n => heckeCoeff j n) (σ + u * I)‖ * (if j = 0 then max (σ - 1) |u| else 1) ≤
      ‖heckeEnt j (σ + u * I)‖ := by
  rw [heckeEnt_eq j (by simp; linarith), norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  split_ifs
  · refine max_le ?_ ?_
    · have := Complex.abs_re_le_norm ((σ : ℂ) + u * I - 1)
      simp at this
      exact (le_abs_self _).trans this
    · have := Complex.abs_im_le_norm ((σ : ℂ) + u * I - 1)
      simpa using this
  · simp

lemma h56_tend (u : ℝ) : Tendsto (fun σ : ℝ => (σ : ℂ) + u * I) (𝓝 1) (𝓝 (1 + u * I)) := by
  exact (by fun_prop : Continuous fun σ : ℝ => (σ : ℂ) + u * I).tendsto' 1 _ (by simp)

lemma h56_bdd (j : ℕ) (u : ℝ) : ∃ B : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖heckeEnt j (σ + u * I)‖ ≤ B := by
  have hc : ContinuousAt (heckeEnt j) (1 + u * I) :=
    (heckeEnt_differentiableAt j (by simp; norm_num)).continuousAt
  refine ⟨‖heckeEnt j (1 + u * I)‖ + 1, ?_⟩
  exact nhdsWithin_le_nhds (((hc.tendsto.comp (h56_tend u)).norm.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)

lemma h56_small (j : ℕ) (u : ℝ) (h0 : heckeEnt j (1 + u * I) = 0) :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖heckeEnt j (σ + u * I)‖ ≤ C * (σ - 1) := by
  obtain ⟨C, hC⟩ := ((heckeEnt_differentiableAt j (by simp; norm_num)).isBigO_sub.comp_tendsto
    (h56_tend u)).bound
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with σ h1 h2
  have e : (σ : ℂ) + u * I - (1 + u * I) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
  simp only [Function.comp_apply, h0, sub_zero, e, Complex.norm_real] at h1
  rwa [Real.norm_of_nonneg (by simp only [Set.mem_Ioi] at h2; linarith)] at h1

-- OWNER: part6
/-- Non-vanishing on `re s ≥ 1` (3-4-1 and the simple pole of `L(s, λ_0)` at `1`). -/
lemma heckeEnt_ne_zero (k : ℕ) {s : ℂ} (hs : 1 ≤ s.re) : heckeEnt k s ≠ 0 := by
  rcases hs.lt_or_eq with hs | hs
  · rw [heckeEnt_eq k hs]
    refine mul_ne_zero ?_ (LSeries_heckeLam k hs).1
    split_ifs
    · intro h; have := congrArg re h; simp at this; linarith
    · exact one_ne_zero
  intro h0
  have hs' : s = 1 + (s.im : ℂ) * I := by apply Complex.ext <;> simp [← hs]
  rw [hs'] at h0
  set t := s.im
  by_cases hkt : k = 0 ∧ t = 0
  · obtain ⟨rfl, ht⟩ := hkt
    rw [ht] at h0
    simp [heckeEnt, Real.pi_ne_zero] at h0
  obtain ⟨B1, hB1⟩ := h56_bdd 0 0
  obtain ⟨B2, hB2⟩ := h56_bdd (2 * k) (2 * t)
  obtain ⟨C, hC⟩ := h56_small k t h0
  set m0 : ℝ := if k = 0 then |t| else 1
  set m1 : ℝ := if 2 * k = 0 then |2 * t| else 1
  have hm0 : 0 < m0 := by
    simp only [m0]; split_ifs with hk
    · exact abs_pos.2 fun ht => hkt ⟨hk, ht⟩
    · exact one_pos
  have hm1 : 0 < m1 := by
    simp only [m1]; split_ifs with hk
    · exact abs_pos.2 fun ht => hkt ⟨by omega, by linarith⟩
    · exact one_pos
  have hlim : ∀ᶠ σ : ℝ in 𝓝[>] 1, B1 ^ 3 * C ^ 4 * B2 * (σ - 1) < m0 ^ 4 * m1 := by
    have : Tendsto (fun σ : ℝ => B1 ^ 3 * C ^ 4 * B2 * (σ - 1)) (𝓝[>] 1) (𝓝 0) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun σ : ℝ =>
        B1 ^ 3 * C ^ 4 * B2 * (σ - 1)).tendsto' 1 0 (by simp))
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨σ, h1, h2, h3, h4, hσ⟩ := (hB1.and (hB2.and (hC.and (hlim.and self_mem_nhdsWithin)))).exists
  replace hσ : 1 < σ := hσ
  have h341 := three_four_one k hσ t
  set a := ‖LSeries (fun n => heckeCoeff 0 n) σ‖
  set b := ‖LSeries (fun n => heckeCoeff k n) (σ + t * I)‖
  set c := ‖LSeries (fun n => heckeCoeff (2 * k) n) (σ + 2 * t * I)‖
  have ha : a * (σ - 1) ≤ B1 := by
    have := h56_Lle 0 0 σ hσ
    simp only [if_true, ofReal_zero, zero_mul, add_zero, abs_zero, max_eq_left (by linarith : (0 : ℝ) ≤ σ - 1)] at this h1
    exact this.trans h1
  have hb : b * m0 ≤ C * (σ - 1) := by
    refine le_trans ?_ ((h56_Lle k t σ hσ).trans h3)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [m0]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hc : c * m1 ≤ B2 := by
    have := h56_Lle (2 * k) (2 * t) σ hσ
    push_cast at this h2
    refine le_trans ?_ (this.trans h2)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [m1]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hx : 0 < σ - 1 := by linarith
  have e1 : (a * (σ - 1)) ^ 3 * (b * m0) ^ 4 * (c * m1) ≤ B1 ^ 3 * (C * (σ - 1)) ^ 4 * B2 := by
    have hB1 : 0 ≤ B1 := (mul_nonneg (norm_nonneg _) hx.le).trans ha
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hx.le) ha 3)
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hm0.le) hb 4) (by positivity) (pow_nonneg hB1 3))
      hc (mul_nonneg (norm_nonneg _) hm1.le) (mul_nonneg (pow_nonneg hB1 3) (by positivity))
  have e2 : (σ - 1) ^ 3 * (m0 ^ 4 * m1) ≤ (σ - 1) ^ 3 * (B1 ^ 3 * C ^ 4 * B2 * (σ - 1)) := by
    calc (σ - 1) ^ 3 * (m0 ^ 4 * m1) = 1 * ((σ - 1) ^ 3 * (m0 ^ 4 * m1)) := by ring
      _ ≤ (a ^ 3 * b ^ 4 * c) * ((σ - 1) ^ 3 * (m0 ^ 4 * m1)) := by gcongr
      _ = (a * (σ - 1)) ^ 3 * (b * m0) ^ 4 * (c * m1) := by ring
      _ ≤ _ := e1
      _ = _ := by ring
  have := le_of_mul_le_mul_left e2 (pow_pos hx 3)
  linarith

/-! ## Part 7: Wiener–Ikehara and the prime number theorem for `λ_k` -/

end OMA.Hecke348562

-- Wiener–Ikehara: ported from PrimeNumberTheoremAnd (A. Kontorovich, T. Tao et al., Apache 2.0) via proofs/Erdos969.erdos_969.variants.prime_number_theorem.lean.
namespace h7_WI

section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end PNTX_Fourier

section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

end PNTX_Smooth

section PNTX_Wiener

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

theorem isBigO_natCast {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

scoped instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
scoped instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

open _root_.Finset in
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma _root_.Filter.EventuallyEq.h7_summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.h7_summable, huv.symm.h7_summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma _root_.Asymptotics.IsBigO.h7_add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma _root_.Asymptotics.IsBigO.h7_sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).h7_sq.trans ; simp_rw [add_comm a]
  refine IsBigO.h7_add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).h7_sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert isBigO_natCast (nnabla_bound C hx) ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A
end PNTX_Wiener

end h7_WI

namespace OMA.Hecke348562

open Complex Filter Topology Finset

-- OWNER: part7
/-- Wiener–Ikehara (`WienerIkeharaTheorem'` of the checked port, restated without its local defs). -/
lemma wienerIkehara {f : ℕ → ℝ} {A : ℝ} {G : ℂ → ℂ} (hpos : 0 ≤ f)
    (hf : ∀ σ' : ℝ, 1 < σ' → Summable (fun n => ‖LSeries.term (fun n => (f n : ℂ)) σ' n‖))
    (hcheby : ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, f n ≤ C * N)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s => LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 A) := by
  obtain ⟨C, hC⟩ := hcheby
  exact h7_WI.WienerIkeharaTheorem' hpos
    (fun σ' hσ => (hf σ' hσ).congr fun n => h7_WI.nterm_eq_norm_term.symm)
    ⟨C, fun N => by simpa [h7_WI.cumsum, abs_of_nonneg (hpos _)] using hC N⟩ hG hG'

lemma h7_lss (g : ℕ → ℝ) (C : ℝ) (hg : ∀ n, |g n| ≤ C * ArithmeticFunction.vonMangoldt n) {s : ℂ}
    (hs : 1 < s.re) : Summable (fun n => ‖LSeries.term (fun n => (g n : ℂ)) s n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)).mul_left C)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [mul_div_assoc']
    gcongr
    simpa [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hg n

lemma h7_cheb : ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, heckeLam 0 n ≤ C * N := by
  refine ⟨2 * (Real.log 4 + 4), fun N => ?_⟩
  have h1 : ∑ n ∈ range N, ArithmeticFunction.vonMangoldt n ≤ Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => by simp at hn ⊢; omega)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  calc ∑ n ∈ range N, heckeLam 0 n ≤ ∑ n ∈ range N, 2 * ArithmeticFunction.vonMangoldt n :=
        sum_le_sum fun n _ => (heckeLam_zero_bounds n).2
    _ ≤ _ := by rw [← mul_sum]; nlinarith

lemma h7_Gcont (k : ℕ) :
    ContinuousOn (fun s => -(deriv (heckeEnt k) s / heckeEnt k s)) {s | 1 ≤ s.re} := by
  have hd : DifferentiableOn ℂ (heckeEnt k) {s | 1 / 2 < s.re} :=
    fun s hs => (heckeEnt_differentiableAt k hs).differentiableWithinAt
  have hsub : {s : ℂ | 1 ≤ s.re} ⊆ {s | 1 / 2 < s.re} := fun s (hs : 1 ≤ s.re) =>
    show 1 / 2 < s.re by linarith
  exact ((((hd.deriv (isOpen_lt continuous_const Complex.continuous_re)).continuousOn).mono
    hsub).div (hd.continuousOn.mono hsub) fun s hs => heckeEnt_ne_zero k hs).neg

lemma h7_Geq (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    -(deriv (heckeEnt k) s / heckeEnt k s) =
      LSeries (fun n => (heckeLam k n : ℂ)) s - (if k = 0 then 1 else 0) / (s - 1) := by
  set L := LSeries (fun n => heckeCoeff k n)
  obtain ⟨hL0, hLam⟩ := LSeries_heckeLam k hs
  have hev : heckeEnt k =ᶠ[𝓝 s] fun z => (if k = 0 then z - 1 else 1) * L z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact heckeEnt_eq k hz
  have hLd : HasDerivAt L (deriv L s) s := by
    have hσ : (1 : ℝ) < ((((1 + s.re) / 2 : ℝ)) : ℂ).re := by simp; linarith
    have h := (heckeCoeff_summable k hσ).abscissaOfAbsConv_le
    simp only [ofReal_re] at h
    exact (LSeries_hasDerivAt (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))))
      |>.differentiableAt.hasDerivAt
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte] at hev ⊢
    have hd := (((hasDerivAt_id' s).sub_const 1).mul hLd).congr_of_eventuallyEq hev
    have h1 : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [hd.deriv, heckeEnt_eq 0 hs, if_pos rfl, hLam]
    field_simp
    ring
  · simp only [hk, ↓reduceIte, one_mul] at hev ⊢
    rw [hev.deriv_eq, heckeEnt_eq k hs, if_neg hk, one_mul, hLam]
    simp [neg_div]
    rfl

-- OWNER: part7
/-- Hecke's prime number theorem: `∑_{n < N} Λ_k(n) = δ_{k0} N + o(N)`. Apply `wienerIkehara` to
`Λ_0` and to `Λ_0 + Λ_k` (both nonnegative, residue 1) and subtract; `G` is
`-logDeriv (heckeEnt 0) - logDeriv (heckeEnt k)` (the second term only for `k ≠ 0`). -/
lemma heckePNT (k : ℕ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, heckeLam k n) / N) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
  obtain ⟨C, hC⟩ := h7_cheb
  have hb (n : ℕ) := heckeLam_zero_bounds n
  have ha (n : ℕ) := abs_heckeLam_le k n
  have h0 := wienerIkehara (f := fun n => heckeLam 0 n) (A := 1) (fun n => (hb n).1)
    (fun σ hσ => h7_lss _ 2 (fun n => by rw [abs_of_nonneg (hb n).1]; exact (hb n).2)
      (s := σ) (by simpa using hσ)) ⟨C, hC⟩ (h7_Gcont 0)
    (fun s hs => by rw [h7_Geq 0 hs]; simp)
  have h1 := wienerIkehara (f := fun n => heckeLam 0 n + heckeLam k n)
    (A := 1 + if k = 0 then 1 else 0)
    (fun n => by have := neg_abs_le (heckeLam k n); have := ha n; simp only [Pi.zero_apply]; linarith)
    (fun σ hσ => h7_lss _ 4 (fun n => by
      have := abs_add_le (heckeLam 0 n) (heckeLam k n)
      rw [abs_of_nonneg (hb n).1] at this
      linarith [ha n, (hb n).2]) (s := σ) (by simpa using hσ))
    ⟨2 * C, fun N => by
      have := hC N
      have : ∑ n ∈ range N, (heckeLam 0 n + heckeLam k n) ≤ ∑ n ∈ range N, 2 * heckeLam 0 n :=
        sum_le_sum fun n _ => by linarith [le_abs_self (heckeLam k n), ha n]
      rw [← mul_sum] at this; linarith⟩
    ((h7_Gcont 0).add (h7_Gcont k)) (fun s hs => by
      have hs' : 1 < s.re := hs
      have e : (fun n => ((heckeLam 0 n + heckeLam k n : ℝ) : ℂ)) =
          (fun n => (heckeLam 0 n : ℂ)) + fun n => (heckeLam k n : ℂ) := by
        ext n; simp
      simp only [e]
      rw [LSeries_add (h7_lss _ 2 (fun n => by rw [abs_of_nonneg (hb n).1]; exact (hb n).2) hs').of_norm
        (h7_lss _ 2 (fun n => (ha n).trans (hb n).2) hs').of_norm, Pi.add_apply, h7_Geq 0 hs',
        h7_Geq k hs']
      simp only [↓reduceIte]
      split_ifs <;> push_cast <;> ring)
  refine ((h1.sub h0).congr fun N => ?_).trans (by simp)
  simp [sum_add_distrib, add_div]

/-! ## Part 3: prime sums over pairs -/

-- OWNER: part3
/-- Prime powers and squares of primes `≡ 3 mod 4` are negligible: `∑_{n < N, n not prime} Λ_0(n) = o(N)`. -/
lemma heckeLam_nonprime (k : ℕ) :
    Tendsto (fun N : ℕ => (∑ n ∈ (range N).filter (fun n => ¬ n.Prime), heckeLam k n) / N)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : ∀ N : ℕ, ‖(∑ n ∈ (range N).filter (fun n => ¬ n.Prime), heckeLam k n) / N‖ ≤
      2 * C * (Real.sqrt N / N) := by
    intro N
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_div_assoc', mul_assoc]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC N) two_pos.le)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, mul_sum]
    calc _ ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), 2 * ArithmeticFunction.vonMangoldt n :=
          sum_le_sum fun n _ => (abs_heckeLam_le k n).trans (heckeLam_zero_bounds n).2
      _ ≤ _ := by
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          (fun n _ _ => mul_nonneg two_pos.le ArithmeticFunction.vonMangoldt_nonneg)
        simp only [mem_filter, mem_range, mem_Ioc] at hn ⊢
        exact ⟨⟨Nat.pos_of_ne_zero fun h => hn.2 (by simp [h]), hn.1.1.le⟩, hn.1.2⟩
  have hs : Tendsto (fun N : ℕ => Real.sqrt N / N) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun N => ?_
    simp [Real.sqrt_div_self']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have := hs.const_mul (2 * C)
  rwa [mul_zero] at this

-- OWNER: part3
/-- `∑_{p ≤ N} ∑_{pairs} Re(u^k) log p = δ_{k0} N/2 + o(N)`. -/
lemma theta_pairs (k : ℕ) :
    Tendsto (fun N : ℕ => (∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, (uChar q ^ k).re * Real.log p) / N)
      atTop (𝓝 (if k = 0 then 1 / 2 else 0)) := by
  have hP := ((heckePNT k).sub (heckeLam_nonprime k)).comp (tendsto_add_atTop_nat 1)
  have h2 := (hP.div_const 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
  have hlim : ((if k = 0 then (1 : ℝ) else 0) - 0) / 2 * (1 + 0) = if k = 0 then 1 / 2 else 0 := by
    split_ifs <;> norm_num
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hF : ∑ n ∈ range (N + 1), heckeLam k n -
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Prime), heckeLam k n
      = 2 * ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, (uChar q ^ k).re * Real.log p := by
    rw [← sum_filter_add_sum_filter_not (range (N + 1)) Nat.Prime, add_sub_cancel_right,
      primesUpTo, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [heckeLam_prime k (mem_filter.1 hp).2, mul_assoc, sum_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [Function.comp_apply, ← sub_div, hF]
  push_cast
  field_simp

lemma h3_w_mono {x y : ℕ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x / Real.log x ≤ Real.sqrt y / Real.log y := by
  have he : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hx' : (8 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have h := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 (he.trans hx'))
    (Set.mem_Ici.2 (he.trans (hx'.trans hy'))) hy'
  have hpos : 0 < Real.log y / Real.sqrt y :=
    div_pos (Real.log_pos (by linarith)) (Real.sqrt_pos.2 (by linarith))
  rw [← one_div_div (Real.log x) (Real.sqrt x), ← one_div_div (Real.log y) (Real.sqrt y)]
  exact one_div_le_one_div_of_le hpos h

lemma h3_half_le {N : ℕ} (hN : 2 ≤ N) : 1 / 2 ≤ Real.sqrt N / Real.log N := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ (Real.log_pos hN')]
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith)] at h1
  linarith

lemma h3_rpow {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

-- OWNER: part3
/-- Discrete Abel summation with the weight `√n / log n`. -/
lemma abel_transfer (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a 1 = 0)
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), a n * Real.log n) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), a n * Real.sqrt n) / ((N : ℝ) ^ (3 / 2 : ℝ) / Real.log N))
      atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ n, w n = Real.sqrt n / Real.log n := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ n, B n = ∑ i ∈ range (n + 1), a i * Real.log i :=
    ⟨_, fun _ => rfl⟩
  simp only [← hB] at ha
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    rw [hw]; exact div_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
  have hS : ∀ N, ∑ n ∈ range (N + 1), a n * Real.sqrt n =
      w N * B N - ∑ i ∈ range N, (w (i + 1) - w i) * B i := by
    intro N
    have e : ∀ n, a n * Real.sqrt n = w n * (a n * Real.log n) := by
      intro n
      rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n <;> simp [h0, h1]
      · have : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
        rw [hw, div_mul_eq_mul_div, eq_div_iff this]
        ring
    simp only [e, hB]
    simpa only [smul_eq_mul, add_tsub_cancel_right] using
      sum_range_by_parts w (fun n => a n * Real.log n) (N + 1)
  have hD : ∀ N : ℕ, (N : ℝ) ^ (3 / 2 : ℝ) / Real.log N = N * w N := by
    intro N
    rw [h3_rpow (Nat.cast_nonneg N), hw, mul_div_assoc]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.1 ha (ε / 4) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = max n0 8 := ⟨_, rfl⟩
  have hm8 : 8 ≤ m := by rw [hm]; exact le_max_right _ _
  have hBi : ∀ i, m ≤ i → |B i| ≤ ε / 4 * i := by
    intro i hi
    have := hn0 i (le_trans (by rw [hm]; exact le_max_left _ _) hi)
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast] at this
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    rw [div_lt_iff₀ hi0] at this
    exact this.le
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = ∑ i ∈ range m, |w (i + 1) - w i| * |B i| := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := hC0 ▸ sum_nonneg fun _ _ => by positivity
  have hmain : ∀ N, m ≤ N →
      |∑ n ∈ range (N + 1), a n * Real.sqrt n| ≤ ε / 2 * (N * w N) + C0 := by
    intro N hN
    rw [hS N, ← sum_range_add_sum_Ico _ hN]
    have h1 : |w N * B N| ≤ ε / 4 * (N * w N) := by
      rw [abs_mul, abs_of_nonneg (hw0 N)]
      calc w N * |B N| ≤ w N * (ε / 4 * N) := mul_le_mul_of_nonneg_left (hBi N hN) (hw0 N)
        _ = _ := by ring
    have h2 : |∑ i ∈ range m, (w (i + 1) - w i) * B i| ≤ C0 := by
      rw [hC0]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp only [abs_mul]
    have ht := sum_range_add_sum_Ico (fun i => ((i + 1 : ℕ) : ℝ) * w (i + 1) - i * w i) hN
    rw [sum_range_sub (fun i => (i : ℝ) * w i), sum_range_sub (fun i => (i : ℝ) * w i)] at ht
    have h3 : |∑ i ∈ Ico m N, (w (i + 1) - w i) * B i| ≤ ε / 4 * (N * w N) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Ico m N, |(w (i + 1) - w i) * B i|
          ≤ ∑ i ∈ Ico m N, ε / 4 * (((i + 1 : ℕ) : ℝ) * w (i + 1) - i * w i) := by
            refine sum_le_sum fun i hi => ?_
            have him : m ≤ i := (mem_Ico.1 hi).1
            have hmono : w i ≤ w (i + 1) := by
              rw [hw, hw]; exact h3_w_mono (hm8.trans him) (Nat.le_succ i)
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hmono)]
            calc (w (i + 1) - w i) * |B i| ≤ (w (i + 1) - w i) * (ε / 4 * i) :=
                  mul_le_mul_of_nonneg_left (hBi i him) (sub_nonneg.2 hmono)
              _ ≤ ε / 4 * (((i + 1 : ℕ) : ℝ) * w (i + 1) - i * w i) := by
                push_cast
                nlinarith [hw0 (i + 1)]
        _ = ε / 4 * (N * w N - m * w m) := by
            rw [← mul_sum]
            congr 1
            linarith
        _ ≤ ε / 4 * (N * w N) := by
            have : 0 ≤ (m : ℝ) * w m := mul_nonneg (Nat.cast_nonneg m) (hw0 m)
            nlinarith
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  refine ⟨max m (⌈4 * C0 / ε⌉₊ + 1), fun N hN => ?_⟩
  have hNm : m ≤ N := le_trans (le_max_left _ _) hN
  have hN1 := le_trans (le_max_right _ _) hN
  have hN' : 4 * C0 / ε < N := Nat.lt_of_ceil_lt (by omega)
  rw [div_lt_iff₀ hε] at hN'
  have hwN : 1 / 2 ≤ w N := by rw [hw]; exact h3_half_le (by omega)
  have hpos : 0 < (N : ℝ) * w N := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact mul_pos this (by linarith)
  rw [Real.dist_eq, sub_zero, hD N, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have := hmain N hNm
  nlinarith [mul_le_mul_of_nonneg_left hwN (by positivity : (0 : ℝ) ≤ ε / 2 * N)]

-- OWNER: part3
/-- Lower bound `W 1 N ≫ N^{3/2} / log N` (from `theta_pairs 0` on `(N/4, N]`). -/
lemma W_one_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * ((N : ℝ) ^ (3 / 2 : ℝ) / Real.log N) ≤ W (fun _ => 1) N := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, ∀ N, θ N = ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, Real.log p :=
    ⟨_, fun _ => rfl⟩
  have ht : Tendsto (fun N : ℕ => θ N / N) atTop (𝓝 (1 / 2)) := by
    have := theta_pairs 0
    simp only [pow_zero, one_re, one_mul, if_true, ← hθ] at this
    exact this
  have hev := (ht.eventually (Ioo_mem_nhds (show (2 / 5 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 3 / 5 by norm_num))).and (eventually_ge_atTop 1)
  have h4 : Tendsto (fun N : ℕ => N / 4) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨4 * b, fun n hn => by omega⟩
  refine ⟨1 / 8, by norm_num, ?_⟩
  filter_upwards [hev, h4.eventually hev, eventually_ge_atTop 4] with N hN hN4 hN44
  obtain ⟨⟨hN1, -⟩, hNpos⟩ := hN
  obtain ⟨⟨-, hM2⟩, hMpos⟩ := hN4
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMr : (0 : ℝ) < (N / 4 : ℕ) := by exact_mod_cast (show 0 < N / 4 by omega)
  rw [lt_div_iff₀ hNr] at hN1
  rw [div_lt_iff₀ hMr] at hM2
  have hM4 : ((N / 4 : ℕ) : ℝ) ≤ N / 4 := Nat.cast_div_le
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsplit : (primesUpTo N).filter (fun p => p ≤ N / 4) = primesUpTo (N / 4) := by
    ext p
    simp only [primesUpTo, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩
  have hR := sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ≤ N / 4)
    (fun p => ∑ q ∈ pairs p, Real.log p)
  rw [hsplit, ← hθ, ← hθ] at hR
  obtain ⟨R, hRd⟩ : ∃ R, R = ∑ p ∈ (primesUpTo N).filter (fun p => ¬ p ≤ N / 4),
    ∑ q ∈ pairs p, Real.log p := ⟨_, rfl⟩
  rw [← hRd] at hR
  have hRb : (N : ℝ) / 4 ≤ R := by linarith
  have hW : Real.sqrt N / (2 * Real.log N) * R ≤ W (fun _ => 1) N := by
    rw [hRd]
    simp only [W, mul_one, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => ¬ p ≤ N / 4) _)
      fun p _ _ => sum_nonneg fun q _ => Real.sqrt_nonneg _)
    refine sum_le_sum fun p hp => sum_le_sum fun q _ => ?_
    simp only [primesUpTo, mem_filter, mem_range] at hp
    obtain ⟨⟨hpN, hpp⟩, hp4⟩ := hp
    have hpr : (N : ℝ) ≤ 4 * p := by exact_mod_cast (show N ≤ 4 * p by omega)
    have hlp : Real.log p ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast (show p ≤ N by omega))
    have hlp0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hs : Real.sqrt N ≤ 2 * Real.sqrt p := by
      rw [show (2 : ℝ) * Real.sqrt p = Real.sqrt (4 * p) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hpr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hs hlp0,
      mul_le_mul_of_nonneg_left hlp (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)]
  refine le_trans ?_ hW
  rw [h3_rpow hNr.le]
  have : Real.sqrt N / (2 * Real.log N) * (N / 4) ≤ Real.sqrt N / (2 * Real.log N) * R :=
    mul_le_mul_of_nonneg_left hRb (div_nonneg (Real.sqrt_nonneg _) (by linarith))
  refine le_trans (le_of_eq ?_) this
  ring

-- OWNER: part3
/-- The moments `∑ √p Re(u^k)`, `k ≥ 1`, are `o(W 1)`. -/
lemma moment_vanish (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => (∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, Real.sqrt p * (uChar q ^ k).re) /
      W (fun _ => 1) N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hW⟩ := W_one_lower
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = if n.Prime then ∑ q ∈ pairs n, (uChar q ^ k).re else 0 :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ (f : ℕ → ℝ) (N : ℕ), ∑ n ∈ range (N + 1), a n * f n =
      ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, (uChar q ^ k).re * f p := by
    intro f N
    rw [primesUpTo, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [ha]
    split_ifs <;> simp [sum_mul]
  have hth := theta_pairs k
  rw [if_neg (by omega)] at hth
  have hM := abel_transfer a (by simp [ha, Nat.not_prime_zero]) (by simp [ha, Nat.not_prime_one])
    (hth.congr fun N => by rw [hsum])
  rw [tendsto_zero_iff_norm_tendsto_zero] at hM ⊢
  have hM' := hM.const_mul (1 / c)
  rw [mul_zero] at hM'
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hM'
  filter_upwards [hW, eventually_ge_atTop 2] with N hN hN2
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hD : 0 < (N : ℝ) ^ (3 / 2 : ℝ) / Real.log N :=
    div_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) hlog
  have hWp : 0 < W (fun _ => 1) N := lt_of_lt_of_le (mul_pos hc hD) hN
  rw [hsum (fun n : ℕ => Real.sqrt n), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div _ (W (fun _ => 1) N), abs_div _ ((N : ℝ) ^ (3 / 2 : ℝ) / Real.log N), abs_of_pos hD,
    abs_of_pos hWp]
  simp only [mul_comm (Real.sqrt _)]
  calc _ ≤ |∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, (uChar q ^ k).re * Real.sqrt p| /
        (c * ((N : ℝ) ^ (3 / 2 : ℝ) / Real.log N)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hD) hN
    _ = _ := by ring

/-! ## Part 2: odd test functions -/

-- OWNER: part2
lemma cosArg_mem (q : ℕ × ℕ) : cosArg q ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold cosArg
  have ha : 0 ≤ (q.1 : ℝ) ^ 2 := sq_nonneg _
  have hb : 0 ≤ (q.2 : ℝ) ^ 2 := sq_nonneg _
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h, div_zero]
    constructor <;> norm_num
  · constructor
    · rw [le_div_iff₀ h]
      linarith
    · rw [div_le_iff₀ h]
      linarith

lemma h12_u (q : ℕ × ℕ) (hq : 0 < q.1) :
    (uChar q).re = cosArg q ∧ uChar q * starRingEnd ℂ (uChar q) = 1 := by
  have h0 : (0 : ℝ) < q.1 := by exact_mod_cast hq
  have hD : ((((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2).ne'
  have e : uChar q = (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I) ^ 2 /
      ((((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 : ℝ)) : ℂ) := by
    rw [uChar]
    push_cast
    ring
  rw [e]
  constructor
  · rw [Complex.div_ofReal_re]
    simp [sq, cosArg]
  · rw [map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm, ← mul_pow, Complex.mul_conj,
      Complex.normSq_add_mul_I, sq, div_self (mul_ne_zero hD hD)]

lemma h12_re_pow (u : ℂ) (hu : u * starRingEnd ℂ u = 1) (m j : ℕ) (hj : j ≤ m) :
    (u ^ j * starRingEnd ℂ u ^ (m - j)).re = (u ^ ((2 * j : ℤ) - m).natAbs).re := by
  rcases le_total m (2 * j) with h | h
  · have e : ((2 * j : ℤ) - m).natAbs = 2 * j - m := by omega
    rw [e, show u ^ j = u ^ (2 * j - m) * u ^ (m - j) by rw [← pow_add]; congr 1; omega,
      mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  · have e : ((2 * j : ℤ) - m).natAbs = m - 2 * j := by omega
    rw [e, show m - j = (m - 2 * j) + j by omega, pow_add, mul_left_comm, ← mul_pow, hu, one_pow,
      mul_one, ← map_pow, Complex.conj_re]

-- OWNER: part2
/-- `x^m = 2^{-m} ∑_j C(m,j) Re(u^{|2j-m|})` for `x = Re u`, `|u| = 1`. -/
lemma cosArg_pow (q : ℕ × ℕ) (hq : 0 < q.1) (m : ℕ) :
    cosArg q ^ m = (1 / 2 ^ m) * ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * (uChar q ^ ((2 * j : ℤ) - m).natAbs).re := by
  obtain ⟨hre, hu⟩ := h12_u q hq
  have hx : ((cosArg q : ℝ) : ℂ) = (uChar q + starRingEnd ℂ (uChar q)) / 2 := by
    rw [← hre, Complex.re_eq_add_conj]
  have e : ((cosArg q ^ m : ℝ) : ℂ) = ((1 / 2 ^ m : ℝ) : ℂ) * ∑ j ∈ range (m + 1),
      ((m.choose j : ℝ) : ℂ) * (uChar q ^ j * starRingEnd ℂ (uChar q) ^ (m - j)) := by
    rw [Complex.ofReal_pow, hx, div_pow, add_pow, div_eq_inv_mul]
    push_cast
    rw [one_div]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have h2 := congrArg Complex.re e
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h2
  rw [h2]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [h12_re_pow _ hu m j (by have := mem_range.1 hj; omega)]

lemma h12_swap (s : Finset ℕ) (F : ℕ → ℕ → ℕ × ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, ∑ j ∈ s, F j p q =
      ∑ j ∈ s, ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, F j p q :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

-- OWNER: part2
/-- Odd monomials have vanishing weighted mean (from `cosArg_pow` and `moment_vanish`). -/
lemma odd_moment (m : ℕ) (hm : Odd m) :
    Tendsto (fun N : ℕ => W (fun c => c ^ m) N / W (fun _ => 1) N) atTop (𝓝 0) := by
  have e : ∀ N, W (fun c => c ^ m) N = ∑ j ∈ range (m + 1), (1 / 2 ^ m * m.choose j : ℝ) *
      ∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, Real.sqrt p * (uChar q ^ ((2 * j : ℤ) - m).natAbs).re := by
    intro N
    simp only [W, mul_sum]
    rw [← h12_swap]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q hq => ?_
    have hq1 : 0 < q.1 := by
      simp only [pairs, mem_filter, mem_product, mem_Icc] at hq
      omega
    rw [cosArg_pow q hq1, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hz : ∀ j ∈ range (m + 1), Tendsto (fun N : ℕ => (1 / 2 ^ m * m.choose j : ℝ) *
      ((∑ p ∈ primesUpTo N, ∑ q ∈ pairs p, Real.sqrt p * (uChar q ^ ((2 * j : ℤ) - m).natAbs).re) /
        W (fun _ => 1) N)) atTop (𝓝 0) := by
    intro j _
    have hk : 1 ≤ ((2 * j : ℤ) - m).natAbs := by
      obtain ⟨r, rfl⟩ := hm
      exact Int.natAbs_pos.2 (by omega)
    have := (moment_vanish _ hk).const_mul (1 / 2 ^ m * m.choose j : ℝ)
    rwa [mul_zero] at this
  have := tendsto_finsetSum _ hz
  rw [sum_const_zero] at this
  refine this.congr fun N => ?_
  rw [e, sum_div]
  exact sum_congr rfl fun j _ => by ring

-- OWNER: part2
/-- Uniform approximation of an odd continuous function by an odd polynomial on `[-1, 1]`. -/
lemma odd_poly_approx (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc (-1) 1))
    (ho : ∀ c, h (-c) = -h c) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, (∀ c ∈ Set.Icc (-1 : ℝ) 1, |h c - P.eval c| ≤ ε) ∧
      ∀ m, Even m → P.coeff m = 0 := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hc ε hε
  refine ⟨∑ i ∈ (range (P.natDegree + 1)).filter Odd, Polynomial.monomial i (P.coeff i),
    fun c hc' => ?_, fun m hm => ?_⟩
  · have hneg : -c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
    have e : (∑ i ∈ (range (P.natDegree + 1)).filter Odd, Polynomial.monomial i (P.coeff i)).eval c =
        (P.eval c - P.eval (-c)) / 2 := by
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := P) c,
        Polynomial.eval_eq_sum_range (p := P) (-c), ← sum_sub_distrib, sum_div, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial]
      split_ifs with hi
      · rw [hi.neg_pow]
        ring
      · rw [(Nat.not_odd_iff_even.1 hi).neg_pow]
        ring
    rw [e]
    have h1 := hP c hc'
    have h2 := hP (-c) hneg
    rw [ho] at h2
    obtain ⟨a1, a2⟩ := abs_lt.1 h1
    obtain ⟨b1, b2⟩ := abs_lt.1 h2
    rw [abs_le]
    constructor <;> linarith
  · rw [Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    rintro rfl
    exact (Nat.not_even_iff_odd.2 (mem_filter.1 hi).2) hm

lemma h12_W_abs (g : ℝ → ℝ) {ε : ℝ} (hg : ∀ c ∈ Set.Icc (-1 : ℝ) 1, |g c| ≤ ε) (N : ℕ) :
    |W g N| ≤ ε * W (fun _ => 1) N := by
  simp only [W, mul_sum, mul_one]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_))
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hg _ (cosArg_mem q)) (Real.sqrt_nonneg _)

lemma h12_W_poly (P : Polynomial ℝ) (N : ℕ) :
    W (fun c => P.eval c) N = ∑ i ∈ range (P.natDegree + 1), P.coeff i * W (fun c => c ^ i) N := by
  simp only [W, Polynomial.eval_eq_sum_range, mul_sum]
  rw [h12_swap]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

-- OWNER: part2
/-- Equidistribution for odd test functions: `W h = o(W 1)`. -/
lemma odd_equidist (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc (-1) 1))
    (ho : ∀ c, h (-c) = -h c) :
    Tendsto (fun N : ℕ => W h N / W (fun _ => 1) N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP, hPo⟩ := odd_poly_approx h hc ho (half_pos hε)
  have hlim : Tendsto (fun N : ℕ => W (fun c => P.eval c) N / W (fun _ => 1) N) atTop (𝓝 0) := by
    have hz : ∀ i ∈ range (P.natDegree + 1), Tendsto (fun N : ℕ =>
        P.coeff i * (W (fun c => c ^ i) N / W (fun _ => 1) N)) atTop (𝓝 0) := by
      intro i _
      by_cases hi : Even i
      · simp [hPo i hi]
      · have := (odd_moment i (Nat.not_even_iff_odd.1 hi)).const_mul (P.coeff i)
        rwa [mul_zero] at this
    have := tendsto_finsetSum _ hz
    rw [sum_const_zero] at this
    refine this.congr fun N => ?_
    rw [h12_W_poly, sum_div]
    exact sum_congr rfl fun i _ => by ring
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)] with N hN2
  rw [Real.dist_eq, sub_zero] at hN2 ⊢
  have hb := h12_W_abs (fun c => h c - P.eval c) (fun c hc' => hP c hc') N
  have hW : W h N - W (fun c => P.eval c) N = W (fun c => h c - P.eval c) N := by
    simp only [W, ← sum_sub_distrib, mul_sub]
  rw [← hW] at hb
  have h0 : 0 ≤ W (fun _ => 1) N := sum_nonneg fun p _ => sum_nonneg fun q _ => by positivity
  rcases h0.eq_or_lt with hN | hN
  · rw [← hN, div_zero, abs_zero]
    exact hε
  have e : W h N / W (fun _ => 1) N = (W h N - W (fun c => P.eval c) N) / W (fun _ => 1) N +
      W (fun c => P.eval c) N / W (fun _ => 1) N := by ring
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_div, abs_of_pos hN]
  have : |W h N - W (fun c => P.eval c) N| / W (fun _ => 1) N ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    exact hb
  linarith

/-! ## Part 1: the reduction and the final ratio -/

lemma h12_sum_pairs (F : ℕ → ℕ × ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ primesUpTo n, ∑ q ∈ pairs p, F p q =
      ∑ s ∈ Icc 1 n, ∑ t ∈ Icc 1 n,
        if s % 2 = 1 ∧ t % 2 = 0 ∧ (s ^ 2 + t ^ 2).Prime ∧ s ^ 2 + t ^ 2 ≤ n
        then F (s ^ 2 + t ^ 2) (s, t) else 0 := by
  have key : ∀ p ∈ primesUpTo n, pairs p = ((Icc 1 n ×ˢ Icc 1 n).filter fun x : ℕ × ℕ =>
      x.1 % 2 = 1 ∧ x.2 % 2 = 0 ∧ (x.1 ^ 2 + x.2 ^ 2).Prime ∧ x.1 ^ 2 + x.2 ^ 2 ≤ n).filter
        fun x => x.1 ^ 2 + x.2 ^ 2 = p := by
    intro p hp
    simp only [primesUpTo, mem_filter, mem_range] at hp
    ext ⟨s, t⟩
    have h1 : s ≤ s ^ 2 + t ^ 2 := le_add_right (Nat.le_self_pow two_ne_zero s)
    have h2 : t ≤ s ^ 2 + t ^ 2 := le_add_left (Nat.le_self_pow two_ne_zero t)
    simp only [pairs, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2, rfl⟩
      exact ⟨⟨⟨⟨a1, by omega⟩, b1, by omega⟩, c1, c2, hp.2, by omega⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2, -, -⟩, rfl⟩
      exact ⟨⟨⟨a1, h1⟩, b1, h2⟩, c1, c2, rfl⟩
  calc _ = ∑ p ∈ primesUpTo n, ∑ x ∈ ((Icc 1 n ×ˢ Icc 1 n).filter fun x : ℕ × ℕ =>
      x.1 % 2 = 1 ∧ x.2 % 2 = 0 ∧ (x.1 ^ 2 + x.2 ^ 2).Prime ∧ x.1 ^ 2 + x.2 ^ 2 ≤ n).filter
        (fun x => x.1 ^ 2 + x.2 ^ 2 = p), F (x.1 ^ 2 + x.2 ^ 2) x :=
        sum_congr rfl fun p hp => by
          rw [key p hp]
          exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
    _ = ∑ x ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun x : ℕ × ℕ =>
      x.1 % 2 = 1 ∧ x.2 % 2 = 0 ∧ (x.1 ^ 2 + x.2 ^ 2).Prime ∧ x.1 ^ 2 + x.2 ^ 2 ≤ n),
        F (x.1 ^ 2 + x.2 ^ 2) x := by
      refine sum_fiberwise_of_maps_to (fun x hx => ?_) _
      simp only [mem_filter] at hx
      simp only [primesUpTo, mem_filter, mem_range]
      exact ⟨by omega, hx.2.2.2.1⟩
    _ = _ := by rw [sum_filter, sum_product]

lemma h12_sqrt_mul {D c a : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (h : D * c = a ^ 2) :
    Real.sqrt D * Real.sqrt c = a := by
  rw [← Real.sqrt_mul hD.le, h, Real.sqrt_sq ha]

-- OWNER: part1
lemma S_eq_W (n : ℕ) : (OMA.S_mo_348562.S n : ℝ) = W hS n := by
  rw [W, h12_sum_pairs (fun p q => Real.sqrt p * hS (cosArg q)), OMA.S_mo_348562.S]
  push_cast
  refine sum_congr rfl fun s hs => sum_congr rfl fun t _ => ?_
  split_ifs
  · have : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
    refine (h12_sqrt_mul (by positivity) (by positivity) ?_).symm
    simp only [cosArg]
    field_simp
    ring
  · rfl

-- OWNER: part1
lemma T_eq_W (n : ℕ) : (OMA.S_mo_348562.T n : ℝ) = W hT n := by
  rw [W, h12_sum_pairs (fun p q => Real.sqrt p * hT (cosArg q)), OMA.S_mo_348562.T]
  push_cast
  refine sum_congr rfl fun s hs => sum_congr rfl fun t _ => ?_
  split_ifs
  · have : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
    refine (h12_sqrt_mul (by positivity) (by positivity) ?_).symm
    simp only [cosArg]
    field_simp
    ring
  · rfl

-- OWNER: part1
/-- `s + t ≥ √p`. -/
lemma W_one_le (n : ℕ) : W (fun _ => 1) n ≤ W hS n + W hT n := by
  simp only [W, ← sum_add_distrib, ← mul_add, mul_one]
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => le_mul_of_one_le_right (Real.sqrt_nonneg _) ?_
  obtain ⟨h1, h2⟩ := cosArg_mem q
  have ha : 0 ≤ (1 + cosArg q) / 2 := by linarith
  have hb : 0 ≤ (1 - cosArg q) / 2 := by linarith
  simp only [hS, hT]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg ((1 + cosArg q) / 2),
    Real.sqrt_nonneg ((1 - cosArg q) / 2)]

-- OWNER: part1
lemma W_one_pos : ∀ᶠ n : ℕ in atTop, 0 < W (fun _ => 1) n := by
  filter_upwards [eventually_ge_atTop 5] with n hn
  refine Finset.sum_pos' (fun p _ => Finset.sum_nonneg fun q _ => by positivity) ⟨5, ?_, ?_⟩
  · simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by norm_num⟩
  · exact Finset.sum_pos' (fun q _ => by positivity) ⟨(1, 2), by decide, by positivity⟩

lemma W_sub (h g : ℝ → ℝ) (n : ℕ) : W h n - W g n = W (fun c => h c - g c) n := by
  simp only [W, ← sum_sub_distrib, mul_sub]

lemma hS_sub_hT_odd (c : ℝ) : hS (-c) - hT (-c) = -(hS c - hT c) := by
  simp only [hS, hT, sub_neg_eq_add, neg_sub]
  ring_nf

lemma hS_sub_hT_cont : ContinuousOn (fun c => hS c - hT c) (Set.Icc (-1) 1) := by
  unfold hS hT
  fun_prop

/-- The final ratio: with `a = W hS`, `b = W hT`, `r = (a - b)/(a + b) → 0` and `a/b = (1+r)/(1-r)`. -/
theorem main_ratio :
    Tendsto (fun n : ℕ => (OMA.S_mo_348562.S n : ℝ) / (OMA.S_mo_348562.T n : ℝ)) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun n : ℕ => (W hS n - W hT n) / W (fun _ => 1) n) atTop (𝓝 0) := by
    have := odd_equidist (fun c => hS c - hT c) hS_sub_hT_cont hS_sub_hT_odd
    refine this.congr fun n => ?_
    rw [W_sub]
  -- `r n = (a - b)/(a + b)` tends to `0`
  have hr : Tendsto (fun n : ℕ => (W hS n - W hT n) / (W hS n + W hT n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      ((tendsto_zero_iff_norm_tendsto_zero).1 hdiff)
    filter_upwards [W_one_pos] with n hn
    have hle := W_one_le n
    have hpos : 0 < W hS n + W hT n := lt_of_lt_of_le hn hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hpos, abs_of_pos hn]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hn hle
  have hlim : Tendsto (fun n : ℕ => (1 + (W hS n - W hT n) / (W hS n + W hT n)) /
      (1 - (W hS n - W hT n) / (W hS n + W hT n))) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hr
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    have h3 := h1.div h2 (by norm_num)
    simp only [add_zero, sub_zero, div_one] at h3
    exact h3
  refine hlim.congr' ?_
  filter_upwards [W_one_pos] with n hn
  have hpos : 0 < W hS n + W hT n := lt_of_lt_of_le hn (W_one_le n)
  rw [S_eq_W, T_eq_W]
  have e1 : 1 + (W hS n - W hT n) / (W hS n + W hT n) = 2 * W hS n / (W hS n + W hT n) := by
    field_simp
    ring
  have e2 : 1 - (W hS n - W hT n) / (W hS n + W hT n) = 2 * W hT n / (W hS n + W hT n) := by
    field_simp
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hpos.ne', mul_div_mul_left _ _ (two_ne_zero)]

end OMA.Hecke348562

theorem OMA.solution : type_of% @OMA.S_mo_348562.main :=
  OMA.Hecke348562.main_ratio
