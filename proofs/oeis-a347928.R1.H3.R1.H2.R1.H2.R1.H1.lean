import OMAReductions.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step H1 of reduction oeis-a347928.R1.H3.R1.H2.R1.H2.R1 (A347928): Corollary C2 (q = 7), index 2 * m.
-- Credit: @MK-Henry
-- Claim: let n = 2 * m, K = v2(m) + 1 with 7 | 2^K - 1 (so 3 | K) and 7 not dividing K, n = 0 or 1 modulo 7, and
-- D(n) = sum over 0 < Z < 2m with v2(Z) > K of (2^(-v2(Z)) - 1) phi(n - Z) non-zero in Z/7, phi(t) = t (t - 1) (2t - 1).
-- Then 7 does not divide the content of P(n).
-- Proof. Same infrastructure as Theorem C (steps R1.H4.R1.H2.R1.H1 and R1.H3.R1.H2.R1.H1): the refinement V of P(n)
-- with one variable per 2-adic level, the curve a_j = -(1+X)^((2^j - 1) mod 7) in F_7[X]/(X^4), on which 7 | content
-- forces the X^3-coefficient to vanish, and its explicit expansion into first order terms (zero by support), diagonal
-- pairs e < K and triples {e, e, e'} with e < K. Here n (n - 1) = 0 in Z/7, so the pairs vanish, and so do the
-- triples with e' < K (their digit sum is a multiple of n (n - 1)); level K has coefficient 1 - 2^K = 0. The
-- triples with e' > K give 2 [X^3] = + (1/2) S_K sum_(e' >= K) (2^(-e') - 1) Psi(e'), where Psi(e') is the
-- digit sum of phi(n - Z) over v2(Z) = e', and S_K = sum_(e<K) 8^(-e) (1 - 2^e)^2 = K in Z/7 (period 3). Re-indexing
-- gives 2 [X^3] = + (1/2) K D(n), which is non-zero under the hypotheses.

-- Part C1
namespace OMA.ZC

open OMA.S_oeis_a347928

open Polynomial OMA.S_oeis_a347928

lemma P_zero : P 0 = 0 := by rw [P.eq_1]

lemma P_one : P 1 = X := by rw [P.eq_2]

lemma P_rec (n : ℕ) : P (n + 2) =
    (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)
      + ∑ k ∈ Finset.range (n + 1), P (k + 1) * P (n + 1 - k) := by
  rw [P.eq_3]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => P (k + 1) * P (n + 1 - k)) (n + 1)

/-- The full refinement (one variable `a j` for the symmetry cycles of length `2^j`), normalised
like `N_n`, with `h` playing the role of `1/2`. -/
def V (R : Type) [CommRing R] (h : R) : ℕ → (ℕ → R) → R
  | 0 => fun _ => 0
  | 1 => fun a => a 0
  | (n+2) => fun a =>
      h * ((if Even (n+2) then V R h ((n+2)/2) (fun j => a (j+1)) else 0)
        + ∑ k : Fin (n+1), V R h (k.1+1) a * V R h (n+1-k.1) a)
decreasing_by
  all_goals (try have := k.2)
  all_goals omega

section basics

variable {R : Type} [CommRing R]

lemma V_zero (h : R) (a : ℕ → R) : V R h 0 a = 0 := by rw [V.eq_1]

lemma V_one (h : R) (a : ℕ → R) : V R h 1 a = a 0 := by rw [V.eq_2]

lemma V_rec (h : R) (n : ℕ) (a : ℕ → R) : V R h (n + 2) a =
    h * ((if Even (n + 2) then V R h ((n + 2) / 2) (fun j => a (j + 1)) else 0)
      + ∑ k ∈ Finset.range (n + 1), V R h (k + 1) a * V R h (n + 1 - k) a) := by
  rw [V.eq_3]
  beta_reduce
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun k => V R h (k + 1) a * V R h (n + 1 - k) a) (n + 1)

lemma V_map {S : Type} [CommRing S] (f : R →+* S) (h : R) (n : ℕ) : ∀ a : ℕ → R,
    f (V R h n a) = V S (f h) n (fun j => f (a j)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec, map_mul, map_add, map_sum]
      congr 2
      · split_ifs with hev
        · exact ih ((n+2)/2) (by omega) (fun j => a (j + 1))
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]

/-- The diagonal is `P` itself: `P(n)(2t) = 2^(2n-1) V(n)(t, t, ...)`. -/
lemma V_diag (h : R) (h2 : (2 : R) * h = 1) (n : ℕ) : ∀ t : R,
    aeval (2 * t) (P n) = 2 ^ (2 * n - 1) * V R h n (fun _ => t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n, ih with
    | 0, _ => simp [V_zero, P_zero]
    | 1, _ => simp [V_one, P_one]
    | (n+2), ih =>
      rw [P_rec, V_rec, map_add, map_sum]
      have hpow : (2 : R) ^ (2 * (n + 2) - 1) * h = 2 ^ (2 * n + 2) := by
        have : 2 * (n + 2) - 1 = (2 * n + 2) + 1 := by omega
        rw [this, pow_succ, mul_assoc, h2, mul_one]
      rw [← mul_assoc, hpow, mul_add, Finset.mul_sum]
      congr 1
      · split_ifs with hev
        · obtain ⟨r, hr⟩ := hev
          have hhalf : (n + 2) / 2 = r := by omega
          rw [map_mul, map_pow, map_ofNat, hhalf, ih r (by omega)]
          have : 2 * n + 2 = (n + 1) + (2 * r - 1) := by omega
          rw [this, pow_add]
          ring
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : 2 * n + 2 = (2 * (k + 1) - 1) + (2 * (n + 1 - k) - 1) := by omega
        rw [this, pow_add]
        ring

/-- The symmetry, valid for every `γ`. -/
lemma V_sym (h : R) (n : ℕ) : ∀ (γ : R) (a : ℕ → R),
    V R h n (fun j => γ ^ (2 ^ j) * a j) = γ ^ n * V R h n a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      have hsum : ∀ k ∈ Finset.range (n + 1),
          V R h (k + 1) (fun j => γ ^ (2 ^ j) * a j) * V R h (n + 1 - k) (fun j => γ ^ (2 ^ j) * a j)
            = γ ^ (n + 2) * (V R h (k + 1) a * V R h (n + 1 - k) a) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : n + 2 = (k + 1) + (n + 1 - k) := by omega
        rw [this, pow_add]
        ring
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev
        have hhalf : (n + 2) / 2 = r := by omega
        rw [hhalf]
        have hshift : (fun j => (fun j => γ ^ (2 ^ j) * a j) (j + 1))
            = (fun j => (γ ^ 2) ^ (2 ^ j) * a (j + 1)) := by
          funext j
          simp only
          rw [← pow_mul, pow_succ, mul_comm 2 (2 ^ j)]
        rw [hshift, ih r (by omega) (γ ^ 2) (fun j => a (j + 1))]
        have : γ ^ (n + 2) = (γ ^ 2) ^ r := by rw [← pow_mul]; congr 1; omega
        rw [this]
        ring
      · ring

/-- `V n a` only depends on the levels `j` with `2^j ≤ n`. -/
lemma V_local (h : R) (n : ℕ) : ∀ (a b : ℕ → R), (∀ j, 2 ^ j ≤ n → a j = b j) →
    V R h n a = V R h n b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one, hab 0 (by norm_num)]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      congr 2
      · split_ifs with hev
        · apply ih ((n+2)/2) (by omega)
          intro j hj
          apply hab (j + 1)
          rw [pow_succ]
          omega
        · rfl
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega) a b (fun j hj => hab j (by omega)),
          ih (n+1-k) (by omega) a b (fun j hj => hab j (by omega))]

/-- The base point: all variables `-1`. -/
lemma V_neg_one (h : R) (n : ℕ) :
    V R h n (fun _ => -1) = if n = 1 then -1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have h22 : (0 + 2) / 2 = 1 := rfl
        have hev : Even (0 + 2) := by decide
        rw [if_pos hev, h22, Finset.sum_range_one]
        simp [V_one]
      · have hsum : ∑ k ∈ Finset.range (n+1),
            V R h (k+1) (fun _ => -1) * V R h (n+1-k) (fun _ => -1) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
          by_cases h1 : k + 1 = 1
          · have h2 : ¬ (n + 1 - k = 1) := by omega
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        have h2 : ¬ (n + 2 = 1) := by omega
        rw [hsum, if_neg h2, add_zero]
        by_cases hev : Even (n + 2)
        · obtain ⟨r, hr⟩ := hev
          have h1 : ¬ ((n+2)/2 = 1) := by omega
          rw [if_pos ⟨r, hr⟩]
          have := ih ((n+2)/2) (by omega)
          rw [this, if_neg h1, mul_zero]
        · rw [if_neg hev, mul_zero]

end basics

end OMA.ZC

-- Part C2
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-- Power series over `ZMod q`. -/
abbrev SF (q : ℕ) := PowerSeries (ZMod q)

/-- `1/2` in `ZMod q` (for odd `q`). -/
def hq (q : ℕ) : ZMod q := ((q + 1) / 2 : ℕ)

section series

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma two_mul_hq (q : ℕ) [hodd : Fact (q % 2 = 1)] : (2 : ZMod q) * hq q = 1 := by
  have h2 : 2 * ((q + 1) / 2) = q + 1 := by have := hodd.out; omega
  have h := congrArg (fun k : ℕ => (k : ZMod q)) h2
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_self, zero_add] at h
  exact h

/-- Coefficient series of level `j`: `n ↦` the `k`-th coefficient of `V n` at the shifted curve. -/
noncomputable def Gs (q : ℕ) (a : ℕ → Polynomial (ZMod q)) (j k : ℕ) : SF q :=
  PowerSeries.mk (fun n => (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) n (fun i => a (i + j))).coeff k)

lemma sum_antidiag_shift {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ)
    (h0 : ∀ b, f 0 b = 0) (h0' : ∀ a, f a 0 = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2), f p.1 p.2
      = ∑ j ∈ Finset.range (n+1), f (j+1) (n+1-j) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f (n+2), Finset.sum_range_succ',
    Finset.sum_range_succ, h0, add_zero]
  have hlast : f (n + 1 + 1) (n + 2 - (n + 1 + 1)) = 0 := by
    have : n + 2 - (n + 1 + 1) = 0 := by omega
    rw [this]; exact h0' _
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have : n + 2 - (j + 1) = n + 1 - j := by omega
  rw [this]

lemma poly_coeff_mul_range {A : Type} [CommRing A] (p p' : Polynomial A) (k : ℕ) :
    (p * p').coeff k = ∑ i ∈ Finset.range (k+1), p.coeff i * p'.coeff (k - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p'.coeff j) k



lemma C_two : PowerSeries.C (2 : ZMod q) = 2 := map_ofNat _ 2

lemma Gs_eq (a : ℕ → Polynomial (ZMod q)) (j k : ℕ) :
    PowerSeries.C (2 : ZMod q) * Gs q a j k
      = PowerSeries.C (2 * (a j).coeff k) * PowerSeries.X
        + PowerSeries.expand 2 two_ne_zero (Gs q a (j + 1) k)
        + ∑ i ∈ Finset.range (k+1), Gs q a j i * Gs q a j (k - i) := by
  ext n
  rw [PowerSeries.coeff_C_mul, map_add, map_add, map_sum, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_mul, Gs, PowerSeries.coeff_mk]
  match n with
  | 0 =>
    simp [V_zero]
  | 1 =>
    have hodd : ¬ (2 ∣ 1) := by decide
    rw [if_neg hodd, add_zero, if_pos rfl, mul_one, V_one, zero_add]
    have hz : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
        (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.1 (fun i => a (i + j))).coeff i
          * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.2 (fun i => a (i + j))).coeff (k - i) = 0 := by
      intro i _
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) x (fun i => a (i + j))).coeff i
          * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) y (fun i => a (i + j))).coeff (k - i)) 1]
      simp [Finset.sum_range_succ, V_zero]
    rw [Finset.sum_eq_zero hz, add_zero]
  | (n+2) =>
    have hne : ¬ (n + 2 = 1) := by omega
    rw [if_neg hne, mul_zero, zero_add]
    rw [V_rec]
    rw [Polynomial.coeff_C_mul, ← mul_assoc, two_mul_hq, one_mul]
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (i + 1) (fun i => a (i + j))
          * V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (n + 1 - i) (fun i => a (i + j))).coeff k
        = ∑ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.1 (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.2 (fun i => a (i + j))).coeff (k - i) := by
      have h1 : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.1 (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) p.2 (fun i => a (i + j))).coeff (k - i)
          = ∑ t ∈ Finset.range (n+1), (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (t+1) (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (n+1-t) (fun i => a (i + j))).coeff (k - i) := by
        intro i _
        exact sum_antidiag_shift (fun x y => (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) x (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) y (fun i => a (i + j))).coeff (k - i)) n
          (fun b => by simp [V_zero]) (fun a' => by simp [V_zero])
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      exact poly_coeff_mul_range _ _ k
    rw [hsum]
    congr 1
    by_cases hev : Even (n + 2)
    · have hdvd : 2 ∣ n + 2 := even_iff_two_dvd.mp hev
      rw [if_pos hev, if_pos hdvd]
      have hf : (fun i => (fun i => a (i + j)) (i + 1)) = (fun i => a (i + (j + 1))) := by
        funext i
        simp only
        congr 1
        omega
      rw [hf]
    · have hdvd : ¬ (2 ∣ n + 2) := fun h => hev (even_iff_two_dvd.mpr h)
      rw [if_neg hev, if_neg hdvd]
      simp

/-- Order zero: along a curve through the base point, the zeroth coefficient series is `-X`. -/
lemma Gs_zero (a : ℕ → Polynomial (ZMod q)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Gs q a j 0 = - PowerSeries.X := by
  ext n
  rw [Gs, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X]
  have hc : (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) n (fun i => a (i + j))).coeff 0
      = Polynomial.constantCoeff (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) n (fun i => a (i + j))) := by
    rw [Polynomial.constantCoeff_apply]
  rw [hc, V_map]
  have hf : (fun i => Polynomial.constantCoeff (a (i + j))) = (fun _ => (-1 : ZMod q)) := by
    funext i
    rw [Polynomial.constantCoeff_apply, ha]
  have h4 : Polynomial.constantCoeff (Polynomial.C (hq q)) = hq q := by simp
  rw [hf, h4, V_neg_one]
  split_ifs <;> simp

/-- The linear operator of the linearised equations. -/
noncomputable def Lop (q : ℕ) (U : ℕ → SF q) (j : ℕ) : SF q :=
  PowerSeries.C (2 : ZMod q) * (1 + PowerSeries.X) * U j - PowerSeries.expand 2 two_ne_zero (U (j + 1))

lemma Gs_one_eq (a : ℕ → Polynomial (ZMod q)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop q (fun j => Gs q a j 1) j = PowerSeries.C (2 * (a j).coeff 1) * PowerSeries.X := by
  have h := Gs_eq a j 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.sub_zero, Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

lemma Gs_two_eq (a : ℕ → Polynomial (ZMod q)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop q (fun j => Gs q a j 2) j = PowerSeries.C (2 * (a j).coeff 2) * PowerSeries.X
      + Gs q a j 1 * Gs q a j 1 := by
  have h := Gs_eq a j 2
  have e0 : (2 : ℕ) - 0 = 2 := rfl
  have e1 : (2 : ℕ) - 1 = 1 := rfl
  have e2 : (2 : ℕ) - 2 = 0 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2,
    Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

/-- Uniqueness for the linearised equations. -/
lemma Lop_unique (U W : ℕ → SF q)
    (hU : ∀ j, PowerSeries.constantCoeff (U j) = 0) (hW : ∀ j, PowerSeries.constantCoeff (W j) = 0)
    (hL : ∀ j, Lop q U j = Lop q W j) : ∀ j, U j = W j := by
  have key : ∀ n j, PowerSeries.coeff n (U j) = PowerSeries.coeff n (W j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      match n, ih with
      | 0, _ =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hU, hW]
      | (m+1), ih =>
        have hc := congrArg (PowerSeries.coeff (m+1)) (hL j)
        simp only [Lop, map_sub, mul_add, mul_one, add_mul, map_add, PowerSeries.coeff_C_mul,
          mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand] at hc
        have hprev := ih m (by omega) j
        have hhalf : (if 2 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 2) (U (j + 1)) else 0)
            = (if 2 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 2) (W (j + 1)) else 0) := by
          split_ifs with hd
          · exact ih ((m+1)/2) (by omega) (j+1)
          · rfl
        rw [hprev, hhalf] at hc
        have h2 : (2 : ZMod q) * PowerSeries.coeff (m + 1) (U j)
            = 2 * PowerSeries.coeff (m + 1) (W j) := by linear_combination hc
        have hu : IsUnit (2 : ZMod q) := IsUnit.of_mul_eq_one _ (two_mul_hq q)
        exact hu.mul_left_cancel h2
  intro j
  ext n
  exact key n j

lemma pow2_ne (e : ℕ) : 2 ^ e ≠ 0 := pow_ne_zero e two_ne_zero

lemma expand_congr {p p' : ℕ} (hpq : p = p') (hp : p ≠ 0) (hq : p' ≠ 0) (f : SF q) :
    PowerSeries.expand p hp f = PowerSeries.expand p' hq f := by
  subst hpq; rfl

lemma expand_two_pow_succ (e : ℕ) (f : SF q) :
    PowerSeries.expand 2 two_ne_zero (PowerSeries.expand (2 ^ e) (pow2_ne e) f)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr (by rw [pow_succ']) _ _ f

lemma expand_pow_two (e : ℕ) (f : SF q) :
    PowerSeries.expand (2 ^ e) (pow2_ne e) (PowerSeries.expand 2 two_ne_zero f)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr (by rw [pow_succ]) _ _ f

lemma expand_pow_zero (f : SF q) :
    PowerSeries.expand (2 ^ 0) (pow2_ne 0) f = f := by
  rw [expand_congr (by norm_num : 2 ^ 0 = 1) _ one_ne_zero, PowerSeries.expand_one_apply]

noncomputable def Os (q : ℕ) : SF q := PowerSeries.mk (fun N => if N % 2 = 1 then 1 else 0)
noncomputable def Rs (q : ℕ) : SF q := PowerSeries.mk (fun N => if N = 0 then 0 else 1)
noncomputable def Ps (q : ℕ) : SF q :=
  PowerSeries.mk (fun N => if N = 0 then 1 else 2 * (-1) ^ N)

noncomputable def Oe (q : ℕ) (e : ℕ) : SF q := PowerSeries.expand (2 ^ e) (pow2_ne e) (Os q)
noncomputable def ExR (q : ℕ) (e : ℕ) : SF q := PowerSeries.expand (2 ^ e) (pow2_ne e) (Rs q)

/-- The closed form of `Σ_{i ≤ m} 2^i P(w^(2^i))`. -/
noncomputable def Pi (q : ℕ) (m : ℕ) : SF q :=
  ((2 : SF q) ^ (m + 1) - 1) - 2 * (Rs q) + (2 : SF q) ^ (m + 2) * ExR q (m + 1)

lemma Oe_zero : Oe q 0 = (Os q) := expand_pow_zero (Os q)
lemma ExR_zero : ExR q 0 = (Rs q) := expand_pow_zero (Rs q)
lemma Oe_succ (e : ℕ) : PowerSeries.expand 2 two_ne_zero (Oe q e) = Oe q (e + 1) :=
  expand_two_pow_succ e (Os q)
lemma ExR_succ (e : ℕ) : PowerSeries.expand 2 two_ne_zero (ExR q e) = ExR q (e + 1) :=
  expand_two_pow_succ e (Rs q)

lemma constantCoeff_Os : PowerSeries.constantCoeff (Os q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Os, PowerSeries.coeff_mk]; simp

lemma constantCoeff_Rs : PowerSeries.constantCoeff (Rs q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Rs, PowerSeries.coeff_mk]; simp

lemma constantCoeff_ExR (e : ℕ) : PowerSeries.constantCoeff (ExR q e) = 0 := by
  rw [ExR, PowerSeries.constantCoeff_expand, constantCoeff_Rs]

lemma constantCoeff_Oe (e : ℕ) : PowerSeries.constantCoeff (Oe q e) = 0 := by
  rw [Oe, PowerSeries.constantCoeff_expand, constantCoeff_Os]

lemma coeff_X_sq_mul (f : SF q) (N : ℕ) :
    PowerSeries.coeff (N + 2) ((PowerSeries.X : SF q) ^ 2 * f) = PowerSeries.coeff N f := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]; congr 1

lemma one_sub_X_sq_mul_Os : (1 - (PowerSeries.X : SF q) ^ 2) * (Os q) = (PowerSeries.X : SF q) := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  match N with
  | 0 => simp [Os, PowerSeries.coeff_X_pow_mul']
  | 1 => simp [Os, PowerSeries.coeff_X_pow_mul']
  | (N+2) =>
    rw [coeff_X_sq_mul, Os, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      if_neg (show ¬ (N + 2 = 1) by omega), show (N + 2) % 2 = N % 2 by omega, sub_self]

lemma one_sub_X_mul_Rs : (1 - (PowerSeries.X : SF q)) * (Rs q) = (PowerSeries.X : SF q) := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  match N with
  | 0 => simp [Rs]
  | (N+1) =>
    rw [PowerSeries.coeff_succ_X_mul, Rs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), sub_self]

lemma one_add_X_mul_Ps : (1 + (PowerSeries.X : SF q)) * (Ps q) = 1 - (PowerSeries.X : SF q) := by
  ext N
  rw [add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_one]
  match N with
  | 0 => simp [Ps]
  | (N+1) =>
    rw [PowerSeries.coeff_succ_X_mul, Ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ]; ring

lemma Ps_eq : (Ps q) = 1 - 2 * (Rs q) + 4 * ExR q 1 := by
  ext N
  have h2 : (2 : SF q) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have h4 : (4 : SF q) = PowerSeries.C 4 := (map_ofNat _ 4).symm
  rw [h2, h4, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    ExR, PowerSeries.coeff_expand]
  simp only [Ps, Rs, PowerSeries.coeff_mk, pow_one]
  rcases Nat.even_or_odd N with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp
    · have h1 : r + r ≠ 0 := by omega
      have h2 : 2 ∣ r + r := ⟨r, by ring⟩
      have h3 : (r + r) / 2 ≠ 0 := by omega
      simp only [h1, h2, h3, if_false, if_true]
      rw [show r + r = 2 * r by ring, pow_mul]; norm_num
  · subst hr
    have h1 : 2 * r + 1 ≠ 0 := by omega
    have h2 : ¬ 2 ∣ 2 * r + 1 := by omega
    simp only [h1, h2, if_false]
    rw [pow_succ, pow_mul]; norm_num

lemma Pi_zero : Pi q 0 = (Ps q) := by
  rw [Pi, Ps_eq]; ring

lemma Pi_succ (m : ℕ) : Pi q (m + 1) = (Ps q) + 2 * PowerSeries.expand 2 two_ne_zero (Pi q m) := by
  have e2 : PowerSeries.expand 2 two_ne_zero (2 : SF q) = 2 := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.expand_C]
  have eR : PowerSeries.expand 2 two_ne_zero (Rs q) = ExR q 1 := by
    rw [← ExR_zero, ExR_succ]
  rw [Pi, Pi, Ps_eq, map_add, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_one, e2, eR,
    ExR_succ]
  ring

/-- `O(w)^2 = Σ x w^(2x)`. -/
noncomputable def Q2 (q : ℕ) : SF q := (Os q) * (Os q)

lemma one_sub_X_sq_mul_Q2 : (1 - (PowerSeries.X : SF q) ^ 2) * (Q2 q) = (PowerSeries.X : SF q) * (Os q) := by
  rw [Q2, ← mul_assoc, one_sub_X_sq_mul_Os]

lemma coeff_rec (F G : SF q) (hFG : (1 - (PowerSeries.X : SF q) ^ 2) * F = G) (N : ℕ) :
    PowerSeries.coeff (N + 2) F = PowerSeries.coeff (N + 2) G + PowerSeries.coeff N F := by
  have h := congrArg (PowerSeries.coeff (N + 2)) hFG
  rw [sub_mul, one_mul, map_sub, coeff_X_sq_mul] at h
  linear_combination h

lemma Q2_coeff (x : ℕ) :
    PowerSeries.coeff (2 * x) (Q2 q) = (x : (ZMod q)) ∧ PowerSeries.coeff (2 * x + 1) (Q2 q) = 0 := by
  induction x with
  | zero =>
    constructor
    · simp [Q2, constantCoeff_Os]
    · rw [Q2, PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, Os]
  | succ x ih =>
    constructor
    · rw [show 2 * (x + 1) = 2 * x + 2 by ring, coeff_rec (Q2 q) _ one_sub_X_sq_mul_Q2,
        show 2 * x + 2 = (2 * x + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul, ih.1, Os,
        PowerSeries.coeff_mk, if_pos (by omega)]
      push_cast; ring
    · rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring, coeff_rec (Q2 q) _ one_sub_X_sq_mul_Q2,
        show 2 * x + 1 + 2 = (2 * x + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul, ih.2, Os,
        PowerSeries.coeff_mk, if_neg (by omega), add_zero]

/-- `R(w^2) O(w)^2`, coefficients `x(x-1)/2` at `2x`. -/
noncomputable def T2 (q : ℕ) : SF q := ExR q 1 * (Q2 q)

lemma one_sub_X_sq_mul_ExR1 : (1 - (PowerSeries.X : SF q) ^ 2) * ExR q 1 = (PowerSeries.X : SF q) ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) (one_sub_X_mul_Rs (q := q))
  rw [map_mul, map_sub, map_one, PowerSeries.expand_X, ← ExR_zero, ExR_succ] at h
  exact h

lemma one_sub_X_sq_mul_T2 : (1 - (PowerSeries.X : SF q) ^ 2) * (T2 q) = (PowerSeries.X : SF q) ^ 2 * (Q2 q) := by
  rw [T2, ← mul_assoc, one_sub_X_sq_mul_ExR1]


lemma T2_coeff (x : ℕ) :
    PowerSeries.coeff (2 * x) (T2 q) = (x : (ZMod q)) * ((x : (ZMod q)) - 1) * hq q
      ∧ PowerSeries.coeff (2 * x + 1) (T2 q) = 0 := by
  induction x with
  | zero =>
    constructor
    · simp [T2, Q2, constantCoeff_Os]
    · rw [T2, PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, Q2, constantCoeff_Os, constantCoeff_ExR]
  | succ x ih =>
    constructor
    · rw [show 2 * (x + 1) = 2 * x + 2 by ring, coeff_rec (T2 q) _ one_sub_X_sq_mul_T2,
        coeff_X_sq_mul, (Q2_coeff x).1, ih.1]
      push_cast
      linear_combination (-(x : (ZMod q))) * two_mul_hq q
    · rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring, coeff_rec (T2 q) _ one_sub_X_sq_mul_T2,
        coeff_X_sq_mul, (Q2_coeff x).2, ih.2, add_zero]

lemma Oe_sq (e : ℕ) : Oe q e * Oe q e = PowerSeries.expand (2 ^ e) (pow2_ne e) (Q2 q) := by
  rw [Oe, Q2, map_mul]

lemma ExR_one : ExR q 1 = PowerSeries.expand 2 two_ne_zero (Rs q) := expand_congr (by norm_num) _ _ (Rs q)

lemma ExR_Oe_sq (e : ℕ) :
    ExR q (e + 1) * (Oe q e * Oe q e) = PowerSeries.expand (2 ^ e) (pow2_ne e) (T2 q) := by
  rw [Oe_sq, T2, map_mul, ExR_one, expand_pow_two, ExR]

/-- Coefficients of `O_e`: `1` exactly at the `N` with 2-adic valuation `e`. -/
lemma coeff_Oe (e N : ℕ) :
    PowerSeries.coeff N (Oe q e) = if 2 ^ e ∣ N ∧ ¬ 2 ^ (e + 1) ∣ N then 1 else 0 := by
  rw [Oe, PowerSeries.coeff_expand]
  by_cases h1 : 2 ^ e ∣ N
  · obtain ⟨r, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _), Os, PowerSeries.coeff_mk, Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (e + 1) ∣ 2 ^ e * r ↔ 2 ∣ r := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    by_cases hr : 2 ∣ r
    · rw [if_neg (by omega), if_neg (fun h => h.2 (hiff.mpr hr))]
    · rw [if_pos (by omega), if_pos ⟨dvd_mul_right _ _, fun h => hr (hiff.mp h)⟩]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

end series

end OMA.ZC

-- Part C2b
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section more

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma Gs_three_eq (a : ℕ → Polynomial (ZMod q)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop q (fun j => Gs q a j 3) j = PowerSeries.C (2 * (a j).coeff 3) * PowerSeries.X
      + PowerSeries.C 2 * (Gs q a j 1 * Gs q a j 2) := by
  have h := Gs_eq a j 3
  have e0 : (3 : ℕ) - 0 = 3 := rfl
  have e1 : (3 : ℕ) - 1 = 2 := rfl
  have e2 : (3 : ℕ) - 2 = 1 := rfl
  have e3 : (3 : ℕ) - 3 = 0 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2, e3,
    Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

/-- `T(w) = Σ k w^k = R + R^2`. -/
noncomputable def Ts (q : ℕ) : SF q := Rs q + Rs q ^ 2

lemma coeff_Rs (N : ℕ) : PowerSeries.coeff N (Rs q) = if N = 0 then 0 else 1 := by
  rw [Rs, PowerSeries.coeff_mk]

lemma coeff_succ_of_one_sub_X (F G : SF q) (h : (1 - PowerSeries.X) * F = PowerSeries.X * G)
    (N : ℕ) : PowerSeries.coeff (N + 1) F = PowerSeries.coeff N G + PowerSeries.coeff N F := by
  have h1 := congrArg (PowerSeries.coeff (N + 1)) h
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h1
  linear_combination h1

lemma one_sub_X_mul_Ts : (1 - PowerSeries.X) * Ts q = PowerSeries.X * (1 + Rs q) := by
  have h := one_sub_X_mul_Rs (q := q)
  unfold Ts
  linear_combination (1 + Rs q) * h

lemma constantCoeff_Ts : PowerSeries.constantCoeff (Ts q) = 0 := by
  simp [Ts, constantCoeff_Rs]

lemma coeff_Ts (N : ℕ) : PowerSeries.coeff N (Ts q) = (N : ZMod q) := by
  induction N with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Ts]; simp
  | succ N ih =>
    rw [coeff_succ_of_one_sub_X _ _ one_sub_X_mul_Ts, ih, map_add, PowerSeries.coeff_one, coeff_Rs]
    by_cases h : N = 0
    · subst h; simp
    · rw [if_neg h, if_neg h]; push_cast; ring

lemma coeff_TsR (N : ℕ) :
    2 * PowerSeries.coeff N (Ts q * Rs q) = (N : ZMod q) * ((N : ZMod q) - 1) := by
  induction N with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_Ts]; simp
  | succ N ih =>
    rw [coeff_succ_of_one_sub_X (Ts q * Rs q) (Ts q)
      (by linear_combination (Ts q) * one_sub_X_mul_Rs (q := q)), mul_add, ih, coeff_Ts]
    push_cast; ring

lemma coeff_TsR2 (N : ℕ) :
    6 * PowerSeries.coeff N (Ts q * Rs q ^ 2)
      = (N : ZMod q) * ((N : ZMod q) - 1) * ((N : ZMod q) - 2) := by
  induction N with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_Ts]; simp
  | succ N ih =>
    rw [coeff_succ_of_one_sub_X (Ts q * Rs q ^ 2) (Ts q * Rs q)
      (by linear_combination (Ts q * Rs q) * one_sub_X_mul_Rs (q := q))]
    have h2 := coeff_TsR (q := q) N
    push_cast
    linear_combination 3 * h2 + ih

lemma Rs_sq [Fact q.Prime] : Rs q ^ 2 = ExR q 1 * (1 + 2 * Rs q) := by
  have hR := one_sub_X_mul_Rs (q := q)
  have hR1 := one_sub_X_sq_mul_ExR1 (q := q)
  have hne : ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) : SF q) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  apply mul_left_cancel₀ hne
  linear_combination ((1 + PowerSeries.X) * ((1 - PowerSeries.X) * Rs q + PowerSeries.X)
    - 2 * PowerSeries.X ^ 2) * hR - ((1 - PowerSeries.X) * (1 + 2 * Rs q)) * hR1

lemma Ps_sq [Fact q.Prime] : Ps q ^ 2 = 1 - 4 * Ts q + 16 * (ExR q 1 + ExR q 1 ^ 2) := by
  rw [Ps_eq]; unfold Ts
  linear_combination 8 * Rs_sq (q := q)

/-- `sgv m = Σ_{i ≤ m} 4^i = (4^(m+1) - 1)/3`. -/
def sgv (q : ℕ) (m : ℕ) : ZMod q := ∑ i ∈ Finset.range (m + 1), (4 : ZMod q) ^ i

lemma sgv_zero : sgv q 0 = 1 := by simp [sgv]

lemma sgv_succ (m : ℕ) : sgv q (m + 1) = 1 + 4 * sgv q m := by
  unfold sgv
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma three_sgv (m : ℕ) : 3 * sgv q m = 4 ^ (m + 1) - 1 := by
  induction m with
  | zero => rw [sgv_zero]; ring
  | succ m ih => rw [sgv_succ]; linear_combination 4 * ih

/-- Closed form of `Σ_{i ≤ m} 4^i P(w^(2^i))^2`. -/
noncomputable def Sg (q : ℕ) (m : ℕ) : SF q :=
  PowerSeries.C (sgv q m) - 4 * Ts q + (4 : SF q) ^ (m + 2) * (ExR q (m + 1) + ExR q (m + 1) ^ 2)

lemma expand_Rs : PowerSeries.expand 2 two_ne_zero (Rs q) = ExR q 1 := by
  rw [← ExR_zero, ExR_succ]

lemma Sg_zero [Fact q.Prime] : Sg q 0 = Ps q ^ 2 := by
  rw [Sg, sgv_zero, map_one, Ps_sq]; ring

lemma Sg_succ [Fact q.Prime] (m : ℕ) :
    Sg q (m + 1) = Ps q ^ 2 + 4 * PowerSeries.expand 2 two_ne_zero (Sg q m) := by
  rw [Ps_sq]
  simp only [Sg, Ts, map_add, map_sub, map_mul, map_pow, map_ofNat, expand_Rs, ExR_succ,
    PowerSeries.expand_C, sgv_succ, map_one]
  ring

/-- The bracket of the cubic terms: `Π_ν Π_μ - ½ Π_ν^2 + ½ Σ_ν`. -/
noncomputable def Bf (q : ℕ) (ν μ : ℕ) : SF q :=
  Pi q ν * Pi q μ - PowerSeries.C (hq q) * Pi q ν ^ 2 + PowerSeries.C (hq q) * Sg q ν

lemma Bf_zero [Fact q.Prime] (μ : ℕ) : Bf q 0 μ = Ps q * Pi q μ := by
  rw [Bf, Pi_zero, Sg_zero]; ring

lemma C_two_hq : (2 : SF q) * PowerSeries.C (hq q) = 1 := by
  rw [← C_two, ← map_mul, two_mul_hq, map_one]

lemma Bf_succ [Fact q.Prime] (ν μ : ℕ) : Bf q (ν + 1) (μ + 1)
    = Ps q * Pi q (μ + 1) + 4 * PowerSeries.expand 2 two_ne_zero (Bf q ν μ) := by
  rw [Bf, Bf, Pi_succ, Pi_succ, Sg_succ]
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_C]
  linear_combination (-2 * Ps q * PowerSeries.expand 2 two_ne_zero (Pi q ν)) * C_two_hq (q := q)

end more

end OMA.ZC

-- Part C3
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section sols

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- One term of the first order solution at level `j`. -/
noncomputable def Yt (q : ℕ) (b : ℕ → ZMod q) (j E : ℕ) : SF q :=
  if j ≤ E then PowerSeries.C (b E * hq q ^ (E - j)) * Oe q (E - j) else 0

noncomputable def Ysol (q : ℕ) (L : ℕ) (b : ℕ → ZMod q) (j : ℕ) : SF q :=
  ∑ E ∈ Finset.range (L + 1), Yt q b j E

/-- One pair term of the second order solution at level `j` (coefficient functions `b`, `b'`). -/
noncomputable def Zq (q : ℕ) (b b' : ℕ → ZMod q) (j E E' : ℕ) : SF q :=
  if j ≤ E ∧ j ≤ E' then
    PowerSeries.C (b E * b' E' * hq q ^ (E + E' - 2 * j + 1)) * Oe q (E - j) * Oe q (E' - j)
      * Pi q (min E E' - j)
  else 0

noncomputable def ZZ (q : ℕ) (L : ℕ) (b b' : ℕ → ZMod q) (j : ℕ) : SF q :=
  ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), Zq q b b' j E E'

noncomputable def Zsol (q : ℕ) (L : ℕ) (b c : ℕ → ZMod q) (j : ℕ) : SF q :=
  Ysol q L c j + ZZ q L b b j

/-- One triple term of the third order solution at level `j`. -/
noncomputable def Cq (q : ℕ) (b : ℕ → ZMod q) (j E E' E'' : ℕ) : SF q :=
  if j ≤ E ∧ j ≤ E' ∧ j ≤ E'' then
    PowerSeries.C (b E * b E' * b E'' * hq q ^ (E + E' + E'' - 3 * j + 1))
      * Oe q (E - j) * Oe q (E' - j) * Oe q (E'' - j) * Bf q (min (min E E') E'' - j) (min E E' - j)
  else 0

noncomputable def CC (q : ℕ) (L : ℕ) (b : ℕ → ZMod q) (j : ℕ) : SF q :=
  ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
    Cq q b j E E' E''

noncomputable def Wsol (q : ℕ) (L : ℕ) (b c d : ℕ → ZMod q) (j : ℕ) : SF q :=
  Ysol q L d j + 2 * ZZ q L b c j + CC q L b j

lemma expand_C' (r : ZMod q) : (PowerSeries.expand 2 two_ne_zero) (PowerSeries.C r : SF q)
    = PowerSeries.C r := PowerSeries.expand_C 2 two_ne_zero r

lemma Yt_step (b : ℕ → ZMod q) (j E : ℕ) :
    2 * Yt q b j E - (PowerSeries.expand 2 two_ne_zero) (Yt q b (j + 1) E)
      = if E = j then PowerSeries.C (2 * b j) * Os q else 0 := by
  unfold Yt
  rcases lt_trichotomy E j with hlt | heq | hgt
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero]; ring
  · rw [heq, if_pos le_rfl, if_neg (show ¬ (j + 1 ≤ j) by omega), if_pos rfl, map_zero,
      Nat.sub_self, pow_zero, mul_one, Oe_zero, map_mul, C_two]; ring
  · obtain ⟨d, rfl⟩ : ∃ d, E = j + 1 + d := ⟨E - (j + 1), by omega⟩
    rw [if_pos (show j ≤ j + 1 + d by omega), if_pos (show j + 1 ≤ j + 1 + d by omega),
      if_neg (show ¬ (j + 1 + d = j) by omega),
      show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    simp only [map_mul, map_pow, expand_C', Oe_succ]
    linear_combination (PowerSeries.C (b (j + 1 + d)) * PowerSeries.C (hq q) ^ d * Oe q (d + 1))
      * C_two_hq (q := q)

lemma Ysol_step (L : ℕ) (b : ℕ → ZMod q) (hb : ∀ j, L < j → b j = 0) (j : ℕ) :
    2 * Ysol q L b j - (PowerSeries.expand 2 two_ne_zero) (Ysol q L b (j + 1))
      = PowerSeries.C (2 * b j) * Os q := by
  unfold Ysol
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Yt_step]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hb j (by simp at h; omega), mul_zero, map_zero, zero_mul]

lemma Zq_step (b b' : ℕ → ZMod q) (j E E' : ℕ) :
    2 * Zq q b b' j E E' - (PowerSeries.expand 2 two_ne_zero) (Zq q b b' (j + 1) E E')
      = Ps q * (Yt q b j E * Yt q b' j E') := by
  unfold Zq Yt
  by_cases hc : j ≤ E ∧ j ≤ E'
  · rw [if_pos hc, if_pos hc.1, if_pos hc.2]
    by_cases hc1 : j + 1 ≤ E ∧ j + 1 ≤ E'
    · rw [if_pos hc1]
      obtain ⟨d, rfl⟩ : ∃ d, E = j + 1 + d := ⟨E - (j + 1), by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', E' = j + 1 + d' := ⟨E' - (j + 1), by omega⟩
      rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d' - j = d' + 1 by omega,
        show j + 1 + d - (j + 1) = d by omega, show j + 1 + d' - (j + 1) = d' by omega,
        show j + 1 + d + (j + 1 + d') - 2 * j + 1 = d + d' + 3 by omega,
        show j + 1 + d + (j + 1 + d') - 2 * (j + 1) + 1 = d + d' + 1 by omega,
        show min (j + 1 + d) (j + 1 + d') - j = min d d' + 1 by omega,
        show min (j + 1 + d) (j + 1 + d') - (j + 1) = min d d' by omega,
        Pi_succ]
      simp only [map_mul, map_add, map_pow, expand_C', Oe_succ]
      linear_combination (PowerSeries.C (b (j + 1 + d)) * PowerSeries.C (b' (j + 1 + d'))
        * PowerSeries.C (hq q) ^ (d + d' + 1) * Oe q (d + 1) * Oe q (d' + 1)
        * ((2 * PowerSeries.C (hq q) + 1) * PowerSeries.expand 2 two_ne_zero (Pi q (min d d'))
          + PowerSeries.C (hq q) * Ps q)) * C_two_hq (q := q)
    · rw [if_neg hc1, map_zero, sub_zero]
      have hm : min E E' - j = 0 := by omega
      rw [hm, Pi_zero, show E + E' - 2 * j + 1 = (E - j) + (E' - j) + 1 by omega]
      simp only [map_mul, map_pow, pow_add, pow_one]
      linear_combination (PowerSeries.C (b E) * PowerSeries.C (b' E')
        * PowerSeries.C (hq q) ^ (E - j) * PowerSeries.C (hq q) ^ (E' - j)
        * Oe q (E - j) * Oe q (E' - j) * Ps q) * C_two_hq (q := q)
  · have hc1 : ¬ (j + 1 ≤ E ∧ j + 1 ≤ E') := by omega
    rw [if_neg hc, if_neg hc1, map_zero]
    rcases not_and_or.mp hc with h | h <;> simp [h]

lemma ZZ_step (L : ℕ) (b b' : ℕ → ZMod q) (j : ℕ) :
    2 * ZZ q L b b' j - (PowerSeries.expand 2 two_ne_zero) (ZZ q L b b' (j + 1))
      = Ps q * (Ysol q L b j * Ysol q L b' j) := by
  rw [ZZ, ZZ, Ysol, Ysol, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, map_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E' _
  exact Zq_step b b' j E E'

lemma Cq_step [Fact q.Prime] (b : ℕ → ZMod q) (j E E' E'' : ℕ) :
    2 * Cq q b j E E' E'' - (PowerSeries.expand 2 two_ne_zero) (Cq q b (j + 1) E E' E'')
      = 2 * Ps q * (Yt q b j E'' * Zq q b b j E E') := by
  unfold Cq Zq Yt
  by_cases hc : j ≤ E ∧ j ≤ E' ∧ j ≤ E''
  · rw [if_pos hc, if_pos (show j ≤ E ∧ j ≤ E' from ⟨hc.1, hc.2.1⟩), if_pos hc.2.2]
    by_cases hc1 : j + 1 ≤ E ∧ j + 1 ≤ E' ∧ j + 1 ≤ E''
    · rw [if_pos hc1]
      obtain ⟨d, rfl⟩ : ∃ d, E = j + 1 + d := ⟨E - (j + 1), by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', E' = j + 1 + d' := ⟨E' - (j + 1), by omega⟩
      obtain ⟨d'', rfl⟩ : ∃ d'', E'' = j + 1 + d'' := ⟨E'' - (j + 1), by omega⟩
      rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d' - j = d' + 1 by omega,
        show j + 1 + d'' - j = d'' + 1 by omega,
        show j + 1 + d - (j + 1) = d by omega, show j + 1 + d' - (j + 1) = d' by omega,
        show j + 1 + d'' - (j + 1) = d'' by omega,
        show j + 1 + d + (j + 1 + d') + (j + 1 + d'') - 3 * j + 1 = d + d' + d'' + 4 by omega,
        show j + 1 + d + (j + 1 + d') + (j + 1 + d'') - 3 * (j + 1) + 1 = d + d' + d'' + 1 by omega,
        show j + 1 + d + (j + 1 + d') - 2 * j + 1 = d + d' + 3 by omega,
        show min (min (j + 1 + d) (j + 1 + d')) (j + 1 + d'') - j
          = min (min d d') d'' + 1 by omega,
        show min (min (j + 1 + d) (j + 1 + d')) (j + 1 + d'') - (j + 1)
          = min (min d d') d'' by omega,
        show min (j + 1 + d) (j + 1 + d') - j = min d d' + 1 by omega,
        show min (j + 1 + d) (j + 1 + d') - (j + 1) = min d d' by omega,
        Bf_succ]
      simp only [map_mul, map_add, map_pow, expand_C', Oe_succ]
      linear_combination (PowerSeries.C (b (j + 1 + d)) * PowerSeries.C (b (j + 1 + d'))
        * PowerSeries.C (b (j + 1 + d'')) * PowerSeries.C (hq q) ^ (d + d' + d'' + 1)
        * Oe q (d + 1) * Oe q (d' + 1) * Oe q (d'' + 1)
        * PowerSeries.expand 2 two_ne_zero (Bf q (min (min d d') d'') (min d d'))
        * (4 * PowerSeries.C (hq q) ^ 2 + 2 * PowerSeries.C (hq q) + 1)) * C_two_hq (q := q)
    · rw [if_neg hc1, map_zero, sub_zero]
      have hm : min (min E E') E'' - j = 0 := by omega
      rw [hm, Bf_zero, show E + E' + E'' - 3 * j + 1 = (E - j) + (E' - j) + (E'' - j) + 1 by omega,
        show E + E' - 2 * j + 1 = (E - j) + (E' - j) + 1 by omega]
      simp only [map_mul, map_pow, pow_add, pow_one]
      ring
  · have hc1 : ¬ (j + 1 ≤ E ∧ j + 1 ≤ E' ∧ j + 1 ≤ E'') := by omega
    rw [if_neg hc, if_neg hc1, map_zero]
    by_cases h1 : j ≤ E ∧ j ≤ E'
    · have h2 : ¬ j ≤ E'' := by omega
      simp [h2]
    · simp [h1]

lemma CC_step [Fact q.Prime] (L : ℕ) (b : ℕ → ZMod q) (j : ℕ) :
    2 * CC q L b j - (PowerSeries.expand 2 two_ne_zero) (CC q L b (j + 1))
      = 2 * Ps q * (Ysol q L b j * ZZ q L b b j) := by
  have hR : Ysol q L b j * ZZ q L b b j = ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1),
      ∑ E'' ∈ Finset.range (L + 1), Yt q b j E'' * Zq q b b j E E' := by
    rw [ZZ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E' _
    rw [Ysol, Finset.sum_mul]
  rw [hR, CC, CC]
  simp only [Finset.mul_sum, map_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E' _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E'' _
  exact Cq_step b j E E' E''

lemma Zsol_step (L : ℕ) (b c : ℕ → ZMod q) (hc : ∀ j, L < j → c j = 0) (j : ℕ) :
    2 * Zsol q L b c j - (PowerSeries.expand 2 two_ne_zero) (Zsol q L b c (j + 1))
      = PowerSeries.C (2 * c j) * Os q + Ps q * (Ysol q L b j * Ysol q L b j) := by
  have hY := Ysol_step L c hc j
  have hZ := ZZ_step L b b j
  unfold Zsol
  rw [map_add]
  linear_combination hY + hZ

lemma Wsol_step [Fact q.Prime] (L : ℕ) (b c d : ℕ → ZMod q) (hd : ∀ j, L < j → d j = 0) (j : ℕ) :
    2 * Wsol q L b c d j - (PowerSeries.expand 2 two_ne_zero) (Wsol q L b c d (j + 1))
      = PowerSeries.C (2 * d j) * Os q + 2 * Ps q * (Ysol q L b j * Zsol q L b c j) := by
  have hY := Ysol_step L d hd j
  have hZ := ZZ_step L b c j
  have hC := CC_step L b j
  unfold Wsol Zsol
  simp only [map_add, map_mul, map_ofNat] at hY ⊢
  linear_combination hY + 2 * hZ + hC

lemma one_sub_X_mul_Ps_sq : (1 - (PowerSeries.X : SF q) ^ 2) * Ps q
    = (1 - (PowerSeries.X : SF q)) * (1 - (PowerSeries.X : SF q)) := by
  rw [show (1 - (PowerSeries.X : SF q) ^ 2) = (1 - PowerSeries.X) * (1 + PowerSeries.X) by ring,
    mul_assoc, one_add_X_mul_Ps]

lemma expand_one_sub_X (F : SF q) : (PowerSeries.expand 2 two_ne_zero) ((1 - PowerSeries.X) * F)
    = (1 - (PowerSeries.X : SF q) ^ 2) * (PowerSeries.expand 2 two_ne_zero) F := by
  rw [map_mul, map_sub, map_one, PowerSeries.expand_X]

lemma constantCoeff_Yt (b : ℕ → ZMod q) (j E : ℕ) : PowerSeries.constantCoeff (Yt q b j E) = 0 := by
  unfold Yt; split_ifs <;> simp [constantCoeff_Oe]

lemma constantCoeff_Zq (b b' : ℕ → ZMod q) (j E E' : ℕ) :
    PowerSeries.constantCoeff (Zq q b b' j E E') = 0 := by
  unfold Zq; split_ifs <;> simp [constantCoeff_Oe]

lemma constantCoeff_Cq (b : ℕ → ZMod q) (j E E' E'' : ℕ) :
    PowerSeries.constantCoeff (Cq q b j E E' E'') = 0 := by
  unfold Cq; split_ifs <;> simp [constantCoeff_Oe]

/-- First order: the coefficient series is `(1 - X) Y`. -/
lemma Gs_one_sol (a : ℕ → Polynomial (ZMod q)) (L : ℕ) (b : ℕ → ZMod q)
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (hb : ∀ j, L < j → b j = 0) (j : ℕ) :
    Gs q a j 1 = (1 - PowerSeries.X) * Ysol q L b j := by
  refine Lop_unique (fun j => Gs q a j 1) (fun j => (1 - PowerSeries.X) * Ysol q L b j) ?_ ?_ ?_ j
  · intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
  · intro j
    rw [map_mul, Ysol, map_sum]; simp [constantCoeff_Yt]
  · intro j
    rw [Gs_one_eq a ha0 j, ha1, Lop, expand_one_sub_X]
    have h := Ysol_step L b hb j
    have hO := one_sub_X_sq_mul_Os (q := q)
    rw [C_two]
    linear_combination (-(1 - (PowerSeries.X : SF q) ^ 2)) * h - PowerSeries.C (2 * b j) * hO

/-- Second order: the coefficient series is `(1 - X) Z`. -/
lemma Gs_two_sol (a : ℕ → Polynomial (ZMod q)) (L : ℕ) (b c : ℕ → ZMod q)
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (ha2 : ∀ j, (a j).coeff 2 = c j)
    (hb : ∀ j, L < j → b j = 0) (hc : ∀ j, L < j → c j = 0) (j : ℕ) :
    Gs q a j 2 = (1 - PowerSeries.X) * Zsol q L b c j := by
  refine Lop_unique (fun j => Gs q a j 2) (fun j => (1 - PowerSeries.X) * Zsol q L b c j) ?_ ?_ ?_ j
  · intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
  · intro j
    rw [map_mul, Zsol, ZZ, Ysol, map_add, map_sum, map_sum]
    simp [constantCoeff_Yt, constantCoeff_Zq]
  · intro j
    rw [Gs_two_eq a ha0 j, ha2, Gs_one_sol a L b ha0 ha1 hb j, Lop, expand_one_sub_X]
    have h := Zsol_step L b c hc j
    have hO := one_sub_X_sq_mul_Os (q := q)
    have hP := one_sub_X_mul_Ps_sq (q := q)
    rw [C_two]
    linear_combination (-(1 - (PowerSeries.X : SF q) ^ 2)) * h - PowerSeries.C (2 * c j) * hO
      - (Ysol q L b j * Ysol q L b j) * hP

/-- Third order: the coefficient series is `(1 - X) W`. -/
lemma Gs_three_sol [Fact q.Prime] (a : ℕ → Polynomial (ZMod q)) (L : ℕ) (b c d : ℕ → ZMod q)
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (ha2 : ∀ j, (a j).coeff 2 = c j) (ha3 : ∀ j, (a j).coeff 3 = d j)
    (hb : ∀ j, L < j → b j = 0) (hc : ∀ j, L < j → c j = 0) (hd : ∀ j, L < j → d j = 0)
    (j : ℕ) :
    Gs q a j 3 = (1 - PowerSeries.X) * Wsol q L b c d j := by
  refine Lop_unique (fun j => Gs q a j 3) (fun j => (1 - PowerSeries.X) * Wsol q L b c d j)
    ?_ ?_ ?_ j
  · intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
  · intro j
    rw [map_mul, Wsol, ZZ, CC, Ysol, map_add, map_add, map_mul, map_sum, map_sum, map_sum]
    simp [constantCoeff_Yt, constantCoeff_Zq, constantCoeff_Cq]
  · intro j
    rw [Gs_three_eq a ha0 j, ha3, Gs_one_sol a L b ha0 ha1 hb j,
      Gs_two_sol a L b c ha0 ha1 ha2 hb hc j, Lop, expand_one_sub_X]
    have h := Wsol_step L b c d hd j
    have hO := one_sub_X_sq_mul_Os (q := q)
    have hP := one_sub_X_mul_Ps_sq (q := q)
    rw [C_two]
    linear_combination (-(1 - (PowerSeries.X : SF q) ^ 2)) * h - PowerSeries.C (2 * d j) * hO
      - (2 * Ysol q L b j * Zsol q L b c j) * hP

end sols

end OMA.ZC

-- Part C4
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section extraction

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- `eps m F` is the coefficient of `w^(m+1)` in `(1 - w) F`. -/
noncomputable def eps (m : ℕ) (F : SF q) : ZMod q := PowerSeries.coeff (m + 1) ((1 - PowerSeries.X) * F)

lemma eps_eq (m : ℕ) (F : SF q) :
    eps m F = PowerSeries.coeff (m + 1) F - PowerSeries.coeff m F := by
  rw [eps, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

lemma eps_add (m : ℕ) (F G : SF q) : eps m (F + G) = eps m F + eps m G := by
  simp only [eps, mul_add, map_add]

lemma eps_sub (m : ℕ) (F G : SF q) : eps m (F - G) = eps m F - eps m G := by
  simp only [eps, mul_sub, map_sub]

lemma eps_C_mul (m : ℕ) (r : (ZMod q)) (F : SF q) : eps m (PowerSeries.C r * F) = r * eps m F := by
  rw [eps, eps, mul_left_comm, PowerSeries.coeff_C_mul]

lemma eps_sum (m : ℕ) (s : Finset ℕ) (F : ℕ → SF q) :
    eps m (∑ i ∈ s, F i) = ∑ i ∈ s, eps m (F i) := by
  simp only [eps, Finset.mul_sum, map_sum]

lemma eps_mul_Rs (m : ℕ) (F : SF q) : eps m (F * (Rs q)) = PowerSeries.coeff m F := by
  rw [eps, mul_comm F (Rs q), ← mul_assoc, one_sub_X_mul_Rs, PowerSeries.coeff_succ_X_mul]

/-- Valuation predicate: `N` has 2-adic valuation exactly `E`. -/
def Val (E N : ℕ) : Prop := 2 ^ E ∣ N ∧ ¬ 2 ^ (E + 1) ∣ N

/-- `F` is supported on indices of 2-adic valuation exactly `E`. -/
def Supp (E : ℕ) (F : SF q) : Prop := ∀ N, PowerSeries.coeff N F ≠ 0 → Val E N

/-- `G` is supported on multiples of `2^k`. -/
def Mult (k : ℕ) (G : SF q) : Prop := ∀ N, PowerSeries.coeff N G ≠ 0 → 2 ^ k ∣ N

lemma Supp_Oe (E : ℕ) : Supp E (Oe q E) := by
  intro N hN
  rw [coeff_Oe] at hN
  by_contra h
  exact hN (if_neg h)

lemma Mult_Oe (E k : ℕ) (hk : k ≤ E) : Mult k (Oe q E) := by
  intro N hN
  rw [coeff_Oe] at hN
  by_cases h : 2 ^ E ∣ N ∧ ¬ 2 ^ (E + 1) ∣ N
  · exact (pow_dvd_pow 2 hk).trans h.1
  · exact absurd (if_neg h) hN

lemma Mult_ExR (k : ℕ) : Mult k (ExR q k) := by
  intro N hN
  rw [ExR, PowerSeries.coeff_expand] at hN
  by_contra h
  exact hN (if_neg h)

lemma Supp_mul (E : ℕ) (F G : SF q) (hF : Supp E F) (hG : Mult (E + 1) G) :
    Supp E (F * G) := by
  intro N hN
  rw [PowerSeries.coeff_mul] at hN
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 : PowerSeries.coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 : PowerSeries.coeff p.2 G ≠ 0 := right_ne_zero_of_mul hne
  have hv := hF _ h1
  have hm := hG _ h2
  have hsum : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum]
  refine ⟨dvd_add hv.1 ((pow_dvd_pow 2 (Nat.le_succ E)).trans hm), fun h => hv.2 ?_⟩
  rw [Nat.add_comm p.1 p.2] at h
  exact (Nat.dvd_add_right hm).mp h

lemma Supp_C_mul (E : ℕ) (r : (ZMod q)) (F : SF q) (hF : Supp E F) : Supp E (PowerSeries.C r * F) := by
  intro N hN
  rw [PowerSeries.coeff_C_mul] at hN
  exact hF N (right_ne_zero_of_mul hN)

/-- Admissible index: valuation divisible by 3 (for `N ≥ 1`). -/
def Adm (q : ℕ) (N : ℕ) : Prop := ∀ E, (2 : ZMod q) ^ E ≠ 1 → ¬ Val E N

lemma eps_Supp_zero (m E : ℕ) (hE : (2 : ZMod q) ^ E ≠ 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (F : SF q) (hF : Supp E F) : eps m F = 0 := by
  rw [eps_eq]
  have a1 : PowerSeries.coeff (m + 1) F = 0 := by
    by_contra h; exact hm1 E hE (hF _ h)
  have a2 : PowerSeries.coeff m F = 0 := by
    by_contra h; exact hm E hE (hF _ h)
  rw [a1, a2, sub_zero]

lemma coeff_Supp_zero (m E : ℕ) (hE : (2 : ZMod q) ^ E ≠ 1) (hm : Adm q m)
    (F : SF q) (hF : Supp E F) : PowerSeries.coeff m F = 0 := by
  by_contra h; exact hm E hE (hF _ h)

/-- Off-diagonal pairs vanish. -/
lemma eps_cross (m E E' : ℕ) (hlt : E < E') (hE : (2 : ZMod q) ^ E ≠ 1) (hm1 : Adm q (m + 1)) (hm : Adm q m) :
    eps m (Oe q E * Oe q E' * Pi q E) = 0 := by
  have hS : Supp E (Oe q E * Oe q E') := Supp_mul E _ _ (Supp_Oe E) (Mult_Oe E' (E + 1) (by omega))
  have hS2 : Supp E (Oe q E * Oe q E' * ExR q (E + 1)) := Supp_mul E _ _ hS (Mult_ExR (E + 1))
  have hPi : Oe q E * Oe q E' * Pi q E
      = PowerSeries.C ((2 : (ZMod q)) ^ (E + 1) - 1) * (Oe q E * Oe q E') - PowerSeries.C 2 * ((Oe q E * Oe q E') * (Rs q))
        + PowerSeries.C ((2 : (ZMod q)) ^ (E + 2)) * (Oe q E * Oe q E' * ExR q (E + 1)) := by
    rw [Pi]; simp only [map_sub, map_pow, map_ofNat, map_one]; ring
  rw [hPi, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs,
    eps_Supp_zero m E hE hm1 hm _ hS, eps_Supp_zero m E hE hm1 hm _ hS2,
    coeff_Supp_zero m E hE hm _ hS]
  ring

lemma coeff_expand_Q2 (E N : ℕ) :
    PowerSeries.coeff N (PowerSeries.expand (2 ^ E) (pow2_ne E) (Q2 q))
      = if 2 ^ (E + 1) ∣ N then ((N / 2 ^ (E + 1) : ℕ) : (ZMod q)) else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases h : 2 ^ E ∣ N
  · obtain ⟨q, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (E + 1) ∣ 2 ^ E * q ↔ 2 ∣ q := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    rcases Nat.even_or_odd' q with ⟨x, rfl | rfl⟩
    · rw [if_pos (hiff.mpr (dvd_mul_right 2 x)), (Q2_coeff x).1,
        show 2 ^ E * (2 * x) = 2 ^ (E + 1) * x by ring, Nat.mul_div_cancel_left _ (by positivity)]
    · rw [(Q2_coeff x).2, if_neg (fun h => by have := hiff.mp h; omega)]
  · rw [if_neg h, if_neg (fun h' => h ((pow_dvd_pow 2 (Nat.le_succ E)).trans h'))]

lemma coeff_expand_T2 (E N : ℕ) :
    PowerSeries.coeff N (PowerSeries.expand (2 ^ E) (pow2_ne E) (T2 q))
      = if 2 ^ (E + 1) ∣ N then ((N / 2 ^ (E + 1) : ℕ) : (ZMod q)) * (((N / 2 ^ (E + 1) : ℕ) : (ZMod q)) - 1) * hq q
        else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases h : 2 ^ E ∣ N
  · obtain ⟨q, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (E + 1) ∣ 2 ^ E * q ↔ 2 ∣ q := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    rcases Nat.even_or_odd' q with ⟨x, rfl | rfl⟩
    · rw [if_pos (hiff.mpr (dvd_mul_right 2 x)), (T2_coeff x).1,
        show 2 ^ E * (2 * x) = 2 ^ (E + 1) * x by ring, Nat.mul_div_cancel_left _ (by positivity)]
    · rw [(T2_coeff x).2, if_neg (fun h => by have := hiff.mp h; omega)]
  · rw [if_neg h, if_neg (fun h' => h ((pow_dvd_pow 2 (Nat.le_succ E)).trans h'))]

lemma Pi_diag (E : ℕ) : Oe q E * Oe q E * Pi q E
    = PowerSeries.C ((2 : (ZMod q)) ^ (E + 1) - 1) * PowerSeries.expand (2 ^ E) (pow2_ne E) (Q2 q)
      - PowerSeries.C 2 * (PowerSeries.expand (2 ^ E) (pow2_ne E) (Q2 q) * (Rs q))
      + PowerSeries.C ((2 : (ZMod q)) ^ (E + 2)) * PowerSeries.expand (2 ^ E) (pow2_ne E) (T2 q) := by
  rw [← Oe_sq, ← ExR_Oe_sq, Pi]; simp only [map_sub, map_pow, map_ofNat, map_one]; ring

/-- Diagonal term, index `n = 2^(E+1) x + 1` (so `m = n - 1 = 2^(E+1) x`). -/
lemma eps_diag_odd (E x : ℕ) (hx : 1 ≤ x) :
    eps (2 ^ (E + 1) * x) (Oe q E * Oe q E * Pi q E)
      = -((x : (ZMod q)) * ((2 : (ZMod q)) ^ (E + 1) * x + 1)) := by
  have hnd : ¬ 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ (E + 1) * x + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h
    have h3 : 2 ∣ 2 ^ (E + 1) * x := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans (dvd_mul_right _ _)
    omega
  have hd : 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x := dvd_mul_right _ _
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2]
  simp only [if_pos hd, if_neg hnd, Nat.mul_div_cancel_left x (Nat.pos_of_ne_zero (pow2_ne (E + 1)))]
  linear_combination (-(2 : (ZMod q)) ^ (E + 1) * (x : (ZMod q)) * ((x : (ZMod q)) - 1)) * two_mul_hq q

/-- Diagonal term vanishes if neither `n` nor `n - 1` is a multiple of `2^(E+1)`. -/
lemma eps_diag_zero (E m : ℕ) (h1 : ¬ 2 ^ (E + 1) ∣ m + 1) (h0 : ¬ 2 ^ (E + 1) ∣ m) :
    eps m (Oe q E * Oe q E * Pi q E) = 0 := by
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2,
    if_neg h1, if_neg h0, if_neg h1, if_neg h0]
  ring



/-! Closure properties of `Mult`. -/

lemma Mult_add (k : ℕ) (F G : SF q) (hF : Mult k F) (hG : Mult k G) : Mult k (F + G) := by
  intro N hN
  rw [map_add] at hN
  by_cases h : PowerSeries.coeff N F = 0
  · rw [h, zero_add] at hN; exact hG N hN
  · exact hF N h

lemma Mult_neg (k : ℕ) (F : SF q) (hF : Mult k F) : Mult k (-F) := by
  intro N hN
  rw [map_neg, neg_ne_zero] at hN
  exact hF N hN

lemma Mult_sub (k : ℕ) (F G : SF q) (hF : Mult k F) (hG : Mult k G) : Mult k (F - G) := by
  rw [sub_eq_add_neg]; exact Mult_add k F _ hF (Mult_neg k G hG)

lemma Mult_mul (k : ℕ) (F G : SF q) (hF : Mult k F) (hG : Mult k G) : Mult k (F * G) := by
  intro N hN
  rw [PowerSeries.coeff_mul] at hN
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 := hF _ (left_ne_zero_of_mul hne)
  have h2 := hG _ (right_ne_zero_of_mul hne)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  exact dvd_add h1 h2

lemma Mult_C (k : ℕ) (r : ZMod q) : Mult k (PowerSeries.C r : SF q) := by
  intro N hN
  rw [PowerSeries.coeff_C] at hN
  by_cases h : N = 0
  · rw [h]; exact dvd_zero _
  · exact absurd (if_neg h) hN

lemma Mult_ofNat (k n : ℕ) [n.AtLeastTwo] : Mult k (OfNat.ofNat n : SF q) := by
  rw [← map_ofNat (PowerSeries.C (R := ZMod q)) n]; exact Mult_C k _

lemma Mult_one (k : ℕ) : Mult k (1 : SF q) := by
  rw [← map_one (PowerSeries.C (R := ZMod q))]; exact Mult_C k _

lemma Mult_pow (k : ℕ) (F : SF q) (hF : Mult k F) (n : ℕ) : Mult k (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Mult_one k
  | succ n ih => rw [pow_succ]; exact Mult_mul k _ _ ih hF

lemma Mult_mono (k k' : ℕ) (hk : k ≤ k') (F : SF q) (hF : Mult k' F) : Mult k F :=
  fun N hN => (pow_dvd_pow 2 hk).trans (hF N hN)

lemma Mult_ExR' (k k' : ℕ) (hk : k ≤ k') : Mult k (ExR q k') :=
  Mult_mono k k' hk _ (Mult_ExR k')

/-- `Π_ν Π_μ - ½ Π_ν^2 + ½ Σ_ν = H0 + R(w) H1` with `H0, H1` series in `w^(2^(ν+1))`. -/
lemma Bf_split (ν μ : ℕ) (hνμ : ν ≤ μ) : ∃ H0 H1 : SF q, Mult (ν + 1) H0 ∧ Mult (ν + 1) H1 ∧
    Bf q ν μ = H0 + Rs q * H1 := by
  set A : SF q := (2 : SF q) ^ (ν + 1) - 1 + 2 ^ (ν + 2) * ExR q (ν + 1) with hA
  set A' : SF q := (2 : SF q) ^ (μ + 1) - 1 + 2 ^ (μ + 2) * ExR q (μ + 1) with hA'
  have mA : Mult (ν + 1) A := Mult_add _ _ _ (Mult_sub _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _)
    (Mult_one _)) (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _) (Mult_ExR _))
  have mA' : Mult (ν + 1) A' := Mult_add _ _ _ (Mult_sub _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _)
    (Mult_one _)) (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _) (Mult_ExR' _ _ (by omega)))
  refine ⟨A * A' - PowerSeries.C (hq q) * A ^ 2 + PowerSeries.C (hq q) * (PowerSeries.C (sgv q ν)
      + (4 : SF q) ^ (ν + 2) * (ExR q (ν + 1) + ExR q (ν + 1) ^ 2)), -2 * (A' + 1), ?_, ?_, ?_⟩
  · refine Mult_add _ _ _ (Mult_sub _ _ _ (Mult_mul _ _ _ mA mA') (Mult_mul _ _ _ (Mult_C _ _)
      (Mult_pow _ _ mA _))) (Mult_mul _ _ _ (Mult_C _ _) (Mult_add _ _ _ (Mult_C _ _)
      (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 4) _) (Mult_add _ _ _ (Mult_ExR _)
      (Mult_pow _ _ (Mult_ExR _) _)))))
  · exact Mult_mul _ _ _ (Mult_neg _ _ (Mult_ofNat _ 2)) (Mult_add _ _ _ mA' (Mult_one _))
  · rw [Bf, Pi, Pi, Sg, Ts]
    linear_combination (2 * Rs q * A - 4 * Rs q ^ 2 - 2 * Rs q) * C_two_hq (q := q)

lemma eps_supp_Bf (m ν μ : ℕ) (hνμ : ν ≤ μ) (hν : (2 : ZMod q) ^ ν ≠ 1) (hm1 : Adm q (m + 1))
    (hm : Adm q m) (g : SF q) (hg : Supp ν g) : eps m (g * Bf q ν μ) = 0 := by
  obtain ⟨H0, H1, h0, h1, hB⟩ := Bf_split (q := q) ν μ hνμ
  rw [hB, show g * (H0 + Rs q * H1) = g * H0 + (g * H1) * Rs q by ring, eps_add, eps_mul_Rs,
    eps_Supp_zero m ν hν hm1 hm _ (Supp_mul ν _ _ hg h0),
    coeff_Supp_zero m ν hν hm _ (Supp_mul ν _ _ hg h1), add_zero]

lemma eps_mult_Bf (m ν μ : ℕ) (hνμ : ν ≤ μ) (h1 : ¬ 2 ^ (ν + 1) ∣ m + 1) (h0 : ¬ 2 ^ (ν + 1) ∣ m)
    (g : SF q) (hg : Mult (ν + 1) g) : eps m (g * Bf q ν μ) = 0 := by
  obtain ⟨H0, H1, m0, m1, hB⟩ := Bf_split (q := q) ν μ hνμ
  have z : ∀ F : SF q, Mult (ν + 1) F → ∀ N, ¬ 2 ^ (ν + 1) ∣ N → PowerSeries.coeff N F = 0 :=
    fun F hF N hN => by by_contra h; exact hN (hF N h)
  rw [hB, show g * (H0 + Rs q * H1) = g * H0 + (g * H1) * Rs q by ring, eps_add, eps_mul_Rs, eps_eq,
    z _ (Mult_mul _ _ _ hg m0) _ h1, z _ (Mult_mul _ _ _ hg m0) _ h0,
    z _ (Mult_mul _ _ _ hg m1) _ h0]
  ring

/-! Supports of products of three `O_e`. -/

lemma Val_add_Val (E a b : ℕ) (ha : Val E a) (hb : Val E b) : 2 ^ (E + 1) ∣ a + b := by
  obtain ⟨⟨a', rfl⟩, ha2⟩ := ha
  obtain ⟨⟨b', rfl⟩, hb2⟩ := hb
  have hpos : 0 < 2 ^ E := by positivity
  have ha' : ¬ 2 ∣ a' := fun h => ha2 (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h)
  have hb' : ¬ 2 ∣ b' := fun h => hb2 (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h)
  rw [← mul_add, pow_succ]
  exact Nat.mul_dvd_mul_left _ (by omega)

lemma Mult_Oe_sq (E : ℕ) : Mult (E + 1) (Oe q E * Oe q E) := by
  intro N hN
  rw [PowerSeries.coeff_mul] at hN
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 := Supp_Oe E _ (left_ne_zero_of_mul hne)
  have h2 := Supp_Oe E _ (right_ne_zero_of_mul hne)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  exact Val_add_Val E _ _ h1 h2

lemma Supp3 (E1 E2 E3 : ℕ) (h2 : E1 < E2) (h3 : E1 < E3) :
    Supp E1 (Oe q E1 * Oe q E2 * Oe q E3) :=
  Supp_mul E1 _ _ (Supp_mul E1 _ _ (Supp_Oe E1) (Mult_Oe E2 (E1 + 1) (by omega)))
    (Mult_Oe E3 (E1 + 1) (by omega))

lemma Supp3_eq (E : ℕ) : Supp E (Oe q E * Oe q E * Oe q E) := by
  rw [mul_comm]
  exact Supp_mul E _ _ (Supp_Oe E) (Mult_Oe_sq E)

/-- The triple term at level `0`. -/
noncomputable def tau (q : ℕ) (m E1 E2 E3 : ℕ) : ZMod q :=
  eps m (Oe q E1 * Oe q E2 * Oe q E3 * Bf q (min (min E1 E2) E3) (min E1 E2))

/-- The surviving triple coefficient `{e, e, e'}`. -/
noncomputable def Lam (q : ℕ) (m e e' : ℕ) : ZMod q :=
  eps m (Oe q e * Oe q e * Oe q e' * Bf q e e)

lemma tau_zero (m E1 E2 E3 : ℕ) (hν : (2 : ZMod q) ^ (min (min E1 E2) E3) ≠ 1)
    (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (n1 : ¬ (E1 = E2 ∧ E1 < E3)) (n2 : ¬ (E1 = E3 ∧ E1 < E2)) (n3 : ¬ (E2 = E3 ∧ E2 < E1)) :
    tau q m E1 E2 E3 = 0 := by
  unfold tau
  have hle : min (min E1 E2) E3 ≤ min E1 E2 := min_le_left _ _
  apply eps_supp_Bf m _ _ hle hν hm1 hm
  rcases lt_trichotomy E1 E2 with h12 | h12 | h12 <;>
    rcases lt_trichotomy E1 E3 with h13 | h13 | h13 <;>
    rcases lt_trichotomy E2 E3 with h23 | h23 | h23
  all_goals first
    | omega
    | (rw [show min (min E1 E2) E3 = E1 by omega]; exact Supp3 E1 E2 E3 h12 h13)
    | (rw [show min (min E1 E2) E3 = E2 by omega,
        show Oe q E1 * Oe q E2 * Oe q E3 = Oe q E2 * Oe q E1 * Oe q E3 by ring];
       exact Supp3 E2 E1 E3 (by omega) (by omega))
    | (rw [show min (min E1 E2) E3 = E3 by omega,
        show Oe q E1 * Oe q E2 * Oe q E3 = Oe q E3 * Oe q E1 * Oe q E2 by ring];
       exact Supp3 E3 E1 E2 (by omega) (by omega))
    | (obtain rfl : E1 = E2 := by omega
       obtain rfl : E1 = E3 := by omega
       rw [min_self, min_self]; exact Supp3_eq E1)
    | (exfalso; omega)

lemma tau_s1 (m e e' : ℕ) (h : e < e') : tau q m e e e' = Lam q m e e' := by
  unfold tau Lam; rw [min_self, min_eq_left h.le]

lemma tau_s2 (m e e' : ℕ) (h : e < e') : tau q m e e' e = Lam q m e e' := by
  unfold tau Lam
  rw [min_eq_left h.le, min_self, show Oe q e * Oe q e' * Oe q e = Oe q e * Oe q e * Oe q e' by ring]

lemma tau_s3 (m e e' : ℕ) (h : e < e') : tau q m e' e e = Lam q m e e' := by
  unfold tau Lam
  rw [min_eq_right h.le, min_self, show Oe q e' * Oe q e * Oe q e = Oe q e * Oe q e * Oe q e' by ring]

lemma Lam_big (m e e' : ℕ) (h : e < e') (h1 : ¬ 2 ^ (e + 1) ∣ m + 1) (h0 : ¬ 2 ^ (e + 1) ∣ m) :
    Lam q m e e' = 0 := by
  unfold Lam
  exact eps_mult_Bf m e e le_rfl h1 h0 _
    (Mult_mul _ _ _ (Mult_Oe_sq e) (Mult_Oe e' (e + 1) (by omega)))


/-! Lemma 6: the surviving cubic coefficients. -/

/-- `φ(W+1) = (W+1) W (2W+1)`. -/
def phi1 (q : ℕ) (W : ℕ) : ZMod q := ((W : ZMod q) + 1) * W * (2 * W + 1)

/-- The digit sum `Σ_{0 ≤ W ≤ N, v₂(N - W) = e'} φ(W + 1)`. -/
def Psi (q : ℕ) (e' N : ℕ) : ZMod q :=
  ∑ W ∈ Finset.range (N + 1), if 2 ^ e' ∣ N - W ∧ ¬ 2 ^ (e' + 1) ∣ N - W then phi1 q W else 0

lemma sum_range_mul_reindex (M ν : ℕ) (hM : 0 < M) (g : ℕ → ZMod q)
    (hg : ∀ W, ¬ M ∣ W → g W = 0) :
    ∑ W ∈ Finset.range (M * ν + 1), g W = ∑ i ∈ Finset.range (ν + 1), g (M * i) := by
  have him := Finset.sum_image (f := g) (s := Finset.range (ν + 1)) (g := fun i => M * i)
    (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hM h)
  rw [← him]
  symm
  apply Finset.sum_subset
  · intro W hW
    simp only [Finset.mem_image, Finset.mem_range] at hW ⊢
    obtain ⟨i, hi, rfl⟩ := hW
    have := Nat.mul_le_mul_left M (Nat.lt_succ_iff.mp hi)
    omega
  · intro W hW hnot
    apply hg
    rintro ⟨i, rfl⟩
    apply hnot
    simp only [Finset.mem_image, Finset.mem_range] at hW ⊢
    refine ⟨i, ?_, rfl⟩
    by_contra h
    have : M * (ν + 1) ≤ M * i := Nat.mul_le_mul_left M (by omega)
    rw [mul_add, mul_one] at this
    omega

lemma Val_mul_iff (k f x : ℕ) : Val (k + f) (2 ^ k * x) ↔ Val f x := by
  unfold Val
  have hpos : 0 < 2 ^ k := by positivity
  rw [show k + f + 1 = k + (f + 1) by ring, pow_add, pow_add,
    Nat.mul_dvd_mul_iff_left hpos, Nat.mul_dvd_mul_iff_left hpos]

lemma expand_expand_pow (a b : ℕ) (f : SF q) :
    PowerSeries.expand (2 ^ a) (pow2_ne a) (PowerSeries.expand (2 ^ b) (pow2_ne b) f)
      = PowerSeries.expand (2 ^ (a + b)) (pow2_ne (a + b)) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr (by rw [pow_add]) _ _ f

lemma Oe_sq_Ts (e : ℕ) :
    Oe q e * Oe q e = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q) := by
  ext N
  rw [Oe_sq, coeff_expand_Q2, PowerSeries.coeff_expand]
  split_ifs <;> simp [coeff_Ts]

lemma Oe_split (e e' : ℕ) (h : e < e') :
    Oe q e' = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Oe q (e' - e - 1)) := by
  rw [Oe, Oe, expand_expand_pow]
  exact expand_congr (by rw [show e + 1 + (e' - e - 1) = e' by omega]) _ _ _

lemma four_pow_SF (k : ℕ) : (4 : SF q) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma four_pow_F (k : ℕ) : (4 : ZMod q) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

/-- `A(ρ) = (2^(e+1) - 1) + 2^(e+2) ρ` with `ρ = R` before the substitution `w ↦ w^(2^(e+1))`. -/
noncomputable def Ar (q : ℕ) (e : ℕ) : SF q :=
  PowerSeries.C ((2 : ZMod q) ^ (e + 1) - 1) + PowerSeries.C ((2 : ZMod q) ^ (e + 2)) * Rs q

noncomputable def G0 (q : ℕ) (e : ℕ) : SF q :=
  PowerSeries.C (hq q) * (Ar q e ^ 2 + PowerSeries.C (sgv q e)
    + PowerSeries.C (16 * (2 : ZMod q) ^ e * (2 : ZMod q) ^ e) * Ts q)

noncomputable def G1 (q : ℕ) (e : ℕ) : SF q := -2 * (Ar q e + 1)

lemma expand_Rs_pow (k : ℕ) : PowerSeries.expand (2 ^ k) (pow2_ne k) (Rs q) = ExR q k := rfl

lemma Bf_ee [Fact q.Prime] (e : ℕ) : Bf q e e
    = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G0 q e)
      + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G1 q e) := by
  rw [Bf, Pi, Sg, G0, G1, Ar, Ts]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, PowerSeries.expand_C,
    expand_Rs_pow]
  rw [four_pow_SF]
  linear_combination (-((((2 : SF q) ^ (e + 1) - 1 + 2 ^ (e + 2) * ExR q (e + 1)) - 2 * Rs q) ^ 2
    + 2 * Rs q * ((2 : SF q) ^ (e + 1) - 1 + 2 ^ (e + 2) * ExR q (e + 1)) + 2 * Rs q))
    * C_two_hq (q := q)

/-- `Φ = T (G0 - G1)`: the kernel series of Lemma 6. -/
noncomputable def Phi (q : ℕ) (e : ℕ) : SF q := Ts q * (G0 q e - G1 q e)

lemma coeff_expand_mul_self (p : ℕ) (hp : p ≠ 0) (ν : ℕ) (F : SF q) :
    PowerSeries.coeff (p * ν) (PowerSeries.expand p hp F) = PowerSeries.coeff ν F := by
  rw [PowerSeries.coeff_expand, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]

lemma coeff_expand_odd (e N : ℕ) (F : SF q) :
    PowerSeries.coeff (2 ^ (e + 1) * N + 1) (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) F)
      = 0 := by
  rw [PowerSeries.coeff_expand, if_neg]
  intro h
  have h2 : 2 ∣ 2 ^ (e + 1) * N + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero e)).trans h
  have h3 : 2 ∣ 2 ^ (e + 1) * N :=
    (dvd_pow_self 2 (Nat.succ_ne_zero e)).trans (dvd_mul_right _ _)
  omega

lemma Lam_formula [Fact q.Prime] (e e' ν0 : ℕ) (h : e < e') :
    Lam q (2 ^ (e + 1) * ν0) e e' = - PowerSeries.coeff ν0 (Oe q (e' - e - 1) * Phi q e) := by
  unfold Lam
  rw [Oe_sq_Ts, Oe_split e e' h, Bf_ee,
    show PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q)
      * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Oe q (e' - e - 1))
      * (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G0 q e)
        + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G1 q e))
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * Oe q (e' - e - 1) * G0 q e)
        + PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * Oe q (e' - e - 1) * G1 q e)
          * Rs q by simp only [map_mul]; ring,
    eps_add, eps_mul_Rs, eps_eq, coeff_expand_odd, coeff_expand_mul_self, coeff_expand_mul_self,
    Phi]
  rw [show Oe q (e' - e - 1) * (Ts q * (G0 q e - G1 q e))
    = Ts q * Oe q (e' - e - 1) * G0 q e - Ts q * Oe q (e' - e - 1) * G1 q e by ring, map_sub]
  ring

lemma Phi_eq (e : ℕ) : Phi q e
    = PowerSeries.C (hq q * (((2 : ZMod q) ^ (e + 1) - 1) ^ 2 + sgv q e) + 2 * 2 ^ (e + 1)) * Ts q
      + PowerSeries.C (hq q * (2 * ((2 : ZMod q) ^ (e + 1) - 1) * 2 ^ (e + 2)
          + 16 * 2 ^ e * 2 ^ e) + 2 * 2 ^ (e + 2)) * (Ts q * Rs q)
      + PowerSeries.C (hq q * ((2 : ZMod q) ^ (e + 2) * 2 ^ (e + 2) + 16 * 2 ^ e * 2 ^ e))
        * (Ts q * Rs q ^ 2) := by
  rw [Phi, G0, G1, Ar, Ts]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

lemma Phi_coeff (e j : ℕ) :
    6 * (2 : ZMod q) ^ e * PowerSeries.coeff j (Phi q e) = phi1 q (2 ^ (e + 1) * j) := by
  have H2 := three_sgv (q := q) e
  have H3 := coeff_TsR (q := q) j
  have H4 := coeff_TsR2 (q := q) j
  rw [Phi_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_Ts, phi1]
  rw [four_pow_F, pow_succ] at H2
  push_cast
  set c : ZMod q := (2 : ZMod q) ^ e
  rw [show (2 : ZMod q) ^ (e + 1) = 2 * c by rw [pow_succ]; ring,
    show (2 : ZMod q) ^ (e + 2) = 4 * c by rw [pow_succ, pow_succ]; ring] at *
  set jj : ZMod q := (j : ZMod q)
  linear_combination (2 * c * jj * (2 * c * jj - 1) * (4 * c * jj - 1)) * two_mul_hq q
    + (2 * c * jj * hq q) * H2
    + (3 * c * (hq q * (2 * (2 * c - 1) * (4 * c) + 16 * c * c) + 2 * (4 * c))) * H3
    + (c * (hq q * ((4 * c) * (4 * c) + 16 * c * c))) * H4

lemma Lam_eq [Fact q.Prime] (e e' ν0 : ℕ) (h : e < e') :
    6 * (2 : ZMod q) ^ e * Lam q (2 ^ (e + 1) * ν0) e e' = - Psi q e' (2 ^ (e + 1) * ν0) := by
  rw [Lam_formula e e' ν0 h, mul_comm (Oe q _) (Phi q e), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i (Phi q e) * PowerSeries.coeff k (Oe q (e' - e - 1))) ν0,
    Psi, sum_range_mul_reindex (2 ^ (e + 1)) ν0 (by positivity)]
  · rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ ν0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Nat.mul_sub, coeff_Oe, ← mul_assoc, Phi_coeff]
    have hiff := Val_mul_iff (e + 1) (e' - e - 1) (ν0 - j)
    rw [show e + 1 + (e' - e - 1) = e' by omega] at hiff
    unfold Val at hiff
    by_cases hv : 2 ^ (e' - e - 1) ∣ ν0 - j ∧ ¬ 2 ^ (e' - e - 1 + 1) ∣ ν0 - j
    · rw [if_pos hv, if_pos (hiff.mpr hv), mul_one]
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mp h)), mul_zero]
  · intro W hW
    rw [if_neg]
    rintro ⟨h1, h1'⟩
    apply hW
    by_cases hle : W ≤ 2 ^ (e + 1) * ν0
    · have h2 : 2 ^ (e + 1) ∣ 2 ^ (e + 1) * ν0 - W := (pow_dvd_pow 2 (by omega)).trans h1
      have h3 := Nat.dvd_sub (dvd_mul_right (2 ^ (e + 1)) ν0) h2
      rwa [Nat.sub_sub_self hle] at h3
    · exfalso
      rw [Nat.sub_eq_zero_of_le (by omega)] at h1'
      exact h1' (dvd_zero _)

/-! Lemma 7: the digit sums below level `K`. -/

lemma dvd_sub_iff_of_dvd (a N W : ℕ) (hW : W ≤ N) (hN : a ∣ N) : a ∣ N - W ↔ a ∣ W := by
  constructor
  · intro h
    have := Nat.dvd_sub hN h
    rwa [Nat.sub_sub_self hW] at this
  · intro h; exact Nat.dvd_sub hN h

lemma Psi_low (e' J : ℕ) :
    4 * Psi q e' (2 ^ (e' + 1) * J)
      = (((2 ^ (e' + 1) * J : ℕ) : ZMod q) + 1) ^ 2 * ((2 ^ (e' + 1) * J : ℕ) : ZMod q) ^ 2
          * hq q ^ e'
        - 2 * ((((2 ^ (e' + 1) * J : ℕ) : ZMod q) + 1) * ((2 ^ (e' + 1) * J : ℕ) : ZMod q))
          * 2 ^ e' := by
  set N := 2 ^ (e' + 1) * J with hNdef
  have hN1 : 2 ^ (e' + 1) ∣ N := dvd_mul_right _ _
  have step1 : Psi q e' N = ∑ W ∈ Finset.range (N + 1),
      if 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W then phi1 q W else 0 := by
    apply Finset.sum_congr rfl
    intro W hW
    have hle : W ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
    have e1 := dvd_sub_iff_of_dvd (2 ^ e') N W hle ((pow_dvd_pow 2 (Nat.le_succ e')).trans hN1)
    have e2 := dvd_sub_iff_of_dvd (2 ^ (e' + 1)) N W hle hN1
    by_cases hc : 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W
    · rw [if_pos (show 2 ^ e' ∣ N - W ∧ ¬ 2 ^ (e' + 1) ∣ N - W from
        ⟨e1.mpr hc.1, fun h => hc.2 (e2.mp h)⟩), if_pos hc]
    · rw [if_neg (fun h : 2 ^ e' ∣ N - W ∧ ¬ 2 ^ (e' + 1) ∣ N - W =>
        hc ⟨e1.mp h.1, fun h' => h.2 (e2.mpr h')⟩), if_neg hc]
  have step2 : ∑ W ∈ Finset.range (N + 1),
      (if 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W then phi1 q W else 0)
      = ∑ i ∈ Finset.range (2 * J + 1), if ¬ 2 ∣ i then phi1 q (2 ^ e' * i) else 0 := by
    rw [show N = 2 ^ e' * (2 * J) by rw [hNdef, pow_succ]; ring,
      sum_range_mul_reindex (2 ^ e') (2 * J) (by positivity)]
    · apply Finset.sum_congr rfl
      intro i _
      have hiff := Val_mul_iff e' 0 i
      rw [add_zero] at hiff
      unfold Val at hiff
      simp only [pow_zero, zero_add, pow_one, one_dvd, true_and] at hiff
      by_cases hv : ¬ 2 ∣ i
      · rw [if_pos (hiff.mpr hv), if_pos hv]
      · rw [if_neg (fun h => hv (hiff.mp h)), if_neg hv]
    · intro W hW
      rw [if_neg (fun h => hW h.1)]
  have step3 : ∀ J' : ℕ, ∑ i ∈ Finset.range (2 * J' + 1),
      (if ¬ 2 ∣ i then phi1 q (2 ^ e' * i) else 0)
      = (J' : ZMod q) ^ 2 * 2 ^ e' * (2 * J' * 2 ^ e' + 1) ^ 2
        - J' * (2 ^ e') ^ 2 * (2 * J' * 2 ^ e' + 1) := by
    intro J'
    induction J' with
    | zero => simp [phi1]
    | succ J' ih =>
      rw [show 2 * (J' + 1) + 1 = 2 * J' + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, if_pos (by omega), if_neg (by omega), phi1]
      push_cast
      ring
  have hsh : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  rw [step1, step2, step3, hNdef]
  push_cast
  linear_combination (-4 * (J : ZMod q) ^ 2 * 2 ^ e' * (2 * J * 2 ^ e' + 1) ^ 2) * hsh

end extraction

end OMA.ZC

-- Part C5a
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section curve

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- The curve `a_j = -(1 + X)^((2^j - 1) mod q)`. -/
noncomputable def Acurve (q : ℕ) (E : ℕ) : Polynomial (ZMod q) := -((1 + X) ^ ((2 ^ E - 1) % q))

noncomputable def AL (q L E : ℕ) : Polynomial (ZMod q) := if E ≤ L then Acurve q E else -1

noncomputable def cf (q L k E : ℕ) : ZMod q := (AL q L E).coeff k

lemma Acurve_coeff (E k : ℕ) :
    (Acurve q E).coeff k = -(((2 ^ E - 1) % q).choose k : ZMod q) := by
  rw [Acurve, Polynomial.coeff_neg, Polynomial.coeff_one_add_X_pow]

lemma AL_coeff0 (L E : ℕ) : (AL q L E).coeff 0 = -1 := by
  unfold AL
  split_ifs
  · rw [Acurve_coeff, Nat.choose_zero_right, Nat.cast_one]
  · simp

lemma cf_above (L k E : ℕ) (hk : k ≠ 0) (hE : L < E) : cf q L k E = 0 := by
  unfold cf AL
  rw [if_neg (by omega), Polynomial.coeff_neg, Polynomial.coeff_one, if_neg hk, neg_zero]

lemma cast_two_pow_sub_one (E : ℕ) : (((2 ^ E - 1) % q : ℕ) : ZMod q) = 2 ^ E - 1 := by
  rw [ZMod.natCast_mod, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring

lemma cf_Z0 (L k E : ℕ) (hk : k ≠ 0) (hE : (2 : ZMod q) ^ E = 1) : cf q L k E = 0 := by
  by_cases hEL : E ≤ L
  · unfold cf AL
    rw [if_pos hEL, Acurve_coeff]
    have h0 : (2 ^ E - 1) % q = 0 := by
      have h := cast_two_pow_sub_one (q := q) E
      rw [hE, sub_self, ZMod.natCast_eq_zero_iff] at h
      exact Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ (by have := hodd.out; omega))
    rw [h0, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), Nat.cast_zero, neg_zero]
  · exact cf_above L k E hk (by omega)

lemma choose_two_cast (r : ℕ) : 2 * ((r.choose 2 : ℕ) : ZMod q) = (r : ZMod q) * ((r : ZMod q) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination ih

lemma cf_one (L E : ℕ) (hE : E ≤ L) : cf q L 1 E = 1 - 2 ^ E := by
  unfold cf AL
  rw [if_pos hE, Acurve_coeff, Nat.choose_one_right, cast_two_pow_sub_one]; ring

lemma cf_two (L E : ℕ) (hE : E ≤ L) :
    2 * cf q L 2 E = -((2 ^ E - 1) * (2 ^ E - 2)) := by
  unfold cf AL
  rw [if_pos hE, Acurve_coeff, mul_neg, choose_two_cast, cast_two_pow_sub_one]; ring

-- The quotient ring F_q[X]/(X^4).

abbrev BB (q : ℕ) := Polynomial (ZMod q) ⧸ Ideal.span {(X : Polynomial (ZMod q)) ^ 4}

noncomputable def mkB (q : ℕ) : Polynomial (ZMod q) →+* BB q := Ideal.Quotient.mk _

noncomputable def uB (q : ℕ) : BB q := mkB q (1 + X)

lemma uB_powq [hp : Fact q.Prime] (hq4 : 4 ≤ q) : uB q ^ q = 1 := by
  have h : (1 + X : Polynomial (ZMod q)) ^ q = 1 + X ^ q := by
    rw [add_pow_char]; simp
  rw [uB, ← map_pow, h, map_add, map_one]
  have : mkB q (X ^ q) = 0 := by
    rw [mkB, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨X ^ (q - 4), by rw [← pow_add]; congr 1; omega⟩
  rw [this, add_zero]

lemma uB_pow_mod [Fact q.Prime] (hq4 : 4 ≤ q) (k : ℕ) : uB q ^ k = uB q ^ (k % q) := by
  conv_lhs => rw [← Nat.div_add_mod k q, pow_add, pow_mul, uB_powq hq4, one_pow, one_mul]

lemma exp_mod (hq2 : 2 ≤ q) (j : ℕ) : ((q - 1) * 2 ^ j + (2 ^ j - 1) % q) % q = q - 1 := by
  have h : (((q - 1) * 2 ^ j + (2 ^ j - 1) % q : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_mod,
      Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ j), ZMod.natCast_self]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt (by omega)]

lemma gamma_curve [Fact q.Prime] (hq4 : 4 ≤ q) (j : ℕ) :
    (uB q ^ (q - 1)) ^ (2 ^ j) * mkB q (Acurve q j) = -(uB q ^ (q - 1)) := by
  have h : mkB q (Acurve q j) = -(uB q ^ ((2 ^ j - 1) % q)) := by
    rw [Acurve, map_neg, map_pow]; rfl
  have e : uB q ^ ((q - 1) * 2 ^ j) * uB q ^ ((2 ^ j - 1) % q) = uB q ^ (q - 1) := by
    rw [← pow_add, uB_pow_mod hq4, exp_mod (by omega)]
  rw [h, ← pow_mul, ← e]
  ring

lemma two_mul_B : (2 : BB q) * mkB q (Polynomial.C (hq q)) = 1 := by
  have h := congrArg (fun r : ZMod q => mkB q (Polynomial.C r)) (two_mul_hq q)
  simp only [map_mul, map_one, map_ofNat] at h
  exact h

/-- If `q` divides the content, the `X^3`-coefficient along the curve vanishes. -/
lemma coeff3_zero [Fact q.Prime] (hq4 : 4 ≤ q) (n : ℕ) (hc : (q : ℤ) ∣ (P n).content) :
    (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) n (Acurve q)).coeff 3 = 0 := by
  have hmap : Polynomial.map (algebraMap ℤ (ZMod q)) (P n) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hc.trans (Polynomial.content_dvd_coeff k)
  have haev : ∀ t : BB q, aeval t (P n) = 0 := by
    intro t
    rw [← Polynomial.aeval_map_algebraMap (ZMod q), hmap, map_zero]
  have hd := V_diag (mkB q (Polynomial.C (hq q))) two_mul_B n (-(uB q ^ (q - 1)))
  have hd' : (2 : BB q) ^ (2 * n - 1) * V (BB q) (mkB q (Polynomial.C (hq q))) n
      (fun _ => -(uB q ^ (q - 1))) = 0 := by
    rw [← hd]; exact haev _
  have h2u : IsUnit ((2 : BB q) ^ (2 * n - 1)) := (IsUnit.of_mul_eq_one _ two_mul_B).pow _
  have hc : V (BB q) (mkB q (Polynomial.C (hq q))) n (fun _ => -(uB q ^ (q - 1))) = 0 :=
    h2u.mul_right_eq_zero.mp hd'
  have hs := V_sym (mkB q (Polynomial.C (hq q))) n (uB q ^ (q - 1)) (fun j => mkB q (Acurve q j))
  have hf : (fun j => (uB q ^ (q - 1)) ^ (2 ^ j) * mkB q (Acurve q j))
      = (fun _ => -(uB q ^ (q - 1))) := by
    funext j; exact gamma_curve hq4 j
  rw [hf, hc] at hs
  have hgu : IsUnit ((uB q ^ (q - 1)) ^ n) := by
    apply IsUnit.pow
    exact IsUnit.of_mul_eq_one (uB q) (by rw [← pow_succ, Nat.sub_add_cancel (by omega), uB_powq hq4])
  have hV : V (BB q) (mkB q (Polynomial.C (hq q))) n (fun j => mkB q (Acurve q j)) = 0 :=
    hgu.mul_right_eq_zero.mp hs.symm
  have hm := V_map (mkB q) (Polynomial.C (hq q)) n (Acurve q)
  rw [← hm, mkB, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hV
  obtain ⟨p, hp⟩ := hV
  rw [hp, Polynomial.coeff_X_pow_mul', if_neg (by norm_num)]

lemma lt_two_pow' (K : ℕ) : K < 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [pow_succ]; omega

/-- The `X^3`-coefficient along the curve is the explicit third order coefficient. -/
lemma coeff3_eq [Fact q.Prime] (m : ℕ) :
    (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (Acurve q)).coeff 3
      = eps m (Wsol q (m + 1) (cf q (m + 1) 1) (cf q (m + 1) 2) (cf q (m + 1) 3) 0) := by
  have hloc : V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (Acurve q)
      = V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (AL q (m + 1)) := by
    apply V_local
    intro j hj
    have : j ≤ m + 1 := by have := lt_two_pow' j; omega
    rw [AL, if_pos this]
  have hG := Gs_three_sol (AL q (m + 1)) (m + 1) (cf q (m + 1) 1) (cf q (m + 1) 2)
    (cf q (m + 1) 3) (fun j => AL_coeff0 (m + 1) j) (fun j => rfl) (fun j => rfl) (fun j => rfl)
    (fun j hj => cf_above _ _ _ (by norm_num) hj) (fun j hj => cf_above _ _ _ (by norm_num) hj)
    (fun j hj => cf_above _ _ _ (by norm_num) hj) 0
  have hc := congrArg (PowerSeries.coeff (m + 1)) hG
  rw [Gs, PowerSeries.coeff_mk] at hc
  simp only [Nat.add_zero] at hc
  rw [hloc, hc, eps]

end curve

end OMA.ZC

-- Part C5b
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section algebra

variable {R : Type} [CommRing R]

lemma pair_point (b c h t s x M : R) (hb : b = 1 - t) (hc : 2 * c = -((t - 1) * (t - 2)))
    (hM : M = (2 * t * x + 1) * (2 * t * x)) (hts : t * s = 1) (h2 : 2 * h = 1) :
    2 * (b * c * (s ^ 2 * h) * (-(x * (2 * t * x + 1))))
      = -M * h ^ 2 * (1 - 4 * s + 5 * s ^ 2 - 2 * s ^ 3) := by
  linear_combination (-2*c*h*s^2*x*(2*t*x + 1)) * hb + (h*s^2*x*(t - 1)*(2*t*x + 1)) * hc
    + (-h^2*(s - 1)^2*(2*s - 1)) * hM + (-h*x*(8*h*s^2*t*x + 4*h*s^2 - 20*h*s*t*x + 8*h*s*x
    - 10*h*s + 16*h*t*x - 20*h*x + 8*h + 2*s*t^3*x - 8*s*t^2*x + s*t^2 + 10*s*t*x - 4*s*t - 4*s*x
    + 5*s + 2*t^2*x - 8*t*x + t + 10*x - 4)) * hts
    + (-h*x*(2*s^2 + 4*s*x - 5*s - 2*t^2*x + 8*t*x - t - 10*x + 4)) * h2

lemma S_step (S b h t s : R) (hS : 21 * S = 10 - 42 * s + 56 * s ^ 2 - 24 * s ^ 3)
    (hb : b = 1 - t) (hts : t * s = 1) (h2 : 2 * h = 1) :
    21 * (S + b ^ 2 * s ^ 3) = 10 - 42 * (h * s) + 56 * (h * s) ^ 2 - 24 * (h * s) ^ 3 := by
  linear_combination hS + (-21*s^3*(-b + t - 1)) * hb + (21*s*(s*t - 2*s + 1)) * hts
    + (s*(12*h^2*s^2 + 6*h*s^2 - 28*h*s + 3*s^2 - 14*s + 21)) * h2

lemma cub_point (S P b h t s M : R) (hS : 21 * S = 10 - 42 * s + 56 * s ^ 2 - 24 * s ^ 3)
    (hP : 4 * P = M ^ 2 * s - 2 * M * t) (hb : b = 1 - t) (hts : t * s = 1) :
    84 * (b * (s * h) * P * S) = h * (-2 * M * (52 - 10 * t - 98 * s + 80 * s ^ 2 - 24 * s ^ 3)
      + M ^ 2 * (-10 * s + 52 * s ^ 2 - 98 * s ^ 3 + 80 * s ^ 4 - 24 * s ^ 5)) := by
  linear_combination (4*P*b*h*s) * hS + (-2*b*h*s*(s - 1)*(2*s - 1)*(6*s - 5)) * hP
    + (-2*M*h*s*(s - 1)*(2*s - 1)*(6*s - 5)*(M*s - 2*t)) * hb
    + (2*M*h*(12*M*s^4 - 28*M*s^3 + 21*M*s^2 - 5*M*s - 24*s^3*t + 24*s^3 + 56*s^2*t - 80*s^2
      - 42*s*t + 98*s + 10*t - 52)) * hts

lemma pow_swap (y : R) (a E : ℕ) : (y ^ a) ^ E = (y ^ E) ^ a := by
  rw [← pow_mul, ← pow_mul, mul_comm]

end algebra

section sums

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma sum_lt_eq (L M : ℕ) (hM : M ≤ L + 1) (f : ℕ → ZMod q) :
    ∑ E ∈ Finset.range (L + 1), (if E < M then f E else 0) = ∑ E ∈ Finset.range M, f E := by
  rw [← Finset.sum_filter]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma geom_zero [Fact q.Prime] (y : ZMod q) (hy : y ≠ 1) (K : ℕ) (hK : y ^ K = 1) :
    ∑ E ∈ Finset.range K, y ^ E = 0 := by
  rw [geom_sum_eq hy, hK, sub_self, zero_div]

lemma dvd_of_two_pow_eq_one (k : ℕ) (h : (2 : ZMod q) ^ k = 1) : q ∣ 2 ^ k - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h, sub_self]

lemma two_pow_ne_one [hp : Fact q.Prime] (hq11 : 11 ≤ q) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    (2 : ZMod q) ^ k ≠ 1 := by
  intro h
  have hd := dvd_of_two_pow_eq_one k h
  interval_cases k
  · norm_num at hd; omega
  · have := Nat.le_of_dvd (by norm_num) hd; omega
  · have := Nat.le_of_dvd (by norm_num) hd; omega
  · have h15 := Nat.le_of_dvd (by norm_num) hd
    have hpr := hp.out
    interval_cases q <;> first | (norm_num at hd; done) | exact absurd hpr (by norm_num)

lemma hq_pow_ne_one [Fact q.Prime] (hq11 : 11 ≤ q) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 4) :
    hq q ^ k ≠ 1 := by
  intro h
  apply two_pow_ne_one hq11 k hk1 hk
  have := congrArg (fun y => (2 : ZMod q) ^ k * y) h
  simp only [← mul_pow, two_mul_hq, one_pow, mul_one] at this
  exact this.symm

lemma hq_pow_K (K : ℕ) (hK : (2 : ZMod q) ^ K = 1) (k : ℕ) : (hq q ^ k) ^ K = 1 := by
  have h : hq q ^ K = 1 := by
    have := congrArg (fun y => y * hq q ^ K) hK
    simp only [← mul_pow, two_mul_hq, one_pow, one_mul] at this
    exact this.symm
  rw [pow_swap, h, one_pow]

end sums

end OMA.ZC

-- Part C5c
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section evaluation

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma eps_two_mul (m : ℕ) (F : SF q) : eps m (2 * F) = 2 * eps m F := by
  rw [← C_two, eps_C_mul]

lemma eps_Ysol_zero (m L : ℕ) (d : ℕ → ZMod q) (hd : ∀ E, (2 : ZMod q) ^ E = 1 → d E = 0)
    (hm1 : Adm q (m + 1)) (hm : Adm q m) : eps m (Ysol q L d 0) = 0 := by
  unfold Ysol
  rw [eps_sum]
  apply Finset.sum_eq_zero
  intro E _
  unfold Yt
  rw [if_pos (Nat.zero_le E), Nat.sub_zero, eps_C_mul]
  by_cases hE : (2 : ZMod q) ^ E = 1
  · rw [hd E hE]; ring
  · rw [eps_Supp_zero m E hE hm1 hm _ (Supp_Oe E), mul_zero]

lemma eps_ZZ (m L : ℕ) (b b' : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hb' : ∀ E, (2 : ZMod q) ^ E = 1 → b' E = 0) (hm1 : Adm q (m + 1)) (hm : Adm q m) :
    eps m (ZZ q L b b' 0) = ∑ E ∈ Finset.range (L + 1),
      b E * b' E * hq q ^ (E + E + 1) * eps m (Oe q E * Oe q E * Pi q E) := by
  unfold ZZ
  rw [eps_sum]
  apply Finset.sum_congr rfl
  intro E hEr
  rw [eps_sum]
  have hterm : ∀ E', eps m (Zq q b b' 0 E E')
      = b E * b' E' * hq q ^ (E + E' + 1) * eps m (Oe q E * Oe q E' * Pi q (min E E')) := by
    intro E'
    unfold Zq
    simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero]
    rw [show PowerSeries.C (b E * b' E' * hq q ^ (E + E' + 1)) * Oe q E * Oe q E' * Pi q (min E E')
        = PowerSeries.C (b E * b' E' * hq q ^ (E + E' + 1)) * (Oe q E * Oe q E' * Pi q (min E E'))
        by ring, eps_C_mul]
  simp only [hterm]
  rw [Finset.sum_eq_single E]
  · rw [min_self]
  · intro E' _ hne
    by_cases h0 : (2 : ZMod q) ^ E = 1
    · rw [hb E h0]; ring
    by_cases h0' : (2 : ZMod q) ^ E' = 1
    · rw [hb' E' h0']; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le, mul_comm (Oe q E) (Oe q E'), eps_cross m E' E hlt h0' hm1 hm]; ring
    · rw [min_eq_left hgt.le, eps_cross m E E' hgt h0 hm1 hm]; ring
  · intro h; exact absurd hEr h

lemma eps_CC (m L : ℕ) (b : ℕ → ZMod q) :
    eps m (CC q L b 0) = ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1),
      ∑ E'' ∈ Finset.range (L + 1),
        b E * b E' * b E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E'' := by
  unfold CC
  simp only [eps_sum]
  apply Finset.sum_congr rfl; intro E _
  apply Finset.sum_congr rfl; intro E' _
  apply Finset.sum_congr rfl; intro E'' _
  unfold Cq tau
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero]
  rw [show PowerSeries.C (b E * b E' * b E'' * hq q ^ (E + E' + E'' + 1)) * Oe q E * Oe q E'
      * Oe q E'' * Bf q (min (min E E') E'') (min E E')
      = PowerSeries.C (b E * b E' * b E'' * hq q ^ (E + E' + E'' + 1))
        * (Oe q E * Oe q E' * Oe q E'' * Bf q (min (min E E') E'') (min E E')) by ring, eps_C_mul]

noncomputable def val (q : ℕ) (b : ℕ → ZMod q) (m e e' : ℕ) : ZMod q :=
  b e ^ 2 * b e' * hq q ^ (2 * e + e' + 1) * Lam q m e e'

lemma triple_point (m K : ℕ) (b : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (hbig : ∀ e e', K < e → e < e' → Lam q m e e' = 0) (E E' E'' : ℕ) :
    b E * b E' * b E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E''
      = (if E = E' ∧ E < E'' ∧ E < K then val q b m E E'' else 0)
        + (if E = E'' ∧ E < E' ∧ E < K then val q b m E E' else 0)
        + (if E' = E'' ∧ E' < E ∧ E' < K then val q b m E' E else 0) := by
  have hv : ∀ e e', e < e' → ¬ e < K → val q b m e e' = 0 := by
    intro e e' h1 h2
    unfold val
    rcases Nat.lt_or_ge K e with h | h
    · rw [hbig e e' h h1, mul_zero]
    · have : e = K := by omega
      rw [this, hb K hK]; ring
  by_cases c1 : E = E' ∧ E < E''
  · obtain ⟨rfl, h⟩ := c1
    rw [tau_s1 m E E'' h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; rw [val]; ring)
      | (simp only [add_zero, zero_add]
         exact (show _ = val q b m E E'' by rw [val]; ring).trans (hv E E'' h (by omega)))
  by_cases c2 : E = E'' ∧ E < E'
  · obtain ⟨rfl, h⟩ := c2
    rw [tau_s2 m E E' h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; rw [val]; ring)
      | (simp only [add_zero, zero_add]
         exact (show _ = val q b m E E' by rw [val]; ring).trans (hv E E' h (by omega)))
  by_cases c3 : E' = E'' ∧ E' < E
  · obtain ⟨rfl, h⟩ := c3
    rw [tau_s3 m E' E h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; rw [val]; ring)
      | (simp only [add_zero, zero_add]
         exact (show _ = val q b m E' E by rw [val]; ring).trans (hv E' E h (by omega)))
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  by_cases h0 : (2 : ZMod q) ^ (min (min E E') E'') = 1
  · have hz : b (min (min E E') E'') = 0 := hb _ h0
    rcases min_choice (min E E') E'' with h | h <;> rw [h] at hz
    · rcases min_choice E E' with h' | h' <;> rw [h'] at hz <;> simp [hz]
    · simp [hz]
  · rw [tau_zero m E E' E'' h0 hm1 hm c1 c2 c3, mul_zero]

lemma sum_diag_left (s : Finset ℕ) (f : ℕ → ℕ → ZMod q) :
    ∑ E ∈ s, ∑ E' ∈ s, (if E = E' then f E E' else 0) = ∑ E ∈ s, f E E := by
  apply Finset.sum_congr rfl
  intro E hE
  rw [Finset.sum_ite_eq, if_pos hE]

lemma triple_sum (m K L : ℕ) (b : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (hbig : ∀ e e', K < e → e < e' → Lam q m e e' = 0) :
    ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
        b E * b E' * b E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E''
      = 3 * ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then val q b m e e' else 0) := by
  simp only [triple_point m K b hb hK hm1 hm hbig, Finset.sum_add_distrib]
  have p1 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E = E' ∧ E < E'' ∧ E < K then val q b m E E'' else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then val q b m e e' else 0) := by
    apply Finset.sum_congr rfl; intro E hE
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E'' _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos hE]
  have p2 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E = E'' ∧ E < E' ∧ E < K then val q b m E E' else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then val q b m e e' else 0) := by
    apply Finset.sum_congr rfl; intro E hE
    apply Finset.sum_congr rfl; intro E' _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos hE]
  have p3 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E' = E'' ∧ E' < E ∧ E' < K then val q b m E' E else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then val q b m e e' else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E' _
    apply Finset.sum_congr rfl; intro E _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos (by assumption)]
  rw [p1, p2, p3]
  ring

end evaluation

end OMA.ZC

-- Part C5d
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section final

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma adm_odd (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N) : Adm q (N + 1) := by
  intro E hE hv
  rcases Nat.eq_zero_or_pos E with h | h
  · subst h; exact hE (pow_zero _)
  · have h2 : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hv.1
    have h3 : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
    omega

lemma adm_even (N K : ℕ) (hKN : 2 ^ K ∣ N) (hKN' : ¬ 2 ^ (K + 1) ∣ N)
    (h2K : (2 : ZMod q) ^ K = 1) : Adm q N := by
  intro E hE hv
  rcases lt_trichotomy E K with h | h | h
  · exact hv.2 ((pow_dvd_pow 2 (by omega)).trans hKN)
  · exact hE (h ▸ h2K)
  · exact hKN' ((pow_dvd_pow 2 (by omega)).trans hv.1)

lemma hq_K (K : ℕ) (h2K : (2 : ZMod q) ^ K = 1) : hq q ^ K = 1 := by
  simpa using hq_pow_K K h2K 1

lemma pairs_value [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) :
    2 * eps N (ZZ q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = -(((N : ZMod q) + 1) * N) * hq q ^ 2 * K := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  rw [eps_ZZ N (N + 1) _ _ (fun E hE => cf_Z0 _ _ _ (by norm_num) hE)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm, Finset.mul_sum]
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hterm : ∀ E ∈ Finset.range (N + 1 + 1),
      2 * (cf q (N + 1) 1 E * cf q (N + 1) 2 E * hq q ^ (E + E + 1)
        * eps N (Oe q E * Oe q E * Pi q E))
      = if E < K then -(((N : ZMod q) + 1) * N) * hq q ^ 2
          * (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) else 0 := by
    intro E hE
    have hEL : E ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hE)
    split_ifs with hlt
    · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hN0 : N ≠ 0 := by rintro rfl; exact hKN' (dvd_zero _)
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; exact hN0 hx)
      have he : eps N (Oe q E * Oe q E * Pi q E) = -((x : ZMod q) * (2 ^ (E + 1) * x + 1)) := by
        rw [hx]; exact eps_diag_odd E x hx1
      have hts : (2 : ZMod q) ^ E * hq q ^ E = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have hM : ((N : ZMod q) + 1) * N = (2 * 2 ^ E * x + 1) * (2 * 2 ^ E * x) := by
        rw [hx]; push_cast; ring
      have key := pair_point (cf q (N + 1) 1 E) (cf q (N + 1) 2 E) (hq q) (2 ^ E) (hq q ^ E)
        (x : ZMod q) _ (cf_one _ _ hEL) (cf_two _ _ hEL) hM hts (two_mul_hq q)
      rw [he]
      linear_combination key
    · have hb0 : cf q (N + 1) 1 E = 0 ∨ eps N (Oe q E * Oe q E * Pi q E) = 0 := by
        rcases Nat.lt_or_ge K E with h | h
        · right
          apply eps_diag_zero
          · intro hd
            have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd
            omega
          · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
        · left
          have : E = K := by omega
          exact cf_Z0 _ _ _ (by norm_num) (this ▸ h2K)
      rcases hb0 with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl hterm, sum_lt_eq (N + 1) K (by omega), ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have g1 := geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K
    (hq_K K h2K)
  have g2 := geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K
    (hq_pow_K K h2K 2)
  have g3 := geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K
    (hq_pow_K K h2K 3)
  rw [g1, g2, g3]
  ring

lemma S_closed [Fact q.Prime] (L K : ℕ) (hKL : K ≤ L) :
    ∀ x ≤ K, 21 * ∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3
      = 10 - 42 * hq q ^ x + 56 * (hq q ^ x) ^ 2 - 24 * (hq q ^ x) ^ 3 := by
  intro x
  induction x with
  | zero => intro _; norm_num
  | succ x ih =>
    intro hx
    rw [Finset.sum_range_succ, pow_succ' (hq q) x]
    exact S_step _ _ _ (2 ^ x) _ (ih (by omega)) (cf_one _ _ (by omega))
      (by rw [← mul_pow, two_mul_hq, one_pow]) (two_mul_hq q)

lemma cubic_value [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) :
    168 * eps N (CC q (N + 1) (cf q (N + 1) 1) 0)
      = hq q * (104 * (((N : ZMod q) + 1) * N) * K
        + 24 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd; omega
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
  rw [eps_CC, triple_sum N K (N + 1) _ hb h2K hm1 hm hbig]
  set M : ZMod q := ((N : ZMod q) + 1) * N with hMdef
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = -(if e < e' ∧ e < K then (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq (q := q) e e' ν0 h.1
      rw [← hν] at hLam
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      rw [val]
      linear_combination (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 * cf q (N + 1) 1 e'
          * (hq q ^ e' * hq q)) * hLam
        + (-6 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * (hq q ^ e) ^ 2
          * Lam q N e e') * hts
    · ring
  have hsum6 : 6 * ∑ e ∈ Finset.range (N + 1 + 1), ∑ e' ∈ Finset.range (N + 1 + 1),
      (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = -∑ e' ∈ Finset.range (N + 1 + 1),
          (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N)
          * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, hval, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro e' _
    rw [← sum_lt_eq (N + 1) (min e' K) (by omega)]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e < e' ∧ e < K
    · rw [if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg (by omega)]
  have hS := S_closed (q := q) (N + 1) K hKL
  have hSK : 21 * ∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 = 0 := by
    rw [hS K le_rfl, hq_K K h2K]; norm_num
  have hcub : ∀ e' ∈ Finset.range (N + 1 + 1),
      84 * ((cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N)
        * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      = if e' < K then hq q * (-2 * M * (52 - 10 * 2 ^ e' - 98 * hq q ^ e'
          + 80 * (hq q ^ 2) ^ e' - 24 * (hq q ^ 3) ^ e') + M ^ 2 * (-10 * hq q ^ e'
          + 52 * (hq q ^ 2) ^ e' - 98 * (hq q ^ 3) ^ e' + 80 * (hq q ^ 4) ^ e'
          - 24 * (hq q ^ 5) ^ e')) else 0 := by
    intro e' he'
    split_ifs with hlt
    · rw [min_eq_left hlt.le]
      obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hP := Psi_low (q := q) e' J
      rw [← hJ] at hP
      have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have key := cub_point (∑ e ∈ Finset.range e', cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        (Psi q e' N) (cf q (N + 1) 1 e') (hq q) (2 ^ e') (hq q ^ e') M
        (hS e' hlt.le) (by rw [hMdef]; linear_combination hP) (cf_one _ _ (by omega)) hts
      linear_combination key
    · rw [min_eq_right (by omega)]
      linear_combination (4 * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N)) * hSK
  have h84 := Finset.sum_congr rfl hcub
  rw [← Finset.mul_sum, sum_lt_eq (N + 1) K (by omega)] at h84
  have hgeo : ∑ e' ∈ Finset.range K, hq q * (-2 * M * (52 - 10 * 2 ^ e' - 98 * hq q ^ e'
          + 80 * (hq q ^ 2) ^ e' - 24 * (hq q ^ 3) ^ e') + M ^ 2 * (-10 * hq q ^ e'
          + 52 * (hq q ^ 2) ^ e' - 98 * (hq q ^ 3) ^ e' + 80 * (hq q ^ 4) ^ e'
          - 24 * (hq q ^ 5) ^ e'))
      = hq q * (-104 * M * K - 24 * M ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have g0 := geom_zero (2 : ZMod q) (by simpa using two_pow_ne_one hq11 1 le_rfl (by norm_num))
      K h2K
    have g1 := geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K
      (hq_K K h2K)
    have g2 := geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 2)
    have g3 := geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 3)
    have g4 := geom_zero (hq q ^ 4) (hq_pow_ne_one hq11 4 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 4)
    rw [g0, g1, g2, g3, g4]
    ring
  linear_combination 84 * hsum6 - h84 - hgeo

lemma X3_value [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) :
    168 * eps N (Wsol q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) 0)
      = 10 * (((N : ZMod q) + 1) * N) * K
        + 12 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hP := pairs_value hq11 N K hK1 hKN hKN' h2K hKL
  have hC := cubic_value hq11 N K hK1 hKN hKN' h2K hKL
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 3)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm
  rw [Wsol, eps_add, eps_add, eps_two_mul, hY]
  linear_combination 168 * hP + hC
    + (-42 * (((N : ZMod q) + 1) * N) * K * (2 * hq q + 1) + 52 * (((N : ZMod q) + 1) * N) * K
      + 12 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) * two_mul_hq q

end final

lemma hq31_pow5 : hq 31 ^ 5 = 1 := by decide

lemma two_ne_zero_31 : (2 : ZMod 31) ≠ 0 := by decide

lemma res31 : ∀ r : ZMod 31, 5 + 6 * (r * (r - 1)) = 0 → r = 8 ∨ r = 24 := by decide

/-- Theorem C, odd index `n = 2m + 1` (Corollary C1). -/
theorem satzC_odd (m q : ℕ) (hm : 1 ≤ m) (hqp : q.Prime) (hq11 : 11 ≤ q)
    (hdiv : q ∣ 2 ^ (padicValNat 2 m + 1) - 1) (hKq : ¬ q ∣ padicValNat 2 m + 1)
    (h0 : (2 * m + 1) % q ≠ 0) (h1 : (2 * m + 1) % q ≠ 1)
    (h31 : q = 31 → (2 * m + 1) % 31 ≠ 8 ∧ (2 * m + 1) % 31 ≠ 24) :
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content := by
  haveI : Fact q.Prime := ⟨hqp⟩
  haveI : Fact (q % 2 = 1) := ⟨Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))⟩
  intro hc
  set K := padicValNat 2 m + 1 with hKdef
  have hm0 : m ≠ 0 := by omega
  have hKN : 2 ^ K ∣ 2 * m := by
    rw [hKdef, pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 pow_padicValNat_dvd
  have hKN' : ¬ 2 ^ (K + 1) ∣ 2 * m := by
    rw [hKdef, pow_succ, mul_comm]
    intro h
    exact pow_succ_padicValNat_not_dvd hm0 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h)
  have h2K : (2 : ZMod q) ^ K = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ K - 1) q).mpr hdiv
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hK1 : 1 ≤ K := by omega
  have hKL : K ≤ 2 * m + 1 := by
    have := Nat.le_of_dvd (by omega) hKN
    have := lt_two_pow' K
    omega
  have hz := coeff3_zero (by omega) (2 * m + 1) hc
  rw [coeff3_eq (2 * m)] at hz
  have hX := X3_value hq11 (2 * m) K hK1 hKN hKN' h2K hKL
  rw [hz, mul_zero] at hX
  have hn : ((2 * m : ℕ) : ZMod q) + 1 ≠ 0 := by
    intro h
    have h' : ((2 * m + 1 : ℕ) : ZMod q) = 0 := by push_cast at h ⊢; exact h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h0 (Nat.mod_eq_zero_of_dvd h')
  have hN : ((2 * m : ℕ) : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h2 := Nat.add_mod (2 * m) 1 q
    rw [Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at h2
    exact h1 h2
  have hK0 : (K : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hKq
  have hM0 : (((2 * m : ℕ) : ZMod q) + 1) * ((2 * m : ℕ) : ZMod q) ≠ 0 := mul_ne_zero hn hN
  by_cases hq31 : q = 31
  · subst hq31
    have hG : ∑ e ∈ Finset.range K, (hq 31 ^ 5) ^ e = K := by
      have h5 : hq 31 ^ 5 = 1 := hq31_pow5
      rw [h5]; simp
    rw [hG] at hX
    have h5 : 5 + 6 * ((((2 * m : ℕ) : ZMod 31) + 1) * ((2 * m : ℕ) : ZMod 31)) = 0 := by
      have h' : (2 * ((((2 * m : ℕ) : ZMod 31) + 1) * ((2 * m : ℕ) : ZMod 31)) * K)
          * (5 + 6 * ((((2 * m : ℕ) : ZMod 31) + 1) * ((2 * m : ℕ) : ZMod 31))) = 0 := by
        linear_combination -hX
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero_31 hM0) hK0)
      · exact h
    have hr := res31
      ((2 * m + 1 : ℕ) : ZMod 31) (by push_cast at h5 ⊢; linear_combination h5)
    have hv := ZMod.val_natCast 31 (2 * m + 1)
    have v8 : (8 : ZMod 31).val = 8 := rfl
    have v24 : (24 : ZMod 31).val = 24 := rfl
    rcases hr with h | h <;> rw [h] at hv
    · exact (h31 rfl).1 (by rw [← hv, v8])
    · exact (h31 rfl).2 (by rw [← hv, v24])
  · have hG : ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e = 0 := by
      apply geom_zero _ _ K (hq_pow_K K h2K 5)
      intro h5
      have h25 : (2 : ZMod q) ^ 5 = 1 := by
        have := congrArg (fun y => (2 : ZMod q) ^ 5 * y) h5
        simp only [← mul_pow, two_mul_hq, one_pow, mul_one] at this
        exact this.symm
      have hd := dvd_of_two_pow_eq_one 5 h25
      norm_num at hd
      exact hq31 ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hd)
    rw [hG] at hX
    have h10 : (10 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((10 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    have h' : (10 : ZMod q) * ((((2 * m : ℕ) : ZMod q) + 1) * ((2 * m : ℕ) : ZMod q)) * K = 0 := by
      linear_combination -hX
    exact mul_ne_zero (mul_ne_zero h10 hM0) hK0 h'

end OMA.ZC

-- Part C6
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Corollary C2 (q = 7): the third order coefficient at n = 0, 1 (mod q), with the digit term. -/

section c2

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- Pairs without evaluating the level sums (odd index). -/
lemma pairs_sum [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) :
    2 * eps N (ZZ q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = -(((N : ZMod q) + 1) * N) * hq q ^ 2 * ∑ E ∈ Finset.range K,
          (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  rw [eps_ZZ N (N + 1) _ _ (fun E hE => cf_Z0 _ _ _ (by norm_num) hE)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm, Finset.mul_sum]
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hterm : ∀ E ∈ Finset.range (N + 1 + 1),
      2 * (cf q (N + 1) 1 E * cf q (N + 1) 2 E * hq q ^ (E + E + 1)
        * eps N (Oe q E * Oe q E * Pi q E))
      = if E < K then -(((N : ZMod q) + 1) * N) * hq q ^ 2
          * (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) else 0 := by
    intro E hE
    have hEL : E ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hE)
    split_ifs with hlt
    · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hN0 : N ≠ 0 := by rintro rfl; exact hKN' (dvd_zero _)
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; exact hN0 hx)
      have he : eps N (Oe q E * Oe q E * Pi q E) = -((x : ZMod q) * (2 ^ (E + 1) * x + 1)) := by
        rw [hx]; exact eps_diag_odd E x hx1
      have hts : (2 : ZMod q) ^ E * hq q ^ E = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have hM : ((N : ZMod q) + 1) * N = (2 * 2 ^ E * x + 1) * (2 * 2 ^ E * x) := by
        rw [hx]; push_cast; ring
      have key := pair_point (cf q (N + 1) 1 E) (cf q (N + 1) 2 E) (hq q) (2 ^ E) (hq q ^ E)
        (x : ZMod q) _ (cf_one _ _ hEL) (cf_two _ _ hEL) hM hts (two_mul_hq q)
      rw [he]
      linear_combination key
    · have hb0 : cf q (N + 1) 1 E = 0 ∨ eps N (Oe q E * Oe q E * Pi q E) = 0 := by
        rcases Nat.lt_or_ge K E with h | h
        · right
          apply eps_diag_zero
          · intro hd
            have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd
            omega
          · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
        · left
          have : E = K := by omega
          exact cf_Z0 _ _ _ (by norm_num) (this ▸ h2K)
      rcases hb0 with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl hterm, sum_lt_eq (N + 1) K (by omega), ← Finset.mul_sum]

/-- The triple part when `n (n - 1) = 0`: only the levels `e' ≥ K` survive (odd index). -/
lemma cubic_M0 [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    2 * eps N (CC q (N + 1) (cf q (N + 1) 1) 0)
      = -(hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd; omega
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
  rw [eps_CC, triple_sum N K (N + 1) _ hb h2K hm1 hm hbig]
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = -(if e < e' ∧ e < K then (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq (q := q) e e' ν0 h.1
      rw [← hν] at hLam
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      rw [val]
      linear_combination (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 * cf q (N + 1) 1 e'
          * (hq q ^ e' * hq q)) * hLam
        + (-6 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * (hq q ^ e) ^ 2
          * Lam q N e e') * hts
    · ring
  have hsum6 : 6 * ∑ e ∈ Finset.range (N + 1 + 1), ∑ e' ∈ Finset.range (N + 1 + 1),
      (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = -∑ e' ∈ Finset.range (N + 1 + 1),
          (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N)
          * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, hval, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro e' _
    rw [← sum_lt_eq (N + 1) (min e' K) (by omega)]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e < e' ∧ e < K
    · rw [if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg (by omega)]
  have hterm : ∀ e' ∈ Finset.range (N + 1 + 1),
      (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * Psi q e' N)
        * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3
      = hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * (if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
    intro e' he'
    have he'L : e' ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he')
    have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    split_ifs with hle
    · rw [min_eq_right hle, cf_one _ _ he'L]
      linear_combination (-(hq q) * Psi q e' N
        * ∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3) * hts
    · obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hP := Psi_low (q := q) e' J
      rw [← hJ] at hP
      have h4 : 4 * Psi q e' N = 0 := by
        linear_combination hP + ((((N : ZMod q) + 1) * N) * hq q ^ e' - 2 * 2 ^ e') * hM0
      have hPsi : Psi q e' N = 0 := by
        linear_combination hq q ^ 2 * h4 - Psi q e' N * (1 + 2 * hq q) * two_mul_hq q
      rw [hPsi]; ring
  have h2 := Finset.sum_congr rfl hterm
  rw [← Finset.mul_sum] at h2
  linear_combination hsum6 - h2

/-- `2 [X^3]` when `n (n - 1) = 0` (odd index). -/
lemma X3_M0 [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    2 * eps N (Wsol q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) 0)
      = -(hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hP := pairs_sum N K hK1 hKN hKN' h2K hKL
  have hC := cubic_M0 N K hK1 hKN hKN' h2K hKL hM0
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 3)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm
  rw [Wsol, eps_add, eps_add, eps_two_mul, hY]
  linear_combination 2 * hP + hC - 2 * hq q ^ 2 * (∑ E ∈ Finset.range K,
    (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E)) * hM0

/-! Rewriting the surviving levels as the digit sum `D(n)`. -/

lemma val_iff_padic (e x : ℕ) (hx : x ≠ 0) :
    (2 ^ e ∣ x ∧ ¬ 2 ^ (e + 1) ∣ x) ↔ padicValNat 2 x = e := by
  rw [padicValNat_dvd_iff_le hx, padicValNat_dvd_iff_le hx]
  omega

lemma padic_lt_self (x : ℕ) (hx : x ≠ 0) : padicValNat 2 x < x := by
  have h1 : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h1
  have h3 := lt_two_pow' (padicValNat 2 x)
  omega

lemma inv_two_eq [Fact q.Prime] : (2 : ZMod q)⁻¹ = hq q :=
  inv_eq_of_mul_eq_one_right (two_mul_hq q)

lemma digit_swap [Fact q.Prime] (n L K : ℕ) (hnL : n ≤ L) (hn : n ≠ 0) (hK : padicValNat 2 n = K)
    (hKq : hq q ^ K = 1) (f : ℕ → ZMod q) :
    ∑ e' ∈ Finset.range (L + 1), (if K ≤ e' then (hq q ^ e' - 1) *
        ∑ W ∈ Finset.range (n + 1),
          (if 2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W then f W else 0) else 0)
      = ∑ Z ∈ Finset.range n, if K < padicValNat 2 Z then
          ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * f (n - Z) else 0 := by
  have step1 : ∀ e' ∈ Finset.range (L + 1), (if K ≤ e' then (hq q ^ e' - 1) *
        ∑ W ∈ Finset.range (n + 1),
          (if 2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W then f W else 0) else 0)
      = ∑ W ∈ Finset.range (n + 1), if e' = padicValNat 2 (n - W) then
          (if n - W ≠ 0 ∧ K ≤ e' then (hq q ^ e' - 1) * f W else 0) else 0 := by
    intro e' _
    split_ifs with hle
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      by_cases hx : n - W = 0
      · rw [hx]; simp
      · have hv := val_iff_padic e' (n - W) hx
        by_cases he : e' = padicValNat 2 (n - W)
        · rw [if_pos (hv.mpr he.symm), if_pos he,
            if_pos (show n - W ≠ 0 ∧ K ≤ e' from ⟨hx, hle⟩)]
        · rw [if_neg (show ¬ (2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W) from
            fun h => he (hv.mp h).symm), if_neg he, mul_zero]
    · symm
      apply Finset.sum_eq_zero
      intro W _
      split_ifs with h1 h2
      · exact absurd h2.2 hle
      · rfl
      · rfl
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ W ∈ Finset.range (n + 1), ∑ e' ∈ Finset.range (L + 1),
      (if e' = padicValNat 2 (n - W) then
          (if n - W ≠ 0 ∧ K ≤ e' then (hq q ^ e' - 1) * f W else 0) else 0)
      = if n - W ≠ 0 ∧ K ≤ padicValNat 2 (n - W) then
          (hq q ^ padicValNat 2 (n - W) - 1) * f W else 0 := by
    intro W hW
    rw [Finset.sum_ite_eq']
    by_cases hx : n - W = 0
    · split_ifs <;> first | rfl | (exfalso; tauto)
    · have hlt := padic_lt_self (n - W) hx
      have hW' := Finset.mem_range.mp hW
      have hmem : padicValNat 2 (n - W) ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      rw [if_pos hmem]
  rw [Finset.sum_congr rfl step2]
  conv_lhs => rw [← Finset.sum_range_reflect, Finset.sum_range_succ]
  beta_reduce
  rw [show n + 1 - 1 - n = 0 by omega, Nat.sub_zero, hK, hKq, sub_self, zero_mul, ite_self, add_zero]
  apply Finset.sum_congr rfl
  intro Z hZ
  have hZn : Z < n := Finset.mem_range.mp hZ
  rw [show n - (n + 1 - 1 - Z) = Z by omega, show n + 1 - 1 - Z = n - Z by omega, inv_two_eq]
  by_cases hZ0 : Z = 0
  · subst hZ0
    simp
  · by_cases hlt : K < padicValNat 2 Z
    · rw [if_pos (show Z ≠ 0 ∧ K ≤ padicValNat 2 Z from ⟨hZ0, hlt.le⟩), if_pos hlt]
    · rw [if_neg hlt]
      by_cases hle : K ≤ padicValNat 2 Z
      · rw [if_pos (show Z ≠ 0 ∧ K ≤ padicValNat 2 Z from ⟨hZ0, hle⟩),
          show padicValNat 2 Z = K by omega, hKq, sub_self, zero_mul]
      · rw [if_neg (show ¬ (Z ≠ 0 ∧ K ≤ padicValNat 2 Z) from fun h => hle h.2)]

end c2

/-! The prime `7`. -/

lemma hq7_eq : hq 7 = 4 := by decide

lemma two_pow_three_7 : (2 : ZMod 7) ^ 3 = 1 := by decide

lemma hq7_ne : hq 7 ≠ 0 := by rw [hq7_eq]; decide

lemma three_dvd_of_two_pow (K : ℕ) (h : (2 : ZMod 7) ^ K = 1) : 3 ∣ K := by
  rw [← Nat.div_add_mod K 3, pow_add, pow_mul, two_pow_three_7, one_pow, one_mul] at h
  rcases (by omega : K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2) with h0 | h0 | h0
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h0] at h; exact absurd h (by decide)
  · rw [h0] at h; exact absurd h (by decide)

lemma S7 [Fact (7 % 2 = 1)] (L k : ℕ) (hk : 3 * k ≤ L) :
    ∑ e ∈ Finset.range (3 * k), cf 7 L 1 e ^ 2 * (hq 7 ^ e) ^ 3 = 3 * (k : ZMod 7) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : ∀ e, (hq 7 ^ e) ^ 3 = 1 := by
      intro e; rw [← pow_mul, mul_comm, pow_mul, hq7_eq]
      rw [show (4 : ZMod 7) ^ 3 = 1 by decide, one_pow]
    have h8 : (2 : ZMod 7) ^ (3 * k) = 1 := by rw [pow_mul, two_pow_three_7, one_pow]
    have h81 : (2 : ZMod 7) ^ (3 * k + 1) = 2 := by rw [pow_succ, h8, one_mul]
    have h82 : (2 : ZMod 7) ^ (3 * k + 1 + 1) = 4 := by rw [pow_succ, h81]; norm_num
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih (by omega), cf_one (q := 7) L (3 * k) (by omega),
      cf_one (q := 7) L (3 * k + 1) (by omega), cf_one (q := 7) L (3 * k + 1 + 1) (by omega),
      hh, hh, hh, h8, h81, h82]
    push_cast
    linear_combination h7

lemma S7_K [Fact (7 % 2 = 1)] (L K : ℕ) (hK : 3 ∣ K) (hKL : K ≤ L) :
    ∑ e ∈ Finset.range K, cf 7 L 1 e ^ 2 * (hq 7 ^ e) ^ 3 = (K : ZMod 7) := by
  have hK3 : K = 3 * (K / 3) := (Nat.mul_div_cancel' hK).symm
  have h := S7 L (K / 3) (by omega)
  rw [← hK3] at h
  rw [h]
  conv_rhs => rw [hK3]
  push_cast
  ring

/-- Corollary C2, odd index `n = 2m + 1`. -/
theorem satzC2_odd (m : ℕ) (hm : 1 ≤ m) (hdiv : 7 ∣ 2 ^ (padicValNat 2 m + 1) - 1)
    (hK7 : ¬ 7 ∣ padicValNat 2 m + 1) (hr : (2 * m + 1) % 7 = 0 ∨ (2 * m + 1) % 7 = 1)
    (hD : (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod 7) *
        (((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) else 0) ≠ 0) :
    ¬ (7 : ℤ) ∣ (P (2 * m + 1)).content := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (7 % 2 = 1) := ⟨rfl⟩
  intro hc
  set K := padicValNat 2 m + 1 with hKdef
  have hm0 : m ≠ 0 := by omega
  have hKN : 2 ^ K ∣ 2 * m := by
    rw [hKdef, pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 pow_padicValNat_dvd
  have hKN' : ¬ 2 ^ (K + 1) ∣ 2 * m := by
    rw [hKdef, pow_succ, mul_comm]
    intro h
    exact pow_succ_padicValNat_not_dvd hm0 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h)
  have h2K : (2 : ZMod 7) ^ K = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ K - 1) 7).mpr hdiv
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hK1 : 1 ≤ K := by omega
  have hKL : K ≤ 2 * m + 1 := by
    have := Nat.le_of_dvd (by omega) hKN
    have := lt_two_pow' K
    omega
  have hvN : padicValNat 2 (2 * m) = K := by
    rw [padicValNat.mul (by norm_num) hm0, padicValNat_self, hKdef]; omega
  have hM0 : (((2 * m : ℕ) : ZMod 7) + 1) * ((2 * m : ℕ) : ZMod 7) = 0 := by
    rcases hr with h | h
    · have h' : ((2 * m + 1 : ℕ) : ZMod 7) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      push_cast at h' ⊢
      rw [h', zero_mul]
    · have h' : ((2 * m : ℕ) : ZMod 7) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by omega))
      rw [h', mul_zero]
  have hz := coeff3_zero (by norm_num) (2 * m + 1) hc
  rw [coeff3_eq (2 * m)] at hz
  have hX := X3_M0 (2 * m) K hK1 hKN hKN' h2K hKL hM0
  rw [hz, mul_zero] at hX
  have hS := S7_K (2 * m + 1) K (three_dvd_of_two_pow K h2K) hKL
  have hKq : hq 7 ^ K = 1 := hq_K K h2K
  have hT := digit_swap (q := 7) (2 * m) (2 * m + 1) K (by omega) (by omega) hvN hKq (phi1 7)
  unfold Psi at hX
  rw [hS, hT] at hX
  have hDeq : (∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
      ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * phi1 7 (2 * m - Z) else 0)
      = ∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
        ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod 7) *
          (((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) else 0 := by
    apply Finset.sum_congr rfl
    intro Z hZ
    have hZn : Z < 2 * m := Finset.mem_range.mp hZ
    split_ifs
    · rw [show 2 * m + 1 - Z = (2 * m - Z) + 1 by omega, phi1]
      push_cast
      ring
    · rfl
  rw [hDeq] at hX
  have h4 : hq 7 ≠ 0 := hq7_ne
  have hK0 : (K : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hK7
  have hprod := mul_ne_zero (mul_ne_zero h4 hK0) hD
  exact hprod (by linear_combination hX)

end OMA.ZC

-- Part C4e
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section extraction_even

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- Diagonal term, index `n = 2^(E+1) x` (so `m + 1 = n`). -/
lemma eps_diag_even (E x : ℕ) (hx : 1 ≤ x) :
    eps (2 ^ (E + 1) * x - 1) (Oe q E * Oe q E * Pi q E)
      = (x : ZMod q) * ((2 : ZMod q) ^ (E + 1) * x - 1) := by
  have hpos : 1 ≤ 2 ^ (E + 1) * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : 2 ^ (E + 1) * x - 1 + 1 = 2 ^ (E + 1) * x := by omega
  have hnd : ¬ 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x - 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ (E + 1) * x - 1 := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h
    have h3 : 2 ∣ 2 ^ (E + 1) * x :=
      (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans (dvd_mul_right _ _)
    omega
  have hd : 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x := dvd_mul_right _ _
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq, hm,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2]
  simp only [if_pos hd, if_neg hnd,
    Nat.mul_div_cancel_left x (Nat.pos_of_ne_zero (pow2_ne (E + 1)))]
  linear_combination ((2 : ZMod q) ^ (E + 1) * (x : ZMod q) * ((x : ZMod q) - 1)) * two_mul_hq q

/-- `φ(W) = W (W - 1) (2W - 1)`. -/
def phi0 (q : ℕ) (W : ℕ) : ZMod q := (W : ZMod q) * (W - 1) * (2 * W - 1)

/-- The digit sum `Σ_{0 ≤ W ≤ n, v₂(n - W) = e'} φ(W)` (even index `n`). -/
def PsiE (q : ℕ) (e' n : ℕ) : ZMod q :=
  ∑ W ∈ Finset.range (n + 1), if 2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W then phi0 q W else 0

/-- The kernel series for even index: only `G0` contributes. -/
noncomputable def PhiE (q : ℕ) (e : ℕ) : SF q := Ts q * G0 q e

lemma coeff_expand_pred (e ν0 m : ℕ) (hm : m + 1 = 2 ^ (e + 1) * ν0) (F : SF q) :
    PowerSeries.coeff m (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) F) = 0 := by
  rw [PowerSeries.coeff_expand, if_neg]
  intro h
  have h2 : 2 ∣ m := (dvd_pow_self 2 (Nat.succ_ne_zero e)).trans h
  have h3 : 2 ∣ m + 1 := by
    rw [hm]; exact (dvd_pow_self 2 (Nat.succ_ne_zero e)).trans (dvd_mul_right _ _)
  omega

lemma Lam_formula_even [Fact q.Prime] (e e' ν0 m : ℕ) (h : e < e') (hm : m + 1 = 2 ^ (e + 1) * ν0) :
    Lam q m e e' = PowerSeries.coeff ν0 (Oe q (e' - e - 1) * PhiE q e) := by
  unfold Lam
  rw [Oe_sq_Ts, Oe_split e e' h, Bf_ee,
    show PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q)
      * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Oe q (e' - e - 1))
      * (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G0 q e)
        + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (G1 q e))
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * Oe q (e' - e - 1) * G0 q e)
        + PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * Oe q (e' - e - 1) * G1 q e)
          * Rs q by simp only [map_mul]; ring,
    eps_add, eps_mul_Rs, eps_eq, coeff_expand_pred e ν0 m hm, coeff_expand_pred e ν0 m hm, hm,
    coeff_expand_mul_self, PhiE]
  ring_nf

lemma PhiE_eq (e : ℕ) : PhiE q e
    = PowerSeries.C (hq q * (((2 : ZMod q) ^ (e + 1) - 1) ^ 2 + sgv q e)) * Ts q
      + PowerSeries.C (hq q * (2 * ((2 : ZMod q) ^ (e + 1) - 1) * 2 ^ (e + 2)
          + 16 * 2 ^ e * 2 ^ e)) * (Ts q * Rs q)
      + PowerSeries.C (hq q * ((2 : ZMod q) ^ (e + 2) * 2 ^ (e + 2) + 16 * 2 ^ e * 2 ^ e))
        * (Ts q * Rs q ^ 2) := by
  rw [PhiE, G0, Ar, Ts]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

lemma PhiE_coeff (e j : ℕ) :
    6 * (2 : ZMod q) ^ e * PowerSeries.coeff j (PhiE q e) = phi0 q (2 ^ (e + 1) * j) := by
  have H2 := three_sgv (q := q) e
  have H3 := coeff_TsR (q := q) j
  have H4 := coeff_TsR2 (q := q) j
  rw [PhiE_eq, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_Ts, phi0]
  rw [four_pow_F, pow_succ] at H2
  push_cast
  set c : ZMod q := (2 : ZMod q) ^ e
  rw [show (2 : ZMod q) ^ (e + 1) = 2 * c by rw [pow_succ]; ring,
    show (2 : ZMod q) ^ (e + 2) = 4 * c by rw [pow_succ, pow_succ]; ring] at *
  set jj : ZMod q := (j : ZMod q)
  linear_combination (2 * c * jj * (2 * c * jj - 1) * (4 * c * jj - 1)) * two_mul_hq q
    + (2 * c * jj * hq q) * H2 + (24 * c ^ 2 * hq q * (4 * c - 1)) * H3
    + (32 * c ^ 3 * hq q) * H4

lemma Lam_eq_even [Fact q.Prime] (e e' ν0 m : ℕ) (h : e < e') (hm : m + 1 = 2 ^ (e + 1) * ν0) :
    6 * (2 : ZMod q) ^ e * Lam q m e e' = PsiE q e' (m + 1) := by
  rw [Lam_formula_even e e' ν0 m h hm, mul_comm (Oe q _) (PhiE q e), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i (PhiE q e) * PowerSeries.coeff k (Oe q (e' - e - 1))) ν0,
    hm, PsiE, sum_range_mul_reindex (2 ^ (e + 1)) ν0 (by positivity)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Nat.mul_sub, coeff_Oe, ← mul_assoc, PhiE_coeff]
    have hiff := Val_mul_iff (e + 1) (e' - e - 1) (ν0 - j)
    rw [show e + 1 + (e' - e - 1) = e' by omega] at hiff
    unfold Val at hiff
    by_cases hv : 2 ^ (e' - e - 1) ∣ ν0 - j ∧ ¬ 2 ^ (e' - e - 1 + 1) ∣ ν0 - j
    · rw [if_pos hv, if_pos (hiff.mpr hv), mul_one]
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mp h)), mul_zero]
  · intro W hW
    rw [if_neg]
    rintro ⟨h1, h1'⟩
    apply hW
    by_cases hle : W ≤ 2 ^ (e + 1) * ν0
    · have h2 : 2 ^ (e + 1) ∣ 2 ^ (e + 1) * ν0 - W := (pow_dvd_pow 2 (by omega)).trans h1
      have h3 := Nat.dvd_sub (dvd_mul_right (2 ^ (e + 1)) ν0) h2
      rwa [Nat.sub_sub_self hle] at h3
    · exfalso
      rw [Nat.sub_eq_zero_of_le (by omega)] at h1'
      exact h1' (dvd_zero _)

lemma Psi_low_even (e' J N : ℕ) (hN : N + 1 = 2 ^ (e' + 1) * J) :
    4 * PsiE q e' (N + 1)
      = ((N : ZMod q) + 1) ^ 2 * (N : ZMod q) ^ 2 * hq q ^ e'
        - 2 * (((N : ZMod q) + 1) * N) * 2 ^ e' := by
  have hNc : (N : ZMod q) + 1 = 2 * 2 ^ e' * J := by
    have := congrArg (fun k : ℕ => (k : ZMod q)) hN
    push_cast at this; rw [this]; ring
  rw [hN]
  set n := 2 ^ (e' + 1) * J with hndef
  have hN1 : 2 ^ (e' + 1) ∣ n := dvd_mul_right _ _
  have step1 : PsiE q e' n = ∑ W ∈ Finset.range (n + 1),
      if 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W then phi0 q W else 0 := by
    apply Finset.sum_congr rfl
    intro W hW
    have hle : W ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
    have e1 := dvd_sub_iff_of_dvd (2 ^ e') n W hle ((pow_dvd_pow 2 (Nat.le_succ e')).trans hN1)
    have e2 := dvd_sub_iff_of_dvd (2 ^ (e' + 1)) n W hle hN1
    by_cases hc : 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W
    · rw [if_pos (show 2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W from
        ⟨e1.mpr hc.1, fun h => hc.2 (e2.mp h)⟩), if_pos hc]
    · rw [if_neg (fun h : 2 ^ e' ∣ n - W ∧ ¬ 2 ^ (e' + 1) ∣ n - W =>
        hc ⟨e1.mp h.1, fun h' => h.2 (e2.mpr h')⟩), if_neg hc]
  have step2 : ∑ W ∈ Finset.range (n + 1),
      (if 2 ^ e' ∣ W ∧ ¬ 2 ^ (e' + 1) ∣ W then phi0 q W else 0)
      = ∑ i ∈ Finset.range (2 * J + 1), if ¬ 2 ∣ i then phi0 q (2 ^ e' * i) else 0 := by
    rw [show n = 2 ^ e' * (2 * J) by rw [hndef, pow_succ]; ring,
      sum_range_mul_reindex (2 ^ e') (2 * J) (by positivity)]
    · apply Finset.sum_congr rfl
      intro i _
      have hiff := Val_mul_iff e' 0 i
      rw [add_zero] at hiff
      unfold Val at hiff
      simp only [pow_zero, zero_add, pow_one, one_dvd, true_and] at hiff
      by_cases hv : ¬ 2 ∣ i
      · rw [if_pos (hiff.mpr hv), if_pos hv]
      · rw [if_neg (fun h => hv (hiff.mp h)), if_neg hv]
    · intro W hW
      rw [if_neg (fun h => hW h.1)]
  have step3 : ∀ J' : ℕ, ∑ i ∈ Finset.range (2 * J' + 1),
      (if ¬ 2 ∣ i then phi0 q (2 ^ e' * i) else 0)
      = (2 : ZMod q) ^ e' * J' ^ 2 * (2 * 2 ^ e' * J' - 1) ^ 2
        - (2 ^ e') ^ 2 * J' * (2 * 2 ^ e' * J' - 1) := by
    intro J'
    induction J' with
    | zero => simp [phi0]
    | succ J' ih =>
      rw [show 2 * (J' + 1) + 1 = 2 * J' + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, if_pos (by omega), if_neg (by omega), phi0]
      push_cast
      ring
  have hsh : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  rw [step1, step2, step3]
  have hN' : (N : ZMod q) = 2 * 2 ^ e' * J - 1 := by linear_combination hNc
  rw [hN']
  linear_combination (-4 * (J : ZMod q) ^ 2 * 2 ^ e' * (2 * J * 2 ^ e' - 1) ^ 2) * hsh

end extraction_even

end OMA.ZC

-- Part C5e
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

lemma pair_point_even {R : Type} [CommRing R] (b c h t s x M : R) (hb : b = 1 - t)
    (hc : 2 * c = -((t - 1) * (t - 2))) (hM : M = (2 * t * x) * (2 * t * x - 1)) (hts : t * s = 1)
    (h2 : 2 * h = 1) :
    2 * (b * c * (s ^ 2 * h) * (x * (2 * t * x - 1)))
      = M * h ^ 2 * (1 - 4 * s + 5 * s ^ 2 - 2 * s ^ 3) := by
  linear_combination (2*c*h*s^2*x*(2*t*x - 1)) * hb + (-h*s^2*x*(t - 1)*(2*t*x - 1)) * hc
    + (h^2*(s - 1)^2*(2*s - 1)) * hM + (h*x*(8*h*s^2*t*x - 4*h*s^2 - 20*h*s*t*x + 8*h*s*x
    + 10*h*s + 16*h*t*x - 20*h*x - 8*h + 2*s*t^3*x - 8*s*t^2*x - s*t^2 + 10*s*t*x + 4*s*t
    - 4*s*x - 5*s + 2*t^2*x - 8*t*x - t + 10*x + 4)) * hts
    + (h*x*(-2*s^2 + 4*s*x + 5*s - 2*t^2*x + 8*t*x + t - 10*x - 4)) * h2

section final_even

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma adm_even_top (N K : ℕ) (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1)
    (h2K : (2 : ZMod q) ^ K = 1) : Adm q (N + 1) :=
  adm_even (N + 1) K hKN hKN' h2K

lemma adm_odd_bot (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N + 1) : Adm q N := by
  intro E hE hv
  rcases Nat.eq_zero_or_pos E with h | h
  · subst h; exact hE (pow_zero _)
  · have h2 : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hv.1
    have h3 : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
    omega

lemma pairs_value_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) :
    2 * eps N (ZZ q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = (((N : ZMod q) + 1) * N) * hq q ^ 2 * K := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  rw [eps_ZZ N (N + 1) _ _ (fun E hE => cf_Z0 _ _ _ (by norm_num) hE)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm, Finset.mul_sum]
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hterm : ∀ E ∈ Finset.range (N + 1 + 1),
      2 * (cf q (N + 1) 1 E * cf q (N + 1) 2 E * hq q ^ (E + E + 1)
        * eps N (Oe q E * Oe q E * Pi q E))
      = if E < K then (((N : ZMod q) + 1) * N) * hq q ^ 2
          * (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) else 0 := by
    intro E hE
    have hEL : E ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hE)
    split_ifs with hlt
    · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
      have he : eps N (Oe q E * Oe q E * Pi q E) = (x : ZMod q) * (2 ^ (E + 1) * x - 1) := by
        rw [show N = 2 ^ (E + 1) * x - 1 by omega]; exact eps_diag_even E x hx1
      have hts : (2 : ZMod q) ^ E * hq q ^ E = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have hNc : (N : ZMod q) + 1 = 2 * 2 ^ E * x := by
        have := congrArg (fun k : ℕ => (k : ZMod q)) hx
        push_cast at this; rw [this]; ring
      have hM : ((N : ZMod q) + 1) * N = (2 * 2 ^ E * x) * (2 * 2 ^ E * x - 1) := by
        rw [hNc, show (N : ZMod q) = 2 * 2 ^ E * x - 1 by linear_combination hNc]
      have key := pair_point_even (cf q (N + 1) 1 E) (cf q (N + 1) 2 E) (hq q) (2 ^ E)
        (hq q ^ E) (x : ZMod q) _ (cf_one _ _ hEL) (cf_two _ _ hEL) hM hts (two_mul_hq q)
      rw [he]
      linear_combination key
    · have hb0 : cf q (N + 1) 1 E = 0 ∨ eps N (Oe q E * Oe q E * Pi q E) = 0 := by
        rcases Nat.lt_or_ge K E with h | h
        · right
          apply eps_diag_zero
          · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
          · intro hd
            have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd
            omega
        · left
          have : E = K := by omega
          exact cf_Z0 _ _ _ (by norm_num) (this ▸ h2K)
      rcases hb0 with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl hterm, sum_lt_eq (N + 1) K (by omega), ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have g1 := geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K
    (hq_K K h2K)
  have g2 := geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K
    (hq_pow_K K h2K 2)
  have g3 := geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K
    (hq_pow_K K h2K 3)
  rw [g1, g2, g3]
  ring

lemma cubic_value_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) :
    168 * eps N (CC q (N + 1) (cf q (N + 1) 1) 0)
      = hq q * (-104 * (((N : ZMod q) + 1) * N) * K
        - 24 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
    · intro hd; have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd; omega
  rw [eps_CC, triple_sum N K (N + 1) _ hb h2K hm1 hm hbig]
  set M : ZMod q := ((N : ZMod q) + 1) * N with hMdef
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = (if e < e' ∧ e < K then (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1)) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq_even (q := q) e e' ν0 N h.1 hν
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      rw [val]
      linear_combination (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 * cf q (N + 1) 1 e'
          * (hq q ^ e' * hq q)) * hLam
        + (-6 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * (hq q ^ e) ^ 2
          * Lam q N e e') * hts
    · ring
  have hsum6 : 6 * ∑ e ∈ Finset.range (N + 1 + 1), ∑ e' ∈ Finset.range (N + 1 + 1),
      (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = ∑ e' ∈ Finset.range (N + 1 + 1),
          (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1))
          * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, hval]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e' _
    rw [← sum_lt_eq (N + 1) (min e' K) (by omega)]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e < e' ∧ e < K
    · rw [if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg (by omega)]
  have hS := S_closed (q := q) (N + 1) K hKL
  have hSK : 21 * ∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 = 0 := by
    rw [hS K le_rfl, hq_K K h2K]; norm_num
  have hcub : ∀ e' ∈ Finset.range (N + 1 + 1),
      84 * ((cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1))
        * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      = if e' < K then hq q * (-2 * M * (52 - 10 * 2 ^ e' - 98 * hq q ^ e'
          + 80 * (hq q ^ 2) ^ e' - 24 * (hq q ^ 3) ^ e') + M ^ 2 * (-10 * hq q ^ e'
          + 52 * (hq q ^ 2) ^ e' - 98 * (hq q ^ 3) ^ e' + 80 * (hq q ^ 4) ^ e'
          - 24 * (hq q ^ 5) ^ e')) else 0 := by
    intro e' he'
    split_ifs with hlt
    · rw [min_eq_left hlt.le]
      obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hP := Psi_low_even (q := q) e' J N hJ
      have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have key := cub_point (∑ e ∈ Finset.range e', cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        (PsiE q e' (N + 1)) (cf q (N + 1) 1 e') (hq q) (2 ^ e') (hq q ^ e') M
        (hS e' hlt.le) (by rw [hMdef]; linear_combination hP) (cf_one _ _ (by omega)) hts
      linear_combination key
    · rw [min_eq_right (by omega)]
      linear_combination (4 * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1))) * hSK
  have h84 := Finset.sum_congr rfl hcub
  rw [← Finset.mul_sum, sum_lt_eq (N + 1) K (by omega)] at h84
  have hgeo : ∑ e' ∈ Finset.range K, hq q * (-2 * M * (52 - 10 * 2 ^ e' - 98 * hq q ^ e'
          + 80 * (hq q ^ 2) ^ e' - 24 * (hq q ^ 3) ^ e') + M ^ 2 * (-10 * hq q ^ e'
          + 52 * (hq q ^ 2) ^ e' - 98 * (hq q ^ 3) ^ e' + 80 * (hq q ^ 4) ^ e'
          - 24 * (hq q ^ 5) ^ e'))
      = hq q * (-104 * M * K - 24 * M ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have g0 := geom_zero (2 : ZMod q) (by simpa using two_pow_ne_one hq11 1 le_rfl (by norm_num))
      K h2K
    have g1 := geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K
      (hq_K K h2K)
    have g2 := geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 2)
    have g3 := geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 3)
    have g4 := geom_zero (hq q ^ 4) (hq_pow_ne_one hq11 4 (by norm_num) (by norm_num)) K
      (hq_pow_K K h2K 4)
    rw [g0, g1, g2, g3, g4]
    ring
  linear_combination 84 * hsum6 + h84 + hgeo

lemma X3_value_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) :
    168 * eps N (Wsol q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) 0)
      = -(10 * (((N : ZMod q) + 1) * N) * K
        + 12 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hP := pairs_value_even hq11 N K hK1 hKN hKN' h2K hKL
  have hC := cubic_value_even hq11 N K hK1 hKN hKN' h2K hKL
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 3)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm
  rw [Wsol, eps_add, eps_add, eps_two_mul, hY]
  linear_combination 168 * hP + hC
    + (42 * (((N : ZMod q) + 1) * N) * K * (2 * hq q + 1) - 52 * (((N : ZMod q) + 1) * N) * K
      - 12 * (((N : ZMod q) + 1) * N) ^ 2 * ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e) * two_mul_hq q

end final_even

/-- Theorem C, even index `n = 2m`. -/
theorem satzC_even (m q : ℕ) (hm : 1 ≤ m) (hqp : q.Prime) (hq11 : 11 ≤ q)
    (hdiv : q ∣ 2 ^ (padicValNat 2 m + 1) - 1) (hKq : ¬ q ∣ padicValNat 2 m + 1)
    (h0 : (2 * m) % q ≠ 0) (h1 : (2 * m) % q ≠ 1)
    (h31 : q = 31 → (2 * m) % 31 ≠ 8 ∧ (2 * m) % 31 ≠ 24) :
    ¬ (q : ℤ) ∣ (P (2 * m)).content := by
  haveI : Fact q.Prime := ⟨hqp⟩
  haveI : Fact (q % 2 = 1) := ⟨Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))⟩
  intro hc
  set K := padicValNat 2 m + 1 with hKdef
  have hm0 : m ≠ 0 := by omega
  have hN1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hKN : 2 ^ K ∣ 2 * m - 1 + 1 := by
    rw [hN1, hKdef, pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 pow_padicValNat_dvd
  have hKN' : ¬ 2 ^ (K + 1) ∣ 2 * m - 1 + 1 := by
    rw [hN1, hKdef, pow_succ, mul_comm]
    intro h
    exact pow_succ_padicValNat_not_dvd hm0 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h)
  have h2K : (2 : ZMod q) ^ K = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ K - 1) q).mpr hdiv
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hK1 : 1 ≤ K := by omega
  have hKL : K ≤ 2 * m - 1 + 1 := by
    have := Nat.le_of_dvd (by omega) hKN
    have := lt_two_pow' K
    omega
  have hz := coeff3_zero (by omega) (2 * m) hc
  rw [← hN1, coeff3_eq (2 * m - 1)] at hz
  have hX := X3_value_even hq11 (2 * m - 1) K hK1 hKN hKN' h2K hKL
  rw [hz, mul_zero] at hX
  have hNc : ((2 * m - 1 : ℕ) : ZMod q) + 1 = ((2 * m : ℕ) : ZMod q) := by
    rw [← hN1]; push_cast; ring
  have hn : ((2 * m - 1 : ℕ) : ZMod q) + 1 ≠ 0 := by
    rw [hNc]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h0 (Nat.mod_eq_zero_of_dvd h)
  have hN : ((2 * m - 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h2 := Nat.add_mod (2 * m - 1) 1 q
    rw [hN1, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 < q)] at h2
    exact h1 h2
  have hK0 : (K : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hKq
  have hM0 : (((2 * m - 1 : ℕ) : ZMod q) + 1) * ((2 * m - 1 : ℕ) : ZMod q) ≠ 0 := mul_ne_zero hn hN
  by_cases hq31 : q = 31
  · subst hq31
    have hG : ∑ e ∈ Finset.range K, (hq 31 ^ 5) ^ e = K := by
      rw [hq31_pow5]; simp
    rw [hG] at hX
    have h5 : 5 + 6 * ((((2 * m - 1 : ℕ) : ZMod 31) + 1) * ((2 * m - 1 : ℕ) : ZMod 31)) = 0 := by
      have h' : (2 * ((((2 * m - 1 : ℕ) : ZMod 31) + 1) * ((2 * m - 1 : ℕ) : ZMod 31)) * K)
          * (5 + 6 * ((((2 * m - 1 : ℕ) : ZMod 31) + 1) * ((2 * m - 1 : ℕ) : ZMod 31))) = 0 := by
        linear_combination hX
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero_31 hM0) hK0)
      · exact h
    have hr := res31 ((2 * m : ℕ) : ZMod 31)
      (by rw [← hNc]; linear_combination h5)
    have hv := ZMod.val_natCast 31 (2 * m)
    have v8 : (8 : ZMod 31).val = 8 := rfl
    have v24 : (24 : ZMod 31).val = 24 := rfl
    rcases hr with h | h <;> rw [h] at hv
    · exact (h31 rfl).1 (by rw [← hv, v8])
    · exact (h31 rfl).2 (by rw [← hv, v24])
  · have hG : ∑ e ∈ Finset.range K, (hq q ^ 5) ^ e = 0 := by
      apply geom_zero _ _ K (hq_pow_K K h2K 5)
      intro h5
      have h25 : (2 : ZMod q) ^ 5 = 1 := by
        have := congrArg (fun y => (2 : ZMod q) ^ 5 * y) h5
        simp only [← mul_pow, two_mul_hq, one_pow, mul_one] at this
        exact this.symm
      have hd := dvd_of_two_pow_eq_one 5 h25
      norm_num at hd
      exact hq31 ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hd)
    rw [hG] at hX
    have h10 : (10 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((10 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    have h' : (10 : ZMod q) * ((((2 * m - 1 : ℕ) : ZMod q) + 1) * ((2 * m - 1 : ℕ) : ZMod q)) * K
        = 0 := by
      linear_combination hX
    exact mul_ne_zero (mul_ne_zero h10 hM0) hK0 h'

end OMA.ZC

-- Part C6e
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Corollary C2 (q = 7), even index. -/

section c2_even

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- Pairs without evaluating the level sums (even index `n = N + 1`). -/
lemma pairs_sum_even [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) :
    2 * eps N (ZZ q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = (((N : ZMod q) + 1) * N) * hq q ^ 2 * ∑ E ∈ Finset.range K,
          (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  rw [eps_ZZ N (N + 1) _ _ (fun E hE => cf_Z0 _ _ _ (by norm_num) hE)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm, Finset.mul_sum]
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hterm : ∀ E ∈ Finset.range (N + 1 + 1),
      2 * (cf q (N + 1) 1 E * cf q (N + 1) 2 E * hq q ^ (E + E + 1)
        * eps N (Oe q E * Oe q E * Pi q E))
      = if E < K then (((N : ZMod q) + 1) * N) * hq q ^ 2
          * (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E) else 0 := by
    intro E hE
    have hEL : E ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hE)
    split_ifs with hlt
    · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
      have he : eps N (Oe q E * Oe q E * Pi q E) = (x : ZMod q) * (2 ^ (E + 1) * x - 1) := by
        rw [show N = 2 ^ (E + 1) * x - 1 by omega]; exact eps_diag_even E x hx1
      have hts : (2 : ZMod q) ^ E * hq q ^ E = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      have hNc : (N : ZMod q) + 1 = 2 * 2 ^ E * x := by
        have := congrArg (fun k : ℕ => (k : ZMod q)) hx
        push_cast at this; rw [this]; ring
      have hM : ((N : ZMod q) + 1) * N = (2 * 2 ^ E * x) * (2 * 2 ^ E * x - 1) := by
        rw [hNc, show (N : ZMod q) = 2 * 2 ^ E * x - 1 by linear_combination hNc]
      have key := pair_point_even (cf q (N + 1) 1 E) (cf q (N + 1) 2 E) (hq q) (2 ^ E)
        (hq q ^ E) (x : ZMod q) _ (cf_one _ _ hEL) (cf_two _ _ hEL) hM hts (two_mul_hq q)
      rw [he]
      linear_combination key
    · have hb0 : cf q (N + 1) 1 E = 0 ∨ eps N (Oe q E * Oe q E * Pi q E) = 0 := by
        rcases Nat.lt_or_ge K E with h | h
        · right
          apply eps_diag_zero
          · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
          · intro hd
            have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd
            omega
        · left
          have : E = K := by omega
          exact cf_Z0 _ _ _ (by norm_num) (this ▸ h2K)
      rcases hb0 with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl hterm, sum_lt_eq (N + 1) K (by omega), ← Finset.mul_sum]

/-- The triple part when `n (n - 1) = 0` (even index `n = N + 1`). -/
lemma cubic_M0_even [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    2 * eps N (CC q (N + 1) (cf q (N + 1) 1) 0)
      = hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0 := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
    · intro hd; have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd; omega
  rw [eps_CC, triple_sum N K (N + 1) _ hb h2K hm1 hm hbig]
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = (if e < e' ∧ e < K then (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1)) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq_even (q := q) e e' ν0 N h.1 hν
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      rw [val]
      linear_combination (cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 * cf q (N + 1) 1 e'
          * (hq q ^ e' * hq q)) * hLam
        + (-6 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * (hq q ^ e) ^ 2
          * Lam q N e e') * hts
    · ring
  have hsum6 : 6 * ∑ e ∈ Finset.range (N + 1 + 1), ∑ e' ∈ Finset.range (N + 1 + 1),
      (if e < e' ∧ e < K then val q (cf q (N + 1) 1) N e e' else 0)
      = ∑ e' ∈ Finset.range (N + 1 + 1),
          (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1))
          * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, hval]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e' _
    rw [← sum_lt_eq (N + 1) (min e' K) (by omega)]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e < e' ∧ e < K
    · rw [if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg (by omega)]
  have hterm : ∀ e' ∈ Finset.range (N + 1 + 1),
      (cf q (N + 1) 1 e' * (hq q ^ e' * hq q) * PsiE q e' (N + 1))
        * ∑ e ∈ Finset.range (min e' K), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3
      = hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * (if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0) := by
    intro e' he'
    have he'L : e' ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he')
    have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    split_ifs with hle
    · rw [min_eq_right hle, cf_one _ _ he'L]
      linear_combination (-(hq q) * PsiE q e' (N + 1)
        * ∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3) * hts
    · obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hP := Psi_low_even (q := q) e' J N hJ
      have h4 : 4 * PsiE q e' (N + 1) = 0 := by
        linear_combination hP + ((((N : ZMod q) + 1) * N) * hq q ^ e' - 2 * 2 ^ e') * hM0
      have hPsi : PsiE q e' (N + 1) = 0 := by
        linear_combination hq q ^ 2 * h4 - PsiE q e' (N + 1) * (1 + 2 * hq q) * two_mul_hq q
      rw [hPsi]; ring
  have h2 := Finset.sum_congr rfl hterm
  rw [← Finset.mul_sum] at h2
  linear_combination hsum6 + h2

/-- `2 [X^3]` when `n (n - 1) = 0` (even index `n = N + 1`). -/
lemma X3_M0_even [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    2 * eps N (Wsol q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) 0)
      = hq q * (∑ e ∈ Finset.range K, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
        * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0 := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hP := pairs_sum_even N K hK1 hKN hKN' h2K hKL
  have hC := cubic_M0_even N K hK1 hKN hKN' h2K hKL hM0
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 3)
    (fun E hE => cf_Z0 _ _ _ (by norm_num) hE) hm1 hm
  rw [Wsol, eps_add, eps_add, eps_two_mul, hY]
  linear_combination 2 * hP + hC + 2 * hq q ^ 2 * (∑ E ∈ Finset.range K,
    (1 - 4 * hq q ^ E + 5 * (hq q ^ 2) ^ E - 2 * (hq q ^ 3) ^ E)) * hM0

end c2_even

/-- Corollary C2, even index `n = 2m`. -/
theorem satzC2_even (m : ℕ) (hm : 1 ≤ m) (hdiv : 7 ∣ 2 ^ (padicValNat 2 m + 1) - 1)
    (hK7 : ¬ 7 ∣ padicValNat 2 m + 1) (hr : (2 * m) % 7 = 0 ∨ (2 * m) % 7 = 1)
    (hD : (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m - Z : ℕ) : ZMod 7) *
        (((2 * m - Z : ℕ) : ZMod 7) - 1) * (2 * ((2 * m - Z : ℕ) : ZMod 7) - 1) else 0) ≠ 0) :
    ¬ (7 : ℤ) ∣ (P (2 * m)).content := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (7 % 2 = 1) := ⟨rfl⟩
  intro hc
  set K := padicValNat 2 m + 1 with hKdef
  have hm0 : m ≠ 0 := by omega
  have hN1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hKN : 2 ^ K ∣ 2 * m - 1 + 1 := by
    rw [hN1, hKdef, pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 pow_padicValNat_dvd
  have hKN' : ¬ 2 ^ (K + 1) ∣ 2 * m - 1 + 1 := by
    rw [hN1, hKdef, pow_succ, mul_comm]
    intro h
    exact pow_succ_padicValNat_not_dvd hm0 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h)
  have h2K : (2 : ZMod 7) ^ K = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ K - 1) 7).mpr hdiv
    rw [Nat.cast_sub Nat.one_le_two_pow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hK1 : 1 ≤ K := by omega
  have hKL : K ≤ 2 * m - 1 + 1 := by
    have := Nat.le_of_dvd (by omega) hKN
    have := lt_two_pow' K
    omega
  have hvN : padicValNat 2 (2 * m - 1 + 1) = K := by
    rw [hN1, padicValNat.mul (by norm_num) hm0, padicValNat_self, hKdef]; omega
  have hNc : ((2 * m - 1 : ℕ) : ZMod 7) + 1 = ((2 * m : ℕ) : ZMod 7) := by
    rw [← hN1]; push_cast; ring
  have hM0 : (((2 * m - 1 : ℕ) : ZMod 7) + 1) * ((2 * m - 1 : ℕ) : ZMod 7) = 0 := by
    rcases hr with h | h
    · have h' : ((2 * m : ℕ) : ZMod 7) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      rw [hNc, h', zero_mul]
    · have h' : ((2 * m - 1 : ℕ) : ZMod 7) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by omega))
      rw [h', mul_zero]
  have hz := coeff3_zero (by norm_num) (2 * m) hc
  rw [← hN1, coeff3_eq (2 * m - 1)] at hz
  have hX := X3_M0_even (2 * m - 1) K hK1 hKN hKN' h2K hKL hM0
  rw [hz, mul_zero] at hX
  have hS := S7_K (2 * m - 1 + 1) K (three_dvd_of_two_pow K h2K) hKL
  have hKq : hq 7 ^ K = 1 := hq_K K h2K
  have hT := digit_swap (q := 7) (2 * m - 1 + 1) (2 * m - 1 + 1) K le_rfl (by omega) hvN hKq (phi0 7)
  unfold PsiE at hX
  rw [hS, hT] at hX
  have hDeq : (∑ Z ∈ Finset.range (2 * m - 1 + 1), if K < padicValNat 2 Z then
      ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * phi0 7 (2 * m - 1 + 1 - Z) else 0)
      = ∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
        ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m - Z : ℕ) : ZMod 7) *
          (((2 * m - Z : ℕ) : ZMod 7) - 1) * (2 * ((2 * m - Z : ℕ) : ZMod 7) - 1) else 0 := by
    rw [hN1]
    apply Finset.sum_congr rfl
    intro Z _
    split_ifs
    · rw [phi0]; ring
    · rfl
  rw [hDeq] at hX
  have h4 : hq 7 ≠ 0 := hq7_ne
  have hK0 : (K : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hK7
  have hprod := mul_ne_zero (mul_ne_zero h4 hK0) hD
  exact hprod (by linear_combination -hX)

end OMA.ZC

theorem OMA.solution : OMA.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm hdiv hK hr hD
  exact OMA.ZC.satzC2_even m hm hdiv hK hr hD
