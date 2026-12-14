import OMAReductions.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step H2 of reduction oeis-a347928.R1.H3.R1.H2.R1.H2.R1 (A347928): Corollary C4', index n = 2 * m.
-- Credit: @MK-Henry
-- Claim: let n = 2 * m, K = v2(m) + 1, q a prime with 11 <= q, q not 31 or 127, q | 2^K - 1, q not dividing K,
-- n = 0 or 1 modulo q, and D(n) = sum over 0 < Z < 2m with v2(Z) > K of (2^(-v2(Z)) - 1) phi(n - Z) non-zero in
-- Z/q, phi(t) = t (t - 1) (2t - 1). Then q does not divide the content of P(n).
-- Proof. Infrastructure of Theorem C (steps R1.H4.R1.H2.R1.H1 and R1.H3.R1.H2.R1.H1): the refinement V of P(n) with
-- one variable per 2-adic level and the curve a_j = -(1+X)^((2^j - 1) mod q), now in F_q[X]/(X^5), on which q | content
-- forces the X^4-coefficient to vanish. The fourth-order coefficient series is solved explicitly (singles, pairs,
-- trilinear triples, quartic terms). Since n (n - 1) = 0 in Z/q, singles and pairs vanish and the triples give
-- +3 K/2 times the level sum S = sum_(e' >= K) (2^(-e') - 1) Psi(e'), Psi(e') the digit sum of phi(n - Z) over
-- v2(Z) = e'. Quartic terms: each bracket lies in H + R(w) H (closed forms U, V of Lemma 8), so the parity rule
-- leaves {e,e,e,e} and {e,e,x,y}; a kernel lemma makes 2^(e+1) times their value independent of e (pair lemma).
-- All values with levels below K are multiples of n (n - 1) and vanish; levels x < K < y give, after the geometric
-- sums S_x = sum_(e<x) 8^(-e) (1 - 2^e)^2 with sum_(x<K) (1 - 2^x) S_x = 52 K / 21 and a 4^(-x) part that vanishes
-- for q not 31, -13 K / 7 times S. Altogether 14 * 6 [X^4] = -5 K D(n), non-zero under the hypotheses.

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

-- Part Q1
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order: the equation, the trilinear cubic solution, the closed forms `U`, `V`
(Lemma 8 of the paper) and the quartic bracket. -/

section alg4

variable {R : Type} [CommRing R]

/-- `U_e` of Lemma 8 (paper normalisation), `c = 2^e`, `ρ = R(w^(2c))`, `r = R(w)`. -/
def Uform (h c ρ r : R) : R :=
  h * (2 * c - 1) * (4 * c - 1) * (6 * c - 1) + 12 * c * (4 * c - 1) * (6 * c - 1) * ρ
    + 120 * c ^ 2 * (6 * c - 1) * ρ ^ 2 + 480 * c ^ 3 * ρ ^ 3
    - r * ((44 * c ^ 2 + 1) + 240 * c ^ 2 * ρ + 240 * c ^ 2 * ρ ^ 2)

/-- `V_e` of Lemma 8, `s = (4c^2 - 1)/3`. -/
def Vform (h c ρ r s : R) : R :=
  h * ((2 * c - 1) ^ 2 + s + 8 * (2 * c - 1) * c * ρ + 16 * c ^ 2 * (2 * ρ ^ 2 + ρ)
    - r * (8 * c + 16 * c * ρ))

/-- Six times the quartic bracket, in terms of `U, V, Π_ν, Π_a, Π_b, Π_c, Σ_ν, Σ_b`. -/
def B6form (h U V Pn Pa Pb Pc Sn Sb : R) : R :=
  U + 3 * h * V * (5 * (Pa - Pn) + (Pc - Pn))
    + 6 * Pn * ((Pb - Pn) * (Pa - Pn) - h * (Pb - Pn) ^ 2 + h ^ 2 * (Pa - Pn) * (Pc - Pn)
      + h * (Sb - Sn))

lemma Uform_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h c ρ r : R) :
    f (Uform h c ρ r) = Uform (f h) (f c) (f ρ) (f r) := by
  simp only [Uform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

lemma Vform_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (h c ρ r s : R) :
    f (Vform h c ρ r s) = Vform (f h) (f c) (f ρ) (f r) (f s) := by
  simp only [Vform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

lemma B6form_map {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (h U V Pn Pa Pb Pc Sn Sb : R) :
    f (B6form h U V Pn Pa Pb Pc Sn Sb)
      = B6form (f h) (f U) (f V) (f Pn) (f Pa) (f Pb) (f Pc) (f Sn) (f Sb) := by
  simp only [B6form, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

lemma V_succ_alg (R0 E1 r c h s : R) (hR : R0 ^ 2 = E1 * (1 + 2 * R0)) (h2 : 2 * h = 1) :
    Vform h (2 * c) r R0 (1 + 4 * s) = 4 * Vform h c r E1 s
      + 2 * (1 - 2 * R0 + 4 * E1) * ((2 * c - 1) - 2 * E1 + 4 * c * r) + (1 - 2 * R0 + 4 * E1) ^ 2 := by
  unfold Vform
  linear_combination (-4) * hR + (32*E1*c*r + 16*E1*c - 16*R0*c*r - 8*R0*c + 8*c*r + 4*c - 1) * h2

lemma U_succ_alg (R0 E1 r c h s : R) (hR : R0 ^ 2 = E1 * (1 + 2 * R0)) (h3 : 3 * s = 4 * c ^ 2 - 1)
    (h2 : 2 * h = 1) :
    Uform h (2 * c) r R0 = 8 * Uform h c r E1
      + (1 - 2 * R0 + 4 * E1) * (9 * h * ((1 - 2 * R0 + 4 * E1) + 2 * ((2 * c - 1) - 2 * E1 + 4 * c * r)) ^ 2
        + 3 * (1 - 2 * R0 + 4 * E1) ^ 2 + 12 * (s - 4 * (E1 + E1 ^ 2) + 16 * c ^ 2 * (r + r ^ 2))) := by
  unfold Uform
  linear_combination (-96*E1 + 72*R0*h + 24*R0 - 576*c*h*r - 288*c*h + 36*h - 36) * hR
    + (-16*E1 + 8*R0 - 4) * h3 + (-1152*E1*c^2*r^2 - 1152*E1*c^2*r - 288*E1*c^2 + 576*R0*c^2*r^2
    + 576*R0*c^2*r + 144*R0*c^2 - 9*R0 - 288*c^2*r^2 - 288*c^2*r + 16*c^2 + 72*c*r - 1) * h2

lemma U_zero_alg (R0 E1 h : R) (hR : R0 ^ 2 = E1 * (1 + 2 * R0)) (h2 : 2 * h = 1) :
    Uform h 1 E1 R0 = 15 * h * (1 - 2 * R0 + 4 * E1) ^ 3 := by
  unfold Uform
  linear_combination (-480*E1*h + 120*R0*h - 180*h) * hR + (-480*E1^3 + 240*E1^2*R0 - 600*E1^2
    + 240*E1*R0 - 180*E1 + 45*R0) * h2

lemma V_zero_alg (R0 E1 h : R) (hR : R0 ^ 2 = E1 * (1 + 2 * R0)) (h2 : 2 * h = 1) :
    Vform h 1 E1 R0 1 = (1 - 2 * R0 + 4 * E1) ^ 2 := by
  unfold Vform
  linear_combination (-4) * hR + (16*E1^2 - 8*E1*R0 + 12*E1 - 4*R0 + 1) * h2

lemma B6_succ_alg (P pn pa pb pc sn sb U V h : R) (h2 : 2 * h = 1) :
    B6form h (8 * U + P * (9 * h * (P + 2 * pn) ^ 2 + 3 * P ^ 2 + 12 * sn)) (4 * V + 2 * P * pn + P ^ 2)
      (P + 2 * pn) (P + 2 * pa) (P + 2 * pb) (P + 2 * pc) (P ^ 2 + 4 * sn) (P ^ 2 + 4 * sb)
    = 8 * B6form h U V pn pa pb pc sn sb + 6 * P * (((P + 2 * pb) * (P + 2 * pa) - h * (P + 2 * pb) ^ 2
      + h * (P ^ 2 + 4 * sb)) + h ^ 2 * (P + 2 * pa) * (P + 2 * pc)) := by
  unfold B6form
  linear_combination (-3*P^3*h + 3*P^3 - 6*P^2*h*pa - 6*P^2*h*pc + 12*P^2*pa + 12*P^2*pb
    - 12*P*h*pa*pn - 12*P*h*pc*pn + 12*P*h*pn^2 + 24*P*pa*pn + 24*P*pb*pn - 24*P*pn^2 - 12*P*sn) * h2

lemma B6_zero_alg (P pa pb pc sb h : R) (h2 : 2 * h = 1) :
    B6form h (15 * h * P ^ 3) (P ^ 2) P pa pb pc (P ^ 2) sb
      = 6 * P * ((pb * pa - h * pb ^ 2 + h * sb) + h ^ 2 * pa * pc) := by
  unfold B6form
  linear_combination (3*P^3*h - 6*P^3 - 3*P^2*h*pa - 3*P^2*h*pc + 6*P^2*pa + 6*P^2*pb) * h2

end alg4

section order4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma Gs_four_eq (a : ℕ → Polynomial (ZMod q)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop q (fun j => Gs q a j 4) j = PowerSeries.C (2 * (a j).coeff 4) * PowerSeries.X
      + PowerSeries.C 2 * (Gs q a j 1 * Gs q a j 3) + Gs q a j 2 * Gs q a j 2 := by
  have h := Gs_eq a j 4
  have e0 : (4 : ℕ) - 0 = 4 := rfl
  have e1 : (4 : ℕ) - 1 = 3 := rfl
  have e2 : (4 : ℕ) - 2 = 2 := rfl
  have e3 : (4 : ℕ) - 3 = 1 := rfl
  have e4 : (4 : ℕ) - 4 = 0 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2, e3, e4,
    Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

/-- One triple term of the trilinear cubic solution. -/
noncomputable def Cq3 (q : ℕ) (b b' b'' : ℕ → ZMod q) (j E E' E'' : ℕ) : SF q :=
  if j ≤ E ∧ j ≤ E' ∧ j ≤ E'' then
    PowerSeries.C (b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' - 3 * j + 1))
      * Oe q (E - j) * Oe q (E' - j) * Oe q (E'' - j) * Bf q (min (min E E') E'' - j) (min E E' - j)
  else 0

noncomputable def CC3 (q : ℕ) (L : ℕ) (b b' b'' : ℕ → ZMod q) (j : ℕ) : SF q :=
  ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
    Cq3 q b b' b'' j E E' E''

lemma Cq3_step [Fact q.Prime] (b b' b'' : ℕ → ZMod q) (j E E' E'' : ℕ) :
    2 * Cq3 q b b' b'' j E E' E'' - (PowerSeries.expand 2 two_ne_zero) (Cq3 q b b' b'' (j + 1) E E' E'')
      = 2 * Ps q * (Yt q b'' j E'' * Zq q b b' j E E') := by
  unfold Cq3 Zq Yt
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
      linear_combination (PowerSeries.C (b (j + 1 + d)) * PowerSeries.C (b' (j + 1 + d'))
        * PowerSeries.C (b'' (j + 1 + d'')) * PowerSeries.C (hq q) ^ (d + d' + d'' + 1)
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

lemma CC3_step [Fact q.Prime] (L : ℕ) (b b' b'' : ℕ → ZMod q) (j : ℕ) :
    2 * CC3 q L b b' b'' j - (PowerSeries.expand 2 two_ne_zero) (CC3 q L b b' b'' (j + 1))
      = 2 * Ps q * (Ysol q L b'' j * ZZ q L b b' j) := by
  have hR : Ysol q L b'' j * ZZ q L b b' j = ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1),
      ∑ E'' ∈ Finset.range (L + 1), Yt q b'' j E'' * Zq q b b' j E E' := by
    rw [ZZ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E' _
    rw [Ysol, Finset.sum_mul]
  rw [hR, CC3, CC3]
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
  exact Cq3_step b b' b'' j E E' E''

/-- `U_ν` (paper normalisation, `= 6 U'`). -/
noncomputable def UU (q : ℕ) (ν : ℕ) : SF q :=
  Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ ν) (ExR q (ν + 1)) (Rs q)

noncomputable def VV (q : ℕ) (ν : ℕ) : SF q :=
  Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ ν) (ExR q (ν + 1)) (Rs q) (PowerSeries.C (sgv q ν))

lemma expand_two_pow (ν : ℕ) :
    PowerSeries.expand 2 two_ne_zero ((2 : SF q) ^ ν) = 2 ^ ν := by
  rw [map_pow, map_ofNat]

lemma expand_Pi (ν : ℕ) : PowerSeries.expand 2 two_ne_zero (Pi q ν)
    = (2 * 2 ^ ν - 1) - 2 * ExR q 1 + 4 * 2 ^ ν * ExR q (ν + 1 + 1) := by
  simp only [Pi, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, ExR_succ, expand_Rs]
  ring

lemma expand_Sg (ν : ℕ) : PowerSeries.expand 2 two_ne_zero (Sg q ν)
    = PowerSeries.C (sgv q ν) - 4 * (ExR q 1 + ExR q 1 ^ 2)
      + 16 * (2 ^ ν) ^ 2 * (ExR q (ν + 1 + 1) + ExR q (ν + 1 + 1) ^ 2) := by
  simp only [Sg, Ts, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, ExR_succ,
    PowerSeries.expand_C, expand_Rs]
  rw [four_pow_SF]
  ring

lemma C_sgv_succ (ν : ℕ) : PowerSeries.C (sgv q (ν + 1)) = 1 + 4 * PowerSeries.C (sgv q ν) := by
  rw [sgv_succ, map_add, map_mul, map_one, map_ofNat]

lemma three_C_sgv (ν : ℕ) : 3 * PowerSeries.C (sgv q ν) = 4 * ((2 : SF q) ^ ν) ^ 2 - 1 := by
  have h := congrArg (PowerSeries.C (R := ZMod q)) (three_sgv (q := q) ν)
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one] at h
  rw [h, four_pow_SF]
  ring

lemma VV_succ [Fact q.Prime] (ν : ℕ) : VV q (ν + 1) = 4 * PowerSeries.expand 2 two_ne_zero (VV q ν)
    + 2 * Ps q * PowerSeries.expand 2 two_ne_zero (Pi q ν) + Ps q ^ 2 := by
  have key := V_succ_alg (Rs q) (ExR q 1) (ExR q (ν + 1 + 1)) ((2 : SF q) ^ ν)
    (PowerSeries.C (hq q)) (PowerSeries.C (sgv q ν)) Rs_sq C_two_hq
  simp only [VV, Vform_map, expand_C', expand_two_pow, ExR_succ, expand_Rs, expand_Pi, Ps_eq,
    C_sgv_succ]
  unfold Vform at key ⊢
  linear_combination key

lemma UU_succ [Fact q.Prime] (ν : ℕ) : UU q (ν + 1) = 8 * PowerSeries.expand 2 two_ne_zero (UU q ν)
    + Ps q * (9 * PowerSeries.C (hq q) * (Ps q + 2 * PowerSeries.expand 2 two_ne_zero (Pi q ν)) ^ 2
      + 3 * Ps q ^ 2 + 12 * PowerSeries.expand 2 two_ne_zero (Sg q ν)) := by
  have key := U_succ_alg (Rs q) (ExR q 1) (ExR q (ν + 1 + 1)) ((2 : SF q) ^ ν)
    (PowerSeries.C (hq q)) (PowerSeries.C (sgv q ν)) Rs_sq (three_C_sgv ν) C_two_hq
  simp only [UU, Uform_map, expand_C', expand_two_pow, ExR_succ, expand_Rs, expand_Pi, expand_Sg,
    Ps_eq]
  unfold Uform at key ⊢
  linear_combination key

lemma UU_zero [Fact q.Prime] : UU q 0 = 15 * PowerSeries.C (hq q) * Ps q ^ 3 := by
  have key := U_zero_alg (Rs q) (ExR q 1) (PowerSeries.C (hq q)) Rs_sq C_two_hq
  rw [UU, pow_zero, zero_add, Ps_eq]
  unfold Uform at key ⊢
  linear_combination key

lemma VV_zero [Fact q.Prime] : VV q 0 = Ps q ^ 2 := by
  have key := V_zero_alg (Rs q) (ExR q 1) (PowerSeries.C (hq q)) Rs_sq C_two_hq
  rw [VV, pow_zero, zero_add, sgv_zero, map_one, Ps_eq]
  unfold Vform at key ⊢
  linear_combination key

/-- Six times the quartic bracket `C(τ)` for a tuple with minimum `ν`, `μ₁₂ = a`, `ν₁₂₃ = b`,
`μ₃₄ = c` (all relative to the current level). -/
noncomputable def B6 (q : ℕ) (ν a b c : ℕ) : SF q :=
  B6form (PowerSeries.C (hq q)) (UU q ν) (VV q ν) (Pi q ν) (Pi q a) (Pi q b) (Pi q c) (Sg q ν) (Sg q b)

lemma B6_zero [Fact q.Prime] (a b c : ℕ) :
    B6 q 0 a b c = 6 * Ps q * (Bf q b a + PowerSeries.C (hq q) ^ 2 * Pi q a * Pi q c) := by
  rw [B6, UU_zero, VV_zero, Pi_zero, Sg_zero, Bf]
  have key := B6_zero_alg (Ps q) (Pi q a) (Pi q b) (Pi q c) (Sg q b) (PowerSeries.C (hq q)) C_two_hq
  unfold B6form at key ⊢
  linear_combination key

lemma B6_succ [Fact q.Prime] (ν a b c : ℕ) :
    B6 q (ν + 1) (a + 1) (b + 1) (c + 1) = 8 * PowerSeries.expand 2 two_ne_zero (B6 q ν a b c)
      + 6 * Ps q * (Bf q (b + 1) (a + 1) + PowerSeries.C (hq q) ^ 2 * Pi q (a + 1) * Pi q (c + 1)) := by
  rw [B6, B6, B6form_map, UU_succ, VV_succ, expand_C', Bf]
  simp only [Pi_succ, Sg_succ]
  have key := B6_succ_alg (Ps q) (PowerSeries.expand 2 two_ne_zero (Pi q ν))
    (PowerSeries.expand 2 two_ne_zero (Pi q a)) (PowerSeries.expand 2 two_ne_zero (Pi q b))
    (PowerSeries.expand 2 two_ne_zero (Pi q c)) (PowerSeries.expand 2 two_ne_zero (Sg q ν))
    (PowerSeries.expand 2 two_ne_zero (Sg q b)) (PowerSeries.expand 2 two_ne_zero (UU q ν))
    (PowerSeries.expand 2 two_ne_zero (VV q ν)) (PowerSeries.C (hq q)) C_two_hq
  unfold B6form at key ⊢
  linear_combination key

/-- One quartic term at level `j`. -/
noncomputable def Dq (q : ℕ) (b : ℕ → ZMod q) (j E1 E2 E3 E4 : ℕ) : SF q :=
  if j ≤ E1 ∧ j ≤ E2 ∧ j ≤ E3 ∧ j ≤ E4 then
    PowerSeries.C (b E1 * b E2 * b E3 * b E4 * hq q ^ (E1 + E2 + E3 + E4 - 4 * j + 1))
      * Oe q (E1 - j) * Oe q (E2 - j) * Oe q (E3 - j) * Oe q (E4 - j)
      * B6 q (min (min (min E1 E2) E3) E4 - j) (min E1 E2 - j) (min (min E1 E2) E3 - j)
          (min E3 E4 - j)
  else 0

lemma Dq_step [Fact q.Prime] (b : ℕ → ZMod q) (j E1 E2 E3 E4 : ℕ) :
    2 * Dq q b j E1 E2 E3 E4 - (PowerSeries.expand 2 two_ne_zero) (Dq q b (j + 1) E1 E2 E3 E4)
      = 6 * Ps q * (2 * (Yt q b j E4 * Cq q b j E1 E2 E3) + Zq q b b j E1 E2 * Zq q b b j E3 E4) := by
  unfold Dq Cq Zq Yt
  by_cases hc : j ≤ E1 ∧ j ≤ E2 ∧ j ≤ E3 ∧ j ≤ E4
  · rw [if_pos hc, if_pos (show j ≤ E1 ∧ j ≤ E2 ∧ j ≤ E3 from ⟨hc.1, hc.2.1, hc.2.2.1⟩),
      if_pos hc.2.2.2, if_pos (show j ≤ E1 ∧ j ≤ E2 from ⟨hc.1, hc.2.1⟩),
      if_pos (show j ≤ E3 ∧ j ≤ E4 from ⟨hc.2.2.1, hc.2.2.2⟩)]
    by_cases hc1 : j + 1 ≤ E1 ∧ j + 1 ≤ E2 ∧ j + 1 ≤ E3 ∧ j + 1 ≤ E4
    · rw [if_pos hc1]
      obtain ⟨d1, rfl⟩ : ∃ d, E1 = j + 1 + d := ⟨E1 - (j + 1), by omega⟩
      obtain ⟨d2, rfl⟩ : ∃ d, E2 = j + 1 + d := ⟨E2 - (j + 1), by omega⟩
      obtain ⟨d3, rfl⟩ : ∃ d, E3 = j + 1 + d := ⟨E3 - (j + 1), by omega⟩
      obtain ⟨d4, rfl⟩ : ∃ d, E4 = j + 1 + d := ⟨E4 - (j + 1), by omega⟩
      rw [show j + 1 + d1 - j = d1 + 1 by omega, show j + 1 + d2 - j = d2 + 1 by omega,
        show j + 1 + d3 - j = d3 + 1 by omega, show j + 1 + d4 - j = d4 + 1 by omega,
        show j + 1 + d1 - (j + 1) = d1 by omega, show j + 1 + d2 - (j + 1) = d2 by omega,
        show j + 1 + d3 - (j + 1) = d3 by omega, show j + 1 + d4 - (j + 1) = d4 by omega,
        show j + 1 + d1 + (j + 1 + d2) + (j + 1 + d3) + (j + 1 + d4) - 4 * j + 1
          = d1 + d2 + d3 + d4 + 5 by omega,
        show j + 1 + d1 + (j + 1 + d2) + (j + 1 + d3) + (j + 1 + d4) - 4 * (j + 1) + 1
          = d1 + d2 + d3 + d4 + 1 by omega,
        show j + 1 + d1 + (j + 1 + d2) + (j + 1 + d3) - 3 * j + 1 = d1 + d2 + d3 + 4 by omega,
        show j + 1 + d1 + (j + 1 + d2) - 2 * j + 1 = d1 + d2 + 3 by omega,
        show j + 1 + d3 + (j + 1 + d4) - 2 * j + 1 = d3 + d4 + 3 by omega,
        show min (min (min (j + 1 + d1) (j + 1 + d2)) (j + 1 + d3)) (j + 1 + d4) - j
          = min (min (min d1 d2) d3) d4 + 1 by omega,
        show min (min (min (j + 1 + d1) (j + 1 + d2)) (j + 1 + d3)) (j + 1 + d4) - (j + 1)
          = min (min (min d1 d2) d3) d4 by omega,
        show min (min (j + 1 + d1) (j + 1 + d2)) (j + 1 + d3) - j = min (min d1 d2) d3 + 1 by omega,
        show min (min (j + 1 + d1) (j + 1 + d2)) (j + 1 + d3) - (j + 1) = min (min d1 d2) d3 by omega,
        show min (j + 1 + d1) (j + 1 + d2) - j = min d1 d2 + 1 by omega,
        show min (j + 1 + d1) (j + 1 + d2) - (j + 1) = min d1 d2 by omega,
        show min (j + 1 + d3) (j + 1 + d4) - j = min d3 d4 + 1 by omega,
        show min (j + 1 + d3) (j + 1 + d4) - (j + 1) = min d3 d4 by omega,
        B6_succ]
      simp only [map_mul, map_add, map_pow, expand_C', Oe_succ]
      linear_combination (PowerSeries.C (b (j + 1 + d1)) * PowerSeries.C (b (j + 1 + d2))
        * PowerSeries.C (b (j + 1 + d3)) * PowerSeries.C (b (j + 1 + d4))
        * PowerSeries.C (hq q) ^ (d1 + d2 + d3 + d4 + 1)
        * Oe q (d1 + 1) * Oe q (d2 + 1) * Oe q (d3 + 1) * Oe q (d4 + 1)
        * ((8 * PowerSeries.C (hq q) ^ 3 + 4 * PowerSeries.C (hq q) ^ 2 + 2 * PowerSeries.C (hq q) + 1)
          * PowerSeries.expand 2 two_ne_zero (B6 q (min (min (min d1 d2) d3) d4) (min d1 d2)
              (min (min d1 d2) d3) (min d3 d4))
          + 6 * PowerSeries.C (hq q) ^ 5 * Ps q * Pi q (min d1 d2 + 1) * Pi q (min d3 d4 + 1)))
        * C_two_hq (q := q)
    · rw [if_neg hc1, map_zero, sub_zero]
      have hm : min (min (min E1 E2) E3) E4 - j = 0 := by omega
      rw [hm, B6_zero,
        show E1 + E2 + E3 + E4 - 4 * j + 1 = (E1 - j) + (E2 - j) + (E3 - j) + (E4 - j) + 1 by omega,
        show E1 + E2 + E3 - 3 * j + 1 = (E1 - j) + (E2 - j) + (E3 - j) + 1 by omega,
        show E1 + E2 - 2 * j + 1 = (E1 - j) + (E2 - j) + 1 by omega,
        show E3 + E4 - 2 * j + 1 = (E3 - j) + (E4 - j) + 1 by omega]
      simp only [map_mul, map_pow, pow_add, pow_one]
      linear_combination (6 * Ps q * PowerSeries.C (b E1) * PowerSeries.C (b E2) * PowerSeries.C (b E3)
        * PowerSeries.C (b E4) * PowerSeries.C (hq q) ^ (E1 - j) * PowerSeries.C (hq q) ^ (E2 - j)
        * PowerSeries.C (hq q) ^ (E3 - j) * PowerSeries.C (hq q) ^ (E4 - j) * PowerSeries.C (hq q)
        * Oe q (E1 - j) * Oe q (E2 - j) * Oe q (E3 - j) * Oe q (E4 - j)
        * PowerSeries.C (hq q) * Pi q (min E1 E2 - j) * Pi q (min E3 E4 - j)) * C_two_hq (q := q)
  · have hc1 : ¬ (j + 1 ≤ E1 ∧ j + 1 ≤ E2 ∧ j + 1 ≤ E3 ∧ j + 1 ≤ E4) := by omega
    rw [if_neg hc, if_neg hc1, map_zero, sub_zero]
    by_cases h1 : j ≤ E1 ∧ j ≤ E2 ∧ j ≤ E3
    · have h4 : ¬ j ≤ E4 := by omega
      simp [h4]
    · by_cases h2 : j ≤ E1 ∧ j ≤ E2
      · have h3 : ¬ (j ≤ E3 ∧ j ≤ E4) := by omega
        simp [h1, h3]
      · simp [h1, h2]

noncomputable def QQ (q : ℕ) (L : ℕ) (b : ℕ → ZMod q) (j : ℕ) : SF q :=
  ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1),
    ∑ E4 ∈ Finset.range (L + 1), Dq q b j E1 E2 E3 E4

lemma QQ_step [Fact q.Prime] (L : ℕ) (b : ℕ → ZMod q) (j : ℕ) :
    2 * QQ q L b j - (PowerSeries.expand 2 two_ne_zero) (QQ q L b (j + 1))
      = 6 * Ps q * (2 * (Ysol q L b j * CC q L b j) + ZZ q L b b j * ZZ q L b b j) := by
  have hA : Ysol q L b j * CC q L b j
      = ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1),
        ∑ E4 ∈ Finset.range (L + 1), Yt q b j E4 * Cq q b j E1 E2 E3 := by
    rw [CC, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E1 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E2 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E3 _ => ?_)
    rw [Ysol, Finset.sum_mul]
  have hB : ZZ q L b b j * ZZ q L b b j
      = ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1),
        ∑ E4 ∈ Finset.range (L + 1), Zq q b b j E1 E2 * Zq q b b j E3 E4 := by
    rw [ZZ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun E1 _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun E2 _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E3 _ => ?_)
    rw [Finset.mul_sum]
  have hR : 2 * (Ysol q L b j * CC q L b j) + ZZ q L b b j * ZZ q L b b j
      = ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1),
        ∑ E4 ∈ Finset.range (L + 1),
          (2 * (Yt q b j E4 * Cq q b j E1 E2 E3) + Zq q b b j E1 E2 * Zq q b b j E3 E4) := by
    rw [hA, hB]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [hR, QQ, QQ]
  simp only [Finset.mul_sum, map_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro E1 _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro E2 _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro E3 _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro E4 _
  exact Dq_step b j E1 E2 E3 E4

/-- Six times the fourth order solution. -/
noncomputable def W4 (q : ℕ) (L : ℕ) (b c d e : ℕ → ZMod q) (j : ℕ) : SF q :=
  6 * Ysol q L e j + 12 * ZZ q L b d j + 6 * ZZ q L c c j + 12 * CC3 q L b c b j
    + 6 * CC3 q L b b c j + QQ q L b j

lemma W4_step [Fact q.Prime] (L : ℕ) (b c d e : ℕ → ZMod q) (he : ∀ j, L < j → e j = 0) (j : ℕ) :
    2 * W4 q L b c d e j - (PowerSeries.expand 2 two_ne_zero) (W4 q L b c d e (j + 1))
      = PowerSeries.C (12 * e j) * Os q
        + 6 * Ps q * (2 * (Ysol q L b j * Wsol q L b c d j) + Zsol q L b c j * Zsol q L b c j) := by
  have hY := Ysol_step L e he j
  have hZ1 := ZZ_step L b d j
  have hZ2 := ZZ_step L c c j
  have hC1 := CC3_step L b c b j
  have hC2 := CC3_step L b b c j
  have hQ := QQ_step L b j
  unfold W4 Wsol Zsol
  simp only [map_add, map_mul, map_ofNat] at hY ⊢
  linear_combination 6 * hY + 12 * hZ1 + 6 * hZ2 + 12 * hC1 + 6 * hC2 + hQ

lemma constantCoeff_Cq3 (b b' b'' : ℕ → ZMod q) (j E E' E'' : ℕ) :
    PowerSeries.constantCoeff (Cq3 q b b' b'' j E E' E'') = 0 := by
  unfold Cq3; split_ifs <;> simp [constantCoeff_Oe]

lemma constantCoeff_Dq (b : ℕ → ZMod q) (j E1 E2 E3 E4 : ℕ) :
    PowerSeries.constantCoeff (Dq q b j E1 E2 E3 E4) = 0 := by
  unfold Dq; split_ifs <;> simp [constantCoeff_Oe]

lemma Lop_C_mul (U : ℕ → SF q) (r : ZMod q) (j : ℕ) :
    Lop q (fun j => PowerSeries.C r * U j) j = PowerSeries.C r * Lop q U j := by
  unfold Lop
  rw [map_mul, expand_C']
  ring

/-- Fourth order: six times the coefficient series is `(1 - X) W4`. -/
lemma Gs_four_sol [Fact q.Prime] (a : ℕ → Polynomial (ZMod q)) (L : ℕ) (b c d e : ℕ → ZMod q)
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (ha2 : ∀ j, (a j).coeff 2 = c j) (ha3 : ∀ j, (a j).coeff 3 = d j) (ha4 : ∀ j, (a j).coeff 4 = e j)
    (hb : ∀ j, L < j → b j = 0) (hc : ∀ j, L < j → c j = 0) (hd : ∀ j, L < j → d j = 0)
    (he : ∀ j, L < j → e j = 0) (j : ℕ) :
    PowerSeries.C 6 * Gs q a j 4 = (1 - PowerSeries.X) * W4 q L b c d e j := by
  refine Lop_unique (fun j => PowerSeries.C 6 * Gs q a j 4)
    (fun j => (1 - PowerSeries.X) * W4 q L b c d e j) ?_ ?_ ?_ j
  · intro j
    have h0 : PowerSeries.constantCoeff (Gs q a j 4) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
    rw [map_mul, h0, mul_zero]
  · intro j
    rw [map_mul]
    simp [W4, ZZ, CC3, QQ, Ysol, constantCoeff_Yt, constantCoeff_Zq, constantCoeff_Cq3,
      constantCoeff_Dq]
  · intro j
    rw [Lop_C_mul (fun j => Gs q a j 4), Gs_four_eq a ha0 j, ha4, Gs_one_sol a L b ha0 ha1 hb j,
      Gs_two_sol a L b c ha0 ha1 ha2 hb hc j, Gs_three_sol a L b c d ha0 ha1 ha2 ha3 hb hc hd j,
      Lop, expand_one_sub_X]
    have h := W4_step L b c d e he j
    have hO := one_sub_X_sq_mul_Os (q := q)
    have hP := one_sub_X_mul_Ps_sq (q := q)
    rw [C_two]
    have h6 : PowerSeries.C (6 : ZMod q) = 6 := map_ofNat _ 6
    have h12 : PowerSeries.C (12 * e j) = 6 * PowerSeries.C (2 * e j) := by
      rw [map_mul, map_mul, map_ofNat, map_ofNat]; ring
    rw [h6]
    rw [h12] at h
    linear_combination (-(1 - (PowerSeries.X : SF q) ^ 2)) * h - 6 * PowerSeries.C (2 * e j) * hO
      - 6 * (2 * Ysol q L b j * Wsol q L b c d j + Zsol q L b c j * Zsol q L b c j) * hP

end order4

section curve5

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

-- The quotient ring F_q[X]/(X^5).

abbrev BB5 (q : ℕ) := Polynomial (ZMod q) ⧸ Ideal.span {(X : Polynomial (ZMod q)) ^ 5}

noncomputable def mkB5 (q : ℕ) : Polynomial (ZMod q) →+* BB5 q := Ideal.Quotient.mk _

noncomputable def uB5 (q : ℕ) : BB5 q := mkB5 q (1 + X)

lemma uB5_powq [hp : Fact q.Prime] (hq5 : 5 ≤ q) : uB5 q ^ q = 1 := by
  have h : (1 + X : Polynomial (ZMod q)) ^ q = 1 + X ^ q := by
    rw [add_pow_char]; simp
  rw [uB5, ← map_pow, h, map_add, map_one]
  have : mkB5 q (X ^ q) = 0 := by
    rw [mkB5, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨X ^ (q - 5), by rw [← pow_add]; congr 1; omega⟩
  rw [this, add_zero]

lemma uB5_pow_mod [Fact q.Prime] (hq5 : 5 ≤ q) (k : ℕ) : uB5 q ^ k = uB5 q ^ (k % q) := by
  conv_lhs => rw [← Nat.div_add_mod k q, pow_add, pow_mul, uB5_powq hq5, one_pow, one_mul]

lemma gamma_curve5 [Fact q.Prime] (hq5 : 5 ≤ q) (j : ℕ) :
    (uB5 q ^ (q - 1)) ^ (2 ^ j) * mkB5 q (Acurve q j) = -(uB5 q ^ (q - 1)) := by
  have h : mkB5 q (Acurve q j) = -(uB5 q ^ ((2 ^ j - 1) % q)) := by
    rw [Acurve, map_neg, map_pow]; rfl
  have e : uB5 q ^ ((q - 1) * 2 ^ j) * uB5 q ^ ((2 ^ j - 1) % q) = uB5 q ^ (q - 1) := by
    rw [← pow_add, uB5_pow_mod hq5, exp_mod (by omega)]
  rw [h, ← pow_mul, ← e]
  ring

lemma two_mul_B5 : (2 : BB5 q) * mkB5 q (Polynomial.C (hq q)) = 1 := by
  have h := congrArg (fun r : ZMod q => mkB5 q (Polynomial.C r)) (two_mul_hq q)
  simp only [map_mul, map_one, map_ofNat] at h
  exact h

/-- If `q` divides the content, the `X^4`-coefficient along the curve vanishes. -/
lemma coeff4_zero [Fact q.Prime] (hq5 : 5 ≤ q) (n : ℕ) (hc : (q : ℤ) ∣ (P n).content) :
    (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) n (Acurve q)).coeff 4 = 0 := by
  have hmap : Polynomial.map (algebraMap ℤ (ZMod q)) (P n) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hc.trans (Polynomial.content_dvd_coeff k)
  have haev : ∀ t : BB5 q, aeval t (P n) = 0 := by
    intro t
    rw [← Polynomial.aeval_map_algebraMap (ZMod q), hmap, map_zero]
  have hd := V_diag (mkB5 q (Polynomial.C (hq q))) two_mul_B5 n (-(uB5 q ^ (q - 1)))
  have hd' : (2 : BB5 q) ^ (2 * n - 1) * V (BB5 q) (mkB5 q (Polynomial.C (hq q))) n
      (fun _ => -(uB5 q ^ (q - 1))) = 0 := by
    rw [← hd]; exact haev _
  have h2u : IsUnit ((2 : BB5 q) ^ (2 * n - 1)) := (IsUnit.of_mul_eq_one _ two_mul_B5).pow _
  have hc : V (BB5 q) (mkB5 q (Polynomial.C (hq q))) n (fun _ => -(uB5 q ^ (q - 1))) = 0 :=
    h2u.mul_right_eq_zero.mp hd'
  have hs := V_sym (mkB5 q (Polynomial.C (hq q))) n (uB5 q ^ (q - 1)) (fun j => mkB5 q (Acurve q j))
  have hf : (fun j => (uB5 q ^ (q - 1)) ^ (2 ^ j) * mkB5 q (Acurve q j))
      = (fun _ => -(uB5 q ^ (q - 1))) := by
    funext j; exact gamma_curve5 hq5 j
  rw [hf, hc] at hs
  have hgu : IsUnit ((uB5 q ^ (q - 1)) ^ n) := by
    apply IsUnit.pow
    exact IsUnit.of_mul_eq_one (uB5 q) (by rw [← pow_succ, Nat.sub_add_cancel (by omega), uB5_powq hq5])
  have hV : V (BB5 q) (mkB5 q (Polynomial.C (hq q))) n (fun j => mkB5 q (Acurve q j)) = 0 :=
    hgu.mul_right_eq_zero.mp hs.symm
  have hm := V_map (mkB5 q) (Polynomial.C (hq q)) n (Acurve q)
  rw [← hm, mkB5, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hV
  obtain ⟨p, hp⟩ := hV
  rw [hp, Polynomial.coeff_X_pow_mul', if_neg (by norm_num)]

/-- Six times the `X^4`-coefficient along the curve is the explicit fourth order coefficient. -/
lemma coeff4_eq [Fact q.Prime] (m : ℕ) :
    6 * (V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (Acurve q)).coeff 4
      = eps m (W4 q (m + 1) (cf q (m + 1) 1) (cf q (m + 1) 2) (cf q (m + 1) 3) (cf q (m + 1) 4) 0) := by
  have hloc : V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (Acurve q)
      = V (Polynomial (ZMod q)) (Polynomial.C (hq q)) (m + 1) (AL q (m + 1)) := by
    apply V_local
    intro j hj
    have : j ≤ m + 1 := by have := lt_two_pow' j; omega
    rw [AL, if_pos this]
  have hG := Gs_four_sol (AL q (m + 1)) (m + 1) (cf q (m + 1) 1) (cf q (m + 1) 2)
    (cf q (m + 1) 3) (cf q (m + 1) 4) (fun j => AL_coeff0 (m + 1) j) (fun j => rfl) (fun j => rfl)
    (fun j => rfl) (fun j => rfl)
    (fun j hj => cf_above _ _ _ (by norm_num) hj) (fun j hj => cf_above _ _ _ (by norm_num) hj)
    (fun j hj => cf_above _ _ _ (by norm_num) hj) (fun j hj => cf_above _ _ _ (by norm_num) hj) 0
  have hc := congrArg (PowerSeries.coeff (m + 1)) hG
  rw [PowerSeries.coeff_C_mul, Gs, PowerSeries.coeff_mk] at hc
  simp only [Nat.add_zero] at hc
  rw [hloc, hc, eps]

end curve5

end OMA.ZC

-- Part Q2
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order, pair and triple parts at `n (n - 1) = 0`. -/

section pairs4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- Pairs vanish when `n (n - 1) = 0` (odd index, `n = N + 1`, `2^K ∥ N`). -/
lemma pairs_M0_odd [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) (b b' : ℕ → ZMod q)
    (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0) (hb' : ∀ E, (2 : ZMod q) ^ E = 1 → b' E = 0) :
    eps N (ZZ q (N + 1) b b' 0) = 0 := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  rw [eps_ZZ N (N + 1) b b' hb hb' hm1 hm]
  apply Finset.sum_eq_zero
  intro E _
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  rcases lt_trichotomy E K with hlt | heq | hgt
  · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
    have hN0 : N ≠ 0 := by rintro rfl; exact hKN' (dvd_zero _)
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; exact hN0 hx)
    have he : eps N (Oe q E * Oe q E * Pi q E) = -((x : ZMod q) * (2 ^ (E + 1) * x + 1)) := by
      rw [hx]; exact eps_diag_odd E x hx1
    have hNc : (N : ZMod q) = 2 ^ (E + 1) * x := by rw [hx]; push_cast; ring
    have hts : (2 : ZMod q) ^ (E + 1) * hq q ^ (E + 1) = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    have h0 : (x : ZMod q) * (2 ^ (E + 1) * x + 1) = 0 := by
      rw [hNc] at hM0
      linear_combination hq q ^ (E + 1) * hM0 - (x : ZMod q) * (2 ^ (E + 1) * x + 1) * hts
    rw [he, h0]; ring
  · rw [heq, hb K h2K]; ring
  · rw [eps_diag_zero]
    · ring
    · intro hd; have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd; omega
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)

/-- Pairs vanish when `n (n - 1) = 0` (even index, `n = N + 1`, `2^K ∥ N + 1`). -/
lemma pairs_M0_even [Fact q.Prime] (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N + 1)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) (b b' : ℕ → ZMod q)
    (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0) (hb' : ∀ E, (2 : ZMod q) ^ E = 1 → b' E = 0) :
    eps N (ZZ q (N + 1) b b' 0) = 0 := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  rw [eps_ZZ N (N + 1) b b' hb hb' hm1 hm]
  apply Finset.sum_eq_zero
  intro E _
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  rcases lt_trichotomy E K with hlt | heq | hgt
  · obtain ⟨x, hx⟩ : 2 ^ (E + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
    have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have he : eps N (Oe q E * Oe q E * Pi q E) = (x : ZMod q) * (2 ^ (E + 1) * x - 1) := by
      rw [show N = 2 ^ (E + 1) * x - 1 by omega]; exact eps_diag_even E x hx1
    have hNc : (N : ZMod q) + 1 = 2 ^ (E + 1) * x := by
      have := congrArg (fun k : ℕ => (k : ZMod q)) hx
      push_cast at this; rw [this]
    have hts : (2 : ZMod q) ^ (E + 1) * hq q ^ (E + 1) = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    have h0 : (x : ZMod q) * (2 ^ (E + 1) * x - 1) = 0 := by
      have hN' : (N : ZMod q) = 2 ^ (E + 1) * x - 1 := by linear_combination hNc
      rw [hNc, hN'] at hM0
      linear_combination hq q ^ (E + 1) * hM0 - (x : ZMod q) * (2 ^ (E + 1) * x - 1) * hts
    rw [he, h0]; ring
  · rw [heq, hb K h2K]; ring
  · rw [eps_diag_zero]
    · ring
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
    · intro hd; have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd; omega

end pairs4

section triples4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma eps_CC3 (m L : ℕ) (b b' b'' : ℕ → ZMod q) :
    eps m (CC3 q L b b' b'' 0) = ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1),
      ∑ E'' ∈ Finset.range (L + 1),
        b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E'' := by
  unfold CC3
  simp only [eps_sum]
  apply Finset.sum_congr rfl; intro E _
  apply Finset.sum_congr rfl; intro E' _
  apply Finset.sum_congr rfl; intro E'' _
  unfold Cq3 tau
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero]
  rw [show PowerSeries.C (b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' + 1)) * Oe q E * Oe q E'
      * Oe q E'' * Bf q (min (min E E') E'') (min E E')
      = PowerSeries.C (b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' + 1))
        * (Oe q E * Oe q E' * Oe q E'' * Bf q (min (min E E') E'') (min E E')) by ring, eps_C_mul]

lemma triple_point3 (m K : ℕ) (b b' b'' : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hb' : ∀ E, (2 : ZMod q) ^ E = 1 → b' E = 0) (hb'' : ∀ E, (2 : ZMod q) ^ E = 1 → b'' E = 0)
    (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (hbig : ∀ e e', K < e → e < e' → Lam q m e e' = 0) (E E' E'' : ℕ) :
    b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E''
      = (if E = E' ∧ E < E'' ∧ E < K then
            b E * b' E * b'' E'' * hq q ^ (2 * E + E'' + 1) * Lam q m E E'' else 0)
        + (if E = E'' ∧ E < E' ∧ E < K then
            b E * b' E' * b'' E * hq q ^ (2 * E + E' + 1) * Lam q m E E' else 0)
        + (if E' = E'' ∧ E' < E ∧ E' < K then
            b E * b' E' * b'' E' * hq q ^ (2 * E' + E + 1) * Lam q m E' E else 0) := by
  have hz : ∀ e e', e < e' → ¬ e < K → Lam q m e e' = 0 ∨ (b e = 0 ∧ b' e = 0 ∧ b'' e = 0) := by
    intro e e' h1 h2
    rcases Nat.lt_or_ge K e with h | h
    · exact Or.inl (hbig e e' h h1)
    · have : e = K := by omega
      subst this
      exact Or.inr ⟨hb _ hK, hb' _ hK, hb'' _ hK⟩
  by_cases c1 : E = E' ∧ E < E''
  · obtain ⟨rfl, h⟩ := c1
    rw [tau_s1 m E E'' h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; ring1)
      | (simp only [add_zero, zero_add]
         rcases hz E E'' h (by omega) with h0 | ⟨h0, -, -⟩ <;> rw [h0] <;> ring)
  by_cases c2 : E = E'' ∧ E < E'
  · obtain ⟨rfl, h⟩ := c2
    rw [tau_s2 m E E' h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; ring1)
      | (simp only [add_zero, zero_add]
         rcases hz E E' h (by omega) with h0 | ⟨h0, -, -⟩ <;> rw [h0] <;> ring)
  by_cases c3 : E' = E'' ∧ E' < E
  · obtain ⟨rfl, h⟩ := c3
    rw [tau_s3 m E' E h]
    split_ifs <;> first
      | (exfalso; omega)
      | (simp only [add_zero, zero_add]; ring1)
      | (simp only [add_zero, zero_add]
         rcases hz E' E h (by omega) with h0 | ⟨-, h0, -⟩ <;> rw [h0] <;> ring)
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  by_cases h0 : (2 : ZMod q) ^ (min (min E E') E'') = 1
  · rcases min_choice (min E E') E'' with h | h <;> rw [h] at h0
    · rcases min_choice E E' with h' | h' <;> rw [h'] at h0
      · rw [hb _ h0]; ring
      · rw [hb' _ h0]; ring
    · rw [hb'' _ h0]; ring
  · rw [tau_zero m E E' E'' h0 hm1 hm c1 c2 c3, mul_zero]

lemma triple_sum3 (m K L : ℕ) (b b' b'' : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hb' : ∀ E, (2 : ZMod q) ^ E = 1 → b' E = 0) (hb'' : ∀ E, (2 : ZMod q) ^ E = 1 → b'' E = 0)
    (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (hbig : ∀ e e', K < e → e < e' → Lam q m e e' = 0) :
    ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
        b E * b' E' * b'' E'' * hq q ^ (E + E' + E'' + 1) * tau q m E E' E''
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then (b e * b' e * b'' e' + b e * b' e' * b'' e + b e' * b' e * b'' e)
            * hq q ^ (2 * e + e' + 1) * Lam q m e e' else 0) := by
  simp only [triple_point3 m K b b' b'' hb hb' hb'' hK hm1 hm hbig, Finset.sum_add_distrib]
  have p1 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E = E' ∧ E < E'' ∧ E < K then
        b E * b' E * b'' E'' * hq q ^ (2 * E + E'' + 1) * Lam q m E E'' else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then b e * b' e * b'' e' * hq q ^ (2 * e + e' + 1) * Lam q m e e'
            else 0) := by
    apply Finset.sum_congr rfl; intro E hE
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E'' _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos hE]
  have p2 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E = E'' ∧ E < E' ∧ E < K then
        b E * b' E' * b'' E * hq q ^ (2 * E + E' + 1) * Lam q m E E' else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then b e * b' e' * b'' e * hq q ^ (2 * e + e' + 1) * Lam q m e e'
            else 0) := by
    apply Finset.sum_congr rfl; intro E hE
    apply Finset.sum_congr rfl; intro E' _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos hE]
  have p3 : ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), ∑ E'' ∈ Finset.range (L + 1),
      (if E' = E'' ∧ E' < E ∧ E' < K then
        b E * b' E' * b'' E' * hq q ^ (2 * E' + E + 1) * Lam q m E' E else 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then b e' * b' e * b'' e * hq q ^ (2 * e + e' + 1) * Lam q m e e'
            else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E' hE'
    apply Finset.sum_congr rfl; intro E _
    simp only [ite_and]
    rw [Finset.sum_ite_eq, if_pos hE']
  rw [p1, p2, p3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e' _
  split_ifs <;> ring

lemma T_closed [Fact q.Prime] (hq11 : 11 ≤ q) (L K : ℕ) (hKL : K ≤ L) (h2K : (2 : ZMod q) ^ K = 1) :
    2 * ∑ e ∈ Finset.range K, cf q L 1 e * cf q L 2 e * (hq q ^ e) ^ 3 = K := by
  rw [Finset.mul_sum]
  have hterm : ∀ e ∈ Finset.range K, 2 * (cf q L 1 e * cf q L 2 e * (hq q ^ e) ^ 3)
      = 1 - 4 * hq q ^ e + 5 * (hq q ^ 2) ^ e - 2 * (hq q ^ 3) ^ e := by
    intro e he
    have heL : e ≤ L := by have := Finset.mem_range.mp he; omega
    have h1 := cf_one (q := q) L e heL
    have h2 := cf_two (q := q) L e heL
    have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    rw [pow_swap (hq q) 2 e, pow_swap (hq q) 3 e, h1]
    have : 2 * ((1 - 2 ^ e) * cf q L 2 e * (hq q ^ e) ^ 3)
        = (1 - 2 ^ e) * (2 * cf q L 2 e) * (hq q ^ e) ^ 3 := by ring
    rw [this, h2]
    set t : ZMod q := 2 ^ e
    set s : ZMod q := hq q ^ e
    linear_combination (s^2*t^2 - 4*s^2*t + 5*s^2 + s*t - 4*s + 1) * hts
  rw [Finset.sum_congr rfl hterm]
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

lemma S_K_zero [Fact q.Prime] (hq11 : 11 ≤ q) (L K : ℕ) (hKL : K ≤ L) (h2K : (2 : ZMod q) ^ K = 1) :
    ∑ e ∈ Finset.range K, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3 = 0 := by
  have hS := S_closed (q := q) L K hKL K le_rfl
  rw [hq_K K h2K] at hS
  have h21 : (21 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((21 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hp := (Fact.out : q.Prime)
    have : q ∣ 3 * 7 := by norm_num; exact h'
    rcases (Nat.Prime.dvd_mul hp).mp this with h3 | h7
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have h0 : (21 : ZMod q) * ∑ e ∈ Finset.range K, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3 = 0 := by
    rw [hS]; norm_num
  exact (mul_eq_zero.mp h0).resolve_left h21

/-- The pattern sum of the trilinear triple terms of order four. -/
lemma cubic_comb (m K L : ℕ) (b c : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hc : ∀ E, (2 : ZMod q) ^ E = 1 → c E = 0) (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1))
    (hm : Adm q m) (hbig : ∀ e e', K < e → e < e' → Lam q m e e' = 0) :
    eps m (2 * CC3 q L b c b 0 + CC3 q L b b c 0)
      = ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
          (if e < e' ∧ e < K then (3 * b e ^ 2 * c e' + 6 * b e * c e * b e')
            * hq q ^ (2 * e + e' + 1) * Lam q m e e' else 0) := by
  rw [eps_add, eps_two_mul, eps_CC3, eps_CC3, triple_sum3 m K L b c b hb hc hb hK hm1 hm hbig,
    triple_sum3 m K L b b c hb hb hc hK hm1 hm hbig, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e' _
  split_ifs <;> ring

/-- Splitting the level sum of the triple terms (both parities). -/
lemma cubic_swap (L K : ℕ) (b c : ℕ → ZMod q) (Ψ : ℕ → ZMod q) :
    ∑ e ∈ Finset.range (L + 1), ∑ e' ∈ Finset.range (L + 1),
        (if e < e' ∧ e < K then (hq q ^ e) ^ 3 * (3 * b e ^ 2 * c e' + 6 * b e * c e * b e')
          * (hq q ^ e' * hq q * Ψ e') else 0)
      = ∑ e' ∈ Finset.range (L + 1), (hq q ^ e' * hq q * Ψ e')
          * (3 * c e' * ∑ e ∈ Finset.range (min e' K), b e ^ 2 * (hq q ^ e) ^ 3
            + 6 * b e' * ∑ e ∈ Finset.range (min e' K), b e * c e * (hq q ^ e) ^ 3) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e' he'
  have hmin : min e' K ≤ L + 1 := by have := Finset.mem_range.mp he'; omega
  rw [← sum_lt_eq L (min e' K) hmin, ← sum_lt_eq L (min e' K) hmin, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  by_cases h : e < e' ∧ e < K
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; ring
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; ring

/-- Order four, triple part at `n (n - 1) = 0`, odd index. -/
lemma cubic4_odd [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    6 * eps N (2 * CC3 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 1) 0
        + CC3 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = -(3 * (K : ZMod q) * hq q * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have hc : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 2 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hd; omega
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
  rw [cubic_comb N K (N + 1) _ _ hb hc h2K hm1 hm hbig]
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then (3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
        + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e')
        * hq q ^ (2 * e + e' + 1) * Lam q N e e' else 0)
      = -(if e < e' ∧ e < K then (hq q ^ e) ^ 3 * (3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
          + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e')
          * (hq q ^ e' * hq q * Psi q e' N) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq (q := q) e e' ν0 h.1
      rw [← hν] at hLam
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      set X := 3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
          + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e'
      linear_combination (X * (hq q ^ e) ^ 3 * hq q ^ e' * hq q) * hLam
        + (-6 * X * hq q ^ e' * hq q * (hq q ^ e) ^ 2 * Lam q N e e') * hts
    · ring
  simp only [Finset.mul_sum, hval, Finset.sum_neg_distrib]
  rw [cubic_swap (N + 1) K (cf q (N + 1) 1) (cf q (N + 1) 2) (fun e' => Psi q e' N)]
  congr 1
  apply Finset.sum_congr rfl; intro e' he'
  have he'L : e' ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he')
  have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  split_ifs with hle
  · rw [min_eq_right hle, S_K_zero hq11 (N + 1) K hKL h2K, cf_one _ _ he'L]
    have hT := T_closed hq11 (N + 1) K hKL h2K
    linear_combination (3 * hq q ^ e' * hq q * Psi q e' N * (1 - 2 ^ e')) * hT
      + (-3 * (K : ZMod q) * hq q * Psi q e' N) * hts
  · obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
    have hP := Psi_low (q := q) e' J
    rw [← hJ] at hP
    have h4 : 4 * Psi q e' N = 0 := by
      linear_combination hP + ((((N : ZMod q) + 1) * N) * hq q ^ e' - 2 * 2 ^ e') * hM0
    have hPsi : Psi q e' N = 0 := by
      linear_combination hq q ^ 2 * h4 - Psi q e' N * (1 + 2 * hq q) * two_mul_hq q
    simp only [hPsi]; ring

/-- Order four, triple part at `n (n - 1) = 0`, even index `n = N + 1`. -/
lemma cubic4_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K : ℕ) (hK1 : 1 ≤ K) (hKN : 2 ^ K ∣ N + 1)
    (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    6 * eps N (2 * CC3 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 1) 0
        + CC3 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 1) (cf q (N + 1) 2) 0)
      = 3 * (K : ZMod q) * hq q * ∑ e' ∈ Finset.range (N + 1 + 1),
            if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0 := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have hc : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 2 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ e e', K < e → e < e' → Lam q N e e' = 0 := by
    intro e e' h1 h2
    apply Lam_big N e e' h2
    · intro hd; exact hKN' ((pow_dvd_pow 2 (by omega)).trans hd)
    · intro hd; have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hd; omega
  rw [cubic_comb N K (N + 1) _ _ hb hc h2K hm1 hm hbig]
  have hval : ∀ e e', 6 * (if e < e' ∧ e < K then (3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
        + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e')
        * hq q ^ (2 * e + e' + 1) * Lam q N e e' else 0)
      = (if e < e' ∧ e < K then (hq q ^ e) ^ 3 * (3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
          + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e')
          * (hq q ^ e' * hq q * PsiE q e' (N + 1)) else 0) := by
    intro e e'
    split_ifs with h
    · obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
      have hLam := Lam_eq_even (q := q) e e' ν0 N h.1 hν
      have hts : (2 : ZMod q) ^ e * hq q ^ e = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
      set X := 3 * cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 2 e'
          + 6 * cf q (N + 1) 1 e * cf q (N + 1) 2 e * cf q (N + 1) 1 e'
      linear_combination (X * (hq q ^ e) ^ 3 * hq q ^ e' * hq q) * hLam
        + (-6 * X * hq q ^ e' * hq q * (hq q ^ e) ^ 2 * Lam q N e e') * hts
    · ring
  simp only [Finset.mul_sum, hval]
  rw [cubic_swap (N + 1) K (cf q (N + 1) 1) (cf q (N + 1) 2) (fun e' => PsiE q e' (N + 1))]
  apply Finset.sum_congr rfl; intro e' he'
  have he'L : e' ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he')
  have hts : (2 : ZMod q) ^ e' * hq q ^ e' = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  split_ifs with hle
  · rw [min_eq_right hle, S_K_zero hq11 (N + 1) K hKL h2K, cf_one _ _ he'L]
    have hT := T_closed hq11 (N + 1) K hKL h2K
    linear_combination (3 * hq q ^ e' * hq q * PsiE q e' (N + 1) * (1 - 2 ^ e')) * hT
      + (-3 * (K : ZMod q) * hq q * PsiE q e' (N + 1)) * hts
  · obtain ⟨J, hJ⟩ : 2 ^ (e' + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
    have hP := Psi_low_even (q := q) e' J N hJ
    have h4 : 4 * PsiE q e' (N + 1) = 0 := by
      linear_combination hP + ((((N : ZMod q) + 1) * N) * hq q ^ e' - 2 * 2 ^ e') * hM0
    have hPsi : PsiE q e' (N + 1) = 0 := by
      linear_combination hq q ^ 2 * h4 - PsiE q e' (N + 1) * (1 + 2 * hq q) * two_mul_hq q
    simp only [hPsi]; ring

end triples4

end OMA.ZC

-- Part Q3
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order: support of the quartic terms (parity rule) and their surviving patterns. -/

section quad

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma Mult_Pi_sub (ν a : ℕ) (h : ν ≤ a) : Mult (ν + 1) (Pi q a - Pi q ν) := by
  have e : Pi q a - Pi q ν = ((2 : SF q) ^ (a + 1) - 2 ^ (ν + 1)) + 2 ^ (a + 2) * ExR q (a + 1)
      - 2 ^ (ν + 2) * ExR q (ν + 1) := by unfold Pi; ring
  rw [e]
  exact Mult_sub _ _ _ (Mult_add _ _ _ (Mult_sub _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _)
    (Mult_pow _ _ (Mult_ofNat _ 2) _)) (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _)
    (Mult_ExR' _ _ (by omega)))) (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 2) _)
    (Mult_ExR' _ _ le_rfl))

lemma Mult_Sg_sub (ν a : ℕ) (h : ν ≤ a) : Mult (ν + 1) (Sg q a - Sg q ν) := by
  have e : Sg q a - Sg q ν = (PowerSeries.C (sgv q a) - PowerSeries.C (sgv q ν))
      + (4 : SF q) ^ (a + 2) * (ExR q (a + 1) + ExR q (a + 1) ^ 2)
      - (4 : SF q) ^ (ν + 2) * (ExR q (ν + 1) + ExR q (ν + 1) ^ 2) := by unfold Sg; ring
  rw [e]
  exact Mult_sub _ _ _ (Mult_add _ _ _ (Mult_sub _ _ _ (Mult_C _ _) (Mult_C _ _))
    (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 4) _) (Mult_add _ _ _ (Mult_ExR' _ _ (by omega))
      (Mult_pow _ _ (Mult_ExR' _ _ (by omega)) _))))
    (Mult_mul _ _ _ (Mult_pow _ _ (Mult_ofNat _ 4) _) (Mult_add _ _ _ (Mult_ExR' _ _ le_rfl)
      (Mult_pow _ _ (Mult_ExR' _ _ le_rfl) _)))

/-- Generic form of the splitting: a closed predicate `M` (for `𝓗`). -/
lemma B6_split_alg {R : Type} [CommRing R] (M : R → Prop) (hadd : ∀ x y, M x → M y → M (x + y))
    (hsub : ∀ x y, M x → M y → M (x - y)) (hmul : ∀ x y, M x → M y → M (x * y))
    (hneg : ∀ x, M x → M (-x)) (hpow : ∀ x (n : ℕ), M x → M (x ^ n)) (hone : M 1)
    (hof : ∀ (n : ℕ) [n.AtLeastTwo], M (OfNat.ofNat n))
    (h c ρ s r Sn Da Db Dc Ds : R) (mh : M h) (mc : M c) (mρ : M ρ) (ms : M s) (mA : M Da)
    (mB : M Db) (mC : M Dc) (mS : M Ds) :
    ∃ H0 H1 : R, M H0 ∧ M H1 ∧
      B6form h (Uform h c ρ r) (Vform h c ρ r s) ((2 * c - 1 + 4 * c * ρ) - 2 * r)
        ((2 * c - 1 + 4 * c * ρ) - 2 * r + Da) ((2 * c - 1 + 4 * c * ρ) - 2 * r + Db)
        ((2 * c - 1 + 4 * c * ρ) - 2 * r + Dc) Sn (Sn + Ds) = H0 + r * H1 := by
  refine ⟨(h * (2 * c - 1) * (4 * c - 1) * (6 * c - 1) + 12 * c * (4 * c - 1) * (6 * c - 1) * ρ
      + 120 * c ^ 2 * (6 * c - 1) * ρ ^ 2 + 480 * c ^ 3 * ρ ^ 3)
      + 3 * h * (h * ((2 * c - 1) ^ 2 + s + 8 * (2 * c - 1) * c * ρ + 16 * c ^ 2 * (2 * ρ ^ 2 + ρ)))
        * (5 * Da + Dc)
      + 6 * (2 * c - 1 + 4 * c * ρ) * (Db * Da - h * Db ^ 2 + h ^ 2 * Da * Dc + h * Ds),
    -((44 * c ^ 2 + 1) + 240 * c ^ 2 * ρ + 240 * c ^ 2 * ρ ^ 2)
      + 3 * h * (-(h * (8 * c + 16 * c * ρ))) * (5 * Da + Dc)
      - 12 * (Db * Da - h * Db ^ 2 + h ^ 2 * Da * Dc + h * Ds), ?_, ?_, ?_⟩
  · exact
    (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hmul _ _ (hmul _ _ (hmul _ _ mh (hsub _ _
      (hmul _ _ (hof 2) mc) hone)) (hsub _ _ (hmul _ _ (hof 4) mc) hone)) (hsub _ _ (hmul _ _ (hof
      6) mc) hone)) (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hof 12) mc) (hsub _ _ (hmul _ _ (hof
      4) mc) hone)) (hsub _ _ (hmul _ _ (hof 6) mc) hone)) mρ)) (hmul _ _ (hmul _ _ (hmul _ _ (hof
      120) (hpow _ 2 mc)) (hsub _ _ (hmul _ _ (hof 6) mc) hone)) (hpow _ 2 mρ))) (hmul _ _ (hmul _
      _ (hof 480) (hpow _ 3 mc)) (hpow _ 3 mρ))) (hmul _ _ (hmul _ _ (hmul _ _ (hof 3) mh) (hmul _
      _ mh (hadd _ _ (hadd _ _ (hadd _ _ (hpow _ 2 (hsub _ _ (hmul _ _ (hof 2) mc) hone)) ms)
      (hmul _ _ (hmul _ _ (hmul _ _ (hof 8) (hsub _ _ (hmul _ _ (hof 2) mc) hone)) mc) mρ)) (hmul
      _ _ (hmul _ _ (hof 16) (hpow _ 2 mc)) (hadd _ _ (hmul _ _ (hof 2) (hpow _ 2 mρ)) mρ)))))
      (hadd _ _ (hmul _ _ (hof 5) mA) mC))) (hmul _ _ (hmul _ _ (hof 6) (hadd _ _ (hsub _ _ (hmul
      _ _ (hof 2) mc) hone) (hmul _ _ (hmul _ _ (hof 4) mc) mρ))) (hadd _ _ (hadd _ _ (hsub _ _
      (hmul _ _ mB mA) (hmul _ _ mh (hpow _ 2 mB))) (hmul _ _ (hmul _ _ (hpow _ 2 mh) mA) mC))
      (hmul _ _ mh mS))))
  · exact
    (hsub _ _ (hadd _ _ (hneg _ (hadd _ _ (hadd _ _ (hadd _ _ (hmul _ _ (hof 44) (hpow _ 2 mc))
      hone) (hmul _ _ (hmul _ _ (hof 240) (hpow _ 2 mc)) mρ)) (hmul _ _ (hmul _ _ (hof 240) (hpow
      _ 2 mc)) (hpow _ 2 mρ)))) (hmul _ _ (hmul _ _ (hmul _ _ (hof 3) mh) (hneg _ (hmul _ _ mh
      (hadd _ _ (hmul _ _ (hof 8) mc) (hmul _ _ (hmul _ _ (hof 16) mc) mρ))))) (hadd _ _ (hmul _ _
      (hof 5) mA) mC))) (hmul _ _ (hof 12) (hadd _ _ (hadd _ _ (hsub _ _ (hmul _ _ mB mA) (hmul _
      _ mh (hpow _ 2 mB))) (hmul _ _ (hmul _ _ (hpow _ 2 mh) mA) mC)) (hmul _ _ mh mS))))
  · unfold B6form Uform Vform
    ring

/-- The quartic bracket lies in `𝓗 + R 𝓗`. -/
lemma B6_split (ν a b c : ℕ) (ha : ν ≤ a) (hb : ν ≤ b) (hc : ν ≤ c) :
    ∃ H0 H1 : SF q, Mult (ν + 1) H0 ∧ Mult (ν + 1) H1 ∧ B6 q ν a b c = H0 + Rs q * H1 := by
  have mA := Mult_Pi_sub (q := q) ν a ha
  have mB := Mult_Pi_sub (q := q) ν b hb
  have mC := Mult_Pi_sub (q := q) ν c hc
  have mS := Mult_Sg_sub (q := q) ν b hb
  have hPn : Pi q ν = ((2 * (2 : SF q) ^ ν - 1 + 4 * (2 : SF q) ^ ν * ExR q (ν + 1)) - 2 * Rs q) := by
    unfold Pi; ring
  have e : B6 q ν a b c = B6form (PowerSeries.C (hq q))
      (Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ ν) (ExR q (ν + 1)) (Rs q))
      (Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ ν) (ExR q (ν + 1)) (Rs q) (PowerSeries.C (sgv q ν)))
      (Pi q ν) (Pi q ν + (Pi q a - Pi q ν)) (Pi q ν + (Pi q b - Pi q ν))
      (Pi q ν + (Pi q c - Pi q ν)) (Sg q ν) (Sg q ν + (Sg q b - Sg q ν)) := by
    unfold B6 UU VV
    simp only [add_sub_cancel]
  rw [e]
  generalize Pi q a - Pi q ν = Da at mA ⊢
  generalize Pi q b - Pi q ν = Db at mB ⊢
  generalize Pi q c - Pi q ν = Dc at mC ⊢
  generalize Sg q b - Sg q ν = Ds at mS ⊢
  rw [hPn]
  exact B6_split_alg (Mult (ν + 1)) (Mult_add _) (Mult_sub _) (Mult_mul _) (Mult_neg _)
    (fun x n hx => Mult_pow _ x hx n) (Mult_one _) (fun n _ => Mult_ofNat _ n) _ _ _ _ _ _ _ _ _ _
    (Mult_C _ _) (Mult_pow _ _ (Mult_ofNat _ 2) _) (Mult_ExR _) (Mult_C _ _) mA mB mC mS

/-- `eps` kills `g F` with `g` supported on valuation `ν` and `F ∈ 𝓗 + R 𝓗`. -/
lemma eps_supp_split (m ν : ℕ) (hν : (2 : ZMod q) ^ ν ≠ 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (g F : SF q) (hg : Supp ν g) (H0 H1 : SF q) (h0 : Mult (ν + 1) H0) (h1 : Mult (ν + 1) H1)
    (hF : F = H0 + Rs q * H1) : eps m (g * F) = 0 := by
  rw [hF, show g * (H0 + Rs q * H1) = g * H0 + (g * H1) * Rs q by ring, eps_add, eps_mul_Rs,
    eps_Supp_zero m ν hν hm1 hm _ (Supp_mul ν _ _ hg h0),
    coeff_Supp_zero m ν hν hm _ (Supp_mul ν _ _ hg h1), add_zero]

/-- `eps` kills series supported on multiples of `2^ν` if neither `m` nor `m + 1` is one. -/
lemma eps_mult_split (m ν : ℕ) (h1 : ¬ 2 ^ ν ∣ m + 1) (h0 : ¬ 2 ^ ν ∣ m)
    (g F : SF q) (hg : Mult ν g) (H0 H1 : SF q) (m0 : Mult ν H0) (m1 : Mult ν H1)
    (hF : F = H0 + Rs q * H1) : eps m (g * F) = 0 := by
  have z : ∀ F : SF q, Mult ν F → ∀ N, ¬ 2 ^ ν ∣ N → PowerSeries.coeff N F = 0 :=
    fun F hF N hN => by by_contra h; exact hN (hF N h)
  rw [hF, show g * (H0 + Rs q * H1) = g * H0 + (g * H1) * Rs q by ring, eps_add, eps_mul_Rs, eps_eq,
    z _ (Mult_mul _ _ _ hg m0) _ h1, z _ (Mult_mul _ _ _ hg m0) _ h0,
    z _ (Mult_mul _ _ _ hg m1) _ h0]
  ring

/-- The quartic term at level `0`. -/
noncomputable def tq (q : ℕ) (m E1 E2 E3 E4 : ℕ) : ZMod q :=
  eps m (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4
    * B6 q (min (min (min E1 E2) E3) E4) (min E1 E2) (min (min E1 E2) E3) (min E3 E4))

lemma eps_QQ (m L : ℕ) (b : ℕ → ZMod q) :
    eps m (QQ q L b 0) = ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1),
      ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1),
        b E1 * b E2 * b E3 * b E4 * hq q ^ (E1 + E2 + E3 + E4 + 1) * tq q m E1 E2 E3 E4 := by
  unfold QQ
  simp only [eps_sum]
  apply Finset.sum_congr rfl; intro E1 _
  apply Finset.sum_congr rfl; intro E2 _
  apply Finset.sum_congr rfl; intro E3 _
  apply Finset.sum_congr rfl; intro E4 _
  unfold Dq tq
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero]
  rw [show PowerSeries.C (b E1 * b E2 * b E3 * b E4 * hq q ^ (E1 + E2 + E3 + E4 + 1))
      * Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4
      * B6 q (min (min (min E1 E2) E3) E4) (min E1 E2) (min (min E1 E2) E3) (min E3 E4)
      = PowerSeries.C (b E1 * b E2 * b E3 * b E4 * hq q ^ (E1 + E2 + E3 + E4 + 1))
        * (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4
          * B6 q (min (min (min E1 E2) E3) E4) (min E1 E2) (min (min E1 E2) E3) (min E3 E4))
      by ring, eps_C_mul]

lemma B6_diag (e : ℕ) : B6 q e e e e = UU q e := by
  unfold B6 B6form; ring

lemma B6_pat12 (e c : ℕ) : B6 q e e e c
    = UU q e + 3 * PowerSeries.C (hq q) * VV q e * (Pi q c - Pi q e) := by
  unfold B6 B6form; ring

lemma B6_pat34 (e a : ℕ) : B6 q e a e e
    = UU q e + 15 * PowerSeries.C (hq q) * VV q e * (Pi q a - Pi q e) := by
  unfold B6 B6form; ring

/-- The `{e, e, e, e}` value. -/
noncomputable def qa (q : ℕ) (m e : ℕ) : ZMod q := eps m (Oe q e * Oe q e * Oe q e * Oe q e * UU q e)

/-- The `{e, e, x, y}` value with bracket `Y`. -/
noncomputable def qb (q : ℕ) (m e x y : ℕ) (Y : SF q) : ZMod q := eps m (Oe q e * Oe q e * (Oe q x * Oe q y) * Y)

lemma Mult_Oe4 (ν E1 E2 E3 E4 : ℕ) (h1 : ν ≤ E1) (h2 : ν ≤ E2) (h3 : ν ≤ E3) (h4 : ν ≤ E4) :
    Mult ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) :=
  Mult_mul _ _ _ (Mult_mul _ _ _ (Mult_mul _ _ _ (Mult_Oe _ _ h1) (Mult_Oe _ _ h2)) (Mult_Oe _ _ h3))
    (Mult_Oe _ _ h4)

lemma Mult_mono' (k k' : ℕ) (hk : k ≤ k') (F : SF q) (hF : Mult k' F) : Mult k F :=
  Mult_mono k k' hk F hF

/-- One `O_ν` times three factors in `𝓗`. -/
lemma Supp_one (ν x y z : ℕ) (hx : ν < x) (hy : ν < y) (hz : ν < z) :
    Supp ν (Oe q ν * (Oe q x * Oe q y * Oe q z)) :=
  Supp_mul ν _ _ (Supp_Oe ν) (Mult_mul _ _ _ (Mult_mul _ _ _ (Mult_Oe _ _ (by omega))
    (Mult_Oe _ _ (by omega))) (Mult_Oe _ _ (by omega)))

/-- Three `O_ν` times one factor in `𝓗`. -/
lemma Supp_three (ν x : ℕ) (hx : ν < x) :
    Supp ν (Oe q ν * (Oe q ν * Oe q ν * Oe q x)) :=
  Supp_mul ν _ _ (Supp_Oe ν) (Mult_mul _ _ _ (Mult_Oe_sq ν) (Mult_Oe _ _ (by omega)))

lemma ite_zero_of {c : Prop} [Decidable c] {x : ZMod q} (h : c → x = 0) :
    (if c then x else 0) = 0 := by
  split_ifs with hc
  · exact h hc
  · rfl

/-- Pointwise form of the parity rule at order four. -/
lemma quad_point (m K : ℕ) (b : ℕ → ZMod q) (hb : ∀ E, (2 : ZMod q) ^ E = 1 → b E = 0)
    (hK : (2 : ZMod q) ^ K = 1) (hm1 : Adm q (m + 1)) (hm : Adm q m)
    (hbig : ∀ ν, K < ν → ¬ 2 ^ ν ∣ m + 1 ∧ ¬ 2 ^ ν ∣ m) (E1 E2 E3 E4 : ℕ) :
    b E1 * b E2 * b E3 * b E4 * hq q ^ (E1 + E2 + E3 + E4 + 1) * tq q m E1 E2 E3 E4
      = (if E1 = E2 ∧ E1 = E3 ∧ E1 = E4 ∧ E1 < K then b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1 else 0)
    + (if E1 = E2 ∧ E1 < E3 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E3 * b E4 * hq q ^ (2 * E1 + E3 + E4 + 1) * qb q m E1 E3 E4 (UU q E1 + 3 * PowerSeries.C (hq q) * VV q E1 * (Pi q (min E3 E4) - Pi q E1)) else 0)
    + (if E1 = E3 ∧ E1 < E2 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E2 * b E4 * hq q ^ (2 * E1 + E2 + E4 + 1) * qb q m E1 E2 E4 (UU q E1) else 0)
    + (if E1 = E4 ∧ E1 < E2 ∧ E1 < E3 ∧ E1 < K then b E1 ^ 2 * b E2 * b E3 * hq q ^ (2 * E1 + E2 + E3 + 1) * qb q m E1 E2 E3 (UU q E1) else 0)
    + (if E2 = E3 ∧ E2 < E1 ∧ E2 < E4 ∧ E2 < K then b E2 ^ 2 * b E1 * b E4 * hq q ^ (2 * E2 + E1 + E4 + 1) * qb q m E2 E1 E4 (UU q E2) else 0)
    + (if E2 = E4 ∧ E2 < E1 ∧ E2 < E3 ∧ E2 < K then b E2 ^ 2 * b E1 * b E3 * hq q ^ (2 * E2 + E1 + E3 + 1) * qb q m E2 E1 E3 (UU q E2) else 0)
    + (if E3 = E4 ∧ E3 < E1 ∧ E3 < E2 ∧ E3 < K then b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1) * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3 * (Pi q (min E1 E2) - Pi q E3)) else 0) := by
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = min (min (min E1 E2) E3) E4 := ⟨_, rfl⟩
  have hmin : min (min (min E1 E2) E3) E4 = ν := hνd.symm
  have l1 : ν ≤ E1 := by omega
  have l2 : ν ≤ E2 := by omega
  have l3 : ν ≤ E3 := by omega
  have l4 : ν ≤ E4 := by omega
  have lν : ν = E1 ∨ ν = E2 ∨ ν = E3 ∨ ν = E4 := by omega
  by_cases h2ν : (2 : ZMod q) ^ ν = 1
  · have hbν : b ν = 0 := hb ν h2ν
    have hL : b E1 * b E2 * b E3 * b E4 = 0 := by
      rcases lν with h | h | h | h <;> rw [← h, hbν] <;> ring
    rw [hL, zero_mul, zero_mul]
    rw [ite_zero_of (c := E1 = E2 ∧ E1 = E3 ∧ E1 = E4 ∧ E1 < K) (fun hc => by rw [show E1 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E1 = E2 ∧ E1 < E3 ∧ E1 < E4 ∧ E1 < K) (fun hc => by rw [show E1 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E1 = E3 ∧ E1 < E2 ∧ E1 < E4 ∧ E1 < K) (fun hc => by rw [show E1 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E1 = E4 ∧ E1 < E2 ∧ E1 < E3 ∧ E1 < K) (fun hc => by rw [show E1 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E2 = E3 ∧ E2 < E1 ∧ E2 < E4 ∧ E2 < K) (fun hc => by rw [show E2 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E2 = E4 ∧ E2 < E1 ∧ E2 < E3 ∧ E2 < K) (fun hc => by rw [show E2 = ν by omega, hbν]; ring)]
    rw [ite_zero_of (c := E3 = E4 ∧ E3 < E1 ∧ E3 < E2 ∧ E3 < K) (fun hc => by rw [show E3 = ν by omega, hbν]; ring)]
    ring
  obtain ⟨H0, H1, m0, m1, hB⟩ := B6_split (q := q) (min (min (min E1 E2) E3) E4) (min E1 E2)
    (min (min E1 E2) E3) (min E3 E4) (by omega) (by omega) (by omega)
  rw [hmin] at m0 m1
  by_cases hνK : ν < K
  swap
  · have hνK' : K < ν := by
      rcases Nat.lt_or_ge K ν with h | h
      · exact h
      · exfalso; exact h2ν (by rw [show ν = K by omega]; exact hK)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_mult_split m ν (hbig ν hνK').1 (hbig ν hνK').2 _ _
        (Mult_Oe4 ν E1 E2 E3 E4 l1 l2 l3 l4) H0 H1 (Mult_mono _ _ (by omega) _ m0)
        (Mult_mono _ _ (by omega) _ m1) hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  by_cases h1 : E1 = ν <;> by_cases h2 : E2 = ν <;> by_cases h3 : E3 = ν <;> by_cases h4 : E4 = ν
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero]
    have e2 : E2 = E1 := by omega
    have e3 : E3 = E1 := by omega
    have e4 : E4 = E1 := by omega
    unfold tq qa
    rw [e2, e3, e4]
    simp only [min_self]
    rw [B6_diag]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E1 * (Oe q E2 * Oe q E3 * Oe q E4) by ring, h1, h2, h3]
      exact Supp_three ν E4 (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E1 * (Oe q E2 * Oe q E4 * Oe q E3) by ring, h1, h2, h4]
      exact Supp_three ν E3 (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero, zero_add]
    have ej : E2 = E1 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E1 by omega, show min (min E1 E2) E3 = E1 by omega, show min E1 E2 = E1 by omega, B6_pat12, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E1 * Oe q E3 * Oe q E4 * Y = Oe q E1 * Oe q E1 * (Oe q E3 * Oe q E4) * Y from fun Y => by ring]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E1 * (Oe q E3 * Oe q E4 * Oe q E2) by ring, h1, h3, h4]
      exact Supp_three ν E2 (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero, zero_add]
    have ej : E3 = E1 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E1 by omega, show min (min E1 E2) E3 = E1 by omega, show min E1 E2 = E1 by omega, show min E3 E4 = E1 by omega, B6_diag, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E2 * Oe q E1 * Oe q E4 * Y = Oe q E1 * Oe q E1 * (Oe q E2 * Oe q E4) * Y from fun Y => by ring]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero, zero_add]
    have ej : E4 = E1 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E1 by omega, show min (min E1 E2) E3 = E1 by omega, show min E1 E2 = E1 by omega, show min E3 E4 = E1 by omega, B6_diag, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E2 * Oe q E3 * Oe q E1 * Y = Oe q E1 * Oe q E1 * (Oe q E2 * Oe q E3) * Y from fun Y => by ring]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E1 * (Oe q E2 * Oe q E3 * Oe q E4) by ring, h1]
      exact Supp_one ν E2 E3 E4 (by omega) (by omega) (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E2 * (Oe q E3 * Oe q E4 * Oe q E1) by ring, h2, h3, h4]
      exact Supp_three ν E1 (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero, zero_add]
    have ej : E3 = E2 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E2 by omega, show min (min E1 E2) E3 = E2 by omega, show min E1 E2 = E2 by omega, show min E3 E4 = E2 by omega, B6_diag, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E2 * Oe q E2 * Oe q E4 * Y = Oe q E2 * Oe q E2 * (Oe q E1 * Oe q E4) * Y from fun Y => by ring]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    simp only [add_zero, zero_add]
    have ej : E4 = E2 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E2 by omega, show min (min E1 E2) E3 = E2 by omega, show min E1 E2 = E2 by omega, show min E3 E4 = E2 by omega, B6_diag, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E2 * Oe q E3 * Oe q E2 * Y = Oe q E2 * Oe q E2 * (Oe q E1 * Oe q E3) * Y from fun Y => by ring]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E2 * (Oe q E1 * Oe q E3 * Oe q E4) by ring, h2]
      exact Supp_one ν E1 E3 E4 (by omega) (by omega) (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [add_zero, zero_add]
    have ej : E4 = E3 := by omega
    unfold tq qb
    rw [show min (min (min E1 E2) E3) E4 = E3 by omega, show min (min E1 E2) E3 = E3 by omega, show min E3 E4 = E3 by omega, B6_pat34, ej]
    rw [show ∀ Y : SF q, Oe q E1 * Oe q E2 * Oe q E3 * Oe q E3 * Y = Oe q E3 * Oe q E3 * (Oe q E1 * Oe q E2) * Y from fun Y => by ring]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E3 * (Oe q E1 * Oe q E2 * Oe q E4) by ring, h3]
      exact Supp_one ν E1 E2 E4 (by omega) (by omega) (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · have hS : Supp ν (Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4) := by
      rw [show Oe q E1 * Oe q E2 * Oe q E3 * Oe q E4 = Oe q E4 * (Oe q E1 * Oe q E2 * Oe q E3) by ring, h4]
      exact Supp_one ν E1 E2 E3 (by omega) (by omega) (by omega)
    have htq : tq q m E1 E2 E3 E4 = 0 := by
      unfold tq
      exact eps_supp_split m ν h2ν hm1 hm _ _ hS H0 H1 m0 m1 hB
    rw [htq, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · exfalso; omega


lemma col0 (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (P : Prop) [Decidable P] (f : ℕ → ZMod q) :
    ∑ x ∈ s, (if a = x ∧ P then f x else 0) = if P then f a else 0 := by
  rw [Finset.sum_eq_single a (fun x _ hx => by rw [if_neg (fun h => hx h.1.symm)])
    (fun h => absurd ha h)]
  simp

lemma col1 (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ZMod q) :
    ∑ x ∈ s, ∑ y ∈ s, (if a = x ∧ P y then f y else 0) = ∑ y ∈ s, (if P y then f y else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  exact col0 s a ha (P y) (fun _ => f y)

lemma col2 (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (P : ℕ → ℕ → Prop) [∀ y z, Decidable (P y z)]
    (f : ℕ → ℕ → ZMod q) :
    ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, (if a = x ∧ P y z then f y z else 0)
      = ∑ y ∈ s, ∑ z ∈ s, (if P y z then f y z else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  exact col0 s a ha (P y z) (fun _ => f y z)

lemma qb_comb (m e x y : ℕ) : qb q m e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
    = qb q m e x y (UU q e + 3 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) + 4 * qb q m e x y (UU q e) + qb q m e x y (UU q e + 15 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) := by
  unfold qb
  rw [show Oe q e * Oe q e * (Oe q x * Oe q y) * (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
      = Oe q e * Oe q e * (Oe q x * Oe q y) * (UU q e + 3 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
        + PowerSeries.C 4 * (Oe q e * Oe q e * (Oe q x * Oe q y) * (UU q e))
        + Oe q e * Oe q e * (Oe q x * Oe q y) * (UU q e + 15 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) by rw [map_ofNat]; ring,
    eps_add, eps_add, eps_C_mul]

/-- Summing the pointwise parity rule over all ordered quadruples. -/
lemma quad_sum (m K L : ℕ) (b : ℕ → ZMod q) :
    ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), ((if E1 = E2 ∧ E1 = E3 ∧ E1 = E4 ∧ E1 < K then b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1 else 0)
    + (if E1 = E2 ∧ E1 < E3 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E3 * b E4 * hq q ^ (2 * E1 + E3 + E4 + 1) * qb q m E1 E3 E4 (UU q E1 + 3 * PowerSeries.C (hq q) * VV q E1 * (Pi q (min E3 E4) - Pi q E1)) else 0)
    + (if E1 = E3 ∧ E1 < E2 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E2 * b E4 * hq q ^ (2 * E1 + E2 + E4 + 1) * qb q m E1 E2 E4 (UU q E1) else 0)
    + (if E1 = E4 ∧ E1 < E2 ∧ E1 < E3 ∧ E1 < K then b E1 ^ 2 * b E2 * b E3 * hq q ^ (2 * E1 + E2 + E3 + 1) * qb q m E1 E2 E3 (UU q E1) else 0)
    + (if E2 = E3 ∧ E2 < E1 ∧ E2 < E4 ∧ E2 < K then b E2 ^ 2 * b E1 * b E4 * hq q ^ (2 * E2 + E1 + E4 + 1) * qb q m E2 E1 E4 (UU q E2) else 0)
    + (if E2 = E4 ∧ E2 < E1 ∧ E2 < E3 ∧ E2 < K then b E2 ^ 2 * b E1 * b E3 * hq q ^ (2 * E2 + E1 + E3 + 1) * qb q m E2 E1 E3 (UU q E2) else 0)
    + (if E3 = E4 ∧ E3 < E1 ∧ E3 < E2 ∧ E3 < K then b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1) * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3 * (Pi q (min E1 E2) - Pi q E3)) else 0))
      = ∑ e ∈ Finset.range (L + 1), (if e < K then b e ^ 4 * hq q ^ (4 * e + 1) * qa q m e else 0)
        + ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0) := by
  simp only [Finset.sum_add_distrib]
  have c4 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E1 = E2 ∧ E1 = E3 ∧ E1 = E4 ∧ E1 < K then b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1 else 0)
      = ∑ e ∈ Finset.range (L + 1), (if e < K then b e ^ 4 * hq q ^ (4 * e + 1) * qa q m e else 0) := by
    apply Finset.sum_congr rfl; intro E1 hE1
    rw [col2 _ E1 hE1 (fun E3 E4 => E1 = E3 ∧ E1 = E4 ∧ E1 < K)
      (fun _ _ => b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1),
      col1 _ E1 hE1 (fun E4 => E1 = E4 ∧ E1 < K) (fun _ => b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1),
      col0 _ E1 hE1 (E1 < K) (fun _ => b E1 ^ 4 * hq q ^ (4 * E1 + 1) * qa q m E1)]
  have c12 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E1 = E2 ∧ E1 < E3 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E3 * b E4 * hq q ^ (2 * E1 + E3 + E4 + 1) * qb q m E1 E3 E4 (UU q E1 + 3 * PowerSeries.C (hq q) * VV q E1 * (Pi q (min E3 E4) - Pi q E1)) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e + 3 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0) := by
    apply Finset.sum_congr rfl; intro E1 hE1
    exact col2 _ E1 hE1 (fun x y => E1 < x ∧ E1 < y ∧ E1 < K) (fun x y => b E1 ^ 2 * b x * b y
          * hq q ^ (2 * E1 + x + y + 1) * qb q m E1 x y (UU q E1 + 3 * PowerSeries.C (hq q) * VV q E1
            * (Pi q (min x y) - Pi q E1)))
  have c13 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E1 = E3 ∧ E1 < E2 ∧ E1 < E4 ∧ E1 < K then b E1 ^ 2 * b E2 * b E4 * hq q ^ (2 * E1 + E2 + E4 + 1) * qb q m E1 E2 E4 (UU q E1) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e) else 0) := by
    apply Finset.sum_congr rfl; intro E1 hE1
    apply Finset.sum_congr rfl; intro E2 _
    exact col1 _ E1 hE1 (fun y => E1 < E2 ∧ E1 < y ∧ E1 < K) (fun y => b E1 ^ 2 * b E2 * b y
          * hq q ^ (2 * E1 + E2 + y + 1) * qb q m E1 E2 y (UU q E1))
  have c14 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E1 = E4 ∧ E1 < E2 ∧ E1 < E3 ∧ E1 < K then b E1 ^ 2 * b E2 * b E3 * hq q ^ (2 * E1 + E2 + E3 + 1) * qb q m E1 E2 E3 (UU q E1) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e) else 0) := by
    apply Finset.sum_congr rfl; intro E1 hE1
    apply Finset.sum_congr rfl; intro E2 _
    apply Finset.sum_congr rfl; intro E3 _
    exact col0 _ E1 hE1 (E1 < E2 ∧ E1 < E3 ∧ E1 < K) (fun _ => b E1 ^ 2 * b E2 * b E3
          * hq q ^ (2 * E1 + E2 + E3 + 1) * qb q m E1 E2 E3 (UU q E1))
  have c23 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E2 = E3 ∧ E2 < E1 ∧ E2 < E4 ∧ E2 < K then b E2 ^ 2 * b E1 * b E4 * hq q ^ (2 * E2 + E1 + E4 + 1) * qb q m E2 E1 E4 (UU q E2) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E2 hE2
    apply Finset.sum_congr rfl; intro E1 _
    exact col1 _ E2 hE2 (fun y => E2 < E1 ∧ E2 < y ∧ E2 < K) (fun y => b E2 ^ 2 * b E1 * b y
          * hq q ^ (2 * E2 + E1 + y + 1) * qb q m E2 E1 y (UU q E2))
  have c24 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E2 = E4 ∧ E2 < E1 ∧ E2 < E3 ∧ E2 < K then b E2 ^ 2 * b E1 * b E3 * hq q ^ (2 * E2 + E1 + E3 + 1) * qb q m E2 E1 E3 (UU q E2) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro E2 hE2
    apply Finset.sum_congr rfl; intro E1 _
    apply Finset.sum_congr rfl; intro E3 _
    exact col0 _ E2 hE2 (E2 < E1 ∧ E2 < E3 ∧ E2 < K) (fun _ => b E2 ^ 2 * b E1 * b E3
          * hq q ^ (2 * E2 + E1 + E3 + 1) * qb q m E2 E1 E3 (UU q E2))
  have c34 : ∑ E1 ∈ Finset.range (L + 1), ∑ E2 ∈ Finset.range (L + 1), ∑ E3 ∈ Finset.range (L + 1), ∑ E4 ∈ Finset.range (L + 1), (if E3 = E4 ∧ E3 < E1 ∧ E3 < E2 ∧ E3 < K then b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1) * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3 * (Pi q (min E1 E2) - Pi q E3)) else 0) = ∑ e ∈ Finset.range (L + 1), ∑ x ∈ Finset.range (L + 1), ∑ y ∈ Finset.range (L + 1), (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1) * qb q m e x y (UU q e + 15 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0) := by
    have step : ∀ E1 E2 E3, E3 ∈ Finset.range (L + 1) → ∑ E4 ∈ Finset.range (L + 1), (if E3 = E4 ∧ E3 < E1 ∧ E3 < E2 ∧ E3 < K then b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1) * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3 * (Pi q (min E1 E2) - Pi q E3)) else 0)
        = if E3 < E1 ∧ E3 < E2 ∧ E3 < K then b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1)
          * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3
            * (Pi q (min E1 E2) - Pi q E3)) else 0 := by
      intro E1 E2 E3 hE3
      exact col0 _ E3 hE3 _ (fun _ => b E3 ^ 2 * b E1 * b E2 * hq q ^ (2 * E3 + E1 + E2 + 1)
          * qb q m E3 E1 E2 (UU q E3 + 15 * PowerSeries.C (hq q) * VV q E3
            * (Pi q (min E1 E2) - Pi q E3)))
    rw [Finset.sum_congr rfl (fun E1 _ => Finset.sum_congr rfl (fun E2 _ => Finset.sum_congr rfl
      (fun E3 hE3 => step E1 E2 E3 hE3)))]
    -- now: ∑ E1 ∑ E2 ∑ E3 f(E3; E1, E2) ; rename e := E3, x := E1, y := E2
    rw [Finset.sum_congr rfl (fun E1 _ => Finset.sum_comm), Finset.sum_comm]
  rw [c4, c12, c13, c14, c23, c24, c34]
  have comb : ∀ e x y : ℕ, (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1)
        * qb q m e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0)
      = (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1)
          * qb q m e x y (UU q e + 3 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0)
        + 4 * (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1)
          * qb q m e x y (UU q e) else 0)
        + (if e < x ∧ e < y ∧ e < K then b e ^ 2 * b x * b y * hq q ^ (2 * e + x + y + 1)
          * qb q m e x y (UU q e + 15 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0) := by
    intro e x y
    split_ifs
    · rw [qb_comb]; ring
    · ring
  simp only [comb, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end quad

end OMA.ZC

-- Part Q4
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order: kernel lemma. The coefficient `ε` of a quartic term with minimal level `e`
is a coefficient of an explicit series in `w`; the level `e` drops out (pair lemma). -/

section alg4k

lemma YG_alg_odd {R : Type} [CommRing R] (c h s j t1 t2 t3 t4 : R) (H1 : t1 = j)
    (H2 : 2 * t2 = j * (j - 1)) (H3 : 6 * t3 = j * (j - 1) * (j - 2))
    (H4 : 24 * t4 = j * (j - 1) * (j - 2) * (j - 3)) (hs : 3 * s = 4 * c ^ 2 - 1) (h2 : 2 * h = 1) :
    2 * c * ((-144*c^3*h^2 + 288*c^3*h - 144*c^2*h^2 - 264*c^2*h + 264*c^2 - 36*c*h^2*s - 36*c*h^2 + 72*c*h - 6*h + 6) * t1 + (-1440*c^3*h^2 + 1728*c^3 - 576*c^2*h^2 + 720*c^2 - 72*c*h^2*s - 72*c*h^2 + 72*c) * t2
      + (-3456*c^3*h^2 + 4320*c^3 - 576*c^2*h^2 + 720*c^2) * t3 + (-2304*c^3*h^2 + 2880*c^3) * t4) = 3 * ((2 * c * j + 1) * (2 * c * j) * (4 * c * j + 1) ^ 2) := by
  linear_combination (-192*c^4*h^2 + 240*c^4) * H4 + (-1152*c^4*h^2 + 1440*c^4 - 192*c^3*h^2 + 240*c^3) * H3 + (-1440*c^4*h^2 + 1728*c^4 - 576*c^3*h^2 + 720*c^3 - 72*c^2*h^2*s - 72*c^2*h^2 + 72*c^2) * H2 + (-288*c^4*h^2 + 576*c^4*h - 288*c^3*h^2 - 528*c^3*h + 528*c^3 - 72*c^2*h^2*s - 72*c^2*h^2 + 144*c^2*h - 12*c*h + 12*c) * H1 + (-24*c^2*h^2*j^2) * hs + (-96*c^4*h*j^4 - 96*c^4*h*j^2 - 48*c^4*j^4 - 48*c^4*j^2 + 288*c^4*j - 96*c^3*h*j^3 - 48*c^3*h*j - 48*c^3*j^3 - 288*c^3*j - 24*c^2*h*j^2 - 12*c^2*j^2 + 72*c^2*j - 6*c*j) * h2

lemma YV_alg_odd {R : Type} [CommRing R] (c h s j t1 t2 t3 t4 : R) (H1 : t1 = j)
    (H2 : 2 * t2 = j * (j - 1)) (H3 : 6 * t3 = j * (j - 1) * (j - 2))
    (H4 : 24 * t4 = j * (j - 1) * (j - 2) * (j - 3)) (hs : 3 * s = 4 * c ^ 2 - 1) (h2 : 2 * h = 1) :
    2 * c * ((72*c^2*h^2 + 72*c*h^2 + 18*h^2*s + 18*h^2) * t1 + (576*c^2*h^2 + 144*c*h^2) * t2
      + (576*c^2*h^2) * t3 + (0) * t4) = 3 * ((2 * c * j + 1) * (2 * c * j) * (4 * c * j + 1)) := by
  linear_combination (192*c^3*h^2) * H3 + (576*c^3*h^2 + 144*c^2*h^2) * H2 + (144*c^3*h^2 + 144*c^2*h^2 + 36*c*h^2*s + 36*c*h^2) * H1 + (12*c*h^2*j) * hs + (96*c^3*h*j^3 + 48*c^3*j^3 + 72*c^2*h*j^2 + 36*c^2*j^2 + 12*c*h*j + 6*c*j) * h2

lemma YG_alg_even {R : Type} [CommRing R] (c h s j t1 t2 t3 t4 : R) (H1 : t1 = j)
    (H2 : 2 * t2 = j * (j - 1)) (H3 : 6 * t3 = j * (j - 1) * (j - 2))
    (H4 : 24 * t4 = j * (j - 1) * (j - 2) * (j - 3)) (hs : 3 * s = 4 * c ^ 2 - 1) (h2 : 2 * h = 1) :
    2 * c * ((-144*c^3*h^2 + 288*c^3*h + 144*c^2*h^2 - 264*c^2*h - 36*c*h^2*s - 36*c*h^2 + 72*c*h - 6*h) * t1 + (-1440*c^3*h^2 + 1728*c^3 + 576*c^2*h^2 - 720*c^2 - 72*c*h^2*s - 72*c*h^2 + 72*c) * t2
      + (-3456*c^3*h^2 + 4320*c^3 + 576*c^2*h^2 - 720*c^2) * t3 + (-2304*c^3*h^2 + 2880*c^3) * t4) = 3 * ((2 * c * j) * (2 * c * j - 1) * (4 * c * j - 1) ^ 2) := by
  linear_combination (-192*c^4*h^2 + 240*c^4) * H4 + (-1152*c^4*h^2 + 1440*c^4 + 192*c^3*h^2 - 240*c^3) * H3 + (-1440*c^4*h^2 + 1728*c^4 + 576*c^3*h^2 - 720*c^3 - 72*c^2*h^2*s - 72*c^2*h^2 + 72*c^2) * H2 + (-288*c^4*h^2 + 576*c^4*h + 288*c^3*h^2 - 528*c^3*h - 72*c^2*h^2*s - 72*c^2*h^2 + 144*c^2*h - 12*c*h) * H1 + (-24*c^2*h^2*j^2) * hs + (-96*c^4*h*j^4 - 96*c^4*h*j^2 - 48*c^4*j^4 - 48*c^4*j^2 + 288*c^4*j + 96*c^3*h*j^3 + 48*c^3*h*j + 48*c^3*j^3 - 240*c^3*j - 24*c^2*h*j^2 - 12*c^2*j^2 + 72*c^2*j - 6*c*j) * h2

lemma YV_alg_even {R : Type} [CommRing R] (c h s j t1 t2 t3 t4 : R) (H1 : t1 = j)
    (H2 : 2 * t2 = j * (j - 1)) (H3 : 6 * t3 = j * (j - 1) * (j - 2))
    (H4 : 24 * t4 = j * (j - 1) * (j - 2) * (j - 3)) (hs : 3 * s = 4 * c ^ 2 - 1) (h2 : 2 * h = 1) :
    2 * c * ((72*c^2*h^2 - 72*c*h^2 + 18*h^2*s + 18*h^2) * t1 + (576*c^2*h^2 - 144*c*h^2) * t2
      + (576*c^2*h^2) * t3 + (0) * t4) = 3 * ((2 * c * j) * (2 * c * j - 1) * (4 * c * j - 1)) := by
  linear_combination (192*c^3*h^2) * H3 + (576*c^3*h^2 - 144*c^2*h^2) * H2 + (144*c^3*h^2 - 144*c^2*h^2 + 36*c*h^2*s + 36*c*h^2) * H1 + (12*c*h^2*j) * hs + (96*c^3*h*j^3 + 48*c^3*j^3 - 72*c^2*h*j^2 - 36*c^2*j^2 + 12*c*h*j + 6*c*j) * h2

end alg4k

section kernel4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- `G(W + 1)` with `G(t) = t (t - 1) (2t - 1)^2` (odd index). -/
def Gk1 (q : ℕ) (W : ℕ) : ZMod q := ((W : ZMod q) + 1) * W * (2 * W + 1) ^ 2

/-- `G(W)` (even index). -/
def Gk0 (q : ℕ) (W : ℕ) : ZMod q := (W : ZMod q) * (W - 1) * (2 * W - 1) ^ 2

lemma coeff_TsR3 (N : ℕ) :
    24 * PowerSeries.coeff N (Ts q * Rs q ^ 3)
      = (N : ZMod q) * ((N : ZMod q) - 1) * ((N : ZMod q) - 2) * ((N : ZMod q) - 3) := by
  induction N with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_Ts]; simp
  | succ N ih =>
    rw [coeff_succ_of_one_sub_X (Ts q * Rs q ^ 3) (Ts q * Rs q ^ 2)
      (by linear_combination (Ts q * Rs q ^ 2) * one_sub_X_mul_Rs (q := q))]
    have h3 := coeff_TsR2 (q := q) N
    push_cast
    linear_combination 4 * h3 + ih

lemma coeff_poly4 (a0 a1 a2 a3 : ZMod q) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.C a0 * Ts q + PowerSeries.C a1 * (Ts q * Rs q)
      + PowerSeries.C a2 * (Ts q * Rs q ^ 2) + PowerSeries.C a3 * (Ts q * Rs q ^ 3))
      = a0 * PowerSeries.coeff j (Ts q) + a1 * PowerSeries.coeff j (Ts q * Rs q)
        + a2 * PowerSeries.coeff j (Ts q * Rs q ^ 2) + a3 * PowerSeries.coeff j (Ts q * Rs q ^ 3) := by
  rw [map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]

/-- Kernel series of `6U - 18 h V (2c + 4c ρ)` (odd index: `R ↦ -1`). -/
noncomputable def YG (q : ℕ) (e : ℕ) : SF q :=
  6 * Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) (-1)
    - 18 * PowerSeries.C (hq q) * Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) (-1)
      (PowerSeries.C (sgv q e)) * (2 * (2 : SF q) ^ e + 4 * (2 : SF q) ^ e * Rs q)

noncomputable def YV (q : ℕ) (e : ℕ) : SF q :=
  18 * PowerSeries.C (hq q) * Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) (-1)
    (PowerSeries.C (sgv q e))

/-- Even index: only the `R`-free part (`R ↦ 0`). -/
noncomputable def YGe (q : ℕ) (e : ℕ) : SF q :=
  6 * Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
    - 18 * PowerSeries.C (hq q) * Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
      (PowerSeries.C (sgv q e)) * (2 * (2 : SF q) ^ e + 4 * (2 : SF q) ^ e * Rs q)

noncomputable def YVe (q : ℕ) (e : ℕ) : SF q :=
  18 * PowerSeries.C (hq q) * Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
    (PowerSeries.C (sgv q e))

lemma YG_eq (e : ℕ) : YG q e = PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) - 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) + 264*((2 : ZMod q) ^ e)^2 - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q) + 6)
      + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * Rs q
      + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2) * Rs q ^ 2
      + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * Rs q ^ 3 := by
  simp only [YG, Uform, Vform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one,
    map_zero]
  ring

lemma YV_eq (e : ℕ) : YV q e = PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2)
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 144*((2 : ZMod q) ^ e)*(hq q)^2) * Rs q
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * Rs q ^ 2
      + PowerSeries.C (0) * Rs q ^ 3 := by
  simp only [YV, Uform, Vform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one,
    map_zero]
  ring

lemma YGe_eq (e : ℕ) : YGe q e = PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) + 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q))
      + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * Rs q
      + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2) * Rs q ^ 2
      + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * Rs q ^ 3 := by
  simp only [YGe, Uform, Vform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one,
    map_zero]
  ring

lemma YVe_eq (e : ℕ) : YVe q e = PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2)
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 144*((2 : ZMod q) ^ e)*(hq q)^2) * Rs q
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * Rs q ^ 2
      + PowerSeries.C (0) * Rs q ^ 3 := by
  simp only [YVe, Uform, Vform, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, map_one,
    map_zero]
  ring

lemma YG_coeff_odd (e j : ℕ) :
    (2 : ZMod q) ^ (e + 1) * PowerSeries.coeff j (Ts q * YG q e) = 3 * Gk1 q (2 ^ (e + 1) * j) := by
  rw [YG_eq, show Ts q * (PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) - 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) + 264*((2 : ZMod q) ^ e)^2 - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q) + 6)
      + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * Rs q
      + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2) * Rs q ^ 2
      + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * Rs q ^ 3)
      = PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) - 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) + 264*((2 : ZMod q) ^ e)^2 - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q) + 6) * Ts q
        + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * (Ts q * Rs q)
        + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 - 576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 720*((2 : ZMod q) ^ e)^2) * (Ts q * Rs q ^ 2)
        + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * (Ts q * Rs q ^ 3) by ring]
  rw [coeff_poly4]
  have hs : 3 * sgv q e = 4 * ((2 : ZMod q) ^ e) ^ 2 - 1 := by
    rw [three_sgv, pow_succ, four_pow_F]; ring
  have key := YG_alg_odd ((2 : ZMod q) ^ e) (hq q) (sgv q e) (j : ZMod q) _ _ _ _ (coeff_Ts j)
    (coeff_TsR j) (coeff_TsR2 j) (coeff_TsR3 j) hs (two_mul_hq q)
  rw [Gk1]
  push_cast
  linear_combination key

lemma YG_series_odd (e : ℕ) :
    PowerSeries.C ((2 : ZMod q) ^ (e + 1)) * (Ts q * YG q e)
      = PowerSeries.C 3 * PowerSeries.mk (fun j => Gk1 q (2 ^ (e + 1) * j)) := by
  ext j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact YG_coeff_odd e j

lemma YV_coeff_odd (e j : ℕ) :
    (2 : ZMod q) ^ (e + 1) * PowerSeries.coeff j (Ts q * YV q e) = 3 * phi1 q (2 ^ (e + 1) * j) := by
  rw [YV_eq, show Ts q * (PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2)
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 144*((2 : ZMod q) ^ e)*(hq q)^2) * Rs q
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * Rs q ^ 2
      + PowerSeries.C (0) * Rs q ^ 3)
      = PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2) * Ts q
        + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 + 144*((2 : ZMod q) ^ e)*(hq q)^2) * (Ts q * Rs q)
        + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * (Ts q * Rs q ^ 2)
        + PowerSeries.C (0) * (Ts q * Rs q ^ 3) by ring]
  rw [coeff_poly4]
  have hs : 3 * sgv q e = 4 * ((2 : ZMod q) ^ e) ^ 2 - 1 := by
    rw [three_sgv, pow_succ, four_pow_F]; ring
  have key := YV_alg_odd ((2 : ZMod q) ^ e) (hq q) (sgv q e) (j : ZMod q) _ _ _ _ (coeff_Ts j)
    (coeff_TsR j) (coeff_TsR2 j) (coeff_TsR3 j) hs (two_mul_hq q)
  rw [phi1]
  push_cast
  linear_combination key

lemma YV_series_odd (e : ℕ) :
    PowerSeries.C ((2 : ZMod q) ^ (e + 1)) * (Ts q * YV q e)
      = PowerSeries.C 3 * PowerSeries.mk (fun j => phi1 q (2 ^ (e + 1) * j)) := by
  ext j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact YV_coeff_odd e j

lemma YG_coeff_even (e j : ℕ) :
    (2 : ZMod q) ^ (e + 1) * PowerSeries.coeff j (Ts q * YGe q e) = 3 * Gk0 q (2 ^ (e + 1) * j) := by
  rw [YGe_eq, show Ts q * (PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) + 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q))
      + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * Rs q
      + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2) * Rs q ^ 2
      + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * Rs q ^ 3)
      = PowerSeries.C (-144*((2 : ZMod q) ^ e)^3*(hq q)^2 + 288*((2 : ZMod q) ^ e)^3*(hq q) + 144*((2 : ZMod q) ^ e)^2*(hq q)^2 - 264*((2 : ZMod q) ^ e)^2*(hq q) - 36*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 36*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)*(hq q) - 6*(hq q)) * Ts q
        + PowerSeries.C (-1440*((2 : ZMod q) ^ e)^3*(hq q)^2 + 1728*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2*(sgv q e) - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 72*((2 : ZMod q) ^ e)) * (Ts q * Rs q)
        + PowerSeries.C (-3456*((2 : ZMod q) ^ e)^3*(hq q)^2 + 4320*((2 : ZMod q) ^ e)^3 + 576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 720*((2 : ZMod q) ^ e)^2) * (Ts q * Rs q ^ 2)
        + PowerSeries.C (-2304*((2 : ZMod q) ^ e)^3*(hq q)^2 + 2880*((2 : ZMod q) ^ e)^3) * (Ts q * Rs q ^ 3) by ring]
  rw [coeff_poly4]
  have hs : 3 * sgv q e = 4 * ((2 : ZMod q) ^ e) ^ 2 - 1 := by
    rw [three_sgv, pow_succ, four_pow_F]; ring
  have key := YG_alg_even ((2 : ZMod q) ^ e) (hq q) (sgv q e) (j : ZMod q) _ _ _ _ (coeff_Ts j)
    (coeff_TsR j) (coeff_TsR2 j) (coeff_TsR3 j) hs (two_mul_hq q)
  rw [Gk0]
  push_cast
  linear_combination key

lemma YG_series_even (e : ℕ) :
    PowerSeries.C ((2 : ZMod q) ^ (e + 1)) * (Ts q * YGe q e)
      = PowerSeries.C 3 * PowerSeries.mk (fun j => Gk0 q (2 ^ (e + 1) * j)) := by
  ext j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact YG_coeff_even e j

lemma YV_coeff_even (e j : ℕ) :
    (2 : ZMod q) ^ (e + 1) * PowerSeries.coeff j (Ts q * YVe q e) = 3 * phi0 q (2 ^ (e + 1) * j) := by
  rw [YVe_eq, show Ts q * (PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2)
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 144*((2 : ZMod q) ^ e)*(hq q)^2) * Rs q
      + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * Rs q ^ 2
      + PowerSeries.C (0) * Rs q ^ 3)
      = PowerSeries.C (72*((2 : ZMod q) ^ e)^2*(hq q)^2 - 72*((2 : ZMod q) ^ e)*(hq q)^2 + 18*(hq q)^2*(sgv q e) + 18*(hq q)^2) * Ts q
        + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2 - 144*((2 : ZMod q) ^ e)*(hq q)^2) * (Ts q * Rs q)
        + PowerSeries.C (576*((2 : ZMod q) ^ e)^2*(hq q)^2) * (Ts q * Rs q ^ 2)
        + PowerSeries.C (0) * (Ts q * Rs q ^ 3) by ring]
  rw [coeff_poly4]
  have hs : 3 * sgv q e = 4 * ((2 : ZMod q) ^ e) ^ 2 - 1 := by
    rw [three_sgv, pow_succ, four_pow_F]; ring
  have key := YV_alg_even ((2 : ZMod q) ^ e) (hq q) (sgv q e) (j : ZMod q) _ _ _ _ (coeff_Ts j)
    (coeff_TsR j) (coeff_TsR2 j) (coeff_TsR3 j) hs (two_mul_hq q)
  rw [phi0]
  push_cast
  linear_combination key

lemma YV_series_even (e : ℕ) :
    PowerSeries.C ((2 : ZMod q) ^ (e + 1)) * (Ts q * YVe q e)
      = PowerSeries.C 3 * PowerSeries.mk (fun j => phi0 q (2 ^ (e + 1) * j)) := by
  ext j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact YV_coeff_even e j

/-! Splitting `U`, `V`, `Π̃` into `expand A + R · expand B`. -/

/-- `Π̃_k = Π_k + 1 + 2R = 2^(k+1) + 2^(k+2) R(w^(2^(k+1)))`. -/
noncomputable def Pt (q : ℕ) (k : ℕ) : SF q := (2 : SF q) ^ (k + 1) + 2 ^ (k + 2) * ExR q (k + 1)

/-- Preimage of `Π̃_k` under `w ↦ w^(2^(e+1))`. -/
noncomputable def PtP (q : ℕ) (e k : ℕ) : SF q := (2 : SF q) ^ (k + 1) + 2 ^ (k + 2) * ExR q (k - e)

/-- `R`-free part and `R`-part of the preimage of `6U + 18 h V (Π_k - Π_e)`. -/
noncomputable def YA (q : ℕ) (e k : ℕ) : SF q :=
  6 * Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
    + 18 * PowerSeries.C (hq q) * Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
      (PowerSeries.C (sgv q e)) * (PtP q e k - PtP q e e)

noncomputable def YB (q : ℕ) (e k : ℕ) : SF q :=
  6 * (Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 1
      - Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0)
    + 18 * PowerSeries.C (hq q) * (Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 1
      (PowerSeries.C (sgv q e)) - Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0
      (PowerSeries.C (sgv q e))) * (PtP q e k - PtP q e e)

lemma Pi_sub_Pi (a b : ℕ) : Pi q a - Pi q b = Pt q a - Pt q b := by
  unfold Pi Pt; ring

lemma ExR_split (e k : ℕ) (h : e ≤ k) :
    ExR q (k + 1) = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (ExR q (k - e)) := by
  rw [ExR, ExR, expand_expand_pow]
  exact expand_congr (by rw [show e + 1 + (k - e) = k + 1 by omega]) _ _ _

lemma Pt_split (e k : ℕ) (h : e ≤ k) :
    Pt q k = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (PtP q e k) := by
  rw [Pt, PtP, ExR_split e k h]
  simp only [map_add, map_mul, map_pow, map_ofNat]

lemma PtP_self (e : ℕ) : PtP q e e = 2 * (2 : SF q) ^ e + 4 * (2 : SF q) ^ e * Rs q := by
  rw [PtP, Nat.sub_self, ExR_zero]; ring

lemma UU_split (e : ℕ) : UU q e
    = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1))
        (Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0)
      + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1))
        (Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 1
          - Uform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0) := by
  rw [UU, map_sub, Uform_map, Uform_map]
  simp only [PowerSeries.expand_C, map_pow, map_ofNat, expand_Rs_pow, map_zero, map_one]
  unfold Uform
  ring

lemma VV_split (e : ℕ) : VV q e
    = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1))
        (Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0 (PowerSeries.C (sgv q e)))
      + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1))
        (Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 1 (PowerSeries.C (sgv q e))
          - Vform (PowerSeries.C (hq q)) ((2 : SF q) ^ e) (Rs q) 0 (PowerSeries.C (sgv q e))) := by
  rw [VV, map_sub, Vform_map, Vform_map]
  simp only [PowerSeries.expand_C, map_pow, map_ofNat, expand_Rs_pow, map_zero, map_one]
  unfold Vform
  ring

lemma Y_split (e k : ℕ) (hk : e ≤ k) :
    6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q k - Pi q e)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (YA q e k)
        + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (YB q e k) := by
  rw [UU_split, VV_split, Pi_sub_Pi, Pt_split e k hk, Pt_split e e le_rfl, YA, YB]
  simp only [map_add, map_sub, map_mul, map_ofNat, PowerSeries.expand_C]
  ring

lemma YAB (e k : ℕ) (H : SF q) : Ts q * H * YA q e k - Ts q * H * YB q e k
    = H * (Ts q * YG q e) + (H * PtP q e k) * (Ts q * YV q e) := by
  rw [YA, YB, YG, YV, PtP_self]
  unfold Uform Vform
  ring

lemma YAe (e k : ℕ) (H : SF q) : Ts q * H * YA q e k
    = H * (Ts q * YGe q e) + (H * PtP q e k) * (Ts q * YVe q e) := by
  rw [YA, YGe, YVe, PtP_self]
  ring

/-- `ε` at an odd index `2^(e+1) ν + 1` of `expand A + R · expand B`. -/
lemma eps_split_odd (e ν0 : ℕ) (A B : SF q) :
    eps (2 ^ (e + 1) * ν0) (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) A
      + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) B)
      = -PowerSeries.coeff ν0 (A - B) := by
  rw [mul_comm (Rs q), eps_add, eps_mul_Rs, eps_eq, coeff_expand_odd, coeff_expand_mul_self,
    coeff_expand_mul_self, map_sub]
  ring

/-- `ε` at an even index `n = m + 1 = 2^(e+1) ν`: only the `R`-free part. -/
lemma eps_split_even (e ν0 m : ℕ) (hm : m + 1 = 2 ^ (e + 1) * ν0) (A B : SF q) :
    eps m (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) A
      + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) B) = PowerSeries.coeff ν0 A := by
  rw [mul_comm (Rs q), eps_add, eps_mul_Rs, eps_eq, coeff_expand_pred e ν0 m hm,
    coeff_expand_pred e ν0 m hm, hm, coeff_expand_mul_self]
  ring

lemma coeff_expand_mul_mk (p : ℕ) (hp : p ≠ 0) (ν0 : ℕ) (H : SF q) (g : ℕ → ZMod q) :
    PowerSeries.coeff (p * ν0) (PowerSeries.expand p hp H * PowerSeries.mk g)
      = PowerSeries.coeff ν0 (H * PowerSeries.mk (fun j => g (p * j))) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i (PowerSeries.expand p hp H)
        * PowerSeries.coeff k (PowerSeries.mk g)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i H * PowerSeries.coeff k (PowerSeries.mk (fun j => g (p * j)))),
    sum_range_mul_reindex p ν0 (Nat.pos_of_ne_zero hp)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [coeff_expand_mul_self, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Nat.mul_sub]
  · intro W hW
    rw [PowerSeries.coeff_expand, if_neg hW, zero_mul]

/-- The `e`-free value of a quartic term: `coeff_N (H · (G + Π̃_k φ))` (odd index). -/
noncomputable def Rt (q : ℕ) (H : SF q) (k N : ℕ) : ZMod q :=
  PowerSeries.coeff N (H * (PowerSeries.mk (Gk1 q) + Pt q k * PowerSeries.mk (phi1 q)))

/-- Even index `n`: `coeff_n (H · (G + Π̃_k φ))` with `G(W), φ(W)`. -/
noncomputable def RtE (q : ℕ) (H : SF q) (k n : ℕ) : ZMod q :=
  PowerSeries.coeff n (H * (PowerSeries.mk (Gk0 q) + Pt q k * PowerSeries.mk (phi0 q)))

lemma Rt_split (e k ν0 : ℕ) (hk : e ≤ k) (H : SF q) :
    Rt q (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H) k (2 ^ (e + 1) * ν0)
      = PowerSeries.coeff ν0 (H * PowerSeries.mk (fun j => Gk1 q (2 ^ (e + 1) * j)))
        + PowerSeries.coeff ν0 ((H * PtP q e k)
          * PowerSeries.mk (fun j => phi1 q (2 ^ (e + 1) * j))) := by
  rw [Rt, Pt_split e k hk, mul_add, map_add, coeff_expand_mul_mk, ← mul_assoc, ← map_mul,
    coeff_expand_mul_mk]

lemma RtE_split (e k ν0 : ℕ) (hk : e ≤ k) (H : SF q) :
    RtE q (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H) k (2 ^ (e + 1) * ν0)
      = PowerSeries.coeff ν0 (H * PowerSeries.mk (fun j => Gk0 q (2 ^ (e + 1) * j)))
        + PowerSeries.coeff ν0 ((H * PtP q e k)
          * PowerSeries.mk (fun j => phi0 q (2 ^ (e + 1) * j))) := by
  rw [RtE, Pt_split e k hk, mul_add, map_add, coeff_expand_mul_mk, ← mul_assoc, ← map_mul,
    coeff_expand_mul_mk]

lemma coeff_mul_C (n : ℕ) (H F : SF q) (a : ZMod q) :
    PowerSeries.coeff n (H * (PowerSeries.C a * F)) = a * PowerSeries.coeff n (H * F) := by
  rw [mul_left_comm, PowerSeries.coeff_C_mul]

lemma split_prod (e : ℕ) (H A B : SF q) :
    PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q) * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H * (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) A + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) B)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * H * A) + Rs q * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Ts q * H * B) := by
  simp only [map_mul]; ring

/-- Kernel lemma, odd index. -/
lemma kernel_odd [Fact q.Prime] (e k ν0 : ℕ) (hk : e ≤ k) (H : SF q) :
    (2 : ZMod q) ^ (e + 1) * eps (2 ^ (e + 1) * ν0) (Oe q e * Oe q e * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H
        * (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q k - Pi q e)))
      = -3 * Rt q (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H) k (2 ^ (e + 1) * ν0) := by
  rw [Oe_sq_Ts, Y_split e k hk, split_prod, eps_split_odd, YAB, Rt_split e k ν0 hk]
  have hG := congrArg (PowerSeries.coeff ν0) (congrArg (fun F => H * F) (YG_series_odd (q := q) e))
  have hV := congrArg (PowerSeries.coeff ν0)
    (congrArg (fun F => (H * PtP q e k) * F) (YV_series_odd (q := q) e))
  simp only [coeff_mul_C] at hG hV
  rw [map_add]
  linear_combination -hG - hV

/-- Kernel lemma, even index `n = m + 1 = 2^(e+1) ν`. -/
lemma kernel_even [Fact q.Prime] (e k ν0 m : ℕ) (hk : e ≤ k) (hm : m + 1 = 2 ^ (e + 1) * ν0)
    (H : SF q) :
    (2 : ZMod q) ^ (e + 1) * eps m (Oe q e * Oe q e * PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H
        * (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q k - Pi q e)))
      = 3 * RtE q (PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) H) k (2 ^ (e + 1) * ν0) := by
  rw [Oe_sq_Ts, Y_split e k hk, split_prod, eps_split_even e ν0 m hm, YAe, RtE_split e k ν0 hk]
  have hG := congrArg (PowerSeries.coeff ν0) (congrArg (fun F => H * F) (YG_series_even (q := q) e))
  have hV := congrArg (PowerSeries.coeff ν0)
    (congrArg (fun F => (H * PtP q e k) * F) (YV_series_even (q := q) e))
  simp only [coeff_mul_C] at hG hV
  rw [map_add]
  linear_combination hG + hV

/-- Pair lemma (odd index): `2^(e+1)` times the `{e, e, x, y}` value does not depend on `e`. -/
lemma qb_pair_odd [Fact q.Prime] (e x y ν0 : ℕ) (hx : e < x) (hy : e < y) :
    (2 : ZMod q) ^ (e + 1) * qb q (2 ^ (e + 1) * ν0) e x y
        (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
      = -3 * Rt q (Oe q x * Oe q y) (min x y) (2 ^ (e + 1) * ν0) := by
  have hxy : Oe q x * Oe q y = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Oe q (x - e - 1) * Oe q (y - e - 1)) := by
    rw [map_mul, ← Oe_split e x hx, ← Oe_split e y hy]
  unfold qb
  rw [hxy]
  exact kernel_odd e (min x y) ν0 (le_min hx.le hy.le) _

lemma qb_pair_even [Fact q.Prime] (e x y ν0 m : ℕ) (hx : e < x) (hy : e < y)
    (hm : m + 1 = 2 ^ (e + 1) * ν0) :
    (2 : ZMod q) ^ (e + 1) * qb q m e x y
        (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
      = 3 * RtE q (Oe q x * Oe q y) (min x y) (2 ^ (e + 1) * ν0) := by
  have hxy : Oe q x * Oe q y = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) (Oe q (x - e - 1) * Oe q (y - e - 1)) := by
    rw [map_mul, ← Oe_split e x hx, ← Oe_split e y hy]
  unfold qb
  rw [hxy]
  exact kernel_even e (min x y) ν0 m (le_min hx.le hy.le) hm _

lemma qa_six (m e : ℕ) : 6 * qa q m e = eps m (Oe q e * Oe q e * (Oe q e * Oe q e)
    * (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q e - Pi q e))) := by
  rw [sub_self, mul_zero, add_zero, show Oe q e * Oe q e * (Oe q e * Oe q e) * (6 * UU q e)
    = PowerSeries.C 6 * (Oe q e * Oe q e * Oe q e * Oe q e * UU q e) by rw [map_ofNat]; ring,
    eps_C_mul, qa]

lemma qa_odd [Fact q.Prime] (e ν0 : ℕ) :
    6 * (2 : ZMod q) ^ (e + 1) * qa q (2 ^ (e + 1) * ν0) e
      = -3 * Rt q (Oe q e * Oe q e) e (2 ^ (e + 1) * ν0) := by
  have h := kernel_odd (q := q) e e ν0 le_rfl (Ts q)
  rw [← Oe_sq_Ts] at h
  rw [mul_comm 6, mul_assoc, qa_six, h]

lemma qa_even [Fact q.Prime] (e ν0 m : ℕ) (hm : m + 1 = 2 ^ (e + 1) * ν0) :
    6 * (2 : ZMod q) ^ (e + 1) * qa q m e = 3 * RtE q (Oe q e * Oe q e) e (2 ^ (e + 1) * ν0) := by
  have h := kernel_even (q := q) e e ν0 m le_rfl hm (Ts q)
  rw [← Oe_sq_Ts] at h
  rw [mul_comm 6, mul_assoc, qa_six, h]

end kernel4

end OMA.ZC

-- Part Q5
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section eval4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma small_ne_zero [Fact q.Prime] (k : ℕ) (hk0 : 0 < k) (hkq : k < q) : (k : ZMod q) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk0 h) (by omega)

lemma two_pow_ne_zero' [Fact q.Prime] (x : ℕ) : (2 : ZMod q) ^ x ≠ 0 := by
  apply pow_ne_zero
  intro h
  have := two_mul_hq q
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma coeff_mk_mul (g : ℕ → ZMod q) (H : SF q) (J : ℕ) :
    PowerSeries.coeff J (PowerSeries.mk g * H)
      = ∑ k ∈ Finset.range (J + 1), g k * PowerSeries.coeff (J - k) H := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff i (PowerSeries.mk g) * PowerSeries.coeff k H)]
  simp only [PowerSeries.coeff_mk]

lemma coeff_TsPtP (x m : ℕ) :
    PowerSeries.coeff m (Ts q * PtP q x x) = 2 * (2 : ZMod q) ^ x * (m : ZMod q) ^ 2 := by
  rw [PtP_self, show Ts q * (2 * (2 : SF q) ^ x + 4 * (2 : SF q) ^ x * Rs q)
      = PowerSeries.C (2 * (2 : ZMod q) ^ x) * Ts q + PowerSeries.C (4 * (2 : ZMod q) ^ x) * (Ts q * Rs q)
      by simp only [map_mul, map_pow, map_ofNat]; ring,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_Ts]
  linear_combination (2 * (2 : ZMod q) ^ x) * coeff_TsR (q := q) m

lemma coeff_Os' (m : ℕ) : PowerSeries.coeff m (Os q) = if m % 2 = 1 then 1 else 0 := by
  rw [Os, PowerSeries.coeff_mk]

lemma coeff_one_sub_X_sq (F G : SF q) (h : (1 - PowerSeries.X ^ 2) * F = G) (m : ℕ) :
    PowerSeries.coeff (m + 2) F = PowerSeries.coeff m F + PowerSeries.coeff (m + 2) G := by
  rw [← h, sub_mul, one_mul, map_sub, coeff_X_sq_mul]; ring

lemma coeff_OR (m : ℕ) :
    PowerSeries.coeff m (Os q * (1 + 2 * ExR q 1)) = if m % 2 = 1 then (m : ZMod q) else 0 := by
  have hG : (1 - PowerSeries.X ^ 2) * (Os q * (1 + 2 * ExR q 1)) = Os q * (1 + PowerSeries.X ^ 2) := by
    linear_combination (2 * Os q) * one_sub_X_sq_mul_ExR1 (q := q)
  have c0 : PowerSeries.coeff 0 (Os q * (1 + 2 * ExR q 1)) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_Os, zero_mul]
  have hX2 : ∀ n, PowerSeries.coeff (n + 2) (Os q * (1 + PowerSeries.X ^ 2))
      = PowerSeries.coeff (n + 2) (Os q) + PowerSeries.coeff n (Os q) := by
    intro n
    rw [mul_add, mul_one, map_add, mul_comm (Os q) (PowerSeries.X ^ 2), coeff_X_sq_mul]
  have hX1 : PowerSeries.coeff 1 (Os q * (1 + PowerSeries.X ^ 2)) = 1 := by
    rw [mul_add, mul_one, map_add, mul_comm (Os q) (PowerSeries.X ^ 2), PowerSeries.coeff_X_pow_mul',
      if_neg (by norm_num), add_zero, coeff_Os']
    simp
  have hF1 : PowerSeries.coeff 1 ((1 - PowerSeries.X ^ 2) * (Os q * (1 + 2 * ExR q 1)))
      = PowerSeries.coeff 1 (Os q * (1 + 2 * ExR q 1)) := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by norm_num), sub_zero]
  have c1 : PowerSeries.coeff 1 (Os q * (1 + 2 * ExR q 1)) = 1 := by
    have h1 := congrArg (PowerSeries.coeff 1) hG
    rw [hF1, hX1] at h1
    exact h1
  have step : ∀ m, PowerSeries.coeff (m + 2) (Os q * (1 + 2 * ExR q 1))
      = PowerSeries.coeff m (Os q * (1 + 2 * ExR q 1)) + (if m % 2 = 1 then 2 else 0) := by
    intro m
    rw [coeff_one_sub_X_sq _ _ hG, hX2, coeff_Os', coeff_Os', show (m + 2) % 2 = m % 2 by omega]
    split_ifs <;> ring
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rw [c0]; simp
    | 1 => rw [c1]; simp
    | k + 2 =>
      rw [step, ih k (by omega), show (k + 2) % 2 = k % 2 by omega]
      split_ifs <;> push_cast <;> ring

lemma dvd_sub_iff_of_dvd' (a N W : ℕ) (hW : W ≤ N) (hN : a ∣ N) : a ∣ N - W ↔ a ∣ W :=
  dvd_sub_iff_of_dvd a N W hW hN

/-- Digit sums below level `K`: reduction to odd multiples (any kernel). -/
lemma Psi_gen_low (y J : ℕ) (f : ℕ → ZMod q) :
    ∑ W ∈ Finset.range (2 ^ (y + 1) * J + 1),
        (if 2 ^ y ∣ 2 ^ (y + 1) * J - W ∧ ¬ 2 ^ (y + 1) ∣ 2 ^ (y + 1) * J - W then f W else 0)
      = ∑ i ∈ Finset.range (2 * J + 1), if ¬ 2 ∣ i then f (2 ^ y * i) else 0 := by
  set N := 2 ^ (y + 1) * J with hNdef
  have hN1 : 2 ^ (y + 1) ∣ N := dvd_mul_right _ _
  have step1 : ∑ W ∈ Finset.range (N + 1),
      (if 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W then f W else 0) = ∑ W ∈ Finset.range (N + 1),
      if 2 ^ y ∣ W ∧ ¬ 2 ^ (y + 1) ∣ W then f W else 0 := by
    apply Finset.sum_congr rfl
    intro W hW
    have hle : W ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
    have e1 := dvd_sub_iff_of_dvd (2 ^ y) N W hle ((pow_dvd_pow 2 (Nat.le_succ y)).trans hN1)
    have e2 := dvd_sub_iff_of_dvd (2 ^ (y + 1)) N W hle hN1
    by_cases hc : 2 ^ y ∣ W ∧ ¬ 2 ^ (y + 1) ∣ W
    · rw [if_pos (show 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W from
        ⟨e1.mpr hc.1, fun h => hc.2 (e2.mp h)⟩), if_pos hc]
    · rw [if_neg (fun h : 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W =>
        hc ⟨e1.mp h.1, fun h' => h.2 (e2.mpr h')⟩), if_neg hc]
  rw [step1, show N = 2 ^ y * (2 * J) by rw [hNdef, pow_succ]; ring,
    sum_range_mul_reindex (2 ^ y) (2 * J) (by positivity)]
  · apply Finset.sum_congr rfl
    intro i _
    have hiff := Val_mul_iff y 0 i
    rw [add_zero] at hiff
    unfold Val at hiff
    simp only [pow_zero, zero_add, pow_one, one_dvd, true_and] at hiff
    by_cases hv : ¬ 2 ∣ i
    · rw [if_pos (hiff.mpr hv), if_pos hv]
    · rw [if_neg (fun h => hv (hiff.mp h)), if_neg hv]
  · intro W hW
    rw [if_neg (fun h => hW h.1)]

/-- Digit sum with kernel `(W+1) W φ(W+1)`. -/
def Psi2 (q : ℕ) (y N : ℕ) : ZMod q :=
  ∑ W ∈ Finset.range (N + 1),
    if 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W then ((W : ZMod q) + 1) * W * phi1 q W else 0

lemma Rt_sq_sum (x J : ℕ) :
    Rt q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = ∑ k ∈ Finset.range (J + 1), (Gk1 q (2 ^ (x + 1) * k) * ((J : ZMod q) - k)
        + phi1 q (2 ^ (x + 1) * k) * (2 * (2 : ZMod q) ^ x * ((J : ZMod q) - k) ^ 2)) := by
  rw [Oe_sq_Ts, Rt_split x x J le_rfl, mul_comm (Ts q), mul_comm (Ts q * PtP q x x), coeff_mk_mul,
    coeff_mk_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_Ts, coeff_TsPtP, Nat.cast_sub hk']

lemma E3_free (x J : ℕ) (A : ZMod q) :
    3 * ∑ k ∈ Finset.range (J + 1), (Gk1 q (2 ^ (x + 1) * k) * (A - k)
        + phi1 q (2 ^ (x + 1) * k) * (2 * (2 : ZMod q) ^ x * (A - k) ^ 2)) = 24*A^2*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 + 48*A^2*(J : ZMod q)^3*((2 : ZMod q) ^ x)^4 + 24*A^2*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 + 24*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 + 36*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + 6*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 + 12*A^2*(J : ZMod q)*((2 : ZMod q) ^ x)^3 + 6*A^2*(J : ZMod q)*((2 : ZMod q) ^ x)^2 + 12*A*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 + 24*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 + 12*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 + 12*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + 18*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 + 3*A*(J : ZMod q)^2*((2 : ZMod q) ^ x) + 6*A*(J : ZMod q)*((2 : ZMod q) ^ x)^2 + 3*A*(J : ZMod q)*((2 : ZMod q) ^ x) - 16*(J : ZMod q)^6*((2 : ZMod q) ^ x)^4 - 48*(J : ZMod q)^5*((2 : ZMod q) ^ x)^4 - 24*(J : ZMod q)^5*((2 : ZMod q) ^ x)^3 - 40*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 - 60*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 - 12*(J : ZMod q)^4*((2 : ZMod q) ^ x)^2 - 40*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 - 24*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 - 2*(J : ZMod q)^3*((2 : ZMod q) ^ x) + 8*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 - 12*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 - 3*(J : ZMod q)^2*((2 : ZMod q) ^ x) + 4*(J : ZMod q)*((2 : ZMod q) ^ x)^3 - (J : ZMod q)*((2 : ZMod q) ^ x) := by
  induction J with
  | zero => simp [Gk1, phi1]
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold Gk1 phi1
    push_cast
    ring

lemma Rt_sq_zero [Fact q.Prime] (hq11 : 11 ≤ q) (x J : ℕ)
    (hM0 : (((((2 ^ (x + 1) * J : ℕ)) : ZMod q)) + 1) * ((((2 ^ (x + 1) * J : ℕ)) : ZMod q)) = 0) :
    Rt q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = 0 := by
  have h2 := E3_free (q := q) x J (J : ZMod q)
  rw [← Rt_sq_sum] at h2
  push_cast at hM0
  have key : (6 * (2 : ZMod q) ^ x) * Rt q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = 0 := by
    linear_combination (2 * (2 : ZMod q) ^ x) * h2 + (4*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 + 4*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 - 8*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + (J : ZMod q)^2*((2 : ZMod q) ^ x) - 4*(J : ZMod q)*((2 : ZMod q) ^ x)^2 + 4*((2 : ZMod q) ^ x)^3 - ((2 : ZMod q) ^ x)) * hM0
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' x h6
  · exact h

lemma Oe_Pt (x : ℕ) : Oe q x * Pt q x = PowerSeries.C ((2 : ZMod q) ^ (x + 1))
    * PowerSeries.expand (2 ^ x) (pow2_ne x) (Os q * (1 + 2 * ExR q 1)) := by
  have hE : ExR q (x + 1) = PowerSeries.expand (2 ^ x) (pow2_ne x) (ExR q 1) := by
    rw [ExR, ExR, expand_expand_pow]
  rw [Pt, hE, Oe]
  simp only [map_mul, map_add, map_one, map_ofNat, map_pow]
  ring

lemma A_sum (x J : ℕ) :
    PowerSeries.coeff (2 ^ (x + 1) * J) (Oe q x * (PowerSeries.mk (Gk1 q) + Pt q x * PowerSeries.mk (phi1 q)))
      = ∑ i ∈ Finset.range (2 * J + 1), (if i % 2 = 1 then Gk1 q (2 ^ x * i)
          + (2 : ZMod q) ^ (x + 1) * (((2 * J : ℕ) : ZMod q) - i) * phi1 q (2 ^ x * i) else 0) := by
  rw [mul_add, ← mul_assoc, Oe_Pt, map_add, mul_assoc, PowerSeries.coeff_C_mul, Oe,
    show 2 ^ (x + 1) * J = 2 ^ x * (2 * J) by rw [pow_succ]; ring, coeff_expand_mul_mk,
    coeff_expand_mul_mk, mul_comm (Os q), mul_comm (Os q * (1 + 2 * ExR q 1)), coeff_mk_mul, coeff_mk_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  beta_reduce
  have hi' : i ≤ 2 * J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_Os', coeff_OR, show (2 * J - i) % 2 = i % 2 by omega, Nat.cast_sub hi']
  split_ifs <;> ring

lemma A_free (x J : ℕ) (A : ZMod q) :
    ∑ i ∈ Finset.range (2 * J + 1), (if i % 2 = 1 then Gk1 q (2 ^ x * i)
        + (2 : ZMod q) ^ (x + 1) * (A - i) * phi1 q (2 ^ x * i) else 0) = 8*A*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 + 8*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 - 4*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 + 2*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 - 2*A*(J : ZMod q)*((2 : ZMod q) ^ x)^3 + 4*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 + 4*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 - 2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + (J : ZMod q)^2*((2 : ZMod q) ^ x) - (J : ZMod q)*((2 : ZMod q) ^ x)^2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, if_pos (by omega), if_neg (by omega)]
    unfold Gk1 phi1
    push_cast
    ring

lemma A_val (x J : ℕ) :
    4 * (2 : ZMod q) ^ x * PowerSeries.coeff (2 ^ (x + 1) * J)
        (Oe q x * (PowerSeries.mk (Gk1 q) + Pt q x * PowerSeries.mk (phi1 q)))
      = -2 * ((2 : ZMod q) ^ x) ^ 2 * phi1 q (2 ^ (x + 1) * J) + ((((2 ^ (x + 1) * J : ℕ) : ZMod q) + 1) * ((2 ^ (x + 1) * J : ℕ) : ZMod q) * phi1 q (2 ^ (x + 1) * J)) := by
  rw [A_sum, A_free]
  unfold phi1
  push_cast
  ring

/-- Convolution with `O_y` (`x < y`, `2^(x+1) | N`). -/
lemma Rt_conv (x y N : ℕ) (hxy : x < y) (hN : 2 ^ (x + 1) ∣ N) :
    4 * (2 : ZMod q) ^ x * Rt q (Oe q x * Oe q y) x N
      = -2 * ((2 : ZMod q) ^ x) ^ 2 * Psi q y N + Psi2 q y N := by
  rw [Rt, show Oe q x * Oe q y * (PowerSeries.mk (Gk1 q) + Pt q x * PowerSeries.mk (phi1 q))
      = (Oe q x * (PowerSeries.mk (Gk1 q) + Pt q x * PowerSeries.mk (phi1 q))) * Oe q y by ring,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i (Oe q x * (PowerSeries.mk (Gk1 q) + Pt q x * PowerSeries.mk (phi1 q)))
        * PowerSeries.coeff k (Oe q y)) N, Psi, Psi2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro W hW
  have hle : W ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
  rw [coeff_Oe]
  by_cases hv : 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W
  · rw [if_pos hv, if_pos hv, if_pos hv, mul_one]
    have h1 : 2 ^ (x + 1) ∣ N - W := (pow_dvd_pow 2 (by omega)).trans hv.1
    obtain ⟨J, hJ⟩ := (dvd_sub_iff_of_dvd _ N W hle hN).mp h1
    rw [hJ]
    have := A_val (q := q) x J
    push_cast at this ⊢
    linear_combination this
  · rw [if_neg hv, if_neg hv, if_neg hv]; ring

lemma Psi2_low (y J : ℕ) : 3 * Psi2 q y (2 ^ (y + 1) * J) = 32*(J : ZMod q)^6*((2 : ZMod q) ^ y)^5 + 48*(J : ZMod q)^5*((2 : ZMod q) ^ y)^4 - 40*(J : ZMod q)^4*((2 : ZMod q) ^ y)^5 + 24*(J : ZMod q)^4*((2 : ZMod q) ^ y)^3 - 40*(J : ZMod q)^3*((2 : ZMod q) ^ y)^4 + 4*(J : ZMod q)^3*((2 : ZMod q) ^ y)^2 + 14*(J : ZMod q)^2*((2 : ZMod q) ^ y)^5 - 12*(J : ZMod q)^2*((2 : ZMod q) ^ y)^3 + 7*(J : ZMod q)*((2 : ZMod q) ^ y)^4 - (J : ZMod q)*((2 : ZMod q) ^ y)^2 := by
  have hg := Psi_gen_low (q := q) y J (fun W => (((W : ZMod q) + 1) * W * phi1 q W))
  rw [Psi2, hg]
  clear hg
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, mul_add, ih, if_pos (by omega), if_neg (by omega)]
    unfold phi1
    push_cast
    ring

lemma Psi2_low_zero [Fact q.Prime] (hq11 : 11 ≤ q) (y J : ℕ)
    (hM0 : (((((2 ^ (y + 1) * J : ℕ)) : ZMod q)) + 1) * ((((2 ^ (y + 1) * J : ℕ)) : ZMod q)) = 0) : Psi2 q y (2 ^ (y + 1) * J) = 0 := by
  have h2 := Psi2_low (q := q) y J
  push_cast at hM0
  have key : (6 * (2 : ZMod q) ^ y) * Psi2 q y (2 ^ (y + 1) * J) = 0 := by
    linear_combination (2 * (2 : ZMod q) ^ y) * h2 + (16*(J : ZMod q)^4*((2 : ZMod q) ^ y)^4 + 16*(J : ZMod q)^3*((2 : ZMod q) ^ y)^3 - 20*(J : ZMod q)^2*((2 : ZMod q) ^ y)^4 + 4*(J : ZMod q)^2*((2 : ZMod q) ^ y)^2 - 10*(J : ZMod q)*((2 : ZMod q) ^ y)^3 + 7*((2 : ZMod q) ^ y)^4 - ((2 : ZMod q) ^ y)^2) * hM0
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' y h6
  · exact h

end eval4

end OMA.ZC

-- Part Q6
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order at `n (n - 1) = 0`, odd index: assembly. -/

section assembly4

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma hq_pow5_ne_one [hp : Fact q.Prime] (hq31 : q ≠ 31) : hq q ^ 5 ≠ 1 := by
  intro h
  have h2 : (2 : ZMod q) ^ 5 = 1 := by
    have := congrArg (fun z => (2 : ZMod q) ^ 5 * z) h
    rw [← mul_pow, two_mul_hq, one_pow, mul_one] at this
    exact this.symm
  have hd := dvd_of_two_pow_eq_one (q := q) 5 h2
  norm_num at hd
  exact hq31 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hd)

lemma two_ne_one_Z [Fact q.Prime] (hq11 : 11 ≤ q) : (2 : ZMod q) ≠ 1 := by
  simpa using two_pow_ne_one (q := q) hq11 1 le_rfl (by norm_num)

/-- `Σ_{x<K} S_x (1 - 2^x) = 52 K / 21`. -/
lemma LS1 [Fact q.Prime] (hq11 : 11 ≤ q) (L K : ℕ) (hKL : K ≤ L) (h2K : (2 : ZMod q) ^ K = 1) :
    21 * ∑ x ∈ Finset.range K,
        (∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x = 52 * K := by
  rw [Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.range K,
      21 * ((∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x)
        = 52 - 10 * 2 ^ x - 98 * hq q ^ x + 80 * (hq q ^ 2) ^ x - 24 * (hq q ^ 3) ^ x := by
    intro x hx
    have hxK : x ≤ K := (Finset.mem_range.mp hx).le
    have hS := S_closed (q := q) L K hKL x hxK
    rw [cf_one L x (by omega), pow_swap (hq q) 2 x, pow_swap (hq q) 3 x]
    have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    set u := hq q ^ x
    linear_combination (1 - (2 : ZMod q) ^ x) * hS + (24 * u ^ 2 - 56 * u + 42) * hts
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  rw [geom_zero 2 (two_ne_one_Z hq11) K h2K,
    geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K (hq_K K h2K),
    geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K (hq_pow_K K h2K 2),
    geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K (hq_pow_K K h2K 3)]
  ring

/-- `Σ_{x<K} S_x (1 - 2^x) 4^(-x) = 0` (needs `q ≠ 31`). -/
lemma LS2 [Fact q.Prime] (hq11 : 11 ≤ q) (hq31 : q ≠ 31) (L K : ℕ) (hKL : K ≤ L)
    (h2K : (2 : ZMod q) ^ K = 1) :
    ∑ x ∈ Finset.range K,
        (∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x * (hq q ^ x) ^ 2 = 0 := by
  have hterm : ∀ x ∈ Finset.range K,
      21 * ((∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x * (hq q ^ x) ^ 2)
        = 52 * (hq q ^ 2) ^ x - 10 * hq q ^ x - 98 * (hq q ^ 3) ^ x + 80 * (hq q ^ 4) ^ x
          - 24 * (hq q ^ 5) ^ x := by
    intro x hx
    have hxK : x ≤ K := (Finset.mem_range.mp hx).le
    have hS := S_closed (q := q) L K hKL x hxK
    rw [cf_one L x (by omega), pow_swap (hq q) 2 x, pow_swap (hq q) 3 x, pow_swap (hq q) 4 x,
      pow_swap (hq q) 5 x]
    have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    set u := hq q ^ x
    linear_combination (1 - (2 : ZMod q) ^ x) * u ^ 2 * hS + (24 * u ^ 4 - 56 * u ^ 3 + 42 * u ^ 2 - 10 * u) * hts
  have h21 : (21 : ZMod q) ≠ 0 := by
    have h3 : ((3 : ℕ) : ZMod q) ≠ 0 := small_ne_zero (q := q) 3 (by norm_num) (by omega)
    have h7 : ((7 : ℕ) : ZMod q) ≠ 0 := small_ne_zero (q := q) 7 (by norm_num) (by omega)
    have := mul_ne_zero h3 h7
    rw [show (21 : ZMod q) = ((3 : ℕ) : ZMod q) * ((7 : ℕ) : ZMod q) by push_cast; norm_num]
    exact this
  have hsum : 21 * ∑ x ∈ Finset.range K,
      (∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x * (hq q ^ x) ^ 2 = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [geom_zero (hq q) (by simpa using hq_pow_ne_one hq11 1 le_rfl (by norm_num)) K (hq_K K h2K),
      geom_zero (hq q ^ 2) (hq_pow_ne_one hq11 2 (by norm_num) (by norm_num)) K (hq_pow_K K h2K 2),
      geom_zero (hq q ^ 3) (hq_pow_ne_one hq11 3 (by norm_num) (by norm_num)) K (hq_pow_K K h2K 3),
      geom_zero (hq q ^ 4) (hq_pow_ne_one hq11 4 (by norm_num) (by norm_num)) K (hq_pow_K K h2K 4),
      geom_zero (hq q ^ 5) (hq_pow5_ne_one hq31) K (hq_pow_K K h2K 5)]
    ring
  exact (mul_eq_zero.mp hsum).resolve_left h21

lemma qa_zero_odd [Fact q.Prime] (hq11 : 11 ≤ q) (N K e : ℕ) (hKN : 2 ^ K ∣ N) (he : e < K)
    (hM0 : ((N : ZMod q) + 1) * N = 0) : qa q N e = 0 := by
  obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
  have h := qa_odd (q := q) e ν0
  have hz := Rt_sq_zero (q := q) hq11 e ν0 (by rw [← hν]; exact hM0)
  rw [hz, mul_zero, ← hν] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exfalso
    rcases mul_eq_zero.mp h1 with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' (e + 1) h6
  · exact h1

lemma qb_val_odd [Fact q.Prime] (N K e x y : ℕ) (hKN : 2 ^ K ∣ N) (he : e < K) (hx : e < x)
    (hy : e < y) :
    qb q N e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
      = -3 * hq q ^ (e + 1) * Rt q (Oe q x * Oe q y) (min x y) N := by
  obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N := (pow_dvd_pow 2 (by omega)).trans hKN
  have h := qb_pair_odd (q := q) e x y ν0 hx hy
  rw [← hν] at h
  have hts : hq q ^ (e + 1) * (2 : ZMod q) ^ (e + 1) = 1 := by
    rw [← mul_pow, mul_comm, two_mul_hq, one_pow]
  linear_combination hq q ^ (e + 1) * h
    - qb q N e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) * hts

/-- The `(x, y)`-term after summing over the minimal level. -/
noncomputable def Dxy (q : ℕ) (L N x y : ℕ) : ZMod q :=
  (∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x
    * (6 * hq q ^ 4 * (cf q L 1 y * hq q ^ y * Psi q y N)
      - 3 * hq q ^ 4 * (hq q ^ x) ^ 2 * (cf q L 1 y * hq q ^ y * Psi2 q y N))

lemma Rt_comm (x y N : ℕ) : Rt q (Oe q x * Oe q y) (min x y) N = Rt q (Oe q y * Oe q x) (min y x) N := by
  rw [mul_comm (Oe q x), min_comm]

lemma Rt_low_zero [Fact q.Prime] (hq11 : 11 ≤ q) (N x y : ℕ) (hxy : x < y)
    (hN : 2 ^ (y + 1) ∣ N) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    Rt q (Oe q x * Oe q y) x N = 0 := by
  have h := Rt_conv (q := q) x y N hxy ((pow_dvd_pow 2 (by omega)).trans hN)
  obtain ⟨J, rfl⟩ := hN
  have h1 := Psi_low (q := q) y J
  have hP2 := Psi2_low_zero (q := q) hq11 y J hM0
  push_cast at hM0 h1
  rw [hP2] at h
  have h4 : 4 * Psi q y (2 ^ (y + 1) * J) = 0 := by
    linear_combination h1 + ((((2 : ZMod q) ^ (y + 1) * J) + 1) * ((2 : ZMod q) ^ (y + 1) * J)
      * hq q ^ y - 2 * 2 ^ y) * hM0
  have h4' : (4 * (2 : ZMod q) ^ x) * Rt q (Oe q x * Oe q y) x (2 ^ (y + 1) * J) = 0 := by
    linear_combination h - (((2 : ZMod q) ^ x) ^ 2 * hq q) * h4
      + (2 * ((2 : ZMod q) ^ x) ^ 2 * Psi q y (2 ^ (y + 1) * J)) * two_mul_hq q
  rcases mul_eq_zero.mp h4' with h5 | h5
  · exfalso
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact small_ne_zero (q := q) 4 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' x h6
  · exact h5

lemma Rt_digit (N x y : ℕ) (hxy : x < y) (hN : 2 ^ (x + 1) ∣ N) :
    Rt q (Oe q x * Oe q y) x N
      = hq q ^ 2 * hq q ^ x * (-2 * ((2 : ZMod q) ^ x) ^ 2 * Psi q y N + Psi2 q y N) := by
  have h := Rt_conv (q := q) x y N hxy hN
  have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  rw [← h]
  linear_combination (-4 * hq q ^ 2 * Rt q (Oe q x * Oe q y) x N) * hts
    - (Rt q (Oe q x * Oe q y) x N * (2 * hq q + 1)) * two_mul_hq q

/-- Summed over the minimal level `e`, the `(x, y)`-term survives only for `x < K < y` (or `y < K < x`). -/
lemma pair_term_odd [Fact q.Prime] (hq11 : 11 ≤ q) (N K x y : ℕ) (hKN : 2 ^ K ∣ N)
    (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    (∑ e ∈ Finset.range (min x (min y K)), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * (-3 * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (x + y + 2)
        * Rt q (Oe q x * Oe q y) (min x y) N)
      = (if x < K ∧ K < y then Dxy q (N + 1) N x y else 0)
        + (if y < K ∧ K < x then Dxy q (N + 1) N y x else 0) := by
  have hSK := S_K_zero (q := q) hq11 (N + 1) K hKL h2K
  have hbK : cf q (N + 1) 1 K = 0 := cf_Z0 _ _ _ (by norm_num) h2K
  have hdiv : ∀ z, z < K → 2 ^ (z + 1) ∣ N := fun z hz => (pow_dvd_pow 2 (by omega)).trans hKN
  rcases lt_trichotomy x K with hx | hx | hx <;> rcases lt_trichotomy y K with hy | hy | hy
  · -- both below K
    rw [if_neg (by omega), if_neg (by omega), add_zero]
    have hR : Rt q (Oe q x * Oe q y) (min x y) N = 0 := by
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · rw [min_eq_left hxy.le]; exact Rt_low_zero hq11 N x y hxy (hdiv y hy) hM0
      · subst hxy
        rw [min_self]
        obtain ⟨J, hJ⟩ := hdiv x hx
        subst hJ
        exact Rt_sq_zero hq11 x J hM0
      · rw [Rt_comm, min_eq_left hxy.le]; exact Rt_low_zero hq11 N y x hxy (hdiv x hx) hM0
    rw [hR]; ring
  · subst hy; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · -- x < K < y
    rw [if_pos ⟨hx, hy⟩, if_neg (by omega), add_zero, show min x (min y K) = x by omega,
      min_eq_left (by omega : x ≤ y), Rt_digit N x y (by omega) (hdiv x hx), Dxy]
    have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    linear_combination (6 * (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (y + 4) * Psi q y N
      * ((2 : ZMod q) ^ x * hq q ^ x + 1)) * hts
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · -- y < K < x
    rw [if_neg (by omega), if_pos ⟨hy, hx⟩, zero_add, show min x (min y K) = y by omega, Rt_comm,
      min_eq_left (by omega : y ≤ x), Rt_digit N y x (by omega) (hdiv y hy), Dxy]
    have hts : (2 : ZMod q) ^ y * hq q ^ y = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    linear_combination (6 * (∑ e ∈ Finset.range y, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * cf q (N + 1) 1 y * cf q (N + 1) 1 x * hq q ^ (x + 4) * Psi q x N
      * ((2 : ZMod q) ^ y * hq q ^ y + 1)) * hts
  · subst hy; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), show min x (min y K) = K by omega, hSK]; ring

/-- The quartic part at `n (n - 1) = 0` (odd index). -/
lemma quartic_M0_odd [Fact q.Prime] (hq11 : 11 ≤ q) (hq31 : q ≠ 31) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N) (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    7 * eps N (QQ q (N + 1) (cf q (N + 1) 1) 0)
      = 13 * K * ∑ y ∈ Finset.range (N + 1 + 1),
          (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi q y N else 0) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ ν, K < ν → ¬ 2 ^ ν ∣ N + 1 ∧ ¬ 2 ^ ν ∣ N := by
    intro ν hν
    refine ⟨fun h => ?_, fun h => hKN' ((pow_dvd_pow 2 (by omega)).trans h)⟩
    have : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans h
    omega
  rw [eps_QQ]
  simp only [quad_point N K (cf q (N + 1) 1) hb h2K hm1 hm hbig]
  rw [quad_sum]
  have hA : ∑ e ∈ Finset.range (N + 1 + 1), (if e < K then cf q (N + 1) 1 e ^ 4
      * hq q ^ (4 * e + 1) * qa q N e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · rw [qa_zero_odd hq11 N K e hKN he hM0, mul_zero]
    · rfl
  rw [hA, zero_add]
  have hB : ∀ e x y, (if e < x ∧ e < y ∧ e < K then cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 x
      * cf q (N + 1) 1 y * hq q ^ (2 * e + x + y + 1) * qb q N e x y (6 * UU q e
        + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0)
      = (if e < min x (min y K) then cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 else 0)
        * (-3 * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (x + y + 2)
          * Rt q (Oe q x * Oe q y) (min x y) N) := by
    intro e x y
    by_cases h : e < x ∧ e < y ∧ e < K
    · rw [if_pos h, if_pos (by omega), qb_val_odd N K e x y hKN h.2.2 h.1 h.2.1]
      ring
    · rw [if_neg h, if_neg (by omega), zero_mul]
  simp only [hB]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  simp only [← Finset.sum_mul]
  have hS : ∀ x y, ∑ e ∈ Finset.range (N + 1 + 1),
      (if e < min x (min y K) then cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 else 0)
      = ∑ e ∈ Finset.range (min x (min y K)), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 :=
    fun x y => sum_lt_eq (N + 1) _ (by omega) _
  have hP := fun x y => pair_term_odd (q := q) hq11 N K x y hKN h2K hKL hM0
  simp only [hS, hP, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < K ∧ K < x then Dxy q (N + 1) N y x else 0)]
  have hC : ∀ x y, (if x < K ∧ K < y then Dxy q (N + 1) N x y else 0)
      = (if x < K then (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * cf q (N + 1) 1 x else 0)
          * (6 * hq q ^ 4 * (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi q y N else 0))
        - (if x < K then (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * cf q (N + 1) 1 x * (hq q ^ x) ^ 2 else 0)
          * (3 * hq q ^ 4 * (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi2 q y N else 0)) := by
    intro x y
    unfold Dxy
    by_cases h1 : x < K <;> by_cases h2 : K < y
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h1, if_pos h2, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_pos h1, if_neg h2, if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h1]; ring
  simp only [hC, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_lt_eq (N + 1) K (by omega), sum_lt_eq (N + 1) K (by omega),
    LS2 hq11 hq31 (N + 1) K hKL h2K]
  have h1 := LS1 (q := q) hq11 (N + 1) K hKL h2K
  have h16 : (16 : ZMod q) * hq q ^ 4 = 1 := by
    have := two_mul_hq q
    linear_combination (8 * hq q ^ 3 + 4 * hq q ^ 2 + 2 * hq q + 1) * this
  linear_combination (4 * hq q ^ 4 * ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi q y N else 0)) * h1
    + (13 * (K : ZMod q) * ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi q y N else 0)) * h16

end assembly4

end OMA.ZC

-- Part Q7
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Corollary C4', odd index `n = 2m + 1`. -/

section c4odd

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma eps_ofNat_mul (m k : ℕ) [k.AtLeastTwo] (F : SF q) :
    eps m ((OfNat.ofNat k : SF q) * F) = (OfNat.ofNat k : ZMod q) * eps m F := by
  rw [show (OfNat.ofNat k : SF q) = PowerSeries.C (OfNat.ofNat k : ZMod q) from (map_ofNat _ k).symm,
    eps_C_mul]

/-- `14 · 6 [X^4] = 5 K Σ_{e' ≥ K} (2^(-e') - 1) Ψ(e')` when `n (n - 1) = 0` (odd index). -/
lemma X4_M0_odd [Fact q.Prime] (hq11 : 11 ≤ q) (hq31 : q ≠ 31) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N) (hKN' : ¬ 2 ^ (K + 1) ∣ N) (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1)
    (hM0 : ((N : ZMod q) + 1) * N = 0) :
    14 * eps N (W4 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) (cf q (N + 1) 4) 0)
      = 5 * K * ∑ e' ∈ Finset.range (N + 1 + 1),
          (if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
  have hm1 := adm_odd (q := q) N K hK1 hKN
  have hm := adm_even (q := q) N K hKN hKN' h2K
  have hz : ∀ k, k ≠ 0 → ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) k E = 0 :=
    fun k hk E hE => cf_Z0 _ _ _ hk hE
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 4) (hz 4 (by norm_num)) hm1 hm
  have hP1 := pairs_M0_odd (q := q) N K hK1 hKN hKN' h2K hM0 (cf q (N + 1) 1) (cf q (N + 1) 3)
    (hz 1 (by norm_num)) (hz 3 (by norm_num))
  have hP2 := pairs_M0_odd (q := q) N K hK1 hKN hKN' h2K hM0 (cf q (N + 1) 2) (cf q (N + 1) 2)
    (hz 2 (by norm_num)) (hz 2 (by norm_num))
  have hC := cubic4_odd (q := q) hq11 N K hK1 hKN hKN' h2K hKL hM0
  have hQ := quartic_M0_odd (q := q) hq11 hq31 N K hK1 hKN hKN' h2K hKL hM0
  have hsw : ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi q y N else 0)
      = ∑ e' ∈ Finset.range (N + 1 + 1), (if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0) := by
    apply Finset.sum_congr rfl
    intro y hy
    have hyL : y ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    have hts : (2 : ZMod q) ^ y * hq q ^ y = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    by_cases h1 : K < y
    · rw [if_pos h1, if_pos h1.le, cf_one _ _ hyL]
      linear_combination (-Psi q y N) * hts
    · rw [if_neg h1]
      by_cases h2 : K ≤ y
      · rw [if_pos h2, show y = K by omega, hq_K K h2K]; ring
      · rw [if_neg h2]
  rw [hsw] at hQ
  rw [W4, eps_add, eps_add, eps_add, eps_add, eps_add, eps_ofNat_mul, eps_ofNat_mul, eps_ofNat_mul,
    eps_ofNat_mul, eps_ofNat_mul, hY, hP1, hP2]
  rw [eps_add, eps_two_mul] at hC
  linear_combination 14 * hC + 2 * hQ
    + (-21 * (K : ZMod q) * ∑ e' ∈ Finset.range (N + 1 + 1),
      (if K ≤ e' then (hq q ^ e' - 1) * Psi q e' N else 0)) * two_mul_hq q

end c4odd

/-- Corollary C4', odd index `n = 2m + 1`. -/
theorem satzC4_odd (m q : ℕ) (hm : 1 ≤ m) (hqp : q.Prime) (hq11 : 11 ≤ q) (hq31 : q ≠ 31)
    (hdiv : q ∣ 2 ^ (padicValNat 2 m + 1) - 1) (hKq : ¬ q ∣ padicValNat 2 m + 1)
    (hr : (2 * m + 1) % q = 0 ∨ (2 * m + 1) % q = 1)
    (hD : (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod q) *
        (((2 * m + 1 - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod q) - 1) else 0) ≠ 0) :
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
  have hvN : padicValNat 2 (2 * m) = K := by
    rw [padicValNat.mul (by norm_num) hm0, padicValNat_self, hKdef]; omega
  have hM0 : (((2 * m : ℕ) : ZMod q) + 1) * ((2 * m : ℕ) : ZMod q) = 0 := by
    rcases hr with h | h
    · have h' : ((2 * m + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      push_cast at h' ⊢
      rw [h', zero_mul]
    · have h' : ((2 * m : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        have := Nat.div_add_mod (2 * m + 1) q
        rw [h] at this
        exact ⟨_, (Nat.add_right_cancel this).symm⟩
      rw [h', mul_zero]
  have hz := coeff4_zero (by omega) (2 * m + 1) hc
  have h6 := coeff4_eq (q := q) (2 * m)
  rw [hz, mul_zero] at h6
  have hX := X4_M0_odd (q := q) hq11 hq31 (2 * m) K hK1 hKN hKN' h2K hKL hM0
  rw [← h6, mul_zero] at hX
  have hKq' : hq q ^ K = 1 := hq_K K h2K
  have hT := digit_swap (q := q) (2 * m) (2 * m + 1) K (by omega) (by omega) hvN hKq' (phi1 q)
  unfold Psi at hX
  rw [hT] at hX
  have hDeq : (∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * phi1 q (2 * m - Z) else 0)
      = ∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
        ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod q) *
          (((2 * m + 1 - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod q) - 1) else 0 := by
    apply Finset.sum_congr rfl
    intro Z hZ
    have hZn : Z < 2 * m := Finset.mem_range.mp hZ
    split_ifs
    · rw [show 2 * m + 1 - Z = (2 * m - Z) + 1 by omega, phi1]
      push_cast
      ring
    · rfl
  rw [hDeq] at hX
  have h5 : (5 : ZMod q) ≠ 0 := by exact_mod_cast small_ne_zero (q := q) 5 (by norm_num) (by omega)
  have hK0 : (K : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hKq
  have hprod := mul_ne_zero (mul_ne_zero h5 hK0) hD
  exact hprod (by linear_combination -hX)

end OMA.ZC

-- Part Q5e
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

section eval4_even

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

/-- Digit sum with kernel `W (W-1) φ(W)` (even index `n`). -/
def Psi2E (q : ℕ) (y n : ℕ) : ZMod q :=
  ∑ W ∈ Finset.range (n + 1),
    if 2 ^ y ∣ n - W ∧ ¬ 2 ^ (y + 1) ∣ n - W then (W : ZMod q) * ((W : ZMod q) - 1) * phi0 q W else 0

lemma RtE_sq_sum (x J : ℕ) :
    RtE q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = ∑ k ∈ Finset.range (J + 1), (Gk0 q (2 ^ (x + 1) * k) * ((J : ZMod q) - k)
        + phi0 q (2 ^ (x + 1) * k) * (2 * (2 : ZMod q) ^ x * ((J : ZMod q) - k) ^ 2)) := by
  rw [Oe_sq_Ts, RtE_split x x J le_rfl, mul_comm (Ts q), mul_comm (Ts q * PtP q x x), coeff_mk_mul,
    coeff_mk_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_Ts, coeff_TsPtP, Nat.cast_sub hk']

lemma E3_free_even (x J : ℕ) (A : ZMod q) :
    3 * ∑ k ∈ Finset.range (J + 1), (Gk0 q (2 ^ (x + 1) * k) * (A - k)
        + phi0 q (2 ^ (x + 1) * k) * (2 * (2 : ZMod q) ^ x * (A - k) ^ 2)) = 24*A^2*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 + 48*A^2*(J : ZMod q)^3*((2 : ZMod q) ^ x)^4 - 24*A^2*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 + 24*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 - 36*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + 6*A^2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 - 12*A^2*(J : ZMod q)*((2 : ZMod q) ^ x)^3 + 6*A^2*(J : ZMod q)*((2 : ZMod q) ^ x)^2 - 12*A*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 - 24*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 + 12*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 - 12*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + 18*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 - 3*A*(J : ZMod q)^2*((2 : ZMod q) ^ x) + 6*A*(J : ZMod q)*((2 : ZMod q) ^ x)^2 - 3*A*(J : ZMod q)*((2 : ZMod q) ^ x) - 16*(J : ZMod q)^6*((2 : ZMod q) ^ x)^4 - 48*(J : ZMod q)^5*((2 : ZMod q) ^ x)^4 + 24*(J : ZMod q)^5*((2 : ZMod q) ^ x)^3 - 40*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 + 60*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 - 12*(J : ZMod q)^4*((2 : ZMod q) ^ x)^2 + 40*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 - 24*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 + 2*(J : ZMod q)^3*((2 : ZMod q) ^ x) + 8*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 - 12*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 + 3*(J : ZMod q)^2*((2 : ZMod q) ^ x) - 4*(J : ZMod q)*((2 : ZMod q) ^ x)^3 + (J : ZMod q)*((2 : ZMod q) ^ x) := by
  induction J with
  | zero => simp [Gk0, phi0]
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold Gk0 phi0
    push_cast
    ring

lemma RtE_sq_zero [Fact q.Prime] (hq11 : 11 ≤ q) (x J : ℕ)
    (hM0 : ((((2 ^ (x + 1) * J : ℕ)) : ZMod q)) * (((((2 ^ (x + 1) * J : ℕ)) : ZMod q)) - 1) = 0) :
    RtE q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = 0 := by
  have h2 := E3_free_even (q := q) x J (J : ZMod q)
  rw [← RtE_sq_sum] at h2
  push_cast at hM0
  have key : (6 * (2 : ZMod q) ^ x) * RtE q (Oe q x * Oe q x) x (2 ^ (x + 1) * J) = 0 := by
    linear_combination (2 * (2 : ZMod q) ^ x) * h2 + (4*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 - 4*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 - 8*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 + (J : ZMod q)^2*((2 : ZMod q) ^ x) + 4*(J : ZMod q)*((2 : ZMod q) ^ x)^2 + 4*((2 : ZMod q) ^ x)^3 - ((2 : ZMod q) ^ x)) * hM0
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' x h6
  · exact h

lemma A_sum_even (x J : ℕ) :
    PowerSeries.coeff (2 ^ (x + 1) * J) (Oe q x * (PowerSeries.mk (Gk0 q) + Pt q x * PowerSeries.mk (phi0 q)))
      = ∑ i ∈ Finset.range (2 * J + 1), (if i % 2 = 1 then Gk0 q (2 ^ x * i)
          + (2 : ZMod q) ^ (x + 1) * (((2 * J : ℕ) : ZMod q) - i) * phi0 q (2 ^ x * i) else 0) := by
  rw [mul_add, ← mul_assoc, Oe_Pt, map_add, mul_assoc, PowerSeries.coeff_C_mul, Oe,
    show 2 ^ (x + 1) * J = 2 ^ x * (2 * J) by rw [pow_succ]; ring, coeff_expand_mul_mk,
    coeff_expand_mul_mk, mul_comm (Os q), mul_comm (Os q * (1 + 2 * ExR q 1)), coeff_mk_mul, coeff_mk_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  beta_reduce
  have hi' : i ≤ 2 * J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_Os', coeff_OR, show (2 * J - i) % 2 = i % 2 by omega, Nat.cast_sub hi']
  split_ifs <;> ring

lemma A_free_even (x J : ℕ) (A : ZMod q) :
    ∑ i ∈ Finset.range (2 * J + 1), (if i % 2 = 1 then Gk0 q (2 ^ x * i)
        + (2 : ZMod q) ^ (x + 1) * (A - i) * phi0 q (2 ^ x * i) else 0) = 8*A*(J : ZMod q)^4*((2 : ZMod q) ^ x)^4 - 8*A*(J : ZMod q)^3*((2 : ZMod q) ^ x)^3 - 4*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^4 + 2*A*(J : ZMod q)^2*((2 : ZMod q) ^ x)^2 + 2*A*(J : ZMod q)*((2 : ZMod q) ^ x)^3 - 4*(J : ZMod q)^4*((2 : ZMod q) ^ x)^3 + 4*(J : ZMod q)^3*((2 : ZMod q) ^ x)^2 + 2*(J : ZMod q)^2*((2 : ZMod q) ^ x)^3 - (J : ZMod q)^2*((2 : ZMod q) ^ x) - (J : ZMod q)*((2 : ZMod q) ^ x)^2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, if_pos (by omega), if_neg (by omega)]
    unfold Gk0 phi0
    push_cast
    ring

lemma A_val_even (x J : ℕ) :
    4 * (2 : ZMod q) ^ x * PowerSeries.coeff (2 ^ (x + 1) * J)
        (Oe q x * (PowerSeries.mk (Gk0 q) + Pt q x * PowerSeries.mk (phi0 q)))
      = -2 * ((2 : ZMod q) ^ x) ^ 2 * phi0 q (2 ^ (x + 1) * J) + (((2 ^ (x + 1) * J : ℕ) : ZMod q) * (((2 ^ (x + 1) * J : ℕ) : ZMod q) - 1) * phi0 q (2 ^ (x + 1) * J)) := by
  rw [A_sum_even, A_free_even]
  unfold phi0
  push_cast
  ring

/-- Convolution with `O_y` (`x < y`, `2^(x+1) | N`). -/
lemma RtE_conv (x y N : ℕ) (hxy : x < y) (hN : 2 ^ (x + 1) ∣ N) :
    4 * (2 : ZMod q) ^ x * RtE q (Oe q x * Oe q y) x N
      = -2 * ((2 : ZMod q) ^ x) ^ 2 * PsiE q y N + Psi2E q y N := by
  rw [RtE, show Oe q x * Oe q y * (PowerSeries.mk (Gk0 q) + Pt q x * PowerSeries.mk (phi0 q))
      = (Oe q x * (PowerSeries.mk (Gk0 q) + Pt q x * PowerSeries.mk (phi0 q))) * Oe q y by ring,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => PowerSeries.coeff i (Oe q x * (PowerSeries.mk (Gk0 q) + Pt q x * PowerSeries.mk (phi0 q)))
        * PowerSeries.coeff k (Oe q y)) N, PsiE, Psi2E, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro W hW
  have hle : W ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
  rw [coeff_Oe]
  by_cases hv : 2 ^ y ∣ N - W ∧ ¬ 2 ^ (y + 1) ∣ N - W
  · rw [if_pos hv, if_pos hv, if_pos hv, mul_one]
    have h1 : 2 ^ (x + 1) ∣ N - W := (pow_dvd_pow 2 (by omega)).trans hv.1
    obtain ⟨J, hJ⟩ := (dvd_sub_iff_of_dvd _ N W hle hN).mp h1
    rw [hJ]
    have := A_val_even (q := q) x J
    push_cast at this ⊢
    linear_combination this
  · rw [if_neg hv, if_neg hv, if_neg hv]; ring

lemma Psi2E_low (y J : ℕ) : 3 * Psi2E q y (2 ^ (y + 1) * J) = 32*(J : ZMod q)^6*((2 : ZMod q) ^ y)^5 - 48*(J : ZMod q)^5*((2 : ZMod q) ^ y)^4 - 40*(J : ZMod q)^4*((2 : ZMod q) ^ y)^5 + 24*(J : ZMod q)^4*((2 : ZMod q) ^ y)^3 + 40*(J : ZMod q)^3*((2 : ZMod q) ^ y)^4 - 4*(J : ZMod q)^3*((2 : ZMod q) ^ y)^2 + 14*(J : ZMod q)^2*((2 : ZMod q) ^ y)^5 - 12*(J : ZMod q)^2*((2 : ZMod q) ^ y)^3 - 7*(J : ZMod q)*((2 : ZMod q) ^ y)^4 + (J : ZMod q)*((2 : ZMod q) ^ y)^2 := by
  have hg := Psi_gen_low (q := q) y J (fun W => ((W : ZMod q) * ((W : ZMod q) - 1) * phi0 q W))
  rw [Psi2E, hg]
  clear hg
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, mul_add, ih, if_pos (by omega), if_neg (by omega)]
    unfold phi0
    push_cast
    ring

lemma Psi2E_low_zero [Fact q.Prime] (hq11 : 11 ≤ q) (y J : ℕ)
    (hM0 : ((((2 ^ (y + 1) * J : ℕ)) : ZMod q)) * (((((2 ^ (y + 1) * J : ℕ)) : ZMod q)) - 1) = 0) : Psi2E q y (2 ^ (y + 1) * J) = 0 := by
  have h2 := Psi2E_low (q := q) y J
  push_cast at hM0
  have key : (6 * (2 : ZMod q) ^ y) * Psi2E q y (2 ^ (y + 1) * J) = 0 := by
    linear_combination (2 * (2 : ZMod q) ^ y) * h2 + (16*(J : ZMod q)^4*((2 : ZMod q) ^ y)^4 - 16*(J : ZMod q)^3*((2 : ZMod q) ^ y)^3 - 20*(J : ZMod q)^2*((2 : ZMod q) ^ y)^4 + 4*(J : ZMod q)^2*((2 : ZMod q) ^ y)^2 + 10*(J : ZMod q)*((2 : ZMod q) ^ y)^3 + 7*((2 : ZMod q) ^ y)^4 - ((2 : ZMod q) ^ y)^2) * hM0
  rcases mul_eq_zero.mp key with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' y h6
  · exact h

end eval4_even

end OMA.ZC

-- Part Q6e
namespace OMA.ZC

open Polynomial OMA.S_oeis_a347928

/-! Fourth order at `n (n - 1) = 0`, even index `n = N + 1`: assembly and Corollary C4'. -/

section assembly4e

variable {q : ℕ} [hodd : Fact (q % 2 = 1)]

lemma qa_zero_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K e : ℕ) (hKN : 2 ^ K ∣ N + 1) (he : e < K)
    (hM0 : ((N : ZMod q) + 1) * N = 0) : qa q N e = 0 := by
  obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
  have h := qa_even (q := q) e ν0 N hν
  have hz := RtE_sq_zero (q := q) hq11 e ν0 (by rw [← hν]; push_cast; linear_combination hM0)
  rw [hz, mul_zero] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exfalso
    rcases mul_eq_zero.mp h1 with h6 | h6
    · exact small_ne_zero (q := q) 6 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' (e + 1) h6
  · exact h1

lemma qb_val_even [Fact q.Prime] (N K e x y : ℕ) (hKN : 2 ^ K ∣ N + 1) (he : e < K) (hx : e < x)
    (hy : e < y) :
    qb q N e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e))
      = 3 * hq q ^ (e + 1) * RtE q (Oe q x * Oe q y) (min x y) (N + 1) := by
  obtain ⟨ν0, hν⟩ : 2 ^ (e + 1) ∣ N + 1 := (pow_dvd_pow 2 (by omega)).trans hKN
  have h := qb_pair_even (q := q) e x y ν0 N hx hy hν
  rw [← hν] at h
  have hts : hq q ^ (e + 1) * (2 : ZMod q) ^ (e + 1) = 1 := by
    rw [← mul_pow, mul_comm, two_mul_hq, one_pow]
  linear_combination hq q ^ (e + 1) * h
    - qb q N e x y (6 * UU q e + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) * hts

/-- The `(x, y)`-term after summing over the minimal level (even index). -/
noncomputable def DxyE (q : ℕ) (L n x y : ℕ) : ZMod q :=
  (∑ e ∈ Finset.range x, cf q L 1 e ^ 2 * (hq q ^ e) ^ 3) * cf q L 1 x
    * (-6 * hq q ^ 4 * (cf q L 1 y * hq q ^ y * PsiE q y n)
      + 3 * hq q ^ 4 * (hq q ^ x) ^ 2 * (cf q L 1 y * hq q ^ y * Psi2E q y n))

lemma RtE_comm (x y n : ℕ) :
    RtE q (Oe q x * Oe q y) (min x y) n = RtE q (Oe q y * Oe q x) (min y x) n := by
  rw [mul_comm (Oe q x), min_comm]

lemma RtE_low_zero [Fact q.Prime] (hq11 : 11 ≤ q) (N x y : ℕ) (hxy : x < y)
    (hN : 2 ^ (y + 1) ∣ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    RtE q (Oe q x * Oe q y) x (N + 1) = 0 := by
  have h := RtE_conv (q := q) x y (N + 1) hxy ((pow_dvd_pow 2 (by omega)).trans hN)
  obtain ⟨J, hJ⟩ := hN
  have h1 := Psi_low_even (q := q) y J N hJ
  have hP2 := Psi2E_low_zero (q := q) hq11 y J (by rw [← hJ]; push_cast; linear_combination hM0)
  rw [← hJ] at hP2
  rw [hP2] at h
  have h4 : 4 * PsiE q y (N + 1) = 0 := by
    linear_combination h1 + ((((N : ZMod q) + 1) * N) * hq q ^ y - 2 * 2 ^ y) * hM0
  have h4' : (4 * (2 : ZMod q) ^ x) * RtE q (Oe q x * Oe q y) x (N + 1) = 0 := by
    linear_combination h - (((2 : ZMod q) ^ x) ^ 2 * hq q) * h4
      + (2 * ((2 : ZMod q) ^ x) ^ 2 * PsiE q y (N + 1)) * two_mul_hq q
  rcases mul_eq_zero.mp h4' with h5 | h5
  · exfalso
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact small_ne_zero (q := q) 4 (by norm_num) (by omega) (by exact_mod_cast h6)
    · exact two_pow_ne_zero' x h6
  · exact h5

lemma RtE_digit (n x y : ℕ) (hxy : x < y) (hN : 2 ^ (x + 1) ∣ n) :
    RtE q (Oe q x * Oe q y) x n
      = hq q ^ 2 * hq q ^ x * (-2 * ((2 : ZMod q) ^ x) ^ 2 * PsiE q y n + Psi2E q y n) := by
  have h := RtE_conv (q := q) x y n hxy hN
  have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
  rw [← h]
  linear_combination (-4 * hq q ^ 2 * RtE q (Oe q x * Oe q y) x n) * hts
    - (RtE q (Oe q x * Oe q y) x n * (2 * hq q + 1)) * two_mul_hq q

lemma pair_term_even [Fact q.Prime] (hq11 : 11 ≤ q) (N K x y : ℕ) (hKN : 2 ^ K ∣ N + 1)
    (h2K : (2 : ZMod q) ^ K = 1) (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    (∑ e ∈ Finset.range (min x (min y K)), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * (3 * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (x + y + 2)
        * RtE q (Oe q x * Oe q y) (min x y) (N + 1))
      = (if x < K ∧ K < y then DxyE q (N + 1) (N + 1) x y else 0)
        + (if y < K ∧ K < x then DxyE q (N + 1) (N + 1) y x else 0) := by
  have hSK := S_K_zero (q := q) hq11 (N + 1) K hKL h2K
  have hbK : cf q (N + 1) 1 K = 0 := cf_Z0 _ _ _ (by norm_num) h2K
  have hdiv : ∀ z, z < K → 2 ^ (z + 1) ∣ N + 1 := fun z hz => (pow_dvd_pow 2 (by omega)).trans hKN
  rcases lt_trichotomy x K with hx | hx | hx <;> rcases lt_trichotomy y K with hy | hy | hy
  · rw [if_neg (by omega), if_neg (by omega), add_zero]
    have hR : RtE q (Oe q x * Oe q y) (min x y) (N + 1) = 0 := by
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · rw [min_eq_left hxy.le]; exact RtE_low_zero hq11 N x y hxy (hdiv y hy) hM0
      · subst hxy
        rw [min_self]
        obtain ⟨J, hJ⟩ := hdiv x hx
        rw [hJ]
        exact RtE_sq_zero hq11 x J (by rw [← hJ]; push_cast; linear_combination hM0)
      · rw [RtE_comm, min_eq_left hxy.le]; exact RtE_low_zero hq11 N y x hxy (hdiv x hx) hM0
    rw [hR]; ring
  · subst hy; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_pos ⟨hx, hy⟩, if_neg (by omega), add_zero, show min x (min y K) = x by omega,
      min_eq_left (by omega : x ≤ y), RtE_digit (N + 1) x y (by omega) (hdiv x hx), DxyE]
    have hts : (2 : ZMod q) ^ x * hq q ^ x = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    linear_combination (-6 * (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (y + 4) * PsiE q y (N + 1)
      * ((2 : ZMod q) ^ x * hq q ^ x + 1)) * hts
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · subst hx; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_pos ⟨hy, hx⟩, zero_add, show min x (min y K) = y by omega, RtE_comm,
      min_eq_left (by omega : y ≤ x), RtE_digit (N + 1) y x (by omega) (hdiv y hy), DxyE]
    have hts : (2 : ZMod q) ^ y * hq q ^ y = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    linear_combination (-6 * (∑ e ∈ Finset.range y, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
      * cf q (N + 1) 1 y * cf q (N + 1) 1 x * hq q ^ (x + 4) * PsiE q x (N + 1)
      * ((2 : ZMod q) ^ y * hq q ^ y + 1)) * hts
  · subst hy; rw [hbK, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), show min x (min y K) = K by omega, hSK]; ring

lemma quartic_M0_even [Fact q.Prime] (hq11 : 11 ≤ q) (hq31 : q ≠ 31) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    7 * eps N (QQ q (N + 1) (cf q (N + 1) 1) 0)
      = -(13 * K * ∑ y ∈ Finset.range (N + 1 + 1),
          (if K < y then cf q (N + 1) 1 y * hq q ^ y * PsiE q y (N + 1) else 0)) := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hb : ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) 1 E = 0 :=
    fun E hE => cf_Z0 _ _ _ (by norm_num) hE
  have h2N : 2 ∣ N + 1 := (dvd_pow_self 2 (by omega)).trans hKN
  have hbig : ∀ ν, K < ν → ¬ 2 ^ ν ∣ N + 1 ∧ ¬ 2 ^ ν ∣ N := by
    intro ν hν
    refine ⟨fun h => hKN' ((pow_dvd_pow 2 (by omega)).trans h), fun h => ?_⟩
    have : 2 ∣ N := (dvd_pow_self 2 (by omega)).trans h
    omega
  rw [eps_QQ]
  simp only [quad_point N K (cf q (N + 1) 1) hb h2K hm1 hm hbig]
  rw [quad_sum]
  have hA : ∑ e ∈ Finset.range (N + 1 + 1), (if e < K then cf q (N + 1) 1 e ^ 4
      * hq q ^ (4 * e + 1) * qa q N e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · rw [qa_zero_even hq11 N K e hKN he hM0, mul_zero]
    · rfl
  rw [hA, zero_add]
  have hB : ∀ e x y, (if e < x ∧ e < y ∧ e < K then cf q (N + 1) 1 e ^ 2 * cf q (N + 1) 1 x
      * cf q (N + 1) 1 y * hq q ^ (2 * e + x + y + 1) * qb q N e x y (6 * UU q e
        + 18 * PowerSeries.C (hq q) * VV q e * (Pi q (min x y) - Pi q e)) else 0)
      = (if e < min x (min y K) then cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 else 0)
        * (3 * cf q (N + 1) 1 x * cf q (N + 1) 1 y * hq q ^ (x + y + 2)
          * RtE q (Oe q x * Oe q y) (min x y) (N + 1)) := by
    intro e x y
    by_cases h : e < x ∧ e < y ∧ e < K
    · rw [if_pos h, if_pos (by omega), qb_val_even N K e x y hKN h.2.2 h.1 h.2.1]
      ring
    · rw [if_neg h, if_neg (by omega), zero_mul]
  simp only [hB]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  simp only [← Finset.sum_mul]
  have hS : ∀ x y, ∑ e ∈ Finset.range (N + 1 + 1),
      (if e < min x (min y K) then cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 else 0)
      = ∑ e ∈ Finset.range (min x (min y K)), cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3 :=
    fun x y => sum_lt_eq (N + 1) _ (by omega) _
  have hP := fun x y => pair_term_even (q := q) hq11 N K x y hKN h2K hKL hM0
  simp only [hS, hP, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y < K ∧ K < x then DxyE q (N + 1) (N + 1) y x else 0)]
  have hC : ∀ x y, (if x < K ∧ K < y then DxyE q (N + 1) (N + 1) x y else 0)
      = (if x < K then (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * cf q (N + 1) 1 x else 0)
          * (-6 * hq q ^ 4 * (if K < y then cf q (N + 1) 1 y * hq q ^ y * PsiE q y (N + 1) else 0))
        + (if x < K then (∑ e ∈ Finset.range x, cf q (N + 1) 1 e ^ 2 * (hq q ^ e) ^ 3)
          * cf q (N + 1) 1 x * (hq q ^ x) ^ 2 else 0)
          * (3 * hq q ^ 4 * (if K < y then cf q (N + 1) 1 y * hq q ^ y * Psi2E q y (N + 1) else 0)) := by
    intro x y
    unfold DxyE
    by_cases h1 : x < K <;> by_cases h2 : K < y
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h1, if_pos h2, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_pos h1, if_neg h2, if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h1]; ring
  simp only [hC, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_lt_eq (N + 1) K (by omega), sum_lt_eq (N + 1) K (by omega),
    LS2 hq11 hq31 (N + 1) K hKL h2K]
  have h1 := LS1 (q := q) hq11 (N + 1) K hKL h2K
  have h16 : (16 : ZMod q) * hq q ^ 4 = 1 := by
    have := two_mul_hq q
    linear_combination (8 * hq q ^ 3 + 4 * hq q ^ 2 + 2 * hq q + 1) * this
  linear_combination (-4 * hq q ^ 4 * ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * PsiE q y (N + 1) else 0)) * h1
    + (-13 * (K : ZMod q) * ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * PsiE q y (N + 1) else 0)) * h16

lemma X4_M0_even [Fact q.Prime] (hq11 : 11 ≤ q) (hq31 : q ≠ 31) (N K : ℕ) (hK1 : 1 ≤ K)
    (hKN : 2 ^ K ∣ N + 1) (hKN' : ¬ 2 ^ (K + 1) ∣ N + 1) (h2K : (2 : ZMod q) ^ K = 1)
    (hKL : K ≤ N + 1) (hM0 : ((N : ZMod q) + 1) * N = 0) :
    14 * eps N (W4 q (N + 1) (cf q (N + 1) 1) (cf q (N + 1) 2) (cf q (N + 1) 3) (cf q (N + 1) 4) 0)
      = -(5 * K * ∑ e' ∈ Finset.range (N + 1 + 1),
          (if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0)) := by
  have hm1 := adm_even_top (q := q) N K hKN hKN' h2K
  have hm := adm_odd_bot (q := q) N K hK1 hKN
  have hz : ∀ k, k ≠ 0 → ∀ E, (2 : ZMod q) ^ E = 1 → cf q (N + 1) k E = 0 :=
    fun k hk E hE => cf_Z0 _ _ _ hk hE
  have hY := eps_Ysol_zero N (N + 1) (cf q (N + 1) 4) (hz 4 (by norm_num)) hm1 hm
  have hP1 := pairs_M0_even (q := q) N K hK1 hKN hKN' h2K hM0 (cf q (N + 1) 1) (cf q (N + 1) 3)
    (hz 1 (by norm_num)) (hz 3 (by norm_num))
  have hP2 := pairs_M0_even (q := q) N K hK1 hKN hKN' h2K hM0 (cf q (N + 1) 2) (cf q (N + 1) 2)
    (hz 2 (by norm_num)) (hz 2 (by norm_num))
  have hC := cubic4_even (q := q) hq11 N K hK1 hKN hKN' h2K hKL hM0
  have hQ := quartic_M0_even (q := q) hq11 hq31 N K hK1 hKN hKN' h2K hKL hM0
  have hsw : ∑ y ∈ Finset.range (N + 1 + 1),
      (if K < y then cf q (N + 1) 1 y * hq q ^ y * PsiE q y (N + 1) else 0)
      = ∑ e' ∈ Finset.range (N + 1 + 1),
          (if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0) := by
    apply Finset.sum_congr rfl
    intro y hy
    have hyL : y ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    have hts : (2 : ZMod q) ^ y * hq q ^ y = 1 := by rw [← mul_pow, two_mul_hq, one_pow]
    by_cases h1 : K < y
    · rw [if_pos h1, if_pos h1.le, cf_one _ _ hyL]
      linear_combination (-PsiE q y (N + 1)) * hts
    · rw [if_neg h1]
      by_cases h2 : K ≤ y
      · rw [if_pos h2, show y = K by omega, hq_K K h2K]; ring
      · rw [if_neg h2]
  rw [hsw] at hQ
  rw [W4, eps_add, eps_add, eps_add, eps_add, eps_add, eps_ofNat_mul, eps_ofNat_mul, eps_ofNat_mul,
    eps_ofNat_mul, eps_ofNat_mul, hY, hP1, hP2]
  rw [eps_add, eps_two_mul] at hC
  linear_combination 14 * hC + 2 * hQ
    + (21 * (K : ZMod q) * ∑ e' ∈ Finset.range (N + 1 + 1),
      (if K ≤ e' then (hq q ^ e' - 1) * PsiE q e' (N + 1) else 0)) * two_mul_hq q

end assembly4e

/-- Corollary C4', even index `n = 2m`. -/
theorem satzC4_even (m q : ℕ) (hm : 1 ≤ m) (hqp : q.Prime) (hq11 : 11 ≤ q) (hq31 : q ≠ 31)
    (hdiv : q ∣ 2 ^ (padicValNat 2 m + 1) - 1) (hKq : ¬ q ∣ padicValNat 2 m + 1)
    (hr : (2 * m) % q = 0 ∨ (2 * m) % q = 1)
    (hD : (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m - Z : ℕ) : ZMod q) *
        (((2 * m - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m - Z : ℕ) : ZMod q) - 1) else 0) ≠ 0) :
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
  have hvN : padicValNat 2 (2 * m - 1 + 1) = K := by
    rw [hN1, padicValNat.mul (by norm_num) hm0, padicValNat_self, hKdef]; omega
  have hNc : ((2 * m - 1 : ℕ) : ZMod q) + 1 = ((2 * m : ℕ) : ZMod q) := by
    rw [← hN1]; push_cast; ring
  have hM0 : (((2 * m - 1 : ℕ) : ZMod q) + 1) * ((2 * m - 1 : ℕ) : ZMod q) = 0 := by
    rcases hr with h | h
    · have h' : ((2 * m : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      rw [hNc, h', zero_mul]
    · have h' : ((2 * m - 1 : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        have := Nat.div_add_mod (2 * m) q
        rw [h] at this
        exact ⟨(2 * m) / q, by omega⟩
      rw [h', mul_zero]
  have hz := coeff4_zero (by omega) (2 * m) hc
  rw [← hN1] at hz
  have h6 := coeff4_eq (q := q) (2 * m - 1)
  rw [hz, mul_zero] at h6
  have hX := X4_M0_even (q := q) hq11 hq31 (2 * m - 1) K hK1 hKN hKN' h2K hKL hM0
  rw [← h6, mul_zero] at hX
  have hKq' : hq q ^ K = 1 := hq_K K h2K
  have hT := digit_swap (q := q) (2 * m - 1 + 1) (2 * m - 1 + 1) K le_rfl (by omega) hvN hKq' (phi0 q)
  unfold PsiE at hX
  rw [hT] at hX
  have hDeq : (∑ Z ∈ Finset.range (2 * m - 1 + 1), if K < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * phi0 q (2 * m - 1 + 1 - Z) else 0)
      = ∑ Z ∈ Finset.range (2 * m), if K < padicValNat 2 Z then
        ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m - Z : ℕ) : ZMod q) *
          (((2 * m - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m - Z : ℕ) : ZMod q) - 1) else 0 := by
    rw [hN1]
    apply Finset.sum_congr rfl
    intro Z _
    split_ifs
    · rw [phi0]; ring
    · rfl
  rw [hDeq] at hX
  have h5 : (5 : ZMod q) ≠ 0 := by exact_mod_cast small_ne_zero (q := q) 5 (by norm_num) (by omega)
  have hK0 : (K : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hKq
  have hprod := mul_ne_zero (mul_ne_zero h5 hK0) hD
  exact hprod (by linear_combination hX)

end OMA.ZC

theorem OMA.solution : OMA.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro m q hm hqp hq11 hq31 _hq127 hdiv hK hr hD
  exact OMA.ZC.satzC4_even m q hm hqp hq11 hq31 hdiv hK hr hD
