import OMAReductions.R_oeis_a362727_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_oeis_a362727_R1.H1 states the same proposition as OMA.R_oeis_a362727_R1_H3_R1.H1,
-- solved in proofs/oeis-a362727.R1.H3.R1.H1.lean (LTS 3b7a9de). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3b7a9de65dadd834fd40ada03ee98292271930c9/proofs/oeis-a362727.R1.H3.R1.H1.lean (via LTS Wiki)

/-!
# Step oeis-a362727.R1.H3.R1.H1: the seed congruence for the alternating binomial sum

This step restates step oeis-a362727.R1.H1 word for word; the proof below is the same as
our proof of oeis-a362727.R1.H1 (PR 221415), only the target name changes.

The alternating sum of oeis-a362727.R1 equals A208675(k) for k >= 1 (second half of this file:
Vandermonde, a finite-difference identity and a telescoping sum), so H1 is the seed congruence for
c(k) = Sum_j C(k,j) C(k-1,j) C(k+j-1,j) (OEIS A208675). Proved here, with no hypotheses:
for every prime p and all m, s >= 1,
  c(m p^s) = c(m p^(s-1)) mod p^(3s) when p >= 5 (so in particular for p >= 7), and mod p^s for every p.

Proof outline (N = p M, M = m p^(s-1)).
1. Split c(N) = Sum over j = p k plus Sum over j prime to p.
2. Terms j = p k: an exact product identity
     t(pM, pk) F^3 = t(M, k) Q^2 R,
   F, Q, R the products over i < pk, p not dividing i, of i, pM - i, pM + i. Pairing i with pk - i
   and the vanishing of Sum 1/i^2 over blocks of p^w consecutive units (p >= 5) give
   Q^2 R = F^3 mod p^(s + 2 a) with a = min(v_p(k) + 1, s), and t(M, k) carries the missing p^(2(s - a)).
3. Terms j prime to p: t(N, j) j^3 = N^2 (N - j) K(N, j - 1) with K(N, x) = C(N-1, x)^2 C(N+x, x), so the
   part is -N^2 Sum K(N, j-1)/j^2 mod p^(3s); this inner sum vanishes mod p^s by a telescope over the
   levels m p^t, using K(p M', x) = K(M', x/p) mod p^t when p^t divides p M' and again the block sums.
4. Mod p^s for every prime: the same identities read mod p^E with p^E dividing N.
Credits and sources: this is a supercongruence of Coster/Beukers type. Straub (Algebra and Number
Theory 8, 2014) proves such congruences for multivariate Apery numbers B(p^r n), n in Z^3, p >= 5;
whether that result covers the sequence used here is not checked. The argument here is self-contained and elementary; the block-sum lemmas (the
sum of 1/i^2 over p^w consecutive units vanishes mod p^w for p >= 5) are adapted from the
Jacobsthal-style lemmas of our oeis-a357506 steps.
-/

namespace OMA.SisterSeed

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

/-- C(pM+k, k) * P(k) = C(M + k/p, k/p) * prod (pM + i). -/
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

/-- C(pM-1, k) * P(k) = C(M-1, k/p) * prod (pM - i), for M >= 1. -/
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

/-- The exact termwise identity behind everything: for k < M, with F, Q, R the products over
the i in [0, p k] prime to p of i, p M - i and p M + i,
t(pM, pk) F^3 = t(M, k) Q^2 R. -/
theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  -- (c): C(pM, pk) F = C(M, k) Q
  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'
  -- (d): C(pM + pk - 1, pk) F = C(M + k - 1, k) R
  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

/-- Termwise congruence mod p^E when p^E divides N = p M (any prime p). -/
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      push_cast at h2
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- Terms with p not dividing j vanish mod p^E when p^E divides N. -/
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- The seed congruence mod p^E for every prime, whenever p^E divides N = p M. -/
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _

-- The next three lemmas are copied from work/Proofs/A357506Steps/JacobsthalH3.lean.

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

/-- Inverses agree under reduction from p^E to p^w. -/
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

/-- An element of ZMod (p^E) vanishing in ZMod (p^w) is a multiple of p^w. -/
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

/-- Block sums of inverse squares: over a block of length p^w c starting at a multiple of p^w,
the sum of 1/a^2 over the a prime to p is a multiple of p^w in ZMod (p^E) (p at least 5). -/
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  -- G + F is prime to p
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega
  -- the exact identity
  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  -- divisibility facts
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  -- the factor p^(2(s - σ)) of t(M, k)
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- t(N, j) j^3 = N^2 (N - j) K(N, j - 1) with K(N, x) = C(N-1, x)^2 C(N+x, x). -/
theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'

/-- K(pM', x) = K(M', x / p) mod p^t when p^t divides p M'. -/
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

/-- K(N, x) = K(N/p, x/p) in ZMod (p^t) when p^t divides N = p M'. -/
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

/-- The sum over j not divisible by p, mod p^s, of K(N, j)/j^2 vanishes (N = m p^s). -/
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  -- shift K(N, j - 1) to K(N, j)
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring

theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- The seed congruence mod p^(3s) for every prime p at least 5. -/
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

/-- The full seed congruence: mod p^(3s) for p at least 7, mod p^s for every prime. -/
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this

end OMA.SisterSeed

namespace SisterSteps.AltA208675

open Finset

/-- One Pascal step for an alternating binomial sum. -/
theorem alt_pascal (N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)) := by
  have hA : ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i := by
    rw [sum_range_succ (n := N + 1), Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
  have hB := sum_range_succ' (fun i => (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i) (N + 1)
  have hC := sum_range_succ' (fun i => (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i) (N + 1)
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, pow_zero,
    Nat.cast_one, one_mul] at hB hC
  rw [hC]
  have hD : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)) =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i +
        ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hD, ← hA, hB]
  have hE : ∀ i ∈ range (N + 1),
      (-1 : ℤ) ^ (i + 1) * ((N.choose i : ℤ) + (N.choose (i + 1) : ℤ)) * f (i + 1) =
        (-1 : ℤ) ^ (i + 1) * (N.choose (i + 1) : ℤ) * f (i + 1) +
          (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1) := by
    intro i _
    ring
  rw [sum_congr rfl hE, sum_add_distrib]
  ring

/-- The finite-difference identity behind the alternating sum. -/
theorem fd (M n N : ℕ) :
    ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((M + (N - i)).choose (n + N) : ℤ) =
      (M.choose n : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [alt_pascal N (fun i => ((M + (N + 1 - i)).choose (n + (N + 1)) : ℤ)), ← ih]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : M + (N + 1 - i) = (M + (N - i)) + 1 := by omega
    have e2 : M + (N + 1 - (i + 1)) = M + (N - i) := by omega
    have e3 : n + (N + 1) = (n + N) + 1 := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ', Nat.cast_add]
    ring

/-- Two ways to pick two disjoint subsets. -/
theorem choose_swap (n i a : ℕ) :
    n.choose i * (n - i).choose a = n.choose a * (n - a).choose i := by
  by_cases h : i + a ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := i + a) (s := i) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := i + a) (s := a) (by omega)
    rw [show i + a - i = a by omega] at h1
    rw [show i + a - a = i by omega] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · rw [not_le] at h
    have hl : n.choose i * (n - i).choose a = 0 := by
      rcases le_or_gt i n with hi | hi
      · rw [Nat.choose_eq_zero_of_lt (show n - i < a by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hi, zero_mul]
    have hr : n.choose a * (n - a).choose i = 0 := by
      rcases le_or_gt a n with ha | ha
      · rw [Nat.choose_eq_zero_of_lt (show n - a < i by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt ha, zero_mul]
    rw [hl, hr]

/-- Steps 1-3: Vandermonde on one factor, swap, and the finite difference. -/
theorem alt_eq_mid (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ) := by
  have hsq : ∀ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
      ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((-1 : ℤ) ^ i * ((n - a).choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : (2 * (n + 1) - i - 1).choose (n + 1 - i) = (2 * n + 1 - i).choose n := by
      rw [show 2 * (n + 1) - i - 1 = 2 * n + 1 - i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have e2 : ((2 * n + 1 - i).choose n : ℤ) =
        ∑ a ∈ range (n + 1), ((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ) := by
      rw [show 2 * n + 1 - i = (n - i) + (n + 1) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (n - i).choose x * (n + 1).choose y)]
      push_cast
      rfl
    have hX : (-1 : ℤ) ^ i * ((n.choose i : ℕ) : ℤ) * (((2 * n + 1 - i).choose n : ℕ) : ℤ) ^ 2 =
        ∑ a ∈ range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ) *
          (((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ)) := by
      rw [← mul_sum, ← e2]; ring
    rw [Nat.add_sub_cancel, e1, hX]
    apply sum_congr rfl
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hs : (n + 1).choose (n - a) = (n + 1).choose (a + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hw : ((n.choose i : ℕ) : ℤ) * ((n - i).choose a : ℤ) =
        (n.choose a : ℤ) * ((n - a).choose i : ℤ) := by
      exact_mod_cast choose_swap n i a
    rw [hs]
    linear_combination ((-1 : ℤ) ^ i * ((2 * n + 1 - i).choose n : ℤ) *
      ((n + 1).choose (a + 1) : ℤ)) * hw
  rw [sum_congr rfl hsq, sum_comm]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← mul_sum]
  congr 1
  have hsub : range (n - a + 1) ⊆ range (n + 1) := by
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  rw [← sum_subset hsub (fun i _ hi => by
    have : n - a < i := by simpa using hi
    rw [Nat.choose_eq_zero_of_lt this]; simp)]
  rw [← fd (n + a + 1) a (n - a)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n - a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + a + 1 + (n - a - i) = 2 * n + 1 - i by omega, show a + (n - a) = n by omega]

/-- The key ratio identity used in the telescoping step. -/
theorem key (n b : ℕ) :
    (n.choose (b + 1) : ℤ) * ((n + b + 1).choose b : ℤ) =
      (n.choose b : ℤ) * (((n + b + 1).choose (b + 1) : ℤ) - ((n + b + 1).choose b : ℤ)) := by
  have hb : (b : ℤ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hb
  rcases le_or_gt b n with h | h
  · have h1 : (n.choose (b + 1) : ℤ) * ((b : ℤ) + 1) = (n.choose b : ℤ) * ((n : ℤ) - b) := by
      have := Nat.choose_succ_right_eq n b
      have hc : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by push_cast [Nat.cast_sub h]; ring
      rw [← hc]
      exact_mod_cast this
    have h2 : ((n + b + 1).choose (b + 1) : ℤ) * ((b : ℤ) + 1) =
        ((n + b + 1).choose b : ℤ) * ((n : ℤ) + 1) := by
      have := Nat.choose_succ_right_eq (n + b + 1) b
      rw [show n + b + 1 - b = n + 1 by omega] at this
      exact_mod_cast this
    linear_combination ((n + b + 1).choose b : ℤ) * h1 - (n.choose b : ℤ) * h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < b + 1 by omega)]
    simp

/-- Step 4: the telescoping partial sums. -/
theorem tele (n m : ℕ) :
    ∑ a ∈ range (m + 1), ((n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ) -
      ((n + 1).choose a : ℤ) * (n.choose a : ℤ) * ((n + a).choose a : ℤ)) =
      (n.choose (m + 1) : ℤ) * (n.choose m : ℤ) * ((n + m + 1).choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hk := key n m
    have p1 : ((n + 1).choose (m + 1 + 1) : ℤ) = (n.choose (m + 1) : ℤ) + (n.choose (m + 2) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p2 : ((n + 1).choose (m + 1) : ℤ) = (n.choose m : ℤ) + (n.choose (m + 1) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p3 : ((n + m + 1 + 1).choose (m + 1) : ℤ) =
        ((n + m + 1).choose m : ℤ) + ((n + m + 1).choose (m + 1) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have e4 : n + (m + 1) + 1 = n + m + 1 + 1 := by ring
    have e5 : n + (m + 1) = n + m + 1 := by ring
    rw [e4, e5, p1, p2, p3]
    linear_combination (n.choose (m + 1) : ℤ) * hk

/-- The alternating form equals the triple-binomial form (index shifted by one). -/
theorem alt_eq_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (n + 1 + 1), (n + 1).choose j * (n + 1 - 1).choose j *
        (n + 1 + j - 1).choose j : ℕ) : ℤ) := by
  rw [alt_eq_mid]
  have ht := tele n n
  rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, sum_sub_distrib, sub_eq_zero] at ht
  rw [ht, Nat.add_sub_cancel]
  push_cast
  conv_rhs => rw [sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  rw [show n + 1 + j - 1 = n + j by omega]

/-- The alternating binomial sum of A362727 equals A208675 for every k at least 1. -/
theorem alt_eq_A208675 (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k, (-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((2 * k - i - 1).choose (k - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact alt_eq_succ n

end SisterSteps.AltA208675

theorem OMA.solution : OMA.R_oeis_a362727_R1.H1 := by
  intro p hp _ m s hm hs
  rw [SisterSteps.AltA208675.alt_eq_A208675 _ (Nat.mul_pos hm (pow_pos hp.pos _)),
    SisterSteps.AltA208675.alt_eq_A208675 _ (Nat.mul_pos hm (pow_pos hp.pos _))]
  exact OMA.SisterSeed.seed_full p hp m s hm hs
