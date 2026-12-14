import OMAReductions.R_oeis_a357512_R1
import Mathlib

/-!
# Proof of OEIS A357512 (`n^4 ∣ u_m(n - 1)` and `n^4 ∣ a(n - 1)`)

-- Credit: Daniel Whorlow (@draonbioetl)

We prove both conjectures for `u m n = ∑_{k=0}^n k^(2m+1) C(n, k)^2 C(n+k, k)^2` and `a n = u 2 n`:
1. For every `m >= 2`, there exists a finite set `P` of primes such that `n^4 ∣ u m (n - 1)` for all
   odd `n` not divisible by any prime in `P`.
2. For all `n` with `n % 6 = 1` or `n % 6 = 5`, `n^4 ∣ a (n - 1)`.

Proof outline:
1. Setting `A n k = C(n - 1, k) * C(n - 1 + k, k - 1)`, the identity `k * C(n - 1 + k, k) = n * C(n - 1 + k, k - 1)`
   immediately factors out `n^2`: `u m (n - 1) = n^2 * ∑_{k=1}^{n-1} k^(2m - 1) * A n k ^ 2`.
2. Using the symmetric polynomial basis `(X * (X - 1))^j`, pure integer creative telescoping finds
   `D_m > 0` and `P_m : Polynomial ℤ` of degree `<= 2m - 4` such that
   `(k + 1)^2 * P_m(k + 1) - (k - 1)^2 * P_m(k) = D_m * k^(2m - 3)` (with `D_2 = 4, P_2 = 1` for `m = 2`).
   Summing `W(k + 1) - W(k)` for `W(k) = k^2 * (k - 1)^2 * P_m(k) * A n k ^ 2` gives
   `n^2 ∣ D_m * ∑_{k=1}^{n-1} k^(2m - 1) * A n k ^ 2 + 2 * n * ∑_{k=1}^{n-1} k * (k + 1) * P_m(k + 1) * A n k ^ 2`.
3. Setting `B n u = C(n - 1, u) * C(n + u, u)`, exact product identities in `ℚ` give for every prime `p`
   with `e = padicValNat p (p * K)`:
   - `p^e ∣ B (p * K) (u * p + r)^2 - B K u ^ 2` for all `0 <= r < p`,
   - `p^e ∣ A (p * K) (u * p + r)^2 - B K u ^ 2` for all `1 <= r < p`,
   - `p^e ∣ A (p * K) (p * i)^2 - A K i ^ 2` for all `1 <= i < K`.
4. Induction on `padicValNat p n` shows that for every prime `p >= j + 2`,
   `p^(padicValNat p n) ∣ ∑_{u=0}^{n-1} u^t * B n u ^ 2` (for `t + 2 <= p`) and
   `p^(padicValNat p n) ∣ ∑_{k=1}^{n-1} k^j * A n k ^ 2` (for `1 <= j`, `j + 2 <= p`).
   Taking `P = (range (2 * m + 1) ∪ D_m.primeFactors).filter Nat.Prime` (and `P = {2, 3}` for `m = 2`)
   yields `n^4 ∣ u m (n - 1)`.
-/

open scoped BigOperators
open Finset

namespace OMA_A357512

-- ============================================================
-- Step 1: p-divisibility in ℚ and definitions of A, B
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma prod_one_add_sub_one_pdiv {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 =
        ((∏ i ∈ s, (1 + f i)) - 1) + f a + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    exact (hih.add hp hfa).add hp ((hfa.mul hih).mono (by omega))

private def A (n k : ℕ) : ℕ := (n - 1).choose k * (n - 1 + k).choose (k - 1)

private def B (n u : ℕ) : ℕ := (n - 1).choose u * (n + u).choose u

private lemma u_factor_sq (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    OMA.S_oeis_a357512.u m (n - 1) =
      n ^ 2 * ∑ k ∈ Finset.Icc 1 (n - 1), k ^ (2 * m - 1) * (A n k) ^ 2 := by
  simp only [OMA.S_oeis_a357512.u, Nat.sub_add_cancel hn]
  rw [show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp)]
  have h0 : 0 ^ (2 * m + 1) * (n - 1).choose 0 ^ 2 * (n - 1 + 0).choose 0 ^ 2 = 0 := by
    rw [zero_pow (by omega)]; simp
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hrel : k * (n - 1 + k).choose k = n * (n - 1 + k).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1 + k - 1) (k - 1)
    have hsub1 : n - 1 + k - 1 + 1 = n - 1 + k := by omega
    rw [hsub1, Nat.sub_add_cancel hk1] at h
    -- Wait: Nat.add_one_mul_choose_eq gives (n - 1 + k) * C(n-1+k-1, k-1) = C(n-1+k, k) * k,
    -- whereas we want k * C(n-1+k, k) = n * C(n-1+k, k-1)!
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 + k by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 + k by omega)
    have hs1 : n - 1 + k - k = n - 1 := by omega
    have hs2 : n - 1 + k - (k - 1) = n := by omega
    rw [hs1] at hfac1; rw [hs2] at hfac2
    have hfk : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hk1]
    have hfn : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hn]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (k - 1)) (Nat.factorial_pos (n - 1)))
    calc k * (n - 1 + k).choose k * ((k - 1).factorial * (n - 1).factorial)
        = (n - 1 + k).choose k * (k * (k - 1).factorial) * (n - 1).factorial := by ring
      _ = (n - 1 + k).choose k * k.factorial * (n - 1).factorial := by rw [← hfk]
      _ = (n - 1 + k).factorial := hfac1
      _ = (n - 1 + k).choose (k - 1) * (k - 1).factorial * n.factorial := hfac2.symm
      _ = (n - 1 + k).choose (k - 1) * (k - 1).factorial * (n * (n - 1).factorial) := by rw [hfn]
      _ = n * (n - 1 + k).choose (k - 1) * ((k - 1).factorial * (n - 1).factorial) := by ring
  have hk_pow : k ^ (2 * m + 1) = k ^ (2 * m - 1) * k ^ 2 := by
    rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
  rw [hk_pow, A]
  calc k ^ (2 * m - 1) * k ^ 2 * (n - 1).choose k ^ 2 * (n - 1 + k).choose k ^ 2
      = k ^ (2 * m - 1) * (n - 1).choose k ^ 2 * (k * (n - 1 + k).choose k) ^ 2 := by ring
    _ = k ^ (2 * m - 1) * (n - 1).choose k ^ 2 * (n * (n - 1 + k).choose (k - 1)) ^ 2 := by rw [hrel]
    _ = n ^ 2 * (k ^ (2 * m - 1) * ((n - 1).choose k * (n - 1 + k).choose (k - 1)) ^ 2) := by ring

-- ============================================================
-- Step 2: Integer creative telescoping for A(n, k)^2
-- ============================================================

private lemma A_succ_rel (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((k : ℤ) ^ 2 * ((k + 1 : ℕ) : ℤ) ^ 2) * ((A n (k + 1) : ℤ) ^ 2) =
      (((n : ℤ) - 1 - (k : ℤ)) ^ 2 * ((n : ℤ) + (k : ℤ)) ^ 2) * ((A n k : ℤ) ^ 2) := by
  by_cases hkn : k < n - 1
  · have h1 : (k + 1) * (n - 1).choose (k + 1) = (n - 1 - k) * (n - 1).choose k := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n - 1 by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
      have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hfs : (n - 1 - k).factorial = (n - 1 - k) * (n - 1 - (k + 1)).factorial := by
        have : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
        conv_lhs => rw [← this, Nat.factorial_succ]
        rw [this]
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - 1 - (k + 1))))
      calc (k + 1) * (n - 1).choose (k + 1) * (k.factorial * (n - 1 - (k + 1)).factorial)
          = (n - 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - 1 - (k + 1)).factorial := by ring
        _ = (n - 1).choose (k + 1) * (k + 1).factorial * (n - 1 - (k + 1)).factorial := by rw [← hfk]
        _ = (n - 1).factorial := ha
        _ = (n - 1).choose k * k.factorial * (n - 1 - k).factorial := hb.symm
        _ = (n - 1).choose k * k.factorial * ((n - 1 - k) * (n - 1 - (k + 1)).factorial) := by rw [hfs]
        _ = (n - 1 - k) * (n - 1).choose k * (k.factorial * (n - 1 - (k + 1)).factorial) := by ring
    have h2 : k * (n - 1 + (k + 1)).choose k = (n + k) * (n - 1 + k).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1 + k) (k - 1)
      have hs1 : n - 1 + k + 1 = n + k := by omega
      have hs2 : n - 1 + (k + 1) = n + k := by omega
      rw [hs1, Nat.sub_add_cancel hk] at h
      rw [hs2]; linarith
    have hmul : k * (k + 1) * A n (k + 1) = (n - 1 - k) * (n + k) * A n k := by
      simp only [A, Nat.add_sub_cancel]
      calc k * (k + 1) * ((n - 1).choose (k + 1) * (n - 1 + (k + 1)).choose k)
          = ((k + 1) * (n - 1).choose (k + 1)) * (k * (n - 1 + (k + 1)).choose k) := by ring
        _ = ((n - 1 - k) * (n - 1).choose k) * ((n + k) * (n - 1 + k).choose (k - 1)) := by rw [h1, h2]
        _ = (n - 1 - k) * (n + k) * ((n - 1).choose k * (n - 1 + k).choose (k - 1)) := by ring
    have hmul_z : (k : ℤ) * ((k + 1 : ℕ) : ℤ) * (A n (k + 1) : ℤ) =
        ((n : ℤ) - 1 - (k : ℤ)) * ((n : ℤ) + (k : ℤ)) * (A n k : ℤ) := by
      have hz : ((k * (k + 1) * A n (k + 1) : ℕ) : ℤ) = (((n - 1 - k) * (n + k) * A n k : ℕ) : ℤ) := by
        exact_mod_cast hmul
      push_cast at hz
      have hsub : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
      rw [hsub] at hz
      exact hz
    have hsq := congrArg (fun x : ℤ => x ^ 2) hmul_z
    linarith [show ((k : ℤ) * ((k + 1 : ℕ) : ℤ) * (A n (k + 1) : ℤ)) ^ 2 =
      ((k : ℤ) ^ 2 * ((k + 1 : ℕ) : ℤ) ^ 2) * ((A n (k + 1) : ℤ) ^ 2) by ring,
      show (((n : ℤ) - 1 - (k : ℤ)) * ((n : ℤ) + (k : ℤ)) * (A n k : ℤ)) ^ 2 =
      (((n : ℤ) - 1 - (k : ℤ)) ^ 2 * ((n : ℤ) + (k : ℤ)) ^ 2) * ((A n k : ℤ) ^ 2) by ring]
  · by_cases heq : k = n - 1
    · have hA1 : A n (k + 1) = 0 := by
        simp only [A, Nat.choose_eq_zero_of_lt (by omega : n - 1 < k + 1), zero_mul]
      have h0 : (n : ℤ) - 1 - (k : ℤ) = 0 := by omega
      rw [hA1, h0]; simp
    · have hA0 : A n k = 0 := by
        simp only [A, Nat.choose_eq_zero_of_lt (by omega : n - 1 < k), zero_mul]
      have hA1 : A n (k + 1) = 0 := by
        simp only [A, Nat.choose_eq_zero_of_lt (by omega : n - 1 < k + 1), zero_mul]
      rw [hA0, hA1]; simp

private lemma exists_poly_L (d : ℕ) :
    ∃ (D : ℕ) (P : Polynomial ℤ), 0 < D ∧ P.natDegree ≤ 2 * d ∧
      ∀ k : ℤ, (k + 1) ^ 2 * P.eval (k + 1) - (k - 1) ^ 2 * P.eval k = (D : ℤ) * k ^ (2 * d + 1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    set q : Polynomial ℤ := (Polynomial.X * (Polynomial.X - 1)) ^ d
    have hq_deg : q.natDegree ≤ 2 * d := by
      calc q.natDegree ≤ d * (Polynomial.X * (Polynomial.X - 1) : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ d * ((Polynomial.X : Polynomial ℤ).natDegree + (Polynomial.X - 1 : Polynomial ℤ).natDegree) :=
            Nat.mul_le_mul_left d Polynomial.natDegree_mul_le
        _ ≤ d * (1 + 1) := by
            gcongr
            · exact Polynomial.natDegree_X_le
            · exact le_trans (Polynomial.natDegree_sub_le _ _)
                (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_one]; omega))
        _ = 2 * d := by ring
    set S := Finset.Icc 1 ((d + 1) / 2)
    have hLq : ∀ k : ℤ,
        (k + 1) ^ 2 * q.eval (k + 1) - (k - 1) ^ 2 * q.eval k =
        (2 * (d + 2) : ℤ) * k ^ (2 * d + 1) +
        ∑ t ∈ S,
          ((2 * (d + 2).choose (2 * t + 1) : ℕ) : ℤ) * k ^ (2 * (d - t) + 1) := by
      intro k
      have he1 : (k + 1) ^ 2 * q.eval (k + 1) - (k - 1) ^ 2 * q.eval k =
          k ^ d * ((k + 1) ^ (d + 2) - (k - 1) ^ (d + 2)) := by
        simp only [q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [show k + 1 - 1 = k by ring, mul_pow, mul_pow]
        ring
      rw [he1, add_pow, sub_eq_add_neg k 1, add_pow, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (d + 3),
          k ^ j * (1 : ℤ) ^ (d + 2 - j) * ((d + 2).choose j : ℤ) -
          k ^ j * (-1 : ℤ) ^ (d + 2 - j) * ((d + 2).choose j : ℤ) =
          if (d + 2 - j) % 2 = 1 then ((2 * (d + 2).choose j : ℕ) : ℤ) * k ^ j else 0 := by
        intro j _
        rw [one_pow, mul_one]
        by_cases hodd : (d + 2 - j) % 2 = 1
        · rw [if_pos hodd]
          have hneg : (-1 : ℤ) ^ (d + 2 - j) = -1 := by
            rw [← Nat.div_add_mod (d + 2 - j) 2, hodd, pow_add, pow_mul]
            norm_num
          rw [hneg]; push_cast; ring
        · rw [if_neg hodd]
          have heven : (d + 2 - j) % 2 = 0 := by omega
          have hpos : (-1 : ℤ) ^ (d + 2 - j) = 1 := by
            rw [← Nat.div_add_mod (d + 2 - j) 2, heven, add_zero, pow_mul]
            norm_num
          rw [hpos]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
      have hbij : (∑ j ∈ (Finset.range (d + 3)).filter (fun j => (d + 2 - j) % 2 = 1),
            k ^ d * (((2 * (d + 2).choose j : ℕ) : ℤ) * k ^ j)) =
          ∑ t ∈ Finset.range ((d + 1) / 2 + 1),
            ((2 * (d + 2).choose (2 * t + 1) : ℕ) : ℤ) * k ^ (2 * (d - t) + 1) := by
        refine Finset.sum_bij (fun j _ => (d + 2 - j) / 2) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro t ht; rw [Finset.mem_range] at ht
          refine ⟨d + 1 - 2 * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          have hchoose : (d + 2).choose j = (d + 2).choose (2 * ((d + 2 - j) / 2) + 1) := by
            rw [show 2 * ((d + 2 - j) / 2) + 1 = d + 2 - j by omega]
            exact (Nat.choose_symm (by omega : j ≤ d + 2)).symm
          have hexp : d + j = 2 * (d - (d + 2 - j) / 2) + 1 := by omega
          rw [hchoose, mul_left_comm, ← pow_add, hexp]
      rw [hbij, Finset.sum_range_succ']
      simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero]
      rw [add_comm, show ((2 * (d + 2) : ℕ) : ℤ) = (2 * (d + 2) : ℤ) by push_cast; ring]
      congr 1
      refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro t ht; rw [Finset.mem_Icc] at ht; exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _; rfl
    -- Now use strong induction on each t in S
    have hex_each : ∀ t ∈ S,
        ∃ (Dt : ℕ) (Pt : Polynomial ℤ), 0 < Dt ∧ Pt.natDegree ≤ 2 * (d - t) ∧
          ∀ k : ℤ, (k + 1) ^ 2 * Pt.eval (k + 1) - (k - 1) ^ 2 * Pt.eval k =
            (Dt : ℤ) * k ^ (2 * (d - t) + 1) := fun t ht => by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hdt : d - t < d := by
        have ht2 : t ≤ (d + 1) / 2 := (Finset.mem_Icc.mp ht).2
        omega
      exact ih (d - t) hdt
    classical
    choose Dt Pt hDt_pos hPt_deg hPt_eq using hex_each
    set M : ℕ := ∏ t ∈ S.attach, Dt t.1 t.2
    have hM_pos : 0 < M := Finset.prod_pos fun t _ => hDt_pos t.1 t.2
    have hDt_dvd_M : ∀ t : {x // x ∈ S}, Dt t.1 t.2 ∣ M := fun t =>
      Finset.dvd_prod_of_mem _ (Finset.mem_attach _ t)
    set P : Polynomial ℤ :=
      Polynomial.C (M : ℤ) * q -
      ∑ t ∈ S.attach, Polynomial.C (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) * Pt t.1 t.2
    refine ⟨2 * (d + 2) * M, P, by positivity, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hq_deg
      · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
          le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hPt_deg t.1 t.2) (by omega))
    · intro k
      have heval_sum : ∀ x : ℤ, P.eval x =
          (M : ℤ) * q.eval x -
          ∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
            (Pt t.1 t.2).eval x := by
        intro x
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_finsetSum]
      rw [heval_sum (k + 1), heval_sum k]
      have hrew : (k + 1) ^ 2 * ((M : ℤ) * q.eval (k + 1) -
            ∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
              (Pt t.1 t.2).eval (k + 1)) -
          (k - 1) ^ 2 * ((M : ℤ) * q.eval k -
            ∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
              (Pt t.1 t.2).eval k) =
          (M : ℤ) * ((k + 1) ^ 2 * q.eval (k + 1) - (k - 1) ^ 2 * q.eval k) -
          ∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
            ((k + 1) ^ 2 * (Pt t.1 t.2).eval (k + 1) - (k - 1) ^ 2 * (Pt t.1 t.2).eval k) := by
        have hsub : (∑ t ∈ S.attach,
              (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
                ((k + 1) ^ 2 * (Pt t.1 t.2).eval (k + 1) - (k - 1) ^ 2 * (Pt t.1 t.2).eval k)) =
            (k + 1) ^ 2 * (∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
                (Pt t.1 t.2).eval (k + 1)) -
            (k - 1) ^ 2 * (∑ t ∈ S.attach, (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
                (Pt t.1 t.2).eval k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub]; ring
      rw [hrew, hLq k, mul_add, Finset.mul_sum]
      have hcancel : (∑ t ∈ S.attach,
            (((2 * (d + 2).choose (2 * t.1 + 1) * (M / Dt t.1 t.2) : ℕ) : ℤ)) *
              ((k + 1) ^ 2 * (Pt t.1 t.2).eval (k + 1) - (k - 1) ^ 2 * (Pt t.1 t.2).eval k)) =
          ∑ t ∈ S, (M : ℤ) * (((2 * (d + 2).choose (2 * t + 1) : ℕ) : ℤ) * k ^ (2 * (d - t) + 1)) := by
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hPt_eq t.1 t.2]
        have hM_eq : (M / Dt t.1 t.2 : ℤ) * (Dt t.1 t.2 : ℤ) = (M : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel (hDt_dvd_M t)
        push_cast
        linear_combination ((2 : ℤ) * ((d + 2).choose (2 * t.1 + 1) : ℤ) * k ^ (2 * (d - t.1) + 1)) * hM_eq
      rw [hcancel, add_sub_cancel_right]
      push_cast; ring

private lemma telescope_A_sq (n D m : ℕ) (P : Polynomial ℤ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hL : ∀ k : ℤ, (k + 1) ^ 2 * P.eval (k + 1) - (k - 1) ^ 2 * P.eval k = (D : ℤ) * k ^ (2 * m - 3)) :
    ((n : ℤ) ^ 2) ∣
      ((D : ℤ) * (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) ^ (2 * m - 1) * (A n k : ℤ) ^ 2) +
       2 * (n : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1),
         (k : ℤ) * ((k : ℤ) + 1) * P.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) := by
  set W : ℕ → ℤ := fun k => (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 * P.eval (k : ℤ) * (A n k : ℤ) ^ 2
  have htel : ∑ k ∈ Finset.Icc 1 (n - 1), (W (k + 1) - W k) = 0 := by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hsum := Finset.sum_range_sub (fun i => W (i + 1)) (n - 1)
      have hbij : (∑ k ∈ Finset.Icc 1 (n - 1), (W (k + 1) - W k)) =
          ∑ i ∈ Finset.range (n - 1), (W (i + 1 + 1) - W (i + 1)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
      rw [hbij, hsum, Nat.sub_add_cancel hn]
      have hW1 : W 1 = 0 := by simp [W]
      have hWn : W n = 0 := by
        have hAn : A n n = 0 := by
          simp only [A, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), zero_mul]
        simp [W, hAn]
      rw [hW1, hWn, sub_zero]
  have hdiff : ∀ k ∈ Finset.Icc 1 (n - 1),
      W (k + 1) - W k =
        ((D : ℤ) * ((k : ℤ) ^ (2 * m - 1) * (A n k : ℤ) ^ 2) +
         2 * (n : ℤ) * ((k : ℤ) * ((k : ℤ) + 1) * P.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2)) +
        (n : ℤ) ^ 2 * ((1 - 2 * (k : ℤ) * ((k : ℤ) + 1) - 2 * (n : ℤ) + (n : ℤ) ^ 2) *
          P.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hrel := A_succ_rel n k hn hk1
    simp only [W]
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
    rw [hcast] at hrel
    have hWsucc : ((k + 1 : ℕ) : ℤ) ^ 2 * (((k + 1 : ℕ) : ℤ) - 1) ^ 2 * P.eval ((k + 1 : ℕ) : ℤ) *
          (A n (k + 1) : ℤ) ^ 2 =
        (((n : ℤ) - 1 - (k : ℤ)) ^ 2 * ((n : ℤ) + (k : ℤ)) ^ 2) * P.eval ((k : ℤ) + 1) *
          (A n k : ℤ) ^ 2 := by
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsub, hcast]
      linear_combination P.eval ((k : ℤ) + 1) * hrel
    rw [hWsucc]
    have hLk := hL (k : ℤ)
    have hpow : (k : ℤ) ^ (2 * m - 1) = (k : ℤ) ^ 2 * (k : ℤ) ^ (2 * m - 3) := by
      rw [← pow_add, show 2 + (2 * m - 3) = 2 * m - 1 by omega]
    rw [hpow]
    linear_combination ((k : ℤ) ^ 2 * (A n k : ℤ) ^ 2) * hLk
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  refine ⟨-(∑ k ∈ Finset.Icc 1 (n - 1),
      (1 - 2 * (k : ℤ) * ((k : ℤ) + 1) - 2 * (n : ℤ) + (n : ℤ) ^ 2) *
        P.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2), ?_⟩
  linarith

-- ============================================================
-- Step 3: Product identities and p^e-congruences for A and B
-- ============================================================

private lemma prod_Icc_eq_factorial (w : ℕ) : (∏ t ∈ Finset.Icc 1 w, (t : ℚ)) = (w.factorial : ℚ) := by
  have hnat : ∀ k : ℕ, (∏ t ∈ Finset.Icc 1 k, t) = k.factorial := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← Nat.cast_prod, hnat w]

private lemma choose_mul_fac_prod_sub (n w : ℕ) (hw : w ≤ n - 1) (hn : 1 ≤ n) :
    (w.factorial : ℚ) * ((n - 1).choose w : ℚ) = ∏ t ∈ Finset.Icc 1 w, ((n : ℚ) - (t : ℚ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hw
  have h2 : (n - 1).factorial = (n - 1 - w).factorial * ∏ t ∈ Finset.Icc 1 w, (n - t) := by
    have hrec : ∀ a b : ℕ, (a + b).factorial = a.factorial * ∏ t ∈ Finset.Icc 1 b, (a + t) := by
      intro a b; induction b with
      | zero => simp
      | succ b ih =>
        rw [← add_assoc, Nat.factorial_succ, ih,
          show Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
        ring
    have hr := hrec (n - 1 - w) w
    rw [Nat.sub_add_cancel hw] at hr
    rw [hr]; congr 1
    refine Finset.prod_bij (fun t _ => w + 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro t ht; rw [Finset.mem_Icc] at ht; exact ⟨w + 1 - t, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht; omega
  have h3 : w.factorial * (n - 1).choose w = ∏ t ∈ Finset.Icc 1 w, (n - t) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 1 - w))
    calc w.factorial * (n - 1).choose w * (n - 1 - w).factorial
        = (n - 1).choose w * w.factorial * (n - 1 - w).factorial := by ring
      _ = (n - 1).factorial := h1
      _ = (n - 1 - w).factorial * ∏ t ∈ Finset.Icc 1 w, (n - t) := h2
      _ = _ := by ring
  have h3q : (w.factorial : ℚ) * ((n - 1).choose w : ℚ) = ∏ t ∈ Finset.Icc 1 w, ((n - t : ℕ) : ℚ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, h3]
  rw [h3q]
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  exact Nat.cast_sub (by omega)

private lemma choose_mul_fac_prod_add (n w : ℕ) :
    (w.factorial : ℚ) * ((n + w).choose w : ℚ) = ∏ t ∈ Finset.Icc 1 w, ((n : ℚ) + (t : ℚ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show w ≤ n + w by omega)
  rw [Nat.add_sub_cancel] at h1
  have hrec : ∀ a b : ℕ, (a + b).factorial = a.factorial * ∏ t ∈ Finset.Icc 1 b, (a + t) := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [← add_assoc, Nat.factorial_succ, ih,
        show Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp)]
      ring
  have h3 : w.factorial * (n + w).choose w = ∏ t ∈ Finset.Icc 1 w, (n + t) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    calc w.factorial * (n + w).choose w * n.factorial
        = (n + w).choose w * w.factorial * n.factorial := by ring
      _ = (n + w).factorial := h1
      _ = n.factorial * ∏ t ∈ Finset.Icc 1 w, (n + t) := hrec n w
      _ = _ := by ring
  have h3q : (w.factorial : ℚ) * ((n + w).choose w : ℚ) = ∏ t ∈ Finset.Icc 1 w, ((n + t : ℕ) : ℚ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, h3]
  rw [h3q]
  refine Finset.prod_congr rfl fun t _ => Nat.cast_add n t

private lemma B_eq_prod (n w : ℕ) (hn : 1 ≤ n) (hw : w ≤ n - 1) :
    (B n w : ℚ) = (-1 : ℚ) ^ w * ∏ t ∈ Finset.Icc 1 w, (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
  have hsub := choose_mul_fac_prod_sub n w hw hn
  have hadd := choose_mul_fac_prod_add n w
  have hf0 : (w.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  apply mul_left_cancel₀ (mul_ne_zero hf0 hf0)
  have hL : (w.factorial : ℚ) * (w.factorial : ℚ) * (B n w : ℚ) =
      ((w.factorial : ℚ) * ((n - 1).choose w : ℚ)) * ((w.factorial : ℚ) * ((n + w).choose w : ℚ)) := by
    simp only [B, Nat.cast_mul]; ring
  rw [hL, hsub, hadd, ← Finset.prod_mul_distrib]
  have hR : (w.factorial : ℚ) * (w.factorial : ℚ) *
        ((-1 : ℚ) ^ w * ∏ t ∈ Finset.Icc 1 w, (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2)) =
      ∏ t ∈ Finset.Icc 1 w, (((t : ℚ) * (t : ℚ)) * ((-1 : ℚ) * (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2))) := by
    rw [← prod_Icc_eq_factorial w,
      show (-1 : ℚ) ^ w = ∏ _t ∈ Finset.Icc 1 w, (-1 : ℚ) by simp [Nat.card_Icc],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hR]
  refine Finset.prod_congr rfl fun t ht => ?_
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)
  field_simp [ht0]; ring

private lemma A_eq_prod (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (A n k : ℚ) = (-1 : ℚ) ^ k * (1 - (n : ℚ) / (k : ℚ)) *
      ∏ t ∈ Finset.Icc 1 (k - 1), (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
  have hsub := choose_mul_fac_prod_sub n k hkn hn
  have hadd := choose_mul_fac_prod_add n (k - 1)
  have hadd_eq : n + (k - 1) = n - 1 + k := by omega
  rw [hadd_eq] at hadd
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hf1 hf2)
  have hL : (k.factorial : ℚ) * ((k - 1).factorial : ℚ) * (A n k : ℚ) =
      ((k.factorial : ℚ) * ((n - 1).choose k : ℚ)) * (((k - 1).factorial : ℚ) * ((n - 1 + k).choose (k - 1) : ℚ)) := by
    simp only [A, Nat.cast_mul]; ring
  rw [hL, hsub, hadd]
  have hsplit_sub : (∏ t ∈ Finset.Icc 1 k, ((n : ℚ) - (t : ℚ))) =
      ((n : ℚ) - (k : ℚ)) * ∏ t ∈ Finset.Icc 1 (k - 1), ((n : ℚ) - (t : ℚ)) := by
    rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp; omega)]
  rw [hsplit_sub, mul_assoc, ← Finset.prod_mul_distrib]
  have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hk1]
    exact_mod_cast this
  have hR : (k.factorial : ℚ) * ((k - 1).factorial : ℚ) *
        ((-1 : ℚ) ^ k * (1 - (n : ℚ) / (k : ℚ)) *
          ∏ t ∈ Finset.Icc 1 (k - 1), (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2)) =
      ((n : ℚ) - (k : ℚ)) *
        ∏ t ∈ Finset.Icc 1 (k - 1), (((t : ℚ) * (t : ℚ)) * ((-1 : ℚ) * (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2))) := by
    have hpow : (-1 : ℚ) ^ k = (-1 : ℚ) * (-1 : ℚ) ^ (k - 1) := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk1]
      rw [pow_succ']
    rw [hfk, hpow, ← prod_Icc_eq_factorial (k - 1),
      show (-1 : ℚ) ^ (k - 1) = ∏ _t ∈ Finset.Icc 1 (k - 1), (-1 : ℚ) by simp [Nat.card_Icc]]
    have hfront : (k : ℚ) * ((-1 : ℚ) * (1 - (n : ℚ) / (k : ℚ))) = (n : ℚ) - (k : ℚ) := by
      field_simp [hk0]; ring
    calc (k : ℚ) * (∏ t ∈ Finset.Icc 1 (k - 1), (t : ℚ)) * (∏ t ∈ Finset.Icc 1 (k - 1), (t : ℚ)) *
          ((-1 : ℚ) * (∏ _t ∈ Finset.Icc 1 (k - 1), (-1 : ℚ)) * (1 - (n : ℚ) / (k : ℚ)) *
            ∏ t ∈ Finset.Icc 1 (k - 1), (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2))
        = ((k : ℚ) * ((-1 : ℚ) * (1 - (n : ℚ) / (k : ℚ)))) *
          ((∏ t ∈ Finset.Icc 1 (k - 1), (t : ℚ)) * (∏ t ∈ Finset.Icc 1 (k - 1), (t : ℚ)) *
           ((∏ _t ∈ Finset.Icc 1 (k - 1), (-1 : ℚ)) *
            ∏ t ∈ Finset.Icc 1 (k - 1), (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2))) := by ring
      _ = ((n : ℚ) - (k : ℚ)) *
          ∏ t ∈ Finset.Icc 1 (k - 1), (((t : ℚ) * (t : ℚ)) * ((-1 : ℚ) * (1 - (n : ℚ) ^ 2 / (t : ℚ) ^ 2))) := by
          rw [hfront, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hR]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)
  field_simp [ht0]; ring

private lemma prod_Icc_split_p {p K u r : ℕ} (hp : p.Prime) (hr : r < p) :
    (∏ t ∈ Finset.Icc 1 (u * p + r), (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)) =
      (∏ v ∈ Finset.Icc 1 u, (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)) *
      ∏ t ∈ (Finset.Icc 1 (u * p + r)).filter (fun t => ¬ p ∣ t),
        (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
  have hsplit : Finset.Icc 1 (u * p + r) =
      (Finset.Icc 1 (u * p + r)).filter (fun t => p ∣ t) ∪
      (Finset.Icc 1 (u * p + r)).filter (fun t => ¬ p ∣ t) := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.Icc 1 (u * p + r)).filter (fun t => p ∣ t))
      ((Finset.Icc 1 (u * p + r)).filter (fun t => ¬ p ∣ t)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_bij (fun t _ => t / p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht.2 with ⟨v, rfl⟩
    rw [Nat.mul_div_cancel_left v hp.pos, Finset.mem_Icc]
    constructor
    · exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at ht
    · nlinarith [hp.pos]
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    rcases ha.2 with ⟨va, rfl⟩; rcases hb.2 with ⟨vb, rfl⟩
    rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
    rw [hab]
  · intro v hv
    rw [Finset.mem_Icc] at hv
    refine ⟨p * v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p v⟩,
      Nat.mul_div_cancel_left v hp.pos⟩
    · nlinarith [hp.pos]
    · nlinarith [hp.pos]
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht.2 with ⟨v, rfl⟩
    rw [Nat.mul_div_cancel_left v hp.pos]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hv0 : (v : ℚ) ≠ 0 := by
      intro h0; have : v = 0 := by exact_mod_cast h0
      subst this; simp at ht
    push_cast; field_simp [hp0, hv0]

private lemma prod_ndiv_p_sub_one_pdiv {p K M : ℕ} (hp : p.Prime) :
    PDiv p (padicValNat p (p * K))
      ((∏ t ∈ (Finset.Icc 1 M).filter (fun t => ¬ p ∣ t),
        (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p (p * K)
  have he_dvd : ((p : ℤ) ^ e) ∣ ((p * K : ℕ) : ℤ) := by exact_mod_cast pow_padicValNat_dvd
  have hf : ∀ t ∈ (Finset.Icc 1 M).filter (fun t => ¬ p ∣ t),
      PDiv p e (-(((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hcop : Nat.Coprime (t ^ 2) p := (hp.coprime_iff_not_dvd.mpr ht.2).symm.pow_left 2
    have hnum : PDiv p (2 * e) (((p * K : ℕ) : ℚ) ^ 2) := by
      have h1 : PDiv p e ((p * K : ℕ) : ℚ) := PDiv.intCast_pow_dvd he_dvd
      simpa [two_mul, sq] using h1.mul h1
    have hdiv := ((hnum.mono (by omega : e ≤ 2 * e)).div_nat_coprime hcop).neg
    simpa [Nat.cast_pow, neg_div] using hdiv
  have h1 := prod_one_add_sub_one_pdiv hp _ _ hf
  have hrew : (∏ t ∈ (Finset.Icc 1 M).filter (fun t => ¬ p ∣ t),
        (1 + -(((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2))) =
      ∏ t ∈ (Finset.Icc 1 M).filter (fun t => ¬ p ∣ t),
        (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2) := by
    refine Finset.prod_congr rfl fun _ _ => by ring
  rwa [hrew] at h1

private lemma B_sq_cong {p K u r : ℕ} (hp : p.Prime) (hK : 1 ≤ K) (hu : u < K) (hr : r < p) :
    ((p : ℤ) ^ padicValNat p (p * K)) ∣ ((B (p * K) (u * p + r) : ℤ) ^ 2 - (B K u : ℤ) ^ 2) := by
  apply PDiv.int_dvd_of_pdiv hp
  push_cast
  have hle1 : u * p + r ≤ p * K - 1 := by
    have : u * p + p ≤ p * K := by nlinarith
    omega
  rw [B_eq_prod (p * K) (u * p + r) (Nat.mul_pos hp.pos hK) hle1,
    B_eq_prod K u hK (by omega), prod_Icc_split_p hp hr]
  set P : ℚ := ∏ t ∈ (Finset.Icc 1 (u * p + r)).filter (fun t => ¬ p ∣ t),
    (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)
  set Q : ℚ := ∏ v ∈ Finset.Icc 1 u, (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)
  have hsq1 : ∀ m : ℕ, ((-1 : ℚ) ^ m) ^ 2 = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hQ_sq : (B K u : ℚ) ^ 2 = Q ^ 2 := by
    rw [B_eq_prod K u hK (by omega), mul_pow, hsq1, one_mul]
  have hrew : ((-1 : ℚ) ^ (u * p + r) * (Q * P)) ^ 2 - ((-1 : ℚ) ^ u * Q) ^ 2 =
      (B K u : ℚ) ^ 2 * ((P - 1) * ((P - 1) + 2)) := by
    rw [hQ_sq]
    simp only [mul_pow, hsq1]
    ring
  rw [hrew]
  have hP : PDiv p (padicValNat p (p * K)) (P - 1) := prod_ndiv_p_sub_one_pdiv hp (M := u * p + r)
  have hP2 : PDiv p 0 ((P - 1) + 2) :=
    (hP.mono (Nat.zero_le _)).add hp (by simpa using PDiv.natCast p 2)
  have hB0 : PDiv p 0 ((B K u : ℚ) ^ 2) := by
    rw [← Nat.cast_pow]; exact PDiv.natCast p (B K u ^ 2)
  exact (hB0.mul (hP.mul hP2)).mono (by omega)

private lemma A_sq_ndiv_cong {p K u r : ℕ} (hp : p.Prime) (hK : 1 ≤ K) (hu : u < K)
    (hr1 : 1 ≤ r) (hr : r < p) :
    ((p : ℤ) ^ padicValNat p (p * K)) ∣ ((A (p * K) (u * p + r) : ℤ) ^ 2 - (B K u : ℤ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  apply PDiv.int_dvd_of_pdiv hp
  push_cast
  have hle1 : u * p + r ≤ p * K - 1 := by
    have : u * p + p ≤ p * K := by nlinarith
    omega
  rw [A_eq_prod (p * K) (u * p + r) (Nat.mul_pos hp.pos hK) (by omega) hle1,
    B_eq_prod K u hK (by omega)]
  rw [show u * p + r - 1 = u * p + (r - 1) by omega, prod_Icc_split_p hp (by omega : r - 1 < p)]
  set P : ℚ := ∏ t ∈ (Finset.Icc 1 (u * p + (r - 1))).filter (fun t => ¬ p ∣ t),
    (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)
  set Q : ℚ := ∏ v ∈ Finset.Icc 1 u, (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)
  set f : ℚ := 1 - ((p * K : ℕ) : ℚ) / ((u * p + r : ℕ) : ℚ)
  have hsq1 : ∀ m : ℕ, ((-1 : ℚ) ^ m) ^ 2 = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hQ_sq : (B K u : ℚ) ^ 2 = Q ^ 2 := by
    rw [B_eq_prod K u hK (by omega), mul_pow, hsq1, one_mul]
  have hrew : ((-1 : ℚ) ^ (u * p + r) * f * (Q * P)) ^ 2 - ((-1 : ℚ) ^ u * Q) ^ 2 =
      (B K u : ℚ) ^ 2 * ((f * P - 1) * ((f * P - 1) + 2)) := by
    rw [hQ_sq]
    simp only [mul_pow, hsq1]
    ring
  rw [hrew]
  set e := padicValNat p (p * K)
  have hf_sub : PDiv p e (f - 1) := by
    have hcop : Nat.Coprime (u * p + r) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p u)).mp hd)
      omega
    have he_dvd : ((p : ℤ) ^ e) ∣ ((p * K : ℕ) : ℤ) := by exact_mod_cast pow_padicValNat_dvd
    have h1 := ((PDiv.intCast_pow_dvd he_dvd).div_nat_coprime hcop).neg
    have hfeq : f - 1 = -(((p * K : ℕ) : ℚ) / ((u * p + r : ℕ) : ℚ)) := by simp only [f]; ring
    rwa [hfeq]
  have hP : PDiv p e (P - 1) := prod_ndiv_p_sub_one_pdiv hp (M := u * p + (r - 1))
  have hfP : PDiv p e (f * P - 1) := by
    have hsplit : f * P - 1 = (f - 1) + (P - 1) + (f - 1) * (P - 1) := by ring
    rw [hsplit]
    exact (hf_sub.add hp hP).add hp ((hf_sub.mul hP).mono (by omega))
  have hfP2 : PDiv p 0 ((f * P - 1) + 2) :=
    (hfP.mono (Nat.zero_le _)).add hp (by simpa using PDiv.natCast p 2)
  have hB0 : PDiv p 0 ((B K u : ℚ) ^ 2) := by
    rw [← Nat.cast_pow]; exact PDiv.natCast p (B K u ^ 2)
  exact (hB0.mul (hfP.mul hfP2)).mono (by omega)

private lemma A_sq_div_cong {p K i : ℕ} (hp : p.Prime) (hK : 1 ≤ K) (hi1 : 1 ≤ i) (hiK : i < K) :
    ((p : ℤ) ^ padicValNat p (p * K)) ∣ ((A (p * K) (p * i) : ℤ) ^ 2 - (A K i : ℤ) ^ 2) := by
  apply PDiv.int_dvd_of_pdiv hp
  push_cast
  have hle1 : p * i ≤ p * K - 1 := by
    have : p * i + p ≤ p * K := by nlinarith
    have := hp.one_le; omega
  rw [A_eq_prod (p * K) (p * i) (Nat.mul_pos hp.pos hK) (Nat.mul_pos hp.pos hi1) hle1,
    A_eq_prod K i hK hi1 (by omega)]
  have hsub_eq : p * i - 1 = (i - 1) * p + (p - 1) := by
    have : (i - 1) * p + p = p * i := by
      rw [mul_comm, ← mul_add_one, Nat.sub_add_cancel hi1]
    have := hp.one_le; omega
  rw [hsub_eq, prod_Icc_split_p hp (by have := hp.one_le; omega : p - 1 < p)]
  have hrat : ((p * K : ℕ) : ℚ) / ((p * i : ℕ) : ℚ) = (K : ℚ) / (i : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hp0, hi0]
  rw [hrat]
  set P : ℚ := ∏ t ∈ (Finset.Icc 1 ((i - 1) * p + (p - 1))).filter (fun t => ¬ p ∣ t),
    (1 - ((p * K : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)
  set Q : ℚ := (1 - (K : ℚ) / (i : ℚ)) * ∏ v ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)
  have hsq1 : ∀ m : ℕ, ((-1 : ℚ) ^ m) ^ 2 = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hQ_sq : (A K i : ℚ) ^ 2 = Q ^ 2 := by
    rw [A_eq_prod K i hK hi1 (by omega), show (-1 : ℚ) ^ i * (1 - (K : ℚ) / (i : ℚ)) *
      ∏ t ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (t : ℚ) ^ 2) = (-1 : ℚ) ^ i * Q by simp only [Q]; ring,
      mul_pow, hsq1, one_mul]
  have hrew : ((-1 : ℚ) ^ (p * i) * (1 - (K : ℚ) / (i : ℚ)) *
        ((∏ v ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)) * P)) ^ 2 -
      ((-1 : ℚ) ^ i * (1 - (K : ℚ) / (i : ℚ)) *
        ∏ t ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (t : ℚ) ^ 2)) ^ 2 =
      (A K i : ℚ) ^ 2 * ((P - 1) * ((P - 1) + 2)) := by
    rw [hQ_sq]
    have h1 : (-1 : ℚ) ^ (p * i) * (1 - (K : ℚ) / (i : ℚ)) *
        ((∏ v ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (v : ℚ) ^ 2)) * P) =
        (-1 : ℚ) ^ (p * i) * Q * P := by simp only [Q]; ring
    have h2 : (-1 : ℚ) ^ i * (1 - (K : ℚ) / (i : ℚ)) *
        ∏ t ∈ Finset.Icc 1 (i - 1), (1 - (K : ℚ) ^ 2 / (t : ℚ) ^ 2) =
        (-1 : ℚ) ^ i * Q := by simp only [Q]; ring
    rw [h1, h2]
    simp only [mul_pow, hsq1]
    ring
  rw [hrew]
  have hP : PDiv p (padicValNat p (p * K)) (P - 1) := prod_ndiv_p_sub_one_pdiv hp (M := (i - 1) * p + (p - 1))
  have hP2 : PDiv p 0 ((P - 1) + 2) :=
    (hP.mono (Nat.zero_le _)).add hp (by simpa using PDiv.natCast p 2)
  have hA0 : PDiv p 0 ((A K i : ℚ) ^ 2) := by
    rw [← Nat.cast_pow]; exact PDiv.natCast p (A K i ^ 2)
  exact (hA0.mul (hP.mul hP2)).mono (by omega)

-- ============================================================
-- Step 4: Power sum divisibility and induction on padicValNat p n
-- ============================================================

private lemma sum_pow_range_p_dvd {p d : ℕ} (hp : p.Prime) (hd : d + 2 ≤ p) :
    (p : ℤ) ∣ ∑ r ∈ Finset.range p, (r : ℤ) ^ d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_pow, Int.cast_natCast]
  have hsum_univ : (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) = ∑ x : ZMod p, x ^ d := by
    refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have h1 : a % p = b % p := by
        have := congrArg ZMod.val hab
        simpa [ZMod.val_natCast] using this
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [hsum_univ]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgd_ne : (g : ZMod p) ^ d ≠ 1 := by
    intro h1
    have hgu : g ^ d = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hscale : (g : ZMod p) ^ d * (∑ x : ZMod p, x ^ d) = ∑ x : ZMod p, x ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact mul_left_cancel₀ g.ne_zero hab
    · intro y _; exact ⟨(g⁻¹ : (ZMod p)ˣ) * y, Finset.mem_univ _, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
    · intro x _; rw [mul_pow]
  have h0 : ((g : ZMod p) ^ d - 1) * (∑ x : ZMod p, x ^ d) = 0 := by
    rw [sub_mul, one_mul, hscale, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgd_ne)

private lemma sum_pow_Icc_p_dvd {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hd : d + 2 ≤ p) :
    (p : ℤ) ∣ ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ d := by
  have heq : (∑ r ∈ Finset.range p, (r : ℤ) ^ d) = ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ d := by
    rw [show Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; have := hp.one_le; omega]
    rw [Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [← heq]
  exact sum_pow_range_p_dvd hp hd

private lemma sum_pow_B_sq_dvd {p : ℕ} (hp : p.Prime) :
    ∀ e M t : ℕ, 1 ≤ M → padicValNat p M = e → t + 2 ≤ p →
      ((p : ℤ) ^ e) ∣ ∑ u ∈ Finset.range M, (u : ℤ) ^ t * (B M u : ℤ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  intro e
  induction e with
  | zero => intro _ _ _ _ _; rw [pow_zero]; exact one_dvd _
  | succ e ih =>
    intro M t hM he ht
    have hpM : p ∣ M := by
      have : p ^ (e + 1) ∣ M := he ▸ pow_padicValNat_dvd
      exact dvd_trans (dvd_pow_self p (by omega)) this
    rcases hpM with ⟨K, rfl⟩
    have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hM
    have heK : padicValNat p K = e := by
      rw [padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt] at he; omega
    have hsplit : (∑ w ∈ Finset.range (p * K), (w : ℤ) ^ t * (B (p * K) w : ℤ) ^ 2) =
        ∑ u ∈ Finset.range K, ∑ r ∈ Finset.range p,
          ((u * p + r : ℕ) : ℤ) ^ t * (B (p * K) (u * p + r) : ℤ) ^ 2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun w _ => (w / p, w % p)) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_range] at hw
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt w hp.pos⟩
      · intro a _ b _ hab
        rcases Prod.mk.inj hab with ⟨h1, h2⟩
        rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
      · intro q hq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
        refine ⟨q.1 * p + q.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
        exact Prod.ext (by rw [mul_comm q.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hq.2, add_zero])
          (by rw [mul_comm q.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.2])
      · intro w _; congr 1 <;> rw [mul_comm (w / p) p, Nat.div_add_mod]
    rw [hsplit]
    have hcong : ((p : ℤ) ^ (e + 1)) ∣
        ((∑ u ∈ Finset.range K, ∑ r ∈ Finset.range p,
            ((u * p + r : ℕ) : ℤ) ^ t * (B (p * K) (u * p + r) : ℤ) ^ 2) -
         (∑ u ∈ Finset.range K, ∑ r ∈ Finset.range p,
            ((u * p + r : ℕ) : ℤ) ^ t * (B K u : ℤ) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun u hu => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r hr => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hb := B_sq_cong hp hK (Finset.mem_range.mp hu) (Finset.mem_range.mp hr)
      rwa [he] at hb
    have hmain : ((p : ℤ) ^ (e + 1)) ∣
        ∑ u ∈ Finset.range K, ∑ r ∈ Finset.range p,
          ((u * p + r : ℕ) : ℤ) ^ t * (B K u : ℤ) ^ 2 := by
      have hexp : (∑ u ∈ Finset.range K, ∑ r ∈ Finset.range p,
            ((u * p + r : ℕ) : ℤ) ^ t * (B K u : ℤ) ^ 2) =
          ∑ s ∈ Finset.range (t + 1),
            ((t.choose s : ℤ) * (p : ℤ) ^ s) *
              (∑ r ∈ Finset.range p, (r : ℤ) ^ (t - s)) *
              (∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
        have hinner : ∀ u ∈ Finset.range K,
            (∑ r ∈ Finset.range p, ((u * p + r : ℕ) : ℤ) ^ t * (B K u : ℤ) ^ 2) =
            ∑ s ∈ Finset.range (t + 1),
              ((t.choose s : ℤ) * (p : ℤ) ^ s) *
                (∑ r ∈ Finset.range p, (r : ℤ) ^ (t - s)) *
                ((u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
          intro u _
          have hb : ∀ r ∈ Finset.range p,
              ((u * p + r : ℕ) : ℤ) ^ t * (B K u : ℤ) ^ 2 =
              ∑ s ∈ Finset.range (t + 1),
                ((t.choose s : ℤ) * (p : ℤ) ^ s) * (r : ℤ) ^ (t - s) * ((u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
            intro r _
            push_cast
            rw [add_pow, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by rw [mul_pow]; ring
          rw [Finset.sum_congr rfl hb, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
      rw [hexp]
      refine Finset.dvd_sum fun s hs => ?_
      rw [Finset.mem_range] at hs
      have h1 : (p : ℤ) ∣ ∑ r ∈ Finset.range p, (r : ℤ) ^ (t - s) :=
        sum_pow_range_p_dvd hp (by omega)
      have h2 : ((p : ℤ) ^ e) ∣ ∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2 :=
        ih K s hK heK (by omega)
      have h12 := mul_dvd_mul h1 h2
      rw [← pow_succ'] at h12
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right h12 _
    simpa using dvd_add hcong hmain

private lemma sum_pow_A_sq_dvd {p : ℕ} (hp : p.Prime) :
    ∀ e n j : ℕ, 1 ≤ n → padicValNat p n = e → 1 ≤ j → j + 2 ≤ p →
      ((p : ℤ) ^ e) ∣ ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) ^ j * (A n k : ℤ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  intro e
  induction e with
  | zero => intro _ _ _ _ _ _; rw [pow_zero]; exact one_dvd _
  | succ e ih =>
    intro n j hn he hj1 hj2
    have hpn : p ∣ n := by
      have : p ^ (e + 1) ∣ n := he ▸ pow_padicValNat_dvd
      exact dvd_trans (dvd_pow_self p (by omega)) this
    rcases hpn with ⟨K, rfl⟩
    have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hn
    have heK : padicValNat p K = e := by
      rw [padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt] at he; omega
    have hsplit : Finset.Icc 1 (p * K - 1) =
        (Finset.Icc 1 (p * K - 1)).filter (fun k => p ∣ k) ∪
        (Finset.Icc 1 (p * K - 1)).filter (fun k => ¬ p ∣ k) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 (p * K - 1)).filter (fun k => p ∣ k))
        ((Finset.Icc 1 (p * K - 1)).filter (fun k => ¬ p ∣ k)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    refine dvd_add ?_ ?_
    · -- p | k part
      have hbij : (∑ k ∈ (Finset.Icc 1 (p * K - 1)).filter (fun k => p ∣ k),
            (k : ℤ) ^ j * (A (p * K) k : ℤ) ^ 2) =
          ∑ i ∈ Finset.Icc 1 (K - 1), ((p * i : ℕ) : ℤ) ^ j * (A (p * K) (p * i) : ℤ) ^ 2 := by
        refine Finset.sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          rcases hk.2 with ⟨i, rfl⟩
          rw [Nat.mul_div_cancel_left i hp.pos, Finset.mem_Icc]
          constructor
          · exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk
          · have : p * i < p * K := by have := Nat.mul_pos hp.pos hK; omega
            have := Nat.lt_of_mul_lt_mul_left this; omega
        · intro a ha b hb hab
          rw [Finset.mem_filter] at ha hb
          rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩
          rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
          rw [hab]
        · intro i hi
          rw [Finset.mem_Icc] at hi
          refine ⟨p * i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p i⟩,
            Nat.mul_div_cancel_left i hp.pos⟩
          · nlinarith [hp.pos]
          · have : p * i < p * K := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
            omega
        · intro k hk
          rw [Finset.mem_filter] at hk
          rcases hk.2 with ⟨i, rfl⟩
          rw [Nat.mul_div_cancel_left i hp.pos]
      rw [hbij]
      have hcong : ((p : ℤ) ^ (e + 1)) ∣
          ((∑ i ∈ Finset.Icc 1 (K - 1), ((p * i : ℕ) : ℤ) ^ j * (A (p * K) (p * i) : ℤ) ^ 2) -
           (∑ i ∈ Finset.Icc 1 (K - 1), ((p * i : ℕ) : ℤ) ^ j * (A K i : ℤ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        have ha := A_sq_div_cong hp hK hi.1 (by omega)
        rwa [he] at ha
      have hmain : ((p : ℤ) ^ (e + 1)) ∣
          ∑ i ∈ Finset.Icc 1 (K - 1), ((p * i : ℕ) : ℤ) ^ j * (A K i : ℤ) ^ 2 := by
        have hfac : (∑ i ∈ Finset.Icc 1 (K - 1), ((p * i : ℕ) : ℤ) ^ j * (A K i : ℤ) ^ 2) =
            (p : ℤ) ^ j * ∑ i ∈ Finset.Icc 1 (K - 1), (i : ℤ) ^ j * (A K i : ℤ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; rw [mul_pow]; ring
        rw [hfac]
        have hih := ih K j hK heK hj1 hj2
        have htot := mul_dvd_mul (dvd_refl ((p : ℤ) ^ j)) hih
        rw [← pow_add] at htot
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) htot
      simpa using dvd_add hcong hmain
    · -- p !| k part
      have hbij : (∑ k ∈ (Finset.Icc 1 (p * K - 1)).filter (fun k => ¬ p ∣ k),
            (k : ℤ) ^ j * (A (p * K) k : ℤ) ^ 2) =
          ∑ u ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 (p - 1),
            ((u * p + r : ℕ) : ℤ) ^ j * (A (p * K) (u * p + r) : ℤ) ^ 2 := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          have hlt : k < p * K := by have := Nat.mul_pos hp.pos hK; omega
          have hmod_ne : k % p ≠ 0 := fun h0 => hk.2 (Nat.dvd_of_mod_eq_zero h0)
          have hmod_lt : k % p < p := Nat.mod_lt k hp.pos
          exact ⟨Nat.div_lt_of_lt_mul (by linarith), ⟨by omega, by omega⟩⟩
        · intro a _ b _ hab
          rcases Prod.mk.inj hab with ⟨h1, h2⟩
          rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
        · intro q hq
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
          refine ⟨q.1 * p + q.2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
          · have h1 : q.1 + 1 ≤ K := hq.1
            have h2 : q.2 < p := by have := hp.one_le; omega
            have : q.1 * p + q.2 < p * K := by nlinarith
            omega
          · intro hd
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p q.1)).mp hd)
            omega
          · exact Prod.ext (by rw [mul_comm q.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero])
              (by rw [mul_comm q.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
        · intro k _; congr 1 <;> rw [mul_comm (k / p) p, Nat.div_add_mod]
      rw [hbij]
      have hcong : ((p : ℤ) ^ (e + 1)) ∣
          ((∑ u ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 (p - 1),
              ((u * p + r : ℕ) : ℤ) ^ j * (A (p * K) (u * p + r) : ℤ) ^ 2) -
           (∑ u ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 (p - 1),
              ((u * p + r : ℕ) : ℤ) ^ j * (B K u : ℤ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun u hu => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        have ha := A_sq_ndiv_cong hp hK (Finset.mem_range.mp hu) hr.1 (by have := hp.one_le; omega)
        rwa [he] at ha
      have hmain : ((p : ℤ) ^ (e + 1)) ∣
          ∑ u ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 (p - 1),
            ((u * p + r : ℕ) : ℤ) ^ j * (B K u : ℤ) ^ 2 := by
        have hexp : (∑ u ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 (p - 1),
              ((u * p + r : ℕ) : ℤ) ^ j * (B K u : ℤ) ^ 2) =
            ∑ s ∈ Finset.range (j + 1),
              ((j.choose s : ℤ) * (p : ℤ) ^ s) *
                (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ (j - s)) *
                (∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
          have hinner : ∀ u ∈ Finset.range K,
              (∑ r ∈ Finset.Icc 1 (p - 1), ((u * p + r : ℕ) : ℤ) ^ j * (B K u : ℤ) ^ 2) =
              ∑ s ∈ Finset.range (j + 1),
                ((j.choose s : ℤ) * (p : ℤ) ^ s) *
                  (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ (j - s)) *
                  ((u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
            intro u _
            have hb : ∀ r ∈ Finset.Icc 1 (p - 1),
                ((u * p + r : ℕ) : ℤ) ^ j * (B K u : ℤ) ^ 2 =
                ∑ s ∈ Finset.range (j + 1),
                  ((j.choose s : ℤ) * (p : ℤ) ^ s) * (r : ℤ) ^ (j - s) * ((u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by
              intro r _
              push_cast
              rw [add_pow, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by rw [mul_pow]; ring
            rw [Finset.sum_congr rfl hb, Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
        rw [hexp]
        refine Finset.dvd_sum fun s hs => ?_
        rw [Finset.mem_range] at hs
        have hB : ((p : ℤ) ^ e) ∣ ∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2 :=
          sum_pow_B_sq_dvd hp e K s hK heK (by omega)
        by_cases hsj : s = j
        · subst hsj
          have h12 := mul_dvd_mul (dvd_refl ((p : ℤ) ^ s)) hB
          rw [← pow_add] at h12
          have hrew : ((s.choose s : ℤ) * (p : ℤ) ^ s) *
                (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ (s - s)) *
                (∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2) =
              ((s.choose s : ℤ) * (∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ (s - s))) *
                ((p : ℤ) ^ s * ∑ u ∈ Finset.range K, (u : ℤ) ^ s * (B K u : ℤ) ^ 2) := by ring
          rw [hrew]
          exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h12) _
        · have h1 : (p : ℤ) ∣ ∑ r ∈ Finset.Icc 1 (p - 1), (r : ℤ) ^ (j - s) :=
            sum_pow_Icc_p_dvd hp (by omega) (by omega)
          have h12 := mul_dvd_mul h1 hB
          rw [← pow_succ'] at h12
          rw [mul_assoc]
          exact dvd_mul_of_dvd_right h12 _
      simpa using dvd_add hcong hmain

private lemma nat_dvd_int_of_prime_pow {n : ℕ} {z : ℤ} (hn : 1 ≤ n)
    (h : ∀ p : ℕ, p.Prime → ((p : ℤ) ^ padicValNat p n) ∣ z) : (n : ℤ) ∣ z := by
  by_cases hz : z = 0
  · rw [hz]; exact dvd_zero _
  have habs : n ∣ z.natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr hz)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hd_nat : p ^ padicValNat p n ∣ z.natAbs := by
        rw [← Int.natCast_dvd, Int.natCast_pow]
        exact h p hp
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.mpr habs

private lemma dvd_sum_poly_A_sq {n d : ℕ} (hn : 1 ≤ n) (Q : Polynomial ℤ)
    (hQ0 : Q.eval 0 = 0) (hQdeg : Q.natDegree ≤ d)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → d + 2 ≤ p) :
    (n : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (n - 1), Q.eval (k : ℤ) * (A n k : ℤ) ^ 2 := by
  apply nat_dvd_int_of_prime_pow hn
  intro p hp
  by_cases hpn : p ∣ n
  · have hp_ge : d + 2 ≤ p := hprime p hp hpn
    have hcoeff0 : Q.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hrew : (∑ k ∈ Finset.Icc 1 (n - 1), Q.eval (k : ℤ) * (A n k : ℤ) ^ 2) =
        ∑ j ∈ Finset.Icc 1 d, Q.coeff j * ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) ^ j * (A n k : ℤ) ^ 2 := by
      have heval : ∀ k ∈ Finset.Icc 1 (n - 1),
          Q.eval (k : ℤ) * (A n k : ℤ) ^ 2 =
          ∑ j ∈ Finset.Icc 1 d, Q.coeff j * ((k : ℤ) ^ j * (A n k : ℤ) ^ 2) := by
        intro k _
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg)]
        rw [show Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), hcoeff0, zero_mul, zero_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl heval, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact dvd_mul_of_dvd_right (sum_pow_A_sq_dvd hp (padicValNat p n) n j hn rfl hj.1 (by omega)) _
  · have h0 : padicValNat p n = 0 := padicValNat.eq_zero_of_not_dvd hpn
    rw [h0, pow_zero]; exact one_dvd _

-- ============================================================
-- Step 5: Main theorems
-- ============================================================

private lemma main_general (m : ℕ) (hm : 2 ≤ m) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ∀ n : ℕ, Odd n → (∀ p ∈ P, ¬ p ∣ n) → n ^ 4 ∣ OMA.S_oeis_a357512.u m (n - 1) := by
  obtain ⟨D, Pm, hD_pos, hPm_deg, hL⟩ := exists_poly_L (m - 2)
  have hL' : ∀ k : ℤ, (k + 1) ^ 2 * Pm.eval (k + 1) - (k - 1) ^ 2 * Pm.eval k = (D : ℤ) * k ^ (2 * m - 3) := by
    intro k; simpa [show 2 * (m - 2) + 1 = 2 * m - 3 by omega] using hL k
  refine ⟨(Finset.range (2 * m + 1) ∪ D.primeFactors).filter Nat.Prime,
    fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  intro n hodd hndvd
  have hn1 : 1 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  rw [u_factor_sq m n hm hn1]
  rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]
  refine Nat.mul_dvd_mul_left (n ^ 2) ?_
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have htel := telescope_A_sq n D m Pm hn1 hm hL'
  set Q : Polynomial ℤ := Polynomial.X * (Polynomial.X + 1) * Pm.comp (Polynomial.X + 1)
  have hQ_eval : ∀ k : ℤ, Q.eval k = k * (k + 1) * Pm.eval (k + 1) := fun k => by
    simp [Q, Polynomial.eval_comp]
  have hQ0 : Q.eval 0 = 0 := by rw [hQ_eval 0]; ring
  have hQdeg : Q.natDegree ≤ 2 * m - 2 := by
    have hx1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_one]; omega))
    have hdeg1 : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hx : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have hdeg2 : (Pm.comp (Polynomial.X + 1)).natDegree ≤ 2 * (m - 2) := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      calc Pm.natDegree * (Polynomial.X + 1 : Polynomial ℤ).natDegree
          ≤ 2 * (m - 2) * 1 := Nat.mul_le_mul hPm_deg hx1
        _ = 2 * (m - 2) := mul_one _
    have htot : Q.natDegree ≤ (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree +
        (Pm.comp (Polynomial.X + 1)).natDegree := Polynomial.natDegree_mul_le
    omega
  have hprime_ge : ∀ p : ℕ, p.Prime → p ∣ n → (2 * m - 2) + 2 ≤ p := by
    intro p hp hpn
    by_contra hlt
    have hmem : p ∈ (Finset.range (2 * m + 1) ∪ D.primeFactors).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
      exact ⟨Or.inl (by omega), hp⟩
    exact hndvd p hmem hpn
  have hQ_dvd : (n : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (n - 1),
      (k : ℤ) * ((k : ℤ) + 1) * Pm.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2 := by
    have hsum_eq : (∑ k ∈ Finset.Icc 1 (n - 1),
          (k : ℤ) * ((k : ℤ) + 1) * Pm.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 (n - 1), Q.eval (k : ℤ) * (A n k : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => by rw [hQ_eval]
    rw [hsum_eq]
    exact dvd_sum_poly_A_sq hn1 Q hQ0 hQdeg hprime_ge
  have h2nQ : ((n : ℤ) ^ 2) ∣
      (2 * (n : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (k : ℤ) * ((k : ℤ) + 1) * Pm.eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) := by
    rw [sq, mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (n : ℤ) hQ_dvd) 2
  have hD_sum : ((n : ℤ) ^ 2) ∣
      (D : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) ^ (2 * m - 1) * (A n k : ℤ) ^ 2 := by
    simpa using dvd_sub htel h2nQ
  have hcop_nat : Nat.Coprime (n ^ 2) D := by
    refine (Nat.coprime_iff_gcd_eq_one.mpr ?_).pow_left 2
    by_contra hne
    have hmin_p := Nat.minFac_prime hne
    have hmin_dvd : (Nat.gcd n D).minFac ∣ Nat.gcd n D := Nat.minFac_dvd _
    have hpn : (Nat.gcd n D).minFac ∣ n := dvd_trans hmin_dvd (Nat.gcd_dvd_left n D)
    have hpD : (Nat.gcd n D).minFac ∣ D := dvd_trans hmin_dvd (Nat.gcd_dvd_right n D)
    have hmem : (Nat.gcd n D).minFac ∈ (Finset.range (2 * m + 1) ∪ D.primeFactors).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_union]
      exact ⟨Or.inr (Nat.mem_primeFactors.mpr ⟨hmin_p, hpD, by omega⟩), hmin_p⟩
    exact hndvd _ hmem hpn
  have hcop : IsCoprime ((n : ℤ) ^ 2) (D : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hD_sum

private lemma main_a357512 (n : ℕ) (hn6 : n % 6 = 1 ∨ n % 6 = 5) :
    n ^ 4 ∣ OMA.S_oeis_a357512.a (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  simp only [OMA.S_oeis_a357512.a]
  rw [u_factor_sq 2 n le_rfl hn1]
  rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]
  refine Nat.mul_dvd_mul_left (n ^ 2) ?_
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hL : ∀ k : ℤ, (k + 1) ^ 2 * (1 : Polynomial ℤ).eval (k + 1) - (k - 1) ^ 2 * (1 : Polynomial ℤ).eval k =
      ((4 : ℕ) : ℤ) * k ^ (2 * 2 - 3) := by
    intro k; simp; ring
  have htel := telescope_A_sq n 4 2 1 hn1 le_rfl hL
  have hprime_ge : ∀ p : ℕ, p.Prime → p ∣ n → 4 ≤ p := by
    intro p hp hpn
    have h2 : p ≠ 2 := by
      rintro rfl; rcases hpn with ⟨k, rfl⟩; omega
    have h3 : p ≠ 3 := by
      rintro rfl; rcases hpn with ⟨k, rfl⟩; omega
    have := hp.two_le; omega
  have hQ_dvd : (n : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (n - 1),
      (k : ℤ) * ((k : ℤ) + 1) * (1 : Polynomial ℤ).eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2 := by
    have hsum_eq : (∑ k ∈ Finset.Icc 1 (n - 1),
          (k : ℤ) * ((k : ℤ) + 1) * (1 : Polynomial ℤ).eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (Polynomial.X * (Polynomial.X + 1)).eval (k : ℤ) * (A n k : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hsum_eq]
    have hdeg : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hx : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := Polynomial.natDegree_X_le
      have hx1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_one]; omega))
      omega
    exact dvd_sum_poly_A_sq hn1 (Polynomial.X * (Polynomial.X + 1)) (by simp) hdeg hprime_ge
  have h2nQ : ((n : ℤ) ^ 2) ∣
      (2 * (n : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (k : ℤ) * ((k : ℤ) + 1) * (1 : Polynomial ℤ).eval ((k : ℤ) + 1) * (A n k : ℤ) ^ 2) := by
    rw [sq, mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (n : ℤ) hQ_dvd) 2
  have h4_sum : ((n : ℤ) ^ 2) ∣
      ((4 : ℕ) : ℤ) * ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) ^ (2 * 2 - 1) * (A n k : ℤ) ^ 2 := by
    simpa using dvd_sub htel h2nQ
  have hcop_nat : Nat.Coprime (n ^ 2) 4 := by
    have h2 : Nat.Coprime n 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
    exact (h2.pow_right 2).pow_left 2
  have hcop : IsCoprime ((n : ℤ) ^ 2) ((4 : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left h4_sum

end OMA_A357512

theorem OMA.rootMain : type_of% @OMA.S_oeis_a357512.main :=
  ⟨OMA_A357512.main_general, OMA_A357512.main_a357512⟩

-- The step oeis-a357512.R1.H2 is a component of the statement proved above. The proof above is the merged
-- proofs/oeis-a357512.lean from lefttosolve2/open-math-agents main, reused verbatim (credit to its authors);
-- only its final theorem is renamed to OMA.rootMain.
theorem OMA.solution : OMA.R_oeis_a357512_R1.H2 := OMA.rootMain.2
