import OMAStatements.S_oeis_a202750

-- Reduction oeis-a202750.R1 of A202750 (Z.-W. Sun, twelve integer means of S_k(x) = sum_j C(k,j)^4 x^j)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write T(n) = sum_{k<n} (A k + B) S_k(x) for a row (x, A, B, D). The claim D n | T(n) is local: it holds as soon as
-- p^t | T(n) for every prime p and every t with p^t | D n (dvd_of_prime_pow, from Nat.dvd_iff_prime_pow_dvd_dvd).
-- This file proves the local claim at every prime p dividing x, for every n, and for all twelve rows:
--  * Vandermonde: C(k + p^s, j) - C(k, j) = sum_{1 <= i <= j} C(p^s, i) C(k, j - i), and p^(s+1) | x^j C(p^s, i)
--    because p^s | p^e C(p^s, i) for i = p^e t (p not dividing t) and e + 1 <= i <= j (choose_shift).
--  * Hence S_(k + p^s) = S_k mod p^(s+1) (row_shift), so the p terms k + b p^s (b < p) of a window add up to
--    p (A k + B) S_k + A p^s S_k p (p - 1)/2 = p (A k + B) S_k mod p^(s+1) (block_step; for p = 2 this uses A even,
--    true for every row with x even).
--  * Induction on e: every window of p^e consecutive terms has sum divisible by p^e (window_gen), and so has T(n)
--    whenever p^e | n (total_gen). For the two rows with D = 2 the number x is odd, so p is odd and p^t | 2n
--    gives p^t | n.
-- What is left, for each row: the same local claim at the primes p not dividing x (for D = 2 including the extra
-- factor 2 at p = 2). The rows are grouped by the arithmetic of x: H1 = rows x = -2, 12, -20 (CM by Q(i)),
-- H2 = rows x = -64, 4, 36, H3 = rows x = 1, -9 (D = 2), H4 = rows x = 196, -324, 1296, 5776.

namespace OMA.R_oeis_a202750_R1

open OMA.S_oeis_a202750 Finset

/-- `p^(s+1) | x^j C(p^s, m)` for `1 <= m <= j` when `p | x`. -/
lemma key (x : ℤ) (p s j m : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) (hm : 0 < m) (hmj : m ≤ j) :
    (p : ℤ) ^ (s + 1) ∣ x ^ j * (((p ^ s).choose m : ℕ) : ℤ) := by
  obtain ⟨e, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hps : 0 < p ^ s := pow_pos hp.pos s
  have h1 : p ^ s ∣ (p ^ s).choose (p ^ e * t) * (p ^ e * t) := by
    obtain ⟨i, hi⟩ : ∃ i, p ^ e * t = i + 1 := ⟨p ^ e * t - 1, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, p ^ s = N + 1 := ⟨p ^ s - 1, by omega⟩
    rw [hi, hN, ← Nat.add_one_mul_choose_eq]
    exact Dvd.intro _ rfl
  have hcop : Nat.Coprime (p ^ s) t :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp).2 ht)
  have h2 : p ^ s ∣ (p ^ s).choose (p ^ e * t) * p ^ e := by
    have e1 : (p ^ s).choose (p ^ e * t) * (p ^ e * t) = ((p ^ s).choose (p ^ e * t) * p ^ e) * t := by ring
    rw [e1] at h1
    exact hcop.dvd_of_dvd_mul_right h1
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have he : e + 1 ≤ j := by
    have h3 : p ^ e ≤ p ^ e * t := Nat.le_mul_of_pos_right _ ht0
    have h4 : e < p ^ e := Nat.lt_pow_self hp.one_lt
    omega
  have h3 : (p : ℤ) ^ (e + 1) ∣ x ^ j := (pow_dvd_pow _ he).trans (pow_dvd_pow_of_dvd hpx j)
  obtain ⟨y, hy⟩ := h3
  obtain ⟨z, hz⟩ := h2
  have hz' : (((p ^ s).choose (p ^ e * t) : ℕ) : ℤ) * (p : ℤ) ^ e = (p : ℤ) ^ s * z := by
    exact_mod_cast hz
  rw [hy]
  exact ⟨y * z, by linear_combination (p : ℤ) * y * hz'⟩

/-- Vandermonde: `p^(s+1) | x^j (C(k + p^s, j) - C(k, j))` when `p | x`. -/
lemma choose_shift (x : ℤ) (p s k j : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) :
    (p : ℤ) ^ (s + 1) ∣ x ^ j * ((((k + p ^ s).choose j : ℕ) : ℤ) - ((k.choose j : ℕ) : ℤ)) := by
  have hVn : (k + p ^ s).choose j =
      ∑ i ∈ range j, (p ^ s).choose (i + 1) * k.choose (j - (i + 1)) + k.choose j := by
    rw [add_comm k, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    simp
  have hV := congrArg (Nat.cast : ℕ → ℤ) hVn
  push_cast at hV
  rw [hV, add_sub_cancel_right, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [← mul_assoc]
  exact Dvd.dvd.mul_right (key x p s j (i + 1) hp hpx (Nat.succ_pos i) hi) _

lemma row_ext (x : ℤ) (k N : ℕ) (h : k ≤ N) :
    row x k = ∑ j ∈ range (N + 1), ((k.choose j : ℕ) : ℤ) ^ 4 * x ^ j := by
  unfold row
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- `S_(k + p^s) = S_k` modulo `p^(s+1)` when `p | x`. -/
lemma row_shift (x : ℤ) (p s k : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) :
    (p : ℤ) ^ (s + 1) ∣ row x (k + p ^ s) - row x k := by
  rw [row_ext x k (k + p ^ s) (Nat.le_add_right _ _)]
  unfold row
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨c, hc⟩ := choose_shift x p s k j hp hpx
    refine ⟨c * (((((k + p ^ s).choose j : ℕ) : ℤ)) ^ 3 +
      ((((k + p ^ s).choose j : ℕ) : ℤ)) ^ 2 * ((k.choose j : ℕ) : ℤ) +
      ((((k + p ^ s).choose j : ℕ) : ℤ)) * ((k.choose j : ℕ) : ℤ) ^ 2 +
      ((k.choose j : ℕ) : ℤ) ^ 3), ?_⟩
    linear_combination (((((k + p ^ s).choose j : ℕ) : ℤ)) ^ 3 +
      ((((k + p ^ s).choose j : ℕ) : ℤ)) ^ 2 * ((k.choose j : ℕ) : ℤ) +
      ((((k + p ^ s).choose j : ℕ) : ℤ)) * ((k.choose j : ℕ) : ℤ) ^ 2 +
      ((k.choose j : ℕ) : ℤ) ^ 3) * hc

lemma row_shift_mul (x : ℤ) (p s k : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) :
    ∀ b : ℕ, (p : ℤ) ^ (s + 1) ∣ row x (k + b * p ^ s) - row x k
  | 0 => by simp
  | b + 1 => by
    have h1 := row_shift_mul x p s k hp hpx b
    have h2 := row_shift x p s (k + b * p ^ s) hp hpx
    have e1 : k + (b + 1) * p ^ s = k + b * p ^ s + p ^ s := by ring
    rw [e1]
    have e2 : row x (k + b * p ^ s + p ^ s) - row x k =
        (row x (k + b * p ^ s + p ^ s) - row x (k + b * p ^ s)) + (row x (k + b * p ^ s) - row x k) := by
      ring
    rw [e2]
    exact dvd_add h2 h1

lemma sum_id_dvd (p A : ℕ) (hp : p.Prime) (hA : p ≠ 2 ∨ 2 ∣ A) : p ∣ A * ∑ b ∈ range p, b := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : 2 ∣ A := hA.resolve_left (by decide)
    simpa [Finset.sum_range_succ] using h2
  · apply Dvd.dvd.mul_left
    have h := Finset.sum_range_id_mul_two p
    have h1 : p ∣ (∑ b ∈ range p, b) * 2 := h ▸ dvd_mul_right p (p - 1)
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h3 | h3
    · exact h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3) hp2

lemma sum_sub_const (f : ℕ → ℤ) (c : ℤ) (m : ℕ) :
    (∑ b ∈ range m, f b) - (m : ℤ) * c = ∑ b ∈ range m, (f b - c) := by
  rw [Finset.sum_sub_distrib]
  simp

/-- The `p` terms `k + b p^s` (`b < p`) of a window: their sum is `p F(k)` modulo `p^(s+1)`. -/
lemma block_step (x : ℤ) (A B p s k : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) (hA : p ≠ 2 ∨ 2 ∣ A) :
    (p : ℤ) ^ (s + 1) ∣ (∑ b ∈ range p, ((A * (k + b * p ^ s) + B : ℕ) : ℤ) * row x (k + b * p ^ s)) -
      (p : ℤ) * (((A * k + B : ℕ) : ℤ) * row x k) := by
  rw [sum_sub_const]
  have hterm : ∀ b ∈ range p, ((A * (k + b * p ^ s) + B : ℕ) : ℤ) * row x (k + b * p ^ s) -
      ((A * k + B : ℕ) : ℤ) * row x k =
      ((A * (k + b * p ^ s) + B : ℕ) : ℤ) * (row x (k + b * p ^ s) - row x k) +
        (p : ℤ) ^ s * (row x k * ((A * b : ℕ) : ℤ)) := by
    intro b _
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  apply dvd_add
  · exact Finset.dvd_sum fun b _ => Dvd.dvd.mul_left (row_shift_mul x p s k hp hpx b) _
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (p : ℤ) ∣ ∑ b ∈ range p, ((A * b : ℕ) : ℤ) := by
      have h2 := sum_id_dvd p A hp hA
      rw [Finset.mul_sum] at h2
      exact_mod_cast h2
    rw [pow_succ]
    exact mul_dvd_mul_left _ (Dvd.dvd.mul_left h1 _)

lemma sum_blocks (f : ℕ → ℤ) (m : ℕ) :
    ∀ c : ℕ, ∑ k ∈ range (c * m), f k = ∑ b ∈ range c, ∑ r ∈ range m, f (b * m + r)
  | 0 => by simp
  | c + 1 => by
    rw [add_mul, one_mul, Finset.sum_range_add, sum_blocks f m c, Finset.sum_range_succ]

/-- Every window of `p^e` consecutive terms has sum divisible by `p^e`. -/
lemma window_gen (F : ℕ → ℤ) (p : ℕ)
    (hstep : ∀ s k : ℕ, (p : ℤ) ^ (s + 1) ∣ (∑ b ∈ range p, F (k + b * p ^ s)) - (p : ℤ) * F k) :
    ∀ e k0 : ℕ, (p : ℤ) ^ e ∣ ∑ k ∈ range (p ^ e), F (k0 + k)
  | 0, k0 => by simp
  | e + 1, k0 => by
    have hr : p ^ (e + 1) = p * p ^ e := pow_succ' p e
    rw [hr, sum_blocks _ (p ^ e) p, Finset.sum_comm]
    have hc : ∀ r b : ℕ, F (k0 + (b * p ^ e + r)) = F (k0 + r + b * p ^ e) := fun r b => by
      congr 1
      ring
    simp only [hc]
    have hkey : ∑ r ∈ range (p ^ e), ∑ b ∈ range p, F (k0 + r + b * p ^ e) =
        ∑ r ∈ range (p ^ e), ((∑ b ∈ range p, F (k0 + r + b * p ^ e)) - (p : ℤ) * F (k0 + r)) +
          (p : ℤ) * ∑ r ∈ range (p ^ e), F (k0 + r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      simp
    rw [hkey]
    apply dvd_add
    · exact Finset.dvd_sum fun r _ => hstep e (k0 + r)
    · rw [pow_succ']
      exact mul_dvd_mul_left _ (window_gen F p hstep e k0)

lemma total_gen (F : ℕ → ℤ) (p : ℕ)
    (hstep : ∀ s k : ℕ, (p : ℤ) ^ (s + 1) ∣ (∑ b ∈ range p, F (k + b * p ^ s)) - (p : ℤ) * F k)
    (n e : ℕ) (h : p ^ e ∣ n) : (p : ℤ) ^ e ∣ ∑ k ∈ range n, F k := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, sum_blocks F (p ^ e) c]
  exact Finset.dvd_sum fun b _ => window_gen F p hstep e (b * p ^ e)

/-- The local claim at a prime dividing `x`, for every `n`. -/
lemma local_of_dvd_x (x : ℤ) (A B p : ℕ) (hp : p.Prime) (hpx : (p : ℤ) ∣ x) (hA : p ≠ 2 ∨ 2 ∣ A)
    (n e : ℕ) (h : p ^ e ∣ n) :
    (p : ℤ) ^ e ∣ ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * row x k :=
  total_gen (fun k => ((A * k + B : ℕ) : ℤ) * row x k) p
    (fun s k => block_step x A B p s k hp hpx hA) n e h

/-- Assembly: `m | z` as soon as every prime power dividing `m` divides `z`. -/
lemma dvd_of_prime_pow (m : ℕ) (z : ℤ) (h : ∀ p t : ℕ, p.Prime → p ^ t ∣ m → (p : ℤ) ^ t ∣ z) :
    (m : ℤ) ∣ z := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p t hp hd
  have h1 := h p t hp hd
  have h2 : ((p ^ t : ℕ) : ℤ) ∣ z := by exact_mod_cast h1
  exact Int.natCast_dvd.1 h2

lemma mean_one (x : ℤ) (A B : ℕ) (hA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → p ≠ 2 ∨ 2 ∣ A)
    (H : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ x → 0 < n → p ^ r ∣ n →
      (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * row x k) :
    integerMean x A B 1 := by
  intro n hn
  have h1 := dvd_of_prime_pow n (∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * row x k)
    (fun p t hp hd => by
      by_cases hpx : (p : ℤ) ∣ x
      · exact local_of_dvd_x x A B p hp hpx (hA p hp hpx) n t hd
      · exact H p n t hp hpx hn hd)
  simpa using h1

lemma mean_two (x : ℤ) (A B : ℕ) (hx : ¬ (2 : ℤ) ∣ x)
    (H : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ x → 0 < n → p ^ r ∣ 2 * n →
      (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * row x k) :
    integerMean x A B 2 := by
  intro n hn
  have h1 := dvd_of_prime_pow (2 * n) (∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * row x k)
    (fun p t hp hd => by
      by_cases hpx : (p : ℤ) ∣ x
      · have hp2 : p ≠ 2 := by
          rintro rfl
          exact hx (by exact_mod_cast hpx)
        have hcop : Nat.Coprime (p ^ t) 2 :=
          Nat.Coprime.pow_left t ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
        exact local_of_dvd_x x A B p hp hpx (Or.inl hp2) n t (hcop.dvd_of_dvd_mul_left hd)
      · exact H p n t hp hpx hn hd)
  push_cast at h1
  exact h1

/-- Rows x = -2, 12, -20 at the primes not dividing x. -/
def H1 : Prop :=
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -2 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((6 * k + 4 : ℕ) : ℤ) * row (-2) k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 12 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((4 * k + 3 : ℕ) : ℤ) * row 12 k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -20 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((6 * k + 5 : ℕ) : ℤ) * row (-20) k)

/-- Rows x = -64, 4, 36 at the primes not dividing x. -/
def H2 : Prop :=
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -64 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row (-64) k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 4 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((24 * k + 17 : ℕ) : ℤ) * row 4 k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 36 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row 36 k)

/-- Rows x = 1, -9 (denominator 2n) at the primes not dividing x, including the extra factor 2 at p = 2. -/
def H3 : Prop :=
  (∀ p n r : ℕ, p.Prime → 0 < n → p ^ r ∣ 2 * n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℤ) * row 1 k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -9 → 0 < n → p ^ r ∣ 2 * n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((5 * k + 4 : ℕ) : ℤ) * row (-9) k)

/-- Rows x = 196, -324, 1296, 5776 at the primes not dividing x. -/
def H4 : Prop :=
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 196 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((120 * k + 109 : ℕ) : ℤ) * row 196 k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -324 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((34 * k + 31 : ℕ) : ℤ) * row (-324) k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1296 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((130 * k + 121 : ℕ) : ℤ) * row 1296 k) ∧
  (∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 5776 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((816 * k + 769 : ℕ) : ℤ) * row 5776 k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a202750.main := by
  rintro ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ ⟨h3a, h3b⟩ ⟨h4a, h4b, h4c, h4d⟩
  exact ⟨mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h1a,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h2a,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h2b,
    mean_two _ _ _ (by decide) (fun p n r hp _ => h3a p n r hp),
    mean_two _ _ _ (by decide) h3b,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h2c,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h4a,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h4b,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h4c,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h4d,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h1b,
    mean_one _ _ _ (fun _ _ _ => Or.inr (by decide)) h1c⟩

end OMA.R_oeis_a202750_R1
