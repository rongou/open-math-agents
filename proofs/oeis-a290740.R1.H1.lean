import OMAReductions.R_oeis_a290740_R1
import Mathlib

/-!
Write the odd and even Euler products as `P_N` and `E_N`.
Lagrange interpolation gives a finite partial-fraction expansion of
`E_N / (P_(N+1) P_N)`. Multiplying by `E_N^2 / P_N` and truncating gives
the two series in Andrews's identity after the sparse correction is removed.
The centered finite q-binomial theorem identifies `E_N / P_N` with the
triangular-number generating series in the same truncation.
-/

namespace OMA.A290740

open PowerSeries Finset
open scoped BigOperators

-- The finite q-binomial theorem and its product formula are from oeis-a355870.
section qbinom
variable {K : Type*} [CommRing K]

/-- Gaussian binomial coefficients, by the q-Pascal recurrence. -/
def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

/-- The q-binomial theorem. -/
lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

/-- The finite product `(q;q)_k`. -/
def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2
end qbinom

abbrev S := PowerSeries ℚ
noncomputable abbrev x : S := PowerSeries.X

def oddProd {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ j ∈ range n, (1 - q ^ (2*j+1))

abbrev evenProd {R : Type*} [CommRing R] (q : R) (n : ℕ) : R := P (q^2) n

lemma odd_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    oddProd q (n+1) = oddProd q n * (1-q^(2*n+1)) :=
  prod_range_succ _ _

lemma even_eq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    evenProd q n = ∏ j ∈ range n, (1 - q ^ (2*(j+1))) := by simp [P, pow_mul]

lemma cc_gap {k : ℕ} (hk : k ≠ 0) : constantCoeff (1-x^k) = 1 := by simp [hk]
lemma cc_gap_odd (k : ℕ) : constantCoeff (1-x^(2*k+1)) = 1 := cc_gap (by omega)
lemma cc_odd (k : ℕ) : constantCoeff (oddProd x k) = 1 := by simp [oddProd]
lemma cc_even (k : ℕ) : constantCoeff (evenProd x k) = 1 := by simp [even_eq]
lemma cc_P (k : ℕ) : constantCoeff (P x k) = 1 := by simp [P]

lemma mul_inv_cc {s : S} (h : constantCoeff s = 1) : s * s⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [h]; exact one_ne_zero)

lemma inv_mul_cc {s : S} (h : constantCoeff s = 1) : s⁻¹ * s = 1 := by
  rw [mul_comm, mul_inv_cc h]

-- Truncation by powers of X, as in oeis-a264595.
noncomputable def π (n : ℕ) : S →+* S ⧸ Ideal.span {x^(n+1)} :=
  Ideal.Quotient.mk _

lemma coeff_of_trunc {n : ℕ} {a b : S} (h : π n a = π n b) :
    coeff n a = coeff n b := by
  rw [π, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have hh := h n (Nat.lt_succ_self _)
  simpa only [map_sub, sub_eq_zero] using hh

lemma trunc_pow_zero {n e : ℕ} (h : n < e) : π n (x^e) = 0 := by
  rw [π, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ (by omega)

lemma trunc_gap {n e : ℕ} (h : n < e) : π n (1-x^e) = 1 := by
  rw [map_sub, map_one, trunc_pow_zero h, sub_zero]

lemma trunc_prod_stable (n : ℕ) (d : ℕ → ℕ) {a b : ℕ} (h : a ≤ b)
    (hd : ∀ j, a ≤ j → n < d j) :
    π n (∏ j ∈ range b, (1-x^(d j))) = π n (∏ j ∈ range a, (1-x^(d j))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prod_range_add, map_mul, map_prod (π n)]
  have he : ∏ j ∈ range k, π n (1-x^(d (a+j))) = 1 :=
    prod_eq_one fun j _ => trunc_gap (hd _ (by omega))
  rw [map_prod, he, mul_one]

lemma trunc_odd {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) :
    π n (oddProd x a) = π n (oddProd x b) := by
  unfold oddProd
  rw [trunc_prod_stable n _ ha (fun _ _ => by omega),
    trunc_prod_stable n _ hb (fun _ _ => by omega)]

lemma trunc_even {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) :
    π n (evenProd x a) = π n (evenProd x b) := by
  rw [even_eq, even_eq, trunc_prod_stable n _ ha (fun _ _ => by omega),
    trunc_prod_stable n _ hb (fun _ _ => by omega)]

lemma trunc_P {n a b : ℕ} (ha : n ≤ a) (hb : n ≤ b) : π n (P x a) = π n (P x b) := by
  unfold P
  rw [trunc_prod_stable n _ ha (fun _ _ => by omega),
    trunc_prod_stable n _ hb (fun _ _ => by omega)]

lemma trunc_inv {n : ℕ} {a b : S} (ha : constantCoeff a = 1)
    (hb : constantCoeff b = 1) (h : π n a = π n b) : π n a⁻¹ = π n b⁻¹ := by
  have h₁ := congrArg (π n) (inv_mul_cc ha)
  have h₂ := congrArg (π n) (mul_inv_cc hb)
  simp only [map_mul, map_one, h] at h₁ h₂
  calc
    π n a⁻¹ = π n a⁻¹ * (π n b * π n b⁻¹) := by rw [h₂, mul_one]
    _ = π n b⁻¹ := by rw [← mul_assoc, h₁, one_mul]

lemma truncate_sum (n a b : ℕ) (f : ℕ → S) (h : a ≤ b)
    (hf : ∀ j, a ≤ j → π n (f j) = 0) :
    π n (∑ j ∈ range b, f j) = π n (∑ j ∈ range a, f j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, map_add, map_sum (π n)]
  simp [hf]

def tri (j : ℕ) : ℕ := j*(j+1)/2

lemma le_tri (j : ℕ) : j ≤ tri j := by
  unfold tri
  have ht := tri_two j
  nlinarith [Nat.le_mul_self j]

noncomputable def psi (N : ℕ) : S := ∑ j ∈ range N, x^(tri j)

lemma triple_coeff (n : ℕ) :
    coeff n (psi (n+1)^3) =
      (((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter
           (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card : ℚ) := by
  classical
  rw [psi, show (3 : ℕ) = 1+(1+1) by decide, pow_add, pow_add, pow_one]
  simp only [sum_mul, mul_sum, ← pow_add, map_sum, coeff_X_pow]
  rw [card_filter]
  push_cast
  simp only [sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have he : n = tri k + (tri j + tri i) ↔ tri i + tri j + tri k = n := by omega
  exact if_congr he rfl rfl

open OMA.S_oeis_a290740

noncomputable def fine (a b L : ℕ) : S :=
  ∑ j ∈ range L, x^(b*j) * ∏ i ∈ range j, (1-x^(a+2*i))

lemma fine_shift_a (a b L : ℕ) :
    fine a b (L+1) = 1 + (1-x^a)*x^b*fine (a+2) b L := by
  unfold fine
  rw [sum_range_succ']
  simp only [prod_range_zero, Nat.mul_zero, pow_zero, mul_one, mul_sum]
  rw [add_comm (1 : S)]
  apply congrArg (· + (1 : S))
  apply sum_congr rfl
  intro j _
  rw [prod_range_succ']
  simp only [Nat.mul_zero, add_zero]
  have h (i : ℕ) : a+2*(i+1) = (a+2)+2*i := by omega
  simp_rw [h, Nat.mul_succ, pow_add]
  ring

lemma fine_shift_b (a b L : ℕ) :
    fine a b (L+1) = 1 + x^b*fine a b L - x^(a+b)*fine a (b+2) L := by
  unfold fine
  rw [sum_range_succ']
  simp only [prod_range_zero, Nat.mul_zero, pow_zero, mul_one]
  rw [add_sub_assoc, mul_sum, mul_sum, ← sum_sub_distrib, add_comm (1 : S)]
  apply congrArg (· + (1 : S))
  apply sum_congr rfl
  intro j _
  rw [prod_range_succ, Nat.mul_succ, add_mul]
  simp only [pow_add]
  ring

lemma trunc_fine_succ (n a b : ℕ) (hb : 0 < b) :
    π n (fine a b (n+1+1)) = π n (fine a b (n+1)) := by
  unfold fine
  rw [sum_range_succ, map_add, map_mul, trunc_pow_zero (by
    have := Nat.le_mul_of_pos_left (n+1) hb
    omega), zero_mul, add_zero]

lemma fine_diagonal (n a : ℕ) (ha : 0 < a) :
    π n (fine a a (n+1)) =
      π n (1+x^a) - π n (x^(3*a+2)) * π n (fine (a+2) (a+2) (n+1)) := by
  have h₁ := congrArg (π n) (fine_shift_b a a (n+1))
  have h₂ := congrArg (π n) (fine_shift_a a (a+2) (n+1))
  rw [trunc_fine_succ n a a ha] at h₁
  rw [trunc_fine_succ n a (a+2) (by omega)] at h₂
  rw [pow_add x a a] at h₁
  rw [show 3*a+2 = a+a+(a+2) by omega, pow_add x (a+a), pow_add x a a]
  simp only [map_add, map_sub, map_mul, map_one] at h₁ h₂ ⊢
  rw [h₂] at h₁
  have hu : IsUnit (1 - π n (x^a)) := by
    have := (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cc_gap ha.ne']; exact isUnit_one)
      : IsUnit (1-x^a)).map (π n)
    simpa only [map_sub, map_one] using this
  apply hu.mul_left_cancel
  linear_combination h₁

def falseExp (j : ℕ) : ℕ := 3*j^2+2*j

noncomputable def falseTerm (j : ℕ) : S :=
  x^(falseExp j) * (-1)^j * (1+x^(2*j+1))

lemma fine_false (n : ℕ) :
    π n (fine 1 1 (n+1)) = π n (∑ j ∈ range (n+1), falseTerm j) := by
  let G (j : ℕ) := π n (x^(falseExp j) * (-1)^j) *
    π n (fine (2*j+1) (2*j+1) (n+1))
  have hG (j : ℕ) : G j - G (j+1) = π n (falseTerm j) := by
    dsimp only [G, falseTerm]
    rw [fine_diagonal n (2*j+1) (by omega)]
    have he : falseExp (j+1) = falseExp j + (3*(2*j+1)+2) := by unfold falseExp; ring
    rw [he, pow_add x (falseExp j), pow_succ (-1) j,
      show 2*j+1+2 = 2*(j+1)+1 by omega]
    simp only [map_mul, map_add, map_one, map_neg]
    ring
  have ht (L : ℕ) : G 0 - G L = ∑ j ∈ range L, π n (falseTerm j) := by
    induction L with
    | zero => simp
    | succ L ih => rw [sum_range_succ, ← ih, ← hG]; ring
  have hend : G (n+1) = 0 := by
    dsimp only [G]
    rw [map_mul, trunc_pow_zero (by unfold falseExp; omega), zero_mul, zero_mul]
  have hh := ht (n+1)
  rw [← map_sum, hend, sub_zero] at hh
  simpa [G, falseExp] using hh

noncomputable def a2Term (j : ℕ) : S := x^j * oddProd x j * (1-x^(2*j+1))⁻¹
noncomputable def tailTerm (j : ℕ) : S := x^(3*j+1) * oddProd x j * (1-x^(2*j+1))⁻¹

lemma a2Term_sub (j : ℕ) :
    a2Term j - x^j * oddProd x j = tailTerm j := by
  unfold a2Term tailTerm
  have h := mul_inv_cc (cc_gap (k := 2*j+1) (by omega))
  have hh : (1-x^(2*j+1))⁻¹ - 1 = x^(2*j+1) * (1-x^(2*j+1))⁻¹ := by
    rw [sub_mul, one_mul] at h
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using sub_eq_iff_eq_add.mp h
  calc
    _ = (x^j * oddProd x j) * ((1-x^(2*j+1))⁻¹ - 1) := by rw [mul_sub, mul_one]
    _ = _ := by
      rw [hh, show x^(3*j+1) = x^j * x^(2*j+1) by rw [← pow_add]; congr 1; omega]
      ring

lemma t2_expand (j : ℕ) :
    t2 j = x * PowerSeries.expand 2 (by decide) (a2Term j) := by
  let f : S →ₐ[ℚ] S := PowerSeries.expand 2 (by decide)
  have he (k : ℕ) : f (x^k) = x^(2*k) := by
    simp [f, map_pow, PowerSeries.expand_X, pow_mul]
  have hi : f ((1-x^(2*j+1))⁻¹) = (1-x^(4*j+2))⁻¹ := by
    have h := congrArg f (inv_mul_cc (cc_gap (k := 2*j+1) (by omega)))
    simp only [map_mul, map_sub, map_one, he, show 2*(2*j+1)=4*j+2 by ring] at h
    exact (eq_inv_iff_mul_eq_one (by rw [cc_gap (by omega)]; exact one_ne_zero)).mpr h
  change _ = x * f (a2Term j)
  simp only [t2, a2Term, oddProd, map_mul, map_prod, map_sub, map_one, he, hi,
    show ∀ k : ℕ, 2*(2*k+1)=4*k+2 from fun k => by ring]
  rw [show 2*j+1=1+2*j by omega, pow_add, pow_one]
  ring

lemma coeff_a2 (n : ℕ) : A290737 n = coeff n (∑ j ∈ range (n+1), a2Term j) := by
  unfold A290737
  simp_rw [t2_expand]
  rw [← mul_sum, ← map_sum, ← pow_one x, coeff_X_pow_mul', if_pos (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [coeff_expand_mul]
  apply coeff_of_trunc
  apply truncate_sum _ _ _ _ (by omega)
  intro j hj
  unfold a2Term
  simp only [map_mul, trunc_pow_zero (show n < j by omega), zero_mul]

lemma coeff_false (n : ℕ) :
    A290739 n = -coeff n (∑ j ∈ range (n+1), falseTerm j) := by
  unfold A290739
  rw [map_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have hcast : ((-1 : S)^j) = C ((-1 : ℚ)^j) := by
    simp only [map_pow, map_neg, map_one]
  have hp : x^(falseExp j)*C ((-1 : ℚ)^j)*x^(2*j+1) =
      x^(falseExp j+(2*j+1))*C ((-1 : ℚ)^j) := by rw [pow_add]; ring
  rw [falseTerm, mul_add, mul_one, hcast, hp, map_add, coeff_mul_C, coeff_mul_C,
    coeff_X_pow, coeff_X_pow]
  have he : falseExp j + (2*j+1) = 3*j^2+4*j+1 := by unfold falseExp; ring
  rw [he]
  unfold falseExp
  by_cases h₁ : n = 3*j^2+2*j
  · have h₂ : n ≠ 3*j^2+4*j+1 := by omega
    rw [if_pos (Or.inl h₁), if_pos h₁, if_neg h₂]
    simp [pow_succ]
  · by_cases h₂ : n = 3*j^2+4*j+1
    · rw [if_pos (Or.inr h₂), if_neg h₁, if_pos h₂]
      simp [pow_succ]
    · rw [if_neg (not_or.mpr ⟨h₁,h₂⟩), if_neg h₁, if_neg h₂]
      simp

lemma a2_false (n : ℕ) :
    A290737 n + A290739 n = coeff n (∑ j ∈ range (n+1), tailTerm j) := by
  rw [coeff_a2, coeff_false, ← sub_eq_add_neg]
  have hf := coeff_of_trunc (fine_false n)
  rw [← hf, ← map_sub, fine, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  convert a2Term_sub j using 2
  simp [oddProd, add_comm]


section PartialFractions

variable {K : Type*} [Field K]

def gapProd (q : K) (g n : ℕ) : K :=
  ∏ j ∈ range n, (1-q^(g+2*j))

lemma gap_odd (q : K) (n : ℕ) : gapProd q 1 n = oddProd q n := by
  simp [gapProd, oddProd, add_comm]

lemma gap_even (q : K) (n : ℕ) : gapProd q 2 n = evenProd q n := by
  simp_rw [gapProd, even_eq, show ∀ j : ℕ, 2+2*j=2*(j+1) by intro j; ring]

lemma gap_odd_tail (q : K) (l N : ℕ) :
    oddProd q (l+N) = oddProd q l * gapProd q (2*l+1) N := by
  unfold oddProd gapProd
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro j _
  congr 2
  omega

lemma pow_product_sub_left (q : K) (A c g m : ℕ)
    (h : ∀ j < m, A = 2*j+c+(g+2*(m-1-j))) :
    (∏ j ∈ range m, (q^A-q^(2*j+c))) =
      (-1)^m * q^(m*(m-1)+c*m) * gapProd q g m := by
  have hh (j : ℕ) (hj : j ∈ range m) :
      q^A-q^(2*j+c) = (-1)*q^(2*j+c)*(1-q^(g+2*(m-1-j))) := by
    rw [h j (mem_range.mp hj), pow_add]
    ring
  rw [prod_congr rfl hh, prod_mul_distrib, prod_mul_distrib, prod_const,
    card_range, prod_pow_eq_pow_sum, prod_range_reflect (fun j => 1-q^(g+2*j))]
  have hs : ∑ j ∈ range m, (2*j+c) = m*(m-1)+c*m := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_comm 2,
      sum_range_id_mul_two]
    simp [mul_comm]
  rw [hs, gapProd]

lemma pow_product_sub_right (q : K) (A g m : ℕ) :
    (∏ j ∈ range m, (q^A-q^(A+(g+2*j)))) = q^(A*m)*gapProd q g m := by
  have hh (j : ℕ) : q^A-q^(A+(g+2*j)) = q^A*(1-q^(g+2*j)) := by
    rw [pow_add, mul_sub, mul_one]
  simp_rw [hh, gapProd]
  rw [prod_mul_distrib, prod_const, card_range, ← pow_mul]

lemma gap_nonzero (q : K) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) {k : ℕ} (hk : k ≠ 0) :
    1-q^k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq k hk))

lemma powers_distinct (q : K) (hq0 : q ≠ 0) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) :
    Function.Injective (fun i : ℕ => q^i) := by
  intro i j h
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  change q^i = q^(i+k) at h
  rw [pow_add, ← mul_one (q^i)] at h
  have h' : (1 : K) = q^k := by
    apply mul_left_cancel₀ (pow_ne_zero i hq0)
    simpa only [mul_one] using h
  by_contra hn
  exact hq _ (by omega) h'.symm

lemma odd_nonzero (q : K) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (n : ℕ) :
    oddProd q n ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun _ _ => gap_nonzero q hq (by omega)

lemma prod_erase_range_split (M i : ℕ) (hi : i ≤ M) (f : ℕ → K) :
    (∏ j ∈ (range (M+1)).erase i, f j) =
      (∏ j ∈ range i, f j) * ∏ j ∈ range (M-i), f (i+1+j) := by
  have hh : (range (M+1)).erase i = range i ∪ Ico (i+1) (M+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  rw [hh, prod_union, prod_Ico_eq_prod_range, show M+1-(i+1)=M-i by omega]
  exact disjoint_left.mpr fun j hj hj' => by
    have := mem_range.mp hj
    have := (mem_Ico.mp hj').1
    omega

lemma node_den (q : K) (N i : ℕ) (hi : i ≤ 2*N) :
    (∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) =
      (-1)^i * q^(i*(i-1)+2*i*(2*N-i)) * (evenProd q i * evenProd q (2*N-i)) := by
  have hl := pow_product_sub_left q (2*i) 0 2 i (fun j hj => by omega)
  simp only [add_zero, zero_mul] at hl
  rw [prod_erase_range_split _ _ hi, hl, gap_even]
  have hr (j : ℕ) : 2*(i+1+j) = 2*i+(2+2*j) := by omega
  simp_rw [hr, pow_product_sub_right, gap_even, pow_add]
  ring

lemma node_num_low (q : K) (N i : ℕ) (hi : i ≤ N) :
    (∏ j ∈ range N, (q^(2*i)-q^(2*j+1))) =
      (-1)^i * q^(i^2+2*i*(N-i)) * (oddProd q i * oddProd q (N-i)) := by
  conv_lhs => rw [show N = i+(N-i) by omega, prod_range_add]
  rw [pow_product_sub_left q (2*i) 1 1 i (fun j hj => by omega), gap_odd]
  have hr (j : ℕ) : 2*(i+j)+1 = 2*i+(1+2*j) := by omega
  simp_rw [hr, pow_product_sub_right, gap_odd, one_mul]
  have he : i*(i-1)+i = i^2 := by cases i <;> (simp <;> ring)
  rw [he, pow_add]
  ring

lemma node_num_high (q : K) (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N l : ℕ) :
    (∏ j ∈ range N, (q^(2*(N+l))-q^(2*j+1))) =
      (-1)^N * q^(N^2) * (oddProd q (N+l) / oddProd q l) := by
  rw [pow_product_sub_left q (2*(N+l)) 1 (2*l+1) N (fun j hj => by omega), one_mul]
  have he : N*(N-1)+N = N^2 := by cases N <;> (simp <;> ring)
  rw [he, add_comm N l, gap_odd_tail]
  field_simp [odd_nonzero q hq l]

lemma eval_den (q : K) (N : ℕ) :
    (∏ j ∈ range (2*N+1), (q^(2*N+1)-q^(2*j))) =
      (-1)^(N+1) * q^(3*N^2+2*N) * (oddProd q (N+1) * oddProd q N) := by
  have hl := pow_product_sub_left q (2*N+1) 0 1 (N+1) (fun j hj => by omega)
  simp only [add_zero, zero_mul] at hl
  conv_lhs => rw [show 2*N+1 = (N+1)+N by omega, prod_range_add]
  rw [show (N+1)+N = 2*N+1 by omega, hl, gap_odd]
  -- The product above the evaluation point has positive differences.
  have hr (j : ℕ) : 2*(N+1+j) = 2*N+1+(1+2*j) := by omega
  simp_rw [hr, pow_product_sub_right, gap_odd]
  have he : 3*N^2+2*N = (N+1)*((N+1)-1)+(2*N+1)*N := by
    rw [Nat.add_sub_cancel]
    ring
  rw [he, pow_add]
  ring

lemma eval_num (q : K) (N : ℕ) :
    (∏ j ∈ range N, (q^(2*N+1)-q^(2*j+1))) =
      (-1)^N * q^(N^2) * evenProd q N := by
  rw [pow_product_sub_left q (2*N+1) 1 2 N (fun j hj => by omega), gap_even, one_mul]
  congr 2
  cases N <;> (simp <;> ring)

lemma partial_fraction {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → K)
    (hv : Set.InjOn v s) (y : K) (hy : ∀ i ∈ s, y ≠ v i)
    (p : Polynomial K) (hp : p.degree < s.card) :
    p.eval y / (∏ j ∈ s, (y-v j)) =
      ∑ i ∈ s, p.eval (v i) / ((∏ j ∈ s.erase i, (v i-v j))*(y-v i)) := by
  have h := Lagrange.eval_interpolate_not_at_node (fun i => p.eval (v i)) hy
  rw [← Lagrange.eq_interpolate hv hp, Lagrange.eval_nodal] at h
  have hne : (∏ j ∈ s, (y-v j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy j hj)
  apply (div_eq_iff hne).mpr
  rw [h, mul_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_inv]
  ring

end PartialFractions

section FiniteIdentity

def lowTerm {R : Type*} [CommRing R] [Inv R] (q : R) (N k : ℕ) : R :=
  q^(3*k+1) * oddProd q k * oddProd q (N-k) *
    ((1-q^(2*k+1))*evenProd q (N-k)*evenProd q (N+k))⁻¹

def highTerm {R : Type*} [CommRing R] [Inv R] (q : R) (N m : ℕ) : R :=
  (-1)^m * q^(m*(m+1)) * oddProd q (N+(m+1)) *
    (oddProd q (m+1)*(1-q^(2*m+1))*evenProd q (N-(m+1))*evenProd q (N+(m+1)))⁻¹

variable {K : Type*} [Field K]

lemma scaled_fraction (q : K) (hq0 : q ≠ 0) {a b c d : ℕ} (he : a+c = d+b)
    (sa sd so u v : K) (hd : sd ≠ 0) (hs : -sa = sd*so) :
    (-q^a) * ((sa*q^c*u)/(sd*q^d*v)) = so*q^b*(u/v) := by
  rw [← mul_div_assoc]
  have hnum : -q^a * (sa*q^c*u) = (sd*q^d)*(so*q^b*u) := by
    calc
      _ = (-sa)*q^(a+c)*u := by rw [pow_add]; ring
      _ = _ := by rw [he, hs, pow_add]; ring
  rw [hnum, mul_div_mul_left _ _ (mul_ne_zero hd (pow_ne_zero _ hq0)), mul_div_assoc]

lemma scaled_eval (q : K) (hq0 : q ≠ 0) (N : ℕ) (hN : 0 < N) :
    -q^(3*N+1) *
      ((q^(2*N+1))^(N-1)*(∏ j ∈ range N, (q^(2*N+1)-q^(2*j+1))) /
        (∏ j ∈ range (2*N+1), (q^(2*N+1)-q^(2*j)))) =
      evenProd q N * (oddProd q (N+1)*oddProd q N)⁻¹ := by
  rw [eval_num, eval_den]
  rw [show (q^(2*N+1))^(N-1)*((-1)^N*q^(N^2)*evenProd q N) =
      (-1)^N*q^((2*N+1)*(N-1)+N^2)*evenProd q N by rw [pow_add, pow_mul]; ring]
  rw [scaled_fraction q hq0 (b := 0) (by
    obtain ⟨k, hk⟩ : ∃ k, N=k+1 := ⟨N-1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring) _ _ 1 _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by rw [pow_succ]; ring)]
  simp [div_eq_mul_inv]

lemma scaled_node_low (q : K) (hq0 : q ≠ 0) (N i : ℕ) (hi : i ≤ N) :
    -q^(3*N+1) *
      ((q^(2*i))^(N-1)*(∏ j ∈ range N, (q^(2*i)-q^(2*j+1))) /
        ((∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) *
          (q^(2*N+1)-q^(2*i)))) =
      lowTerm q N (N-i) := by
  let k := N-i
  have hN : N=i+k := by dsimp [k]; omega
  have hni : N-k=i := by dsimp [k]; omega
  have h2ni : 2*N-i=N+k := by dsimp [k]; omega
  have hgap : q^(2*N+1)-q^(2*i) = -q^(2*i)*(1-q^(2*k+1)) := by
    rw [show 2*N+1 = 2*i+(2*k+1) by omega, pow_add]; ring
  rw [node_num_low q N i hi, node_den q N i (by omega), hgap]
  change _ = lowTerm q N k
  rw [show (q^(2*i))^(N-1) *
        ((-1)^i*q^(i^2+2*i*k)*(oddProd q i*oddProd q k)) =
      (-1)^i * q^(2*i*(N-1)+i^2+2*i*k)*(oddProd q k*oddProd q i) by
        rw [pow_add q (2*i*(N-1)+i^2), pow_add q (2*i*(N-1)), pow_mul q (2*i)]
        ring]
  rw [show ((-1)^i*q^(i*(i-1)+2*i*(2*N-i)) *
        (evenProd q i*evenProd q (2*N-i)))*(-q^(2*i)*(1-q^(2*k+1))) =
      (-((-1)^i))*q^(i*(i-1)+2*i*(2*N-i)+2*i) *
        ((1-q^(2*k+1))*evenProd q i*evenProd q (N+k)) by
        rw [h2ni, pow_add q (i*(i-1)+2*i*(N+k))]
        ring]
  have he : 3*N+1+(2*i*(N-1)+i^2+2*i*k) =
      (i*(i-1)+2*i*(2*N-i)+2*i)+(3*k+1) := by
    rw [h2ni]
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · simp_all
    · have hNp : 1 ≤ N := by omega
      have hip' : 1 ≤ i := hip
      zify [hNp, hip'] at hN ⊢
      linear_combination 3 * hN
  rw [scaled_fraction q hq0 he _ _ 1 _ _ (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (by rw [mul_one])]
  unfold lowTerm
  rw [hni, div_eq_mul_inv]
  ring

lemma scaled_node_high (q : K) (hq0 : q ≠ 0)
    (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N m : ℕ) (hm : m < N) :
    -q^(3*N+1) *
      ((q^(2*(N+(m+1))))^(N-1)*(∏ j ∈ range N, (q^(2*(N+(m+1)))-q^(2*j+1))) /
        ((∏ j ∈ (range (2*N+1)).erase (N+(m+1)), (q^(2*(N+(m+1)))-q^(2*j))) *
          (q^(2*N+1)-q^(2*(N+(m+1)))))) =
      highTerm q N m := by
  let l := m+1
  let i := N+l
  have hi : i ≤ 2*N := by dsimp [i,l]; omega
  have hni : 2*N-i=N-l := by dsimp [i]; omega
  have hgap : q^(2*N+1)-q^(2*i) = q^(2*N+1)*(1-q^(2*m+1)) := by
    have hh : 2*i = (2*N+1)+(2*m+1) := by dsimp [i,l]; omega
    rw [hh, pow_add q (2*N+1), mul_sub, mul_one]
  change -q^(3*N+1) * ((q^(2*i))^(N-1)*(∏ j ∈ range N, (q^(2*(N+l))-q^(2*j+1))) /
    ((∏ j ∈ (range (2*N+1)).erase i, (q^(2*i)-q^(2*j))) *
      (q^(2*N+1)-q^(2*i)))) = _
  rw [node_num_high q hq N l, node_den q N i hi, hgap]
  change -q^(3*N+1) * (((q^(2*i))^(N-1)*
    ((-1)^N*q^(N^2)*(oddProd q i / oddProd q l))) / _) = _
  rw [show (q^(2*i))^(N-1)*((-1)^N*q^(N^2)*(oddProd q i/oddProd q l)) =
      (-1)^N*q^(2*i*(N-1)+N^2)*(oddProd q i/oddProd q l) by
    rw [pow_add q (2*i*(N-1)), pow_mul q (2*i)]
    ring]
  rw [show ((-1)^i*q^(i*(i-1)+2*i*(2*N-i)) *
        (evenProd q i*evenProd q (2*N-i)))*(q^(2*N+1)*(1-q^(2*m+1))) =
      (-1)^i*q^(i*(i-1)+2*i*(2*N-i)+(2*N+1)) *
        ((1-q^(2*m+1))*evenProd q (N-l)*evenProd q i) by
      rw [hni, pow_add q (i*(i-1)+2*i*(N-l))]
      ring]
  have he : 3*N+1+(2*i*(N-1)+N^2) =
      (i*(i-1)+2*i*(2*N-i)+(2*N+1))+m*(m+1) := by
    rw [hni]
    have hN₁ : 1 ≤ N := by omega
    have hi₁ : 1 ≤ i := by dsimp [i]; omega
    have hl : l ≤ N := by dsimp [l]; omega
    have hh : i=N+(m+1) := rfl
    have hl' : l=m+1 := rfl
    zify [hN₁, hi₁, hl] at hh hl' ⊢
    rw [hh, hl']
    ring
  have hs : -((-1 : K)^N) = (-1)^i*(-1)^m := by
    change -((-1 : K)^N) = (-1)^(N+(m+1))*(-1)^m
    rw [← pow_add, show N+(m+1)+m=N+1+2*m by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one, pow_succ]
    ring
  rw [scaled_fraction q hq0 he _ _ _ _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs]
  unfold highTerm
  dsimp only [i,l]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Partial fractions of the polynomial with odd-power roots and the factor
`Y^(N-1)`, divided by the polynomial with even-power roots. -/
lemma finite_identity (q : K) (hq0 : q ≠ 0)
    (hq : ∀ k : ℕ, k ≠ 0 → q^k ≠ 1) (N : ℕ) (hN : 0 < N) :
    evenProd q N * (oddProd q (N+1)*oddProd q N)⁻¹ =
      (∑ k ∈ range (N+1), lowTerm q N k) + ∑ m ∈ range N, highTerm q N m := by
  let v (i : ℕ) : K := q^(2*i)
  let y : K := q^(2*N+1)
  let p : Polynomial K :=
    Polynomial.X^(N-1) * ∏ j ∈ range N, (Polynomial.X-Polynomial.C (q^(2*j+1)))
  have hpow := powers_distinct q hq0 hq
  have hv : Set.InjOn v (range (2*N+1)) := by
    intro i _ j _ he
    have hh := hpow he
    omega
  have hy : ∀ i ∈ range (2*N+1), y ≠ v i := by
    intro i _ he
    have hh := hpow he
    omega
  have hp : p.degree < (range (2*N+1)).card := by
    have hdeg := Polynomial.degree_mul_le (Polynomial.X^(N-1))
      (∏ j ∈ range N, (Polynomial.X-Polynomial.C (q^(2*j+1))))
    simp only [Polynomial.degree_X_pow, Polynomial.degree_prod, Polynomial.degree_X_sub_C,
      sum_const, card_range, nsmul_one] at hdeg
    apply lt_of_le_of_lt hdeg
    rw [← Nat.cast_add, card_range]
    exact WithBot.coe_lt_coe.mpr (show N-1+N < 2*N+1 by omega)
  have he := congrArg (fun z => -q^(3*N+1)*z) (partial_fraction _ v hv y hy p hp)
  simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, v, y, mul_sum] at he
  rw [scaled_eval q hq0 N hN] at he
  rw [he]
  -- Indices at or below N are reflected, and those above N are shifted.
  conv_lhs => rw [show 2*N+1 = N+1+N by omega, sum_range_add]
  rw [show N+1+N = 2*N+1 by omega]
  congr 1
  · rw [← sum_range_reflect (lowTerm q N) (N+1)]
    apply sum_congr rfl
    intro i hi
    simpa using scaled_node_low q hq0 N i (Nat.le_of_lt_succ (mem_range.mp hi))
  · apply sum_congr rfl
    intro m hm
    simpa only [add_assoc, add_comm 1 m] using scaled_node_high q hq0 hq N m (mem_range.mp hm)

end FiniteIdentity

lemma inv_mul_parts {a b : S} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  symm
  apply (eq_inv_iff_mul_eq_one (by rw [map_mul, ha, hb, mul_one]; exact one_ne_zero)).mpr
  rw [mul_mul_mul_comm, inv_mul_cc ha, inv_mul_cc hb, one_mul]

abbrev Frac := FractionRing S
noncomputable abbrev ι : S →+* Frac := algebraMap S Frac

lemma inc_inj : Function.Injective ι := IsFractionRing.injective _ _
lemma inc_x_ne : ι x ≠ 0 :=
  fun h => X_ne_zero (inc_inj (h.trans (map_zero ι).symm))

lemma inc_pow_ne_one (k : ℕ) (hk : k ≠ 0) : (ι x)^k ≠ 1 := by
  intro h
  have he : x^k = 1 := inc_inj (by simpa only [map_pow, map_one] using h)
  simpa [hk] using congrArg constantCoeff he

lemma inc_inv {a : S} (ha : constantCoeff a = 1) : ι a⁻¹ = (ι a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cc ha, map_one]

lemma inc_odd (n : ℕ) : ι (oddProd x n) = oddProd (ι x) n := by simp [oddProd]
lemma inc_even (n : ℕ) : ι (evenProd x n) = evenProd (ι x) n := by simp [P]

lemma finite_identity_series (N : ℕ) (hN : 0 < N) :
    evenProd x N * (oddProd x (N+1)*oddProd x N)⁻¹ =
      (∑ k ∈ range (N+1), lowTerm x N k) + ∑ m ∈ range N, highTerm x N m := by
  apply inc_inj
  simp (disch := simp [cc_odd, cc_even, cc_gap_odd]) only
    [map_add, map_sum, lowTerm, highTerm, inc_inv, map_mul, map_pow, map_neg,
      map_one, map_sub, inc_odd, inc_even]
  exact finite_identity (ι x) inc_x_ne inc_pow_ne_one N hN

noncomputable def normalizer (N : ℕ) : S := evenProd x N ^ 2 * (oddProd x N)⁻¹
noncomputable def ratio (N : ℕ) : S := evenProd x N * (oddProd x N)⁻¹

lemma low_factor (N k : ℕ) :
    lowTerm x N k = tailTerm k *
      (oddProd x (N-k) * (evenProd x (N-k)*evenProd x (N+k))⁻¹) := by
  unfold lowTerm tailTerm
  have hg := cc_gap (k := 2*k+1) (by omega)
  rw [inv_mul_parts (by rw [map_mul, hg, cc_even, one_mul]) (cc_even _),
    inv_mul_parts hg (cc_even _), inv_mul_parts (cc_even _) (cc_even _)]
  ring

lemma high_factor (N m : ℕ) :
    highTerm x N m = t1 m *
      (oddProd x (N+(m+1)) * (evenProd x (N-(m+1))*evenProd x (N+(m+1)))⁻¹) := by
  unfold highTerm t1
  change _ = (-1)^m*x^(m*(m+1))*(oddProd x (m+1)*(1-x^(2*m+1)))⁻¹ * _
  have hg := cc_gap (k := 2*m+1) (by omega)
  have hc : constantCoeff (oddProd x (m+1)*(1-x^(2*m+1))) = 1 := by
    rw [map_mul, cc_odd, hg, mul_one]
  rw [inv_mul_parts (by rw [map_mul, hc, cc_even, one_mul]) (cc_even _),
    inv_mul_parts hc (cc_even _), inv_mul_parts (cc_even _) (cc_even _)]
  ring

lemma stable_normalizer (n N a b c : ℕ) (hN : n ≤ N)
    (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) :
    π n (normalizer N * (oddProd x a * (evenProd x b * evenProd x c)⁻¹)) = 1 := by
  have hinv := trunc_inv (n := n) (a := evenProd x b * evenProd x c)
    (b := evenProd x N * evenProd x N) (by simp [cc_even]) (by simp [cc_even]) (by
      simp only [map_mul, trunc_even hb hN, trunc_even hc hN])
  rw [map_mul, map_mul, trunc_odd ha hN, hinv, ← map_mul, ← map_mul]
  have h : normalizer N * (oddProd x N * (evenProd x N*evenProd x N)⁻¹) = 1 := by
    unfold normalizer
    rw [show (evenProd x N ^ 2 * (oddProd x N)⁻¹) *
        (oddProd x N * (evenProd x N*evenProd x N)⁻¹) =
        ((oddProd x N)⁻¹ * oddProd x N) *
          ((evenProd x N * evenProd x N)*(evenProd x N*evenProd x N)⁻¹) by ring,
      inv_mul_cc (cc_odd _), mul_inv_cc (by simp [cc_even]), one_mul]
  rw [h, map_one]

lemma normalized_eval (n N : ℕ) (hN : n ≤ N) :
    π n (normalizer N * (evenProd x N * (oddProd x (N+1)*oddProd x N)⁻¹)) =
      π n (ratio N ^ 3) := by
  rw [inv_mul_parts (cc_odd _) (cc_odd _)]
  simp only [normalizer, ratio, map_mul, map_pow,
    trunc_inv (cc_odd (N+1)) (cc_odd N) (trunc_odd (by omega : n ≤ N+1) hN)]
  ring

lemma trunc_tail_zero {n k : ℕ} (h : n < k) : π n (tailTerm k) = 0 := by
  rw [tailTerm, map_mul, map_mul, trunc_pow_zero (by omega), zero_mul, zero_mul]

lemma trunc_t1_zero {n m : ℕ} (h : n < m) : π n (t1 m) = 0 := by
  have hm : n < m*(m+1) := lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (by omega))
  rw [t1, map_mul, map_mul, trunc_pow_zero hm, mul_zero, zero_mul]

/-- In degrees up to `n`, the products attached to both kinds of residues
cancel against the normalizing factor. -/
lemma normalized_finite (n : ℕ) :
    π n (ratio (2*n+2) ^ 3) =
      π n ((∑ k ∈ range (n+1), tailTerm k) + ∑ m ∈ range (n+1), t1 m) := by
  let N := 2*n+2
  change π n (ratio N ^ 3) = _
  have hN : 0 < N := by dsimp [N]; omega
  have hn : n ≤ N := by dsimp [N]; omega
  rw [← normalized_eval n N hn, finite_identity_series N hN, mul_add, mul_sum, mul_sum,
    map_add, map_add]
  congr 1
  · rw [truncate_sum n (n+1) (N+1) _ (by omega)]
    · simp only [map_sum]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [low_factor, mul_left_comm, map_mul, stable_normalizer n N _ _ _ hn
        (by dsimp [N]; omega) (by dsimp [N]; omega) (by omega), mul_one]
    · intro k hk
      rw [low_factor, map_mul, map_mul, trunc_tail_zero (by omega : n < k), zero_mul, mul_zero]
  · rw [truncate_sum n (n+1) N _ (by dsimp [N]; omega)]
    · simp only [map_sum]
      apply sum_congr rfl
      intro m hm
      have hm' := mem_range.mp hm
      rw [high_factor, mul_left_comm, map_mul, stable_normalizer n N _ _ _ hn
        (by omega) (by dsimp [N]; omega) (by omega), mul_one]
    · intro m hm
      rw [high_factor, map_mul, map_mul, trunc_t1_zero (by omega : n < m), zero_mul, mul_zero]


noncomputable def plusFac (N : ℕ) : S := ∏ j ∈ range N, (1+x^(j+1))

lemma prod_X_pow_succ (N : ℕ) : (∏ j ∈ range N, x^(j+1)) = x^(tri N) := by
  induction N with
  | zero => simp [tri]
  | succ N ih =>
    rw [prod_range_succ, ih, ← pow_add]
    exact congrArg (x^·) (tri_succ N).symm

lemma gauss_product_factor (N : ℕ) :
    (∏ j ∈ range (2*N+1), (x^(N+1)+x^(j+1))) =
      x^(tri N+(N+1)^2) * (2 * plusFac N ^ 2) := by
  let f (j : ℕ) : S := x^(N+1)+x^(j+1)
  have hlo : (∏ j ∈ range N, f j) = x^(tri N)*plusFac N := by
    have hh (j : ℕ) (hj : j ∈ range N) : f j = x^(j+1)*(1+x^(N-j)) := by
      have hh' : N+1 = (j+1)+(N-j) := by have := mem_range.mp hj; omega
      change x^(N+1)+x^(j+1)=_
      rw [hh', pow_add]
      ring
    rw [prod_congr rfl hh, prod_mul_distrib, prod_X_pow_succ, plusFac]
    congr 1
    rw [← prod_range_reflect (fun j => 1+x^(j+1)) N]
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 2
    omega
  have hhi : (∏ j ∈ range N, f (N+1+j)) = x^((N+1)*N)*plusFac N := by
    have hh (j : ℕ) : f (N+1+j) = x^(N+1)*(1+x^(j+1)) := by
      change x^(N+1)+x^(N+1+j+1)=_
      rw [show N+1+j+1=(N+1)+(j+1) by omega, pow_add x (N+1) (j+1)]
      ring
    simp_rw [hh, prod_mul_distrib, prod_const, card_range, ← pow_mul, plusFac]
  change (∏ j ∈ range (2*N+1), f j) = _
  rw [show 2*N+1=N+1+N by omega, prod_range_add, prod_range_succ, hlo, hhi]
  have hm : f N = x^(N+1)*2 := by dsimp [f]; ring
  rw [hm, show (N+1)^2=(N+1)+(N+1)*N by ring, pow_add x (tri N),
    pow_add x (N+1)]
  ring

lemma centered_exponents (N j : ℕ) (hj : j ≤ N) :
    tri (N-j)+(N+1)*(N+1+j) = tri N+(N+1)^2+tri j ∧
    tri (N+1+j)+(N+1)*(N-j) = tri N+(N+1)^2+tri j := by
  have ht (k : ℕ) : 2*tri k = k*(k+1) := tri_two k
  constructor <;> apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) <;>
    simp only [mul_add, ht] <;> zify [hj] <;> ring

lemma sum_center {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ i ∈ range (2*N+2), f i) =
      ∑ j ∈ range (N+1), (f (N-j)+f (N+1+j)) := by
  rw [show 2*N+2=(N+1)+(N+1) by omega, sum_range_add, sum_add_distrib,
    ← sum_range_reflect f (N+1), Nat.add_sub_cancel]

/-- The centered finite q-binomial theorem paired about the two central terms. -/
lemma gauss_finite (N : ℕ) :
    2 * plusFac N ^ 2 =
      ∑ j ∈ range (N+1), (x^(tri j) *
        (gb x (2*N+1) (N+1+j) + gb x (2*N+1) (N-j))) := by
  have h := qbinom x (2*N+1) (x^(N+1)) (-1)
  simp only [neg_one_mul, sub_neg_eq_add] at h
  rw [gauss_product_factor, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  let f (i : ℕ) : S :=
    x^(tri (2*N+1-i)+(N+1)*i) * gb x (2*N+1) (2*N+1-i)
  have heq : x^(tri N+(N+1)^2) * (2 * plusFac N ^ 2) =
      ∑ i ∈ range (2*N+2), f i := by
    rw [h]
    apply sum_congr rfl
    intro i _
    change (-1 : S)^(2*N+1-i)*x^(tri (2*N+1-i))*gb x (2*N+1) (2*N+1-i)*
      (x^(N+1))^i*(-1)^(2*N+1-i) = _
    have hs (r : ℕ) : (-1 : S)^r*(-1)^r = 1 := by rw [← mul_pow]; simp
    dsimp only [f]
    rw [show (-1 : S)^(2*N+1-i)*x^(tri (2*N+1-i))*gb x (2*N+1) (2*N+1-i)*
        (x^(N+1))^i*(-1)^(2*N+1-i) =
        ((-1 : S)^(2*N+1-i)*(-1)^(2*N+1-i))*
          (x^(tri (2*N+1-i))*(x^(N+1))^i*gb x (2*N+1) (2*N+1-i)) by ring,
      hs, one_mul, ← pow_mul x (N+1) i, ← pow_add x (tri (2*N+1-i)) ((N+1)*i)]
  apply mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
  rw [heq, sum_center, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh₁ : 2*N+1-(N-j)=N+1+j := by omega
  have hh₂ : 2*N+1-(N+1+j)=N-j := by omega
  simp only [f, hh₁, hh₂, (centered_exponents N j hj').1, (centered_exponents N j hj').2,
    pow_add x (tri N+(N+1)^2)]
  ring

lemma plus_P (N : ℕ) : plusFac N * P x N = evenProd x N := by
  rw [plusFac, P, ← prod_mul_distrib, even_eq]
  apply prod_congr rfl
  intro j _
  rw [pow_mul]
  ring

lemma P_split (N : ℕ) : P x (2*N) = oddProd x N * evenProd x N := by
  induction N with
  | zero => simp [P, oddProd]
  | succ N ih =>
    have hs : evenProd x (N+1) =
        evenProd x N * (1-(x^2)^(N+1)) := P_succ (x^2) N
    rw [show 2*(N+1)=2*N+1+1 by omega, P_succ, P_succ, ih, odd_succ, hs,
      ← pow_mul, show 2*N+1+1=2*(N+1) by omega]
    ring

lemma gb_stable {n L r s : ℕ} (hL : n ≤ L) (hr : n ≤ r) (hs : n ≤ s)
    (hrs : r+s=2*L+1) : π n (gb x (2*L+1) r * P x L) = 1 := by
  have hg := congrArg (π n) (gb_prod x (2*L+1) r s hrs)
  simp only [map_mul, trunc_P hr hL, trunc_P hs hL, trunc_P (by omega : n ≤ 2*L+1) hL] at hg
  have hu : IsUnit (π n (P x L)) :=
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cc_P]; exact isUnit_one)
      : IsUnit (P x L))).map (π n)
  apply hu.mul_right_cancel
  rw [one_mul, map_mul]
  exact hg

lemma gauss_truncated (n N : ℕ) (hN : 2*n+1 ≤ N) :
    π n (psi (n+1)) = π n (ratio N) := by
  let f (j : ℕ) : S := x^(tri j) *
    (gb x (2*N+1) (N+1+j) + gb x (2*N+1) (N-j))
  have hf : π n ((∑ j ∈ range (N+1), f j)*P x N) = π n (2*psi (n+1)) := by
    rw [sum_mul, truncate_sum _ (n+1) _ _ (by omega)]
    · rw [psi, mul_sum, map_sum, map_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have hh₁ := gb_stable (n := n) (L := N) (r := N+1+j) (s := N-j)
        (by omega) (by omega) (by omega) (by omega)
      have hh₂ := gb_stable (n := n) (L := N) (r := N-j) (s := N+1+j)
        (by omega) (by omega) (by omega) (by omega)
      dsimp only [f]
      rw [mul_assoc, add_mul, map_mul, map_add, hh₁, hh₂, map_mul]
      rw [show (2 : S)=1+1 by ring, map_add, map_one, mul_comm]
    · intro j hj
      dsimp only [f]
      rw [map_mul, map_mul, trunc_pow_zero (lt_of_lt_of_le (by omega) (le_tri j)),
        zero_mul, zero_mul]
  have hnorm : π n (plusFac N^2 * P x N) = π n (psi (n+1)) := by
    have hu : IsUnit (π n (2 : S)) := by
      apply IsUnit.map
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      apply isUnit_iff_ne_zero.mpr
      rw [show (2 : S) = 1+1 by ring, map_add, map_one]
      norm_num
    apply hu.mul_left_cancel
    rw [← map_mul, ← map_mul, ← mul_assoc, gauss_finite]
    exact hf
  have hplus : π n (plusFac N) = π n ((oddProd x N)⁻¹) := by
    have hu : IsUnit (π n (P x N)) :=
      ((PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [cc_P]; exact isUnit_one)
        : IsUnit (P x N))).map (π n)
    apply hu.mul_right_cancel
    rw [← map_mul, ← map_mul, plus_P, map_mul _ ((oddProd x N)⁻¹),
      trunc_P (by omega : n ≤ N) (by omega : n ≤ 2*N), P_split, ← map_mul]
    rw [← mul_assoc, inv_mul_cc (cc_odd _), one_mul]
  rw [← hnorm, pow_two, mul_assoc, plus_P, map_mul, hplus, ratio, map_mul, mul_comm]

end OMA.A290740

open OMA.A290740 OMA.S_oeis_a290740 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a290740_R1.H1 := by
  intro n
  change A290735 n + (A290737 n + A290739 n) =
    (((Finset.range (n+1) ×ˢ (Finset.range (n+1) ×ˢ Finset.range (n+1))).filter
      (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card : ℚ)
  rw [a2_false, A290735, ← map_add, ← triple_coeff]
  apply coeff_of_trunc
  rw [add_comm (∑ m ∈ Finset.range (n+1), t1 m), ← normalized_finite n]
  simp only [map_pow, gauss_truncated n (2*n+2) (by omega)]
