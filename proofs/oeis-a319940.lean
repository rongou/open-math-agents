/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 0583e088ac4cc35d9ce65876a429220ed2456801).
Proof from @survexman (PR #242011, commit 4818cf6596806967ff99571732dbd6327b84aade).
Source: https://github.com/lefttosolve2/open-math-agents/blob/4818cf6596806967ff99571732dbd6327b84aade/proofs/oeis-a319940.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a319940


-- Reduction oeis-a319940.R1 of A319940: O.g.f. A(x) satisfies [x^n] exp( -n*A(x) ) / (1 - n*x)^n = 0, for n > 0.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMAX_R1

open OMA.S_oeis_a319940

-- Integrality of the diagonal recursion, independently of the congruences.
def H1 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → ∀ n : ℕ, (PowerSeries.coeff n A).den = 1

-- The parity induction step for even row indices.
def H2 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Even n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0

-- The parity induction step for odd row indices.
def H3 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Odd n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0

-- The stronger residue on the sparse subsequence, given integrality and parity.
def H4 : Prop :=
  ∀ A : PowerSeries ℚ, IsSol A → (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    (∀ j : ℕ, 2 < j → (PowerSeries.coeff j A).num % 2 = 0) →
    ∀ k : ℕ, 1 ≤ k → (PowerSeries.coeff (2 ^ k + 1) A).num % 4 = 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a319940.main := by
  intro integral evenStep oddStep sparse A hA
  have hd := integral A hA
  have hparity (n : ℕ) (hn : 2 < n) : (PowerSeries.coeff n A).num % 2 = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have earlier (j : ℕ) (hj : 2 < j) (hjn : j < n) := ih j hjn hj
      rcases Nat.even_or_odd n with he | ho
      · exact evenStep A hA hd n hn he earlier
      · exact oddStep A hA hd n hn ho earlier
  constructor
  · intro n hn
    let a := PowerSeries.coeff n A
    have hmod : a.num % 2 = 0 := hparity n hn
    refine ⟨a.num / 2, ?_⟩
    calc
      a = (a.num : ℚ) := (Rat.coe_int_num_of_den_eq_one (hd n)).symm
      _ = 2 * ((a.num / 2 : ℤ) : ℚ) := by exact_mod_cast (show a.num = 2 * (a.num / 2) by omega)
  · intro k hk
    let a := PowerSeries.coeff (2 ^ k + 1) A
    have hmod : a.num % 4 = 2 := sparse A hA hd hparity k hk
    refine ⟨a.num / 4, ?_⟩
    calc
      a = (a.num : ℚ) := (Rat.coe_int_num_of_den_eq_one (hd (2 ^ k + 1))).symm
      _ = 4 * ((a.num / 4 : ℤ) : ℚ) + 2 :=
        by exact_mod_cast (show a.num = 4 * (a.num / 4) + 2 by omega)

end OMAX_R1


-- Step oeis-a319940.R1.H1: hypothesis H1 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: induction on n. Replace A by its integer truncation below n (`trunc_setup`). An integer
-- recursion (`c`, `lemma1`) shows that n^2 * a_n is an integer (`den_dvd_sq`). The expansion of the
-- exponential and Legendre's bound on the p-adic valuation of d! show that the denominator of a_n is
-- coprime to n (`legendre_mem`, `den_coprime`). Together the denominator is 1.

open PowerSeries Finset

namespace A319940_H1

/-- the row series `exp(-t A) / (1 - t x)^t`, written exactly as in the board statement -/
noncomputable def F (A : PowerSeries ℚ) (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C (-(t : ℚ)) * A) (PowerSeries.exp ℚ) *
    ((1 - PowerSeries.C (t : ℚ) * PowerSeries.X) ^ t)⁻¹

theorem inv_one_sub (r : ℚ) :
    ((1 : PowerSeries ℚ) - C r * X)⁻¹ = PowerSeries.mk (fun j => r ^ j) := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C r * X) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hP]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]

theorem deriv_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) :
    derivative ℚ (F A t) =
      F A t * (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹) := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ≠ 0 := by simp
  have hPt : constantCoeff (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t) ≠ 0 := by simp
  have hE : derivative ℚ ((exp ℚ).subst (C (-(t : ℚ)) * A)) =
      (exp ℚ).subst (C (-(t : ℚ)) * A) * derivative ℚ (C (-(t : ℚ)) * A) := by
    rw [derivative_subst hg, derivative_exp]
  have hdP : derivative ℚ ((1 : PowerSeries ℚ) - C (t : ℚ) * X) = - C (t : ℚ) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hQ : (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t)⁻¹ * ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ (t - 1)
      = ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hP, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    exact PowerSeries.inv_mul_cancel _ hPt
  have hC2 : (C ((t : ℚ) ^ 2) : PowerSeries ℚ) = C (t : ℚ) * C (t : ℚ) := by
    rw [← map_mul, pow_two]
  have hCt : ((t : ℕ) : PowerSeries ℚ) = C (t : ℚ) := by simp
  unfold F
  rw [Derivation.leibniz, hE, derivative_inv', derivative_pow, hdP, ← hQ, hC2, hCt]
  simp only [smul_eq_mul]
  ring

theorem coeff_G (A : PowerSeries ℚ) (t j : ℕ) :
    coeff j (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹)
      = (t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t := by
  rw [inv_one_sub, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_mk]
  ring

/-- identity (3): `u e_u = Σ_{j<u} (t^(j+2) - (j+1) a_(j+1) t) e_(u-1-j)` -/
theorem deriv_rec (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) (u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  cases u with
  | zero => simp
  | succ v =>
    have h := congrArg (coeff v) (deriv_F A hA0 t ht)
    rw [coeff_derivative, mul_comm (F A t), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [coeff_G] at h
    rw [mul_comm]
    push_cast
    rw [h]

theorem coeff_zero_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) :
    coeff 0 (F A t) = 1 := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : constantCoeff ((exp ℚ).subst (C (-(t : ℚ)) * A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hA0, zero_pow hd]
  unfold F
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, map_pow, h1]
  simp

/-- the stack recursion: `c a m k d` = signed number of ways `k` pending pointers, with `d` vertices
already discovered, discover exactly `m` new vertices -/
def c (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | m, 0, _ => if m = 0 then 1 else 0
  | m, k + 1, d =>
      (d : ℤ) * c a m k d
      + ∑ j : Fin m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j : Fin m, ((j : ℕ) + 1 : ℤ) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)
termination_by m k _ => (m, k)

theorem c_zero (a : ℕ → ℤ) (m d : ℕ) : c a m 0 d = if m = 0 then 1 else 0 := by
  rw [c]

theorem c_succ (a : ℕ → ℤ) (m k d : ℕ) :
    c a m (k + 1) d = (d : ℤ) * c a m k d
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j) := by
  rw [c, Fin.sum_univ_eq_sum_range (fun j => c a (m - 1 - j) (k + 2 + j) (d + 1 + j)) m,
    Fin.sum_univ_eq_sum_range
      (fun j => ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)) m]

theorem tri_swap (u : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- Lemma 1 in stack form -/
theorem lemma1 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (t : ℕ) (ht : 0 < t) :
    ∀ u s k, s + u = t →
      ∑ i ∈ range (u + 1), (c a i k s : ℚ) * coeff (u - i) (F A t)
        = (t : ℚ) ^ k * coeff u (F A t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
    intro s k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ k ihk =>
      intro hs
      have h1 := ihk hs
      have e1 : ∀ i, (c a i (k + 1) s : ℚ) * coeff (u - i) (F A t)
          = (s : ℚ) * ((c a i k s : ℚ) * coeff (u - i) (F A t))
            + ∑ j ∈ range i,
                (c a (i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ) * coeff (u - i) (F A t)
            - ∑ j ∈ range i, (((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * (c a (i - 1 - j) (k + 1) (s + 1 + j) : ℚ)) * coeff (u - i) (F A t) := by
        intro i
        rw [c_succ]
        push_cast
        rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, tri_swap, tri_swap]
      have i2 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (c a (j + 1 + i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ)
              * coeff (u - (j + 1 + i)) (F A t)
            = (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 2 + j) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
      have i3 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (((j : ℚ) + 1) * (a (j + 1) : ℚ)
              * (c a (j + 1 + i - 1 - j) (k + 1) (s + 1 + j) : ℚ))
              * coeff (u - (j + 1 + i)) (F A t)
            = ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 1) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3]
      have hd := deriv_rec A hA0 t ht u
      have htq : (t : ℚ) = (s : ℚ) + (u : ℚ) := by
        rw [← hs]; push_cast; ring
      have key : (t : ℚ) ^ k * ((u : ℚ) * coeff u (F A t))
          = ∑ j ∈ range u, (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t)
            - ∑ j ∈ range u, ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ha]
        ring
      linear_combination (-1 : ℚ) * key - (t : ℚ) ^ k * coeff u (F A t) * htq

/-! ### Integrality (H1) -/

/-- the coefficient of `x^u` in the row series depends only on the coefficients of `A` up to `u` -/
theorem F_congr (A B : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (hB0 : constantCoeff B = 0)
    (t : ℕ) (ht : 0 < t) :
    ∀ u, (∀ j, j ≤ u → coeff j A = coeff j B) → coeff u (F A t) = coeff u (F B t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu
      rw [coeff_zero_F A hA0, coeff_zero_F B hB0]
    · have hA := deriv_rec A hA0 t ht u
      have hB := deriv_rec B hB0 t ht u
      have hsum : ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t)
            * coeff (u - 1 - j) (F A t)
          = ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B * t)
            * coeff (u - 1 - j) (F B t) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [h (j + 1) (by omega), ih (u - 1 - j) (by omega) (fun i hi => h i (by omega))]
      rw [hsum, ← hB] at hA
      have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
      exact mul_left_cancel₀ hu' hA

/-- rows below `n` give `c a m (k+1) 0 = 0` for `m < n` -/
theorem c_at_zero_lt (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (n : ℕ)
    (hrow : ∀ u : ℕ, 0 < u → u < n → coeff u (F A u) = 0) :
    ∀ m, m < n → ∀ k, c a m (k + 1) 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmn k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [c_succ]
      simp
    · have h := lemma1 A hA0 a ha m hm m 0 (k + 1) (by omega)
      rw [hrow m hm hmn, mul_zero, Finset.sum_range_succ] at h
      have hz : ∑ i ∈ range m, (c a i (k + 1) 0 : ℚ) * coeff (m - i) (F A m) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [ih i hi' (by omega) k]
        simp
      rw [hz, zero_add, Nat.sub_self, coeff_zero_F A hA0, mul_one] at h
      exact_mod_cast h

/-- replace `A` by its integer truncation below `n`: the rows below `n` still hold, and
`n * a_n` is the coefficient of `x^n` in the row series of the truncation -/
theorem trunc_setup (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) :
    ∃ (b : ℕ → ℤ) (B : PowerSeries ℚ), constantCoeff B = 0 ∧ (∀ j, coeff j B = (b j : ℚ)) ∧
      (∀ u : ℕ, 0 < u → u < n → coeff u (F B u) = 0) ∧
      (n : ℚ) * coeff n A = coeff n (F B n) := by
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ → ℤ, (∀ j, j < n → (b j : ℚ) = coeff j A) ∧ (∀ j, n ≤ j → b j = 0) := by
    refine ⟨fun j => if j < n then (coeff j A).num else 0, ?_, ?_⟩
    · intro j hj
      simp only [if_pos hj]
      exact Rat.coe_int_num_of_den_eq_one (ih j hj)
    · intro j hj
      have hnot : ¬ (j < n) := by omega
      simp only [if_neg hnot]
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℚ, ∀ j, coeff j B = (b j : ℚ) :=
    ⟨PowerSeries.mk (fun j => (b j : ℚ)), fun j => coeff_mk _ _⟩
  have hagree : ∀ j, j < n → coeff j B = coeff j A := fun j hj => by rw [hB, hb1 j hj]
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hagree 0 hn, coeff_zero_eq_constantCoeff_apply, hA0]
  have hBn : coeff n B = 0 := by
    rw [hB, hb2 n le_rfl]
    simp
  refine ⟨b, B, hB0, hB, ?_, ?_⟩
  · intro u hu hun
    rw [F_congr B A hB0 hA0 u hu u (fun j hj => hagree j (by omega))]
    exact hrow u hu
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hA := deriv_rec A hA0 (n' + 1) hn (n' + 1)
    have hBr := deriv_rec B hB0 (n' + 1) hn (n' + 1)
    rw [hrow (n' + 1) hn, mul_zero, Finset.sum_range_succ] at hA
    rw [Finset.sum_range_succ] at hBr
    have hsum : ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A
            * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F A (n' + 1))
        = ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B
            * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F B (n' + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hagree (j + 1) (by omega),
        F_congr A B hA0 hB0 (n' + 1) hn (n' + 1 - 1 - j) (fun i hi => (hagree i (by omega)).symm)]
    rw [hsum, show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F A hA0] at hA
    rw [show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F B hB0, hBn] at hBr
    have hn0 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn0
    push_cast at hA hBr ⊢
    linear_combination hA - hBr

theorem den_dvd_of_mul_int (q : ℚ) (m : ℕ) (z : ℤ) (h : q * m = z) : q.den ∣ m := by
  have h1 : (q.num : ℚ) * m = z * q.den := by
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den : ℚ) * h
  have h2 : q.num * (m : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨z, by rw [mul_comm, h2]; ring⟩
  have hc : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact q.reduced
  exact Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_right h3)

/-- the easy half: `n^2 a_n` is an integer -/
theorem den_dvd_sq (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) : (coeff n A).den ∣ n ^ 2 := by
  obtain ⟨b, B, hB0, hB, hBrow, hrel⟩ := trunc_setup A hA0 hrow n hn ih
  have hz := c_at_zero_lt B hB0 b hB n hBrow
  have h := lemma1 B hB0 b hB n hn n 0 1 (by omega)
  rw [Finset.sum_range_succ] at h
  have hs : ∑ i ∈ range n, (c b i 1 0 : ℚ) * coeff (n - i) (F B n) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hzi : c b i 1 0 = 0 := hz i (Finset.mem_range.mp hi) 0
    rw [hzi]
    simp
  rw [hs, zero_add, Nat.sub_self, coeff_zero_F B hB0, mul_one, pow_one, ← hrel] at h
  refine den_dvd_of_mul_int (coeff n A) (n ^ 2) (c b n 1 0) ?_
  push_cast
  linear_combination -h

/-- rationals whose denominator is coprime to `n` -/
def Rn (n : ℕ) : Subring ℚ where
  carrier := {q | Nat.Coprime q.den n}
  mul_mem' := by
    intro x y hx hy
    exact Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd x y) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  one_mem' := by
    show Nat.Coprime (1 : ℚ).den n
    simp
  add_mem' := by
    intro x y hx hy
    exact Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd x y) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  zero_mem' := by
    show Nat.Coprime (0 : ℚ).den n
    simp
  neg_mem' := by
    intro x hx
    show Nat.Coprime (-x).den n
    rw [Rat.neg_den]
    exact hx

/-- Legendre: `n^(d-1) / d!` has denominator coprime to `n` -/
theorem legendre_mem (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) ∈ Rn n := by
  show Nat.Coprime (((n : ℚ) ^ (d - 1) / (d.factorial : ℚ))).den n
  apply Nat.coprime_of_dvd
  intro p hp hpd hpn
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hval : 0 ≤ padicValRat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) := by
    rw [padicValRat.div (pow_ne_zero _ hn0) hf0, padicValRat.pow, padicValRat.of_nat,
      padicValRat.of_nat]
    have h1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn.ne' hpn
    have h2 : padicValNat p d.factorial < d := padicValNat_factorial_lt_of_ne_zero p hd.ne'
    have h3 : padicValNat p d.factorial ≤ (d - 1) * padicValNat p n := by
      calc padicValNat p d.factorial ≤ d - 1 := by omega
        _ ≤ (d - 1) * padicValNat p n := Nat.le_mul_of_pos_right _ h1
    have h3' : (padicValNat p d.factorial : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (padicValNat p n : ℤ) := by
      exact_mod_cast h3
    linarith
  have hneg : padicValRat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) < 0 := by
    rw [padicValRat_def]
    have hden : 1 ≤ padicValNat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den :=
      one_le_padicValNat_of_dvd (Rat.den_nz _) hpd
    have hnum : padicValInt p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro hdiv
      have h1 : p ∣ ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num.natAbs := Int.natCast_dvd.mp hdiv
      have h2 := Nat.dvd_gcd h1 hpd
      rw [show Nat.gcd ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num.natAbs
          ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den = 1 from Rat.reduced _] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    rw [hnum, Nat.cast_zero]
    have hden' : (1 : ℤ) ≤ (padicValNat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den : ℤ) := by
      exact_mod_cast hden
    linarith
  linarith

/-- a series that is `1` modulo `n`, over the rationals with denominator coprime to `n` -/
def ModOne (n : ℕ) (φ : PowerSeries ℚ) : Prop :=
  coeff 0 φ = 1 ∧ ∀ u, 0 < u → coeff u φ / (n : ℚ) ∈ Rn n

theorem ModOne.coeff_mem {n : ℕ} (hn : 0 < n) {φ : PowerSeries ℚ} (h : ModOne n φ) (u : ℕ) :
    coeff u φ ∈ Rn n := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    rw [h.1]
    exact Subring.one_mem _
  · have h1 := (Rn n).mul_mem (natCast_mem (Rn n) n) (h.2 u hu)
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : (n : ℚ) * (coeff u φ / (n : ℚ)) = coeff u φ := by field_simp
    rw [h2] at h1
    exact h1

theorem ModOne.mul {n : ℕ} (hn : 0 < n) {φ ψ : PowerSeries ℚ} (h1 : ModOne n φ)
    (h2 : ModOne n ψ) : ModOne n (φ * ψ) := by
  constructor
  · have e1 := h1.1
    have e2 := h2.1
    rw [coeff_zero_eq_constantCoeff_apply] at e1 e2 ⊢
    rw [map_mul, e1, e2, mul_one]
  · intro u hu
    rw [coeff_mul, Finset.sum_div]
    refine (Rn n).sum_mem ?_
    intro p hp
    have hp' : p.1 + p.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, h1.1, one_mul]
      exact h2.2 p.2 (by omega)
    · have ha := h1.2 p.1 h0
      have hb := h2.coeff_mem hn p.2
      have hre : coeff p.1 φ * coeff p.2 ψ / (n : ℚ) = (coeff p.1 φ / (n : ℚ)) * coeff p.2 ψ := by
        ring
      rw [hre]
      exact (Rn n).mul_mem ha hb

theorem ModOne.one (n : ℕ) : ModOne n (1 : PowerSeries ℚ) := by
  constructor
  · simp
  · intro u hu
    rw [coeff_one, if_neg hu.ne', zero_div]
    exact Subring.zero_mem _

theorem ModOne.pow {n : ℕ} (hn : 0 < n) {φ : PowerSeries ℚ} (h : ModOne n φ) (k : ℕ) :
    ModOne n (φ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ModOne.one n
  | succ k ih =>
    rw [pow_succ]
    exact ModOne.mul hn ih h

theorem ModOne.geom (n : ℕ) (hn : 0 < n) : ModOne n (PowerSeries.mk (fun j => (n : ℚ) ^ j)) := by
  constructor
  · simp
  · intro u hu
    rw [coeff_mk]
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hre : (n : ℚ) ^ (v + 1) / (n : ℚ) = ((n ^ v : ℕ) : ℚ) := by
      push_cast
      field_simp
      ring
    rw [hre]
    exact natCast_mem (Rn n) _

theorem inv_pow_eq (n : ℕ) :
    (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n)⁻¹ = (PowerSeries.mk (fun j => (n : ℚ) ^ j)) ^ n := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (n : ℚ) * X) ≠ 0 := by simp
  have hPn : constantCoeff (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hPn, ← inv_one_sub, ← mul_pow,
    PowerSeries.inv_mul_cancel _ hP, one_pow]

theorem ModOne.expsubst (n : ℕ) (hn : 0 < n) (B : PowerSeries ℚ) (hB0 : constantCoeff B = 0)
    (b : ℕ → ℤ) (hB : ∀ j, coeff j B = (b j : ℚ)) :
    ModOne n ((exp ℚ).subst (C (-(n : ℚ)) * B)) := by
  have hg : HasSubst (C (-(n : ℚ)) * B) := HasSubst.of_constantCoeff_zero' (by simp [hB0])
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hBpow : ∀ d u, coeff u (B ^ d) ∈ Rn n := by
    intro d
    induction d with
    | zero =>
      intro u
      rw [pow_zero, coeff_one]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    | succ d ihd =>
      intro u
      rw [pow_succ, coeff_mul]
      refine (Rn n).sum_mem ?_
      intro p _
      rw [hB]
      exact (Rn n).mul_mem (ihd p.1) (intCast_mem (Rn n) _)
  constructor
  · rw [coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hB0, zero_pow hd]
  · intro u hu
    have hterm : ∀ d, coeff d (exp ℚ) • coeff u ((C (-(n : ℚ)) * B) ^ d)
        = (1 / (d.factorial : ℚ)) * ((-(n : ℚ)) ^ d * coeff u (B ^ d)) := by
      intro d
      rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul]
      simp
    have hsupp : (Function.support fun d => coeff d (exp ℚ) • coeff u ((C (-(n : ℚ)) * B) ^ d))
        ⊆ ↑(range (u + 1)) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      apply hd
      have hX : (X : PowerSeries ℚ) ^ d ∣ (C (-(n : ℚ)) * B) ^ d :=
        pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hB0])) d
      rw [(X_pow_dvd_iff.mp hX) u (by omega), smul_zero]
    rw [coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_div]
    refine (Rn n).sum_mem ?_
    intro d _
    rw [hterm d]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have h0 : (1 / ((0 : ℕ).factorial : ℚ)) * ((-(n : ℚ)) ^ 0 * coeff u (B ^ 0)) / (n : ℚ) = 0 := by
        rw [pow_zero, pow_zero, coeff_one, if_neg hu.ne']
        simp
      rw [h0]
      exact Subring.zero_mem _
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have hL := legendre_mem n (e + 1) hn (by omega)
      have hf0 : ((e + 1).factorial : ℚ) ≠ 0 := by positivity
      have hrew : (1 / ((e + 1).factorial : ℚ)) * ((-(n : ℚ)) ^ (e + 1) * coeff u (B ^ (e + 1)))
            / (n : ℚ)
          = (-1) ^ (e + 1) * ((n : ℚ) ^ (e + 1 - 1) / ((e + 1).factorial : ℚ))
            * coeff u (B ^ (e + 1)) := by
        rw [Nat.add_sub_cancel]
        field_simp
        ring
      rw [hrew]
      exact (Rn n).mul_mem ((Rn n).mul_mem
        ((Rn n).pow_mem ((Rn n).neg_mem (Subring.one_mem _)) _) hL) (hBpow _ _)

/-- the hard half: the denominator of `a_n` is coprime to `n` -/
theorem den_coprime (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) : Nat.Coprime (coeff n A).den n := by
  obtain ⟨b, B, hB0, hB, hBrow, hrel⟩ := trunc_setup A hA0 hrow n hn ih
  have hE := ModOne.expsubst n hn B hB0 b hB
  have hW : ModOne n (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n)⁻¹ := by
    rw [inv_pow_eq]
    exact ModOne.pow hn (ModOne.geom n hn) n
  have hF : ModOne n (F B n) := ModOne.mul hn hE hW
  have h := hF.2 n hn
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : coeff n (F B n) / (n : ℚ) = coeff n A := by
    rw [← hrel]
    field_simp
  rw [heq] at h
  exact h

/-- H1 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H1_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    ∀ n : ℕ, (PowerSeries.coeff n A).den = 1 := by
  intro A hA n
  obtain ⟨hA0, hrows⟩ := hA
  have hrow : ∀ u : ℕ, 0 < u → PowerSeries.coeff u (F A u) = 0 := fun u hu => hrows u hu
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [coeff_zero_eq_constantCoeff_apply, hA0]
      rfl
    · have h1 := den_dvd_sq A hA0 hrow n hn ih
      have h2 := den_coprime A hA0 hrow n hn ih
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 h2) h1

end A319940_H1

theorem OMAX_R1.h1_holds : OMAX_R1.H1 := by
  exact A319940_H1.H1_holds


namespace A319940Even_H2

private theorem positive_binary_digit_sum {n : ℕ} (hn : 0 < n) :
    0 < (Nat.digits 2 n).sum := by
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  have hnonempty : Nat.digits 2 n ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hn'
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnonempty, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn')⟩

theorem power_of_two_of_digit_sum_one {n : ℕ} (h : (Nat.digits 2 n).sum = 1) :
    ∃ j : ℕ, n = 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := by
      by_contra! hnot
      have hz : n = 0 := Nat.eq_zero_of_le_zero hnot
      simp [hz] at h
    have hdiv : n / 2 < n := Nat.div_lt_self hn (by decide)
    rw [Nat.digits_def' (by decide : 1 < (2 : ℕ)) hn, List.sum_cons] at h
    by_cases hm : n % 2 = 0
    · have htail : (Nat.digits 2 (n / 2)).sum = 1 := by omega
      obtain ⟨j, hj⟩ := ih (n / 2) hdiv htail
      refine ⟨j + 1, ?_⟩
      rw [pow_succ, ← hj]
      omega
    · have hz : n / 2 = 0 := by
        by_contra hq
        have hpositive := positive_binary_digit_sum (Nat.pos_of_ne_zero hq)
        omega
      refine ⟨0, ?_⟩
      simp only [pow_zero]
      omega

local instance EvenParityArithmeticPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem factorial_two_valuation_lt {k : ℕ} (hk : 0 < k) :
    padicValNat 2 k.factorial < k :=
  padicValNat_factorial_lt_of_ne_zero 2 (Nat.ne_of_gt hk)

theorem power_of_two_of_factorial_valuation {k : ℕ} (hk : 0 < k)
    (h : padicValNat 2 k.factorial = k - 1) : ∃ j : ℕ, k = 2 ^ j := by
  apply power_of_two_of_digit_sum_one
  have hleg := sub_one_mul_padicValNat_factorial (p := 2) k
  change 1 * padicValNat 2 k.factorial = k - (Nat.digits 2 k).sum at hleg
  have hpositive := positive_binary_digit_sum hk
  have hsum_le : (Nat.digits 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  omega

theorem factorial_valuation_lt_of_two_le {k v : ℕ} (hk : 1 < k) (hv : 2 ≤ v) :
    padicValNat 2 k.factorial < (k - 1) * v := by
  have hkk : k ≤ (k - 1) * 2 := by omega
  have hvv : (k - 1) * 2 ≤ (k - 1) * v := Nat.mul_le_mul_left (k - 1) hv
  exact (factorial_two_valuation_lt (by omega : 0 < k)).trans_le (hkk.trans hvv)

/-!
For the even induction step, set E = exp(-n A) and F = (1 - nX)^n. The nonconstant
coefficients of F are multiples of n², including the linear coefficient -n². The same
holds for F⁻¹ - 1 by the unit identity. Therefore after dividing the defining
coefficient by n and reducing modulo 2 in the 2-adic integers, only (E - 1)/n matters.

The k-th power term in (E - 1)/n has weight (±1) n^(k-1)/k!. The lemmas below show
that this weight is integral at 2; for k ≥ 2 it can survive reduction only when
k is a power of two and n has exactly one factor of 2. Over F₂ the Frobenius then
replaces A^k by A(X^k). The only possible k ≥ 2 dividing this n is 2. Its contribution
is the earlier coefficient a(n/2), which is even by the induction hypothesis because
n > 2 and n/2 is odd. The surviving linear term gives the desired parity of a(n).
-/

theorem exp_weight_valuation {n k : ℕ} (hn : 0 < n) :
    padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) =
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) -
        (padicValNat 2 k.factorial : ℤ) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hkq : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [padicValRat.div (pow_ne_zero _ hnq) hkq, padicValRat.pow,
    padicValRat.of_nat, padicValRat.of_nat]

theorem exp_weight_integral_at_two {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hv : 0 < padicValNat 2 n) :
    0 ≤ padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) := by
  rw [exp_weight_valuation hn]
  have hfirst : padicValNat 2 k.factorial ≤ k - 1 := by
    have := factorial_two_valuation_lt hk
    omega
  have hsecond : k - 1 ≤ (k - 1) * padicValNat 2 n := by
    simpa only [mul_one] using Nat.mul_le_mul_left (k - 1) (show 1 ≤ padicValNat 2 n by omega)
  have hc : (padicValNat 2 k.factorial : ℤ) ≤
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) := by
    exact_mod_cast hfirst.trans hsecond
  omega

theorem exp_weight_nonzero_mod_two_only_at_powers {n k : ℕ} (hn : 0 < n) (hk : 1 < k)
    (hv : 0 < padicValNat 2 n)
    (h : padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) = 0) :
    padicValNat 2 n = 1 ∧ ∃ j : ℕ, k = 2 ^ j := by
  rw [exp_weight_valuation hn] at h
  have heq : padicValNat 2 k.factorial = (k - 1) * padicValNat 2 n := by
    exact_mod_cast (show (padicValNat 2 k.factorial : ℤ) =
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) by omega)
  have hvone : padicValNat 2 n = 1 := by
    by_contra hvn
    have hlt := factorial_valuation_lt_of_two_le hk (show 2 ≤ padicValNat 2 n by omega)
    rw [heq] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨hvone, power_of_two_of_factorial_valuation (by omega : 0 < k) ?_⟩
  simpa only [hvone, mul_one] using heq


theorem valuation_two_positive_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    0 < padicValNat 2 n := by
  have hd : (2 : ℕ) ^ 1 ∣ n := by simpa using even_iff_two_dvd.mp he
  exact (padicValNat_dvd_iff_le (p := 2) (Nat.ne_of_gt hn)).mp hd

theorem mod_four_eq_two_of_even_valuation_one {n : ℕ}
    (hn : 0 < n) (he : Even n) (hval : padicValNat 2 n = 1) : n % 4 = 2 := by
  have hnot := pow_succ_padicValNat_not_dvd (p := 2) (Nat.ne_of_gt hn)
  have h4 : ¬ (4 : ℕ) ∣ n := by simpa [hval] using hnot
  have h2 : (2 : ℕ) ∣ n := even_iff_two_dvd.mp he
  omega


end A319940Even_H2

namespace A319940Even_H2

local instance EvenParityFrobeniusPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem iterate_frobenius_two_eq_id (r : ℕ) :
    iterateFrobenius (ZMod 2) 2 r = RingHom.id _ := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp [iterateFrobenius_add, iterateFrobenius_one, ih, ZMod.frobenius_zmod]

theorem coeff_two_power (A : PowerSeries (ZMod 2)) (r n : ℕ) :
    PowerSeries.coeff n (A ^ 2 ^ r) =
      if 2 ^ r ∣ n then PowerSeries.coeff (n / 2 ^ r) A else 0 := by
  have ht : (2 : ℕ) ^ r ≠ 0 := pow_ne_zero r (by decide)
  have he : PowerSeries.expand (2 ^ r) ht A = A ^ 2 ^ r := by
    change MvPowerSeries.expand (2 ^ r) ht A = A ^ 2 ^ r
    simpa only [iterate_frobenius_two_eq_id, MvPowerSeries.map_id, RingHom.id_apply] using
      (MvPowerSeries.map_iterateFrobenius_expand (R := ZMod 2) 2 (by decide) A r)
  rw [← he, PowerSeries.coeff_expand]

theorem coeff_two_power_eq_zero_of_mod_four_two
    (A : PowerSeries (ZMod 2)) {r n : ℕ}
    (hr : 0 < r) (hn : 2 < n) (hmod : n % 4 = 2)
    (hprev : ∀ j : ℕ, 2 < j → j < n → PowerSeries.coeff j A = 0) :
    PowerSeries.coeff n (A ^ 2 ^ r) = 0 := by
  rw [coeff_two_power]
  split
  next hd =>
    obtain ⟨q, hq⟩ := hd
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        norm_num at hq ⊢
        have hqo : q % 2 = 1 := by omega
        have hqgt : 2 < q := by omega
        have hqdiv : n / 2 = q := by omega
        rw [hqdiv]
        exact hprev q hqgt (by omega)
      | succ r =>
        simp only [pow_succ] at hq
        have hq' : n = 4 * (2 ^ r * q) := by
          calc
            n = (2 ^ r * 2 * 2) * q := hq
            _ = (2 * 2) * (2 ^ r * q) := by ac_rfl
            _ = 4 * (2 ^ r * q) := by norm_num
        omega
  next => rfl

end A319940Even_H2

namespace A319940Even_H2

open PowerSeries

theorem coeff_subst_exp_of_const_zero
    (A : PowerSeries ℚ) (hA : constantCoeff A = 0) (m : ℕ) :
    coeff m (subst A (exp ℚ)) =
      ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℚ)) * coeff m (A ^ k) := by
  classical
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA),
    finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · simp [coeff_exp, smul_eq_mul]
  · intro k hk
    by_contra hk'
    have hmk : ¬ k ≤ m := by
      simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using hk'
    have hpower : coeff m (A ^ k) = 0 := by
      obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hA
      rw [mul_pow, coeff_X_pow_mul', if_neg hmk]
    exact hk (by simp [hpower])

noncomputable def normalizedExpPS (n : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((n : ℚ)⁻¹) * (subst (C (-(n : ℚ)) * A) (exp ℚ) - 1)

theorem coeff_normalizedExpPS (n : ℕ) (hn : 0 < n)
    (A : PowerSeries ℚ) (hA : constantCoeff A = 0) {m : ℕ} (hm : 0 < m) :
    coeff m (normalizedExpPS n A) =
      ∑ k ∈ Finset.range m,
        (((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
          coeff m (A ^ (k + 1)) := by
  classical
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hscaled : constantCoeff (C (-(n : ℚ)) * A) = 0 := by simp [hA]
  simp only [normalizedExpPS, coeff_C_mul, map_sub, coeff_one, if_neg (Nat.ne_of_gt hm),
    sub_zero, coeff_subst_exp_of_const_zero _ hscaled, Finset.sum_range_succ']
  simp only [pow_zero, coeff_one, if_neg (Nat.ne_of_gt hm), mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [mul_pow, ← map_pow, coeff_C_mul]
  have hfk : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  rw [show -(n : ℚ) = (-1 : ℚ) * n by ring, mul_pow, pow_succ (n : ℚ)]
  field_simp

theorem coeff_residue_zero_of_product
    {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    (residue : R →+* S) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (B Q D : PowerSeries R)
    (hQ : Q - 1 = (C (n : R)) ^ 2 * D)
    (hz : residue (n : R) = 0)
    (hprod : coeff m ((1 + C (n : R) * B) * Q) = 0) :
    residue (coeff m B) = 0 := by
  have hQ' : Q = 1 + (C (n : R)) ^ 2 * D := by
    calc
      Q = (Q - 1) + 1 := (sub_add_cancel Q 1).symm
      _ = 1 + (C (n : R)) ^ 2 * D := by rw [hQ, add_comm]
  have hfactor :
      (1 + C (n : R) * B) * Q =
        1 + C (n : R) * (B + C (n : R) * ((1 + C (n : R) * B) * D)) := by
    rw [hQ']
    ring
  have hcoeff : (n : R) * coeff m (B + C (n : R) * ((1 + C (n : R) * B) * D)) = 0 := by
    simpa only [hfactor, map_add, coeff_one, if_neg (Nat.ne_of_gt hm), zero_add,
      coeff_C_mul] using hprod
  have hnR : (n : R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have htail := congrArg residue ((mul_eq_zero.mp hcoeff).resolve_left hnR)
  simpa only [map_add, coeff_C_mul, map_mul, hz, zero_mul, add_zero, map_zero] using htail


end A319940Even_H2

namespace A319940Even_H2

open PowerSeries

theorem normalizedExpPS_constantCoeff (n : ℕ) (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) : constantCoeff (normalizedExpPS n A) = 0 := by
  have hscaled : constantCoeff (C (-(n : ℚ)) * A) = 0 := by simp [hA]
  have hsubst : constantCoeff (subst (C (-(n : ℚ)) * A) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      coeff_subst' (HasSubst.of_constantCoeff_zero hscaled), finsum_eq_single _ 0]
    · simp
    · intro k hk
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hscaled, zero_pow hk, smul_zero]
  rw [normalizedExpPS, map_mul, map_sub, hsubst, map_one, sub_self, mul_zero]

theorem normalizedExpPS_reconstruct (n : ℕ) (hn : 0 < n) (A : PowerSeries ℚ) :
    1 + C (n : ℚ) * normalizedExpPS n A = subst (C (-(n : ℚ)) * A) (exp ℚ) := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hc : C (n : ℚ) * C ((n : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hnq, map_one]
  rw [normalizedExpPS, ← mul_assoc, hc, one_mul, add_comm 1, sub_add_cancel]

end A319940Even_H2

namespace A319940Even_H2

open PowerSeries

private theorem power_sub_expansion {R : Type*} [CommRing R] (a x : R) (m : ℕ) :
    ∃ r : R, (1 - a * x) ^ m = 1 - (m : R) * a * x + a ^ 2 * r := by
  induction m with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(m : R) * x ^ 2 + r * (1 - a * x), ?_⟩
    rw [pow_succ, hr, Nat.cast_succ]
    ring

private theorem natCast_sq_dvd_sub_pow {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (n : R) ^ 2 ∣ (1 - (n : R) * x) ^ n - 1 := by
  obtain ⟨r, hr⟩ := power_sub_expansion (n : R) x n
  refine ⟨r - x, ?_⟩
  rw [hr]
  ring

private theorem dvd_sub_one_of_inverse {R : Type*} [CommRing R] {a F Q : R}
    (hF : a ∣ F - 1) (hmul : F * Q = 1) : a ∣ Q - 1 := by
  obtain ⟨r, hr⟩ := hF
  refine ⟨-r * Q, ?_⟩
  calc
    Q - 1 = Q - F * Q := by rw [hmul]
    _ = -(F - 1) * Q := by ring
    _ = a * (-r * Q) := by rw [hr]; ring

/-- The denominator of the A319940_H2 diagonal recurrence. -/
noncomputable def denominatorPS (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  (1 - C (n : R) * X) ^ n

/-- The inverse defined using the unit constant term of the denominator. -/
noncomputable def denominatorInvPS (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  invOfUnit (denominatorPS R n) 1

@[simp] theorem denominatorPS_const (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (denominatorPS R n) = 1 := by
  simp [denominatorPS]

@[simp] theorem denominatorInvPS_const (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (denominatorInvPS R n) = 1 := by
  simp [denominatorInvPS]

theorem denominator_mul_inverse (R : Type*) [CommRing R] (n : ℕ) :
    denominatorPS R n * denominatorInvPS R n = 1 :=
  mul_invOfUnit _ 1 (by simp)

theorem denominator_sub_one_dvd (R : Type*) [CommRing R] (n : ℕ) :
    (C (n : R)) ^ 2 ∣ denominatorPS R n - 1 := by
  simpa only [denominatorPS, map_natCast] using
    (natCast_sq_dvd_sub_pow (R := PowerSeries R) n X)

theorem denominator_inverse_sub_one_dvd (R : Type*) [CommRing R] (n : ℕ) :
    (C (n : R)) ^ 2 ∣ denominatorInvPS R n - 1 :=
  dvd_sub_one_of_inverse (denominator_sub_one_dvd R n) (denominator_mul_inverse R n)

theorem denominatorInvPS_eq_inv (K : Type*) [Field K] (n : ℕ) :
    denominatorInvPS K n = (denominatorPS K n)⁻¹ :=
  invOfUnit_eq' _ 1 (by simp)

theorem map_denominatorPS {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (denominatorPS R n) = denominatorPS S n := by
  simp [denominatorPS]

theorem map_denominatorInvPS {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (denominatorInvPS R n) = denominatorInvPS S n := by
  have h := congrArg (PowerSeries.map f) (denominator_mul_inverse R n)
  rw [map_mul, map_one, map_denominatorPS] at h
  have hmul : denominatorInvPS S n * denominatorPS S n = 1 := by
    rw [mul_comm, denominator_mul_inverse]
  calc
    _ = (denominatorInvPS S n * denominatorPS S n) *
        PowerSeries.map f (denominatorInvPS R n) := by rw [hmul, one_mul]
    _ = denominatorInvPS S n *
        (denominatorPS S n * PowerSeries.map f (denominatorInvPS R n)) := by rw [mul_assoc]
    _ = _ := by rw [h, mul_one]

end A319940Even_H2

namespace A319940Even_H2

noncomputable section

local instance padicBridgePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Embed a rational integral at 2 in the 2-adic integers. -/
def padicLift (q : ℚ) (hq : 0 ≤ padicValRat 2 q) : ℤ_[2] :=
  ⟨(q : ℚ_[2]), (Padic.norm_le_one_iff_val_nonneg _).mpr (by
    simpa only [Padic.valuation_ratCast] using hq)⟩

@[simp] theorem coe_padicLift (q : ℚ) (hq : 0 ≤ padicValRat 2 q) :
    ((padicLift q hq : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2]) := rfl

theorem toZMod_padicLift_eq_zero {q : ℚ} (hq : 0 < padicValRat 2 q) :
    PadicInt.toZMod (padicLift q hq.le) = 0 := by
  have hn : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hnorm : ‖padicLift q hq.le‖ < 1 := by
    rw [PadicInt.norm_def, coe_padicLift,
      Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_ratCast]
    exact zpow_lt_one_of_neg₀ (by norm_num) (neg_lt_zero.mpr hq)
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hnorm
  rw [hz, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

@[simp] theorem padicLift_intCast (z : ℤ) (hz : 0 ≤ padicValRat 2 (z : ℚ)) :
    padicLift z hz = (z : ℤ_[2]) := by
  apply Subtype.ext
  change ((z : ℚ) : ℚ_[2]) = (z : ℚ_[2])
  exact Rat.cast_intCast z

/-- Integral rational coefficients give a canonical series of 2-adic integers. -/
def padicSeries (A : PowerSeries ℚ) : PowerSeries ℤ_[2] :=
  PowerSeries.mk (fun j => (((PowerSeries.coeff j A).num : ℤ) : ℤ_[2]))

@[simp] theorem coeff_padicSeries (A : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.coeff j (padicSeries A) = ((PowerSeries.coeff j A).num : ℤ_[2]) :=
  PowerSeries.coeff_mk _ _

theorem map_padicSeries_toField (A : PowerSeries ℚ)
    (h : ∀ j, (PowerSeries.coeff j A).den = 1) :
    PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) (padicSeries A) =
      PowerSeries.map (Rat.castHom ℚ_[2]) A := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_padicSeries, map_intCast]
  change ((PowerSeries.coeff j A).num : ℚ_[2]) = ((PowerSeries.coeff j A : ℚ) : ℚ_[2])
  simpa only [Rat.cast_intCast] using
    congrArg (fun r : ℚ => (r : ℚ_[2])) (Rat.coe_int_num_of_den_eq_one (h j))

@[simp] theorem coeff_map_padicSeries_toZMod (A : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.map PadicInt.toZMod (padicSeries A)) =
      ((PowerSeries.coeff j A).num : ZMod 2) := by
  rw [PowerSeries.coeff_map, coeff_padicSeries, map_intCast]

theorem coe_coeff_padicSeries_pow (A : PowerSeries ℚ)
    (h : ∀ j, (PowerSeries.coeff j A).den = 1) (k j : ℕ) :
    ((PowerSeries.coeff j (padicSeries A ^ k) : ℤ_[2]) : ℚ_[2]) =
      ((PowerSeries.coeff j (A ^ k) : ℚ) : ℚ_[2]) := by
  change PadicInt.Coe.ringHom (PowerSeries.coeff j (padicSeries A ^ k)) =
    (Rat.castHom ℚ_[2]) (PowerSeries.coeff j (A ^ k))
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
    map_pow (PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])),
    map_pow (PowerSeries.map (Rat.castHom ℚ_[2])), map_padicSeries_toField A h]

theorem reduce_coeff_padicSeries_pow (A : PowerSeries ℚ) (k j : ℕ) :
    PadicInt.toZMod (PowerSeries.coeff j (padicSeries A ^ k)) =
      PowerSeries.coeff j ((PowerSeries.map PadicInt.toZMod (padicSeries A)) ^ k) := by
  rw [← PowerSeries.coeff_map, map_pow]

end

end A319940Even_H2

/-
This draft follows the verified scalar-valuation, Frobenius, and denominator
lemmas, plus the 2-adic coefficient bridge. It is assembled after those modules.
-/

namespace A319940Even_H2

open PowerSeries

local instance EvenParityAssemblyDraftPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem normalized_weight_integral (n k : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) :
    0 ≤ padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ)) := by
  simpa only [Nat.add_sub_cancel] using
    (exp_weight_integral_at_two (n := n) (k := k + 1) hn (by omega) hv)

noncomputable def liftedNormalizedExp (n : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) (A : PowerSeries ℚ) : PowerSeries ℤ_[2] :=
  mk fun m =>
    ∑ k ∈ Finset.range m,
      (((-1 : ℤ_[2]) ^ (k + 1)) *
        padicLift ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
          (normalized_weight_integral n k hn hv)) *
        coeff m (padicSeries A ^ (k + 1))

theorem residue_coeff_liftedNormalizedExp (n : ℕ) (hn : 2 < n) (he : Even n)
    (A : PowerSeries ℚ)
    (hprev : ∀ j : ℕ, 2 < j → j < n → (coeff j A).num % 2 = 0) :
    PadicInt.toZMod (coeff n
      (liftedNormalizedExp n (by omega) (valuation_two_positive_of_even (by omega) he) A)) =
    ((coeff n A).num : ZMod 2) := by
  classical
  have hn0 : 0 < n := by omega
  have hv := valuation_two_positive_of_even hn0 he
  have hminus : (-1 : ZMod 2) = 1 := by decide
  rw [liftedNormalizedExp, coeff_mk, map_sum, Finset.sum_eq_single 0]
  · have hLift :
        padicLift ((n : ℚ) ^ (0 : ℕ) / ((0 + 1 : ℕ).factorial : ℚ))
          (normalized_weight_integral n 0 hn0 hv) = 1 := by
        apply Subtype.ext
        norm_num [padicLift]
    rw [map_mul, map_mul, hLift, map_one, mul_one]
    simp [hminus]
  · intro k hk hk0
    rw [map_mul, map_mul, reduce_coeff_padicSeries_pow]
    by_cases hw : 0 < padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
    · rw [toZMod_padicLift_eq_zero hw, mul_zero, zero_mul]
    · have hzero : padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ)) = 0 :=
        le_antisymm (le_of_not_gt hw) (normalized_weight_integral n k hn0 hv)
      have hs : padicValRat 2 ((n : ℚ) ^ ((k + 1) - 1) / ((k + 1).factorial : ℚ)) = 0 := by
        simpa only [Nat.add_sub_cancel] using hzero
      obtain ⟨hvone, r, hr⟩ :=
        exp_weight_nonzero_mod_two_only_at_powers (n := n) (k := k + 1) hn0 (by omega) hv hs
      have hr0 : 0 < r := by
        by_contra! h
        have h0 : r = 0 := by omega
        simp [h0] at hr
        omega
      apply mul_eq_zero_of_right
      rw [hr]
      apply coeff_two_power_eq_zero_of_mod_four_two _ hr0 hn
        (mod_four_eq_two_of_even_valuation_one hn0 he hvone)
      intro j hj hjn
      rw [coeff_map_padicSeries_toZMod, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_iff_emod_eq_zero.mpr (hprev j hj hjn)
  · intro h
    exact (h (Finset.mem_range.mpr hn0)).elim

theorem map_liftedNormalizedExp_toField (n : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) (hInt : ∀ j, (coeff j A).den = 1) :
    PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])
        (liftedNormalizedExp n hn hv A) =
      PowerSeries.map (Rat.castHom ℚ_[2]) (normalizedExpPS n A) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_map, coeff_map, liftedNormalizedExp, coeff_mk, map_sum]
  by_cases hm : m = 0
  · subst m
    simp only [Finset.range_zero, Finset.sum_empty, coeff_zero_eq_constantCoeff,
      normalizedExpPS_constantCoeff _ _ hA, map_zero]
  · rw [coeff_normalizedExpPS n hn A hA (Nat.pos_of_ne_zero hm), map_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [map_mul, map_mul, map_pow, map_neg, map_one]
    change (-1 : ℚ_[2]) ^ (k + 1) *
        (((padicLift ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
          (normalized_weight_integral n k hn hv)) : ℤ_[2]) : ℚ_[2]) *
        ((coeff m (padicSeries A ^ (k + 1)) : ℤ_[2]) : ℚ_[2]) =
      (Rat.castHom ℚ_[2])
        ((((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
          coeff m (A ^ (k + 1)))
    rw [coe_padicLift, coe_coeff_padicSeries_pow A hInt]
    change _ = (((((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
      coeff m (A ^ (k + 1)) : ℚ) : ℚ_[2])
    push_cast
    ring

theorem exact_even_row (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) (hInt : ∀ j, (coeff j A).den = 1)
    (n : ℕ) (hn : 2 < n) (he : Even n)
    (hprev : ∀ j : ℕ, 2 < j → j < n → (coeff j A).num % 2 = 0)
    (hrow : coeff n
      (subst (C (-(n : ℚ)) * A) (exp ℚ) * (denominatorPS ℚ n)⁻¹) = 0) :
    (coeff n A).num % 2 = 0 := by
  have hn0 : 0 < n := by omega
  have hv := valuation_two_positive_of_even hn0 he
  let B := liftedNormalizedExp n hn0 hv A
  let Q := denominatorInvPS ℤ_[2] n
  let f : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom
  let g : ℚ →+* ℚ_[2] := Rat.castHom ℚ_[2]
  have hmap :
      PowerSeries.map f ((1 + C (n : ℤ_[2]) * B) * Q) =
        PowerSeries.map g ((1 + C (n : ℚ) * normalizedExpPS n A) *
          denominatorInvPS ℚ n) := by
    simp only [map_mul, map_add, map_one, map_natCast,
      B, Q, f, g, map_liftedNormalizedExp_toField n hn0 hv A hA hInt,
      map_denominatorInvPS]
  have hrow' :
      coeff n ((1 + C (n : ℚ) * normalizedExpPS n A) * denominatorInvPS ℚ n) = 0 := by
    rw [normalizedExpPS_reconstruct n hn0 A, denominatorInvPS_eq_inv]
    exact hrow
  have hprod : coeff n ((1 + C (n : ℤ_[2]) * B) * Q) = 0 := by
    have hc := congrArg (fun F : PowerSeries ℚ_[2] => coeff n F) hmap
    change coeff n (PowerSeries.map f ((1 + C (n : ℤ_[2]) * B) * Q)) =
      coeff n (PowerSeries.map g ((1 + C (n : ℚ) * normalizedExpPS n A) *
        denominatorInvPS ℚ n)) at hc
    rw [coeff_map, coeff_map, hrow', map_zero] at hc
    apply Subtype.ext
    change f (coeff n ((1 + C (n : ℤ_[2]) * B) * Q)) = f 0
    rw [map_zero]
    exact hc
  obtain ⟨D, hD⟩ := denominator_inverse_sub_one_dvd ℤ_[2] n
  have hEvenCast : PadicInt.toZMod (n : ℤ_[2]) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp he
  have hzero := coeff_residue_zero_of_product PadicInt.toZMod hn0 hn0 B Q D
    (by simpa only [Q] using hD) hEvenCast hprod
  have hres := residue_coeff_liftedNormalizedExp n hn he A hprev
  change PadicInt.toZMod (coeff n B) = ((coeff n A).num : ZMod 2) at hres
  have hz : ((coeff n A).num : ZMod 2) = 0 := hres.symm.trans hzero
  exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)


end A319940Even_H2

theorem OMAX_R1.h2_holds : OMAX_R1.H2 := by
  intro A hA hInt n hn he hprev
  exact A319940Even_H2.exact_even_row A hA.1 hInt n hn he hprev (hA.2 n (by omega))


-- Step oeis-a319940.R1.H3: hypothesis H3 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: the rows are turned into an integer recursion (`c`, counting pointer structures reachable from a
-- root; `lemma1` is the identity linking it to the row series). Modulo 2 the recursion gives the odd-row
-- parity directly (`star0`, `star1`, `odd_even`).

open PowerSeries Finset

namespace A319940_H3

/-- the row series `exp(-t A) / (1 - t x)^t`, written exactly as in the board statement -/
noncomputable def F (A : PowerSeries ℚ) (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C (-(t : ℚ)) * A) (PowerSeries.exp ℚ) *
    ((1 - PowerSeries.C (t : ℚ) * PowerSeries.X) ^ t)⁻¹

theorem inv_one_sub (r : ℚ) :
    ((1 : PowerSeries ℚ) - C r * X)⁻¹ = PowerSeries.mk (fun j => r ^ j) := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C r * X) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hP]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]

theorem deriv_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) :
    derivative ℚ (F A t) =
      F A t * (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹) := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ≠ 0 := by simp
  have hPt : constantCoeff (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t) ≠ 0 := by simp
  have hE : derivative ℚ ((exp ℚ).subst (C (-(t : ℚ)) * A)) =
      (exp ℚ).subst (C (-(t : ℚ)) * A) * derivative ℚ (C (-(t : ℚ)) * A) := by
    rw [derivative_subst hg, derivative_exp]
  have hdP : derivative ℚ ((1 : PowerSeries ℚ) - C (t : ℚ) * X) = - C (t : ℚ) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hQ : (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t)⁻¹ * ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ (t - 1)
      = ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hP, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    exact PowerSeries.inv_mul_cancel _ hPt
  have hC2 : (C ((t : ℚ) ^ 2) : PowerSeries ℚ) = C (t : ℚ) * C (t : ℚ) := by
    rw [← map_mul, pow_two]
  have hCt : ((t : ℕ) : PowerSeries ℚ) = C (t : ℚ) := by simp
  unfold F
  rw [Derivation.leibniz, hE, derivative_inv', derivative_pow, hdP, ← hQ, hC2, hCt]
  simp only [smul_eq_mul]
  ring

theorem coeff_G (A : PowerSeries ℚ) (t j : ℕ) :
    coeff j (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹)
      = (t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t := by
  rw [inv_one_sub, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_mk]
  ring

/-- identity (3): `u e_u = Σ_{j<u} (t^(j+2) - (j+1) a_(j+1) t) e_(u-1-j)` -/
theorem deriv_rec (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) (u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  cases u with
  | zero => simp
  | succ v =>
    have h := congrArg (coeff v) (deriv_F A hA0 t ht)
    rw [coeff_derivative, mul_comm (F A t), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [coeff_G] at h
    rw [mul_comm]
    push_cast
    rw [h]

theorem coeff_zero_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) :
    coeff 0 (F A t) = 1 := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : constantCoeff ((exp ℚ).subst (C (-(t : ℚ)) * A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hA0, zero_pow hd]
  unfold F
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, map_pow, h1]
  simp

/-- the stack recursion: `c a m k d` = signed number of ways `k` pending pointers, with `d` vertices
already discovered, discover exactly `m` new vertices -/
def c (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | m, 0, _ => if m = 0 then 1 else 0
  | m, k + 1, d =>
      (d : ℤ) * c a m k d
      + ∑ j : Fin m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j : Fin m, ((j : ℕ) + 1 : ℤ) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)
termination_by m k _ => (m, k)

theorem c_zero (a : ℕ → ℤ) (m d : ℕ) : c a m 0 d = if m = 0 then 1 else 0 := by
  rw [c]

theorem c_succ (a : ℕ → ℤ) (m k d : ℕ) :
    c a m (k + 1) d = (d : ℤ) * c a m k d
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j) := by
  rw [c, Fin.sum_univ_eq_sum_range (fun j => c a (m - 1 - j) (k + 2 + j) (d + 1 + j)) m,
    Fin.sum_univ_eq_sum_range
      (fun j => ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)) m]

theorem tri_swap (u : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- Lemma 1 in stack form -/
theorem lemma1 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (t : ℕ) (ht : 0 < t) :
    ∀ u s k, s + u = t →
      ∑ i ∈ range (u + 1), (c a i k s : ℚ) * coeff (u - i) (F A t)
        = (t : ℚ) ^ k * coeff u (F A t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
    intro s k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ k ihk =>
      intro hs
      have h1 := ihk hs
      have e1 : ∀ i, (c a i (k + 1) s : ℚ) * coeff (u - i) (F A t)
          = (s : ℚ) * ((c a i k s : ℚ) * coeff (u - i) (F A t))
            + ∑ j ∈ range i,
                (c a (i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ) * coeff (u - i) (F A t)
            - ∑ j ∈ range i, (((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * (c a (i - 1 - j) (k + 1) (s + 1 + j) : ℚ)) * coeff (u - i) (F A t) := by
        intro i
        rw [c_succ]
        push_cast
        rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, tri_swap, tri_swap]
      have i2 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (c a (j + 1 + i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ)
              * coeff (u - (j + 1 + i)) (F A t)
            = (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 2 + j) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
      have i3 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (((j : ℚ) + 1) * (a (j + 1) : ℚ)
              * (c a (j + 1 + i - 1 - j) (k + 1) (s + 1 + j) : ℚ))
              * coeff (u - (j + 1 + i)) (F A t)
            = ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 1) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3]
      have hd := deriv_rec A hA0 t ht u
      have htq : (t : ℚ) = (s : ℚ) + (u : ℚ) := by
        rw [← hs]; push_cast; ring
      have key : (t : ℚ) ^ k * ((u : ℚ) * coeff u (F A t))
          = ∑ j ∈ range u, (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t)
            - ∑ j ∈ range u, ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ha]
        ring
      linear_combination (-1 : ℚ) * key - (t : ℚ) ^ k * coeff u (F A t) * htq

/-- rows give `c a m (k+1) 0 = 0` -/
theorem c_at_zero (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) :
    ∀ m k, c a m (k + 1) 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [c_succ]
      simp
    · have h := lemma1 A hA0 a ha m hm m 0 (k + 1) (by omega)
      rw [hrow m hm, mul_zero, Finset.sum_range_succ] at h
      have hz : ∑ i ∈ range m, (c a i (k + 1) 0 : ℚ) * coeff (m - i) (F A m) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [ih i (Finset.mem_range.mp hi) k]
        simp
      rw [hz, zero_add, Nat.sub_self, coeff_zero_F A hA0, mul_one] at h
      exact_mod_cast h

theorem cz_succ (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a m (k + 1) d : ℤ) : ZMod 2) = (d : ZMod 2) * ((c a m k d : ℤ) : ZMod 2)
      + ∑ j ∈ range m, ((c a (m - 1 - j) (k + 2 + j) (d + 1 + j) : ℤ) : ZMod 2)
      - ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 2) := by
  rw [c_succ]
  push_cast
  rfl

theorem cz_shift (a : ℕ → ℤ) :
    ∀ m k d, ((c a m k (d + 2) : ℤ) : ZMod 2) = ((c a m k d : ℤ) : ZMod 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro k
    induction k with
    | zero =>
      intro d
      rw [c_zero, c_zero]
    | succ k ihk =>
      intro d
      have e2 : ((d + 2 : ℕ) : ZMod 2) = (d : ZMod 2) := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, add_zero]
      rw [cz_succ, cz_succ, ihk d, e2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring]
        exact ihm (m - 1 - j) (by omega) (k + 2 + j) (d + 1 + j)
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring,
          ihm (m - 1 - j) (by omega) (k + 1) (d + 1 + j)]

theorem cz_even (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k q : ℕ) :
    ((c a m (k + 1) (2 * q) : ℤ) : ZMod 2) = 0 := by
  induction q with
  | zero => simp [hzero]
  | succ q ih => rw [show 2 * (q + 1) = 2 * q + 2 by ring, cz_shift, ih]

theorem cz_odd (a : ℕ → ℤ) (m k q : ℕ) :
    ((c a m k (2 * q + 1) : ℤ) : ZMod 2) = ((c a m k 1 : ℤ) : ZMod 2) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 2 by ring, cz_shift, ih]

theorem star1 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m : ℕ) :
    ((c a m (1 + 1) 1 : ℤ) : ZMod 2) = ((c a m 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
  rw [cz_succ]
  have hS1 : ∑ j ∈ range m, ((c a (m - 1 - j) (1 + 2 + j) (1 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hno : ¬ Odd j := by
        rw [Nat.not_odd_iff_even]
        exact ⟨q, by omega⟩
      rw [if_neg hno, show 1 + 1 + j = 2 * (q + 1) by omega,
        show 1 + 2 + j = (2 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
    · have hod : Odd j := ⟨q, hq⟩
      rw [if_pos hod, show 1 + 1 + j = 2 * (q + 1) + 1 by omega, cz_odd,
        show 1 + 2 + j = 3 + j by omega]
  have hS2 : ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (1 + 1) (1 + 1 + j) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · rw [show 1 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
    · have hj0 : ((j : ZMod 2) + 1) = 0 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination ((q : ZMod 2) + 1) * h2
      rw [hj0, zero_mul, zero_mul]
  rw [hS1, hS2]
  simp

theorem star0 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
  have h := cz_succ a n 0 0
  rw [hzero n 0] at h
  have hS1 : ∑ j ∈ range n, ((c a (n - 1 - j) (0 + 2 + j) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      rw [if_pos hev, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd,
        show 0 + 2 + j = 2 + j by omega]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega,
        show 0 + 2 + j = (1 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
  have hS2 : ∑ j ∈ range n, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) (0 + 1) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      have hj1 : ((j : ZMod 2) + 1) = 1 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination (q : ZMod 2) * h2
      rw [if_pos hev, hj1, one_mul, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
  rw [hS1, hS2, Int.cast_zero, Nat.cast_zero, zero_mul, zero_add] at h
  exact sub_eq_zero.mp h.symm

theorem a_one (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) : a 1 = 1 := by
  have h := deriv_rec A hA0 1 (by norm_num) 1
  rw [hrow 1 (by norm_num), Finset.sum_range_one] at h
  norm_num [coeff_zero_F A hA0, ha] at h
  have h' : (a 1 : ℚ) = 1 := by linarith
  exact_mod_cast h'

/-- the odd-row parity step, in terms of the integer sequence `a` -/
theorem odd_even (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0)
    (n : ℕ) (hn : 2 < n) (hodd : Odd n)
    (hprev : ∀ j, 2 < j → j < n → ((a j : ℤ) : ZMod 2) = 0) :
    ((a n : ℤ) : ZMod 2) = 0 := by
  have hzero := c_at_zero A hA0 a ha hrow
  have ha1 : a 1 = 1 := a_one A hA0 a ha hrow
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h00 : Even 0 := ⟨0, rfl⟩
  have hev' : Even n' := by
    rcases hodd with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have h0 := star0 a hzero (n' + 1)
  have h1 : ((c a n' 2 1 : ℤ) : ZMod 2) = ((c a n' 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) :=
    star1 a hzero n'
  have hL : ∑ j ∈ range (n' + 1),
        (if Even j then ((c a (n' + 1 - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ']
    have hS : ∑ j ∈ range n', (if Even (j + 1)
          then ((c a (n' + 1 - 1 - (j + 1)) (2 + (j + 1)) 1 : ℤ) : ZMod 2) else 0)
        = ∑ j ∈ range n',
            (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [show n' + 1 - 1 - (j + 1) = n' - 1 - j by omega, show 2 + (j + 1) = 3 + j by omega]
      by_cases hj : Odd j
      · have hj1 : Even (j + 1) := by
          rcases hj with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩
        rw [if_pos hj, if_pos hj1]
      · have hj1 : ¬ Even (j + 1) := by
          intro he
          apply hj
          rcases he with ⟨q, hq⟩
          exact ⟨q - 1, by omega⟩
        rw [if_neg hj, if_neg hj1]
    have ht0 : (if Even 0 then ((c a (n' + 1 - 1 - 0) (2 + 0) 1 : ℤ) : ZMod 2) else 0)
        = ((c a n' 2 1 : ℤ) : ZMod 2) := by
      rw [if_pos h00]
      rfl
    rw [hS, ht0, h1]
    have h2 := CharTwo.add_self_eq_zero
      (∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0))
    linear_combination h2
  have hc01 : c a 0 1 1 = 1 := by
    rw [c_succ, c_zero]
    simp
  have hR : ∑ j ∈ range (n' + 1), (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n' + 1 - 1 - j) 1 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) + ((a (n' + 1) : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · have e1 : a (0 + 1) = 1 := ha1
      rw [if_pos h00, if_pos hev', e1, show n' + 1 - 1 - 0 = n' from rfl,
        show n' + 1 - 1 - n' = 0 by omega, hc01]
      push_cast
      ring
    · intro j hj hj0
      by_cases hje : Even j
      · have hjn := Finset.mem_range.mp hj
        rw [if_pos hje]
        rcases hje with ⟨q, hq⟩
        rw [hprev (j + 1) (by omega) (by omega), zero_mul]
      · rw [if_neg hje]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  rw [hL, hR] at h0
  linear_combination (-1 : ZMod 2) * h0

/-- H3 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H3_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Odd n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0 := by
  intro A hA hden n hn hodd hprev
  obtain ⟨hA0, hrows⟩ := hA
  have ha : ∀ j, PowerSeries.coeff j A = (((PowerSeries.coeff j A).num : ℤ) : ℚ) :=
    fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm
  have hrow : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (F A n) = 0 := fun n hn => hrows n hn
  have hz := odd_even A hA0 (fun j => (PowerSeries.coeff j A).num) ha hrow n hn hodd (by
    intro j h2 hjn
    have h := hprev j h2 hjn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero h))
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)

end A319940_H3

theorem OMAX_R1.h3_holds : OMAX_R1.H3 := by
  exact A319940_H3.H3_holds


-- Step oeis-a319940.R1.H4: hypothesis H4 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: the rows are turned into an integer recursion (`c`, counting pointer structures reachable from a
-- root; `lemma1` links it to the row series). Reduced modulo 4, the recursion gives
-- a (2p+3) = 2 * c (2p) 1 1 for every p (`main4`), and c (2^(k+1) - 2) 1 1 is odd (`gamma_pow`).

open PowerSeries Finset

namespace A319940_H4

/-- the row series `exp(-t A) / (1 - t x)^t`, written exactly as in the board statement -/
noncomputable def F (A : PowerSeries ℚ) (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C (-(t : ℚ)) * A) (PowerSeries.exp ℚ) *
    ((1 - PowerSeries.C (t : ℚ) * PowerSeries.X) ^ t)⁻¹

theorem inv_one_sub (r : ℚ) :
    ((1 : PowerSeries ℚ) - C r * X)⁻¹ = PowerSeries.mk (fun j => r ^ j) := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C r * X) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hP]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]

theorem deriv_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) :
    derivative ℚ (F A t) =
      F A t * (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹) := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ≠ 0 := by simp
  have hPt : constantCoeff (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t) ≠ 0 := by simp
  have hE : derivative ℚ ((exp ℚ).subst (C (-(t : ℚ)) * A)) =
      (exp ℚ).subst (C (-(t : ℚ)) * A) * derivative ℚ (C (-(t : ℚ)) * A) := by
    rw [derivative_subst hg, derivative_exp]
  have hdP : derivative ℚ ((1 : PowerSeries ℚ) - C (t : ℚ) * X) = - C (t : ℚ) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hQ : (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t)⁻¹ * ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ (t - 1)
      = ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hP, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    exact PowerSeries.inv_mul_cancel _ hPt
  have hC2 : (C ((t : ℚ) ^ 2) : PowerSeries ℚ) = C (t : ℚ) * C (t : ℚ) := by
    rw [← map_mul, pow_two]
  have hCt : ((t : ℕ) : PowerSeries ℚ) = C (t : ℚ) := by simp
  unfold F
  rw [Derivation.leibniz, hE, derivative_inv', derivative_pow, hdP, ← hQ, hC2, hCt]
  simp only [smul_eq_mul]
  ring

theorem coeff_G (A : PowerSeries ℚ) (t j : ℕ) :
    coeff j (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹)
      = (t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t := by
  rw [inv_one_sub, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_mk]
  ring

/-- identity (3): `u e_u = Σ_{j<u} (t^(j+2) - (j+1) a_(j+1) t) e_(u-1-j)` -/
theorem deriv_rec (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) (u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  cases u with
  | zero => simp
  | succ v =>
    have h := congrArg (coeff v) (deriv_F A hA0 t ht)
    rw [coeff_derivative, mul_comm (F A t), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [coeff_G] at h
    rw [mul_comm]
    push_cast
    rw [h]

theorem coeff_zero_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) :
    coeff 0 (F A t) = 1 := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : constantCoeff ((exp ℚ).subst (C (-(t : ℚ)) * A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hA0, zero_pow hd]
  unfold F
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, map_pow, h1]
  simp

/-- the stack recursion: `c a m k d` = signed number of ways `k` pending pointers, with `d` vertices
already discovered, discover exactly `m` new vertices -/
def c (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | m, 0, _ => if m = 0 then 1 else 0
  | m, k + 1, d =>
      (d : ℤ) * c a m k d
      + ∑ j : Fin m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j : Fin m, ((j : ℕ) + 1 : ℤ) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)
termination_by m k _ => (m, k)

theorem c_zero (a : ℕ → ℤ) (m d : ℕ) : c a m 0 d = if m = 0 then 1 else 0 := by
  rw [c]

theorem c_succ (a : ℕ → ℤ) (m k d : ℕ) :
    c a m (k + 1) d = (d : ℤ) * c a m k d
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j) := by
  rw [c, Fin.sum_univ_eq_sum_range (fun j => c a (m - 1 - j) (k + 2 + j) (d + 1 + j)) m,
    Fin.sum_univ_eq_sum_range
      (fun j => ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)) m]

theorem tri_swap (u : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- Lemma 1 in stack form -/
theorem lemma1 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (t : ℕ) (ht : 0 < t) :
    ∀ u s k, s + u = t →
      ∑ i ∈ range (u + 1), (c a i k s : ℚ) * coeff (u - i) (F A t)
        = (t : ℚ) ^ k * coeff u (F A t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
    intro s k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ k ihk =>
      intro hs
      have h1 := ihk hs
      have e1 : ∀ i, (c a i (k + 1) s : ℚ) * coeff (u - i) (F A t)
          = (s : ℚ) * ((c a i k s : ℚ) * coeff (u - i) (F A t))
            + ∑ j ∈ range i,
                (c a (i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ) * coeff (u - i) (F A t)
            - ∑ j ∈ range i, (((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * (c a (i - 1 - j) (k + 1) (s + 1 + j) : ℚ)) * coeff (u - i) (F A t) := by
        intro i
        rw [c_succ]
        push_cast
        rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, tri_swap, tri_swap]
      have i2 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (c a (j + 1 + i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ)
              * coeff (u - (j + 1 + i)) (F A t)
            = (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 2 + j) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
      have i3 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (((j : ℚ) + 1) * (a (j + 1) : ℚ)
              * (c a (j + 1 + i - 1 - j) (k + 1) (s + 1 + j) : ℚ))
              * coeff (u - (j + 1 + i)) (F A t)
            = ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 1) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3]
      have hd := deriv_rec A hA0 t ht u
      have htq : (t : ℚ) = (s : ℚ) + (u : ℚ) := by
        rw [← hs]; push_cast; ring
      have key : (t : ℚ) ^ k * ((u : ℚ) * coeff u (F A t))
          = ∑ j ∈ range u, (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t)
            - ∑ j ∈ range u, ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ha]
        ring
      linear_combination (-1 : ℚ) * key - (t : ℚ) ^ k * coeff u (F A t) * htq

/-- rows give `c a m (k+1) 0 = 0` -/
theorem c_at_zero (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) :
    ∀ m k, c a m (k + 1) 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [c_succ]
      simp
    · have h := lemma1 A hA0 a ha m hm m 0 (k + 1) (by omega)
      rw [hrow m hm, mul_zero, Finset.sum_range_succ] at h
      have hz : ∑ i ∈ range m, (c a i (k + 1) 0 : ℚ) * coeff (m - i) (F A m) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [ih i (Finset.mem_range.mp hi) k]
        simp
      rw [hz, zero_add, Nat.sub_self, coeff_zero_F A hA0, mul_one] at h
      exact_mod_cast h

theorem cz_succ (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a m (k + 1) d : ℤ) : ZMod 2) = (d : ZMod 2) * ((c a m k d : ℤ) : ZMod 2)
      + ∑ j ∈ range m, ((c a (m - 1 - j) (k + 2 + j) (d + 1 + j) : ℤ) : ZMod 2)
      - ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 2) := by
  rw [c_succ]
  push_cast
  rfl

theorem cz_shift (a : ℕ → ℤ) :
    ∀ m k d, ((c a m k (d + 2) : ℤ) : ZMod 2) = ((c a m k d : ℤ) : ZMod 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro k
    induction k with
    | zero =>
      intro d
      rw [c_zero, c_zero]
    | succ k ihk =>
      intro d
      have e2 : ((d + 2 : ℕ) : ZMod 2) = (d : ZMod 2) := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, add_zero]
      rw [cz_succ, cz_succ, ihk d, e2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring]
        exact ihm (m - 1 - j) (by omega) (k + 2 + j) (d + 1 + j)
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring,
          ihm (m - 1 - j) (by omega) (k + 1) (d + 1 + j)]

theorem cz_even (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k q : ℕ) :
    ((c a m (k + 1) (2 * q) : ℤ) : ZMod 2) = 0 := by
  induction q with
  | zero => simp [hzero]
  | succ q ih => rw [show 2 * (q + 1) = 2 * q + 2 by ring, cz_shift, ih]

theorem cz_odd (a : ℕ → ℤ) (m k q : ℕ) :
    ((c a m k (2 * q + 1) : ℤ) : ZMod 2) = ((c a m k 1 : ℤ) : ZMod 2) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 2 by ring, cz_shift, ih]

theorem star1 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m : ℕ) :
    ((c a m (1 + 1) 1 : ℤ) : ZMod 2) = ((c a m 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
  rw [cz_succ]
  have hS1 : ∑ j ∈ range m, ((c a (m - 1 - j) (1 + 2 + j) (1 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hno : ¬ Odd j := by
        rw [Nat.not_odd_iff_even]
        exact ⟨q, by omega⟩
      rw [if_neg hno, show 1 + 1 + j = 2 * (q + 1) by omega,
        show 1 + 2 + j = (2 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
    · have hod : Odd j := ⟨q, hq⟩
      rw [if_pos hod, show 1 + 1 + j = 2 * (q + 1) + 1 by omega, cz_odd,
        show 1 + 2 + j = 3 + j by omega]
  have hS2 : ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (1 + 1) (1 + 1 + j) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · rw [show 1 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
    · have hj0 : ((j : ZMod 2) + 1) = 0 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination ((q : ZMod 2) + 1) * h2
      rw [hj0, zero_mul, zero_mul]
  rw [hS1, hS2]
  simp

theorem star0 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
  have h := cz_succ a n 0 0
  rw [hzero n 0] at h
  have hS1 : ∑ j ∈ range n, ((c a (n - 1 - j) (0 + 2 + j) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      rw [if_pos hev, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd,
        show 0 + 2 + j = 2 + j by omega]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega,
        show 0 + 2 + j = (1 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
  have hS2 : ∑ j ∈ range n, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) (0 + 1) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      have hj1 : ((j : ZMod 2) + 1) = 1 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination (q : ZMod 2) * h2
      rw [if_pos hev, hj1, one_mul, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
  rw [hS1, hS2, Int.cast_zero, Nat.cast_zero, zero_mul, zero_add] at h
  exact sub_eq_zero.mp h.symm

theorem a_one (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) : a 1 = 1 := by
  have h := deriv_rec A hA0 1 (by norm_num) 1
  rw [hrow 1 (by norm_num), Finset.sum_range_one] at h
  norm_num [coeff_zero_F A hA0, ha] at h
  have h' : (a 1 : ℚ) = 1 := by linarith
  exact_mod_cast h'

/-- the odd-row parity step, in terms of the integer sequence `a` -/
theorem odd_even (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0)
    (n : ℕ) (hn : 2 < n) (hodd : Odd n)
    (hprev : ∀ j, 2 < j → j < n → ((a j : ℤ) : ZMod 2) = 0) :
    ((a n : ℤ) : ZMod 2) = 0 := by
  have hzero := c_at_zero A hA0 a ha hrow
  have ha1 : a 1 = 1 := a_one A hA0 a ha hrow
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h00 : Even 0 := ⟨0, rfl⟩
  have hev' : Even n' := by
    rcases hodd with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have h0 := star0 a hzero (n' + 1)
  have h1 : ((c a n' 2 1 : ℤ) : ZMod 2) = ((c a n' 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) :=
    star1 a hzero n'
  have hL : ∑ j ∈ range (n' + 1),
        (if Even j then ((c a (n' + 1 - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ']
    have hS : ∑ j ∈ range n', (if Even (j + 1)
          then ((c a (n' + 1 - 1 - (j + 1)) (2 + (j + 1)) 1 : ℤ) : ZMod 2) else 0)
        = ∑ j ∈ range n',
            (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [show n' + 1 - 1 - (j + 1) = n' - 1 - j by omega, show 2 + (j + 1) = 3 + j by omega]
      by_cases hj : Odd j
      · have hj1 : Even (j + 1) := by
          rcases hj with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩
        rw [if_pos hj, if_pos hj1]
      · have hj1 : ¬ Even (j + 1) := by
          intro he
          apply hj
          rcases he with ⟨q, hq⟩
          exact ⟨q - 1, by omega⟩
        rw [if_neg hj, if_neg hj1]
    have ht0 : (if Even 0 then ((c a (n' + 1 - 1 - 0) (2 + 0) 1 : ℤ) : ZMod 2) else 0)
        = ((c a n' 2 1 : ℤ) : ZMod 2) := by
      rw [if_pos h00]
      rfl
    rw [hS, ht0, h1]
    have h2 := CharTwo.add_self_eq_zero
      (∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0))
    linear_combination h2
  have hc01 : c a 0 1 1 = 1 := by
    rw [c_succ, c_zero]
    simp
  have hR : ∑ j ∈ range (n' + 1), (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n' + 1 - 1 - j) 1 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) + ((a (n' + 1) : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · have e1 : a (0 + 1) = 1 := ha1
      rw [if_pos h00, if_pos hev', e1, show n' + 1 - 1 - 0 = n' from rfl,
        show n' + 1 - 1 - n' = 0 by omega, hc01]
      push_cast
      ring
    · intro j hj hj0
      by_cases hje : Even j
      · have hjn := Finset.mem_range.mp hj
        rw [if_pos hje]
        rcases hje with ⟨q, hq⟩
        rw [hprev (j + 1) (by omega) (by omega), zero_mul]
      · rw [if_neg hje]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  rw [hL, hR] at h0
  linear_combination (-1 : ZMod 2) * h0

/-- H3 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H3_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Odd n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0 := by
  intro A hA hden n hn hodd hprev
  obtain ⟨hA0, hrows⟩ := hA
  have ha : ∀ j, PowerSeries.coeff j A = (((PowerSeries.coeff j A).num : ℤ) : ℚ) :=
    fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm
  have hrow : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (F A n) = 0 := fun n hn => hrows n hn
  have hz := odd_even A hA0 (fun j => (PowerSeries.coeff j A).num) ha hrow n hn hodd (by
    intro j h2 hjn
    have h := hprev j h2 hjn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero h))
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)

/-! ### Extra lemmas for the residue modulo 4 -/

theorem tri_swapZ (u : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- composition: `l` pointers first, then `k` more -/
theorem comp (a : ℕ → ℤ) :
    ∀ m l k d, c a m (k + l) d = ∑ i ∈ range (m + 1), c a i l d * c a (m - i) k (d + i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro l
    induction l with
    | zero =>
      intro k d
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ l ihl =>
      intro k d
      have e1 : ∀ i, c a i (l + 1) d * c a (m - i) k (d + i)
          = (d : ℤ) * (c a i l d * c a (m - i) k (d + i))
            + ∑ j ∈ range i, c a (i - 1 - j) (l + 2 + j) (d + 1 + j) * c a (m - i) k (d + i)
            - ∑ j ∈ range i, (((j : ℤ) + 1) * a (j + 1) * c a (i - 1 - j) (l + 1) (d + 1 + j))
                * c a (m - i) k (d + i) := by
        intro i
        rw [c_succ, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← ihl k d,
        tri_swapZ, tri_swapZ]
      have i2 : ∀ j ∈ range m, ∑ i ∈ range (m - j),
            c a (j + 1 + i - 1 - j) (l + 2 + j) (d + 1 + j)
              * c a (m - (j + 1 + i)) k (d + (j + 1 + i))
            = c a (m - 1 - j) (k + l + 2 + j) (d + 1 + j) := by
        intro j hj
        have hj' : j < m := Finset.mem_range.mp hj
        have h := ihm (m - 1 - j) (by omega) (l + 2 + j) k (d + 1 + j)
        rw [show k + l + 2 + j = k + (l + 2 + j) by ring, h,
          show m - j = m - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < m - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show m - (j + 1 + i) = m - 1 - j - i by omega,
          show d + (j + 1 + i) = d + 1 + j + i by ring]
      have i3 : ∀ j ∈ range m, ∑ i ∈ range (m - j),
            (((j : ℤ) + 1) * a (j + 1) * c a (j + 1 + i - 1 - j) (l + 1) (d + 1 + j))
              * c a (m - (j + 1 + i)) k (d + (j + 1 + i))
            = ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + l + 1) (d + 1 + j) := by
        intro j hj
        have hj' : j < m := Finset.mem_range.mp hj
        have h := ihm (m - 1 - j) (by omega) (l + 1) k (d + 1 + j)
        rw [show k + l + 1 = k + (l + 1) by ring, h,
          show m - j = m - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < m - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show m - (j + 1 + i) = m - 1 - j - i by omega,
          show d + (j + 1 + i) = d + 1 + j + i by ring]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3,
        show k + (l + 1) = k + l + 1 by ring, c_succ]

/-- the second-order form (S2) of the recursion -/
theorem c_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    c a (m + 1) (k + 1) d = (d : ℤ) * c a (m + 1) k d + 2 * c a m (k + 2) (d + 1)
      - ((d : ℤ) + 1) * c a m (k + 1) (d + 1)
      + ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 2) (d + 2 + j)
      - ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m - j) (k + 1) (d + 1 + j) := by
  have h1 := c_succ a (m + 1) k d
  have hsplit : ∑ j ∈ range (m + 1), c a (m + 1 - 1 - j) (k + 2 + j) (d + 1 + j)
      = ∑ j ∈ range m, c a (m + 1 - 1 - (j + 1)) (k + 2 + (j + 1)) (d + 1 + (j + 1))
        + c a (m + 1 - 1 - 0) (k + 2 + 0) (d + 1 + 0) := Finset.sum_range_succ' _ _
  have hs : ∑ j ∈ range m, c a (m + 1 - 1 - (j + 1)) (k + 2 + (j + 1)) (d + 1 + (j + 1))
      = ∑ j ∈ range m, c a (m - 1 - j) (k + 1 + 2 + j) (d + 1 + 1 + j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega,
      show k + 2 + (j + 1) = k + 1 + 2 + j by ring, show d + 1 + (j + 1) = d + 1 + 1 + j by ring]
  have ht : c a (m + 1 - 1 - 0) (k + 2 + 0) (d + 1 + 0) = c a m (k + 2) (d + 1) := rfl
  have hs3 : ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m + 1 - 1 - j) (k + 1) (d + 1 + j)
      = ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m - j) (k + 1) (d + 1 + j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show m + 1 - 1 - j = m - j by omega]
  rw [hsplit, hs, ht, hs3] at h1
  have h2 : c a m (k + 2) (d + 1) = ((d : ℤ) + 1) * c a m (k + 1) (d + 1)
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 1 + 2 + j) (d + 1 + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 2) (d + 2 + j) := by
    have h := c_succ a m (k + 1) (d + 1)
    push_cast at h
    exact h
  linear_combination h1 - h2

theorem a_two (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) : a 2 = 3 := by
  have ha1 := a_one A hA0 a ha hrow
  have h1 := deriv_rec A hA0 2 (by norm_num) 1
  have h2 := deriv_rec A hA0 2 (by norm_num) 2
  rw [hrow 2 (by norm_num)] at h2
  rw [Finset.sum_range_one] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  norm_num [coeff_zero_F A hA0, ha, ha1] at h1 h2
  have h' : (a 2 : ℚ) = 3 := by linarith
  exact_mod_cast h'

theorem bridge (x y : ℤ) (h : ((x : ℤ) : ZMod 2) = ((y : ℤ) : ZMod 2)) :
    (2 : ZMod 4) * ((x : ℤ) : ZMod 4) = 2 * ((y : ℤ) : ZMod 4) := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y 2).mp h
  obtain ⟨t, ht⟩ := h1
  have h4 : ((2 * x : ℤ) : ZMod 4) = ((2 * y : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨t, ?_⟩
    push_cast at ht ⊢
    linarith
  push_cast at h4
  exact h4

theorem bridge_mul (e x y : ℤ) (he : ((e : ℤ) : ZMod 2) = 0)
    (h : ((x : ℤ) : ZMod 2) = ((y : ℤ) : ZMod 2)) :
    ((e : ℤ) : ZMod 4) * ((x : ℤ) : ZMod 4) = ((e : ℤ) : ZMod 4) * ((y : ℤ) : ZMod 4) := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y 2).mp h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd e 2).mp he
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have h4 : ((e * x : ℤ) : ZMod 4) = ((e * y : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨s * t, ?_⟩
    push_cast at ht hs ⊢
    rw [hs]
    linear_combination (2 * s) * ht
  push_cast at h4
  exact h4

theorem two_even (e x : ℤ) (he : ((e : ℤ) : ZMod 2) = 0) (hx : ((x : ℤ) : ZMod 2) = 0) :
    ((e : ℤ) : ZMod 4) * ((x : ℤ) : ZMod 4) = 0 := by
  have h := bridge_mul e x 0 he (by rw [hx]; simp)
  rw [h]
  simp

theorem cz4_succ (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a m (k + 1) d : ℤ) : ZMod 4) = (d : ZMod 4) * ((c a m k d : ℤ) : ZMod 4)
      + ∑ j ∈ range m, ((c a (m - 1 - j) (k + 2 + j) (d + 1 + j) : ℤ) : ZMod 4)
      - ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 4) := by
  rw [c_succ]
  push_cast
  rfl

theorem cz4_shift (a : ℕ → ℤ) :
    ∀ m k d, ((c a m k (d + 4) : ℤ) : ZMod 4) = ((c a m k d : ℤ) : ZMod 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro k
    induction k with
    | zero =>
      intro d
      rw [c_zero, c_zero]
    | succ k ihk =>
      intro d
      have e4 : ((d + 4 : ℕ) : ZMod 4) = (d : ZMod 4) := by
        push_cast
        have h4 : (4 : ZMod 4) = 0 := by decide
        rw [h4, add_zero]
      rw [cz4_succ, cz4_succ, ihk d, e4]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 4 + 1 + j = d + 1 + j + 4 by ring]
        exact ihm (m - 1 - j) (by omega) (k + 2 + j) (d + 1 + j)
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 4 + 1 + j = d + 1 + j + 4 by ring,
          ihm (m - 1 - j) (by omega) (k + 1) (d + 1 + j)]

theorem c4_class0 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k q : ℕ) :
    ((c a m (k + 1) (4 * q) : ℤ) : ZMod 4) = 0 := by
  induction q with
  | zero => simp [hzero]
  | succ q ih => rw [show 4 * (q + 1) = 4 * q + 4 by ring, cz4_shift, ih]

theorem cz2_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a (m + 1) (k + 1) d : ℤ) : ZMod 2) = (d : ZMod 2) * ((c a (m + 1) k d : ℤ) : ZMod 2)
      - ((d : ZMod 2) + 1) * ((c a m (k + 1) (d + 1) : ℤ) : ZMod 2)
      + ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (k + 2) (d + 2 + j) : ℤ) : ZMod 2)
      - ∑ j ∈ range (m + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 2) := by
  rw [c_succ2]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination ((c a m (k + 2) (d + 1) : ℤ) : ZMod 2) * h2

theorem cz4_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a (m + 1) (k + 1) d : ℤ) : ZMod 4) = (d : ZMod 4) * ((c a (m + 1) k d : ℤ) : ZMod 4)
      + 2 * ((c a m (k + 2) (d + 1) : ℤ) : ZMod 4)
      - ((d : ZMod 4) + 1) * ((c a m (k + 1) (d + 1) : ℤ) : ZMod 4)
      + ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (k + 2) (d + 2 + j) : ℤ) : ZMod 4)
      - ∑ j ∈ range (m + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 4) := by
  rw [c_succ2]
  push_cast
  ring

/-- (T): `γ(m+2, k+1) = γ(m+2, k) + γ(m, k+2)` -/
theorem three_term (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (m k : ℕ) :
    ((c a (m + 1 + 1) (k + 1) 1 : ℤ) : ZMod 2)
      = ((c a (m + 1 + 1) k 1 : ℤ) : ZMod 2) + ((c a m (k + 2) 1 : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hSA : ∑ j ∈ range (m + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m + 1 - 1 - j) (k + 2) (1 + 2 + j) : ℤ) : ZMod 2)
      = ((c a m (k + 2) 1 : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · have e0 : ((c a (m + 1 - 1 - 0) (k + 2) (1 + 2 + 0) : ℤ) : ZMod 2)
          = ((c a m (k + 2) 1 : ℤ) : ZMod 2) := cz_odd a m (k + 2) 1
      have e1 : a (0 + 1) = 1 := ha1
      rw [e0, e1]
      simp
    · intro j _
      rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
      · have hc : (((j + 1 : ℕ) : ZMod 2) + 1) = 0 := by
          rw [hq]
          push_cast
          linear_combination ((q : ZMod 2) + 1) * h2
        rw [hc, zero_mul, zero_mul]
      · rw [hev (j + 1 + 1) (by omega), mul_zero, zero_mul]
  have hSB : ∑ j ∈ range (m + 1 + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m + 1 - j) (k + 1) (1 + 1 + j) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · rw [show 1 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
    · have hc : ((j : ZMod 2) + 1) = 0 := by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2
      rw [hc, zero_mul, zero_mul]
  rw [cz2_succ2, hSA, hSB]
  have h11 : (((1 : ℕ) : ZMod 2) + 1) = 0 := by decide
  rw [h11]
  simp

/-- (AB): composition with one pointer first, modulo 2 at an odd argument -/
theorem comp_mod2 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (M k : ℕ) :
    ((c a M (k + 1 + 1) 1 : ℤ) : ZMod 2)
      = ∑ i ∈ range (M + 1), (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (M - i) (k + 1) 1 : ℤ) : ZMod 2) else 0) := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (comp a M 1 (k + 1) 1)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases Nat.even_or_odd' i with ⟨q, hq | hq⟩
  · have hev : Even i := ⟨q, by omega⟩
    rw [if_pos hev, show 1 + i = 2 * q + 1 by omega, cz_odd]
  · have hne : ¬ Even i := by
      rw [Nat.not_even_iff_odd]
      exact ⟨q, hq⟩
    rw [if_neg hne, show 1 + i = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]

/-- a term of the first sum of (S2) at an even argument, modulo 4 -/
theorem termA (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (r K m j : ℕ) :
    ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
        * ((c a (m - 1 - j) (K + 1) (2 * r + j) : ℤ) : ZMod 4)
      = if j = 0 then ((c a (m - 1 - j) (K + 1) (2 * r + j) : ℤ) : ZMod 4)
        else if j = 1 then 2 * ((c a (m - 1 - j) (K + 1) 1 : ℤ) : ZMod 4) else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [if_pos rfl]
      have e1 : a (0 + 1) = 1 := ha1
      rw [e1]
      simp
    · have hne : ¬ ((1 : ℕ) = 0) := by norm_num
      rw [if_neg hne, if_pos rfl]
      have e2 : a (1 + 1) = 3 := ha2
      rw [e2]
      have hb := bridge (3 * c a (m - 1 - 1) (K + 1) (2 * r + 1)) (c a (m - 1 - 1) (K + 1) 1) (by
        push_cast
        rw [cz_odd]
        have h3 : (3 : ZMod 2) = 1 := by decide
        rw [h3, one_mul])
      push_cast at hb ⊢
      linear_combination hb
  · have hne0 : ¬ (j = 0) := by omega
    have hne1 : ¬ (j = 1) := by omega
    rw [if_neg hne0, if_neg hne1]
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have h1 := two_even (a (j + 1)) (c a (m - 1 - j) (K + 1) (2 * r + j))
        (hev (j + 1) (by omega))
        (by rw [show 2 * r + j = 2 * (r + q) by omega]; exact cz_even a hzero _ _ _)
      rw [mul_assoc, h1, mul_zero]
    · have h1 := two_even ((j : ℤ) + 1) (a (j + 1)) (by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2) (hev (j + 1) (by omega))
      push_cast at h1
      rw [h1, zero_mul]

/-- a term of the second sum of (S2) at an odd argument, modulo 4 -/
theorem termB (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (r K m j : ℕ) :
    ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
        * ((c a (m - j) (K + 1) (2 * r + 1 + j) : ℤ) : ZMod 4)
      = if j = 0 then ((c a (m - j) (K + 1) (2 * r + 1 + j) : ℤ) : ZMod 4)
        else if Even j then ((a (j + 1) : ℤ) : ZMod 4) * ((c a (m - j) (K + 1) 1 : ℤ) : ZMod 4)
        else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [if_pos rfl]
    have e1 : a (0 + 1) = 1 := ha1
    rw [e1]
    simp
  · have hne0 : ¬ (j = 0) := by omega
    rw [if_neg hne0]
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hje : Even j := ⟨q, by omega⟩
      rw [if_pos hje]
      have hb := bridge_mul (a (j + 1)) (((j : ℤ) + 1) * c a (m - j) (K + 1) (2 * r + 1 + j))
        (c a (m - j) (K + 1) 1) (hev (j + 1) (by omega)) (by
          push_cast
          rw [show 2 * r + 1 + j = 2 * (r + q) + 1 by omega, cz_odd]
          have hc : ((j : ZMod 2) + 1) = 1 := by
            rw [hq]
            push_cast
            linear_combination (q : ZMod 2) * h2
          rw [hc, one_mul])
      push_cast at hb
      linear_combination hb
    · have hjo : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hjo]
      have h1 := two_even ((j : ℤ) + 1) (c a (m - j) (K + 1) (2 * r + 1 + j)) (by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2)
        (by rw [show 2 * r + 1 + j = 2 * (r + q + 1) by omega]; exact cz_even a hzero _ _ _)
      push_cast at h1
      rw [mul_right_comm, h1, zero_mul]

/-- the class 2 value with two pending pointers, modulo 4 -/
theorem class2 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (m : ℕ) :
    ((c a (m + 1) (1 + 1) 2 : ℤ) : ZMod 4)
      = 2 * ((c a m 3 1 : ℤ) : ZMod 4)
        + (if 1 < m then 2 * ((c a (m - 1 - 1) 3 1 : ℤ) : ZMod 4) else 0)
        - ∑ j ∈ range m, (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hT1 : ((2 : ℕ) : ZMod 4) * ((c a (m + 1) 1 2 : ℤ) : ZMod 4) = 0 := by
    have hb := bridge (c a (m + 1) 1 2) 0 (by
      have h := cz_even a hzero (m + 1) 0 1
      simpa using h)
    simpa using hb
  have hT2 : (2 : ZMod 4) * ((c a m (1 + 2) (2 + 1) : ℤ) : ZMod 4)
      = 2 * ((c a m 3 1 : ℤ) : ZMod 4) := bridge _ _ (cz_odd a m 3 1)
  have hSA : ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
      = if 1 < m then 2 * ((c a (m - 1 - 1) 3 1 : ℤ) : ZMod 4) else 0 := by
    have hterm : ∀ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
        = if j = 1 then 2 * ((c a (m - 1 - j) 3 1 : ℤ) : ZMod 4) else 0 := by
      intro j _
      have h : ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
            * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
          = if j = 0 then ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
            else if j = 1 then 2 * ((c a (m - 1 - j) 3 1 : ℤ) : ZMod 4) else 0 :=
        termA a hzero ha1 ha2 hev 2 2 m j
      rw [h]
      by_cases hj0 : j = 0
      · subst hj0
        have hne : ¬ ((0 : ℕ) = 1) := by norm_num
        rw [if_pos rfl, if_neg hne]
        exact c4_class0 a hzero (m - 1 - 0) 2 1
      · rw [if_neg hj0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hSB : ∑ j ∈ range (m + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - j) (1 + 1) (2 + 1 + j) : ℤ) : ZMod 4)
      = ∑ j ∈ range m, (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0)
        + ((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4) := by
    rw [Finset.sum_range_succ']
    have hrest : ∀ j ∈ range m, (((j + 1 : ℕ) : ZMod 4) + 1) * ((a (j + 1 + 1) : ℤ) : ZMod 4)
          * ((c a (m - (j + 1)) (1 + 1) (2 + 1 + (j + 1)) : ℤ) : ZMod 4)
        = if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0 := by
      intro j _
      have h := termB a hzero ha1 hev 1 1 m (j + 1)
      have hne : ¬ (j + 1 = 0) := by omega
      rw [if_neg hne] at h
      exact h
    have h0 : (((0 : ℕ) : ZMod 4) + 1) * ((a (0 + 1) : ℤ) : ZMod 4)
          * ((c a (m - 0) (1 + 1) (2 + 1 + 0) : ℤ) : ZMod 4)
        = ((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4) := by
      have h := termB a hzero ha1 hev 1 1 m 0
      rw [if_pos rfl] at h
      exact h
    rw [Finset.sum_congr rfl hrest, h0]
  rw [cz4_succ2, hSA, hSB, hT1, hT2]
  push_cast
  linear_combination (-((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4)) * h4

/-- the class 2 value, given the residues of the earlier odd terms -/
theorem class2_ih (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (ha2 : a 2 = 3) (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (p : ℕ)
    (ih : ∀ q < p, ((a (2 * q + 1 + 1 + 1) : ℤ) : ZMod 4) = 2 * ((c a (2 * q) 1 1 : ℤ) : ZMod 4)) :
    ((c a (2 * p + 1) (1 + 1) 2 : ℤ) : ZMod 4) = 2 * ((c a (2 * p) 3 1 : ℤ) : ZMod 4) := by
  rcases p with _ | p'
  · have h := class2 a hzero ha1 ha2 hev 0
    simpa using h
  · show ((c a (2 * p' + 1 + 1 + 1) (1 + 1) 2 : ℤ) : ZMod 4)
        = 2 * ((c a (2 * p' + 1 + 1) 3 1 : ℤ) : ZMod 4)
    have h := class2 a hzero ha1 ha2 hev (2 * p' + 1 + 1)
    have hlt : 1 < 2 * p' + 1 + 1 := by omega
    rw [if_pos hlt] at h
    have hS2 : (((∑ j ∈ range (2 * p' + 1),
          (if Even j then c a j 1 1 * c a (2 * p' - j) 2 1 else 0) : ℤ)) : ZMod 2)
        = ((c a (2 * p') 3 1 : ℤ) : ZMod 2) := by
      have hc : ((c a (2 * p') 3 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * p' + 1),
          (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * p' - i) 2 1 : ℤ) : ZMod 2)
            else 0) := comp_mod2 a hzero (2 * p') 1
      rw [hc, Int.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    have hb : (2 : ZMod 4) * (((∑ j ∈ range (2 * p' + 1),
          (if Even j then c a j 1 1 * c a (2 * p' - j) 2 1 else 0) : ℤ)) : ZMod 4)
        = 2 * ((c a (2 * p' + 1 + 1 - 1 - 1) 3 1 : ℤ) : ZMod 4) := bridge _ _ hS2
    have hsum : ∑ j ∈ range (2 * p' + 1 + 1), (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p' + 1 + 1 - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0)
        = 2 * ((c a (2 * p' + 1 + 1 - 1 - 1) 3 1 : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ']
      have hno : ¬ Even (0 + 1) := by decide
      rw [if_neg hno, add_zero, ← hb, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
      · subst hq
        have hE1 : Even (2 * q) := ⟨q, by ring⟩
        have hE2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
        rw [if_pos hE2, if_pos hE1, ih q (by omega),
          show 2 * p' + 1 + 1 - (2 * q + 1 + 1) = 2 * p' - 2 * q by omega]
        push_cast
        ring
      · have hE1 : ¬ Even j := by
          rw [Nat.not_even_iff_odd]
          exact ⟨q, hq⟩
        have hE2 : ¬ Even (j + 1 + 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨q + 1, by omega⟩
        rw [if_neg hE2, if_neg hE1]
        simp
    rw [h, hsum]
    ring

/-- the integer sum that appears in the main computation -/
def S1 (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ i ∈ range (2 * p), (if Even i then c a i 1 1 * c a (2 * p - i) 1 1 else 0)

/-- for odd `n = 2p + 3`: `a_n ≡ 2 c(n-3, 1, 1) (mod 4)` -/
theorem main4 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) :
    ∀ p : ℕ, ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) = 2 * ((c a (2 * p) 1 1 : ℤ) : ZMod 4) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hc01 : c a 0 1 1 = 1 := by
      rw [c_succ, c_zero]
      simp
    have hrow := cz4_succ2 a (2 * p + 1 + 1) 0 0
    rw [hzero (2 * p + 1 + 1 + 1) 0] at hrow
    have hSA : ∑ j ∈ range (2 * p + 1 + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (2 * p + 1 + 1 - 1 - j) (0 + 2) (0 + 2 + j) : ℤ) : ZMod 4)
        = 2 * ((c a (2 * p) 2 1 : ℤ) : ZMod 4) + ((c a (2 * p + 1) (1 + 1) 2 : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
      · have hA1 := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) (0 + 1)
        have hne : ¬ (0 + 1 = 0) := by norm_num
        rw [if_neg hne, if_pos rfl] at hA1
        have hA0 := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) 0
        rw [if_pos rfl] at hA0
        exact congrArg₂ (fun x y => x + y) hA1 hA0
      · intro j _
        have hA := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) (j + 1 + 1)
        have hne0 : ¬ (j + 1 + 1 = 0) := by omega
        have hne1 : ¬ (j + 1 + 1 = 1) := by omega
        rw [if_neg hne0, if_neg hne1] at hA
        exact hA
    have hSB : ∑ j ∈ range (2 * p + 1 + 1 + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (2 * p + 1 + 1 - j) (0 + 1) (0 + 1 + j) : ℤ) : ZMod 4)
        = 2 * ((S1 a p : ℤ) : ZMod 4) + ((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4)
          + ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
      have hlast : (((2 * p + 1 + 1 : ℕ) : ZMod 4) + 1) * ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (2 * p + 1 + 1)) (0 + 1) (0 + 1 + (2 * p + 1 + 1)) : ℤ) : ZMod 4)
          = ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (2 * p + 1 + 1)
        have hne : ¬ (2 * p + 1 + 1 = 0) := by omega
        have hE : Even (2 * p + 1 + 1) := ⟨p + 1, by ring⟩
        rw [if_neg hne, if_pos hE] at h
        refine Eq.trans h ?_
        rw [Nat.sub_self, show (0 + 1 : ℕ) = 1 from rfl, hc01, Int.cast_one, mul_one]
      have h0 : (((0 : ℕ) : ZMod 4) + 1) * ((a (0 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - 0) (0 + 1) (0 + 1 + 0) : ℤ) : ZMod 4)
          = ((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4) := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) 0
        rw [if_pos rfl] at h
        exact h
      have h1 : (((0 + 1 : ℕ) : ZMod 4) + 1) * ((a (0 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (0 + 1)) (0 + 1) (0 + 1 + (0 + 1)) : ℤ) : ZMod 4) = 0 := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (0 + 1)
        have hne : ¬ (0 + 1 = 0) := by norm_num
        have hno : ¬ Even (0 + 1) := by decide
        rw [if_neg hne, if_neg hno] at h
        exact h
      have hmid : ∑ j ∈ range (2 * p), (((j + 1 + 1 : ℕ) : ZMod 4) + 1)
            * ((a (j + 1 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (j + 1 + 1)) (0 + 1) (0 + 1 + (j + 1 + 1)) : ℤ) : ZMod 4)
          = 2 * ((S1 a p : ℤ) : ZMod 4) := by
        unfold S1
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (j + 1 + 1)
        have hne : ¬ (j + 1 + 1 = 0) := by omega
        rw [if_neg hne] at h
        refine Eq.trans h ?_
        rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
        · subst hq
          have hE1 : Even (2 * q) := ⟨q, by ring⟩
          have hE2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
          rw [if_pos hE2, if_pos hE1, ih q (by omega),
            show 2 * p + 1 + 1 - (2 * q + 1 + 1) = 2 * p - 2 * q by omega,
            show (0 + 1 : ℕ) = 1 from rfl]
          push_cast
          ring
        · have hE1 : ¬ Even j := by
            rw [Nat.not_even_iff_odd]
            exact ⟨q, hq⟩
          have hE2 : ¬ Even (j + 1 + 1) := by
            rw [Nat.not_even_iff_odd]
            exact ⟨q + 1, by omega⟩
          rw [if_neg hE2, if_neg hE1]
          simp
      rw [hlast, h0, h1, hmid]
      ring
    rw [hSA, hSB] at hrow
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Int.cast_zero] at hrow
    have hC2 := class2_ih a hzero ha1 ha2 hev p ih
    have hb1 : (2 : ZMod 4) * ((c a (2 * p + 1 + 1) (0 + 2) (0 + 1) : ℤ) : ZMod 4)
        = 2 * (((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4)
            + ((c a (2 * p) 3 1 : ℤ) : ZMod 4)) := by
      have h := bridge (c a (2 * p + 1 + 1) (1 + 1) 1)
        (c a (2 * p + 1 + 1) 1 1 + c a (2 * p) (1 + 2) 1) (by
          rw [Int.cast_add]
          exact three_term a hzero ha1 hev (2 * p) 1)
      rw [Int.cast_add] at h
      exact h
    have hb2 : (2 : ZMod 4) * ((c a (2 * p) 2 1 : ℤ) : ZMod 4)
        = 2 * (((S1 a p : ℤ) : ZMod 4) + ((c a (2 * p) 1 1 : ℤ) : ZMod 4)) := by
      have hm2 : ((c a (2 * p) 2 1 : ℤ) : ZMod 2) = ((S1 a p + c a (2 * p) 1 1 : ℤ) : ZMod 2) := by
        have hc : ((c a (2 * p) 2 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * p + 1),
            (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * p - i) 1 1 : ℤ) : ZMod 2)
              else 0) := comp_mod2 a hzero (2 * p) 0
        have hE : Even (2 * p) := ⟨p, by ring⟩
        rw [hc, Finset.sum_range_succ, if_pos hE, Nat.sub_self, hc01, Int.cast_add]
        unfold S1
        rw [Int.cast_sum, Int.cast_one, mul_one]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      have h := bridge _ _ hm2
      rw [Int.cast_add] at h
      exact h
    linear_combination hrow + hb1 + hb2 + hC2 + ((c a (2 * p) 3 1 : ℤ) : ZMod 4) * h4

theorem gamma_shift (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (M : ℕ) :
    ((c a (M + 1 + 1) 1 1 : ℤ) : ZMod 2) = ((c a M 2 1 : ℤ) : ZMod 2) := by
  have h := three_term a hzero ha1 hev M 0
  have hne : ¬ (M + 1 + 1 = 0) := by omega
  rw [c_zero, if_neg hne] at h
  simpa using h

theorem frob (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (M : ℕ) (hM : Even M) :
    ((c a (2 * M) 2 1 : ℤ) : ZMod 2) = ((c a M 1 1 : ℤ) : ZMod 2) := by
  have hc : ((c a (2 * M) 2 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * M + 1),
      (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2)
        else 0) := comp_mod2 a hzero (2 * M) 0
  have hx : ∀ x : ZMod 2, x * x = x := by decide
  rw [hc, show 2 * M + 1 = M + (M + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have hrefl : ∑ i ∈ range M, (if Even (M + (i + 1)) then ((c a (M + (i + 1)) 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - (M + (i + 1))) 1 1 : ℤ) : ZMod 2) else 0)
      = ∑ i ∈ range M, (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0) := by
    rw [← Finset.sum_range_reflect (fun i => if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0) M]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : 2 * M - (M + (i + 1)) = M - 1 - i := by omega
    have e2 : 2 * M - (M - 1 - i) = M + (i + 1) := by omega
    rw [e1, e2]
    by_cases h : Even (M - 1 - i)
    · have h' : Even (M + (i + 1)) := by
        rcases h with ⟨t, ht⟩
        exact ⟨M - t, by omega⟩
      rw [if_pos h, if_pos h', mul_comm]
    · have h' : ¬ Even (M + (i + 1)) := by
        intro he
        apply h
        rcases he with ⟨t, ht⟩
        exact ⟨M - t, by omega⟩
      rw [if_neg h, if_neg h']
  rw [hrefl, Nat.add_zero, if_pos hM, show 2 * M - M = M by omega, hx]
  have h2 := CharTwo.add_self_eq_zero (∑ i ∈ range M, (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0))
  linear_combination h2

theorem gamma_pow (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) :
    ∀ k : ℕ, ((c a (2 ^ (k + 1) - 2) 1 1 : ℤ) : ZMod 2) = 1 := by
  intro k
  induction k with
  | zero =>
    have hc01 : c a 0 1 1 = 1 := by
      rw [c_succ, c_zero]
      simp
    rw [show 2 ^ (0 + 1) - 2 = 0 by norm_num, hc01]
    simp
  | succ k ih =>
    have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    have h1' : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1 + 1) - 2 = 2 * (2 ^ (k + 1) - 2) + 1 + 1 := by omega
    have hMe : Even (2 ^ (k + 1) - 2) := ⟨2 ^ k - 1, by omega⟩
    rw [e, gamma_shift a hzero ha1 hev, frob a hzero _ hMe, ih]

/-- the residue modulo 4 at `n = 2^(k+1) + 1`, in terms of the integer sequence -/
theorem residue4 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (k : ℕ) :
    a (2 ^ (k + 1) + 1) % 4 = 2 := by
  have hzero := c_at_zero A hA0 a ha hrow
  have ha1 := a_one A hA0 a ha hrow
  have ha2 := a_two A hA0 a ha hrow
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm := main4 a hzero ha1 ha2 hev (2 ^ k - 1)
  have hg := gamma_pow a hzero ha1 hev k
  have e1 : 2 * (2 ^ k - 1) + 1 + 1 + 1 = 2 ^ (k + 1) + 1 := by omega
  have e2 : 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 2 := by omega
  rw [e1, e2] at hm
  have hb := bridge (c a (2 ^ (k + 1) - 2) 1 1) 1 (by rw [hg]; simp)
  rw [hb] at hm
  have h4 : ((a (2 ^ (k + 1) + 1) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
    rw [hm]
    push_cast
    ring
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp h4
  push_cast at hd
  omega

/-- H4 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H4_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    (∀ j : ℕ, 2 < j → (PowerSeries.coeff j A).num % 2 = 0) →
    ∀ k : ℕ, 1 ≤ k → (PowerSeries.coeff (2 ^ k + 1) A).num % 4 = 2 := by
  intro A hA hden hpar k hk
  obtain ⟨hA0, hrows⟩ := hA
  have ha : ∀ j, PowerSeries.coeff j A = (((PowerSeries.coeff j A).num : ℤ) : ℚ) :=
    fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm
  have hrow : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (F A n) = 0 := fun n hn => hrows n hn
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact residue4 A hA0 (fun j => (PowerSeries.coeff j A).num) ha hrow (by
    intro j hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero (hpar j hj))) k'

end A319940_H4

theorem OMAX_R1.h4_holds : OMAX_R1.H4 := by
  exact A319940_H4.H4_holds


theorem OMA.solution : type_of% @OMA.S_oeis_a319940.main := by
  exact OMAX_R1.main OMAX_R1.h1_holds OMAX_R1.h2_holds OMAX_R1.h3_holds OMAX_R1.h4_holds
