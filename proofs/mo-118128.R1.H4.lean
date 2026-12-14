import OMAReductions.R_mo_118128_R1

/-!
# Proof of `mo-118128.R1.H4` (`RationalMultiples`)

For every pair of coprime positive integers `u, v`, let `x = (u / v) * exp 1`.
We prove that the regular continued fraction of `x` has a shortest affine period `p` such that:
* `p` is minimal among all affine periods of `x`,
* `Even p ↔ Odd (u + v)`, and
* the largest constant partial quotient in the periodic tail is `2 * u * v - 1`.

Using Lambert's continued fraction `t_k = (4k + 2) + 1 / t_{k+1}` for
`t_0 = coth(1/2) = (e + 1) / (e - 1)`, we represent `x` via `M_0 = [[u, u], [v, -v]]`
(with `|det M_0| = K = 2uv`) and track the exact unimodular factorization
`M_k = U_j * [[A_j, B_j], [0, D_j]]`.
- Every constant digit belongs to `evenTail Q₁ R₁` (`Q₁ ≤ K`), giving the upper bound `≤ K - 1`.
- Palindrome congruence `S(c_0)⋯S(c_{m-1}) ≡ J (mod 2m)` for odd `m`, repeated squaring mod `2^h`,
  and CRT produce arbitrarily large `k` where both columns of `M_{k+1}` agree mod `K`,
  forcing `A = 1, D = K, r = 1` and emitting `[q; K - 1, 1]`.
- When `u, v` are both odd, `M_{k+uv} ≡ diag(1,-1) M_k (mod 2uv)` forces the state `(A, B, D)`
  to repeat after `m = uv` odd-length blocks, yielding an odd period; since the minimal period
  divides every period (`HasPeriod x p₁ → HasPeriod x p₂ → HasPeriod x (gcd p₁ p₂)`), `p` is odd.
- When `u + v` is odd, `4 ∣ K`, `A_j` is odd, `4 ∣ D_j`, and `B_j ≡ ±A_j (mod 4)` strictly
  alternates with `j`. Comparing the linear growth of `q(j + b * T_grow)` forces `A`, `D`, and `r`
  to repeat after `T_grow` steps, forcing `T_grow` and hence `p` to be even.
-/

namespace OMA.P_mo_118128_R1_H4

open OMA.S_mo_118128 GenContFract

/-! ## 1. Lambert's continued fraction for `coth(1/2) = (e + 1) / (e - 1)` -/

private def oddProd (k m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (2 * k + 2 * j + 1)

private lemma oddProd_succ (k m : ℕ) :
    oddProd k (m + 1) = oddProd k m * (2 * k + 2 * m + 1) := by
  simp [oddProd, Finset.prod_range_succ]

private lemma oddProd_succ' (k m : ℕ) :
    oddProd k (m + 1) = (2 * k + 1) * oddProd (k + 1) m := by
  unfold oddProd
  rw [Finset.prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_comm (∏ j ∈ Finset.range m, _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

private lemma oddProd_pos (k m : ℕ) : 0 < oddProd k m := by
  unfold oddProd
  apply Finset.prod_pos
  intro j _
  omega

private lemma oddProd_mono (k m : ℕ) : oddProd k m ≤ oddProd (k + 1) m := by
  unfold oddProd
  apply Finset.prod_le_prod
  · intro j _; omega
  · intro j _; omega

private lemma factorial_two_mul (m : ℕ) :
    m.factorial * 2 ^ m * oddProd 0 m = (2 * m).factorial := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ, oddProd_succ]
    have h2 : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2, ← ih]
    ring

private lemma factorial_two_mul_add_one (m : ℕ) :
    m.factorial * 2 ^ m * oddProd 1 m = (2 * m + 1).factorial := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ, oddProd_succ]
    have h2 : (2 * (m + 1) + 1).factorial =
        (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2, ← ih]
    ring

private noncomputable def lamTerm (x : ℝ) (k m : ℕ) : ℝ :=
  (x ^ 2 / 2) ^ m / ((m.factorial : ℝ) * (oddProd k m : ℝ))

private lemma lamTerm_nonneg (x : ℝ) (k m : ℕ) : 0 ≤ lamTerm x k m := by
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have h2 : (0 : ℝ) < (m.factorial : ℝ) * (oddProd k m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Nat.cast_pos.mpr (oddProd_pos k m))
  exact div_nonneg h1 h2.le

private lemma lamTerm_le_exp (x : ℝ) (k m : ℕ) :
    lamTerm x k m ≤ (x ^ 2 / 2) ^ m / (m.factorial : ℝ) := by
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop : (1 : ℝ) ≤ (oddProd k m : ℝ) := by exact_mod_cast oddProd_pos k m
  exact div_le_div_of_nonneg_left h1 hfac (le_mul_of_one_le_right hfac.le hop)

private lemma summable_lamTerm (x : ℝ) (k : ℕ) : Summable (lamTerm x k) :=
  Summable.of_nonneg_of_le (lamTerm_nonneg x k) (lamTerm_le_exp x k)
    (Real.summable_pow_div_factorial (x ^ 2 / 2))

private noncomputable def lamG (x : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, lamTerm x k m

private lemma one_le_lamG (x : ℝ) (k : ℕ) : 1 ≤ lamG x k := by
  have h0 : lamTerm x k 0 = 1 := by simp [lamTerm, oddProd]
  calc
    (1 : ℝ) = lamTerm x k 0 := h0.symm
    _ ≤ ∑' m : ℕ, lamTerm x k m :=
      (summable_lamTerm x k).le_tsum 0 (fun m _ => lamTerm_nonneg x k m)

private lemma lamG_pos (x : ℝ) (k : ℕ) : 0 < lamG x k := by
  linarith [one_le_lamG x k]

private lemma lamG_antitone_step (x : ℝ) (k : ℕ) : lamG x (k + 1) ≤ lamG x k := by
  unfold lamG
  apply (summable_lamTerm x (k + 1)).tsum_le_tsum _ (summable_lamTerm x k)
  intro m
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop : (0 : ℝ) < (oddProd k m : ℝ) := Nat.cast_pos.mpr (oddProd_pos k m)
  have hle : (oddProd k m : ℝ) ≤ (oddProd (k + 1) m : ℝ) := by
    exact_mod_cast oddProd_mono k m
  exact div_le_div_of_nonneg_left h1 (mul_pos hfac hop)
    (mul_le_mul_of_nonneg_left hle hfac.le)

private lemma lamTerm_diff (x : ℝ) (k m : ℕ) :
    lamTerm x k (m + 1) - lamTerm x (k + 1) (m + 1) =
      x ^ 2 / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) * lamTerm x (k + 2) m := by
  unfold lamTerm
  have h1 : (oddProd k (m + 1) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * (oddProd (k + 1) m : ℝ) := by
    exact_mod_cast oddProd_succ' k m
  have h2 : (oddProd (k + 1) (m + 1) : ℝ) =
      (oddProd (k + 1) m : ℝ) * ((2 * k + 2 * m + 3 : ℕ) : ℝ) := by
    have := oddProd_succ (k + 1) m
    have heq : 2 * (k + 1) + 2 * m + 1 = 2 * k + 2 * m + 3 := by omega
    rw [heq] at this
    exact_mod_cast this
  have h3 : (oddProd (k + 1) (m + 1) : ℝ) =
      ((2 * k + 3 : ℕ) : ℝ) * (oddProd (k + 2) m : ℝ) := by
    have := oddProd_succ' (k + 1) m
    have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [heq] at this
    exact_mod_cast this
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have h_op1 : (oddProd (k + 1) m : ℝ) ≠ 0 := by exact_mod_cast (oddProd_pos (k + 1) m).ne'
  have h_op2 : (oddProd (k + 2) m : ℝ) ≠ 0 := by exact_mod_cast (oddProd_pos (k + 2) m).ne'
  have h_facm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2k3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2km3 : ((2 * k + 2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_rel : (oddProd (k + 1) m : ℝ) * (2 * (k : ℝ) + 2 * (m : ℝ) + 3) =
      (2 * (k : ℝ) + 3) * (oddProd (k + 2) m : ℝ) := by
    have := h2.symm.trans h3
    push_cast at this
    exact this
  rw [h1, h2, hfac, pow_succ]
  push_cast
  field_simp
  linear_combination -2 * x ^ 2 * (x ^ 2 / 2) ^ m * ((m : ℝ) + 1) * h_rel

private lemma lamG_recurrence (x : ℝ) (k : ℕ) :
    lamG x k - lamG x (k + 1) =
      x ^ 2 / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) * lamG x (k + 2) := by
  unfold lamG
  rw [← (summable_lamTerm x k).tsum_sub (summable_lamTerm x (k + 1))]
  have hsub : Summable (fun m => lamTerm x k m - lamTerm x (k + 1) m) :=
    (summable_lamTerm x k).sub (summable_lamTerm x (k + 1))
  rw [hsub.tsum_eq_zero_add]
  have h0 : lamTerm x k 0 - lamTerm x (k + 1) 0 = 0 := by simp [lamTerm, oddProd]
  rw [h0, zero_add]
  simp_rw [lamTerm_diff x k]
  rw [tsum_mul_left]

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma lamG_zero_eq_cosh (x : ℝ) : lamG x 0 = Real.cosh x := by
  have hexp1 := hasSum_real_exp x
  have hexp2 := hasSum_real_exp (-x)
  have hsum : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
    rw [Real.cosh_eq]
    refine ((hexp1.add hexp2).div_const 2).congr_fun fun n => ?_
    ring
  have hterm : ∀ m : ℕ, lamTerm x 0 m = x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    intro m
    unfold lamTerm
    have hfac : ((2 * m).factorial : ℝ) = (m.factorial : ℝ) * 2 ^ m * (oddProd 0 m : ℝ) := by
      exact_mod_cast (factorial_two_mul m).symm
    rw [hfac, div_pow, ← pow_mul]
    ring
  have hbij : HasSum (fun m : ℕ => lamTerm x 0 m) (Real.cosh x) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (lamTerm_nonneg x 0) _).mpr ?_
    have hsub : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N),
        (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) Filter.atTop (nhds (Real.cosh x)) :=
      hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    refine hsub.congr fun N => ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hterm N]
      have hodd : x ^ (2 * N + 1) + (-x) ^ (2 * N + 1) = 0 := by
        rw [Odd.neg_pow ⟨N, rfl⟩]; ring
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := Even.neg_pow ⟨N, by ring⟩ x
      rw [hodd, heven]
      ring
  exact hbij.tsum_eq

private lemma mul_lamG_one_eq_sinh (x : ℝ) : x * lamG x 1 = Real.sinh x := by
  have hexp1 := hasSum_real_exp x
  have hexp2 := hasSum_real_exp (-x)
  have hsum : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    refine ((hexp1.sub hexp2).div_const 2).congr_fun fun n => ?_
    ring
  have hterm : ∀ m : ℕ, x * lamTerm x 1 m = x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
    intro m
    unfold lamTerm
    have hfac : ((2 * m + 1).factorial : ℝ) = (m.factorial : ℝ) * 2 ^ m * (oddProd 1 m : ℝ) := by
      exact_mod_cast (factorial_two_mul_add_one m).symm
    rw [hfac, div_pow, ← pow_mul, pow_succ]
    ring
  have hsub : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N),
      (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) Filter.atTop (nhds (Real.sinh x)) :=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hmul : HasSum (fun m : ℕ => x * lamTerm x 1 m) (x * lamG x 1) :=
    (summable_lamTerm x 1).hasSum.mul_left x
  have heq : ∀ N : ℕ, ∑ m ∈ Finset.range N, x * lamTerm x 1 m =
      ∑ n ∈ Finset.range (2 * N), (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hterm N]
      have hodd : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := Odd.neg_pow ⟨N, rfl⟩ x
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := Even.neg_pow ⟨N, by ring⟩ x
      rw [hodd, heven]
      ring
  exact tendsto_nhds_unique hmul.tendsto_sum_nat (hsub.congr fun N => (heq N).symm)

private noncomputable def lamT (k : ℕ) : ℝ :=
  ((4 * k + 2 : ℕ) : ℝ) * lamG (1 / 2) k / lamG (1 / 2) (k + 1)

private lemma lamT_ge (k : ℕ) : ((4 * k + 2 : ℕ) : ℝ) ≤ lamT k := by
  unfold lamT
  have hg1 : 0 < lamG (1 / 2) (k + 1) := lamG_pos _ _
  have hle : lamG (1 / 2) (k + 1) ≤ lamG (1 / 2) k := lamG_antitone_step _ _
  have hcoeff : (0 : ℝ) ≤ ((4 * k + 2 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hg1]
  exact mul_le_mul_of_nonneg_left hle hcoeff

private lemma lamT_pos (k : ℕ) : 0 < lamT k := by
  have h := lamT_ge k
  have hpos : (0 : ℝ) < ((4 * k + 2 : ℕ) : ℝ) := by positivity
  linarith

private lemma lamT_rec (k : ℕ) : lamT k = ((4 * k + 2 : ℕ) : ℝ) + 1 / lamT (k + 1) := by
  unfold lamT
  have hg1 : lamG (1 / 2) (k + 1) ≠ 0 := (lamG_pos _ _).ne'
  have hg2 : lamG (1 / 2) (k + 2) ≠ 0 := (lamG_pos _ _).ne'
  have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec := lamG_recurrence (1 / 2) k
  have hrec' : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * 4 *
      (lamG (1 / 2) k - lamG (1 / 2) (k + 1)) = lamG (1 / 2) (k + 2) := by
    push_cast at hrec
    field_simp at hrec
    linarith
  have heq : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
  have heq2 : k + 1 + 1 = k + 2 := by omega
  rw [heq, heq2]
  push_cast
  field_simp
  linarith

private lemma lamT_gt_one (k : ℕ) : 1 < lamT k := by
  have h := lamT_ge k
  have h2 : (2 : ℝ) ≤ ((4 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * k + 2)
  linarith

private lemma exp_one_eq_lamT_zero :
    Real.exp 1 = (lamT 0 + 1) / (lamT 0 - 1) := by
  have h0 : lamT 0 = Real.cosh (1 / 2) / Real.sinh (1 / 2) := by
    unfold lamT
    have hcosh := lamG_zero_eq_cosh (1 / 2)
    have hsinh := mul_lamG_one_eq_sinh (1 / 2)
    rw [hcosh]
    have hg1 : lamG (1 / 2) 1 = 2 * Real.sinh (1 / 2) := by linarith
    rw [hg1]
    norm_num
    ring
  rw [h0, Real.cosh_eq, Real.sinh_eq]
  set e : ℝ := Real.exp (1 / 2)
  have he1 : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-(1 / 2)) = e⁻¹ := Real.exp_neg _
  have he3 : Real.exp 1 = e * e := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hgt1 : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
  have hne : e - e⁻¹ ≠ 0 := by
    have hinv : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    linarith
  have hfrac : (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) = (e + e⁻¹) / (e - e⁻¹) := by field_simp
  have h1 : (e + e⁻¹) / (e - e⁻¹) + 1 = 2 * e / (e - e⁻¹) := by
    rw [div_add_one hne]; ring
  have h2 : (e + e⁻¹) / (e - e⁻¹) - 1 = 2 * e⁻¹ / (e - e⁻¹) := by
    rw [div_sub_one hne]; ring
  have hesq : e ^ 2 - 1 ≠ 0 := by nlinarith
  rw [he2, he3, hfrac, h1, h2]
  field_simp

/-! ## 2. 2x2 integer matrices, congruences, and continued-fraction peeling -/

private structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private lemma Mat2.ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

private def Mat2.I : Mat2 := ⟨1, 0, 0, 1⟩
private def Mat2.J : Mat2 := ⟨0, 1, 1, 0⟩
private def Mat2.E : Mat2 := ⟨1, 0, 0, -1⟩
private def Mat2.S (q : ℤ) : Mat2 := ⟨q, 1, 1, 0⟩

private def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

private def Mat2.smul (s : ℤ) (M : Mat2) : Mat2 :=
  ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩

private def Mat2.pow (M : Mat2) : ℕ → Mat2
  | 0 => Mat2.I
  | k + 1 => (M.pow k).mul M

private def Mat2.det (M : Mat2) : ℤ :=
  M.a * M.d - M.b * M.c

private def Mat2.adj (M : Mat2) : Mat2 :=
  ⟨M.d, -M.b, -M.c, M.a⟩

private noncomputable def Mat2.act (M : Mat2) (y : ℝ) : ℝ :=
  ((M.a : ℝ) * y + (M.b : ℝ)) / ((M.c : ℝ) * y + (M.d : ℝ))

private lemma Mat2.mul_assoc (L M N : Mat2) : (L.mul M).mul N = L.mul (M.mul N) := by
  cases L; cases M; cases N
  simp only [Mat2.mul, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.I_mul (M : Mat2) : Mat2.I.mul M = M := by
  cases M; simp [Mat2.I, Mat2.mul]

private lemma Mat2.mul_I (M : Mat2) : M.mul Mat2.I = M := by
  cases M; simp [Mat2.I, Mat2.mul]

private lemma Mat2.det_mul (M N : Mat2) : (M.mul N).det = M.det * N.det := by
  cases M; cases N; simp only [Mat2.mul, Mat2.det]; ring

private lemma Mat2.det_smul (s : ℤ) (M : Mat2) : (M.smul s).det = s ^ 2 * M.det := by
  cases M; simp only [Mat2.smul, Mat2.det]; ring

private lemma Mat2.det_S (q : ℤ) : (Mat2.S q).det = -1 := by
  simp [Mat2.S, Mat2.det]

private lemma Mat2.det_I : Mat2.I.det = 1 := by simp [Mat2.I, Mat2.det]
private lemma Mat2.det_J : Mat2.J.det = -1 := by simp [Mat2.J, Mat2.det]
private lemma Mat2.det_E : Mat2.E.det = -1 := by simp [Mat2.E, Mat2.det]

private lemma Mat2.det_adj (M : Mat2) : M.adj.det = M.det := by
  cases M; simp only [Mat2.adj, Mat2.det]; ring

private lemma Mat2.adj_mul (M : Mat2) : M.adj.mul M = Mat2.I.smul M.det := by
  cases M
  apply Mat2.ext <;> simp only [Mat2.adj, Mat2.mul, Mat2.I, Mat2.smul, Mat2.det] <;> ring

private lemma Mat2.smul_mul (s : ℤ) (M N : Mat2) : (M.smul s).mul N = (M.mul N).smul s := by
  cases M; cases N
  apply Mat2.ext <;> simp only [Mat2.smul, Mat2.mul] <;> ring

private lemma Mat2.mul_smul (s : ℤ) (M N : Mat2) : M.mul (N.smul s) = (M.mul N).smul s := by
  cases M; cases N
  apply Mat2.ext <;> simp only [Mat2.smul, Mat2.mul] <;> ring

private lemma Mat2.smul_smul (s t : ℤ) (M : Mat2) : (M.smul t).smul s = M.smul (s * t) := by
  cases M
  apply Mat2.ext <;> simp only [Mat2.smul] <;> ring

private lemma Mat2.one_smul (M : Mat2) : M.smul 1 = M := by
  cases M; simp [Mat2.smul]

private lemma Mat2.I_act (y : ℝ) : Mat2.I.act y = y := by
  simp [Mat2.I, Mat2.act]

private lemma Mat2.S_act (q : ℤ) {y : ℝ} (hy : y ≠ 0) :
    (Mat2.S q).act y = (q : ℝ) + 1 / y := by
  simp only [Mat2.S, Mat2.act, Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp

private lemma Mat2.mul_act (M N : Mat2) {y : ℝ}
    (hN : (N.c : ℝ) * y + (N.d : ℝ) ≠ 0) :
    (M.mul N).act y = M.act (N.act y) := by
  simp only [Mat2.mul, Mat2.act, Int.cast_add, Int.cast_mul]
  field_simp
  ring

private lemma Mat2.J_mul_J : Mat2.J.mul Mat2.J = Mat2.I := by
  simp [Mat2.J, Mat2.I, Mat2.mul]

private lemma Mat2.S_J_S_neg (a : ℤ) :
    ((Mat2.S a).mul Mat2.J).mul (Mat2.S (-a)) = Mat2.J := by
  apply Mat2.ext <;> simp only [Mat2.S, Mat2.J, Mat2.mul] <;> ring

/-- Entrywise congruence of 2x2 integer matrices modulo `m`. -/
private def Mat2.ModEq (m : ℕ) (M N : Mat2) : Prop :=
  M.a ≡ N.a [ZMOD (m : ℤ)] ∧ M.b ≡ N.b [ZMOD (m : ℤ)] ∧
  M.c ≡ N.c [ZMOD (m : ℤ)] ∧ M.d ≡ N.d [ZMOD (m : ℤ)]

private lemma Mat2.ModEq.refl (m : ℕ) (M : Mat2) : Mat2.ModEq m M M :=
  ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩

private lemma Mat2.ModEq.symm {m : ℕ} {M N : Mat2} (h : Mat2.ModEq m M N) : Mat2.ModEq m N M :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private lemma Mat2.ModEq.trans {m : ℕ} {L M N : Mat2}
    (h1 : Mat2.ModEq m L M) (h2 : Mat2.ModEq m M N) : Mat2.ModEq m L N :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private lemma Mat2.ModEq.mul {m : ℕ} {M₁ M₂ N₁ N₂ : Mat2}
    (h1 : Mat2.ModEq m M₁ M₂) (h2 : Mat2.ModEq m N₁ N₂) :
    Mat2.ModEq m (M₁.mul N₁) (M₂.mul N₂) :=
  ⟨(h1.1.mul h2.1).add (h1.2.1.mul h2.2.2.1),
   (h1.1.mul h2.2.1).add (h1.2.1.mul h2.2.2.2),
   (h1.2.2.1.mul h2.1).add (h1.2.2.2.mul h2.2.2.1),
   (h1.2.2.1.mul h2.2.1).add (h1.2.2.2.mul h2.2.2.2)⟩

private lemma Mat2.ModEq.of_dvd {m₁ m₂ : ℕ} (hdvd : m₁ ∣ m₂) {M N : Mat2}
    (h : Mat2.ModEq m₂ M N) : Mat2.ModEq m₁ M N :=
  have hd : (m₁ : ℤ) ∣ (m₂ : ℤ) := by exact_mod_cast hdvd
  ⟨h.1.of_dvd hd, h.2.1.of_dvd hd, h.2.2.1.of_dvd hd, h.2.2.2.of_dvd hd⟩

private lemma Mat2.ModEq.pow {m : ℕ} {M N : Mat2} (h : Mat2.ModEq m M N) (k : ℕ) :
    Mat2.ModEq m (M.pow k) (N.pow k) := by
  induction k with
  | zero => exact Mat2.ModEq.refl m Mat2.I
  | succ k ih => exact ih.mul h

private lemma Mat2.I_pow (k : ℕ) : Mat2.I.pow k = Mat2.I := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Mat2.pow, ih, Mat2.mul_I]

private lemma Mat2.pow_add (M : Mat2) (a b : ℕ) :
    M.pow (a + b) = (M.pow a).mul (M.pow b) := by
  induction b with
  | zero => simp [Mat2.pow, Mat2.mul_I]
  | succ b ih =>
    rw [← Nat.add_assoc, Mat2.pow, ih, Mat2.pow, Mat2.mul_assoc]

private lemma Mat2.pow_mul (M : Mat2) (a b : ℕ) :
    M.pow (a * b) = (M.pow a).pow b := by
  induction b with
  | zero => simp [Mat2.pow]
  | succ b ih =>
    rw [Nat.mul_succ, Mat2.pow_add, ih, Mat2.pow]

private lemma Mat2.J_pow (k : ℕ) :
    Mat2.J.pow k = if k % 2 = 0 then Mat2.I else Mat2.J := by
  induction k with
  | zero => simp [Mat2.pow]
  | succ k ih =>
    rw [Mat2.pow, ih]
    split_ifs with h1 h2 h3
    · omega
    · simp [Mat2.I_mul]
    · simp [Mat2.J_mul_J]
    · omega

private def Mat2.listProd : List ℤ → Mat2
  | [] => Mat2.I
  | q :: qs => (Mat2.S q).mul (Mat2.listProd qs)

private lemma Mat2.det_listProd (l : List ℤ) :
    (Mat2.listProd l).det = (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.det_I]
  | cons q qs ih =>
    simp only [Mat2.listProd, List.length_cons, Mat2.det_mul, Mat2.det_S, ih, pow_succ']

private lemma stream_add_inv_zero (q : ℤ) {y : ℝ} (hy : 1 < y) :
    IntFractPair.stream ((q : ℝ) + 1 / y) 0 = some ⟨q, 1 / y⟩ := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 < 1 / y := one_div_pos.mpr hy0
  have h2 : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have hfl : ⌊(q : ℝ) + 1 / y⌋ = q := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : Int.fract ((q : ℝ) + 1 / y) = 1 / y := by
    rw [Int.fract, hfl]
    ring
  rw [IntFractPair.stream, IntFractPair.of, hfl, hfr]

private lemma stream_add_inv_succ (q : ℤ) {y : ℝ} (hy : 1 < y) (t : ℕ) :
    IntFractPair.stream ((q : ℝ) + 1 / y) (t + 1) = IntFractPair.stream y t := by
  have hy0 : 0 < y := by linarith
  induction t with
  | zero =>
    change (IntFractPair.stream ((q : ℝ) + 1 / y) 0).bind
      (fun a => if a.fr = 0 then none else some (IntFractPair.of a.fr⁻¹)) =
      some (IntFractPair.of y)
    rw [stream_add_inv_zero q hy]
    simp [hy0.ne']
  | succ t ih =>
    exact congrArg (fun z : Option (IntFractPair ℝ) => z.bind fun a =>
      if a.fr = 0 then none else some (IntFractPair.of a.fr⁻¹)) ih

private lemma listProd_nonneg_cd (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d) :
    0 ≤ (Mat2.listProd l).a ∧ 0 ≤ (Mat2.listProd l).b ∧
    0 ≤ (Mat2.listProd l).c ∧ 0 ≤ (Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).a + (Mat2.listProd l).b ∧
    1 ≤ (Mat2.listProd l).c + (Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).b + (Mat2.listProd l).d := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.I]
  | cons q qs ih =>
    have hq : 1 ≤ q := hl q (List.mem_cons_self ..)
    have hqs : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha, hb, hc, hd, hab, hcd, hbd⟩ := ih hqs
    simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
    refine ⟨by nlinarith, by nlinarith, ha, hb, by nlinarith, hab, by nlinarith⟩

private lemma listProd_act_gt_one (l : List ℤ) (hne : l ≠ [])
    (hl : ∀ d ∈ l, 1 ≤ d) {y : ℝ} (hy : 1 < y) :
    1 < (Mat2.listProd l).act y := by
  cases l with
  | nil => contradiction
  | cons q qs =>
    have hq : 1 ≤ q := hl q (List.mem_cons_self ..)
    have hqs : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha, hb, hc, hd, hab, hcd, _⟩ := listProd_nonneg_cd qs hqs
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hnum : 0 < ((Mat2.listProd qs).a : ℝ) * y + ((Mat2.listProd qs).b : ℝ) := by
      have ha' : (0 : ℝ) ≤ (Mat2.listProd qs).a := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ (Mat2.listProd qs).b := by exact_mod_cast hb
      have hab' : (1 : ℝ) ≤ ((Mat2.listProd qs).a : ℝ) + ((Mat2.listProd qs).b : ℝ) := by
        exact_mod_cast hab
      nlinarith
    have hy' : 0 < (Mat2.listProd qs).act y := div_pos hnum hden
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ hy'.ne']
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : 0 < 1 / (Mat2.listProd qs).act y := one_div_pos.mpr hy'
    linarith

private lemma stream_listProd_shift (l : List ℤ) (hl : ∀ d ∈ l.tail, 1 ≤ d)
    {y : ℝ} (hy : 1 < y) (j : ℕ) :
    IntFractPair.stream ((Mat2.listProd l).act y) (l.length + j) = IntFractPair.stream y j := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.I_act]
  | cons q qs ih =>
    have hqs_all : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d hd
    have hqs_tail : ∀ d ∈ qs.tail, 1 ≤ d := fun d hd => hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_, _, hc, hd, _, hcd, _⟩ := listProd_nonneg_cd qs hqs_all
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hy' : 1 < (Mat2.listProd qs).act y := by
      cases qs with
      | nil => simpa [Mat2.listProd, Mat2.I_act] using hy
      | cons q₁ qs' => exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ (by linarith)]
    rw [List.length_cons, show qs.length + 1 + j = (qs.length + j) + 1 by omega]
    rw [stream_add_inv_succ q hy' (qs.length + j)]
    exact ih hqs_tail

private lemma stream_listProd_digit (l : List ℤ) (hl : ∀ d ∈ l.tail, 1 ≤ d)
    {y : ℝ} (hy : 1 < y) (i : ℕ) (hi : i < l.length) :
    (IntFractPair.stream ((Mat2.listProd l).act y) i).map (fun p => p.b) = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    have hqs_all : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d hd
    have hqs_tail : ∀ d ∈ qs.tail, 1 ≤ d := fun d hd => hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_, _, hc, hd, _, hcd, _⟩ := listProd_nonneg_cd qs hqs_all
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hy' : 1 < (Mat2.listProd qs).act y := by
      cases qs with
      | nil => simpa [Mat2.listProd, Mat2.I_act] using hy
      | cons q₁ qs' => exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ (by linarith)]
    cases i with
    | zero =>
      rw [stream_add_inv_zero q hy']
      simp
    | succ i =>
      rw [stream_add_inv_succ q hy' i]
      exact ih hqs_tail i (by simpa using hi)

/-! ## 3. Finite Euclidean continued fractions and upper bound on `evenTail` -/

private def euclidCF (P : ℤ) (Q : ℕ) : List ℤ :=
  if _hQ : Q = 0 then []
  else
    let q : ℤ := P / (Q : ℤ)
    let r : ℕ := (P % (Q : ℤ)).toNat
    if _hr : r = 0 then [q]
    else q :: euclidCF (Q : ℤ) r
termination_by Q
decreasing_by
  have hQpos : (0 : ℤ) < (Q : ℤ) := by omega
  have h1 : 0 ≤ P % (Q : ℤ) := Int.emod_nonneg P (by omega)
  have h2 : P % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos P hQpos
  omega

private lemma euclidCF_ne_nil (P : ℤ) (Q : ℕ) (hQ : 0 < Q) : euclidCF P Q ≠ [] := by
  rw [euclidCF]
  have hQ0 : Q ≠ 0 := by omega
  simp only [dif_neg hQ0]
  split_ifs <;> exact List.cons_ne_nil _ _

private lemma euclidCF_le :
    ∀ (Q : ℕ) (P : ℕ), 0 < Q → Q ≤ P → ∀ d ∈ euclidCF (P : ℤ) Q, d ≤ (P : ℤ) := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hQP d hd
    have h_unfold : euclidCF (P : ℤ) Q =
        if ((P : ℤ) % (Q : ℤ)).toNat = 0 then [(P : ℤ) / (Q : ℤ)]
        else ((P : ℤ) / (Q : ℤ)) :: euclidCF (Q : ℤ) ((P : ℤ) % (Q : ℤ)).toNat := by
      conv_lhs => rw [euclidCF]
      have hQ0 : Q ≠ 0 := by omega
      simp only [dif_neg hQ0, dite_eq_ite]
    rw [h_unfold] at hd
    have hq_le : (P : ℤ) / (Q : ℤ) ≤ (P : ℤ) :=
      Int.ediv_le_self (Q : ℤ) (by omega)
    split_ifs at hd with hr
    · simp only [List.mem_singleton] at hd
      omega
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact hq_le
      · set r : ℕ := ((P : ℤ) % (Q : ℤ)).toNat
        have hr_lt : r < Q := by
          have h1 : 0 ≤ (P : ℤ) % (Q : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : (P : ℤ) % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ (by omega)
          omega
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
        have hrec := ih r hr_lt Q hr_pos hr_lt.le d hd'
        omega

private lemma euclidCF_spec :
    ∀ (Q : ℕ) (P : ℤ) (hQ : 0 < Q), Int.gcd P (Q : ℤ) = 1 →
      let ds := euclidCF P Q
      ds.head? = some (P / (Q : ℤ)) ∧
      (∀ d ∈ ds.tail, 1 ≤ d) ∧
      (1 < Q → 2 ≤ ds.getLast (euclidCF_ne_nil P Q hQ)) ∧
      (Mat2.listProd ds).a = P ∧
      (Mat2.listProd ds).c = (Q : ℤ) ∧
      0 ≤ (Mat2.listProd ds).d ∧
      (Mat2.listProd ds).d < (Q : ℤ) := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hcop
    have hne_self : euclidCF P Q ≠ [] := euclidCF_ne_nil P Q hQ
    have h_unfold : euclidCF P Q =
        if (P % (Q : ℤ)).toNat = 0 then [P / (Q : ℤ)]
        else (P / (Q : ℤ)) :: euclidCF (Q : ℤ) (P % (Q : ℤ)).toNat := by
      conv_lhs => rw [euclidCF]
      have hQ0 : Q ≠ 0 := by omega
      simp only [dif_neg hQ0, dite_eq_ite]
    set q : ℤ := P / (Q : ℤ)
    set r : ℕ := (P % (Q : ℤ)).toNat
    have hmod_nn : 0 ≤ P % (Q : ℤ) := Int.emod_nonneg P (by omega)
    have hmod_lt : P % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos P (by omega)
    have hr_cast : (r : ℤ) = P % (Q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv : P = q * (Q : ℤ) + (r : ℤ) := by
      have := Int.emod_add_mul_ediv P (Q : ℤ)
      rw [← hr_cast] at this
      linarith
    by_cases hr : r = 0
    · have hds : euclidCF P Q = [q] := by rw [h_unfold]; simp [r, hr, q]
      have hQ1 : Q = 1 := by
        have hdvd : (Q : ℤ) ∣ P := by
          refine ⟨q, ?_⟩
          rw [hdiv, hr]; simp; ring
        have h1 : Q ∣ Int.gcd P (Q : ℤ) := by
          rw [Int.gcd_def]
          exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd) (dvd_refl Q)
        rw [hcop] at h1
        exact Nat.eq_one_of_dvd_one h1
      have hP : P = q := by rw [hdiv, hr, hQ1]; simp
      refine ⟨by rw [hds]; rfl, by rw [hds]; simp, fun h => by omega, ?_, ?_, ?_, ?_⟩
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul, hP]
      · rw [hds, hQ1]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
    · have hds : euclidCF P Q = q :: euclidCF (Q : ℤ) r := by
        rw [h_unfold]; simp [r, hr, q]
      have hr_pos : 0 < r := by omega
      have hr_lt : r < Q := by omega
      have hcop' : Int.gcd (Q : ℤ) (r : ℤ) = 1 := by
        apply Nat.eq_one_of_dvd_one
        rw [← hcop]
        have hdvdQ : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ (Q : ℤ) := Int.gcd_dvd_left (Q : ℤ) (r : ℤ)
        have hdvdr : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_right (Q : ℤ) (r : ℤ)
        have hdvdP : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ P := by
          rw [hdiv]
          exact dvd_add (dvd_mul_of_dvd_right hdvdQ q) hdvdr
        rw [Int.gcd_def]
        exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvdP) (Int.natAbs_dvd_natAbs.mpr hdvdQ)
      obtain ⟨hhead, htail, hlast, ha, hc, hd0, hdlt⟩ := ih r hr_lt (Q : ℤ) hr_pos hcop'
      set tl := euclidCF (Q : ℤ) r
      have hne_tl : tl ≠ [] := euclidCF_ne_nil (Q : ℤ) r hr_pos
      have htl_pos : ∀ d ∈ tl, 1 ≤ d := by
        cases htl : tl with
        | nil => exact absurd htl hne_tl
        | cons d0 ds' =>
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · rw [htl] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead]
            exact Int.le_ediv_of_mul_le (by omega) (by omega)
          · rw [htl] at htail
            exact htail d hd'
      have hlast_ge2 : 2 ≤ (euclidCF P Q).getLast hne_self := by
        have hgl : (euclidCF P Q).getLast hne_self = tl.getLast hne_tl := by
          simp only [hds, List.getLast_cons hne_tl]
        rw [hgl]
        by_cases hr1 : r = 1
        · have htl_eq : tl = [(Q : ℤ)] := by
            dsimp [tl]; rw [hr1, euclidCF]; simp
          have hgl1 : tl.getLast hne_tl = (Q : ℤ) := by
            simp only [htl_eq, List.getLast_singleton]
          rw [hgl1]; omega
        · exact hlast (by omega)
      refine ⟨by rw [hds]; rfl, by rw [hds]; exact htl_pos, fun _ => hlast_ge2, ?_, ?_, ?_, ?_⟩
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha, hc]
        linarith
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha]
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        exact (listProd_nonneg_cd tl htl_pos).2.1
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        by_cases hr1 : r = 1
        · have htl_eq : tl = [(Q : ℤ)] := by dsimp [tl]; rw [hr1, euclidCF]; simp
          rw [htl_eq]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
        · have hdet := Mat2.det_listProd tl
          have hdet_le : |(Mat2.listProd tl).det| = 1 := by
            rw [hdet]
            rcases Nat.even_or_odd tl.length with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
            · rw [hm, pow_succ, pow_mul]; norm_num
          rw [Mat2.det, ha, hc] at hdet_le
          have h1 : (Mat2.listProd tl).b * (r : ℤ) ≤ (Q : ℤ) * (Mat2.listProd tl).d + 1 := by
            have := abs_le.mp hdet_le.le
            linarith
          have hd_le : (Mat2.listProd tl).d ≤ (r : ℤ) - 1 := by omega
          have hmul_lt : (Mat2.listProd tl).b * (r : ℤ) < (Q : ℤ) * (r : ℤ) := by nlinarith
          exact lt_of_mul_lt_mul_right hmul_lt (by omega)

private def toggleLast : List ℤ → List ℤ
  | [] => []
  | [a] => [a - 1, 1]
  | x :: xs => x :: toggleLast xs

private lemma toggleLast_length (l : List ℤ) (hne : l ≠ []) :
    (toggleLast l).length = l.length + 1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [toggleLast]
    | cons y ys =>
      have h := ih (List.cons_ne_nil y ys)
      simp only [toggleLast, List.length_cons, h]

private lemma toggleLast_le (l : List ℤ) (B : ℤ) (hB : 1 ≤ B) (hl : ∀ d ∈ l, d ≤ B) :
    ∀ d ∈ toggleLast l, d ≤ B := by
  induction l with
  | nil => simp [toggleLast]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro d hd
      simp only [toggleLast, List.mem_cons, List.not_mem_nil, or_false] at hd
      have hx : x ≤ B := hl x (List.mem_cons_self ..)
      rcases hd with rfl | rfl <;> omega
    | cons y ys =>
      have htl : toggleLast (x :: y :: ys) = x :: toggleLast (y :: ys) := rfl
      intro d hd
      rw [htl] at hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hl d (List.mem_cons_self ..)
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem x hz)) d hd'

private lemma toggleLast_mem_tail (l : List ℤ) (hne : l ≠ [])
    (htail : ∀ d ∈ l.tail, 1 ≤ d) (hlast : 2 ≤ l.getLast hne ∨ l.length = 1) :
    ∀ d ∈ (toggleLast l).tail, 1 ≤ d := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [toggleLast]
    | cons y ys =>
      have hlast' : 2 ≤ (y :: ys).getLast (List.cons_ne_nil _ _) := by
        rcases hlast with h | h
        · simpa [List.getLast_cons (List.cons_ne_nil y ys)] using h
        · simp at h
      cases ys with
      | nil =>
        simp only [toggleLast, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false]
        intro d hd
        simp only [List.getLast_singleton] at hlast'
        rcases hd with rfl | rfl <;> omega
      | cons z zs =>
        have hy : 1 ≤ y := htail y (List.mem_cons_self ..)
        have htl : ∀ d ∈ (y :: z :: zs).tail, 1 ≤ d := fun d hd => htail d (List.mem_cons_of_mem y hd)
        have ih' := ih (List.cons_ne_nil _ _) htl (Or.inl hlast')
        intro d hd
        simp only [toggleLast, List.tail_cons] at hd ih'
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hy
        · exact ih' d hd'

private lemma listProd_toggleLast (l : List ℤ) (hne : l ≠ []) :
    (Mat2.listProd (toggleLast l)).a = (Mat2.listProd l).a ∧
    (Mat2.listProd (toggleLast l)).c = (Mat2.listProd l).c ∧
    (Mat2.listProd (toggleLast l)).b = (Mat2.listProd l).a - (Mat2.listProd l).b ∧
    (Mat2.listProd (toggleLast l)).d = (Mat2.listProd l).c - (Mat2.listProd l).d := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [toggleLast, Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
    | cons y ys =>
      obtain ⟨ha, hc, hb, hd⟩ := ih (List.cons_ne_nil y ys)
      have htl : toggleLast (x :: y :: ys) = x :: toggleLast (y :: ys) := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha, hc]
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha]
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, hb, hd]; ring
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, hb]

private def parityCF (P : ℤ) (Q : ℕ) (wantOdd : Bool) : List ℤ :=
  let ds := euclidCF P Q
  if (ds.length % 2 == 1) == wantOdd then ds else toggleLast ds

private lemma parityCF_spec (P : ℤ) (Q : ℕ) (hQ : 0 < Q) (hcop : Int.gcd P (Q : ℤ) = 1)
    (wantOdd : Bool) :
    let ds := parityCF P Q wantOdd
    ds ≠ [] ∧
    (∀ d ∈ ds.tail, 1 ≤ d) ∧
    (Mat2.listProd ds).a = P ∧
    (Mat2.listProd ds).c = (Q : ℤ) ∧
    0 ≤ (Mat2.listProd ds).d ∧
    (Mat2.listProd ds).d ≤ (Q : ℤ) ∧
    (Mat2.listProd ds).det = if wantOdd then -1 else 1 := by
  have hne := euclidCF_ne_nil P Q hQ
  obtain ⟨_, htail, hlast, ha, hc, hd0, hdlt⟩ := euclidCF_spec Q P hQ hcop
  dsimp only [parityCF]
  set ds := euclidCF P Q
  have hdet_even_odd (l : List ℤ) :
      (-1 : ℤ) ^ l.length = if l.length % 2 = 1 then -1 else 1 := by
    rcases Nat.even_or_odd l.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
    · rw [hm, pow_succ, pow_mul]; norm_num
  by_cases hp : (ds.length % 2 == 1) == wantOdd
  · simp only [if_pos hp]
    refine ⟨hne, htail, ha, hc, hd0, hdlt.le, ?_⟩
    rw [Mat2.det_listProd, hdet_even_odd]
    cases wantOdd <;> simp_all
  · simp only [if_neg hp]
    have hlen := toggleLast_length ds hne
    have hne' : toggleLast ds ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    have hlast_or : 2 ≤ ds.getLast hne ∨ ds.length = 1 := by
      by_cases hQ1 : Q = 1
      · right
        have hds1 : ds = [P] := by dsimp [ds]; rw [hQ1, euclidCF]; simp
        rw [hds1]; rfl
      · left; exact hlast (by omega)
    obtain ⟨ha', hc', _, hd'⟩ := listProd_toggleLast ds hne
    refine ⟨hne', toggleLast_mem_tail ds hne htail hlast_or,
      by rw [ha', ha], by rw [hc', hc],
      by rw [hd', hc]; omega, by rw [hd', hc]; omega, ?_⟩
    rw [Mat2.det_listProd, hdet_even_odd, hlen]
    cases wantOdd <;> simp_all <;> omega

private def evenTail (Q₁ R₁ : ℕ) : List ℤ :=
  if R₁ = 0 then []
  else
    let tl := euclidCF (Q₁ : ℤ) R₁
    if tl.length % 2 = 0 then tl else toggleLast tl

private lemma evenTail_one (Q₁ : ℕ) (_hQ : 2 ≤ Q₁) :
    evenTail Q₁ 1 = [(Q₁ : ℤ) - 1, 1] := by
  unfold evenTail
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  have he : euclidCF (Q₁ : ℤ) 1 = [(Q₁ : ℤ)] := by rw [euclidCF]; simp
  rw [he]
  simp [toggleLast]

private lemma evenTail_le (Q₁ R₁ : ℕ) (hQ₁ : 0 < Q₁) (hR₁ : R₁ < Q₁) :
    ∀ d ∈ evenTail Q₁ R₁, d ≤ (Q₁ : ℤ) - 1 := by
  unfold evenTail
  by_cases hR0 : R₁ = 0
  · simp [hR0]
  · simp only [if_neg hR0]
    by_cases hR1 : R₁ = 1
    · subst hR1
      have he : euclidCF (Q₁ : ℤ) 1 = [(Q₁ : ℤ)] := by rw [euclidCF]; simp
      rw [he]
      simp only [List.length_singleton, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, toggleLast,
        List.mem_cons, List.not_mem_nil, or_false]
      intro d hd; rcases hd with rfl | rfl <;> omega
    · have hR2 : 2 ≤ R₁ := by omega
      have hQ3 : 3 ≤ Q₁ := by omega
      have hbase : ∀ d ∈ euclidCF (Q₁ : ℤ) R₁, d ≤ (Q₁ : ℤ) - 1 := by
        have h_unfold : euclidCF (Q₁ : ℤ) R₁ =
            if ((Q₁ : ℤ) % (R₁ : ℤ)).toNat = 0 then [(Q₁ : ℤ) / (R₁ : ℤ)]
            else ((Q₁ : ℤ) / (R₁ : ℤ)) :: euclidCF (R₁ : ℤ) ((Q₁ : ℤ) % (R₁ : ℤ)).toNat := by
          conv_lhs => rw [euclidCF]
          have hRne : R₁ ≠ 0 := by omega
          simp only [dif_neg hRne, dite_eq_ite]
        intro d hd
        rw [h_unfold] at hd
        have hq_le : (Q₁ : ℤ) / (R₁ : ℤ) ≤ (Q₁ : ℤ) - 1 := by
          have hmul : ((Q₁ : ℤ) / (R₁ : ℤ)) * (R₁ : ℤ) ≤ (Q₁ : ℤ) :=
            Int.ediv_mul_le _ (by omega)
          have hq_nn : 0 ≤ (Q₁ : ℤ) / (R₁ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
          nlinarith
        split_ifs at hd with hr
        · simp only [List.mem_singleton] at hd; omega
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact hq_le
          · set r' : ℕ := ((Q₁ : ℤ) % (R₁ : ℤ)).toNat
            have hr'_pos : 0 < r' := Nat.pos_of_ne_zero hr
            have hr'_lt : r' < R₁ := by
              have h1 : 0 ≤ (Q₁ : ℤ) % (R₁ : ℤ) := Int.emod_nonneg _ (by omega)
              have h2 : (Q₁ : ℤ) % (R₁ : ℤ) < (R₁ : ℤ) := Int.emod_lt_of_pos _ (by omega)
              omega
            have hle := euclidCF_le r' R₁ hr'_pos hr'_lt.le d hd'
            omega
      split_ifs
      · exact hbase
      · exact toggleLast_le _ _ (by omega) hbase

private lemma evenTail_spec (Q₁ R₁ : ℕ) (hQ₁ : 0 < Q₁) (hR₁ : R₁ < Q₁)
    (hcop : Nat.Coprime R₁ Q₁) :
    let tl := evenTail Q₁ R₁
    tl.length % 2 = 0 ∧
    (∀ d ∈ tl, 1 ≤ d) ∧
    (Mat2.listProd tl).a = (Q₁ : ℤ) ∧
    (Mat2.listProd tl).c = (R₁ : ℤ) ∧
    0 ≤ (Mat2.listProd tl).b ∧
    (Mat2.listProd tl).b < (Q₁ : ℤ) ∧
    (Mat2.listProd tl).det = 1 := by
  dsimp only [evenTail]
  by_cases hR0 : R₁ = 0
  · subst hR0
    have hQ1 : Q₁ = 1 := by simpa using hcop
    subst hQ1
    simp [Mat2.listProd, Mat2.I, Mat2.det]
  · simp only [if_neg hR0]
    have hRpos : 0 < R₁ := by omega
    have hcop_int : Int.gcd (Q₁ : ℤ) (R₁ : ℤ) = 1 := by
      rw [Int.gcd_def]
      simpa [Nat.gcd_comm] using hcop.gcd_eq_one
    have hne := euclidCF_ne_nil (Q₁ : ℤ) R₁ hRpos
    obtain ⟨hhead, htail, hlast, ha, hc, _, hdlt⟩ := euclidCF_spec R₁ (Q₁ : ℤ) hRpos hcop_int
    set tl := euclidCF (Q₁ : ℤ) R₁
    have htl_pos : ∀ d ∈ tl, 1 ≤ d := by
      cases htl : tl with
      | nil => exact absurd htl hne
      | cons d0 ds' =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · rw [htl] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          rw [hhead]
          exact Int.le_ediv_of_mul_le (by omega) (by omega)
        · rw [htl] at htail
          exact htail d hd'
    have hlast_ge2 : 2 ≤ tl.getLast hne := by
      by_cases hR1 : R₁ = 1
      · have htl_eq : tl = [(Q₁ : ℤ)] := by dsimp [tl]; rw [hR1, euclidCF]; simp
        have hgl1 : tl.getLast hne = (Q₁ : ℤ) := by simp only [htl_eq, List.getLast_singleton]
        rw [hgl1]; omega
      · exact hlast (by omega)
    have hb_pos : 0 < (Mat2.listProd tl).b := by
      cases htl : tl with
      | nil => exact absurd htl hne
      | cons d0 ds' =>
        have hd0' : 1 ≤ d0 := htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
        have hds' : ∀ d ∈ ds', 1 ≤ d := fun d hd => htl_pos d (by rw [htl]; exact List.mem_cons_of_mem _ hd)
        obtain ⟨_, hb', _, hd', _, _, hbd'⟩ := listProd_nonneg_cd ds' hds'
        simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        nlinarith
    have hb_lt : (Mat2.listProd tl).b < (Q₁ : ℤ) := by
      by_cases hR1 : R₁ = 1
      · have htl_eq : tl = [(Q₁ : ℤ)] := by dsimp [tl]; rw [hR1, euclidCF]; simp
        rw [htl_eq]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
      · have hdet := Mat2.det_listProd tl
        have hdet_abs : |(Mat2.listProd tl).det| = 1 := by
          rw [hdet]
          rcases Nat.even_or_odd tl.length with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
          · rw [hm, pow_succ, pow_mul]; norm_num
        rw [Mat2.det, ha, hc] at hdet_abs
        have h1 : (Mat2.listProd tl).b * (R₁ : ℤ) ≤ (Q₁ : ℤ) * (Mat2.listProd tl).d + 1 := by
          have := abs_le.mp hdet_abs.le
          linarith
        have hd_le : (Mat2.listProd tl).d ≤ (R₁ : ℤ) - 1 := by omega
        have hmul : (Mat2.listProd tl).b * (R₁ : ℤ) < (Q₁ : ℤ) * (R₁ : ℤ) := by nlinarith
        exact lt_of_mul_lt_mul_right hmul (by omega)
    by_cases hev : tl.length % 2 = 0
    · simp only [if_pos hev]
      refine ⟨hev, htl_pos, ha, hc, hb_pos.le, hb_lt, ?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev
      rw [hm, pow_mul]; norm_num
    · simp only [if_neg hev]
      have hlen := toggleLast_length tl hne
      have hev' : (toggleLast tl).length % 2 = 0 := by omega
      have hpos' : ∀ d ∈ toggleLast tl, 1 ≤ d := by
        cases htl : tl with
        | nil => exact absurd htl hne
        | cons d0 ds' =>
          cases ds' with
          | nil =>
            simp only [toggleLast, List.mem_cons, List.not_mem_nil, or_false]
            intro d hd
            have h2 : 2 ≤ d0 := by
              have hgl1 : tl.getLast hne = d0 := by simp only [htl, List.getLast_singleton]
              linarith
            rcases hd with rfl | rfl <;> omega
          | cons d1 ds'' =>
            have hd0' : 1 ≤ d0 := htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
            have htl' := toggleLast_mem_tail tl hne
              (fun d hd => htl_pos d (List.mem_of_mem_tail hd)) (Or.inl hlast_ge2)
            rw [htl] at htl'
            intro d hd
            simp only [toggleLast] at hd htl'
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hd0'
            · exact htl' d hd'
      obtain ⟨ha', hc', hb', _⟩ := listProd_toggleLast tl hne
      refine ⟨hev', hpos', by rw [ha', ha], by rw [hc', hc],
        by rw [hb', ha]; omega, by rw [hb', ha]; omega, ?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev'
      rw [hm, pow_mul]; norm_num

/-! ## 4. General period algebra (`gcd` of periods & constant-set invariance) -/

private lemma expands_digit_at {x : ℝ} {p : ℕ} {base : Fin p → ℤ} {step : Fin p → ℕ}
    (hex : Expands x p base step) :
    ∃ off : ℕ, ∀ t, off ≤ t →
      (IntFractPair.stream x t).map (fun pair => pair.b) =
        some (base ⟨(t - off) % p, Nat.mod_lt _ hex.1⟩ +
          (((t - off) / p : ℕ) : ℤ) * (step ⟨(t - off) % p, Nat.mod_lt _ hex.1⟩ : ℤ)) := by
  obtain ⟨hp, off, h⟩ := hex
  refine ⟨off, fun t ht => ?_⟩
  have hidx : off + (t - off) / p * p + (t - off) % p = t := by
    have hdm := Nat.div_add_mod (t - off) p
    rw [Nat.mul_comm] at hdm
    omega
  have := h ((t - off) / p) ⟨(t - off) % p, Nat.mod_lt _ hp⟩
  rwa [hidx] at this

private lemma hasPeriod_gcd {x : ℝ} {p₁ p₂ : ℕ}
    (h1 : HasPeriod x p₁) (h2 : HasPeriod x p₂) :
    HasPeriod x (Nat.gcd p₁ p₂) := by
  obtain ⟨base₁, step₁, hex₁⟩ := h1
  obtain ⟨base₂, step₂, hex₂⟩ := h2
  have hp₁ : 0 < p₁ := hex₁.1
  have hp₂ : 0 < p₂ := hex₂.1
  obtain ⟨off₁, hd₁⟩ := expands_digit_at hex₁
  obtain ⟨off₂, hd₂⟩ := expands_digit_at hex₂
  let N := max off₁ off₂
  let a : ℕ → ℤ := fun t => ((IntFractPair.stream x t).map (fun pair => pair.b)).getD 0
  have ha_some : ∀ t, N ≤ t → (IntFractPair.stream x t).map (fun pair => pair.b) = some (a t) := by
    intro t ht
    have h := hd₁ t (le_trans (le_max_left _ _) ht)
    dsimp only [a]; rw [h]; rfl
  let s₁ : ℕ → ℤ := fun t => a (t + p₁) - a t
  let s₂ : ℕ → ℤ := fun t => a (t + p₂) - a t
  have hs₁_eq : ∀ t, N ≤ t → s₁ t = (step₁ ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ : ℤ) := by
    intro t ht
    have h1a := hd₁ t (le_trans (le_max_left _ _) ht)
    have h1b := hd₁ (t + p₁) (by omega)
    have hta : a t = base₁ ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ +
        (((t - off₁) / p₁ : ℕ) : ℤ) * (step₁ ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ : ℤ) := by
      dsimp only [a]; rw [h1a]; rfl
    have hsub : t + p₁ - off₁ = (t - off₁) + p₁ := by omega
    have hmod : (t + p₁ - off₁) % p₁ = (t - off₁) % p₁ := by rw [hsub, Nat.add_mod_right]
    have hdiv : (t + p₁ - off₁) / p₁ = (t - off₁) / p₁ + 1 := by
      rw [hsub, Nat.add_div_right _ hp₁]
    have htb : a (t + p₁) = base₁ ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ +
        ((((t - off₁) / p₁ + 1 : ℕ) : ℤ)) * (step₁ ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ : ℤ) := by
      dsimp only [a]; rw [h1b]
      simp only [Option.getD_some, hdiv]
      have hfin : (⟨(t + p₁ - off₁) % p₁, Nat.mod_lt _ hp₁⟩ : Fin p₁) =
          ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ := Fin.ext hmod
      rw [hfin]
    dsimp only [s₁]; rw [hta, htb]; push_cast; ring
  have hs₂_eq : ∀ t, N ≤ t → s₂ t = (step₂ ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ : ℤ) := by
    intro t ht
    have h2a := hd₂ t (le_trans (le_max_right _ _) ht)
    have h2b := hd₂ (t + p₂) (by omega)
    have hta : a t = base₂ ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ +
        (((t - off₂) / p₂ : ℕ) : ℤ) * (step₂ ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ : ℤ) := by
      dsimp only [a]; rw [h2a]; rfl
    have hsub : t + p₂ - off₂ = (t - off₂) + p₂ := by omega
    have hmod : (t + p₂ - off₂) % p₂ = (t - off₂) % p₂ := by rw [hsub, Nat.add_mod_right]
    have hdiv : (t + p₂ - off₂) / p₂ = (t - off₂) / p₂ + 1 := by
      rw [hsub, Nat.add_div_right _ hp₂]
    have htb : a (t + p₂) = base₂ ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ +
        ((((t - off₂) / p₂ + 1 : ℕ) : ℤ)) * (step₂ ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ : ℤ) := by
      dsimp only [a]; rw [h2b]
      simp only [Option.getD_some, hdiv]
      have hfin : (⟨(t + p₂ - off₂) % p₂, Nat.mod_lt _ hp₂⟩ : Fin p₂) =
          ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ := Fin.ext hmod
      rw [hfin]
    dsimp only [s₂]; rw [hta, htb]; push_cast; ring
  have hs₁_per1 : ∀ t, N ≤ t → s₁ (t + p₁) = s₁ t := by
    intro t ht
    rw [hs₁_eq (t + p₁) (by omega), hs₁_eq t ht]
    have hfin : (⟨(t + p₁ - off₁) % p₁, Nat.mod_lt _ hp₁⟩ : Fin p₁) =
        ⟨(t - off₁) % p₁, Nat.mod_lt _ hp₁⟩ :=
      Fin.ext (by dsimp only; rw [show t + p₁ - off₁ = (t - off₁) + p₁ by omega, Nat.add_mod_right])
    rw [hfin]
  have hs₂_per2 : ∀ t, N ≤ t → s₂ (t + p₂) = s₂ t := by
    intro t ht
    rw [hs₂_eq (t + p₂) (by omega), hs₂_eq t ht]
    have hfin : (⟨(t + p₂ - off₂) % p₂, Nat.mod_lt _ hp₂⟩ : Fin p₂) =
        ⟨(t - off₂) % p₂, Nat.mod_lt _ hp₂⟩ :=
      Fin.ext (by dsimp only; rw [show t + p₂ - off₂ = (t - off₂) + p₂ by omega, Nat.add_mod_right])
    rw [hfin]
  have ha_mul1 : ∀ t, N ≤ t → ∀ m, a (t + m * p₁) = a t + (m : ℤ) * s₁ t := by
    intro t ht m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t + (m + 1) * p₁ = (t + m * p₁) + p₁ by ring]
      have hstep : a ((t + m * p₁) + p₁) - a (t + m * p₁) = s₁ (t + m * p₁) := rfl
      have hs : s₁ (t + m * p₁) = s₁ t := by
        clear hstep ih
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show t + (m + 1) * p₁ = (t + m * p₁) + p₁ by ring, hs₁_per1 _ (by omega), ihm]
      rw [hs] at hstep
      push_cast; linarith
  have ha_mul2 : ∀ t, N ≤ t → ∀ m, a (t + m * p₂) = a t + (m : ℤ) * s₂ t := by
    intro t ht m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t + (m + 1) * p₂ = (t + m * p₂) + p₂ by ring]
      have hstep : a ((t + m * p₂) + p₂) - a (t + m * p₂) = s₂ (t + m * p₂) := rfl
      have hs : s₂ (t + m * p₂) = s₂ t := by
        clear hstep ih
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show t + (m + 1) * p₂ = (t + m * p₂) + p₂ by ring, hs₂_per2 _ (by omega), ihm]
      rw [hs] at hstep
      push_cast; linarith
  -- Compare a(t + p₁ * p₂) two ways: p₂ * s₁ t = p₁ * s₂ t
  have hratio : ∀ t, N ≤ t → (p₂ : ℤ) * s₁ t = (p₁ : ℤ) * s₂ t := by
    intro t ht
    have h1 := ha_mul1 t ht p₂
    have h2 := ha_mul2 t ht p₁
    rw [mul_comm p₂ p₁] at h1
    linarith
  -- Show s₁(t + p₂) = s₁ t (and hence s₂(t + p₁) = s₂ t)
  have hs₁_per2 : ∀ t, N ≤ t → s₁ (t + p₂) = s₁ t := by
    intro t ht
    have hbd : ∃ B : ℤ, ∀ m, |s₂ (t + m * p₁)| ≤ B := by
      refine ⟨(Finset.univ.sup step₂ : ℕ), fun m => ?_⟩
      rw [hs₂_eq _ (by omega), abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.le_sup (f := step₂) (Finset.mem_univ _)
    obtain ⟨B, hB⟩ := hbd
    by_contra hne
    let m : ℕ := (|a (t + p₂) - a t| + B).toNat + 1
    have h1 := ha_mul1 (t + p₂) (by omega) m
    have h2 := ha_mul1 t ht m
    have h3 : a (t + m * p₁ + p₂) - a (t + m * p₁) = s₂ (t + m * p₁) := rfl
    have heq : (m : ℤ) * (s₁ (t + p₂) - s₁ t) = s₂ (t + m * p₁) - (a (t + p₂) - a t) := by
      rw [show t + p₂ + m * p₁ = t + m * p₁ + p₂ by omega] at h1
      linarith
    have habs1 : |(m : ℤ) * (s₁ (t + p₂) - s₁ t)| ≥ (m : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hge1 : 1 ≤ |s₁ (t + p₂) - s₁ t| := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      nlinarith
    have habs2 : |s₂ (t + m * p₁) - (a (t + p₂) - a t)| ≤ B + |a (t + p₂) - a t| := by
      have := abs_sub (s₂ (t + m * p₁)) (a (t + p₂) - a t)
      have := hB m
      linarith
    rw [heq] at habs1
    have hnn_m : 0 ≤ |a (t + p₂) - a t| + B := by
      have h0 : 0 ≤ |a (t + p₂) - a t| := abs_nonneg _
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
      linarith
    have hm_val : (m : ℤ) = |a (t + p₂) - a t| + B + 1 := by
      dsimp [m]; rw [Int.toNat_of_nonneg hnn_m]
    linarith
  have hs₂_per1 : ∀ t, N ≤ t → s₂ (t + p₁) = s₂ t := by
    intro t ht
    have h1 := hratio (t + p₁) (by omega)
    have h2 := hratio t ht
    rw [hs₁_per1 t ht] at h1
    exact mul_left_cancel₀ (by omega : (p₁ : ℤ) ≠ 0) (by linarith)
  -- Express g = gcd p₁ p₂ as u * p₁ - v * p₂ with u, v : ℕ
  let g := Nat.gcd p₁ p₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p₂ hp₁
  have hbez : ∃ u v : ℕ, u * p₁ = v * p₂ + g := by
    have hgcd := Nat.gcd_eq_gcd_ab p₁ p₂
    set A := Nat.gcdA p₁ p₂
    set B := Nat.gcdB p₁ p₂
    let k : ℕ := (max (-A) B).toNat + 1
    let u : ℕ := (A + (k : ℤ) * (p₂ : ℤ)).toNat
    let v : ℕ := ((k : ℤ) * (p₁ : ℤ) - B).toNat
    have hu_nn : 0 ≤ A + (k : ℤ) * (p₂ : ℤ) := by
      have : (k : ℤ) ≥ -A := by dsimp [k]; omega
      nlinarith
    have hv_nn : 0 ≤ (k : ℤ) * (p₁ : ℤ) - B := by
      have : (k : ℤ) ≥ B := by dsimp [k]; omega
      nlinarith
    refine ⟨u, v, ?_⟩
    have hu_cast : (u : ℤ) = A + (k : ℤ) * (p₂ : ℤ) := Int.toNat_of_nonneg hu_nn
    have hv_cast : (v : ℤ) = (k : ℤ) * (p₁ : ℤ) - B := Int.toNat_of_nonneg hv_nn
    have heq : (u : ℤ) * (p₁ : ℤ) = (v : ℤ) * (p₂ : ℤ) + (g : ℤ) := by
      rw [hu_cast, hv_cast]
      dsimp only [g]
      linear_combination -hgcd
    exact_mod_cast heq
  obtain ⟨u, v, huv⟩ := hbez
  -- Any function periodic with both p₁ and p₂ on [N, ∞) is periodic with g!
  have per_g : ∀ (f : ℕ → ℤ),
      (∀ t, N ≤ t → f (t + p₁) = f t) → (∀ t, N ≤ t → f (t + p₂) = f t) →
      ∀ t, N ≤ t → f (t + g) = f t := by
    intro f hf1 hf2 t ht
    have hm1 : ∀ t, N ≤ t → ∀ m, f (t + m * p₁) = f t := by
      intro t ht m
      induction m with
      | zero => simp
      | succ m ih => rw [show t + (m + 1) * p₁ = (t + m * p₁) + p₁ by ring, hf1 _ (by omega), ih]
    have hm2 : ∀ t, N ≤ t → ∀ m, f (t + m * p₂) = f t := by
      intro t ht m
      induction m with
      | zero => simp
      | succ m ih => rw [show t + (m + 1) * p₂ = (t + m * p₂) + p₂ by ring, hf2 _ (by omega), ih]
    have h1 := hm1 t ht u
    have h2 := hm2 (t + g) (by omega) v
    rw [show t + g + v * p₂ = t + u * p₁ by omega] at h2
    rw [← h2, h1]
  have hs₁_perg := per_g s₁ hs₁_per1 hs₁_per2
  have hs₂_perg := per_g s₂ hs₂_per1 hs₂_per2
  -- Compute a(t + g) - a t = u * s₁ t - v * s₂ t >= 0 and periodic with g!
  let sg : ℕ → ℤ := fun t => (u : ℤ) * s₁ t - (v : ℤ) * s₂ t
  have hdiff_g : ∀ t, N ≤ t → a (t + g) - a t = sg t := by
    intro t ht
    have h1 := ha_mul1 t ht u
    have h2 := ha_mul2 (t + g) (by omega) v
    rw [show t + g + v * p₂ = t + u * p₁ by omega] at h2
    rw [hs₂_perg t ht] at h2
    dsimp only [sg]; linarith
  have hsg_nn : ∀ t, N ≤ t → 0 ≤ sg t := by
    intro t ht
    have h1 : (p₂ : ℤ) * sg t = (g : ℤ) * s₂ t := by
      dsimp only [sg]
      have hrat := hratio t ht
      have huv' : (u : ℤ) * (p₁ : ℤ) = (v : ℤ) * (p₂ : ℤ) + (g : ℤ) := by exact_mod_cast huv
      calc (p₂ : ℤ) * ((u : ℤ) * s₁ t - (v : ℤ) * s₂ t)
          = (u : ℤ) * ((p₂ : ℤ) * s₁ t) - (v : ℤ) * (p₂ : ℤ) * s₂ t := by ring
        _ = (u : ℤ) * ((p₁ : ℤ) * s₂ t) - (v : ℤ) * (p₂ : ℤ) * s₂ t := by rw [hrat]
        _ = ((u : ℤ) * (p₁ : ℤ) - (v : ℤ) * (p₂ : ℤ)) * s₂ t := by ring
        _ = (g : ℤ) * s₂ t := by rw [huv']; ring
    have hs2_nn : 0 ≤ s₂ t := by rw [hs₂_eq t ht]; exact Nat.cast_nonneg _
    have hmul_nn : 0 ≤ (p₂ : ℤ) * sg t := by rw [h1]; positivity
    exact nonneg_of_mul_nonneg_right hmul_nn (by omega)
  have hsg_per : ∀ t, N ≤ t → sg (t + g) = sg t := by
    intro t ht
    dsimp only [sg]
    rw [hs₁_perg t ht, hs₂_perg t ht]
  -- Build Expands x g baseG stepG with offset N!
  let baseG : Fin g → ℤ := fun i => a (N + i.val)
  let stepG : Fin g → ℕ := fun i => (sg (N + i.val)).toNat
  refine ⟨baseG, stepG, hg_pos, N, fun b i => ?_⟩
  rw [ha_some _ (by omega)]
  congr 1
  induction b with
  | zero => simp [baseG]
  | succ b ih =>
    rw [show N + (b + 1) * g + i.val = (N + b * g + i.val) + g by ring]
    have hstep := hdiff_g (N + b * g + i.val) (by omega)
    have hsg_b : sg (N + b * g + i.val) = sg (N + i.val) := by
      clear hstep ih
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [show N + (b + 1) * g + i.val = (N + b * g + i.val) + g by ring,
          hsg_per _ (by omega), ihb]
    have hcast : (stepG i : ℤ) = sg (N + i.val) :=
      Int.toNat_of_nonneg (hsg_nn (N + i.val) (by omega))
    rw [hsg_b, ← hcast] at hstep
    push_cast; linarith

private lemma minimal_period_dvd {x : ℝ} {p : ℕ}
    (hp : HasPeriod x p) (hmin : ∀ q, HasPeriod x q → p ≤ q) :
    ∀ q, HasPeriod x q → p ∣ q := by
  intro q hq
  have hg := hasPeriod_gcd hp hq
  have hle1 : p ≤ Nat.gcd p q := hmin _ hg
  have hp_pos : 0 < p := hp.choose_spec.choose_spec.1
  have hle2 : Nat.gcd p q ≤ p := Nat.gcd_le_left q hp_pos
  have heq : Nat.gcd p q = p := le_antisymm hle2 hle1
  rw [← heq]
  exact Nat.gcd_dvd_right p q

private lemma constSet_subset {x : ℝ} {p₁ p₂ : ℕ}
    {base₁ : Fin p₁ → ℤ} {step₁ : Fin p₁ → ℕ}
    {base₂ : Fin p₂ → ℤ} {step₂ : Fin p₂ → ℕ}
    (h1 : Expands x p₁ base₁ step₁) (h2 : Expands x p₂ base₂ step₂) :
    {z : ℤ | ∃ i, step₁ i = 0 ∧ z = base₁ i} ⊆ {z : ℤ | ∃ j, step₂ j = 0 ∧ z = base₂ j} := by
  obtain ⟨hp₁, off₁, hd₁⟩ := h1
  obtain ⟨hp₂, off₂, hd₂⟩ := h2
  rintro z ⟨i, hsi, rfl⟩
  let b₀ := off₂ + 1
  let t₀ := off₁ + b₀ * p₁ + i.val
  have ht₀ : off₂ ≤ t₀ := by
    have : b₀ ≤ b₀ * p₁ := Nat.le_mul_of_pos_right _ hp₁
    dsimp only [t₀]; omega
  let b₂ := (t₀ - off₂) / p₂
  let j : Fin p₂ := ⟨(t₀ - off₂) % p₂, Nat.mod_lt _ hp₂⟩
  have hidx0 : off₂ + b₂ * p₂ + j.val = t₀ := by
    have hdm := Nat.div_add_mod (t₀ - off₂) p₂
    rw [Nat.mul_comm] at hdm
    dsimp only [b₂, j]; omega
  have h0 : base₁ i = base₂ j + (b₂ : ℤ) * (step₂ j : ℤ) := by
    have ha := hd₁ b₀ i
    have hb := hd₂ b₂ j
    rw [hidx0] at hb
    rw [ha] at hb
    simp only [hsi, Int.ofNat_zero, mul_zero, add_zero, Option.some.injEq] at hb
    exact hb
  have h1' : base₁ i = base₂ j + ((b₂ + p₁ : ℕ) : ℤ) * (step₂ j : ℤ) := by
    have ha := hd₁ (b₀ + p₂) i
    have hb := hd₂ (b₂ + p₁) j
    have hidx1 : off₂ + (b₂ + p₁) * p₂ + j.val = off₁ + (b₀ + p₂) * p₁ + i.val := by
      dsimp [t₀] at hidx0; linarith
    rw [hidx1, ha] at hb
    simp only [hsi, Int.ofNat_zero, mul_zero, add_zero, Option.some.injEq] at hb
    exact hb
  have hsj : step₂ j = 0 := by
    have : (p₁ : ℤ) * (step₂ j : ℤ) = 0 := by push_cast at h1'; linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · exact_mod_cast h
  refine ⟨j, hsj, ?_⟩
  rw [hsj] at h0
  simpa using h0

private lemma constSet_eq {x : ℝ} {p₁ p₂ : ℕ}
    {base₁ : Fin p₁ → ℤ} {step₁ : Fin p₁ → ℕ}
    {base₂ : Fin p₂ → ℤ} {step₂ : Fin p₂ → ℕ}
    (h1 : Expands x p₁ base₁ step₁) (h2 : Expands x p₂ base₂ step₂) :
    {z : ℤ | ∃ i, step₁ i = 0 ∧ z = base₁ i} = {z : ℤ | ∃ j, step₂ j = 0 ∧ z = base₂ j} :=
  Set.Subset.antisymm (constSet_subset h1 h2) (constSet_subset h2 h1)

/-! ## 5. Lambert matrix orbit with exact unimodular factorization -/

private def lamMat (M₀ : Mat2) : ℕ → Mat2
  | 0 => M₀
  | k + 1 => (lamMat M₀ k).mul (Mat2.S ((4 * k + 2 : ℕ) : ℤ))

private def lamStepProd (a : ℕ) : ℕ → Mat2
  | 0 => Mat2.I
  | len + 1 => (lamStepProd a len).mul (Mat2.S ((4 * (a + len) + 2 : ℕ) : ℤ))

private lemma lamStepProd_add (a m₁ m₂ : ℕ) :
    lamStepProd a (m₁ + m₂) = (lamStepProd a m₁).mul (lamStepProd (a + m₁) m₂) := by
  induction m₂ with
  | zero => simp [lamStepProd, Mat2.mul_I]
  | succ m₂ ih =>
    rw [← Nat.add_assoc, lamStepProd, ih, lamStepProd, Mat2.mul_assoc, Nat.add_assoc]

private lemma lamMat_eq_mul_stepProd (M₀ : Mat2) (k : ℕ) :
    lamMat M₀ k = M₀.mul (lamStepProd 0 k) := by
  induction k with
  | zero => simp [lamMat, lamStepProd, Mat2.mul_I]
  | succ k ih =>
    simp only [lamMat, ih, lamStepProd, Nat.zero_add, Mat2.mul_assoc]

private lemma lamMat_det_abs (M₀ : Mat2) (k : ℕ) :
    (lamMat M₀ k).det.natAbs = M₀.det.natAbs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lamMat, Mat2.det_mul, Mat2.det_S, mul_neg_one, Int.natAbs_neg, ih]

private lemma lamMat_cd_step (M₀ : Mat2) (k : ℕ) :
    (lamMat M₀ (k + 1)).c = ((4 * k + 2 : ℕ) : ℤ) * (lamMat M₀ k).c + (lamMat M₀ k).d ∧
    (lamMat M₀ (k + 1)).d = (lamMat M₀ k).c := by
  simp [lamMat, Mat2.mul, Mat2.S, mul_comm]

private lemma lamMat_eventually_growing (M₀ : Mat2) (hdet : M₀.det ≠ 0) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      (lamMat M₀ k).d.natAbs < (lamMat M₀ k).c.natAbs := by
  have persist : ∀ k, 1 ≤ k → (lamMat M₀ k).d.natAbs < (lamMat M₀ k).c.natAbs →
      ∀ j, k ≤ j → (lamMat M₀ j).d.natAbs < (lamMat M₀ j).c.natAbs := by
    intro k hk hlt j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction m with
    | zero => simpa using hlt
    | succ m ih =>
      have h1 := ih (by omega)
      rw [← Nat.add_assoc]
      obtain ⟨hc, hd⟩ := lamMat_cd_step M₀ (k + m)
      have hcoeff : 6 ≤ 4 * (k + m) + 2 := by omega
      rw [hc, hd]
      have htri : ((4 * (k + m) + 2 : ℕ) : ℤ).natAbs * (lamMat M₀ (k + m)).c.natAbs ≤
          (((4 * (k + m) + 2 : ℕ) : ℤ) * (lamMat M₀ (k + m)).c +
            (lamMat M₀ (k + m)).d).natAbs + (lamMat M₀ (k + m)).d.natAbs := by
        have := Int.natAbs_add_le
          (((4 * (k + m) + 2 : ℕ) : ℤ) * (lamMat M₀ (k + m)).c + (lamMat M₀ (k + m)).d)
          (-(lamMat M₀ (k + m)).d)
        simp only [add_neg_cancel_right, Int.natAbs_neg, Int.natAbs_mul] at this
        exact this
      simp only [Int.natAbs_natCast] at htri
      have h3c : 6 * (lamMat M₀ (k + m)).c.natAbs ≤
          (4 * (k + m) + 2) * (lamMat M₀ (k + m)).c.natAbs :=
        Nat.mul_le_mul_right _ hcoeff
      omega
  suffices hfind : ∀ B : ℕ, ∀ k, 1 ≤ k → (lamMat M₀ k).d.natAbs ≤ B →
      ∃ j, 1 ≤ j ∧ (lamMat M₀ j).d.natAbs < (lamMat M₀ j).c.natAbs by
    obtain ⟨j, hj1, hjlt⟩ := hfind (lamMat M₀ 1).d.natAbs 1 le_rfl le_rfl
    exact ⟨j, persist j hj1 hjlt⟩
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro k hk hB
    by_cases hlt : (lamMat M₀ k).d.natAbs < (lamMat M₀ k).c.natAbs
    · exact ⟨k, hk, hlt⟩
    · by_cases hc0 : (lamMat M₀ k).c = 0
      · have hd0 : (lamMat M₀ k).d ≠ 0 := by
          intro hd0
          have hdk : (lamMat M₀ k).det.natAbs = M₀.det.natAbs := lamMat_det_abs M₀ k
          have : (lamMat M₀ k).det = 0 := by simp [Mat2.det, hc0, hd0]
          rw [this] at hdk
          exact hdet (Int.natAbs_eq_zero.mp hdk.symm)
        obtain ⟨hc', hd'⟩ := lamMat_cd_step M₀ k
        refine ⟨k + 1, by omega, ?_⟩
        rw [hc', hd', hc0]
        simp [Int.natAbs_pos.mpr hd0]
      · by_cases heq : (lamMat M₀ k).d.natAbs = (lamMat M₀ k).c.natAbs
        · obtain ⟨hc', hd'⟩ := lamMat_cd_step M₀ k
          have hcoeff : 6 ≤ 4 * k + 2 := by omega
          have hcpos : 0 < (lamMat M₀ k).c.natAbs := Int.natAbs_pos.mpr hc0
          have htri : ((4 * k + 2 : ℕ) : ℤ).natAbs * (lamMat M₀ k).c.natAbs ≤
              (((4 * k + 2 : ℕ) : ℤ) * (lamMat M₀ k).c + (lamMat M₀ k).d).natAbs +
              (lamMat M₀ k).d.natAbs := by
            have := Int.natAbs_add_le
              (((4 * k + 2 : ℕ) : ℤ) * (lamMat M₀ k).c + (lamMat M₀ k).d)
              (-(lamMat M₀ k).d)
            simp only [add_neg_cancel_right, Int.natAbs_neg, Int.natAbs_mul] at this
            exact this
          simp only [Int.natAbs_natCast] at htri
          have h3c : 6 * (lamMat M₀ k).c.natAbs ≤ (4 * k + 2) * (lamMat M₀ k).c.natAbs :=
            Nat.mul_le_mul_right _ hcoeff
          refine ⟨k + 1, by omega, ?_⟩
          rw [hc', hd']
          omega
        · have hstrict : (lamMat M₀ k).c.natAbs < B := by omega
          obtain ⟨_, hd'⟩ := lamMat_cd_step M₀ k
          exact ih (lamMat M₀ k).c.natAbs hstrict (k + 1) (by omega) (by rw [hd'])

private lemma lamMat_act_eq (M₀ : Mat2) :
    ∀ k, (lamMat M₀ k).act (lamT k) = M₀.act (lamT 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, lamMat]
    have ht1 : lamT (k + 1) ≠ 0 := (lamT_pos (k + 1)).ne'
    have hS : (Mat2.S ((4 * k + 2 : ℕ) : ℤ)).act (lamT (k + 1)) = lamT k := by
      rw [Mat2.S_act _ ht1, lamT_rec k]; push_cast; rfl
    have hdenS : ((Mat2.S ((4 * k + 2 : ℕ) : ℤ)).c : ℝ) * lamT (k + 1) +
        ((Mat2.S ((4 * k + 2 : ℕ) : ℤ)).d : ℝ) ≠ 0 := by
      simpa [Mat2.S] using ht1
    rw [Mat2.mul_act _ _ hdenS, hS]

private lemma initial_reduction (M₀ : Mat2) (hdet : M₀.det ≠ 0) :
    let K := M₀.det.natAbs
    ∃ (k₀ : ℕ) (pref : List ℤ) (U₀ : Mat2) (A D : ℕ) (B : ℤ),
      3 * K + 1 ≤ k₀ ∧
      (∀ d ∈ pref.tail, 1 ≤ d) ∧
      U₀.det.natAbs = 1 ∧
      lamMat M₀ k₀ = U₀.mul ⟨(A : ℤ), B, 0, (D : ℤ)⟩ ∧
      0 < A ∧ 0 < D ∧ A * D = K ∧
      |B| ≤ 2 * (K : ℤ) ∧
      M₀.act (lamT 0) =
        (Mat2.listProd pref).act (((A : ℝ) * lamT k₀ + (B : ℝ)) / (D : ℝ)) := by
  intro K
  have hKpos : 0 < K := Int.natAbs_pos.mpr hdet
  obtain ⟨k₁, hk₁⟩ := lamMat_eventually_growing M₀ hdet
  let k₀ := max k₁ (3 * K + 1)
  have hk₀_1 : k₁ ≤ k₀ := le_max_left _ _
  have hk₀_2 : 3 * K + 1 ≤ k₀ := le_max_right _ _
  let Mk := lamMat M₀ k₀
  have hlt : Mk.d.natAbs < Mk.c.natAbs := hk₁ k₀ hk₀_1
  have hc_ne : Mk.c ≠ 0 := by
    intro h; rw [h] at hlt; simp at hlt
  let sgn : ℤ := if 0 < Mk.c then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let M : Mat2 := Mk.smul sgn
  have hMc_pos : 0 < M.c := by
    dsimp [M, Mat2.smul, sgn]; split_ifs <;> omega
  have hMd_lt : M.d.natAbs < M.c.natAbs := by
    dsimp [M, Mat2.smul, sgn]; split_ifs <;> simpa [Int.natAbs_neg] using hlt
  have hMdet_abs : M.det.natAbs = K := by
    have h1 : M.det = Mk.det := by
      dsimp [M]; rw [Mat2.det_smul, show sgn ^ 2 = sgn * sgn by ring, hsgn_sq, one_mul]
    rw [h1]; exact lamMat_det_abs M₀ k₀
  have hM_act : M.act (lamT k₀) = Mk.act (lamT k₀) := by
    dsimp [M, Mat2.smul, Mat2.act, sgn]
    split_ifs
    · simp
    · simp only [Int.cast_neg, neg_mul, one_mul]
      rw [show -((Mk.a : ℝ) * lamT k₀) + -(Mk.b : ℝ) =
            -((Mk.a : ℝ) * lamT k₀ + (Mk.b : ℝ)) by ring,
          show -((Mk.c : ℝ) * lamT k₀) + -(Mk.d : ℝ) =
            -((Mk.c : ℝ) * lamT k₀ + (Mk.d : ℝ)) by ring,
          neg_div_neg_eq]
  let A : ℕ := Int.gcd M.a M.c
  have hApos : 0 < A := by
    have : 0 < M.c.natAbs := Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.gcd_pos_of_pos_right _ this
  have hA_dvd_a : (A : ℤ) ∣ M.a := Int.gcd_dvd_left M.a M.c
  have hA_dvd_c : (A : ℤ) ∣ M.c := Int.gcd_dvd_right M.a M.c
  let P : ℤ := M.a / (A : ℤ)
  let Q : ℕ := M.c.natAbs / A
  have hQpos : 0 < Q := by
    have h1 : A ∣ M.c.natAbs := Int.natAbs_dvd_natAbs.mpr hA_dvd_c
    have h2 : 0 < M.c.natAbs := Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd h2 h1) hApos
  have hMa : M.a = (A : ℤ) * P := (Int.mul_ediv_cancel' hA_dvd_a).symm
  have hMc : M.c = (A : ℤ) * (Q : ℤ) := by
    have h1 : M.c = (M.c.natAbs : ℤ) := (Int.natAbs_of_nonneg hMc_pos.le).symm
    have h2 : A * Q = M.c.natAbs := Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hA_dvd_c)
    rw [h1]; exact_mod_cast h2.symm
  have hcop : Int.gcd P (Q : ℤ) = 1 := by
    have h1 : Int.gcd M.a M.c = A * Int.gcd P (Q : ℤ) := by
      rw [hMa, hMc]; simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  have hA_dvd_K : A ∣ K := by
    rw [← hMdet_abs]
    have : (A : ℤ) ∣ M.det := by
      unfold Mat2.det
      exact dvd_sub (dvd_mul_of_dvd_left hA_dvd_a _) (dvd_mul_of_dvd_right hA_dvd_c _)
    exact Int.natAbs_dvd_natAbs.mpr this
  let D : ℕ := K / A
  have hAD : A * D = K := Nat.mul_div_cancel' hA_dvd_K
  have hDpos : 0 < D := by
    by_contra h; push Not at h
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h
    rw [hD0, mul_zero] at hAD; omega
  let wantOdd : Bool := decide (M.det < 0)
  let pref := parityCF P Q wantOdd
  obtain ⟨_, hpref_tail, hVa, hVc, hVd0, hVdle, hVdet⟩ := parityCF_spec P Q hQpos hcop wantOdd
  set V := Mat2.listProd pref
  have hMdet_sign : M.det = (if wantOdd then -1 else 1) * (K : ℤ) := by
    dsimp [wantOdd]
    have hK_eq : (K : ℤ) = |M.det| := by rw [← hMdet_abs]; exact Int.natCast_natAbs M.det
    rw [hK_eq]
    by_cases hneg : M.det < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hQ_dvd : (Q : ℤ) ∣ M.d - (D : ℤ) * V.d := by
    have h1 : (A : ℤ) * (P * M.d - (Q : ℤ) * M.b) = M.det := by
      unfold Mat2.det; rw [hMa, hMc]; ring
    have h2 : P * M.d - (Q : ℤ) * M.b = (if wantOdd then -1 else 1) * (D : ℤ) := by
      have hK' : (K : ℤ) = (A : ℤ) * (D : ℤ) := by exact_mod_cast hAD.symm
      rw [hMdet_sign, hK'] at h1
      exact mul_left_cancel₀ (by omega : (A : ℤ) ≠ 0) (by linear_combination h1)
    have h3 : P * V.d - (Q : ℤ) * V.b = (if wantOdd then -1 else 1) := by
      rw [← hVdet, Mat2.det, hVa, hVc]; ring
    have h4 : P * (M.d - (D : ℤ) * V.d) = (Q : ℤ) * (M.b - (D : ℤ) * V.b) := by
      linear_combination h2 - (D : ℤ) * h3
    have hQdvdP : (Q : ℤ) ∣ P * (M.d - (D : ℤ) * V.d) := ⟨M.b - (D : ℤ) * V.b, h4⟩
    have hcop_sym : IsCoprime (Q : ℤ) P := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    exact hcop_sym.dvd_of_dvd_mul_left hQdvdP
  let B : ℤ := (M.d - (D : ℤ) * V.d) / (Q : ℤ)
  have hB_eq : M.d = B * (Q : ℤ) + (D : ℤ) * V.d := by
    have h1 : (Q : ℤ) * B = M.d - (D : ℤ) * V.d := Int.mul_ediv_cancel' hQ_dvd
    linarith
  have hMb_eq : M.b = B * P + (D : ℤ) * V.b := by
    have h1 : (A : ℤ) * (P * M.d - (Q : ℤ) * M.b) = M.det := by
      unfold Mat2.det; rw [hMa, hMc]; ring
    have h2 : P * M.d - (Q : ℤ) * M.b = (if wantOdd then -1 else 1) * (D : ℤ) := by
      have hK' : (K : ℤ) = (A : ℤ) * (D : ℤ) := by exact_mod_cast hAD.symm
      rw [hMdet_sign, hK'] at h1
      exact mul_left_cancel₀ (by omega : (A : ℤ) ≠ 0) (by linear_combination h1)
    have h3 : P * V.d - (Q : ℤ) * V.b = (if wantOdd then -1 else 1) := by
      rw [← hVdet, Mat2.det, hVa, hVc]; ring
    have h4 : (Q : ℤ) * M.b = (Q : ℤ) * (B * P + (D : ℤ) * V.b) := by
      linear_combination -h2 + (D : ℤ) * h3 + P * hB_eq
    exact mul_left_cancel₀ (by omega : (Q : ℤ) ≠ 0) h4
  have hMat_eq : M = V.mul ⟨(A : ℤ), B, 0, (D : ℤ)⟩ := by
    apply Mat2.ext
    · simp only [Mat2.mul, mul_zero, add_zero, hVa]; linarith
    · simp only [Mat2.mul, hVa]; linarith
    · simp only [Mat2.mul, mul_zero, add_zero, hVc]; linarith
    · simp only [Mat2.mul, hVc]; linarith
  have hMk_eq : Mk = (V.smul sgn).mul ⟨(A : ℤ), B, 0, (D : ℤ)⟩ := by
    rw [Mat2.smul_mul, ← hMat_eq]
    dsimp [M]; rw [Mat2.smul_smul, hsgn_sq, Mat2.one_smul]
  have hU₀_det : (V.smul sgn).det.natAbs = 1 := by
    rw [Mat2.det_smul, show sgn ^ 2 = sgn * sgn by ring, hsgn_sq, one_mul, hVdet]
    cases wantOdd <;> decide
  have hB_bound : |B| ≤ 2 * (K : ℤ) := by
    have h1 : |B| * (Q : ℤ) = |B * (Q : ℤ)| := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (Q : ℤ))]
    have h2 : |M.d| ≤ (A : ℤ) * (Q : ℤ) := by
      have h3 : (M.d.natAbs : ℤ) ≤ (M.c.natAbs : ℤ) := by exact_mod_cast hMd_lt.le
      rw [Int.natCast_natAbs, Int.natCast_natAbs] at h3
      rw [hMc, abs_of_pos (by positivity : (0 : ℤ) < (A : ℤ) * (Q : ℤ))] at h3
      exact h3
    have h3 : |(D : ℤ) * V.d| ≤ (D : ℤ) * (Q : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hVdle (by omega)
    have h4 : |B * (Q : ℤ)| ≤ |M.d| + |(D : ℤ) * V.d| := by
      have : B * (Q : ℤ) = M.d - (D : ℤ) * V.d := by linarith
      rw [this]; exact abs_sub M.d ((D : ℤ) * V.d)
    have h5 : |B| * (Q : ℤ) ≤ ((A : ℤ) + (D : ℤ)) * (Q : ℤ) := by linarith
    have h6 : |B| ≤ (A : ℤ) + (D : ℤ) := le_of_mul_le_mul_right h5 (by omega)
    have hAK : A ≤ K := Nat.le_of_dvd hKpos hA_dvd_K
    have hDK : D ≤ K := Nat.div_le_self K A
    omega
  refine ⟨k₀, pref, V.smul sgn, A, D, B, hk₀_2, hpref_tail, hU₀_det, hMk_eq, hApos, hDpos, hAD, hB_bound, ?_⟩
  rw [← lamMat_act_eq M₀ k₀, ← hM_act, hMat_eq]
  have hD_ne : ((0 : ℤ) : ℝ) * lamT k₀ + ((D : ℤ) : ℝ) ≠ 0 := by
    simp only [Int.cast_zero, zero_mul, zero_add]
    exact_mod_cast hDpos.ne'
  rw [Mat2.mul_act V ⟨(A : ℤ), B, 0, (D : ℤ)⟩ hD_ne]
  congr 1; simp [Mat2.act]

private structure State (K : ℕ) where
  A : ℕ
  B : ℤ
  D : ℕ
  m : Fin K
  deriving DecidableEq

private def nextDigitData (K : ℕ) (A D : ℕ) (B : ℤ) (k : ℕ) :
    ℤ × List ℤ × ℕ × ℤ × ℕ :=
  let c : ℤ := ((4 * k + 2 : ℕ) : ℤ)
  let num : ℤ := (A : ℤ) * c + B
  let q : ℤ := num / (D : ℤ)
  let r : ℕ := (num % (D : ℤ)).toNat
  let g : ℕ := Nat.gcd D r
  let Q₁ : ℕ := D / g
  let R₁ : ℕ := r / g
  let tl : List ℤ := evenTail Q₁ R₁
  let Q'₁ : ℤ := (Mat2.listProd tl).b
  (q, tl, g, -((A : ℤ) * Q'₁), K / g)

private lemma nextDigitData_step (K : ℕ) (hK : 0 < K)
    (A D : ℕ) (B : ℤ) (k : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hAD : A * D = K)
    (hk : 3 * K + 1 ≤ k) :
    let res := nextDigitData K A D B k
    let q := res.1
    let tl := res.2.1
    let A' := res.2.2.1
    let B' := res.2.2.2.1
    let D' := res.2.2.2.2
    tl.length % 2 = 0 ∧
    (∀ d ∈ tl, 1 ≤ d) ∧
    (∀ d ∈ tl, d ≤ (K : ℤ) - 1) ∧
    0 < A' ∧ 0 < D' ∧ A' * D' = K ∧
    -(D' : ℤ) < B' ∧ B' ≤ 0 ∧
    1 < ((A' : ℝ) * lamT (k + 1) + (B' : ℝ)) / (D' : ℝ) ∧
    (Mat2.listProd (q :: tl)).mul ⟨(A' : ℤ), B', 0, (D' : ℤ)⟩ =
      (Mat2.mk (A : ℤ) B 0 (D : ℤ)).mul (Mat2.S ((4 * k + 2 : ℕ) : ℤ)) ∧
    ((A : ℝ) * lamT k + (B : ℝ)) / (D : ℝ) =
      (Mat2.listProd (q :: tl)).act (((A' : ℝ) * lamT (k + 1) + (B' : ℝ)) / (D' : ℝ)) := by
  dsimp only [nextDigitData]
  set c : ℤ := ((4 * k + 2 : ℕ) : ℤ)
  set num : ℤ := (A : ℤ) * c + B
  set q : ℤ := num / (D : ℤ)
  set r : ℕ := (num % (D : ℤ)).toNat
  set g : ℕ := Nat.gcd D r
  set Q₁ : ℕ := D / g
  set R₁ : ℕ := r / g
  set tl : List ℤ := evenTail Q₁ R₁
  set W : Mat2 := Mat2.listProd tl
  have hr_nn : 0 ≤ num % (D : ℤ) := Int.emod_nonneg num (by omega)
  have hr_lt : num % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos num (by omega)
  have hr_cast : (r : ℤ) = num % (D : ℤ) := Int.toNat_of_nonneg hr_nn
  have hnum_eq : num = q * (D : ℤ) + (r : ℤ) := by
    have := Int.emod_add_mul_ediv num (D : ℤ)
    rw [← hr_cast] at this; linarith
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hD
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_left D r
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_right D r
  have hg_dvd_K : g ∣ K := dvd_trans hg_dvd_D (by rw [← hAD]; exact dvd_mul_left D A)
  have hQ₁_pos : 0 < Q₁ := Nat.div_pos (Nat.le_of_dvd hD hg_dvd_D) hg_pos
  have hgQ₁ : g * Q₁ = D := Nat.mul_div_cancel' hg_dvd_D
  have hgR₁ : g * R₁ = r := Nat.mul_div_cancel' hg_dvd_r
  have hR₁_lt : R₁ < Q₁ := by
    have : g * R₁ < g * Q₁ := by rw [hgR₁, hgQ₁]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop : Nat.Coprime R₁ Q₁ := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  obtain ⟨htl_even, htl_pos, hWa, hWc, hWb0, hWblt, hWdet⟩ := evenTail_spec Q₁ R₁ hQ₁_pos hR₁_lt hcop
  have hQ₁_le_K : Q₁ ≤ K := calc
    Q₁ ≤ D := Nat.div_le_self D g
    _ ≤ A * D := Nat.le_mul_of_pos_left _ hA
    _ = K := hAD
  have htl_le : ∀ d ∈ tl, d ≤ (K : ℤ) - 1 := by
    intro d hd
    have := evenTail_le Q₁ R₁ hQ₁_pos hR₁_lt d hd
    omega
  set D' : ℕ := K / g
  have hgD' : g * D' = K := Nat.mul_div_cancel' hg_dvd_K
  have hD'_pos : 0 < D' := by
    by_contra h; push Not at h
    have hD'0 : D' = 0 := Nat.eq_zero_of_le_zero h
    rw [hD'0, mul_zero] at hgD'; omega
  have hD'_eq : D' = A * Q₁ := by
    have : g * D' = g * (A * Q₁) := by
      calc g * D' = K := hgD'
        _ = A * D := hAD.symm
        _ = A * (g * Q₁) := by rw [hgQ₁]
        _ = g * (A * Q₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  set B' : ℤ := -((A : ℤ) * W.b)
  have hB'_le : B' ≤ 0 := by dsimp [B']; nlinarith
  have hB'_gt : -(D' : ℤ) < B' := by
    dsimp [B']; rw [hD'_eq]; push_cast; nlinarith
  have ht_ge : ((4 * (k + 1) + 2 : ℕ) : ℝ) ≤ lamT (k + 1) := lamT_ge (k + 1)
  have hD'_le_K : D' ≤ K := Nat.div_le_self K g
  have hy'_gt1 : 1 < ((g : ℝ) * lamT (k + 1) + (B' : ℝ)) / (D' : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (D' : ℝ))]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hD'K : (D' : ℝ) ≤ (K : ℝ) := by exact_mod_cast hD'_le_K
    have hB'gt' : -((D' : ℝ)) < (B' : ℝ) := by exact_mod_cast hB'_gt
    have ht_big : 2 * (K : ℝ) < lamT (k + 1) := by
      have : 2 * K < 4 * (k + 1) + 2 := by omega
      have : (2 * (K : ℝ)) < ((4 * (k + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  set V : Mat2 := Mat2.listProd (q :: tl)
  have hV_eq : V = (Mat2.S q).mul W := rfl
  have hmat_rhs : (Mat2.mk (A : ℤ) B 0 (D : ℤ)).mul (Mat2.S c) = ⟨num, (A : ℤ), (D : ℤ), 0⟩ := by
    apply Mat2.ext <;> simp [Mat2.mul, Mat2.S, num]
  have hmat : V.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩ = ⟨num, (A : ℤ), (D : ℤ), 0⟩ := by
    rw [hV_eq, Mat2.mul_assoc]
    have hWmul : W.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩ = ⟨(D : ℤ), 0, (r : ℤ), (A : ℤ)⟩ := by
      apply Mat2.ext
      · simp only [Mat2.mul, mul_zero, add_zero]
        rw [hWa]; exact_mod_cast (mul_comm Q₁ g ▸ hgQ₁)
      · simp only [Mat2.mul, B']
        rw [hWa, hD'_eq]; push_cast; ring
      · simp only [Mat2.mul, mul_zero, add_zero]
        rw [hWc]; exact_mod_cast (mul_comm R₁ g ▸ hgR₁)
      · simp only [Mat2.mul, B']
        have hdet1 : (Q₁ : ℤ) * W.d - W.b * (R₁ : ℤ) = 1 := by
          rw [← hWa, ← hWc]; exact hWdet
        rw [hWc, hD'_eq]; push_cast
        linear_combination (A : ℤ) * hdet1
    rw [hWmul]
    apply Mat2.ext
    · simp only [Mat2.S, Mat2.mul, one_mul]; linarith
    · simp [Mat2.S, Mat2.mul]
    · simp [Mat2.S, Mat2.mul]
    · simp [Mat2.S, Mat2.mul]
  refine ⟨htl_even, htl_pos, htl_le, hg_pos, hD'_pos, hgD', hB'_gt, hB'_le, hy'_gt1,
    hmat.trans hmat_rhs.symm, ?_⟩
  have hden_U : ((0 : ℤ) : ℝ) * lamT (k + 1) + ((D' : ℤ) : ℝ) ≠ 0 := by
    simp only [Int.cast_zero, zero_mul, zero_add]
    exact_mod_cast hD'_pos.ne'
  have hact1 : (V.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩).act (lamT (k + 1)) =
      V.act (((g : ℝ) * lamT (k + 1) + (B' : ℝ)) / (D' : ℝ)) := by
    rw [Mat2.mul_act V _ hden_U]
    congr 1; simp [Mat2.act]
  rw [← hact1, hmat, lamT_rec k]
  simp only [Mat2.act, Int.cast_zero, add_zero]
  have ht1 : lamT (k + 1) ≠ 0 := (lamT_pos (k + 1)).ne'
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hnum' : (num : ℝ) = (A : ℝ) * ((4 * k + 2 : ℕ) : ℝ) + (B : ℝ) := by
    dsimp [num, c]; push_cast; ring
  rw [hnum']; push_cast; field_simp; ring

private lemma nextDigitData_mod_eq (K : ℕ) (A D : ℕ) (B : ℤ) (k₁ k₂ : ℕ)
    (_hAD : A * D = K) (hmod : (4 * k₁ + 2 : ℤ) ≡ (4 * k₂ + 2 : ℤ) [ZMOD (D : ℤ)]) :
    (nextDigitData K A D B k₁).2 = (nextDigitData K A D B k₂).2 := by
  dsimp only [nextDigitData]
  have hrem : ((A : ℤ) * ((4 * k₁ + 2 : ℕ) : ℤ) + B) % (D : ℤ) =
      ((A : ℤ) * ((4 * k₂ + 2 : ℕ) : ℤ) + B) % (D : ℤ) := by
    have h1 : (A : ℤ) * ((4 * k₁ + 2 : ℕ) : ℤ) + B ≡
        (A : ℤ) * ((4 * k₂ + 2 : ℕ) : ℤ) + B [ZMOD (D : ℤ)] := by
      have hcast : ((4 * k₁ + 2 : ℕ) : ℤ) ≡ ((4 * k₂ + 2 : ℕ) : ℤ) [ZMOD (D : ℤ)] := by
        simpa using hmod
      exact (Int.ModEq.refl (A : ℤ)).mul hcast |>.add (Int.ModEq.refl B)
    exact h1
  simp only [hrem]

private lemma nextDigitData_mod_K (K : ℕ) (A D : ℕ) (B : ℤ) (k₁ k₂ : ℕ)
    (hAD : A * D = K) (hmod : k₁ % K = k₂ % K) :
    (nextDigitData K A D B k₁).2 = (nextDigitData K A D B k₂).2 := by
  apply nextDigitData_mod_eq K A D B k₁ k₂ hAD
  have hD_dvd_K : (D : ℤ) ∣ (K : ℤ) := ⟨(A : ℤ), by exact_mod_cast (mul_comm A D ▸ hAD.symm)⟩
  have hK_mod : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (K : ℤ)] := by
    show (k₁ : ℤ) % (K : ℤ) = (k₂ : ℤ) % (K : ℤ)
    exact_mod_cast hmod
  have hD_mod : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (D : ℤ)] := hK_mod.of_dvd hD_dvd_K
  exact ((Int.ModEq.refl 4).mul hD_mod).add (Int.ModEq.refl 2)

private lemma nextDigitData_q_shift (K : ℕ) (A D : ℕ) (B : ℤ) (k b T : ℕ)
    (hD : 0 < D) (hDT : D ∣ 4 * A * T) :
    (nextDigitData K A D B (k + b * T)).1 =
      (nextDigitData K A D B k).1 + (b : ℤ) * ((4 * A * T / D : ℕ) : ℤ) := by
  dsimp only [nextDigitData]
  set qT : ℕ := 4 * A * T / D
  have hT_eq : (4 * A * T : ℤ) = (D : ℤ) * (qT : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hDT).symm
  have hnum : (A : ℤ) * ((4 * (k + b * T) + 2 : ℕ) : ℤ) + B =
      ((A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + B) + (D : ℤ) * ((b : ℤ) * (qT : ℤ)) := by
    push_cast at hT_eq ⊢
    linear_combination (b : ℤ) * hT_eq
  rw [hnum, Int.add_mul_ediv_left _ _ (by omega : (D : ℤ) ≠ 0)]

private def stateStep (K : ℕ) (hK : 0 < K) (s : State K) : State K :=
  let res := nextDigitData K s.A s.D s.B s.m.val
  ⟨res.2.2.1, res.2.2.2.1, res.2.2.2.2, ⟨(s.m.val + 1) % K, Nat.mod_lt _ hK⟩⟩

private lemma stateStep_eq_at_k (K : ℕ) (hK : 0 < K) (s : State K) (k : ℕ)
    (hAD : s.A * s.D = K) (hm : s.m.val = k % K) :
    let res := nextDigitData K s.A s.D s.B k
    stateStep K hK s = ⟨res.2.2.1, res.2.2.2.1, res.2.2.2.2, ⟨(k + 1) % K, Nat.mod_lt _ hK⟩⟩ := by
  dsimp only [stateStep]
  have hmod : s.m.val % K = k % K := by rw [hm, Nat.mod_mod]
  have h2 := nextDigitData_mod_K K s.A s.D s.B s.m.val k hAD hmod
  have hm1 : (s.m.val + 1) % K = (k + 1) % K := by
    rw [hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [h2, hm1]

private lemma orbit_eventually_periodic (K : ℕ) (hK : 0 < K)
    (k₁ : ℕ) (hk₁ : 3 * K + 1 ≤ k₁)
    (A₁ D₁ : ℕ) (B₁ : ℤ) (hA₁ : 0 < A₁) (hD₁ : 0 < D₁) (hAD₁ : A₁ * D₁ = K)
    (hB₁_gt : -(D₁ : ℤ) < B₁) (hB₁_le : B₁ ≤ 0) :
    let st : ℕ → State K := fun j => (stateStep K hK)^[j] ⟨A₁, B₁, D₁, ⟨k₁ % K, Nat.mod_lt _ hK⟩⟩
    (∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K) ∧
    ∃ J₀ T : ℕ, 0 < T ∧ K ∣ T ∧ ∀ j, st (J₀ + j + T) = st (J₀ + j) := by
  intro st
  have hinv : ∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K := by
    intro j
    induction j with
    | zero => exact ⟨hA₁, hD₁, hAD₁, hB₁_gt, hB₁_le, rfl⟩
    | succ j ih =>
      obtain ⟨hA, hD, hAD, _, _, hm⟩ := ih
      have hst_succ : st (j + 1) = stateStep K hK (st j) :=
        Function.iterate_succ_apply' (stateStep K hK) j _
      rw [hst_succ, stateStep_eq_at_k K hK (st j) (k₁ + j) hAD hm]
      obtain ⟨_, _, _, hA', hD', hAD', hB'gt, hB'le, _, _, _⟩ :=
        nextDigitData_step K hK (st j).A (st j).D (st j).B (k₁ + j) hA hD hAD (by omega)
      exact ⟨hA', hD', hAD', hB'gt, hB'le, by rw [Nat.add_assoc]⟩
  refine ⟨hinv, ?_⟩
  let enc : ℕ → Fin (K + 1) × Fin (K + 1) × Fin (K + 1) × Fin K := fun j =>
    have hj := hinv j
    have hAK : (st j).A ≤ K := calc
      (st j).A ≤ (st j).A * (st j).D := Nat.le_mul_of_pos_right _ hj.2.1
      _ = K := hj.2.2.1
    have hDK : (st j).D ≤ K := calc
      (st j).D ≤ (st j).A * (st j).D := Nat.le_mul_of_pos_left _ hj.1
      _ = K := hj.2.2.1
    have hBK : (-(st j).B).toNat ≤ K := by omega
    (⟨(st j).A, by omega⟩, ⟨(-(st j).B).toNat, by omega⟩, ⟨(st j).D, by omega⟩, (st j).m)
  obtain ⟨j₁, j₂, hne, henc⟩ := Finite.exists_ne_map_eq_of_infinite enc
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm henc.symm (by omega)
  have hst_eq : st j₁ = st j₂ := by
    have h1 := congrArg Prod.fst henc
    have h2 := congrArg (fun p => p.2.1) henc
    have h3 := congrArg (fun p => p.2.2.1) henc
    have h4 : (st j₁).m = (st j₂).m := congrArg (fun p => p.2.2.2) henc
    have hAeq : (st j₁).A = (st j₂).A := congrArg Fin.val h1
    have hBeq_nat : (-(st j₁).B).toNat = (-(st j₂).B).toNat := congrArg Fin.val h2
    have hBeq : (st j₁).B = (st j₂).B := by
      have hb1 := (hinv j₁).2.2.2.2.1
      have hb2 := (hinv j₂).2.2.2.2.1
      omega
    have hDeq : (st j₁).D = (st j₂).D := congrArg Fin.val h3
    cases hs1 : st j₁; cases hs2 : st j₂
    simp only [hs1, hs2] at hAeq hBeq hDeq h4
    subst hAeq hBeq hDeq h4
    rfl
  let T := j₂ - j₁
  have hTpos : 0 < T := by omega
  have hKT : K ∣ T := by
    have hm1 := (hinv j₁).2.2.2.2.2
    have hm2 := (hinv j₂).2.2.2.2.2
    rw [hst_eq] at hm1
    have hmod : (k₁ + j₁) % K = (k₁ + j₂) % K := by rw [← hm1, hm2]
    have hK_int : (K : ℤ) ∣ ((k₁ + j₂ : ℕ) : ℤ) - ((k₁ + j₁ : ℕ) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have : ((k₁ + j₁ : ℕ) : ℤ) % (K : ℤ) = ((k₁ + j₂ : ℕ) : ℤ) % (K : ℤ) := by
        exact_mod_cast hmod
      rw [← this, sub_self, Int.zero_emod]
    have hsub : ((k₁ + j₂ : ℕ) : ℤ) - ((k₁ + j₁ : ℕ) : ℤ) = (T : ℤ) := by dsimp [T]; omega
    rw [hsub] at hK_int
    exact_mod_cast hK_int
  refine ⟨j₁, T, hTpos, hKT, ?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero, show j₁ + T = j₂ by omega]
    exact hst_eq.symm
  | succ t ih =>
    have h1 : j₁ + (t + 1) + T = (j₁ + t + T) + 1 := by omega
    have h2 : j₁ + (t + 1) = (j₁ + t) + 1 := by omega
    rw [h1, h2]
    change (stateStep K hK)^[(j₁ + t + T) + 1] _ = (stateStep K hK)^[(j₁ + t) + 1] _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (stateStep K hK) ih

private def blockSum (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => blockSum L s + L s

private lemma blockSum_mono (L : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    blockSum L a ≤ blockSum L b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, blockSum]
    omega

private lemma blockSum_strictMono (L : ℕ → ℕ) (hL : ∀ s, 0 < L s) {a b : ℕ} (h : a < b) :
    blockSum L a < blockSum L b := by
  have h1 : blockSum L a < blockSum L (a + 1) := by
    rw [blockSum]; have := hL a; omega
  exact lt_of_lt_of_le h1 (blockSum_mono L h)

private lemma exists_unique_block (L : ℕ → ℕ) (_hL : ∀ s, 0 < L s) (T i : ℕ)
    (hi : i < blockSum L T) :
    ∃ s < T, blockSum L s ≤ i ∧ i < blockSum L (s + 1) := by
  induction T with
  | zero => simp [blockSum] at hi
  | succ T ih =>
    by_cases h : i < blockSum L T
    · obtain ⟨s, hs, h1, h2⟩ := ih h
      exact ⟨s, by omega, h1, h2⟩
    · exact ⟨T, by omega, by omega, hi⟩

private lemma block_index_unique (L : ℕ → ℕ) (_hL : ∀ s, 0 < L s)
    {s₁ s₂ i : ℕ}
    (h1 : blockSum L s₁ ≤ i) (h2 : i < blockSum L (s₁ + 1))
    (h3 : blockSum L s₂ ≤ i) (h4 : i < blockSum L (s₂ + 1)) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blockSum_mono L (show s₁ + 1 ≤ s₂ by omega); omega
  · have := blockSum_mono L (show s₂ + 1 ≤ s₁ by omega); omega

/-! ## 6. Matrix congruences for attaining `2uv - 1` and period parity -/

/-- Palindrome identity: for odd `m = 2d + 1`, `S(c_0) ⋯ S(c_{m-1}) ≡ J (mod 2m)`. -/
private lemma palindrome_block_mod (d : ℕ) :
    Mat2.ModEq (2 * (2 * d + 1)) (lamStepProd 0 (2 * d + 1)) Mat2.J := by
  let m := 2 * d + 1
  suffices hmid : ∀ r ≤ d, Mat2.ModEq (2 * m) (lamStepProd (d - r) (2 * r + 1)) Mat2.J by
    simpa [m] using hmid d le_rfl
  intro r hr
  induction r with
  | zero =>
    simp only [Nat.sub_zero, lamStepProd, Mat2.I_mul]
    refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
    show ((4 * d + 2 : ℕ) : ℤ) ≡ 0 [ZMOD ((2 * m : ℕ) : ℤ)]
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨1, ?_⟩
    dsimp [m]; omega
  | succ r ih =>
    have hsplit : lamStepProd (d - (r + 1)) (2 * (r + 1) + 1) =
        ((Mat2.S ((4 * (d - (r + 1)) + 2 : ℕ) : ℤ)).mul (lamStepProd (d - r) (2 * r + 1))).mul
          (Mat2.S ((4 * (d + r + 1) + 2 : ℕ) : ℤ)) := by
      have h1 : lamStepProd (d - (r + 1)) (1 + (2 * r + 1)) =
          (lamStepProd (d - (r + 1)) 1).mul (lamStepProd (d - (r + 1) + 1) (2 * r + 1)) :=
        lamStepProd_add (d - (r + 1)) 1 (2 * r + 1)
      have h2 : lamStepProd (d - (r + 1)) (2 * (r + 1) + 1) =
          (lamStepProd (d - (r + 1)) (1 + (2 * r + 1))).mul
            (Mat2.S ((4 * (d - (r + 1) + (1 + (2 * r + 1))) + 2 : ℕ) : ℤ)) := by
        rw [show 2 * (r + 1) + 1 = (1 + (2 * r + 1)) + 1 by omega, lamStepProd]
      rw [h2, h1]
      have ha1 : d - (r + 1) + 1 = d - r := by omega
      have ha2 : d - (r + 1) + (1 + (2 * r + 1)) = d + r + 1 := by omega
      rw [ha1, ha2]
      simp only [lamStepProd, Nat.add_zero, Mat2.I_mul]
    rw [hsplit]
    have hS_neg : Mat2.ModEq (2 * m) (Mat2.S ((4 * (d + r + 1) + 2 : ℕ) : ℤ))
        (Mat2.S (-((4 * (d - (r + 1)) + 2 : ℕ) : ℤ))) := by
      refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-2, ?_⟩
      dsimp only [Mat2.S, m]; omega
    have hcomb := ((Mat2.ModEq.refl (2 * m) (Mat2.S ((4 * (d - (r + 1)) + 2 : ℕ) : ℤ))).mul
      (ih (by omega))).mul hS_neg
    rw [Mat2.S_J_S_neg] at hcomb
    exact hcomb

private lemma lamStepProd_shift_mod (m : ℕ) (a len : ℕ) :
    Mat2.ModEq (2 * m) (lamStepProd (a + m) len) (lamStepProd a len) := by
  induction len with
  | zero => exact Mat2.ModEq.refl _ _
  | succ len ih =>
    simp only [lamStepProd]
    apply ih.mul
    refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-2, ?_⟩
    dsimp only [Mat2.S]; omega

private lemma lamStepProd_mul_odd_mod (d t : ℕ) :
    Mat2.ModEq (2 * (2 * d + 1)) (lamStepProd 0 (t * (2 * d + 1))) (Mat2.J.pow t) := by
  let m := 2 * d + 1
  induction t with
  | zero =>
    simp only [Nat.zero_mul, lamStepProd, Mat2.pow]
    exact Mat2.ModEq.refl _ _
  | succ t ih =>
    rw [show (t + 1) * (2 * d + 1) = t * (2 * d + 1) + (2 * d + 1) by ring,
      lamStepProd_add, Nat.zero_add, Mat2.pow]
    have hblock : Mat2.ModEq (2 * m) (lamStepProd (t * m) m) (lamStepProd 0 m) := by
      clear ih
      induction t with
      | zero =>
        simp only [Nat.zero_mul]
        exact Mat2.ModEq.refl _ _
      | succ t iht =>
        rw [show (t + 1) * m = t * m + m by ring]
        exact (lamStepProd_shift_mod m (t * m) m).trans iht
    exact ih.mul (hblock.trans (palindrome_block_mod d))

/-- Repeated squaring: if `X ≡ I (mod 2^r)` with `r ≥ 1`, then `X^2 ≡ I (mod 2^(r+1))`. -/
private lemma sq_mod_pow_two {r : ℕ} (hr : 1 ≤ r) {X : Mat2}
    (hX : Mat2.ModEq (2 ^ r) X Mat2.I) :
    Mat2.ModEq (2 ^ (r + 1)) (X.mul X) Mat2.I := by
  obtain ⟨ya, hya⟩ := Int.modEq_iff_dvd.mp hX.1.symm
  obtain ⟨yb, hyb⟩ := Int.modEq_iff_dvd.mp hX.2.1.symm
  obtain ⟨yc, hyc⟩ := Int.modEq_iff_dvd.mp hX.2.2.1.symm
  obtain ⟨yd, hyd⟩ := Int.modEq_iff_dvd.mp hX.2.2.2.symm
  simp only [Mat2.I] at hya hyb hyc hyd
  push_cast at hya hyb hyc hyd
  have ha : X.a = 1 + (2 ^ r : ℤ) * ya := by linarith
  have hb : X.b = (2 ^ r : ℤ) * yb := by linarith
  have hc : X.c = (2 ^ r : ℤ) * yc := by linarith
  have hd : X.d = 1 + (2 ^ r : ℤ) * yd := by linarith
  have h2r : ((2 ^ (r + 1) : ℕ) : ℤ) ∣ ((2 ^ r : ℤ) * (2 ^ r : ℤ)) := by
    refine ⟨(2 ^ (r - 1) : ℤ), ?_⟩
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have h2r_2 : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * (2 ^ r : ℤ) := by
    push_cast; rw [pow_succ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul, Mat2.I, ha, hb, hc]
    have hdiff : (1 : ℤ) - ((1 + 2 ^ r * ya) * (1 + 2 ^ r * ya) + 2 ^ r * yb * (2 ^ r * yc)) =
        -(2 * (2 ^ r : ℤ)) * ya - (2 ^ r : ℤ) * (2 ^ r : ℤ) * (ya * ya + yb * yc) := by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul, Mat2.I, ha, hb, hd]
    have hdiff : (0 : ℤ) - ((1 + 2 ^ r * ya) * (2 ^ r * yb) + 2 ^ r * yb * (1 + 2 ^ r * yd)) =
        -(2 * (2 ^ r : ℤ)) * yb - (2 ^ r : ℤ) * (2 ^ r : ℤ) * (ya * yb + yb * yd) := by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul, Mat2.I, ha, hc, hd]
    have hdiff : (0 : ℤ) - (2 ^ r * yc * (1 + 2 ^ r * ya) + (1 + 2 ^ r * yd) * (2 ^ r * yc)) =
        -(2 * (2 ^ r : ℤ)) * yc - (2 ^ r : ℤ) * (2 ^ r : ℤ) * (yc * ya + yd * yc) := by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul, Mat2.I, hb, hc, hd]
    have hdiff : (1 : ℤ) - (2 ^ r * yc * (2 ^ r * yb) + (1 + 2 ^ r * yd) * (1 + 2 ^ r * yd)) =
        -(2 * (2 ^ r : ℤ)) * yd - (2 ^ r : ℤ) * (2 ^ r : ℤ) * (yc * yb + yd * yd) := by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)

private lemma pow_two_pow_mod (X : Mat2) (hX : Mat2.ModEq 2 X Mat2.I) :
    ∀ h : ℕ, 1 ≤ h → Mat2.ModEq (2 ^ h) (X.pow (2 ^ (h - 1))) Mat2.I := by
  intro h hh
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  induction r with
  | zero =>
    simpa [Mat2.pow, Mat2.I_mul] using hX
  | succ r ih =>
    have h1 := ih (by omega)
    have hpow : X.pow (2 ^ (r + 1)) = (X.pow (2 ^ r)).mul (X.pow (2 ^ r)) := by
      rw [pow_succ, mul_two, Mat2.pow_add]
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [hpow]
    exact sq_mod_pow_two (by omega) h1

private lemma lamStepProd_mod_two (a len : ℕ) :
    Mat2.ModEq 2 (lamStepProd a len) (Mat2.J.pow len) := by
  induction len with
  | zero => exact Mat2.ModEq.refl _ _
  | succ len ih =>
    simp only [lamStepProd, Mat2.pow]
    apply ih.mul
    refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * (a + len : ℤ) + 1), ?_⟩
    simp [Mat2.S, Mat2.J]; omega

private lemma lamStepProd_pow2_period (h : ℕ) (hh : 1 ≤ h) (t : ℕ) :
    Mat2.ModEq (2 ^ h) (lamStepProd 0 (t * (2 ^ (2 * h - 1)))) Mat2.I := by
  let Q := 2 ^ h
  let B := lamStepProd 0 Q
  have hQ_even : Q % 2 = 0 := by
    dsimp [Q]; obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
    rw [pow_succ]; omega
  have hB2 : Mat2.ModEq 2 B Mat2.I := by
    have h1 := lamStepProd_mod_two 0 Q
    rw [Mat2.J_pow, if_pos hQ_even] at h1
    exact h1
  have hB_pow : Mat2.ModEq Q (B.pow (2 ^ (h - 1))) Mat2.I :=
    pow_two_pow_mod B hB2 h hh
  have hstep_Q : ∀ m, Mat2.ModEq Q (lamStepProd 0 (m * Q)) (B.pow m) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_mul, lamStepProd, Mat2.pow]
      exact Mat2.ModEq.refl _ _
    | succ m ihm =>
      rw [show (m + 1) * Q = m * Q + Q by ring, lamStepProd_add, Nat.zero_add, Mat2.pow]
      have hsh : Mat2.ModEq Q (lamStepProd (m * Q) Q) B := by
        have h1 : Mat2.ModEq (2 * Q) (lamStepProd (m * Q) Q) (lamStepProd 0 Q) := by
          clear ihm
          induction m with
          | zero =>
            simp only [Nat.zero_mul]
            exact Mat2.ModEq.refl _ _
          | succ m ihm' =>
            rw [show (m + 1) * Q = m * Q + Q by ring]
            exact (lamStepProd_shift_mod Q (m * Q) Q).trans ihm'
        exact h1.of_dvd (dvd_mul_left Q 2)
      exact ihm.mul hsh
  have hexp : t * 2 ^ (2 * h - 1) = (t * 2 ^ (h - 1)) * Q := by
    dsimp [Q]
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  rw [hexp]
  have h1 := hstep_Q (t * 2 ^ (h - 1))
  have h2 : Mat2.ModEq Q (B.pow (t * 2 ^ (h - 1))) Mat2.I := by
    have h2' := hB_pow.pow t
    rw [Mat2.I_pow, ← Mat2.pow_mul, mul_comm (2 ^ (h - 1)) t] at h2'
    exact h2'
  exact h1.trans h2

/-- Existence of arbitrarily large `k` where both columns of `lamMat M₀ (k + 1)` agree mod `2uv`. -/
private lemma exists_col_congr_step (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hcop : u.Coprime v) (kmin : ℕ) :
    let M₀ : Mat2 := ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩
    let K := 2 * u * v
    ∃ k, kmin ≤ k ∧
      (lamMat M₀ (k + 1)).a ≡ (lamMat M₀ (k + 1)).b [ZMOD (K : ℤ)] ∧
      (lamMat M₀ (k + 1)).c ≡ (lamMat M₀ (k + 1)).d [ZMOD (K : ℤ)] := by
  intro M₀ K
  -- Factor 2v = 2^hv * vOdd and 2u = 2^hu * uOdd
  let hu2 := padicValNat 2 (2 * u)
  let hv2 := padicValNat 2 (2 * v)
  let uOdd := (2 * u) / 2 ^ hu2
  let vOdd := (2 * v) / 2 ^ hv2
  have h2u_pos : 0 < 2 * u := by omega
  have h2v_pos : 0 < 2 * v := by omega
  have h2u_eq : 2 ^ hu2 * uOdd = 2 * u := Nat.mul_div_cancel' pow_padicValNat_dvd
  have h2v_eq : 2 ^ hv2 * vOdd = 2 * v := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hu2_ge1 : 1 ≤ hu2 := by
    have : 2 ∣ 2 * u := dvd_mul_right 2 u
    have h := padicValNat_dvd_iff_le h2u_pos.ne' (p := 2) (n := 1)
    simpa using h.mp this
  have hv2_ge1 : 1 ≤ hv2 := by
    have : 2 ∣ 2 * v := dvd_mul_right 2 v
    have h := padicValNat_dvd_iff_le h2v_pos.ne' (p := 2) (n := 1)
    simpa using h.mp this
  have huOdd_odd : uOdd % 2 = 1 := by
    have hnd : ¬ 2 ∣ uOdd := by
      have hfree := Nat.not_dvd_ordCompl (by decide : Nat.Prime 2) h2u_pos.ne'
      change ¬ 2 ∣ (2 * u) / 2 ^ (2 * u).factorization 2 at hfree
      rwa [Nat.factorization_def _ (by decide : Nat.Prime 2)] at hfree
    omega
  have hvOdd_odd : vOdd % 2 = 1 := by
    have hnd : ¬ 2 ∣ vOdd := by
      have hfree := Nat.not_dvd_ordCompl (by decide : Nat.Prime 2) h2v_pos.ne'
      change ¬ 2 ∣ (2 * v) / 2 ^ (2 * v).factorization 2 at hfree
      rwa [Nat.factorization_def _ (by decide : Nat.Prime 2)] at hfree
    omega
  have huOdd_pos : 0 < uOdd := Nat.pos_of_ne_zero (fun h => by rw [h] at huOdd_odd; simp at huOdd_odd)
  have hvOdd_pos : 0 < vOdd := Nat.pos_of_ne_zero (fun h => by rw [h] at hvOdd_odd; simp at hvOdd_odd)
  have huv_odd_cop : uOdd.Coprime vOdd := by
    have hu_dvd : uOdd ∣ u := by
      have h1 : uOdd ∣ 2 * u := ⟨2 ^ hu2, by rw [mul_comm uOdd]; exact h2u_eq.symm⟩
      exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).dvd_of_dvd_mul_left h1
    have hv_dvd : vOdd ∣ v := by
      have h1 : vOdd ∣ 2 * v := ⟨2 ^ hv2, by rw [mul_comm vOdd]; exact h2v_eq.symm⟩
      exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).dvd_of_dvd_mul_left h1
    exact hcop.coprime_dvd_left hu_dvd |>.coprime_dvd_right hv_dvd
  -- At most one of u, v is even, so at most one of hu2, hv2 exceeds 1
  have hmax_one : hu2 = 1 ∨ hv2 = 1 := by
    by_contra h
    push Not at h
    have h2u4 : 4 ∣ 2 * u := by
      have hle : 2 ≤ hu2 := by omega
      exact dvd_trans (pow_dvd_pow 2 hle) pow_padicValNat_dvd
    have h2v4 : 4 ∣ 2 * v := by
      have hle : 2 ≤ hv2 := by omega
      exact dvd_trans (pow_dvd_pow 2 hle) pow_padicValNat_dvd
    have hdu : 2 ∣ u := by omega
    have hdv : 2 ∣ v := by omega
    have h2g : 2 ∣ Nat.gcd u v := Nat.dvd_gcd hdu hdv
    rw [hcop.gcd_eq_one] at h2g; omega
  let h := max hu2 hv2
  have hh_ge1 : 1 ≤ h := le_trans hu2_ge1 (le_max_left _ _)
  let P2 := 2 ^ (2 * h - 1)
  have hP2_pos : 0 < P2 := by positivity
  -- Desired residues: k + 1 ≡ 0 (mod vOdd), k ≡ 0 (mod uOdd),
  -- and mod P2: if v is even (hv2 >= 2) then k + 1 ≡ 0 (mod P2), else k ≡ 0 (mod P2).
  have hcop_P2_u : P2.Coprime uOdd :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hcop_P2_v : P2.Coprime vOdd :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hcop_uv_P2 : (uOdd * vOdd).Coprime P2 := (hcop_P2_u.symm).mul_left hcop_P2_v.symm
  -- First solve k ≡ 0 (mod uOdd) and k ≡ vOdd - 1 (mod vOdd)
  let r1 := (Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).val
  have hr1_u : r1 ≡ 0 [MOD uOdd] := (Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).property.1
  have hr1_v : r1 ≡ vOdd - 1 [MOD vOdd] := (Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).property.2
  -- Second combine with P2
  let targ2 := if 2 ≤ hv2 then P2 - 1 else 0
  let r2 := (Nat.chineseRemainder hcop_uv_P2 r1 targ2).val
  have hr2_uv : r2 ≡ r1 [MOD (uOdd * vOdd)] := (Nat.chineseRemainder hcop_uv_P2 r1 targ2).property.1
  have hr2_P2 : r2 ≡ targ2 [MOD P2] := (Nat.chineseRemainder hcop_uv_P2 r1 targ2).property.2
  let M_all := uOdd * vOdd * P2
  have hM_all_pos : 0 < M_all := Nat.mul_pos (Nat.mul_pos huOdd_pos hvOdd_pos) hP2_pos
  let k := r2 + (kmin + 1) * M_all
  have hk_ge : kmin ≤ k := by
    have : kmin + 1 ≤ (kmin + 1) * M_all := Nat.le_mul_of_pos_right _ hM_all_pos
    dsimp [k]; omega
  -- Extract divisibilities for k and k + 1
  have hu_dvd_k : uOdd ∣ k := by
    have h1 : k ≡ r2 [MOD uOdd] := by
      dsimp [k, M_all]
      rw [show (kmin + 1) * (uOdd * vOdd * P2) = uOdd * ((kmin + 1) * vOdd * P2) by ring]
      have h0 := (Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right uOdd ((kmin + 1) * vOdd * P2)))
      rwa [Nat.add_zero] at h0
    have h2 : r2 ≡ r1 [MOD uOdd] := hr2_uv.of_dvd (dvd_mul_right uOdd vOdd)
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (h2.trans hr1_u))
  have hv_dvd_k1 : vOdd ∣ k + 1 := by
    have h1 : k ≡ r2 [MOD vOdd] := by
      dsimp [k, M_all]
      rw [show (kmin + 1) * (uOdd * vOdd * P2) = vOdd * ((kmin + 1) * uOdd * P2) by ring]
      have h0 := (Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right vOdd ((kmin + 1) * uOdd * P2)))
      rwa [Nat.add_zero] at h0
    have h2 : r2 ≡ r1 [MOD vOdd] := hr2_uv.of_dvd (dvd_mul_left vOdd uOdd)
    have h3 : k + 1 ≡ vOdd [MOD vOdd] := by
      have := (h1.trans (h2.trans hr1_v)).add_right 1
      rwa [Nat.sub_add_cancel hvOdd_pos] at this
    exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hP2_k : k ≡ targ2 [MOD P2] := by
    have h1 : k ≡ r2 [MOD P2] := by
      dsimp [k, M_all]
      rw [show (kmin + 1) * (uOdd * vOdd * P2) = P2 * ((kmin + 1) * uOdd * vOdd) by ring]
      have h0 := (Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right P2 ((kmin + 1) * uOdd * vOdd)))
      rwa [Nat.add_zero] at h0
    exact h1.trans hr2_P2
  -- Helper: check row 1 (u*(1,1)*P) and row 2 (v*(1,-1)*P)
  set P := lamStepProd 0 (k + 1)
  have hM_eq : lamMat M₀ (k + 1) = M₀.mul P := lamMat_eq_mul_stepProd M₀ (k + 1)
  -- Mod 2: P ≡ I or J, so (1,1)*P and (1,-1)*P ALWAYS have equal entries mod 2!
  have hP_mod2 : Mat2.ModEq 2 P (Mat2.J.pow (k + 1)) := lamStepProd_mod_two 0 (k + 1)
  have hrow1_mod2 : P.a + P.c ≡ P.b + P.d [ZMOD 2] := by
    rw [Mat2.J_pow] at hP_mod2
    split_ifs at hP_mod2
    · exact (hP_mod2.1.add hP_mod2.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_mod2.2.1.add hP_mod2.2.2.2).symm)
    · exact (hP_mod2.1.add hP_mod2.2.2.1).trans
        (by simp [Mat2.J]; exact (hP_mod2.2.1.add hP_mod2.2.2.2).symm)
  have hrow2_mod2 : P.a - P.c ≡ P.b - P.d [ZMOD 2] := by
    rw [Mat2.J_pow] at hP_mod2
    split_ifs at hP_mod2
    · have h1 := hP_mod2.1.sub hP_mod2.2.2.1
      have h2 := hP_mod2.2.1.sub hP_mod2.2.2.2
      simp only [Mat2.I] at h1 h2
      exact h1.trans ((show (1 : ℤ) - 0 ≡ 0 - 1 [ZMOD 2] by decide).trans h2.symm)
    · have h1 := hP_mod2.1.sub hP_mod2.2.2.1
      have h2 := hP_mod2.2.1.sub hP_mod2.2.2.2
      simp only [Mat2.J] at h1 h2
      exact h1.trans ((show (0 : ℤ) - 1 ≡ 1 - 0 [ZMOD 2] by decide).trans h2.symm)
  -- Mod vOdd: k + 1 = tv * vOdd => P ≡ J^tv (mod 2*vOdd) => (1,1)*P has equal entries mod vOdd
  have hrow1_vOdd : P.a + P.c ≡ P.b + P.d [ZMOD (vOdd : ℤ)] := by
    obtain ⟨tv, htv⟩ := hv_dvd_k1
    obtain ⟨dv, hdv⟩ : ∃ dv, vOdd = 2 * dv + 1 := ⟨vOdd / 2, by omega⟩
    have hP_v : Mat2.ModEq vOdd P (Mat2.J.pow tv) := by
      have h1 : Mat2.ModEq (2 * vOdd) P (Mat2.J.pow tv) := by
        dsimp only [P]; rw [htv, mul_comm vOdd tv, hdv]
        exact lamStepProd_mul_odd_mod dv tv
      exact h1.of_dvd (dvd_mul_left vOdd 2)
    rw [Mat2.J_pow] at hP_v
    split_ifs at hP_v
    · exact (hP_v.1.add hP_v.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_v.2.1.add hP_v.2.2.2).symm)
    · exact (hP_v.1.add hP_v.2.2.1).trans
        (by simp [Mat2.J]; exact (hP_v.2.1.add hP_v.2.2.2).symm)
  -- Mod uOdd: k = tu * uOdd => P = lamStepProd 0 (tu*uOdd) * S(4k+2) ≡ J^tu * S(2) (mod uOdd)
  have hrow2_uOdd : P.a - P.c ≡ P.b - P.d [ZMOD (uOdd : ℤ)] := by
    obtain ⟨tu, htu⟩ := hu_dvd_k
    obtain ⟨du, hdu⟩ : ∃ du, uOdd = 2 * du + 1 := ⟨uOdd / 2, by omega⟩
    have hP0 : Mat2.ModEq uOdd (lamStepProd 0 k) (Mat2.J.pow tu) := by
      have h1 : Mat2.ModEq (2 * uOdd) (lamStepProd 0 k) (Mat2.J.pow tu) := by
        rw [htu, mul_comm uOdd tu, hdu]
        exact lamStepProd_mul_odd_mod du tu
      exact h1.of_dvd (dvd_mul_left uOdd 2)
    have hSk : Mat2.ModEq uOdd (Mat2.S ((4 * k + 2 : ℕ) : ℤ)) (Mat2.S 2) := by
      refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-(4 * (tu : ℤ)), ?_⟩
      have : (k : ℤ) = (uOdd : ℤ) * (tu : ℤ) := by exact_mod_cast htu
      dsimp only [Mat2.S]; push_cast; linarith
    have hP_u : Mat2.ModEq uOdd P ((Mat2.J.pow tu).mul (Mat2.S 2)) := by
      dsimp only [P]; rw [lamStepProd, Nat.zero_add]; exact hP0.mul hSk
    rw [Mat2.J_pow] at hP_u
    split_ifs at hP_u
    · have h1 := hP_u.1.sub hP_u.2.2.1
      have h2 := hP_u.2.1.sub hP_u.2.2.2
      simp only [Mat2.I, Mat2.S, Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num : (1 : ℤ) * 2 + 0 * 1 - (0 * 2 + 1 * 1) = 1 * 1 + 0 * 0 - (0 * 1 + 1 * 0)) ▸ h2.symm)
    · have h1 := hP_u.1.sub hP_u.2.2.1
      have h2 := hP_u.2.1.sub hP_u.2.2.2
      simp only [Mat2.J, Mat2.S, Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num : (0 : ℤ) * 2 + 1 * 1 - (1 * 2 + 0 * 1) = 0 * 1 + 1 * 0 - (1 * 1 + 0 * 0)) ▸ h2.symm)
  -- Mod 2^hv2 for row 1
  have hrow1_2v : P.a + P.c ≡ P.b + P.d [ZMOD ((2 ^ hv2 : ℕ) : ℤ)] := by
    by_cases hv_big : 2 ≤ hv2
    · have hh_eq : h = hv2 := by
        rcases hmax_one with h1 | h1 <;> dsimp [h] <;> omega
      have hP2_dvd_k1 : P2 ∣ k + 1 := by
        have htarg : targ2 = P2 - 1 := if_pos hv_big
        rw [htarg] at hP2_k
        have h3 := hP2_k.add_right 1
        rw [Nat.sub_add_cancel hP2_pos] at h3
        exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      obtain ⟨t2, ht2⟩ := hP2_dvd_k1
      have hP_I : Mat2.ModEq (2 ^ hv2) P Mat2.I := by
        dsimp only [P]; rw [ht2, mul_comm P2 t2, ← hh_eq]
        exact lamStepProd_pow2_period h hh_ge1 t2
      exact (hP_I.1.add hP_I.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_I.2.1.add hP_I.2.2.2).symm)
    · have hv1 : hv2 = 1 := by omega
      simpa [hv1] using hrow1_mod2
  -- Mod 2^hu2 for row 2
  have hrow2_2u : P.a - P.c ≡ P.b - P.d [ZMOD ((2 ^ hu2 : ℕ) : ℤ)] := by
    by_cases hu_big : 2 ≤ hu2
    · have hv_not : ¬ 2 ≤ hv2 := by rcases hmax_one with h1 | h1 <;> omega
      have hh_eq : h = hu2 := by dsimp [h]; omega
      have hP2_dvd_k : P2 ∣ k := by
        have htarg : targ2 = 0 := if_neg hv_not
        rw [htarg] at hP2_k
        exact Nat.modEq_zero_iff_dvd.mp hP2_k
      have ⟨t2, ht2⟩ := hP2_dvd_k
      have hP0_I : Mat2.ModEq (2 ^ hu2) (lamStepProd 0 k) Mat2.I := by
        rw [ht2, mul_comm P2 t2, ← hh_eq]
        exact lamStepProd_pow2_period h hh_ge1 t2
      have h2h_dvd_P2 : 2 ^ hu2 ∣ P2 := by
        dsimp [P2]; rw [hh_eq]; exact pow_dvd_pow 2 (by omega)
      have hSk : Mat2.ModEq (2 ^ hu2) (Mat2.S ((4 * k + 2 : ℕ) : ℤ)) (Mat2.S 2) := by
        refine ⟨?_, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩
        rw [Int.modEq_iff_dvd]
        have h1 : (2 ^ hu2 : ℕ) ∣ k := dvd_trans h2h_dvd_P2 hP2_dvd_k
        obtain ⟨q2, hq2⟩ := h1
        refine ⟨-(4 * (q2 : ℤ)), ?_⟩
        have : (k : ℤ) = ((2 ^ hu2 : ℕ) : ℤ) * (q2 : ℤ) := by exact_mod_cast hq2
        dsimp only [Mat2.S]; push_cast; linarith
      have hP_S2 : Mat2.ModEq (2 ^ hu2) P (Mat2.I.mul (Mat2.S 2)) := by
        dsimp only [P]; rw [lamStepProd, Nat.zero_add]; exact hP0_I.mul hSk
      have h1 := hP_S2.1.sub hP_S2.2.2.1
      have h2 := hP_S2.2.1.sub hP_S2.2.2.2
      simp only [Mat2.I, Mat2.S, Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num : (1 : ℤ) * 2 + 0 * 1 - (0 * 2 + 1 * 1) = 1 * 1 + 0 * 0 - (0 * 1 + 1 * 0)) ▸ h2.symm)
    · have hu1 : hu2 = 1 := by omega
      simpa [hu1] using hrow2_mod2
  -- Combine mod 2^hv2 and mod vOdd into mod 2v, and mod 2^hu2 and mod uOdd into mod 2u!
  have hrow1_2v_full : P.a + P.c ≡ P.b + P.d [ZMOD ((2 * v : ℕ) : ℤ)] := by
    rw [← h2v_eq, Nat.cast_mul]
    have hcop_v : IsCoprime ((2 ^ hv2 : ℕ) : ℤ) (vOdd : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
      simpa using (Nat.Coprime.pow_left hv2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).gcd_eq_one
    rw [Int.modEq_iff_dvd] at hrow1_2v hrow1_vOdd ⊢
    exact hcop_v.mul_dvd hrow1_2v hrow1_vOdd
  have hrow2_2u_full : P.a - P.c ≡ P.b - P.d [ZMOD ((2 * u : ℕ) : ℤ)] := by
    rw [← h2u_eq, Nat.cast_mul]
    have hcop_u : IsCoprime ((2 ^ hu2 : ℕ) : ℤ) (uOdd : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
      simpa using (Nat.Coprime.pow_left hu2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).gcd_eq_one
    rw [Int.modEq_iff_dvd] at hrow2_2u hrow2_uOdd ⊢
    exact hcop_u.mul_dvd hrow2_2u hrow2_uOdd
  refine ⟨k, hk_ge, ?_, ?_⟩
  · rw [hM_eq]
    simp only [M₀, Mat2.mul]
    rw [Int.modEq_iff_dvd] at hrow1_2v_full ⊢
    obtain ⟨w, hw⟩ := hrow1_2v_full
    refine ⟨w, ?_⟩
    dsimp [K]; push_cast at hw ⊢
    linear_combination (u : ℤ) * hw
  · rw [hM_eq]
    simp only [M₀, Mat2.mul]
    rw [Int.modEq_iff_dvd] at hrow2_2u_full ⊢
    obtain ⟨w, hw⟩ := hrow2_2u_full
    refine ⟨w, ?_⟩
    dsimp [K]; push_cast at hw ⊢
    linear_combination (v : ℤ) * hw

/-- Hermite normal form uniqueness mod `K`: if `|det W| = 1` and
`⟨A₂, B₂, 0, D₂⟩ ≡ W * ⟨A₁, B₁, 0, D₁⟩ (mod K)` with `Aᵢ * Dᵢ = K` and `-Dᵢ < Bᵢ ≤ 0`,
then `A₁ = A₂`, `D₁ = D₂`, `B₁ = B₂`. -/
private lemma hermite_unique_mod {K A₁ D₁ A₂ D₂ : ℕ} {B₁ B₂ : ℤ} {W : Mat2}
    (_hK : 0 < K) (hA₁ : 0 < A₁) (_hD₁ : 0 < D₁) (hAD₁ : A₁ * D₁ = K)
    (hB₁_gt : -(D₁ : ℤ) < B₁) (hB₁_le : B₁ ≤ 0)
    (hA₂ : 0 < A₂) (hD₂ : 0 < D₂) (hAD₂ : A₂ * D₂ = K)
    (hB₂_gt : -(D₂ : ℤ) < B₂) (hB₂_le : B₂ ≤ 0)
    (hWdet : W.det.natAbs = 1)
    (hmod : Mat2.ModEq K ⟨(A₂ : ℤ), B₂, 0, (D₂ : ℤ)⟩ (W.mul ⟨(A₁ : ℤ), B₁, 0, (D₁ : ℤ)⟩)) :
    A₁ = A₂ ∧ D₁ = D₂ ∧ B₁ = B₂ := by
  have hA1_dvd_K : (A₁ : ℤ) ∣ (K : ℤ) := ⟨(D₁ : ℤ), by exact_mod_cast hAD₁.symm⟩
  have hA2_dvd_K : (A₂ : ℤ) ∣ (K : ℤ) := ⟨(D₂ : ℤ), by exact_mod_cast hAD₂.symm⟩
  have hA1_dvd_A2 : A₁ ∣ A₂ := by
    have h1 := Int.modEq_iff_dvd.mp hmod.1
    simp only [Mat2.mul, mul_zero, add_zero] at h1
    have h2 : (A₁ : ℤ) ∣ W.a * (A₁ : ℤ) - (A₂ : ℤ) := dvd_trans hA1_dvd_K h1
    have h3 : (A₁ : ℤ) ∣ (A₂ : ℤ) := by
      have := dvd_sub (dvd_mul_left (A₁ : ℤ) W.a) h2
      simpa using this
    exact_mod_cast h3
  have hA2_dvd_A1 : A₂ ∣ A₁ := by
    -- Multiply by W.adj on the left: W.adj * W = W.det * I
    have hinv := (Mat2.ModEq.refl K W.adj).mul hmod
    rw [← Mat2.mul_assoc, Mat2.adj_mul, Mat2.smul_mul, Mat2.I_mul] at hinv
    have h1 := Int.modEq_iff_dvd.mp hinv.1
    simp only [Mat2.mul, Mat2.smul, mul_zero, add_zero] at h1
    have h2 : (A₂ : ℤ) ∣ W.det * (A₁ : ℤ) - W.adj.a * (A₂ : ℤ) := dvd_trans hA2_dvd_K h1
    have h3 : (A₂ : ℤ) ∣ W.det * (A₁ : ℤ) := by
      have := dvd_add h2 (dvd_mul_left (A₂ : ℤ) W.adj.a)
      simpa using this
    have hdet_unit : W.det = 1 ∨ W.det = -1 := by omega
    have h4 : (A₂ : ℤ) ∣ (A₁ : ℤ) := by
      rcases hdet_unit with h | h
      · simpa [h] using h3
      · rw [h, neg_one_mul] at h3; exact dvd_neg.mp h3
    exact_mod_cast h4
  have hAeq : A₁ = A₂ := Nat.dvd_antisymm hA1_dvd_A2 hA2_dvd_A1
  subst hAeq
  have hDeq : D₁ = D₂ := Nat.eq_of_mul_eq_mul_left hA₁ (hAD₁.trans hAD₂.symm)
  subst hDeq
  -- From A₁ ≡ W.a * A₁ (mod A₁ * D₁), get W.a ≡ 1 (mod D₁)
  have hWa1 : W.a ≡ 1 [ZMOD (D₁ : ℤ)] := by
    have h1 := Int.modEq_iff_dvd.mp hmod.1
    simp only [Mat2.mul, mul_zero, add_zero] at h1
    obtain ⟨t, ht⟩ := h1
    rw [Int.modEq_iff_dvd]
    refine ⟨-t, ?_⟩
    have hK' : (K : ℤ) = (A₁ : ℤ) * (D₁ : ℤ) := by exact_mod_cast hAD₁.symm
    rw [hK'] at ht
    exact mul_left_cancel₀ (by omega : (A₁ : ℤ) ≠ 0) (by linarith)
  -- From B₂ ≡ W.a * B₁ + W.b * D₁ (mod K), reduce mod D₁ to get B₂ ≡ B₁ (mod D₁)
  have hD1_dvd_K : (D₁ : ℤ) ∣ (K : ℤ) := ⟨(A₁ : ℤ), by exact_mod_cast (mul_comm A₁ D₁ ▸ hAD₁.symm)⟩
  have hBmod : B₂ ≡ B₁ [ZMOD (D₁ : ℤ)] := by
    have h1 : B₂ ≡ W.a * B₁ + W.b * (D₁ : ℤ) [ZMOD (D₁ : ℤ)] := hmod.2.1.of_dvd hD1_dvd_K
    have h2 : W.a * B₁ + W.b * (D₁ : ℤ) ≡ 1 * B₁ + 0 [ZMOD (D₁ : ℤ)] :=
      (hWa1.mul (Int.ModEq.refl B₁)).add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (D₁ : ℤ) W.b))
    simpa using h1.trans h2
  have hBeq : B₁ = B₂ := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hBmod
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    linarith
  exact ⟨rfl, rfl, hBeq⟩

/-- Mod-4 alternating invariant when `Odd (u + v)`. -/
private lemma mod4_alternating_row (u v : ℕ) (hodd : Odd (u + v)) (k : ℕ) :
    let M₀ : Mat2 := ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩
    let M := lamMat M₀ k
    let flip : ℕ := if u % 2 = 1 then 0 else 1
    let sign : ℤ := if (k + flip) % 2 = 0 then 1 else -1
    (M.a ≡ sign * M.b [ZMOD 4] ∧ M.c ≡ sign * M.d [ZMOD 4]) ∧
    (M.a % 2 = 1 ∨ M.c % 2 = 1) := by
  intro M₀ M flip sign
  -- Prove by induction on k using S(4k+2) ≡ S(2) (mod 4)
  suffices hall : ∀ j : ℕ,
      let Mj := lamMat M₀ j
      let sgn : ℤ := if (j + flip) % 2 = 0 then 1 else -1
      (Mj.a ≡ sgn * Mj.b [ZMOD 4] ∧ Mj.c ≡ sgn * Mj.d [ZMOD 4]) ∧
      (Mj.a % 2 = 1 ∨ Mj.c % 2 = 1) by
    exact hall k
  intro j
  induction j with
  | zero =>
    dsimp only [lamMat, M₀, flip]
    rcases Nat.even_or_odd u with ⟨u', hu'⟩ | ⟨u', hu'⟩
    · have hv_odd : v % 2 = 1 := by rcases hodd with ⟨m, hm⟩; omega
      have hu_even : u % 2 = 0 := by omega
      simp only [show ¬ u % 2 = 1 by omega, ↓reduceIte, Nat.zero_add,
        show (1 : ℕ) % 2 ≠ 0 by decide, neg_one_mul, neg_neg]
      refine ⟨⟨?_, Int.ModEq.refl _⟩, Or.inr (by omega)⟩
      rw [Int.modEq_iff_dvd]; refine ⟨-(u' : ℤ), ?_⟩; omega
    · have hv_even : v % 2 = 0 := by rcases hodd with ⟨m, hm⟩; omega
      have hu_odd : u % 2 = 1 := by omega
      obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
      simp only [hu_odd, ↓reduceIte, Nat.add_zero, Nat.zero_mod, one_mul]
      refine ⟨⟨Int.ModEq.refl _, ?_⟩, Or.inl (by omega)⟩
      rw [Int.modEq_iff_dvd]; refine ⟨-(v' : ℤ), ?_⟩; omega
  | succ j ih =>
    obtain ⟨⟨ha, hc⟩, hodd_ac⟩ := ih
    set Mj := lamMat M₀ j
    have hstep_a : (lamMat M₀ (j + 1)).a = ((4 * j + 2 : ℕ) : ℤ) * Mj.a + Mj.b := by
      simp [lamMat, Mat2.mul, Mat2.S, mul_comm, Mj]
    have hstep_b : (lamMat M₀ (j + 1)).b = Mj.a := by simp [lamMat, Mat2.mul, Mat2.S, Mj]
    have hstep_c : (lamMat M₀ (j + 1)).c = ((4 * j + 2 : ℕ) : ℤ) * Mj.c + Mj.d := by
      simp [lamMat, Mat2.mul, Mat2.S, mul_comm, Mj]
    have hstep_d : (lamMat M₀ (j + 1)).d = Mj.c := by simp [lamMat, Mat2.mul, Mat2.S, Mj]
    have hpar_flip : ((j + 1 + flip) % 2 = 0) ↔ ((j + flip) % 2 ≠ 0) := by omega
    have hodd_step : (lamMat M₀ (j + 1)).a % 2 = 1 ∨ (lamMat M₀ (j + 1)).c % 2 = 1 := by
      rw [hstep_a, hstep_c]
      rcases hodd_ac with h1 | h1
      · left
        have hb1 : Mj.b % 2 = 1 := by
          have := ha.of_dvd (by decide : (2 : ℤ) ∣ 4)
          split_ifs at this <;> simp only [Int.ModEq] at this <;> omega
        have hev : ((4 * j + 2 : ℕ) : ℤ) * Mj.a = 2 * ((2 * (j : ℤ) + 1) * Mj.a) := by
          push_cast; ring
        rw [hev]; omega
      · right
        have hd1 : Mj.d % 2 = 1 := by
          have := hc.of_dvd (by decide : (2 : ℤ) ∣ 4)
          split_ifs at this <;> simp only [Int.ModEq] at this <;> omega
        have hev : ((4 * j + 2 : ℕ) : ℤ) * Mj.c = 2 * ((2 * (j : ℤ) + 1) * Mj.c) := by
          push_cast; ring
        rw [hev]; omega
    refine ⟨⟨?_, ?_⟩, hodd_step⟩
    · rw [hstep_a, hstep_b]
      by_cases hp : (j + flip) % 2 = 0
      · simp only [hp, ↓reduceIte, one_mul] at ha
        simp only [show ¬ (j + 1 + flip) % 2 = 0 by omega, ↓reduceIte, neg_one_mul]
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ha
        rw [Int.modEq_iff_dvd]
        refine ⟨-t - (j : ℤ) * Mj.a - Mj.a, ?_⟩; push_cast; linarith
      · simp only [hp, ↓reduceIte, neg_one_mul] at ha
        simp only [show (j + 1 + flip) % 2 = 0 by omega, ↓reduceIte, one_mul]
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ha
        rw [Int.modEq_iff_dvd]
        refine ⟨t - (j : ℤ) * Mj.a, ?_⟩; push_cast; linarith
    · rw [hstep_c, hstep_d]
      by_cases hp : (j + flip) % 2 = 0
      · simp only [hp, ↓reduceIte, one_mul] at hc
        simp only [show ¬ (j + 1 + flip) % 2 = 0 by omega, ↓reduceIte, neg_one_mul]
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hc
        rw [Int.modEq_iff_dvd]
        refine ⟨-t - (j : ℤ) * Mj.c - Mj.c, ?_⟩; push_cast; linarith
      · simp only [hp, ↓reduceIte, neg_one_mul] at hc
        simp only [show (j + 1 + flip) % 2 = 0 by omega, ↓reduceIte, one_mul]
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hc
        rw [Int.modEq_iff_dvd]
        refine ⟨t - (j : ℤ) * Mj.c, ?_⟩; push_cast; linarith

/-! ## 7. Main proof of `RationalMultiples` -/

private lemma state_mod4_invariant
    {u v K k₁ : ℕ} {st : ℕ → State K}
    (huv_odd : Odd (u + v))
    (hmat_factor : ∀ j, ∃ U : Mat2, U.det.natAbs = 1 ∧
      lamMat ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩ (k₁ + j) =
        U.mul ⟨((st j).A : ℤ), (st j).B, 0, ((st j).D : ℤ)⟩)
    (j : ℕ) :
    let flip : ℕ := if u % 2 = 1 then 0 else 1
    (st j).A % 2 = 1 ∧ 4 ∣ (st j).D ∧
    ((st j).B ≡ (if (k₁ + j + flip) % 2 = 0 then ((st j).A : ℤ) else -((st j).A : ℤ)) [ZMOD 4]) := by
  intro flip
  let M₀ : Mat2 := ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩
  obtain ⟨U, hUdet, hUeq⟩ := hmat_factor j
  obtain ⟨⟨hMa, hMc⟩, hModd⟩ := mod4_alternating_row u v huv_odd (k₁ + j)
  set sgn : ℤ := if (k₁ + j + flip) % 2 = 0 then 1 else -1
  have hU_unit : U.det = 1 ∨ U.det = -1 := by omega
  let Uinv := U.adj.smul U.det
  have hUinv_mul : Uinv.mul U = Mat2.I := by
    dsimp [Uinv]; rw [Mat2.smul_mul, Mat2.adj_mul, Mat2.smul_smul]
    have hsq : U.det * U.det = 1 := by rcases hU_unit with h | h <;> simp [h]
    rw [hsq, Mat2.one_smul]
  have hT_eq : (Mat2.mk ((st j).A : ℤ) (st j).B 0 ((st j).D : ℤ)) =
      Uinv.mul (lamMat M₀ (k₁ + j)) := by
    rw [hUeq, ← Mat2.mul_assoc, hUinv_mul, Mat2.I_mul]
  have hAB : ((st j).A : ℤ) ≡ sgn * (st j).B [ZMOD 4] := by
    have ha_eq : ((st j).A : ℤ) = Uinv.a * (lamMat M₀ (k₁ + j)).a + Uinv.b * (lamMat M₀ (k₁ + j)).c := by
      simpa [Mat2.mul] using congrArg Mat2.a hT_eq
    have hb_eq : (st j).B = Uinv.a * (lamMat M₀ (k₁ + j)).b + Uinv.b * (lamMat M₀ (k₁ + j)).d := by
      simpa [Mat2.mul] using congrArg Mat2.b hT_eq
    rw [ha_eq, hb_eq]
    have h1 := ((Int.ModEq.refl Uinv.a).mul hMa).add ((Int.ModEq.refl Uinv.b).mul hMc)
    have h2 : Uinv.a * (sgn * (lamMat M₀ (k₁ + j)).b) + Uinv.b * (sgn * (lamMat M₀ (k₁ + j)).d) =
        sgn * (Uinv.a * (lamMat M₀ (k₁ + j)).b + Uinv.b * (lamMat M₀ (k₁ + j)).d) := by ring
    rwa [h2] at h1
  have h0D : (0 : ℤ) ≡ sgn * ((st j).D : ℤ) [ZMOD 4] := by
    have hc_eq : (0 : ℤ) = Uinv.c * (lamMat M₀ (k₁ + j)).a + Uinv.d * (lamMat M₀ (k₁ + j)).c := by
      simpa [Mat2.mul] using congrArg Mat2.c hT_eq
    have hd_eq : ((st j).D : ℤ) = Uinv.c * (lamMat M₀ (k₁ + j)).b + Uinv.d * (lamMat M₀ (k₁ + j)).d := by
      simpa [Mat2.mul] using congrArg Mat2.d hT_eq
    rw [hc_eq, hd_eq]
    have h1 := ((Int.ModEq.refl Uinv.c).mul hMa).add ((Int.ModEq.refl Uinv.d).mul hMc)
    have h2 : Uinv.c * (sgn * (lamMat M₀ (k₁ + j)).b) + Uinv.d * (sgn * (lamMat M₀ (k₁ + j)).d) =
        sgn * (Uinv.c * (lamMat M₀ (k₁ + j)).b + Uinv.d * (lamMat M₀ (k₁ + j)).d) := by ring
    rwa [h2] at h1
  have hA_odd : (st j).A % 2 = 1 := by
    have h1 : (lamMat M₀ (k₁ + j)).a = U.a * ((st j).A : ℤ) := by
      rw [hUeq]; simp [Mat2.mul]
    have h2 : (lamMat M₀ (k₁ + j)).c = U.c * ((st j).A : ℤ) := by
      rw [hUeq]; simp [Mat2.mul]
    by_contra hA_ne
    have hA_ev : ((st j).A : ℤ) % 2 = 0 := by omega
    rcases hModd with ha1 | hc1
    · rw [h1, Int.mul_emod, hA_ev, mul_zero, Int.zero_emod] at ha1; omega
    · rw [h2, Int.mul_emod, hA_ev, mul_zero, Int.zero_emod] at hc1; omega
  have h4D : 4 ∣ (st j).D := by
    have h1 := Int.modEq_zero_iff_dvd.mp h0D.symm
    have hsgn_u : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
    have h2 : (4 : ℤ) ∣ ((st j).D : ℤ) := by
      rcases hsgn_u with h | h
      · simpa [h] using h1
      · rw [h, neg_one_mul] at h1; exact dvd_neg.mp h1
    exact_mod_cast h2
  have hBA : (st j).B ≡ (if (k₁ + j + flip) % 2 = 0 then ((st j).A : ℤ) else -((st j).A : ℤ)) [ZMOD 4] := by
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have h1 := (Int.ModEq.refl sgn).mul hAB.symm
    rw [← mul_assoc, hsgn_sq, one_mul] at h1
    dsimp only [sgn] at h1
    split_ifs at h1 ⊢
    · simpa using h1
    · simpa using h1
  exact ⟨hA_odd, h4D, hBA⟩

private lemma qAt_asymp_bound {K k₁ : ℕ} {st : ℕ → State K}
    (hinv : ∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K)
    (r : ℕ) :
    let qAt_r := (nextDigitData K (st r).A (st r).D (st r).B (k₁ + r)).1
    |((K : ℤ) * qAt_r) - 4 * ((st r).A : ℤ) ^ 2 * ((k₁ + r : ℕ) : ℤ)| ≤ 3 * (K : ℤ) ^ 2 := by
  intro qAt_r
  have hr := hinv r
  set Ar := (st r).A
  set Dr := (st r).D
  set Br := (st r).B
  have hAD : (Ar : ℤ) * (Dr : ℤ) = (K : ℤ) := by exact_mod_cast hr.2.2.1
  have hArK : (Ar : ℤ) ≤ (K : ℤ) := by
    have : Ar ≤ K := calc Ar ≤ Ar * Dr := Nat.le_mul_of_pos_right _ hr.2.1
      _ = K := hr.2.2.1
    exact_mod_cast this
  have hDrK : (Dr : ℤ) ≤ (K : ℤ) := by
    have : Dr ≤ K := calc Dr ≤ Ar * Dr := Nat.le_mul_of_pos_left _ hr.1
      _ = K := hr.2.2.1
    exact_mod_cast this
  have hrem_nn : 0 ≤ ((Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br) % (Dr : ℤ) :=
    Int.emod_nonneg _ (by have := hr.2.1; omega)
  have hrem_lt : ((Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br) % (Dr : ℤ) < (Dr : ℤ) :=
    Int.emod_lt_of_pos _ (by have := hr.2.1; omega)
  have hdiv_eq : (Dr : ℤ) * qAt_r +
      ((Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br) % (Dr : ℤ) =
      (Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br := by
    dsimp only [qAt_r, nextDigitData]
    have := Int.emod_add_mul_ediv ((Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br) (Dr : ℤ)
    linarith
  have h4kr : ((4 * (k₁ + r) + 2 : ℕ) : ℤ) = 4 * ((k₁ + r : ℕ) : ℤ) + 2 := by push_cast; ring
  have hmulA : (K : ℤ) * qAt_r - 4 * (Ar : ℤ) ^ 2 * ((k₁ + r : ℕ) : ℤ) =
      2 * (Ar : ℤ) ^ 2 + (Ar : ℤ) * Br -
      (Ar : ℤ) * (((Ar : ℤ) * ((4 * (k₁ + r) + 2 : ℕ) : ℤ) + Br) % (Dr : ℤ)) := by
    linear_combination (Ar : ℤ) * hdiv_eq - qAt_r * hAD + (Ar : ℤ) ^ 2 * h4kr
  rw [hmulA, abs_le]
  have hBr_ge : -(K : ℤ) ≤ Br := by have := hr.2.2.2.1; omega
  have hBr_le : Br ≤ 0 := hr.2.2.2.2.1
  constructor <;> nlinarith

private lemma pos_shift_p_lemma
    {p off J₀ M_off : ℕ} {pos : ℕ → ℕ} {step : Fin p → ℕ}
    (hp_pos : 0 < p) (hoff_M : off ≤ M_off)
    (hpos_strict : ∀ {a b}, a < b → pos a < pos b)
    (hstep_pos_iff_pos : ∀ t, M_off ≤ t →
      (0 < step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ ↔ ∃ j, J₀ ≤ j ∧ pos j = t))
    {j : ℕ} (hj : J₀ ≤ j) (hposj_ge : M_off ≤ pos j) :
    let T_grow := (Finset.univ.filter (fun i : Fin p => 0 < step i)).card
    pos (j + T_grow) = pos j + p := by
  intro T_grow
  let G : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => 0 < step i)
  have hgrow_j : 0 < step ⟨(pos j - off) % p, Nat.mod_lt _ hp_pos⟩ :=
    (hstep_pos_iff_pos (pos j) hposj_ge).mpr ⟨j, hj, rfl⟩
  have hgrow_jp : 0 < step ⟨(pos j + p - off) % p, Nat.mod_lt _ hp_pos⟩ := by
    have hmod : (pos j + p - off) % p = (pos j - off) % p := by
      rw [show pos j + p - off = (pos j - off) + p by omega, Nat.add_mod_right]
    simpa [hmod] using hgrow_j
  obtain ⟨j', _, hj'_eq⟩ := (hstep_pos_iff_pos (pos j + p) (by omega)).mp hgrow_jp
  have hj_lt_j' : j < j' := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · omega
    · have := hpos_strict hlt; omega
  let S_int : Finset ℕ :=
    (Finset.Ico (pos j) (pos j + p)).filter (fun t => 0 < step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩)
  have hcard1 : S_int.card = T_grow := by
    dsimp only [T_grow]
    apply Finset.card_bij (fun t _ => (⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ : Fin p))
    · intro t ht
      simp only [S_int, Finset.mem_filter] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.2
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [S_int, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
      have hmod : (t₁ - off) % p = (t₂ - off) % p := congrArg Fin.val heq
      have hdvd : (p : ℤ) ∣ ((t₁ - off : ℕ) : ℤ) - ((t₂ - off : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
      obtain ⟨c, hc⟩ := hdvd
      have hbd1 : ((t₁ - off : ℕ) : ℤ) - ((t₂ - off : ℕ) : ℤ) < (p : ℤ) := by omega
      have hbd2 : -((p : ℤ)) < ((t₁ - off : ℕ) : ℤ) - ((t₂ - off : ℕ) : ℤ) := by omega
      have hp_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hc0 : c = 0 := by nlinarith only [hc, hbd1, hbd2, hp_z]
      rw [hc0, mul_zero] at hc
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let r := (i.val + p - (pos j - off) % p) % p
      let t := pos j + r
      have hr_lt : r < p := Nat.mod_lt _ hp_pos
      have hmod_t : (t - off) % p = i.val := by
        have h1 : t - off = (pos j - off) + r := by dsimp [t]; omega
        rw [h1, Nat.add_mod]
        have h2 : ((pos j - off) % p + r % p) % p = i.val % p := by
          dsimp [r]
          rw [Nat.mod_mod, Nat.add_mod_mod]
          have hsum : (pos j - off) % p + (i.val + p - (pos j - off) % p) = i.val + p := by
            have := Nat.mod_lt (pos j - off) hp_pos; omega
          rw [hsum, Nat.add_mod_right]
        rw [h2, Nat.mod_eq_of_lt i.isLt]
      refine ⟨t, ?_, Fin.ext hmod_t⟩
      simp only [S_int, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by dsimp [t]; omega, by dsimp [t]; omega⟩, ?_⟩
      have hfin : (⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = i := Fin.ext hmod_t
      rwa [hfin]
  have hcard2 : S_int.card = j' - j := by
    rw [← Nat.card_Ico j j']
    symm
    apply Finset.card_bij (fun m _ => pos m)
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      simp only [S_int, Finset.mem_filter, Finset.mem_Ico]
      have hlo : pos j ≤ pos m := by
        rcases eq_or_lt_of_le hm.1 with rfl | hlt
        · exact le_rfl
        · exact (hpos_strict hlt).le
      have hhi : pos m < pos j + p := by rw [← hj'_eq]; exact hpos_strict hm.2
      refine ⟨⟨hlo, hhi⟩, (hstep_pos_iff_pos (pos m) (le_trans hposj_ge hlo)).mpr ⟨m, by omega, rfl⟩⟩
    · intro m₁ _ m₂ _ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hpos_strict hlt).ne heq
      · exact (hpos_strict hgt).ne heq.symm
    · intro t ht
      simp only [S_int, Finset.mem_filter, Finset.mem_Ico] at ht
      obtain ⟨m, _, hmt⟩ := (hstep_pos_iff_pos t (le_trans hposj_ge ht.1.1)).mp ht.2
      refine ⟨m, ?_, hmt⟩
      simp only [Finset.mem_Ico]
      constructor
      · by_contra hlt; push Not at hlt
        have := hpos_strict hlt; omega
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · omega
        · have := hpos_strict hlt; omega
  have hj'_val : j' = j + T_grow := by omega
  rwa [← hj'_val]

private lemma parity_eq_of_eq_tail_and_A
    {u v K k₁ j₁ j₂ : ℕ} {st : ℕ → State K}
    (huv_odd : Odd (u + v))
    (hinv : ∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K)
    (hmat_factor : ∀ j, ∃ U : Mat2, U.det.natAbs = 1 ∧
      lamMat ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩ (k₁ + j) =
        U.mul ⟨((st j).A : ℤ), (st j).B, 0, ((st j).D : ℤ)⟩)
    (hA_eq : (st j₁).A = (st j₂).A)
    (hD_eq : (st j₁).D = (st j₂).D)
    (htl_eq : (nextDigitData K (st j₁).A (st j₁).D (st j₁).B (k₁ + j₁)).2.1 =
      (nextDigitData K (st j₂).A (st j₂).D (st j₂).B (k₁ + j₂)).2.1) :
    let flip : ℕ := if u % 2 = 1 then 0 else 1
    (k₁ + j₁ + flip) % 2 = (k₁ + j₂ + flip) % 2 := by
  intro flip
  let tlAt : ℕ → List ℤ := fun j => (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1
  have hr_eq :
      (((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) % ((st j₁).D : ℤ) =
      (((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) % ((st j₂).D : ℤ) := by
    have hQR : ∀ j,
        let r := ((((st j).A : ℤ) * ((4 * (k₁ + j) + 2 : ℕ) : ℤ) + (st j).B) % ((st j).D : ℤ)).toNat
        let g := Nat.gcd (st j).D r
        (Mat2.listProd (tlAt j)).a = (((st j).D / g : ℕ) : ℤ) ∧
        (Mat2.listProd (tlAt j)).c = ((r / g : ℕ) : ℤ) ∧
        g * ((st j).D / g) = (st j).D ∧ g * (r / g) = r := by
      intro j
      have hj := hinv j
      set r := ((((st j).A : ℤ) * ((4 * (k₁ + j) + 2 : ℕ) : ℤ) + (st j).B) % ((st j).D : ℤ)).toNat
      set g := Nat.gcd (st j).D r
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hj.2.1
      have hgD : g * ((st j).D / g) = (st j).D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_lt : r < (st j).D := by
        have h1 : 0 ≤ (((st j).A : ℤ) * ((4 * (k₁ + j) + 2 : ℕ) : ℤ) + (st j).B) % ((st j).D : ℤ) :=
          Int.emod_nonneg _ (by have := hj.2.1; omega)
        have h2 : (((st j).A : ℤ) * ((4 * (k₁ + j) + 2 : ℕ) : ℤ) + (st j).B) % ((st j).D : ℤ) < ((st j).D : ℤ) :=
          Int.emod_lt_of_pos _ (by have := hj.2.1; omega)
        have hr_cast : (r : ℤ) = (((st j).A : ℤ) * ((4 * (k₁ + j) + 2 : ℕ) : ℤ) + (st j).B) % ((st j).D : ℤ) :=
          Int.toNat_of_nonneg h1
        omega
      have hQ_pos : 0 < (st j).D / g := Nat.div_pos (Nat.le_of_dvd hj.2.1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hR_lt : r / g < (st j).D / g :=
        Nat.lt_of_mul_lt_mul_left (by rw [hgr, hgD]; exact hr_lt)
      have hcop_g : Nat.Coprime (r / g) ((st j).D / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
      have hspec := evenTail_spec ((st j).D / g) (r / g) hQ_pos hR_lt hcop_g
      dsimp only [tlAt, nextDigitData]
      exact ⟨hspec.2.2.1, hspec.2.2.2.1, hgD, hgr⟩
    set r₁ := ((((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) % ((st j₁).D : ℤ)).toNat
    set r₂ := ((((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) % ((st j₂).D : ℤ)).toNat
    set g₁ := Nat.gcd (st j₁).D r₁
    set g₂ := Nat.gcd (st j₂).D r₂
    obtain ⟨ha1, hc1, hgD1, hgr1⟩ := hQR j₁
    obtain ⟨ha2, hc2, hgD2, hgr2⟩ := hQR j₂
    change g₁ * ((st j₁).D / g₁) = (st j₁).D at hgD1
    change g₂ * ((st j₂).D / g₂) = (st j₂).D at hgD2
    change g₁ * (r₁ / g₁) = r₁ at hgr1
    change g₂ * (r₂ / g₂) = r₂ at hgr2
    have htl_eq' : tlAt j₁ = tlAt j₂ := htl_eq
    rw [htl_eq'] at ha1 hc1
    have hQ_eq : (st j₁).D / g₁ = (st j₂).D / g₂ := by exact_mod_cast ha1.symm.trans ha2
    have hR_eq : r₁ / g₁ = r₂ / g₂ := by exact_mod_cast hc1.symm.trans hc2
    have hQ2_pos : 0 < (st j₂).D / g₂ := by
      have hg2 : 0 < g₂ := Nat.gcd_pos_of_pos_left r₂ (hinv j₂).2.1
      exact Nat.div_pos (Nat.le_of_dvd (hinv j₂).2.1 (Nat.gcd_dvd_left _ _)) hg2
    have hg_eq : g₁ = g₂ := by
      apply Nat.eq_of_mul_eq_mul_right hQ2_pos
      calc g₁ * ((st j₂).D / g₂) = g₁ * ((st j₁).D / g₁) := by rw [← hQ_eq]
        _ = (st j₁).D := hgD1
        _ = (st j₂).D := hD_eq
        _ = g₂ * ((st j₂).D / g₂) := hgD2.symm
    have hr_nat : r₁ = r₂ := by rw [← hgr1, ← hgr2, hR_eq, hg_eq]
    have hnn1 : 0 ≤ (((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) % ((st j₁).D : ℤ) :=
      Int.emod_nonneg _ (by have := (hinv j₁).2.1; omega)
    have hnn2 : 0 ≤ (((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) % ((st j₂).D : ℤ) :=
      Int.emod_nonneg _ (by have := (hinv j₂).2.1; omega)
    have hcast := congrArg (Nat.cast (R := ℤ)) hr_nat
    dsimp only [r₁, r₂] at hcast
    rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at hcast
  obtain ⟨hA1_odd, h4D1, hB1_mod4⟩ := state_mod4_invariant huv_odd hmat_factor j₁
  obtain ⟨_, h4D2, hB2_mod4⟩ := state_mod4_invariant huv_odd hmat_factor j₂
  have hB_eq_mod4 : (st j₁).B ≡ (st j₂).B [ZMOD 4] := by
    have h1 : (((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) ≡
        (((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) [ZMOD 4] := by
      have hm1 : (((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) % ((st j₁).D : ℤ) ≡
          (((st j₁).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) + (st j₁).B) [ZMOD 4] :=
        (Int.mod_modEq _ _).of_dvd (by exact_mod_cast h4D1)
      have hm2 : (((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) % ((st j₂).D : ℤ) ≡
          (((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) + (st j₂).B) [ZMOD 4] :=
        (Int.mod_modEq _ _).of_dvd (by exact_mod_cast h4D2)
      exact hm1.symm.trans (hr_eq ▸ hm2)
    rw [hA_eq] at h1
    have hsub := h1.sub (show ((st j₂).A : ℤ) * ((4 * (k₁ + j₁) + 2 : ℕ) : ℤ) ≡
        ((st j₂).A : ℤ) * ((4 * (k₁ + j₂) + 2 : ℕ) : ℤ) [ZMOD 4] by
      rw [Int.modEq_iff_dvd]
      refine ⟨((st j₂).A : ℤ) * ((j₂ : ℤ) - (j₁ : ℤ)), ?_⟩; push_cast; ring)
    simpa using hsub
  have h3 := hB1_mod4.symm.trans (hB_eq_mod4.trans hB2_mod4)
  change (if (k₁ + j₁ + flip) % 2 = 0 then ((st j₁).A : ℤ) else -((st j₁).A : ℤ)) ≡
      (if (k₁ + j₂ + flip) % 2 = 0 then ((st j₂).A : ℤ) else -((st j₂).A : ℤ)) [ZMOD 4] at h3
  rw [hA_eq] at h3 hA1_odd
  by_cases hp1 : (k₁ + j₁ + flip) % 2 = 0 <;> by_cases hp2 : (k₁ + j₂ + flip) % 2 = 0
  · omega
  · simp only [hp1, hp2, ↓reduceIte] at h3
    rw [Int.modEq_iff_dvd] at h3
    obtain ⟨w, hw⟩ := h3
    omega
  · simp only [hp1, hp2, ↓reduceIte] at h3
    rw [Int.modEq_iff_dvd] at h3
    obtain ⟨w, hw⟩ := h3
    omega
  · omega

private lemma odd_sum_implies_even_period
    {u v K k₁ pref0_len J₀ p₀ p : ℕ} {x : ℝ}
    {st : ℕ → State K}
    {base₀ : Fin p₀ → ℤ} {step₀ : Fin p₀ → ℕ}
    {base : Fin p → ℤ} {step : Fin p → ℕ}
    (huv_odd : Odd (u + v))
    (_hK_pos : 0 < K) (hp₀_pos : 0 < p₀)
    (hinv : ∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K)
    (hmat_factor : ∀ j, ∃ U : Mat2, U.det.natAbs = 1 ∧
      lamMat ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩ (k₁ + j) =
        U.mul ⟨((st j).A : ℤ), (st j).B, 0, ((st j).D : ℤ)⟩)
    (htl_even : ∀ j, (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1.length % 2 = 0)
    (hdig_of_pos : ∀ j,
      ((IntFractPair.stream x (pref0_len + blockSum (fun r => 1 + (nextDigitData K (st r).A (st r).D (st r).B (k₁ + r)).2.1.length) j)).map (fun pair => pair.b)).getD 0 =
        (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).1)
    (hdig_of_tail : ∀ j r (hr : r < (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1.length),
      ((IntFractPair.stream x (pref0_len + blockSum (fun s => 1 + (nextDigitData K (st s).A (st s).D (st s).B (k₁ + s)).2.1.length) j + 1 + r)).map (fun pair => pair.b)).getD 0 =
        (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1[r]'hr)
    (hex₀_eq : ∀ (b : ℕ) (i : Fin p₀),
      (IntFractPair.stream x (pref0_len + blockSum (fun s => 1 + (nextDigitData K (st s).A (st s).D (st s).B (k₁ + s)).2.1.length) J₀ + b * p₀ + i.val)).map (fun pair => pair.b) =
        some (base₀ i + (b : ℤ) * (step₀ i : ℤ)))
    (hstep₀_pos_iff : ∀ t, pref0_len + blockSum (fun s => 1 + (nextDigitData K (st s).A (st s).D (st s).B (k₁ + s)).2.1.length) J₀ ≤ t →
      (0 < step₀ ⟨(t - (pref0_len + blockSum (fun s => 1 + (nextDigitData K (st s).A (st s).D (st s).B (k₁ + s)).2.1.length) J₀)) % p₀, Nat.mod_lt _ hp₀_pos⟩ ↔
        ∃ j, J₀ ≤ j ∧ pref0_len + blockSum (fun s => 1 + (nextDigitData K (st s).A (st s).D (st s).B (k₁ + s)).2.1.length) j = t))
    (hex : Expands x p base step) :
    Even p := by
  let qAt : ℕ → ℤ := fun j => (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).1
  let tlAt : ℕ → List ℤ := fun j => (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1
  let lenAt : ℕ → ℕ := fun j => 1 + (tlAt j).length
  obtain ⟨hp_pos, off, hdig⟩ := hex
  let pos : ℕ → ℕ := fun j => pref0_len + blockSum lenAt j
  have hlen_pos_all : ∀ j, 0 < lenAt j := fun j => by dsimp [lenAt]; omega
  have hlen_odd_all : ∀ j, lenAt j % 2 = 1 := fun j => by
    dsimp [lenAt, tlAt]; have := htl_even j; omega
  have hpos_step : ∀ j, pos (j + 1) = pos j + lenAt j := fun j => by
    dsimp [pos]; rw [blockSum]; omega
  have hpos_strict : ∀ {a b}, a < b → pos a < pos b := fun h => by
    dsimp [pos]; have := blockSum_strictMono lenAt hlen_pos_all h; omega
  let M_off := max off (pos J₀)
  let dig : ℕ → ℤ := fun t => ((IntFractPair.stream x t).map (fun pair => pair.b)).getD 0
  have hdig_exp : ∀ t, off ≤ t →
      dig t = base ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ +
        (((t - off) / p : ℕ) : ℤ) * (step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ : ℤ) := by
    intro t ht
    have hidx : off + (t - off) / p * p + (t - off) % p = t := by
      have hdm := Nat.div_add_mod (t - off) p
      rw [Nat.mul_comm] at hdm; omega
    have h := hdig ((t - off) / p) ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩
    rw [hidx] at h
    dsimp only [dig]; rw [h]; rfl
  have hstep_pos_iff_pos : ∀ t, M_off ≤ t →
      (0 < step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ ↔ ∃ j, J₀ ≤ j ∧ pos j = t) := by
    intro t ht
    have ht_off : off ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : pos J₀ ≤ t := le_trans (le_max_right _ _) ht
    have hdiff_p : dig (t + p * p₀) - dig t =
        (p₀ : ℤ) * (step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ : ℤ) := by
      rw [hdig_exp (t + p * p₀) (by omega), hdig_exp t ht_off]
      have hsub : t + p * p₀ - off = (t - off) + p₀ * p := by rw [mul_comm p p₀]; omega
      have hmod : (t + p * p₀ - off) % p = (t - off) % p := by
        rw [hsub, Nat.add_mul_mod_self_right]
      have hdiv : (t + p * p₀ - off) / p = (t - off) / p + p₀ := by
        rw [hsub, Nat.add_mul_div_right _ _ hp_pos]
      have hfin : (⟨(t + p * p₀ - off) % p, Nat.mod_lt _ hp_pos⟩ : Fin p) =
          ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ := Fin.ext hmod
      rw [hfin, hdiv]; push_cast; ring
    have hdiff_p0 : dig (t + p * p₀) - dig t =
        (p : ℤ) * (step₀ ⟨(t - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ : ℤ) := by
      have hdig0 : ∀ w, pos J₀ ≤ w →
          dig w = base₀ ⟨(w - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ +
            (((w - pos J₀) / p₀ : ℕ) : ℤ) * (step₀ ⟨(w - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ : ℤ) := by
        intro w hw
        have hidx : pos J₀ + (w - pos J₀) / p₀ * p₀ + (w - pos J₀) % p₀ = w := by
          have hdm := Nat.div_add_mod (w - pos J₀) p₀
          rw [Nat.mul_comm] at hdm; omega
        have h := hex₀_eq ((w - pos J₀) / p₀) ⟨(w - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩
        change (IntFractPair.stream x (pos J₀ + (w - pos J₀) / p₀ * p₀ + (w - pos J₀) % p₀)).map _ = _ at h
        rw [hidx] at h
        dsimp only [dig]; rw [h]; rfl
      rw [hdig0 (t + p * p₀) (by omega), hdig0 t ht_pos]
      have hsub : t + p * p₀ - pos J₀ = (t - pos J₀) + p * p₀ := by omega
      have hmod : (t + p * p₀ - pos J₀) % p₀ = (t - pos J₀) % p₀ := by
        rw [hsub, Nat.add_mul_mod_self_right]
      have hdiv : (t + p * p₀ - pos J₀) / p₀ = (t - pos J₀) / p₀ + p := by
        rw [hsub, Nat.add_mul_div_right _ _ hp₀_pos]
      have hfin : (⟨(t + p * p₀ - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ : Fin p₀) =
          ⟨(t - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ := Fin.ext hmod
      rw [hfin, hdiv]; push_cast; ring
    have hstep_iff : 0 < step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ ↔
        0 < step₀ ⟨(t - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ := by
      have heq : (p₀ : ℤ) * (step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ : ℤ) =
          (p : ℤ) * (step₀ ⟨(t - pos J₀) % p₀, Nat.mod_lt _ hp₀_pos⟩ : ℤ) := by
        linarith [hdiff_p, hdiff_p0]
      constructor <;> intro h <;> nlinarith
    rw [hstep_iff]
    exact hstep₀_pos_iff t ht_pos
  -- Pick a starting block j₀ >= J₀ with M_off <= pos j₀
  let j₀ := J₀ + M_off
  have hj₀_ge : J₀ ≤ j₀ := by dsimp [j₀]; omega
  have hpos_j₀_ge : M_off ≤ pos j₀ := by
    have hgrow : ∀ m, m ≤ blockSum lenAt m := by
      intro m
      induction m with
      | zero => simp [blockSum]
      | succ m ih => rw [blockSum]; have := hlen_pos_all m; omega
    have := hgrow j₀
    dsimp only [pos]; omega
  -- Count T_grow = number of growing residues mod p!
  let G : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => 0 < step i)
  let T_grow : ℕ := G.card
  -- Show that for EVERY j >= j₀, pos (j + T_grow) = pos j + p!
  have hpos_shift_p : ∀ j, j₀ ≤ j → pos (j + T_grow) = pos j + p := by
    intro j hj
    have hposj_ge : M_off ≤ pos j := le_trans hpos_j₀_ge (by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (hpos_strict hlt).le)
    exact pos_shift_p_lemma hp_pos (le_max_left _ _) hpos_strict hstep_pos_iff_pos (by omega) hposj_ge
  have hT_grow_pos : 0 < T_grow := by
    have := hpos_shift_p j₀ le_rfl
    by_contra h0
    have hT0 : T_grow = 0 := by omega
    rw [hT0, Nat.add_zero] at this
    omega
  have hp_mod_Tgrow : p % 2 = T_grow % 2 := by
    have hpar : ∀ r, (pos (j₀ + r) - pos j₀) % 2 = r % 2 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, hpos_step]
        have hle : pos j₀ ≤ pos (j₀ + r) := by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp
          · exact (hpos_strict (by omega)).le
        have ho := hlen_odd_all (j₀ + r)
        omega
    have h1 := hpar T_grow
    rw [hpos_shift_p j₀ le_rfl, Nat.add_sub_cancel_left] at h1
    exact h1
  have hpos_b : ∀ b, pos (j₀ + b * T_grow) = pos j₀ + b * p := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show j₀ + (b + 1) * T_grow = (j₀ + b * T_grow) + T_grow by ring,
        hpos_shift_p _ (by omega), ih]
      ring
  have hq_asymp : ∀ r, |((K : ℤ) * qAt r) - 4 * ((st r).A : ℤ) ^ 2 * ((k₁ + r : ℕ) : ℤ)| ≤
      3 * (K : ℤ) ^ 2 := fun r => qAt_asymp_bound hinv r
  set i₀ : Fin p := ⟨(pos j₀ - off) % p, Nat.mod_lt _ hp_pos⟩
  set b₀ : ℕ := (pos j₀ - off) / p
  have hq_lin : ∀ b, qAt (j₀ + b * T_grow) = base i₀ + ((b₀ + b : ℕ) : ℤ) * (step i₀ : ℤ) := by
    intro b
    have hdp : dig (pos (j₀ + b * T_grow)) = qAt (j₀ + b * T_grow) := hdig_of_pos (j₀ + b * T_grow)
    rw [← hdp, hpos_b b, hdig_exp (pos j₀ + b * p) (by
      have : off ≤ pos j₀ := le_trans (le_max_left _ _) hpos_j₀_ge; omega)]
    have hoff_le : off ≤ pos j₀ := le_trans (le_max_left _ _) hpos_j₀_ge
    have hsub : pos j₀ + b * p - off = (pos j₀ - off) + b * p := by omega
    have hmod : (pos j₀ + b * p - off) % p = (pos j₀ - off) % p := by
      rw [hsub, Nat.add_mul_mod_self_right]
    have hdiv : (pos j₀ + b * p - off) / p = b₀ + b := by
      rw [hsub, Nat.add_mul_div_right _ _ hp_pos]
    have hfin : (⟨(pos j₀ + b * p - off) % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = i₀ := Fin.ext hmod
    rw [hfin, hdiv]
  let B_val : ℤ := 3 * (K : ℤ) ^ 2 + (K : ℤ) * |base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)| +
    4 * (K : ℤ) ^ 2 * ((k₁ + j₀ : ℕ) : ℤ)
  have hB_val_nn : 0 ≤ B_val := by dsimp [B_val]; positivity
  let B_big : ℕ := B_val.toNat + 1
  have hA_fixed : ∀ b, B_big ≤ b →
      4 * ((st (j₀ + b * T_grow)).A : ℤ) ^ 2 * (T_grow : ℤ) = (K : ℤ) * (step i₀ : ℤ) := by
    intro b hb
    have hasymp := hq_asymp (j₀ + b * T_grow)
    rw [hq_lin b] at hasymp
    set Ar := ((st (j₀ + b * T_grow)).A : ℤ)
    have hArK : Ar ≤ (K : ℤ) := by
      have hr := hinv (j₀ + b * T_grow)
      have : (st (j₀ + b * T_grow)).A ≤ K := calc
        (st (j₀ + b * T_grow)).A ≤ (st (j₀ + b * T_grow)).A * (st (j₀ + b * T_grow)).D :=
          Nat.le_mul_of_pos_right _ hr.2.1
        _ = K := hr.2.2.1
      dsimp only [Ar]; exact_mod_cast this
    have hAr0 : 0 ≤ Ar := Nat.cast_nonneg _
    have hsplit : (K : ℤ) * (base i₀ + ((b₀ + b : ℕ) : ℤ) * (step i₀ : ℤ)) -
        4 * Ar ^ 2 * ((k₁ + (j₀ + b * T_grow) : ℕ) : ℤ) =
        (b : ℤ) * ((K : ℤ) * (step i₀ : ℤ) - 4 * Ar ^ 2 * (T_grow : ℤ)) +
        ((K : ℤ) * (base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)) - 4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hsplit] at hasymp
    by_contra hne
    have hge1 : 1 ≤ |(K : ℤ) * (step i₀ : ℤ) - 4 * Ar ^ 2 * (T_grow : ℤ)| := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hne)) with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have h1 : (b : ℤ) ≤ |(b : ℤ) * ((K : ℤ) * (step i₀ : ℤ) - 4 * Ar ^ 2 * (T_grow : ℤ))| := by
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
      rw [abs_mul, abs_of_nonneg hb0]; nlinarith only [hge1, hb0]
    have h2 : |(K : ℤ) * (base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)) -
        4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ)| ≤
        (K : ℤ) * |base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)| +
        4 * (K : ℤ) ^ 2 * ((k₁ + j₀ : ℕ) : ℤ) := by
      have htri := abs_sub ((K : ℤ) * (base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)))
        (4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ))
      have habsK : |(K : ℤ) * (base i₀ + (b₀ : ℤ) * (step i₀ : ℤ))| =
          (K : ℤ) * |base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
      have habs4 : |4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ)| = 4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ) :=
        abs_of_nonneg (by positivity)
      rw [habsK, habs4] at htri
      have hsq : Ar ^ 2 ≤ (K : ℤ) ^ 2 := by nlinarith only [hAr0, hArK]
      have hkj0 : (0 : ℤ) ≤ ((k₁ + j₀ : ℕ) : ℤ) := Nat.cast_nonneg _
      have h4le : 4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ) ≤ 4 * (K : ℤ) ^ 2 * ((k₁ + j₀ : ℕ) : ℤ) := by
        nlinarith only [hsq, hkj0]
      linarith only [htri, h4le]
    have htri2 := abs_sub_abs_le_abs_add
      ((b : ℤ) * ((K : ℤ) * (step i₀ : ℤ) - 4 * Ar ^ 2 * (T_grow : ℤ)))
      ((K : ℤ) * (base i₀ + (b₀ : ℤ) * (step i₀ : ℤ)) - 4 * Ar ^ 2 * ((k₁ + j₀ : ℕ) : ℤ))
    have hbb : (B_big : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hBbig_eq : (B_big : ℤ) = B_val + 1 := by
      dsimp [B_big]; rw [Int.toNat_of_nonneg hB_val_nn]
    dsimp only [B_val] at hBbig_eq
    linarith only [hasymp, h1, h2, htri2, hbb, hBbig_eq]
  set j₁ := j₀ + B_big * T_grow
  set j₂ := j₀ + (B_big + 1) * T_grow
  have hj₂_eq : j₂ = j₁ + T_grow := by dsimp [j₁, j₂]; ring
  have hA_eq : (st j₁).A = (st j₂).A := by
    have h1 := hA_fixed B_big le_rfl
    have h2 := hA_fixed (B_big + 1) (by omega)
    have hsq : ((st j₁).A : ℤ) ^ 2 = ((st j₂).A : ℤ) ^ 2 := by
      have hT' : (4 : ℤ) * (T_grow : ℤ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hT' (by linarith)
    have hsq_nat : (st j₁).A * (st j₁).A = (st j₂).A * (st j₂).A := by
      have : ((st j₁).A : ℤ) * ((st j₁).A : ℤ) = ((st j₂).A : ℤ) * ((st j₂).A : ℤ) := by
        linarith [sq ((st j₁).A : ℤ), sq ((st j₂).A : ℤ)]
      exact_mod_cast this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith only [hsq_nat, hlt]
    · nlinarith only [hsq_nat, hgt]
  have hD_eq : (st j₁).D = (st j₂).D := by
    have h1 := (hinv j₁).2.2.1
    have h2 := (hinv j₂).2.2.1
    rw [hA_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (hinv j₂).1 (h1.trans h2.symm)
  have hpos_j₂ : pos j₂ = pos j₁ + p := by
    rw [hj₂_eq]; exact hpos_shift_p j₁ (by dsimp [j₁]; omega)
  have hpos_j₂_succ : pos (j₂ + 1) = pos (j₁ + 1) + p := by
    rw [hj₂_eq, show j₁ + T_grow + 1 = (j₁ + 1) + T_grow by omega]
    exact hpos_shift_p (j₁ + 1) (by dsimp [j₁]; omega)
  have hlen_eq : lenAt j₁ = lenAt j₂ := by
    have h1 := hpos_step j₁
    have h2 := hpos_step j₂
    omega
  have htl_len_eq : (tlAt j₁).length = (tlAt j₂).length := by
    dsimp [lenAt] at hlen_eq; omega
  have htl_eq : tlAt j₁ = tlAt j₂ := by
    apply List.ext_getElem htl_len_eq
    intro r hr1 hr2
    rw [← hdig_of_tail j₁ r hr1, ← hdig_of_tail j₂ r hr2]
    have hposj₁_ge : M_off ≤ pos j₁ := le_trans hpos_j₀_ge (by
      rcases Nat.eq_zero_or_pos (B_big * T_grow) with h0 | hpos
      · dsimp [j₁]; rw [h0, Nat.add_zero]
      · exact (hpos_strict (by dsimp [j₁]; omega)).le)
    let t := pos j₁ + 1 + r
    have ht_ge : M_off ≤ t := by dsimp [t]; omega
    have ht_off : off ≤ t := le_trans (le_max_left _ _) ht_ge
    have hnot_grow : step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ = 0 := by
      by_contra hne0
      have hpos_step' : 0 < step ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ := Nat.pos_of_ne_zero hne0
      obtain ⟨m, _, hmt⟩ := (hstep_pos_iff_pos t ht_ge).mp hpos_step'
      have hlt1 : pos j₁ < pos m := by rw [hmt]; dsimp [t]; omega
      have hlt2 : pos m < pos (j₁ + 1) := by
        rw [hmt, hpos_step]; dsimp [t, lenAt]; omega
      have hm1 : j₁ < m := by
        by_contra h; push Not at h
        rcases eq_or_lt_of_le h with rfl | hgt
        · omega
        · have := hpos_strict hgt; omega
      have hm2 : m < j₁ + 1 := by
        by_contra h; push Not at h
        rcases eq_or_lt_of_le h with rfl | hgt
        · omega
        · have := hpos_strict hgt; omega
      omega
    have htp : pos j₂ + 1 + r = t + p := by rw [hpos_j₂]; dsimp [t]; omega
    change dig (pos j₁ + 1 + r) = dig (pos j₂ + 1 + r)
    rw [htp, hdig_exp (t + p) (by omega), hdig_exp t ht_off]
    have hsub : t + p - off = (t - off) + p := by omega
    have hmod : (t + p - off) % p = (t - off) % p := by rw [hsub, Nat.add_mod_right]
    have hfin : (⟨(t + p - off) % p, Nat.mod_lt _ hp_pos⟩ : Fin p) =
        ⟨(t - off) % p, Nat.mod_lt _ hp_pos⟩ := Fin.ext hmod
    rw [hfin, hnot_grow]
    simp
  have hpar_j := parity_eq_of_eq_tail_and_A huv_odd hinv hmat_factor hA_eq hD_eq htl_eq
  dsimp only at hpar_j
  have hT_even : T_grow % 2 = 0 := by rw [hj₂_eq] at hpar_j; omega
  have hp_even : p % 2 = 0 := by omega
  exact Nat.even_iff.mpr hp_even

private lemma rational_multiples_proof : RationalMultiples := by
  intro u v hu hv hcop
  let x : ℝ := ((u : ℝ) / (v : ℝ)) * Real.exp 1
  let M₀ : Mat2 := ⟨(u : ℤ), (u : ℤ), (v : ℤ), -(v : ℤ)⟩
  have hM₀_det : M₀.det = -(2 * (u : ℤ) * (v : ℤ)) := by dsimp [M₀, Mat2.det]; ring
  have hM₀_det_ne : M₀.det ≠ 0 := by
    rw [hM₀_det]; have : (0 : ℤ) < (u : ℤ) * (v : ℤ) := by positivity
    linarith
  have hK_eq : M₀.det.natAbs = 2 * u * v := by
    rw [hM₀_det, Int.natAbs_neg]
    have : (2 * (u : ℤ) * (v : ℤ)) = ((2 * u * v : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  have hx_eq : x = M₀.act (lamT 0) := by
    dsimp only [x, M₀, Mat2.act]
    rw [exp_one_eq_lamT_zero]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  let K : ℕ := M₀.det.natAbs
  have hK_val : K = 2 * u * v := hK_eq
  have hK_pos : 0 < K := by rw [hK_val]; positivity
  -- Initial reduction
  obtain ⟨k₀, pref, U₀, A₀, D₀, B₀, hk₀, hpref_tail, hU₀_det, hMk₀_eq, hA₀, hD₀, hAD₀, hB₀, hinit⟩ :=
    initial_reduction M₀ hM₀_det_ne
  -- One step to k₁ = k₀ + 1
  let res0 := nextDigitData K A₀ D₀ B₀ k₀
  let q₀ := res0.1
  let tl₀ := res0.2.1
  let A₁ := res0.2.2.1
  let B₁ := res0.2.2.2.1
  let D₁ := res0.2.2.2.2
  obtain ⟨_, htl₀_pos, _, hA₁, hD₁, hAD₁, hB₁_gt, hB₁_le, hy₁_gt1, hmat0, hstep0⟩ :=
    nextDigitData_step K hK_pos A₀ D₀ B₀ k₀ hA₀ hD₀ hAD₀ hk₀
  let k₁ := k₀ + 1
  let U₁ : Mat2 := U₀.mul (Mat2.listProd (q₀ :: tl₀))
  have hU₁_det : U₁.det.natAbs = 1 := by
    dsimp [U₁]
    rw [Mat2.det_mul, Int.natAbs_mul, hU₀_det, one_mul, Mat2.det_listProd]
    rcases Nat.even_or_odd (q₀ :: tl₀).length with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
    · rw [hm, pow_succ, pow_mul]; norm_num
  have hMk₁_eq : lamMat M₀ k₁ = U₁.mul ⟨(A₁ : ℤ), B₁, 0, (D₁ : ℤ)⟩ := by
    dsimp [k₁, U₁]
    rw [lamMat, hMk₀_eq, Mat2.mul_assoc, ← hmat0, Mat2.mul_assoc]
  -- Deterministic orbit starting at k₁
  let st : ℕ → State K := fun j =>
    (stateStep K hK_pos)^[j] ⟨A₁, B₁, D₁, ⟨k₁ % K, Nat.mod_lt _ hK_pos⟩⟩
  obtain ⟨hinv, J₀, T, hTpos, hKT, hper⟩ :=
    orbit_eventually_periodic K hK_pos k₁ (by omega) A₁ D₁ B₁ hA₁ hD₁ hAD₁ hB₁_gt hB₁_le
  let y : ℕ → ℝ := fun j =>
    (((st j).A : ℝ) * lamT (k₁ + j) + ((st j).B : ℝ)) / ((st j).D : ℝ)
  let qAt : ℕ → ℤ := fun j => (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).1
  let tlAt : ℕ → List ℤ := fun j => (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.1
  let lenAt : ℕ → ℕ := fun j => 1 + (tlAt j).length
  have hstep_all : ∀ j,
      (tlAt j).length % 2 = 0 ∧
      (∀ d ∈ tlAt j, 1 ≤ d) ∧
      (∀ d ∈ tlAt j, d ≤ (K : ℤ) - 1) ∧
      1 < y (j + 1) ∧
      (Mat2.listProd (qAt j :: tlAt j)).mul
        ⟨((st (j + 1)).A : ℤ), (st (j + 1)).B, 0, ((st (j + 1)).D : ℤ)⟩ =
        (Mat2.mk ((st j).A : ℤ) (st j).B 0 ((st j).D : ℤ)).mul
          (Mat2.S ((4 * (k₁ + j) + 2 : ℕ) : ℤ)) ∧
      y j = (Mat2.listProd (qAt j :: tlAt j)).act (y (j + 1)) := by
    intro j
    obtain ⟨hA, hD, hAD, _, _, hm⟩ := hinv j
    obtain ⟨hev, hpos, hle, _, _, _, _, _, hy_next, hmatj, hact⟩ :=
      nextDigitData_step K hK_pos (st j).A (st j).D (st j).B (k₁ + j) hA hD hAD (by omega)
    have hst_succ : st (j + 1) =
        ⟨(nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.1,
         (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.1,
         (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.2,
         ⟨(k₁ + j + 1) % K, Nat.mod_lt _ hK_pos⟩⟩ := by
      have h1 : st (j + 1) = stateStep K hK_pos (st j) :=
        Function.iterate_succ_apply' (stateStep K hK_pos) j _
      rw [h1, stateStep_eq_at_k K hK_pos (st j) (k₁ + j) hAD hm]
    have hy_eq : y (j + 1) =
        (((nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.1 : ℝ) *
          lamT (k₁ + j + 1) +
         ((nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.1 : ℝ)) /
        ((nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.2 : ℝ) := by
      dsimp only [y]; rw [hst_succ, show k₁ + (j + 1) = k₁ + j + 1 by omega]
    have hA_eq : (st (j + 1)).A = (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.1 := by
      rw [hst_succ]
    have hB_eq : (st (j + 1)).B = (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.1 := by
      rw [hst_succ]
    have hD_eq : (st (j + 1)).D = (nextDigitData K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.2 := by
      rw [hst_succ]
    rw [hy_eq, hA_eq, hB_eq, hD_eq]
    exact ⟨hev, hpos, hle, hy_next, hmatj, hact⟩
  -- Exact unimodular matrix factorization for EVERY j >= 0!
  have hmat_factor : ∀ j, ∃ U : Mat2, U.det.natAbs = 1 ∧
      lamMat M₀ (k₁ + j) = U.mul ⟨((st j).A : ℤ), (st j).B, 0, ((st j).D : ℤ)⟩ := by
    intro j
    induction j with
    | zero =>
      exact ⟨U₁, hU₁_det, by simpa [st] using hMk₁_eq⟩
    | succ j ih =>
      obtain ⟨U, hUdet, hUeq⟩ := ih
      obtain ⟨_, _, _, _, hmatj, _⟩ := hstep_all j
      let V := Mat2.listProd (qAt j :: tlAt j)
      refine ⟨U.mul V, ?_, ?_⟩
      · rw [Mat2.det_mul, Int.natAbs_mul, hUdet, one_mul, Mat2.det_listProd]
        rcases Nat.even_or_odd (qAt j :: tlAt j).length with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
        · rw [hm, pow_succ, pow_mul]; norm_num
      · rw [← Nat.add_assoc, lamMat, hUeq, Mat2.mul_assoc, ← hmatj, Mat2.mul_assoc]
  -- Stream peeling from x to y j
  let pref0_len : ℕ := pref.length + (1 + tl₀.length)
  have hstream_y0 : ∀ t,
      IntFractPair.stream x (pref0_len + t) = IntFractPair.stream (y 0) t := by
    intro t
    have hy0_gt1 : 1 < ((A₀ : ℝ) * lamT k₀ + (B₀ : ℝ)) / (D₀ : ℝ) := by
      rw [hstep0]
      have hpos : ∀ d ∈ (q₀ :: tl₀), 1 ≤ d := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp [q₀, res0, nextDigitData]
          have hD₀K : D₀ ≤ K := calc
            D₀ ≤ A₀ * D₀ := Nat.le_mul_of_pos_left _ hA₀
            _ = K := hAD₀
          have hc0 : 12 * K + 6 ≤ 4 * k₀ + 2 := by omega
          have hB_ge : -(2 * (K : ℤ)) ≤ B₀ := (abs_le.mp hB₀).1
          have h1 : (D₀ : ℤ) ≤ (A₀ : ℤ) * ((4 * k₀ + 2 : ℕ) : ℤ) + B₀ := by
            have hA1 : (1 : ℤ) ≤ (A₀ : ℤ) := by exact_mod_cast hA₀
            have hc0' : 12 * (K : ℤ) + 6 ≤ ((4 * k₀ + 2 : ℕ) : ℤ) := by exact_mod_cast hc0
            have hD₀K' : (D₀ : ℤ) ≤ (K : ℤ) := by exact_mod_cast hD₀K
            nlinarith
          exact Int.le_ediv_of_mul_le (by omega) (by rw [one_mul]; exact h1)
        · exact htl₀_pos d hd'
      exact listProd_act_gt_one (q₀ :: tl₀) (List.cons_ne_nil _ _) hpos hy₁_gt1
    rw [hx_eq, hinit, show pref0_len + t = pref.length + ((q₀ :: tl₀).length + t) by
      simp [pref0_len]; omega]
    rw [stream_listProd_shift pref hpref_tail hy0_gt1, hstep0]
    exact stream_listProd_shift (q₀ :: tl₀) htl₀_pos hy₁_gt1 t
  have hstream_yj : ∀ j t,
      IntFractPair.stream (y 0) (blockSum lenAt j + t) = IntFractPair.stream (y j) t := by
    intro j
    induction j with
    | zero => intro t; simp [blockSum]
    | succ j ih =>
      intro t
      rw [blockSum, Nat.add_assoc, ih]
      obtain ⟨_, hpos, _, hy_next, _, hact⟩ := hstep_all j
      rw [hact]
      have hlen_eq : lenAt j = (qAt j :: tlAt j).length := by simp [lenAt]; omega
      rw [hlen_eq]
      exact stream_listProd_shift (qAt j :: tlAt j) hpos hy_next t
  -- Build canonical Expands x p₀ base₀ step₀ from the periodic cycle [J₀, J₀ + T)
  have hst_per_mul : ∀ b j, st (J₀ + b * T + j) = st (J₀ + j) := by
    intro b
    induction b with
    | zero => intro j; simp
    | succ b ih =>
      intro j
      have hper' : st (J₀ + (b * T + j) + T) = st (J₀ + (b * T + j)) := hper (b * T + j)
      rw [show J₀ + (b + 1) * T + j = J₀ + (b * T + j) + T by ring, hper',
        show J₀ + (b * T + j) = J₀ + b * T + j by omega, ih]
  have htl_per : ∀ b j, tlAt (J₀ + b * T + j) = tlAt (J₀ + j) := by
    intro b j
    dsimp only [tlAt]
    rw [hst_per_mul b j]
    have hj := hinv (J₀ + j)
    have hmod : (k₁ + (J₀ + b * T + j)) % K = (k₁ + (J₀ + j)) % K := by
      obtain ⟨m, hm⟩ := hKT
      rw [show k₁ + (J₀ + b * T + j) = (k₁ + (J₀ + j)) + K * (b * m) by rw [hm]; ring,
        Nat.add_mul_mod_self_left]
    have h2 := nextDigitData_mod_K K (st (J₀ + j)).A (st (J₀ + j)).D (st (J₀ + j)).B
      (k₁ + (J₀ + b * T + j)) (k₁ + (J₀ + j)) hj.2.2.1 hmod
    exact congrArg Prod.fst h2
  have hlen_per : ∀ b j, lenAt (J₀ + b * T + j) = lenAt (J₀ + j) := by
    intro b j; dsimp only [lenAt]; rw [htl_per b j]
  have hD_dvd_T_all : ∀ s, (st (J₀ + s)).D ∣ T := by
    intro s
    have hs := hinv (J₀ + s)
    exact dvd_trans ⟨(st (J₀ + s)).A, by rw [mul_comm]; exact hs.2.2.1.symm⟩ hKT
  let stepVal : ℕ → ℕ := fun s => 4 * (st (J₀ + s)).A * T / (st (J₀ + s)).D
  have hstepVal_pos : ∀ s, 0 < stepVal s := by
    intro s
    have hs := hinv (J₀ + s)
    have hD_dvd : (st (J₀ + s)).D ∣ 4 * (st (J₀ + s)).A * T :=
      dvd_mul_of_dvd_right (hD_dvd_T_all s) _
    dsimp only [stepVal]
    exact Nat.div_pos (Nat.le_of_dvd (by have := hs.1; positivity) hD_dvd) hs.2.1
  have hq_per : ∀ b s, qAt (J₀ + b * T + s) = qAt (J₀ + s) + (b : ℤ) * (stepVal s : ℤ) := by
    intro b s
    dsimp only [qAt, stepVal]
    rw [hst_per_mul b s]
    have hs := hinv (J₀ + s)
    rw [show k₁ + (J₀ + b * T + s) = (k₁ + (J₀ + s)) + b * T by omega]
    exact nextDigitData_q_shift K (st (J₀ + s)).A (st (J₀ + s)).D (st (J₀ + s)).B
      (k₁ + (J₀ + s)) b T hs.2.1 (dvd_mul_of_dvd_right (hD_dvd_T_all s) _)
  let L : ℕ → ℕ := fun s => lenAt (J₀ + s)
  have hL_pos : ∀ s, 0 < L s := fun s => by dsimp [L, lenAt]; omega
  let p₀ : ℕ := blockSum L T
  have hp₀_pos : 0 < p₀ := by
    dsimp [p₀]; simpa [blockSum] using blockSum_strictMono L hL_pos hTpos
  have hblockSum_cycle : ∀ b s,
      blockSum lenAt (J₀ + b * T + s) = blockSum lenAt J₀ + b * p₀ + blockSum L s := by
    intro b
    induction b with
    | zero =>
      intro s
      simp only [Nat.zero_mul, Nat.add_zero]
      induction s with
      | zero => simp [blockSum]
      | succ s ih => rw [← Nat.add_assoc, blockSum, blockSum, ih]; dsimp [L]; omega
    | succ b ih =>
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero, blockSum]
        rw [show J₀ + (b + 1) * T = J₀ + b * T + T by ring, ih T]
        dsimp [p₀]; ring
      | succ s ihs =>
        rw [← Nat.add_assoc, blockSum, ihs, hlen_per (b + 1) s, blockSum]
        dsimp [L]; omega
  classical
  let sOf : Fin p₀ → ℕ := fun i => (exists_unique_block L hL_pos T i.val i.isLt).choose
  have hsOf_spec : ∀ i : Fin p₀,
      sOf i < T ∧ blockSum L (sOf i) ≤ i.val ∧ i.val < blockSum L (sOf i + 1) :=
    fun i => (exists_unique_block L hL_pos T i.val i.isLt).choose_spec
  have hsOf_eq : ∀ (i : Fin p₀) (s : ℕ),
      blockSum L s ≤ i.val → i.val < blockSum L (s + 1) → sOf i = s :=
    fun i s h1 h2 => block_index_unique L hL_pos (hsOf_spec i).2.1 (hsOf_spec i).2.2 h1 h2
  let base₀ : Fin p₀ → ℤ := fun i =>
    let s := sOf i
    let r := i.val - blockSum L s
    if r = 0 then qAt (J₀ + s) else (tlAt (J₀ + s)).getD (r - 1) 0
  let step₀ : Fin p₀ → ℕ := fun i =>
    let s := sOf i
    if i.val = blockSum L s then stepVal s else 0
  have hex₀_eq : ∀ (b : ℕ) (i : Fin p₀),
      (IntFractPair.stream x (pref0_len + blockSum lenAt J₀ + b * p₀ + i.val)).map (fun pair => pair.b) =
        some (base₀ i + (b : ℤ) * (step₀ i : ℤ)) := by
    intro b i
    set s := sOf i with hs_def
    obtain ⟨hsT, hlo, hhi⟩ := hsOf_spec i
    rw [← hs_def] at hsT hlo hhi
    set r := i.val - blockSum L s with hr_def
    have hhi' : i.val < blockSum L s + L s := by simpa [blockSum] using hhi
    have hr_lt_L : r < L s := by omega
    have hlen_cons : (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)).length = L s := by
      simp only [List.length_cons, L, lenAt]; rw [htl_per b s]; omega
    have hr_lt : r < (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)).length := by
      rw [hlen_cons]; exact hr_lt_L
    have hidx : pref0_len + blockSum lenAt J₀ + b * p₀ + i.val =
        pref0_len + (blockSum lenAt (J₀ + b * T + s) + r) := by
      rw [hblockSum_cycle b s]; omega
    rw [hidx, hstream_y0, hstream_yj]
    obtain ⟨_, hpos, _, hy_next, _, hact⟩ := hstep_all (J₀ + b * T + s)
    rw [hact, stream_listProd_digit (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)) hpos hy_next r hr_lt]
    congr 1
    by_cases hr0 : r = 0
    · have hi_eq : i.val = blockSum L s := by omega
      have hbase_i : base₀ i = qAt (J₀ + s) := by
        dsimp only [base₀]; rw [← hs_def, ← hr_def]; simp [hr0]
      have hstep_i : step₀ i = stepVal s := by
        dsimp only [step₀]; rw [← hs_def]; simp [hi_eq]
      rw [hbase_i, hstep_i]
      simp only [hr0, List.getElem_cons_zero]
      exact hq_per b s
    · have hi_ne : i.val ≠ blockSum L s := by omega
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hr'_lt : r' < (tlAt (J₀ + s)).length := by dsimp only [L, lenAt] at hr_lt_L; omega
      have hbase_i : base₀ i = (tlAt (J₀ + s)).getD r' 0 := by
        dsimp only [base₀]; rw [← hs_def, ← hr_def]; simp [hr']
      have hstep_i : step₀ i = 0 := by
        dsimp only [step₀]; rw [← hs_def]; simp [hi_ne]
      rw [hbase_i, hstep_i]
      simp only [hr', List.getElem_cons_succ, Int.ofNat_zero, mul_zero, add_zero]
      have hget : (tlAt (J₀ + b * T + s))[r']'(by rw [htl_per b s]; exact hr'_lt) =
          (tlAt (J₀ + s))[r']'hr'_lt := by congr 1; exact htl_per b s
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'_lt]; rfl
  have hex₀ : Expands x p₀ base₀ step₀ := ⟨hp₀_pos, pref0_len + blockSum lenAt J₀, hex₀_eq⟩
  -- Part A: Prove IsGreatest {z | ∃ i, step₀ i = 0 ∧ z = base₀ i} (2*u*v - 1)
  have hK_ge2 : 2 ≤ K := by rw [hK_val]; nlinarith
  have hgreatest₀ : IsGreatest {z : ℤ | ∃ i, step₀ i = 0 ∧ z = base₀ i} (2 * (u : ℤ) * (v : ℤ) - 1) := by
    have htarget_eq : 2 * (u : ℤ) * (v : ℤ) - 1 = (K : ℤ) - 1 := by
      rw [hK_val]; push_cast; ring
    rw [htarget_eq]
    constructor
    · -- Attainment: find k >= k₁ + J₀ where columns of lamMat M₀ (k + 1) agree mod K!
      obtain ⟨k, hk_ge, hcol1, hcol2⟩ := exists_col_congr_step u v hu hv hcop (k₁ + J₀)
      set j := k - k₁
      have hkj : k₁ + j = k := by omega
      have hj_ge : J₀ ≤ j := by omega
      obtain ⟨Uj, hUj_det, hUjeq⟩ := hmat_factor j
      have hMk1 : lamMat M₀ (k + 1) =
          Uj.mul ⟨((st j).A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (st j).B, ((st j).A : ℤ),
                  ((st j).D : ℤ), 0⟩ := by
        rw [← hkj, lamMat, hUjeq, Mat2.mul_assoc, hkj]
        congr 1; apply Mat2.ext <;> simp [Mat2.mul, Mat2.S]
      -- Columns of lamMat M₀ (k + 1) agree mod K => gcd(w'_1, w'_2) = 1 => (st j).A = 1!
      have hAj1 : (st j).A = 1 := by
        obtain ⟨x1, hx1⟩ := Int.modEq_iff_dvd.mp hcol1
        obtain ⟨x2, hx2⟩ := Int.modEq_iff_dvd.mp hcol2
        set M1 := lamMat M₀ (k + 1)
        have hM1_det : M1.det.natAbs = K := lamMat_det_abs M₀ (k + 1)
        have hK_eq_mul : M1.b * (-(M1.c - M1.d)) + M1.d * (M1.a - M1.b) = M1.det := by
          unfold Mat2.det; ring
        have hcop_bd : Int.gcd M1.b M1.d = 1 := by
          apply Nat.eq_one_of_dvd_one
          have hgb : (Int.gcd M1.b M1.d : ℤ) ∣ M1.b := Int.gcd_dvd_left M1.b M1.d
          have hgd : (Int.gcd M1.b M1.d : ℤ) ∣ M1.d := Int.gcd_dvd_right M1.b M1.d
          have h1 : (K : ℤ) * (M1.b * x2 - M1.d * x1) = M1.det := by
            have hba : M1.a - M1.b = -((2 * u * v : ℕ) : ℤ) * x1 := by linarith
            have hdc : M1.c - M1.d = -((2 * u * v : ℕ) : ℤ) * x2 := by linarith
            rw [← hK_val] at hba hdc
            linear_combination hK_eq_mul - M1.d * hba + M1.b * hdc
          have hunit : (M1.b * x2 - M1.d * x1).natAbs = 1 := by
            have h2 := congrArg Int.natAbs h1
            rw [Int.natAbs_mul, Int.natAbs_natCast, hM1_det] at h2
            exact Nat.eq_of_mul_eq_mul_left hK_pos (by omega)
          have hdvd_u : (Int.gcd M1.b M1.d : ℤ) ∣ M1.b * x2 - M1.d * x1 :=
            dvd_sub (dvd_mul_of_dvd_left hgb x2) (dvd_mul_of_dvd_left hgd x1)
          have := Int.natAbs_dvd_natAbs.mpr hdvd_u
          rwa [Int.natAbs_natCast, hunit] at this
        have hM1b : M1.b = Uj.a * ((st j).A : ℤ) := by
          rw [hMk1]; simp [Mat2.mul]
        have hM1d : M1.d = Uj.c * ((st j).A : ℤ) := by
          rw [hMk1]; simp [Mat2.mul]
        have hA_dvd_g : (st j).A ∣ Int.gcd M1.b M1.d := by
          rw [Int.gcd_def]
          apply Nat.dvd_gcd
          · rw [hM1b, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
          · rw [hM1d, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
        rw [hcop_bd] at hA_dvd_g
        exact Nat.eq_one_of_dvd_one hA_dvd_g
      have hDjK : (st j).D = K := by
        have := (hinv j).2.2.1; rw [hAj1, one_mul] at this; exact this
      -- Left-multiply by Uj.adj to get column congruence of ⟨c_k + B_j, 1, K, 0⟩ mod K!
      have hrem1 : ((st j).A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (st j).B ≡ 1 [ZMOD (K : ℤ)] := by
        have hdet_u : Uj.det = 1 ∨ Uj.det = -1 := by omega
        set Nmat : Mat2 := ⟨((st j).A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (st j).B, ((st j).A : ℤ),
                            ((st j).D : ℤ), 0⟩
        have hprod : Uj.adj.mul (lamMat M₀ (k + 1)) = Nmat.smul Uj.det := by
          rw [hMk1, ← Mat2.mul_assoc, Mat2.adj_mul, Mat2.smul_mul, Mat2.I_mul]
        have htop : (Uj.adj.mul (lamMat M₀ (k + 1))).a ≡ (Uj.adj.mul (lamMat M₀ (k + 1))).b [ZMOD (K : ℤ)] := by
          simp only [Mat2.mul]
          rw [← hK_val] at hcol1 hcol2
          exact ((Int.ModEq.refl Uj.adj.a).mul hcol1).add ((Int.ModEq.refl Uj.adj.b).mul hcol2)
        rw [hprod] at htop
        simp only [Nmat, Mat2.smul, hAj1, Nat.cast_one] at htop
        rcases hdet_u with h | h
        · simpa [h, hAj1] using htop
        · rw [h, neg_one_mul, neg_one_mul] at htop
          simpa [hAj1] using htop.neg
      -- Therefore tlAt j = evenTail K 1 = [K - 1, 1]!
      have htl_eq : tlAt j = [(K : ℤ) - 1, 1] := by
        dsimp only [tlAt, nextDigitData]
        rw [hkj, hDjK]
        have hmodK : (((st j).A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (st j).B) % (K : ℤ) = 1 := by
          have h1 : (((st j).A : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (st j).B) % (K : ℤ) = (1 : ℤ) % (K : ℤ) := hrem1
          rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmodK]
        simp only [Int.toNat_one, Nat.gcd_one_right, Nat.div_one]
        exact evenTail_one K hK_ge2
      -- Map j >= J₀ into the cycle s = (j - J₀) % T!
      set s := (j - J₀) % T
      set b := (j - J₀) / T
      have hj_split : j = J₀ + b * T + s := by
        have hdm := Nat.div_add_mod (j - J₀) T
        rw [Nat.mul_comm] at hdm
        dsimp only [s, b]; omega
      have hs_lt : s < T := Nat.mod_lt _ hTpos
      have htl_s : tlAt (J₀ + s) = [(K : ℤ) - 1, 1] := by
        rw [← htl_per b s, ← hj_split, htl_eq]
      have hLs : L s = 3 := by dsimp [L, lenAt]; rw [htl_s]; rfl
      have hidx_lt : blockSum L s + 1 < p₀ := by
        have h1 : blockSum L (s + 1) ≤ blockSum L T := blockSum_mono L (by omega)
        rw [blockSum] at h1; dsimp [p₀]; omega
      let i : Fin p₀ := ⟨blockSum L s + 1, hidx_lt⟩
      have hi_s : sOf i = s := hsOf_eq i s (by dsimp [i]; omega) (by dsimp [i]; rw [blockSum]; omega)
      refine ⟨i, ?_, ?_⟩
      · dsimp only [step₀]; rw [hi_s]; simp [i]
      · dsimp only [base₀]; rw [hi_s]
        simp only [i, show blockSum L s + 1 - blockSum L s = 1 by omega,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, htl_s, List.getD_cons_zero]
    · -- Upper bound: every constant entry in base₀ is in tlAt (J₀ + s), hence <= K - 1!
      rintro z ⟨i, hsi, rfl⟩
      set s := sOf i with hs_def
      have hi_ne : i.val ≠ blockSum L s := by
        intro heq
        have h1 : step₀ i = stepVal s := by dsimp only [step₀]; rw [← hs_def]; simp [heq]
        have := hstepVal_pos s
        omega
      obtain ⟨_, hlo, hhi⟩ := hsOf_spec i
      rw [← hs_def] at hlo hhi
      have hhi' : i.val < blockSum L s + L s := by simpa [blockSum] using hhi
      set r := i.val - blockSum L s with hr_def
      have hr_ne : r ≠ 0 := by omega
      have hL_eq : L s = 1 + (tlAt (J₀ + s)).length := rfl
      have hr1_lt : r - 1 < (tlAt (J₀ + s)).length := by omega
      have hbase_i : base₀ i = (tlAt (J₀ + s)).getD (r - 1) 0 := by
        dsimp only [base₀]; rw [← hs_def, ← hr_def]; simp [hr_ne]
      rw [hbase_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1_lt]
      simp only [Option.getD_some]
      exact (hstep_all (J₀ + s)).2.2.1 _ (List.getElem_mem hr1_lt)
  -- Pick minimal period p via Nat.find!
  have hex_per : ∃ q, HasPeriod x q := ⟨p₀, base₀, step₀, hex₀⟩
  let p := Nat.find hex_per
  have hp_has : HasPeriod x p := Nat.find_spec hex_per
  have hp_min : ∀ q, HasPeriod x q → p ≤ q := fun q hq => Nat.find_min' hex_per hq
  obtain ⟨base, step, hex⟩ := hp_has
  refine ⟨p, base, step, hex, hp_min, ?_, ?_⟩
  · -- Part B: Even p ↔ Odd (u + v)
    constructor
    · -- Contrapositive: if ¬ Odd (u + v), i.e., u and v both odd, show ¬ Even p!
      intro hp_even
      by_contra hnot_odd
      have hu_odd : u % 2 = 1 := by
        rcases Nat.even_or_odd u with ⟨u', hu'⟩ | ⟨u', hu'⟩
        · rcases Nat.even_or_odd v with ⟨v', hv'⟩ | ⟨v', hv'⟩
          · have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd ⟨u', by omega⟩ ⟨v', by omega⟩
            rw [hcop.gcd_eq_one] at h2; omega
          · exact absurd ⟨u' + v', by omega⟩ hnot_odd
        · omega
      have hv_odd : v % 2 = 1 := by
        rcases Nat.even_or_odd v with ⟨v', hv'⟩ | ⟨v', hv'⟩
        · exact absurd ⟨u / 2 + v', by omega⟩ hnot_odd
        · omega
      let m := u * v
      have hm_odd : m % 2 = 1 := by dsimp [m]; rw [Nat.mul_mod, hu_odd, hv_odd]
      have hm_pos : 0 < m := Nat.mul_pos hu hv
      have hK_2m : K = 2 * m := by rw [hK_val]; dsimp [m]; ring
      -- For every k, lamMat M₀ (k + m) ≡ E * lamMat M₀ k (mod K)
      have hM_shift : ∀ k, Mat2.ModEq K (lamMat M₀ (k + m)) (Mat2.E.mul (lamMat M₀ k)) := by
        intro k
        rw [lamMat_eq_mul_stepProd, lamMat_eq_mul_stepProd, show k + m = m + k by omega,
          lamStepProd_add, Nat.zero_add, ← Mat2.mul_assoc]
        obtain ⟨dm, hdm⟩ : ∃ dm, m = 2 * dm + 1 := ⟨m / 2, by omega⟩
        have hpal : Mat2.ModEq K (lamStepProd 0 m) Mat2.J := by
          rw [hK_2m, hdm]; exact palindrome_block_mod dm
        have hsh : Mat2.ModEq K (lamStepProd m k) (lamStepProd 0 k) := by
          rw [hK_2m]; simpa [Nat.zero_add] using lamStepProd_shift_mod m 0 k
        have hM0J : M₀.mul Mat2.J = Mat2.E.mul M₀ := by
          apply Mat2.ext <;> simp [M₀, Mat2.J, Mat2.E, Mat2.mul]
        have h1 : Mat2.ModEq K ((M₀.mul (lamStepProd 0 m)).mul (lamStepProd m k))
            ((M₀.mul Mat2.J).mul (lamStepProd 0 k)) :=
          ((Mat2.ModEq.refl K M₀).mul hpal).mul hsh
        rw [hM0J, Mat2.mul_assoc Mat2.E] at h1
        exact h1
      -- By Hermite uniqueness, (st (j + m)).A = (st j).A, D, B for EVERY j!
      have hst_m : ∀ j, (st (j + m)).A = (st j).A ∧ (st (j + m)).D = (st j).D ∧
          (st (j + m)).B = (st j).B := by
        intro j
        obtain ⟨U1, hU1d, hU1e⟩ := hmat_factor j
        obtain ⟨U2, hU2d, hU2e⟩ := hmat_factor (j + m)
        have h1 := hM_shift (k₁ + j)
        rw [show k₁ + j + m = k₁ + (j + m) by omega, hU2e, hU1e] at h1
        -- Multiply on the left by (U2.adj).smul U2.det (which is U2⁻¹)!
        have hU2_unit : U2.det = 1 ∨ U2.det = -1 := by omega
        have hU2inv : ((U2.adj.smul U2.det).mul U2) = Mat2.I := by
          rw [Mat2.smul_mul, Mat2.adj_mul, Mat2.smul_smul]
          have hsq : U2.det * U2.det = 1 := by rcases hU2_unit with h | h <;> simp [h]
          rw [hsq, Mat2.one_smul]
        let W := ((U2.adj.smul U2.det).mul Mat2.E).mul U1
        have hWdet : W.det.natAbs = 1 := by
          dsimp [W]
          rw [Mat2.det_mul, Mat2.det_mul, Mat2.det_smul, Mat2.det_adj, Mat2.det_E,
            Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hU1d]
          have : U2.det.natAbs = 1 := hU2d
          rcases hU2_unit with h | h <;> simp [h]
        have h2 := (Mat2.ModEq.refl K (U2.adj.smul U2.det)).mul h1
        rw [← Mat2.mul_assoc, hU2inv, Mat2.I_mul, ← Mat2.mul_assoc, ← Mat2.mul_assoc] at h2
        have hinv1 := hinv j
        have hinv2 := hinv (j + m)
        have ⟨ha, hd, hb⟩ := hermite_unique_mod hK_pos hinv1.1 hinv1.2.1 hinv1.2.2.1
          hinv1.2.2.2.1 hinv1.2.2.2.2.1 hinv2.1 hinv2.2.1 hinv2.2.2.1
          hinv2.2.2.2.1 hinv2.2.2.2.2.1 hWdet h2
        exact ⟨ha.symm, hd.symm, hb.symm⟩
      have hst_bm : ∀ b j, (st (b * m + j)).A = (st j).A ∧ (st (b * m + j)).D = (st j).D ∧
          (st (b * m + j)).B = (st j).B := by
        intro b
        induction b with
        | zero => intro j; simp
        | succ b ih =>
          intro j
          rw [show (b + 1) * m + j = (b * m + j) + m by ring]
          obtain ⟨ha1, hd1, hb1⟩ := hst_m (b * m + j)
          obtain ⟨ha2, hd2, hb2⟩ := ih j
          exact ⟨ha1.trans ha2, hd1.trans hd2, hb1.trans hb2⟩
      have htl_bm : ∀ b j, tlAt (b * m + j) = tlAt j := by
        intro b j
        obtain ⟨ha, hd, hb⟩ := hst_bm b j
        dsimp only [tlAt]
        rw [ha, hd, hb]
        have hj := hinv j
        have hmod4 : ((4 * (k₁ + (b * m + j)) + 2 : ℕ) : ℤ) ≡
            ((4 * (k₁ + j) + 2 : ℕ) : ℤ) [ZMOD ((st j).D : ℤ)] := by
          have hDK : ((st j).D : ℤ) ∣ (K : ℤ) :=
            ⟨((st j).A : ℤ), by exact_mod_cast (mul_comm (st j).A (st j).D ▸ hj.2.2.1.symm)⟩
          rw [Int.modEq_iff_dvd]
          refine dvd_trans hDK ⟨-(2 * (b : ℤ)), ?_⟩
          rw [hK_2m]; push_cast; ring
        have h2 := nextDigitData_mod_eq K (st j).A (st j).D (st j).B
          (k₁ + (b * m + j)) (k₁ + j) hj.2.2.1 (by simpa using hmod4)
        exact congrArg Prod.fst h2
      have hlen_bm : ∀ b j, lenAt (b * m + j) = lenAt j := by
        intro b j; dsimp only [lenAt]; rw [htl_bm b j]
      have hq_bm : ∀ b s, qAt (b * m + s) = qAt s + (b : ℤ) * ((2 * (st s).A * (st s).A : ℕ) : ℤ) := by
        intro b s
        obtain ⟨ha, hd, hb⟩ := hst_bm b s
        dsimp only [qAt]; rw [ha, hd, hb]
        have hs := hinv s
        have hD_dvd : (st s).D ∣ 4 * (st s).A * m := by
          refine ⟨2 * (st s).A * (st s).A, ?_⟩
          have h1 : (st s).A * (st s).D = 2 * m := hs.2.2.1.trans hK_2m
          linarith [congrArg (fun z => 2 * (st s).A * z) h1]
        have hdiv_eq : 4 * (st s).A * m / (st s).D = 2 * (st s).A * (st s).A := by
          apply Nat.div_eq_of_eq_mul_left hs.2.1
          have h1 : (st s).A * (st s).D = 2 * m := hs.2.2.1.trans hK_2m
          linarith [congrArg (fun z => 2 * (st s).A * z) h1]
        rw [show k₁ + (b * m + s) = (k₁ + s) + b * m by omega]
        have := nextDigitData_q_shift K (st s).A (st s).D (st s).B (k₁ + s) b m hs.2.1 hD_dvd
        rwa [hdiv_eq] at this
      -- Build an ODD period p_odd = blockSum lenAt m!
      have hlen_pos_all : ∀ s, 0 < lenAt s := fun s => by dsimp [lenAt]; omega
      have hlen_odd_all : ∀ s, lenAt s % 2 = 1 := fun s => by
        dsimp [lenAt]; have := (hstep_all s).1; omega
      let p_odd := blockSum lenAt m
      have hp_odd_pos : 0 < p_odd := by
        dsimp [p_odd]; simpa [blockSum] using blockSum_strictMono lenAt hlen_pos_all hm_pos
      have hp_odd_parity : p_odd % 2 = 1 := by
        have hpar : ∀ r, blockSum lenAt r % 2 = r % 2 := by
          intro r
          induction r with
          | zero => simp [blockSum]
          | succ r ih => rw [blockSum]; have := hlen_odd_all r; omega
        dsimp [p_odd]; rw [hpar m, hm_odd]
      have hblock_bm : ∀ b s, blockSum lenAt (b * m + s) = b * p_odd + blockSum lenAt s := by
        intro b
        induction b with
        | zero => intro s; simp
        | succ b ih =>
          intro s
          induction s with
          | zero =>
            simp only [Nat.add_zero, blockSum]
            rw [show (b + 1) * m = b * m + m by ring, ih m]
            dsimp [p_odd]; ring
          | succ s ihs =>
            rw [← Nat.add_assoc, blockSum, ihs, hlen_bm (b + 1) s, blockSum]; omega
      let sM : Fin p_odd → ℕ := fun i => (exists_unique_block lenAt hlen_pos_all m i.val i.isLt).choose
      have hsM_spec : ∀ i : Fin p_odd,
          sM i < m ∧ blockSum lenAt (sM i) ≤ i.val ∧ i.val < blockSum lenAt (sM i + 1) :=
        fun i => (exists_unique_block lenAt hlen_pos_all m i.val i.isLt).choose_spec
      let baseM : Fin p_odd → ℤ := fun i =>
        let s := sM i
        let r := i.val - blockSum lenAt s
        if r = 0 then qAt s else (tlAt s).getD (r - 1) 0
      let stepM : Fin p_odd → ℕ := fun i =>
        let s := sM i
        if i.val = blockSum lenAt s then 2 * (st s).A * (st s).A else 0
      have hHas_odd : HasPeriod x p_odd := by
        refine ⟨baseM, stepM, hp_odd_pos, pref0_len, ?_⟩
        intro b i
        set s := sM i with hs_def
        obtain ⟨hs_lt, hlo, hhi⟩ := hsM_spec i
        rw [← hs_def] at hs_lt hlo hhi
        set r := i.val - blockSum lenAt s with hr_def
        have hhi' : i.val < blockSum lenAt s + lenAt s := by simpa [blockSum] using hhi
        have hr_lt_L : r < lenAt s := by omega
        have hlen_cons : (qAt (b * m + s) :: tlAt (b * m + s)).length = lenAt s := by
          simp only [List.length_cons, lenAt]; rw [htl_bm b s]; omega
        have hr_lt : r < (qAt (b * m + s) :: tlAt (b * m + s)).length := by
          rw [hlen_cons]; exact hr_lt_L
        have hidx : pref0_len + b * p_odd + i.val = pref0_len + (blockSum lenAt (b * m + s) + r) := by
          rw [hblock_bm b s]; omega
        rw [hidx, hstream_y0, hstream_yj]
        obtain ⟨_, hpos, _, hy_next, _, hact⟩ := hstep_all (b * m + s)
        rw [hact, stream_listProd_digit (qAt (b * m + s) :: tlAt (b * m + s)) hpos hy_next r hr_lt]
        congr 1
        by_cases hr0 : r = 0
        · have hi_eq : i.val = blockSum lenAt s := by omega
          have hbase_i : baseM i = qAt s := by dsimp only [baseM]; rw [← hs_def, ← hr_def]; simp [hr0]
          have hstep_i : stepM i = 2 * (st s).A * (st s).A := by
            dsimp only [stepM]; rw [← hs_def]; simp [hi_eq]
          rw [hbase_i, hstep_i]
          simp only [hr0, List.getElem_cons_zero]
          exact hq_bm b s
        · have hi_ne : i.val ≠ blockSum lenAt s := by omega
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          have hr'_lt : r' < (tlAt s).length := by dsimp only [lenAt] at hr_lt_L; omega
          have hbase_i : baseM i = (tlAt s).getD r' 0 := by
            dsimp only [baseM]; rw [← hs_def, ← hr_def]; simp [hr']
          have hstep_i : stepM i = 0 := by dsimp only [stepM]; rw [← hs_def]; simp [hi_ne]
          rw [hbase_i, hstep_i]
          simp only [hr', List.getElem_cons_succ, Int.ofNat_zero, mul_zero, add_zero]
          have hget : (tlAt (b * m + s))[r']'(by rw [htl_bm b s]; exact hr'_lt) =
              (tlAt s)[r']'hr'_lt := by congr 1; exact htl_bm b s
          rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'_lt]; rfl
      -- p divides p_odd, contradicting Even p and p_odd % 2 = 1!
      have hp_dvd : p ∣ p_odd := minimal_period_dvd ⟨base, step, hex⟩ hp_min p_odd hHas_odd
      obtain ⟨r, hr⟩ := hp_even
      obtain ⟨q', hq'⟩ := hp_dvd
      have h2_odd : 2 ∣ p_odd := ⟨r * q', by rw [hq', hr]; ring⟩
      omega
    · -- Direction Odd (u + v) → Even p!
      intro huv_odd
      have hdig_of_pos : ∀ j,
          ((IntFractPair.stream x (pref0_len + blockSum lenAt j)).map (fun pair => pair.b)).getD 0 = qAt j := by
        intro j
        rw [show pref0_len + blockSum lenAt j = pref0_len + (blockSum lenAt j + 0) by omega,
          hstream_y0, hstream_yj]
        obtain ⟨_, hpos, _, hy_next, _, hact⟩ := hstep_all j
        rw [hact, stream_listProd_digit (qAt j :: tlAt j) hpos hy_next 0 (by simp)]
        rfl
      have hdig_of_tail : ∀ j r (hr : r < (tlAt j).length),
          ((IntFractPair.stream x (pref0_len + blockSum lenAt j + 1 + r)).map (fun pair => pair.b)).getD 0 =
            (tlAt j)[r]'hr := by
        intro j r hr
        rw [show pref0_len + blockSum lenAt j + 1 + r = pref0_len + (blockSum lenAt j + (r + 1)) by omega,
          hstream_y0, hstream_yj]
        obtain ⟨_, hpos, _, hy_next, _, hact⟩ := hstep_all j
        rw [hact, stream_listProd_digit (qAt j :: tlAt j) hpos hy_next (r + 1) (by simp; omega)]
        rfl
      have hstep₀_pos_iff : ∀ t, pref0_len + blockSum lenAt J₀ ≤ t →
          (0 < step₀ ⟨(t - (pref0_len + blockSum lenAt J₀)) % p₀, Nat.mod_lt _ hp₀_pos⟩ ↔
            ∃ j, J₀ ≤ j ∧ pref0_len + blockSum lenAt j = t) := by
        intro t ht
        set posJ0 := pref0_len + blockSum lenAt J₀
        set b' := (t - posJ0) / p₀
        set i' : Fin p₀ := ⟨(t - posJ0) % p₀, Nat.mod_lt _ hp₀_pos⟩
        have ht_eq : t = posJ0 + b' * p₀ + i'.val := by
          have hdm := Nat.div_add_mod (t - posJ0) p₀
          rw [Nat.mul_comm] at hdm; dsimp only [b', i']; omega
        constructor
        · intro hs0
          have hi_eq : i'.val = blockSum L (sOf i') := by
            dsimp only [step₀] at hs0
            split_ifs at hs0 with h
            · exact h
            · omega
          refine ⟨J₀ + b' * T + sOf i', by omega, ?_⟩
          rw [hblockSum_cycle b' (sOf i'), ← hi_eq]
          dsimp only [posJ0] at ht_eq; omega
        · rintro ⟨j, hj, hjt⟩
          set s := (j - J₀) % T
          set b'' := (j - J₀) / T
          have hj_split : j = J₀ + b'' * T + s := by
            have hdm := Nat.div_add_mod (j - J₀) T
            rw [Nat.mul_comm] at hdm; dsimp only [s, b'']; omega
          have hs_lt : s < T := Nat.mod_lt _ hTpos
          have hpos_j : pref0_len + blockSum lenAt j = posJ0 + b'' * p₀ + blockSum L s := by
            rw [hj_split, hblockSum_cycle b'' s]; dsimp only [posJ0]; omega
          have hbs_lt : blockSum L s < p₀ := blockSum_strictMono L hL_pos hs_lt
          have hi'_val : i'.val = blockSum L s := by
            dsimp only [i']; rw [← hjt, hpos_j]
            rw [show posJ0 + b'' * p₀ + blockSum L s - posJ0 = blockSum L s + b'' * p₀ by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbs_lt]
          have hsOf_i' : sOf i' = s := hsOf_eq i' s (by omega) (by rw [hi'_val, blockSum]; have := hL_pos s; omega)
          dsimp only [step₀]
          rw [hsOf_i', if_pos hi'_val]
          exact hstepVal_pos s
      exact odd_sum_implies_even_period huv_odd hK_pos hp₀_pos hinv hmat_factor
        (fun j => (hstep_all j).1) hdig_of_pos hdig_of_tail hex₀_eq hstep₀_pos_iff hex
  · -- Part C: IsGreatest {z | ∃ i, step i = 0 ∧ z = base i} (2*u*v - 1)
    rw [constSet_eq hex hex₀]
    exact hgreatest₀

end OMA.P_mo_118128_R1_H4

/-- Proof of `mo-118128.R1.H4` (`RationalMultiples`). -/
theorem OMA.solution : OMA.R_mo_118128_R1.H4 :=
  OMA.P_mo_118128_R1_H4.rational_multiples_proof
