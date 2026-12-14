import OMAStatements.S_arxiv_2109_14488

/-!
# No digraph of excess one

Original problem: James Tuite, The structure of digraphs with excess one,
https://arxiv.org/abs/2109.14488.

This is a formal proof of a known theorem, not a priority claim. See
Slobodan Filipovski, Arnau Messegué, Josep M. Miret and James Tuite,
There are no excess one digraphs, Theorem 3.4,
https://arxiv.org/abs/2512.02827. For the polynomial factor theorem and the
factor-flipping idea see Jaskaran Kaur and Hitesh Kumar, A proof of the
cyclotomic conjecture and the non-existence of almost Moore digraphs,
Lemma 2.2 and Theorem 2.4, https://arxiv.org/abs/2608.08997.

We derive regularity from the walk bounds and work with two rational matrices
X = A - d J/N and Y = P - 2 J/N. Then Y is a polynomial in X, of finite
order. We group the roots of the rational characteristic polynomial by their
phase (eigenvalue for Y). A self-contained factor argument and Newton sums
give all the information about each group needed to compare traces.
-/

/-! ## The walk budget and existence of an omitted vertex -/

section
open scoped BigOperators
namespace Tuite
namespace Graph

variable {N : ℕ}

def row (A : Matrix (Fin N) (Fin N) ℕ) (u : Fin N) : ℕ := ∑ v, A u v

def S (A : Matrix (Fin N) (Fin N) ℕ) (k : ℕ) (u v : Fin N) : ℕ :=
  ∑ l ∈ Finset.range (k + 1), (A ^ l) u v

theorem row_mul (A B : Matrix (Fin N) (Fin N) ℕ) (u : Fin N) :
    row (A * B) u = ∑ v, A u v * row B v := by
  simp only [row, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem row_pow_lower (A : Matrix (Fin N) (Fin N) ℕ) (d : ℕ)
    (hrow : ∀ u, d ≤ row A u) (j : ℕ) (u : Fin N) : d ^ j ≤ row (A ^ j) u := by
  induction j generalizing u with
  | zero =>
    classical
    simp [row, Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ' A j, row_mul, pow_succ]
    calc
      d ^ j * d ≤ row A u * d ^ j := by
        rw [Nat.mul_comm (d^j) d]; exact Nat.mul_le_mul_right _ (hrow u)
      _ = ∑ v, A u v * d ^ j := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (ih v)

theorem row_total (A : Matrix (Fin N) (Fin N) ℕ) (k : ℕ) (u : Fin N) :
    (∑ v, S A k u v) = ∑ j ∈ Finset.range (k+1), row (A ^ j) u := by
  simp only [S, row]
  exact Finset.sum_comm

theorem regular_out (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hN : N = (∑ j ∈ Finset.range (k+1), d^j) + 1)
    (A : Matrix (Fin N) (Fin N) ℕ) (hrow : ∀u, d ≤ row A u)
    (hgeo : ∀u v, S A k u v ≤ 1) (u : Fin N) : row A u = d := by
  have hsum : (∑ v, S A k u v) ≤ N := by
    simpa using (Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin N))) =>
      hgeo u v)
  rw [row_total] at hsum
  by_contra hn
  have hu : d + 1 ≤ row A u := by have := hrow u; omega
  have h2 : d ^ 2 + d ≤ row (A ^ 2) u := by
    change d ^ 2 + d ≤ row (A ^ (1+1)) u
    rw [pow_succ' A 1, row_mul]
    simp only [pow_one]
    calc
      d ^ 2 + d = (d+1)*d := by ring
      _ ≤ row A u * d := Nat.mul_le_mul_right _ hu
      _ = ∑ v, A u v * d := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hrow v)
  have hmem : 2 ∈ Finset.range (k+1) := by simp; omega
  have hb (j : ℕ) : d ^ j + (if j = 2 then d else 0) ≤ row (A ^ j) u := by
    split_ifs with he
    · subst j; exact h2
    · simpa using row_pow_lower A d hrow j u
  have hf := Finset.sum_le_sum (s := Finset.range (k+1)) (fun j _ => hb j)
  rw [Finset.sum_add_distrib] at hf
  simp only [Finset.sum_ite_eq', hmem, if_true] at hf
  omega

theorem row_pow_exact (A : Matrix (Fin N) (Fin N) ℕ) (d : ℕ)
    (hrow : ∀ u, row A u = d) (j : ℕ) (u : Fin N) : row (A ^ j) u = d ^ j := by
  induction j generalizing u with
  | zero =>
    classical
    simp [row, Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ' A j, row_mul]
    calc
      (∑ v, A u v * row (A^j) v) = ∑ v, A u v * d^j :=
        Finset.sum_congr rfl fun v _ => congrArg (A u v * ·) (ih v)
      _ = row A u * d^j := (Finset.sum_mul ..).symm
      _ = d^(j+1) := by rw [hrow, pow_succ']

theorem exists_missing (A : Matrix (Fin N) (Fin N) ℕ) (d k : ℕ) (u : Fin N)
    (hN : N = (∑ j ∈ Finset.range (k+1), d^j) + 1)
    (hrow : ∀ u, row A u = d) (hgeo : ∀u v, S A k u v ≤ 1) :
    ∃ p : Fin N, ∀ v, S A k u v + (if p = v then 1 else 0) = 1 := by
  classical
  have ht := row_total A k u
  simp only [row_pow_exact A d hrow] at ht
  let F := (Finset.univ : Finset (Fin N)).filter fun v => S A k u v = 0
  have key : (∑ v, S A k u v) + F.card = N := by
    calc
      (∑ v, S A k u v) + F.card = ∑ v : Fin N, (S A k u v + (if S A k u v = 0 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp [F]
      _ = N := by
        calc
          _ = ∑ _ : Fin N, (1 : ℕ) := Finset.sum_congr rfl fun v _ => by
            have hv := hgeo u v
            split_ifs <;> omega
          _ = _ := by simp
  have hF : F.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hF
  refine ⟨p, fun v => ?_⟩
  have hh : S A k u v = 0 ↔ p = v := by
    calc
      S A k u v = 0 ↔ v ∈ F := by simp [F]
      _ ↔ p = v := by simp [hp, eq_comm]
  have hv := hgeo u v
  by_cases hpv : p = v
  · simp [hpv, hh.mpr hpv]
  · simp only [hpv, if_false, add_zero]
    have := mt hh.mp hpv
    omega

end Graph
end Tuite
end

/-! ## Trace obstruction to nonregularity -/

section
open scoped BigOperators Matrix
namespace Tuite
namespace Graph

variable {N : ℕ}

abbrev QMat (N : ℕ) := Matrix (Fin N) (Fin N) ℚ

private theorem quad (C : QMat N) (v : Fin N → ℚ) :
    v ⬝ᵥ ((Cᵀ * C) *ᵥ v) = (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]

private theorem quad_nonneg (C : QMat N) (v : Fin N → ℚ) :
    0 ≤ v ⬝ᵥ ((Cᵀ * C) *ᵥ v) := by
  rw [quad, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem quad_eq_zero (C : QMat N) (v : Fin N → ℚ)
    (h : v ⬝ᵥ ((Cᵀ * C) *ᵥ v) = 0) : C *ᵥ v = 0 := by
  rw [quad, dotProduct] at h
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_self_nonneg ((C *ᵥ v) i))).mp h j (Finset.mem_univ _)
  simpa using hj

def metric (B : QMat N) (k : ℕ) : QMat N :=
  (1 - B^(k+1))ᵀ * (1 - B^(k+1)) +
    ∑ i ∈ Finset.range (k+1), (B^(i+1))ᵀ * B^(i+1)

theorem metric_det (B : QMat N) (k : ℕ) : (metric B k).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hw : v ⬝ᵥ ((metric B k) *ᵥ v) = 0 := by rw [he]; simp
  simp only [metric, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum] at hw
  have hnn (i : ℕ) : 0 ≤ v ⬝ᵥ (((B ^ (i+1))ᵀ * B ^ (i+1)) *ᵥ v) :=
    quad_nonneg _ _
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k+1)) => hnn i
  have hq := quad_nonneg (1 - B^(k+1)) v
  have hz₁ : v ⬝ᵥ (((1 - B^(k+1))ᵀ * (1 - B^(k+1))) *ᵥ v) = 0 := by linarith
  have hz₂ : (∑ i ∈ Finset.range (k+1), v ⬝ᵥ (((B^(i+1))ᵀ * B^(i+1)) *ᵥ v)) = 0 := by
    linarith
  have hv₁ := quad_eq_zero _ _ hz₁
  have hv₂ := quad_eq_zero (B^(k+1)) v ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => hnn i)).mp hz₂ k (by simp))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv₂, sub_zero] at hv₁
  exact hv hv₁

theorem metric_mul (B : QMat N) (k : ℕ) (hk : 1 ≤ k) (hB : B^(k+2) = B) :
    Bᵀ * metric B k = metric B k * B^k := by
  have period (i : ℕ) : B ^ (k+2+i) = B^(i+1) := by
    rw [pow_add, hB, pow_succ']
  have hBi : (1-B^(k+1))*B = 0 := by
    rw [sub_mul, one_mul, ← pow_succ, hB, sub_self]
  have hBk : (1-B^(k+1))*B^k = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ' B j, ← mul_assoc, hBi, zero_mul]
  have hL : Bᵀ * (1-B^(k+1))ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hBi, Matrix.transpose_zero]
  simp only [metric, Matrix.mul_add, Matrix.add_mul, ← mul_assoc Bᵀ, hL, zero_mul, zero_add,
    mul_assoc ((1-B^(k+1))ᵀ), hBk, mul_zero, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : Bᵀ * ((B^(k+1))ᵀ * B^(k+1)) =
      (B^(0+1))ᵀ * B^(0+1) * B^k := by
    rw [← mul_assoc, ← Matrix.transpose_mul, ← pow_succ, hB]
    simp only [zero_add, pow_one]
    rw [mul_assoc, ← pow_succ']
  have hterm (i : ℕ) : Bᵀ*((B^(i+1))ᵀ * B^(i+1)) =
      (B^(i+1+1))ᵀ * B^(i+1+1) * B^k := by
    rw [← mul_assoc, ← Matrix.transpose_mul, ← pow_succ, mul_assoc, ← pow_add]
    have hi : i+1+1+k = k+2+i := by omega
    rw [hi, period]
  rw [mul_assoc Bᵀ _ _, hlast]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (hterm i)

theorem trace_period (B : QMat N) (k : ℕ) (hk : 1 ≤ k) (hB : B^(k+2) = B) :
    Matrix.trace B = Matrix.trace (B^k) := by
  let G := metric B k
  have hg : IsUnit G.det := isUnit_iff_ne_zero.mpr (metric_det B k)
  have hh : Bᵀ = G * B^k * G⁻¹ := by
    rw [← metric_mul B k hk hB]
    exact (Matrix.mul_nonsing_inv_cancel_right _ _ hg).symm
  rw [← Matrix.trace_transpose, hh, Matrix.trace_mul_comm _ G⁻¹, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hg, one_mul]

end Graph
end Tuite
end

/-! ## Regularity and the outlier permutation -/

section
open scoped BigOperators Matrix
namespace Tuite
namespace Graph

variable {N : ℕ}

private def J : QMat N := fun _ _ => 1
private def PM (p : Fin N → Fin N) : QMat N := fun i j => if p i = j then 1 else 0
private def C (u : Fin N) : QMat N := fun _ j => if j = u then 1 else 0

private theorem pm_mul (p : Fin N → Fin N) (A : QMat N) (u v : Fin N) :
    (PM p * A) u v = A (p u) v := by
  classical
  simp [Matrix.mul_apply, PM, ite_mul, Finset.sum_ite_eq']

private theorem c_mul (u : Fin N) (A : QMat N) (i j : Fin N) :
    (C u * A) i j = A u j := by
  classical
  simp [Matrix.mul_apply, C, ite_mul, Finset.sum_ite_eq]

private theorem mul_c (u : Fin N) (A : QMat N) (i j : Fin N) :
    (A * C u) i j = if j = u then ∑ v, A i v else 0 := by
  by_cases hj : j = u <;> simp [Matrix.mul_apply, C, hj]

private theorem telescope (A : QMat N) (k : ℕ) :
    (A - 1) * (∑ j ∈ Finset.range (k+1), A^j) = A^(k+1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ+1=(k+1)+1 by omega, Finset.sum_range_succ, mul_add, ih, pow_succ' A (k+1)]
    noncomm_ring

private theorem comm_sum (A : QMat N) (k : ℕ) :
    A * (∑ j ∈ Finset.range (k+1), A^j) = (∑ j ∈ Finset.range (k+1), A^j) * A := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun l _ => (Commute.pow_right (Commute.refl A) l).eq

private theorem projected_period (A : QMat N) (u : Fin N) (d : ℚ) (k : ℕ)
    (hrow : ∀ j i, ∑ v, (A^j) i v = d^j)
    (hdiag : ∀ j, 0 < j → j ≤ k → ∀ i, (A^j) i i = 0)
    (hk : 2 ≤ k)
    (hconst : ∀ i v, (A^(k+2)-A) i v = (A^(k+2)-A) u v) :
    d = d^k := by
  let Q : QMat N := 1 - C u
  let B := Q * A
  have hCa (j : ℕ) : A^j * C u = d^j • C u := by
    ext i v
    rw [mul_c, hrow]
    by_cases h : v = u <;> simp [C, h]
  have hQC : Q * C u = 0 := by
    dsimp only [Q]
    rw [sub_mul, one_mul]
    ext i j
    rw [Matrix.sub_apply, c_mul, Matrix.zero_apply]
    simp [C]
  have hB (j : ℕ) (hj : 0 < j) : B^j = Q*A^j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h0 : j = 0
      · subst j; simp [B]
      rw [pow_succ B j, ih (by omega), pow_succ A j]
      have hQA : Q * A^j * Q = Q * A^j := by
        change Q * A^j * (1-C u) = Q * A^j
        rw [mul_sub, mul_one, mul_assoc, hCa, Matrix.mul_smul, hQC, smul_zero, sub_zero]
      rw [← mul_assoc, hQA, mul_assoc]
  have hBper : B^(k+2) = B := by
    rw [hB (k+2) (by omega)]
    change Q * A^(k+2) = Q * A
    apply sub_eq_zero.mp
    rw [← mul_sub, show Q = 1-C u from rfl, sub_mul, one_mul]
    ext i v
    simp [c_mul, hconst]
  have tr (j : ℕ) (hj : 0 < j) (hle : j ≤ k) : Matrix.trace (B^j) = -d^j := by
    rw [hB j hj, show Q = 1-C u from rfl, sub_mul, one_mul, Matrix.trace_sub]
    simp only [Matrix.trace, Matrix.diag_apply, hdiag j hj hle, Finset.sum_const_zero,
      c_mul, hrow, zero_sub]
  have H := trace_period B k (by omega) hBper
  have h1 := tr 1 (by omega) (by omega)
  rw [pow_one, pow_one] at h1
  rw [h1, tr k (by omega) le_rfl] at H
  exact neg_inj.mp H

theorem regular_in (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (A : Matrix (Fin N) (Fin N) ℕ) (hrow : ∀u, row A u = d)
    (hgeo : ∀u v, S A k u v ≤ 1) (p : Fin N → Fin N)
    (hp : ∀u v, S A k u v + (if p u = v then 1 else 0) = 1) :
    ∀v, (∑ u, A u v) = d := by
  classical
  let F : QMat N := (Nat.castRingHom ℚ).mapMatrix A
  let P := PM p
  have hpw (l : ℕ) (i j : Fin N) : (F^l) i j = ((A^l) i j : ℚ) := by
    rw [← map_pow]
    rfl
  have hrows (l : ℕ) (i : Fin N) : ∑ j, (F^l) i j = (d : ℚ)^l := by
    simp only [hpw, ← Nat.cast_sum, ← Nat.cast_pow]
    exact congrArg (fun n : ℕ => (n : ℚ)) (row_pow_exact A d hrow l i)
  have hsum : (∑ l ∈ Finset.range (k+1), F^l) = J - P := by
    ext i j
    simp only [Matrix.sum_apply, hpw, ← Nat.cast_sum, Matrix.sub_apply, J]
    have hx := hp i j
    unfold S at hx
    by_cases h : p i = j
    · rw [if_pos h] at hx
      have hz : (∑ l ∈ Finset.range (k+1), (A^l) i j) = 0 := by omega
      simp only [P, PM, if_pos h, sub_self]
      exact_mod_cast hz
    · simp only [if_neg h, add_zero] at hx
      simp only [P, PM, if_neg h, sub_zero]
      exact_mod_cast hx
  have hle (l : ℕ) (hl : l ≤ k) (i j : Fin N) : (A^l) i j ≤ S A k i j := by
    exact Finset.single_le_sum (f := fun t => (A^t) i j) (fun t _ => Nat.zero_le _)
      (show l ∈ Finset.range (k+1) from Finset.mem_range.mpr (by omega))
  have hbound (i j : Fin N) : A i j ≤ 1 := le_trans (by simpa using hle 1 (by omega) i j) (hgeo i j)
  have hadd (i j : Fin N) : A i j + (A^2) i j ≤ 1 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({1, 2} : Finset ℕ)) (t := Finset.range (k+1)) (f := fun l => (A^l) i j)
      (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> simp <;> omega)
      (by intros; exact Nat.zero_le _)
    exact le_trans (by simpa [S] using hs) (hgeo i j)
  have hdiag (l : ℕ) (h0 : 0 < l) (hl : l ≤ k) (i : Fin N) : (F^l) i i = 0 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({0, l} : Finset ℕ)) (t := Finset.range (k+1)) (f := fun a => (A^a) i i)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp <;> omega)
      (by intros; exact Nat.zero_le _)
    simp [Nat.ne_of_lt h0, Matrix.one_apply] at hs
    have hg := hgeo i i
    unfold S at hg
    rw [hpw]
    exact_mod_cast (show (A^l) i i = 0 by omega)
  have hAJ : F*J = (d : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, show ∑ v, F i v = (d:ℚ) by simpa using hrows 1 i]
  have comm := comm_sum F k
  rw [hsum, mul_sub, sub_mul, hAJ] at comm
  have hb (i v : Fin N) : (F*P) i v = (d:ℚ) - ∑ u, F u v + F (p i) v := by
    have hx := congrArg (fun M : QMat N => M i v) comm
    simp only [Matrix.sub_apply, Matrix.smul_apply, J, smul_eq_mul, mul_one, P, pm_mul] at hx
    have hJF : ((J : QMat N) * F) i v = ∑ u, F u v := by simp [Matrix.mul_apply, J]
    rw [hJF] at hx
    linarith
  have hAPnon (i v : Fin N) : 0 ≤ (F*P) i v := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (by change 0 ≤ (A i t : ℚ); positivity)
      (by by_cases ht : p t = v <;> simp [P, PM, ht])
  have cNat (v : Fin N) : ∑ u, F u v = ((∑ u, A u v : ℕ):ℚ) := by
    rw [Nat.cast_sum]
    rfl
  have hn : ∀ v, ∑ u, A u v ≤ d := by
    intro v
    by_contra hv
    have hv' : d+1 ≤ ∑ u, A u v := by omega
    have hbad (i : Fin N) : A (p i) v = 1 := by
      have hb' := hAPnon i v
      rw [hb, cNat] at hb'
      change 0 ≤ (d:ℚ) - ↑(∑ u, A u v) + (A (p i) v : ℚ) at hb'
      have hd' : (d:ℚ)+1 ≤ ↑(∑ u, A u v) := by exact_mod_cast hv'
      have hu : (1:ℚ) ≤ (A (p i) v : ℚ) := by linarith
      exact le_antisymm (hbound _ _) (by exact_mod_cast hu)
    have hr0 (i j : Fin N) : A (p i) (p j) = 0 := by
      by_contra hne
      have hm : 1 ≤ (A^2) (p i) v := by
        rw [pow_two, Matrix.mul_apply]
        have hh := Finset.single_le_sum (f := fun t => A (p i) t * A t v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p j))
        rw [hbad j, mul_one] at hh
        omega
      have := hadd (p i) v
      rw [hbad i] at this
      omega
    have hPA (i j a : Fin N) : (P*F) i a = (P*F) j a := by
      simp only [P, pm_mul]
      by_cases hs : ∃ b, p b = a
      · obtain ⟨b, rfl⟩ := hs
        change (A (p i) (p b) : ℚ) = (A (p j) (p b) : ℚ)
        rw [hr0, hr0]
      · have hAP (i : Fin N) : (F*P) i a = 0 := by
          simp [Matrix.mul_apply, P, PM, fun b => not_exists.mp hs b]
        have hi := hb i a
        have hj := hb j a
        rw [hAP] at hi hj
        linarith
    have hAP (i j a : Fin N) : (F*P) i a = (F*P) j a := by
      rw [hb, hb]
      have hh := hPA i j a
      simp only [P, pm_mul] at hh
      rw [hh]
    have he := telescope F k
    rw [hsum] at he
    have het : F^(k+1) - 1 = ((d:ℚ)-1) • J + P - F*P := by
      rw [← he, sub_mul, mul_sub, hAJ, one_mul, sub_smul, one_smul]
      noncomm_ring
    have hA : F^(k+2)-F = F * (((d:ℚ)-1) • J) + F*P - F*(F*P) := by
      have h := congrArg (fun Q : QMat N => F * Q) het
      rw [mul_sub, mul_one, ← pow_succ', mul_sub, mul_add] at h
      exact h
    have const (i b a : Fin N) : (F^(k+2)-F) i a = (F^(k+2)-F) b a := by
      rw [hA, Matrix.mul_smul, hAJ]
      have hterm (i : Fin N) : (F*(F*P)) i a = (d:ℚ) * (F*P) b a := by
        rw [Matrix.mul_apply]
        have hh (j : Fin N) : (F*P) j a = (F*P) b a := hAP _ _ _
        simp only [hh, ← Finset.sum_mul]
        have hr : ∑ v, F i v = (d:ℚ) := by simpa using hrows 1 i
        rw [hr]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, J, hterm, hAP i b a]
    have eq := projected_period F v (d:ℚ) k hrows hdiag hk (fun i a => const i v a)
    have hd'' : (1:ℚ) < (d:ℚ) := by exact_mod_cast (show 1 < d by omega)
    exact (ne_of_lt (pow_lt_pow_right₀ hd'' (show 1 < k by omega))) (by simpa using eq)
  intro v
  have htotal : (∑ j, ∑ i, A i j) = N * d := by
    rw [Finset.sum_comm]
    change (∑ i, row A i) = N*d
    simp [hrow]
  have hv : ∀ j, d - (∑ i, A i j) = 0 := by
    have hs : (∑ j : Fin N, (d - ∑ i, A i j)) = 0 := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun v _ => hn v), htotal]
      simp
    intro j
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs j (Finset.mem_univ j)
  exact le_antisymm (hn v) (Nat.sub_eq_zero_iff_le.mp (hv v))

end Graph

open Graph

theorem graph_regular (d k N : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hN : N = (∑ i ∈ Finset.range (k+1), d^i)+1)
    (A : Matrix (Fin N) (Fin N) ℕ) (hrow : ∀u,d≤∑v,A u v)
    (hgeo : ∀u v,∑l ∈ Finset.range (k+1),(A^l) u v≤1) :
    ∃ p : Equiv.Perm (Fin N),
      (∀u,∑v,A u v=d) ∧ (∀v,∑u,A u v=d) ∧
      (∀u v,(∑l ∈ Finset.range (k+1),(A^l) u v)+(if p u=v then 1 else 0)=1) ∧
      (∀u v,A (p u) (p v)=A u v) := by
  classical
  have ho : ∀ u, row A u = d := regular_out d k hd hk hN A hrow hgeo
  choose p hp using fun u => exists_missing A d k u hN ho hgeo
  have hi := regular_in d k hd hk A ho hgeo p hp
  let F : QMat N := (Nat.castRingHom ℚ).mapMatrix A
  let P := PM p
  have hpw (l : ℕ) (i j : Fin N) : (F^l) i j = ((A^l) i j : ℚ) := by
    rw [← map_pow]
    rfl
  have hcols (l : ℕ) (v : Fin N) : ∑ i, (F^l) i v = (d : ℚ)^l := by
    induction l generalizing v with
    | zero => simp [Matrix.one_apply]
    | succ l ih =>
      rw [pow_succ F l, pow_succ]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ih, ← Finset.mul_sum, show ∑ i, F i v = (d:ℚ) by
        change ∑ i, (A i v : ℚ) = (d:ℚ)
        rw [← Nat.cast_sum, hi]]
  have hsum : (∑ l ∈ Finset.range (k+1), F^l) = J - P := by
    ext i j
    simp only [Matrix.sum_apply, hpw, ← Nat.cast_sum, Matrix.sub_apply, J]
    have hx := hp i j
    unfold S at hx
    by_cases h : p i = j
    · rw [if_pos h] at hx
      have hz : (∑ l ∈ Finset.range (k+1), (A^l) i j) = 0 := by omega
      simp only [P, PM, if_pos h, sub_self]
      exact_mod_cast hz
    · simp only [if_neg h, add_zero] at hx
      simp only [P, PM, if_neg h, sub_zero]
      exact_mod_cast hx
  have hcnt (j : Fin N) : ((Finset.univ : Finset (Fin N)).filter fun i => p i = j).card = 1 := by
    have h := congrArg (fun M : QMat N => ∑ i, M i j) hsum
    simp only [Matrix.sum_apply, Matrix.sub_apply, J, Finset.sum_sub_distrib] at h
    rw [Finset.sum_comm] at h
    simp only [hcols, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, P, PM] at h
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero] at h
    have hc : (N:ℚ) = (∑ j ∈ Finset.range (k+1), (d:ℚ)^j)+1 := by exact_mod_cast hN
    have hq : (((Finset.univ : Finset (Fin N)).filter fun i => p i = j).card : ℚ) = 1 := by linarith
    exact_mod_cast hq
  have hinj : Function.Injective p := by
    intro i j he
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcnt (p i))
    have hl : i ∈ ((Finset.univ : Finset (Fin N)).filter fun b => p b = p i) := by simp
    have hr : j ∈ ((Finset.univ : Finset (Fin N)).filter fun b => p b = p i) := by simp [he]
    rw [ht, Finset.mem_singleton] at hl hr
    exact hl.trans hr.symm
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  have he (i : Fin N) : e i = p i := rfl
  refine ⟨e, ho, hi, hp, ?_⟩
  have hAJ : F*J = (d : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, show ∑ v, F i v = (d:ℚ) by
      change (∑ v, (A i v : ℚ)) = (d:ℚ)
      rw [← Nat.cast_sum]
      exact_mod_cast ho i]
  have hJA : J*F = (d : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, show ∑ v, F v j = (d:ℚ) by simpa using hcols 1 j]
  have hc := comm_sum F k
  rw [hsum, mul_sub, sub_mul, hAJ, hJA] at hc
  have hcomm : F * P = P * F := by
    exact (sub_right_inj.mp hc)
  intro u v
  have h0 := congrArg (fun M : QMat N => M u (p v)) hcomm
  have hq : (F*P) u (p v) = F u v := by
    simp [Matrix.mul_apply, P, PM, hinj.eq_iff, mul_ite, Finset.sum_ite_eq']
  rw [hq, show (P*F) u (p v) = F (p u) (p v) from pm_mul p F u (p v)] at h0
  change (A u v : ℚ) = (A (p u) (p v) : ℚ) at h0
  change A (p u) (p v) = A u v
  exact_mod_cast h0.symm

end Tuite
end

/-! ## Removing the constant eigenspace -/

section
open scoped BigOperators Matrix
namespace Tuite
namespace Mat

abbrev QM (N : ℕ) := Matrix (Fin N) (Fin N) ℚ
variable {N : ℕ}

def Aq (A : Matrix (Fin N) (Fin N) ℕ) : QM N := (Nat.castRingHom ℚ).mapMatrix A
def P (p : Equiv.Perm (Fin N)) : QM N := fun i j => if p i = j then 1 else 0
def C (N : ℕ) : QM N := fun _ _ => (N : ℚ)⁻¹
def X (d : ℕ) (A : Matrix (Fin N) (Fin N) ℕ) : QM N := Aq A - (d : ℚ) • C N
def Y (p : Equiv.Perm (Fin N)) : QM N := P p - (2 : ℚ) • C N
private def J (N : ℕ) : QM N := fun _ _ => 1

theorem trace_C (N : ℕ) (hn : 0 < N) : Matrix.trace (C N) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, C, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (N:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem power_projection (A C : QM N) (d e : ℚ)
    (hl : A*C=d•C) (hr : C*A=d•C) (hc : C*C=C) (j : ℕ) :
    (A + (e-d)•C)^j = A^j + (e^j-d^j)•C := by
  have hl' (j : ℕ) : A^j*C = d^j•C := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A j, mul_assoc, ih, Matrix.mul_smul, hl, smul_smul, pow_succ]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ _ j, ih, add_mul, mul_add, mul_add, Matrix.mul_smul, hl', Matrix.smul_mul, hr,
      Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, smul_smul, smul_smul, pow_succ, pow_succ e,
      pow_succ d]
    module

private theorem power_projection' (A C : QM N) (d : ℚ)
    (hl : A*C=d•C) (hr : C*A=d•C) (hc : C*C=C) (j : ℕ) (hj : 0 < j) :
    (A - d•C)^j = A^j - d^j•C := by
  simpa [zero_pow (by omega : j ≠ 0), sub_eq_add_neg] using
    power_projection A C d 0 hl hr hc j

theorem matrix_bridge (d k N : ℕ)
    (hN : N = (∑ i ∈ Finset.range (k+1), d^i)+1)
    (A : Matrix (Fin N) (Fin N) ℕ) (p : Equiv.Perm (Fin N))
    (ho : ∀ u, ∑ v, A u v = d) (hi : ∀ v, ∑ u, A u v = d)
    (hp : ∀ u v, (∑ l ∈ Finset.range (k+1), (A^l) u v) +
      (if p u = v then 1 else 0) = 1) :
    Y p = -(∑ i ∈ Finset.range (k+1), (X d A)^i) ∧
    (∀ j, 0 < j → (X d A)^j = (Aq A)^j - (d:ℚ)^j • C N) ∧
    (∀ j, (Y p)^j = (P p)^j + ((-1:ℚ)^j-1) • C N) ∧
    (∀ j l, 0 < l → (Y p)^j * (X d A)^l = (P p)^j * (Aq A)^l - (d:ℚ)^l • C N) := by
  classical
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnc : (N:ℚ) • C N = J N := by
    ext i j
    simp [C, J, hn]
  have hC : C N * C N = C N := by
    ext i j
    simp only [Matrix.mul_apply, C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hrow (i : Fin N) : ∑ v, Aq A i v = (d:ℚ) := by
    change ∑ v, (A i v : ℚ) = _
    rw [← Nat.cast_sum, ho]
  have hcol (j : Fin N) : ∑ u, Aq A u j = (d:ℚ) := by
    change ∑ u, (A u j : ℚ) = _
    rw [← Nat.cast_sum, hi]
  have hAC : Aq A * C N = (d:ℚ) • C N := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, C, ← Finset.sum_mul, hrow]
  have hCA : C N * Aq A = (d:ℚ) • C N := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, C, ← Finset.mul_sum, hcol]
    ring
  have hPC : P p * C N = C N := by
    ext i j
    simp [Matrix.mul_apply, P, C, ite_mul, Finset.sum_ite_eq']
  have hCP : C N * P p = C N := by
    ext i j
    have h (a : Fin N) : p a = j ↔ a = p.symm j := p.apply_eq_iff_eq_symm_apply
    simp [Matrix.mul_apply, P, C, h, mul_ite, Finset.sum_ite_eq']
  have hx (j : ℕ) (hj : 0 < j) : (X d A)^j = (Aq A)^j - (d:ℚ)^j • C N :=
    power_projection' _ _ _ hAC hCA hC j hj
  have hy (j : ℕ) : (Y p)^j = (P p)^j + ((-1:ℚ)^j - 1)•C N := by
    have he : Y p = P p + ((-1:ℚ)-1)•C N := by unfold Y; module
    rw [he]
    simpa using power_projection (P p) (C N) 1 (-1) (by simpa using hPC)
      (by simpa using hCP) hC j
  have hPpowC (j : ℕ) : (P p)^j*C N = C N := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hPC, ih]
  have hCApow (j : ℕ) : C N*(Aq A)^j = (d:ℚ)^j•C N := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, hCA, smul_smul, pow_succ]
  refine ⟨?_, hx, hy, ?_⟩
  · have hpw (l : ℕ) (i j : Fin N) : ((Aq A)^l) i j = ((A^l) i j : ℚ) := by
      unfold Aq
      rw [← map_pow]
      rfl
    have hs : (∑ l ∈ Finset.range (k+1), (Aq A)^l) = J N - P p := by
      ext i j
      simp only [Matrix.sum_apply, hpw, ← Nat.cast_sum, Matrix.sub_apply, J]
      have he := hp i j
      by_cases h : p i = j
      · rw [if_pos h] at he
        have hz : (∑ l ∈ Finset.range (k+1), (A^l) i j) = 0 := by omega
        simp only [P, if_pos h, sub_self]
        exact_mod_cast hz
      · simp only [if_neg h, add_zero] at he
        simp only [P, if_neg h, sub_zero]
        exact_mod_cast he
    have hd : (∑ i ∈ Finset.range (k+1), (d:ℚ)^i) = (N:ℚ)-1 := by
      have h : (N:ℚ) = (∑ i ∈ Finset.range (k+1), (d:ℚ)^i)+1 := by exact_mod_cast hN
      linarith
    rw [Finset.sum_range_succ'] at hs hd ⊢
    simp only [pow_zero] at hs hd ⊢
    simp only [hx _ (Nat.succ_pos _)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hs' := eq_sub_of_add_eq hs
    have hd' := eq_sub_of_add_eq hd
    rw [hs', hd', ← hnc]
    unfold Y
    module
  · intro j l hl
    rw [hy, hx _ hl, add_mul, mul_sub, mul_sub, Matrix.mul_smul, hPpowC,
      Matrix.smul_mul, hCApow, Matrix.mul_smul, Matrix.smul_mul, hC]
    module

end Mat
end Tuite
end

/-! ## Periods and trace identities -/

section
open scoped BigOperators Matrix
namespace Tuite
namespace Mat
variable {N : ℕ}

theorem perm_mul_apply (p : Equiv.Perm (Fin N)) (B : QM N) (i j : Fin N) :
    (P p * B) i j = B (p i) j := by
  classical
  simp [Matrix.mul_apply, P, ite_mul]

@[simp] theorem perm_one : P (1 : Equiv.Perm (Fin N)) = 1 := by
  classical
  ext i j
  by_cases h : i = j <;> simp [P, Matrix.one_apply, h]

theorem perm_pow (p : Equiv.Perm (Fin N)) (t : ℕ) : (P p)^t = P (p^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ p t, pow_succ (P p) t, ih]
    ext i j
    rw [perm_mul_apply]
    have h (i : Fin N) : p ((p^t) i) = (p^t) (p i) := by
      exact congrArg (fun f : Equiv.Perm (Fin N) => f i) (Commute.pow_right (Commute.refl p) t).eq
    by_cases he : (p^t) (p i) = j <;> simp [P, Equiv.Perm.mul_apply, h, he]

theorem aq_pow_apply (A : Matrix (Fin N) (Fin N) ℕ) (t : ℕ) (i j : Fin N) :
    ((Aq A)^t) i j = ((A^t) i j : ℚ) := by
  unfold Aq
  rw [← map_pow]
  rfl

theorem trace_perm (p : Equiv.Perm (Fin N)) (t : ℕ) :
    Matrix.trace ((P p)^t) =
      (((Finset.univ : Finset (Fin N)).filter fun i => (p^t) i = i).card : ℚ) := by
  classical
  rw [perm_pow]
  simp [Matrix.trace, P, Finset.sum_ite]

theorem matrix_facts (d k N : ℕ) (hk : 2 ≤ k)
    (hN : N = (∑ i ∈ Finset.range (k+1), d^i)+1) (hNpos : 0<N)
    (A : Matrix (Fin N) (Fin N) ℕ) (p : Equiv.Perm (Fin N))
    (ho : ∀ u, ∑ v, A u v = d) (hi : ∀ v, ∑ u, A u v = d)
    (hp : ∀ u v, (∑ l ∈ Finset.range (k+1), (A^l) u v) +
      (if p u = v then 1 else 0) = 1)
    (hgeo : ∀ u v, ∑ l ∈ Finset.range (k+1), (A^l) u v ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ Even M ∧ (Y p)^M = 1 ∧
      Matrix.trace (Y p) = -2 ∧ Matrix.trace ((Y p)^(M-1)) = -2 ∧
      (∀ j, 1 ≤ j → j ≤ k →
        Matrix.trace ((X d A)^j) = -(d:ℚ)^j ∧
        Matrix.trace ((Y p)^(M-1) * (X d A)^j) = -(d:ℚ)^j) ∧
      Matrix.trace ((Y p)^4 * X d A) =
        ((((Finset.univ : Finset (Fin N)).filter fun i => A ((p^4) i) i = 1).card : ℕ) : ℚ) - d ∧
      (∀ t : ℕ, (t = 2 ∨ t = 4) → Matrix.trace ((Y p)^t) =
        ((((Finset.univ : Finset (Fin N)).filter fun i => (p^t) i = i).card : ℕ) : ℚ)) ∧
      ((p^4 : Equiv.Perm (Fin N)) = 1 → (Y p)^4 = 1) := by
  classical
  obtain ⟨_, hx, hy, hxy⟩ := matrix_bridge d k N hN A p ho hi hp
  have hc := trace_C N hNpos
  let M := orderOf p * 2
  have hm : 0 < M := Nat.mul_pos (orderOf_pos p) (by decide)
  have hem : Even M := ⟨orderOf p, by dsimp [M]; omega⟩
  have hpm : p^M = 1 := by
    simp [M, pow_mul, pow_orderOf_eq_one]
  have hym : (Y p)^M = 1 := by
    rw [hy, hem.neg_one_pow, sub_self, zero_smul, add_zero, perm_pow, hpm, perm_one]
  have hodd : (-1:ℚ)^(M-1) = -1 := by
    have he := hem.neg_one_pow (α := ℚ)
    rw [← Nat.sub_add_cancel (show 1 ≤ M by omega), pow_succ] at he
    linarith
  have hcomp (i : Fin N) : p ((p^(M-1)) i) = i := by
    have he : p * p^(M-1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ M by omega), hpm]
    exact congrArg (fun f : Equiv.Perm (Fin N) => f i) he
  have hlower (j : ℕ) (hj : j ≤ k) (i l : Fin N) :
      (A^j) i l ≤ ∑ a ∈ Finset.range (k+1), (A^a) i l :=
    Finset.single_le_sum (f := fun a => (A^a) i l) (fun _ _ => Nat.zero_le _)
      (show j ∈ Finset.range (k+1) from Finset.mem_range.mpr (by omega))
  have hno (i : Fin N) : p i ≠ i := by
    intro he
    have h := hp i i
    rw [if_pos he] at h
    have hz := hlower 0 (by omega) i i
    simpa [Matrix.one_apply, show (∑ l ∈ Finset.range (k+1), (A^l) i i) = 0 by omega] using hz
  have hnopred (i : Fin N) : (p^(M-1)) i ≠ i := by
    intro he
    have hh := hcomp i
    rw [he] at hh
    exact hno i hh
  have hdiag (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (i : Fin N) :
      (A^j) i i = 0 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({0, j} : Finset ℕ)) (t := Finset.range (k+1)) (f := fun a => (A^a) i i)
      (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp <;> omega)
      (by intros; exact Nat.zero_le _)
    simp [show 0 ≠ j by omega] at hs
    have hg := hgeo i i
    omega
  have hout (j : ℕ) (hj : j ≤ k) (i : Fin N) : (A^j) i (p i) = 0 := by
    have he := hp i (p i)
    rw [if_pos rfl] at he
    have hl := hlower j hj i (p i)
    omega
  have hzeroP : Matrix.trace (P p) = 0 := by
    simp [Matrix.trace, P, hno]
  have hzeroPrev : Matrix.trace ((P p)^(M-1)) = 0 := by
    rw [perm_pow]
    simp [Matrix.trace, P, hnopred]
  have htY : Matrix.trace (Y p) = -2 := by
    unfold Y
    rw [Matrix.trace_sub, hzeroP, Matrix.trace_smul, hc]
    norm_num
  have htYm : Matrix.trace ((Y p)^(M-1)) = -2 := by
    rw [hy, Matrix.trace_add, hzeroPrev, Matrix.trace_smul, hc, hodd]
    norm_num
  refine ⟨M, hm, hem, hym, htY, htYm, ?_, ?_, ?_, ?_⟩
  · intro j hj hjk
    have hz : Matrix.trace ((Aq A)^j) = 0 := by
      simp [Matrix.trace, aq_pow_apply, hdiag j hj hjk]
    have hz' : Matrix.trace ((P p)^(M-1) * (Aq A)^j) = 0 := by
      rw [perm_pow]
      simp only [Matrix.trace, Matrix.diag_apply, perm_mul_apply, aq_pow_apply]
      have hz'' (i : Fin N) : (A^j) ((p^(M-1)) i) i = 0 := by
        have hh := hout j hjk ((p^(M-1)) i)
        rw [hcomp] at hh
        exact hh
      simp [hz'']
    constructor
    · rw [hx j (by omega), Matrix.trace_sub, hz, Matrix.trace_smul, hc, smul_eq_mul, mul_one, zero_sub]
    · rw [hxy (M-1) j (by omega), Matrix.trace_sub, hz', Matrix.trace_smul, hc, smul_eq_mul, mul_one, zero_sub]
  · have hzero : Matrix.trace ((P p)^4 * Aq A) =
      ((((Finset.univ : Finset (Fin N)).filter fun i => A ((p^4) i) i = 1).card : ℕ) : ℚ) := by
      rw [perm_pow]
      simp only [Matrix.trace, Matrix.diag_apply, perm_mul_apply]
      change (∑ i, (A ((p^4) i) i : ℚ)) = _
      have hval (i : Fin N) : (A ((p^4) i) i : ℚ) = if A ((p^4) i) i = 1 then 1 else 0 := by
        have hh := le_trans (hlower 1 (by omega) ((p^4) i) i) (hgeo ((p^4) i) i)
        rw [pow_one] at hh
        split_ifs with h
        · rw [h]; norm_num
        · have hz : A ((p^4) i) i = 0 := by omega
          rw [hz]; norm_num
      simp [hval, Finset.sum_ite]
    rw [← (pow_one (X d A)), hxy 4 1 (by decide), pow_one, pow_one, Matrix.trace_sub,
      hzero, Matrix.trace_smul, hc, smul_eq_mul, mul_one]
  · intro t ht
    have hsign : (-1:ℚ)^t = 1 := by rcases ht with rfl | rfl <;> norm_num
    rw [hy, hsign, sub_self, zero_smul, add_zero, trace_perm]
  · intro ht
    rw [hy, show (-1:ℚ)^4 = 1 by norm_num, sub_self, zero_smul, add_zero, perm_pow, ht, perm_one]

end Mat
end Tuite
end

/-! ## Trace of a polynomial in a matrix -/

section
open Polynomial Matrix
open scoped BigOperators

namespace Tuite
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem trace_blocks_pow {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι K) (B : Matrix ι κ K)
    (D : Matrix κ κ K) (k : ℕ) :
    ((fromBlocks A B 0 D)^k).trace = (A^k).trace + (D^k).trace := by
  have aux : ∃ C : Matrix ι κ K, (fromBlocks A B 0 D)^k =
      fromBlocks (A^k) C 0 (D^k) := by
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    | succ k ih =>
      obtain ⟨C,hC⟩ := ih
      rw [pow_succ, hC, fromBlocks_multiply]
      exact ⟨A ^ k * B + C * D, by simp [pow_succ]⟩
  obtain ⟨C,hC⟩ := aux
  rw [hC]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem trace_pow_aux (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = n) (A : Matrix ι ι K) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map (fun z => z^k)).sum := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    by_cases hn : n = 0
    · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      simp [Matrix.trace, Matrix.charpoly]
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let f : Module.End K (ι → K) := A.mulVecLin
    obtain ⟨μ,hμ⟩ := f.exists_eigenvalue
    obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
    let vv : Unit → (ι → K) := fun _ => v
    have hli : LinearIndependent K vv := linearIndependent_unique_iff.mpr hv.2
    let κ : Type := Module.Basis.sumExtendIndex hli
    let b : Module.Basis (Unit ⊕ κ) K (ι → K) := Module.Basis.sumExtend hli
    have hb : b (Sum.inl ()) = v := by
      simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Equiv.symm_symm,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumDiffSubset_apply_inl,
        Module.Basis.extend_apply_self]
      <;> rfl
    letI : Finite (Unit ⊕ κ) := Module.Finite.finite_basis b
    letI : Finite κ := Finite.of_injective (Sum.inr : κ → Unit ⊕ κ) Sum.inr_injective
    letI : Fintype κ := Fintype.ofFinite κ
    have hk : Fintype.card κ < n := by
      have h := Module.finrank_eq_card_basis b
      simpa [hcard, Fintype.card_sum] using (show Fintype.card κ < Fintype.card ι by
        simp [Fintype.card_sum, Module.finrank_fintype_fun_eq_card] at h
        omega)
    let M := LinearMap.toMatrix b b f
    have hc : M.charpoly = A.charpoly := by
      rw [show M = LinearMap.toMatrix b b f by rfl, LinearMap.charpoly_toMatrix]
      exact Matrix.charpoly_mulVecLin A
    have ht : (M^k).trace = (A^k).trace := by
      change ((LinearMap.toMatrixAlgEquiv b f)^k).trace = _
      rw [← map_pow]
      change (LinearMap.toMatrix b b (f^k)).trace = _
      rw [← LinearMap.trace_eq_matrix_trace K b]
      let b₀ : Module.Basis ι K (ι → K) := Pi.basisFun K ι
      rw [LinearMap.trace_eq_matrix_trace K b₀]
      change (LinearMap.toMatrixAlgEquiv b₀ (f^k)).trace = _
      rw [map_pow]
      change ((LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) (A.mulVecLin))^k).trace = _
      rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rw [← ht, ← hc]
    let C : Matrix Unit Unit K := diagonal (fun _ => μ)
    let D : Matrix κ κ K := fun i j => M (Sum.inr i) (Sum.inr j)
    let B : Matrix Unit κ K := fun i j => M (Sum.inl i) (Sum.inr j)
    have hvec : f (b (Sum.inl ())) = μ • b (Sum.inl ()) := by
      simpa only [hb] using hv.apply_eq_smul
    have hM : M = fromBlocks C B 0 D := by
      ext (i | i) (j | j)
      · cases i; cases j
        simp [M, LinearMap.toMatrix_apply, hvec, C]
      · rfl
      · cases j
        simp [M, LinearMap.toMatrix_apply, hvec]
      · rfl
    rw [hM, trace_blocks_pow, Matrix.charpoly_fromBlocks_zero₂₁, ih _ hk rfl D,
      Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic C).ne_zero
        (Matrix.charpoly_monic D).ne_zero)]
    simp [C, Matrix.charpoly_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_pow]

theorem trace_eval {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (f : K[X]) :
    (aeval A f).trace = (A.charpoly.roots.map (fun z => f.eval z)).sum := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.trace_add, hp, hq]
    simp only [Polynomial.eval_add]
    exact Multiset.sum_map_add.symm
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul,
      trace_pow_aux _ rfl]
    simpa only [smul_eq_mul] using (Multiset.sum_map_mul_left (s := A.charpoly.roots) (f := fun x => x^k) (a := c)).symm

end Tuite
end

/-! ## Newton sums for the geometric polynomial -/

section
open Polynomial
open scoped BigOperators

namespace Tuite
variable {K : Type} [Field K] [IsAlgClosed K]
private theorem newton_list (l : List K) (r : ℕ) (hr : 0 < r) :
    ((l : Multiset K).map (fun x => x ^ r)).sum =
      (-1 : K) ^ (r + 1) * (r : K) * (l : Multiset K).esymm r -
      ∑ t ∈ _root_.Finset.HasAntidiagonal.antidiagonal r with 0 < t.1 ∧ t.1 < r,
        (-1 : K) ^ t.1 * (l : Multiset K).esymm t.1 *
          ((l : Multiset K).map (fun x => x ^ t.2)).sum := by
  classical
  let f : Fin l.length → K := l.get
  have hm : (Finset.univ : Finset (Fin l.length)).val.map f = (l : Multiset K) := by
    simp [Finset.val_univ_fin, f, ← List.ofFn_eq_map, List.ofFn_get]
  have hp (s : ℕ) : MvPolynomial.aeval f (MvPolynomial.psum (Fin l.length) K s) =
      ((l : Multiset K).map (fun x => x ^ s)).sum := by
    rw [← hm, Multiset.map_map]
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    rfl
  have he (s : ℕ) : MvPolynomial.aeval f (MvPolynomial.esymm (Fin l.length) K s) =
      (l : Multiset K).esymm s := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hm]
  have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) K r hr)
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hp, he,
    Set.mem_Ioo] using h

private theorem newton_multiset (s : Multiset K) (r : ℕ) (hr : 0 < r) :
    (s.map (fun x => x ^ r)).sum =
      (-1 : K) ^ (r + 1) * (r : K) * s.esymm r -
      ∑ t ∈ _root_.Finset.HasAntidiagonal.antidiagonal r with 0 < t.1 ∧ t.1 < r,
        (-1 : K) ^ t.1 * s.esymm t.1 * (s.map (fun x => x ^ t.2)).sum := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  exact newton_list l r hr

private theorem trin_degree (k : ℕ) (hk : 2 ≤ k) (z : K) :
    ((∑ i ∈ Finset.range (k+1), X^i : K[X])+C z).natDegree = k := by
  let p : K[X] := (∑ i ∈ Finset.range (k+1), X^i) + C z
  have hrepr : p = X^k + ((∑ i ∈ Finset.range k, X^i) + C z) := by
    simp only [p, Finset.sum_range_succ]
    ac_rfl
  have hdeglt : ((∑ i ∈ Finset.range k, X^i : K[X]) + C z).natDegree < k := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [max_lt_iff]
    refine ⟨lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_))
      (show k - 1 < k by omega), by simp; omega⟩
    simpa using (show i ≤ k - 1 by have hi := Finset.mem_range.mp hi; omega)
  have hdeg : p.natDegree = k := by
    rw [hrepr, natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeglt)]
    simp
  exact hdeg

theorem trin_card (k : ℕ) (hk : 2 ≤ k) (z : K) :
    ((∑ i ∈ Finset.range (k+1), X^i : K[X])+C z).roots.card = k := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact trin_degree k hk z

theorem trin_pow_general (k : ℕ) (hk : 2 ≤ k) (z : K) (j : ℕ) (hj : 0 < j) (hjk : j < k) :
    (((∑ i ∈ Finset.range (k+1), X^i : K[X])+C z).roots.map (fun x => x^j)).sum = -1 := by
  classical
  let p : K[X] := (∑ i ∈ Finset.range (k+1), X^i) + C z
  have hrepr : p = X^k + ((∑ i ∈ Finset.range k, X^i) + C z) := by
    simp only [p, Finset.sum_range_succ]
    ac_rfl
  have hdeglt : ((∑ i ∈ Finset.range k, X^i : K[X]) + C z).natDegree < k := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [max_lt_iff]
    refine ⟨lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_))
      (show k - 1 < k by omega), by simp; omega⟩
    simpa using (show i ≤ k - 1 by have hi := Finset.mem_range.mp hi; omega)
  have hdeg : p.natDegree = k := by
    rw [hrepr, natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeglt)]
    simp
  have hm : p.Monic := by
    rw [hrepr]
    exact (monic_X_pow k).add_of_left (degree_lt_degree (by simpa using hdeglt))
  have hes (r : ℕ) (hr : 0 < r) (hrk : r < k) :
      (-1 : K)^r * p.roots.esymm r = 1 := by
    have hcoeff : p.coeff (k-r) = 1 := by
      simp only [p, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_C]
      have hn : 0 < k-r := by omega
      rw [if_neg (by omega : k-r ≠ 0), add_zero]
      simp [Finset.mem_range, show k-r < k+1 by omega]
    have h := coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p)
      (show k-r ≤ p.natDegree by omega)
    simpa [hcoeff, hdeg, hm.leadingCoeff, show k-(k-r) = r by omega] using h.symm
  suffices ∀ r : ℕ, 0 < r → r < k → (p.roots.map (fun x => x^r)).sum = -1 from this j hj hjk
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hrk
    rw [newton_multiset _ _ hr]
    have hhead : (-1 : K) ^ (r+1) * (r : K) * p.roots.esymm r = -(r : K) := by
      rw [pow_succ]
      calc
        _ = -(r : K) * ((-1 : K)^r * p.roots.esymm r) := by ring
        _ = _ := by rw [hes r hr hrk, mul_one]
    rw [hhead]
    have hsum :
        (∑ t ∈ _root_.Finset.HasAntidiagonal.antidiagonal r with 0 < t.1 ∧ t.1 < r,
          (-1 : K) ^ t.1 * p.roots.esymm t.1 * (p.roots.map (fun x => x ^ t.2)).sum) =
           ∑ _t ∈ _root_.Finset.HasAntidiagonal.antidiagonal r with 0 < _t.1 ∧ _t.1 < r, (-1 : K) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_filter, _root_.Finset.HasAntidiagonal.mem_antidiagonal] at ht
      rw [hes t.1 (by omega) (by omega), ih t.2 (by omega) (by omega) (by omega), one_mul]
    rw [hsum]
    have hfilter :
        {t ∈ _root_.Finset.HasAntidiagonal.antidiagonal r | 0 < t.1 ∧ t.1 < r} =
          ((_root_.Finset.HasAntidiagonal.antidiagonal r).erase (0,r)).erase (r,0) := by
      ext t
      rcases t with ⟨a,b⟩
      simp [_root_.Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_erase] <;> omega
    rw [hfilter, Finset.sum_const, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.Nat.card_antidiagonal]
    · simp only [nsmul_eq_mul]
      rw [show r+1-1-1 = r-1 by omega, Nat.cast_sub (by omega)]
      push_cast
      ring
    · simp
    · simp [show r ≠ 0 by omega]

theorem trin_pow (k : ℕ) (hk : 2 ≤ k) (z : K) (j : ℕ) (hj : 0 < j) (hjk : j < k) :
    (((∑ i ∈ Finset.range (k+1), X^i : K[X])+C z).roots.map (fun x => x^j)).sum = -1 :=
  trin_pow_general k hk z j hj hjk

end Tuite
end

/-! ## Conjugation, algebraic integers, and the phase one polynomial -/

section
open scoped Polynomial
open Polynomial

namespace Tuite

private theorem star_of_pow_eq_one {x : ℂ} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    star x = x⁻¹ := by
  have h : x * star x = 1 := by
    simpa [Complex.norm_eq_one_of_pow_eq_one hx hm] using Complex.mul_conj' x
  have hx0 : x ≠ 0 := fun hz => by simp [hz] at h
  exact ((mul_eq_one_iff_inv_eq₀ hx0).mp h).symm

private theorem star_mem_K (K : IntermediateField ℚ ℂ) (z : K)
    (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) (a : K) :
    star (a : ℂ) ∈ K := by
  obtain ⟨m, hm, hzm⟩ := hn
  have hzn : (z : ℂ) ^ m = 1 := congrArg (fun b : K => (b : ℂ)) hzm
  have ha : (a : ℂ) ∈ IntermediateField.adjoin ℚ {(z : ℂ)} := hz ▸ a.property
  refine IntermediateField.adjoin_induction ℚ
    (p := fun b _ => star b ∈ K) ?_ ?_ ?_ ?_ ?_ ha
  · intro b hb
    have hb' : b = (z : ℂ) := Set.mem_singleton_iff.mp hb
    subst b
    rw [star_of_pow_eq_one hm.ne' hzn]
    exact K.inv_mem z.property
  · intro q
    change star (q : ℂ) ∈ K
    rw [star_ratCast]
    exact K.algebraMap_mem q
  · intro x y _ _ hx hy
    simpa only [star_add] using K.add_mem hx hy
  · intro x _ hx
    simpa only [star_inv₀] using K.inv_mem hx
  · intro x y _ _ hx hy
    simpa only [star_mul, mul_comm] using K.mul_mem hx hy

noncomputable def conjK (K : IntermediateField ℚ ℂ) (z : K)
    (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) : K ≃+* K where
  toFun a := ⟨star (a : ℂ), star_mem_K K z hn hz a⟩
  invFun a := ⟨star (a : ℂ), star_mem_K K z hn hz a⟩
  left_inv a := Subtype.ext (star_star (a : ℂ))
  right_inv a := Subtype.ext (star_star (a : ℂ))
  map_mul' a b := Subtype.ext (by simp [star_mul, mul_comm])
  map_add' a b := Subtype.ext (by simp [star_add])

@[simp] theorem conjK_coe (K : IntermediateField ℚ ℂ) (z : K)
    (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) (a : K) :
    (conjK K z hn hz a : ℂ) = star (a : ℂ) := rfl

theorem conjK_involutive (K : IntermediateField ℚ ℂ) (z : K)
    (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) :
    Function.Involutive (conjK K z hn hz) := fun a => Subtype.ext (star_star (a : ℂ))

theorem conjK_emb (K : IntermediateField ℚ ℂ) (z : K)
    (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)})
    (φ : K →+* ℂ) (a : K) : φ (conjK K z hn hz a) = star (φ a) := by
  obtain ⟨m, hm, hzm⟩ := hn
  have hzn : (z : ℂ) ^ m = 1 := congrArg (fun b : K => (b : ℂ)) hzm
  have hc : conjK K z ⟨m, hm, hzm⟩ hz z = z⁻¹ := Subtype.ext (star_of_pow_eq_one hm.ne' hzn)
  have hnφ : φ z ^ m = 1 := by rw [← map_pow, hzm, map_one]
  let f := RingHom.equivRatAlgHom K ℂ (φ.comp (conjK K z ⟨m, hm, hzm⟩ hz).toRingHom)
  let g := RingHom.equivRatAlgHom K ℂ ((starRingEnd ℂ).comp φ)
  have heq : f = g := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℚ hz
    intro x hx
    have hx' : x = (z : ℂ) := Set.mem_singleton_iff.mp hx
    subst x
    change φ (conjK K z ⟨m, hm, hzm⟩ hz z) = star (φ z)
    rw [hc, map_inv₀, star_of_pow_eq_one hm.ne' hnφ]
  exact DFunLike.congr_fun heq a

theorem integral_eq_zero_of_norm_lt_one (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {a : K} (ha : IsIntegral ℤ a) (h : ∀ φ : K →+* ℂ, ‖φ a‖ < 1) : a = 0 := by
  let _ : NumberField K := ⟨⟩
  by_contra h0
  obtain ⟨n, hn, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ h0 ha
    (fun φ => (h φ).le)
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) : K →ₐ[ℚ] ℂ).toRingHom
  have he' : ‖φ a‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, he, map_one, norm_one]
  exact (pow_lt_one₀ (norm_nonneg _) (h φ) hn.ne').ne he'

theorem factor_integral {K : Type*} [Field K] [CharZero K] (F U : K[X])
    (hF : F.Monic) (hU : U.Monic) (hI : ∀ i, IsIntegral ℤ (F.coeff i))
    (hd : U ∣ F) (i : ℕ) : IsIntegral ℤ (U.coeff i) := by
  let R := integralClosure ℤ K
  let φ : R →+* K := algebraMap R K
  have hl : F ∈ Polynomial.lifts φ := (Polynomial.lifts_iff_coeff_lifts F).mpr
    (fun j => ⟨⟨F.coeff j, hI j⟩, rfl⟩)
  obtain ⟨F', hF'⟩ := (Polynomial.mem_lifts F).mp hl
  have hi : Function.Injective φ := Subtype.val_injective
  have hm : F'.Monic := Polynomial.monic_of_injective hi (by simpa [hF'] using hF)
  have hu : U ∣ F'.map (algebraMap R K) := by change U ∣ F'.map φ; rw [hF']; exact hd
  exact isIntegral_trans (R := ℤ) (A := R) (U.coeff i) (Polynomial.isIntegral_coeff_of_dvd _ _ hm hU hu i)


private theorem one_lt_norm_multiset_prod (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ x ∈ s, 1 < ‖x‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | @cons x s ih =>
    have hx := h x (by simp)
    rw [Multiset.prod_cons, norm_mul]
    have hy : 1 ≤ ‖s.prod‖ := by
      by_cases hs0 : s = 0
      · simp [hs0]
      · exact (ih hs0 fun y hy => h y (by simp [hy])).le
    nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hy)]

private theorem one_lt_norm_of_geom_add_one_root (k : ℕ) (x : ℂ)
    (hx : (∑ i ∈ Finset.range (k+1), x^i) + 1 = 0) : 1 < ‖x‖ := by
  by_contra hh
  have hnorm : ‖x‖ ≤ 1 := le_of_not_gt hh
  have hgeom := geom_sum_mul_neg x (k+1)
  have hsum : (∑ i ∈ Finset.range (k+1), x^i) = -1 := by linear_combination hx
  rw [hsum] at hgeom
  have hpow : x ^ (k+1) = 2 - x := by linear_combination hgeom
  have hpowN : ‖(2 : ℂ) - x‖ ≤ 1 := by
    rw [← hpow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hnorm
  have hxr : x.re = 1 := by
    have h2 := Complex.re_le_norm ((2 : ℂ) - x)
    simp at h2
    have h3 := Complex.re_le_norm x
    linarith
  have hxSq : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
    have hhSq := Complex.normSq_eq_norm_sq x
    rw [Complex.normSq_apply] at hhSq
    nlinarith [norm_nonneg x]
  have hxi : x.im = 0 := by
    rw [hxr] at hxSq
    nlinarith
  have hx1 : x = 1 := Complex.ext hxr hxi
  have hr := congrArg Complex.re hx
  simp [hx1] at hr
  linarith [Nat.cast_nonneg (α := ℝ) (k+1)]

theorem irreducible_sum_one (k : ℕ) (hk : 2 ≤ k) :
    Irreducible ((∑ i ∈ Finset.range (k+1), X^i : ℚ[X]) + C (1 : ℚ)) := by
  let F : ℚ[X] := (∑ i ∈ Finset.range (k+1), X^i) + C 1
  have hks : k ≠ 0 := by omega
  have hc (j : ℕ) : F.coeff j = (if j < k+1 then 1 else 0) + (if j = 0 then 1 else 0) := by
    simp [F, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range, coeff_one]
  have hF0 : F.coeff 0 = 2 := by norm_num [hc]
  have hFk : F.coeff k = 1 := by simp [hc, hks]
  have hdeg : F.natDegree = k := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by simp [hFk])
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  have hF : F.Monic := by rw [Monic, leadingCoeff, hdeg, hFk]
  have hF1 : F ≠ 1 := by
    intro hf
    have h := congrArg (fun p : ℚ[X] => p.natDegree) hf
    exact hks (by simpa [hdeg] using h)
  change Irreducible F
  apply (irreducible_of_monic hF hF1).mpr
  intro f g hf hg hfg
  by_contra! hne
  have hr (U : ℚ[X]) (hu : U.Monic) (hd : U ∣ F) (hu1 : U ≠ 1) :
      2 ≤ |U.coeff 0| := by
    let V : ℂ[X] := U.map (algebraMap ℚ ℂ)
    have hV : V.Monic := hu.map _
    have hVs : V.Splits := IsAlgClosed.splits _
    have hVr : V.roots ≠ 0 := by
      intro hh
      have h0 : V.natDegree = 0 := by rw [hVs.natDegree_eq_card_roots, hh]; rfl
      have hU0 : U.natDegree = 0 := by
        rwa [show V.natDegree = U.natDegree from natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective U] at h0
      exact hu1 (hu.natDegree_eq_zero.mp hU0)
    have hnorm (x : ℂ) (hx : x ∈ V.roots) : 1 < ‖x‖ := by
      have hroot : V.eval x = 0 := (mem_roots hV.ne_zero).mp hx
      obtain ⟨R, hR⟩ := hd
      have hz : (F.map (algebraMap ℚ ℂ)).eval x = 0 := by rw [hR, Polynomial.map_mul, eval_mul, ← show V = U.map _ by rfl, hroot, zero_mul]
      apply one_lt_norm_of_geom_add_one_root k x
      simpa [F, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_add, eval_finsetSum, eval_pow, eval_X] using hz
    have hprod := one_lt_norm_multiset_prod V.roots hVr hnorm
    have hn : 1 < ‖V.coeff 0‖ := by
      simpa [hVs.coeff_zero_eq_prod_roots_of_monic hV, norm_mul, norm_pow] using hprod
    have hI : ∀ j, IsIntegral ℤ (F.coeff j) := by
      intro j
      rw [hc]
      split <;> split <;> simp [isIntegral_one, isIntegral_zero, IsIntegral.add]
    obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp (factor_integral F U hF hu hI hd 0)
    have ht' : (t : ℚ) = U.coeff 0 := ht
    have hv0 : V.coeff 0 = (t : ℂ) := by simp [V, ← ht']
    rw [hv0, Complex.norm_intCast, ← Int.cast_abs] at hn
    have hti : (1 : ℤ) < |t| := by exact_mod_cast hn
    rw [← ht', ← Int.cast_abs]
    exact_mod_cast (show (2 : ℤ) ≤ |t| by omega)
  have hf0 := hr f hf ⟨g, hfg.symm⟩ hne.1
  have hg0 := hr g hg ⟨f, by simpa [mul_comm] using hfg.symm⟩ hne.2
  have hc0 : (f.coeff 0) * (g.coeff 0) = 2 := by
    simpa [coeff_zero_eq_eval_zero] using (congrArg (fun p : ℚ[X] => p.coeff 0) hfg).trans hF0
  have hab : |f.coeff 0| * |g.coeff 0| = 2 := by rw [← abs_mul, hc0]; norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hf0) (sub_nonneg.mpr hg0)]

end Tuite
end

/-! ## Reversing factors and detecting sparse polynomials -/

section
open Polynomial Finset
open scoped BigOperators

namespace Tuite

noncomputable def flip {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ) (f : K[X]) : K[X] :=
  (f.reflect n).map σ.toRingHom

theorem flip_coeff {K : Type*} [CommRing K] (σ : K ≃+* K) (n i : ℕ) (f : K[X]) :
    (flip σ n f).coeff i = σ (f.coeff (revAt n i)) := by
  simp [flip, coeff_reflect]

theorem flip_flip {K : Type*} [CommRing K] (σ : K ≃+* K)
    (hσ : ∀ x : K, σ (σ x) = x) (n : ℕ) (f : K[X]) :
    flip σ n (flip σ n f) = f := by
  ext i
  rw [flip_coeff, flip_coeff, revAt_invol, hσ]

theorem flip_degree {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ) (f : K[X])
    (hf : f.natDegree ≤ n) : (flip σ n f).natDegree ≤ n := by
  apply (natDegree_map_le).trans
  exact natDegree_reflect_le.trans (max_le le_rfl hf)

theorem flip_mul {K : Type*} [CommRing K] (σ : K ≃+* K) (m n : ℕ) (f g : K[X])
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    flip σ (m+n) (f*g) = flip σ m f * flip σ n g := by
  rw [flip, reflect_mul f g hf hg, Polynomial.map_mul]
  rfl

theorem flip_map {K L : Type*} [CommRing K] [CommRing L]
    (σ : K ≃+* K) (τ : L ≃+* L) (φ : K →+* L)
    (h : ∀ x : K, φ (σ x) = τ (φ x)) (n : ℕ) (f : K[X]) :
    (flip σ n f).map φ = flip τ n (f.map φ) := by
  ext i
  simp [flip_coeff, coeff_map, h]

theorem flip_autocorr {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ) (f : K[X]) :
    (f * flip σ n f).coeff n =
      ∑ i ∈ range (n+1), f.coeff i * σ (f.coeff i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * (flip σ n f).coeff j)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  rw [flip_coeff, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self h]

theorem flip_top {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ) (f : K[X])
    (hf : f.natDegree ≤ n) :
    (f * flip σ n f).coeff (n+n) = f.coeff n * σ (f.coeff 0) := by
  rw [coeff_mul_add_eq_of_natDegree_le hf (flip_degree σ n f hf), flip_coeff,
    revAt_le le_rfl, Nat.sub_self]

theorem flip_next {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ) (hn : 1 ≤ n)
    (f : K[X]) (hf : f.natDegree ≤ n) :
    (f * flip σ n f).coeff (n+n-1) =
      f.coeff (n-1) * σ (f.coeff 0) + f.coeff n * σ (f.coeff 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * (flip σ n f).coeff j)]
  classical
  have hcard : {n-1,n} ⊆ range (n+n-1+1) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_range]
    omega
  rw [← sum_subset hcard (fun i hi hnmem => ?_)]
  · rw [sum_insert (by simp; omega), sum_singleton]
    congr 1
    · rw [show n+n-1-(n-1)=n by omega, flip_coeff, revAt_le le_rfl, Nat.sub_self]
    · rw [show n+n-1-n=n-1 by omega, flip_coeff, revAt_le (by omega),
        show n-(n-1)=1 by omega]
  · simp only [mem_insert, mem_singleton, not_or] at hnmem
    by_cases hn' : n < i
    · simp [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hn')]
    · have hgt : n < n+n-1-i := by omega
      simp [coeff_eq_zero_of_natDegree_lt ((flip_degree σ n f hf).trans_lt hgt)]


theorem flip_eval_one {K : Type*} [CommRing K] (σ : K ≃+* K) (n : ℕ)
    (f : K[X]) (hf : f.natDegree ≤ n) :
    (flip σ n f).eval 1 = σ (f.eval 1) := by
  letI := invertibleOne (α := K)
  have h := eval₂_reflect_mul_pow (RingHom.id K) (1 : K) n f hf
  have hh : (f.reflect n).eval 1 = f.eval 1 := by
    simpa only [invOf_one, one_pow, mul_one, eval₂_id] using h
  simp [flip, eval_map, eval₂_at_one, hh]

/-- Opposite diagonals give exactly the squared Euclidean coefficient mass. -/
theorem flip_energy (n : ℕ) (f : ℂ[X]) :
    ((f * flip (starRingAut : ℂ ≃+* ℂ) n f).coeff n).re =
      ∑ i ∈ range (n+1), ‖f.coeff i‖ ^ 2 := by
  rw [flip_autocorr]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  change (f.coeff i * (starRingEnd ℂ) (f.coeff i)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem two_inner_small (n : ℕ) (f : ℂ[X]) (r : ℝ)
    (hr₀ : 0 < r) (hr₂ : r < 2)
    (htop : ‖f.coeff n‖ * ‖f.coeff 0‖ = r)
    (hmass : ∑ k ∈ range (n+1), ‖f.coeff k‖ ^ 2 = 2+r^2)
    {i j : ℕ} (hi₀ : 0 < i) (hi : i < n) (hj₀ : 0 < j) (hj : j < n) (hij : i ≠ j) :
    ‖f.coeff i * f.coeff j‖ < 1 := by
  classical
  have hs : ({i,j,n,0} : Finset ℕ) ⊆ range (n+1) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_range]
    omega
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f := fun k => ‖f.coeff k‖ ^ 2) (fun _ _ _ => sq_nonneg _)
  have h1 : i ∉ ({j,n,0} : Finset ℕ) := by simp; omega
  have h2 : j ∉ ({n,0} : Finset ℕ) := by simp; omega
  have h3 : n ∉ ({0} : Finset ℕ) := by simp; omega
  rw [sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton, hmass] at h
  rw [Complex.norm_mul]
  have hp : r*(2-r) > 0 := mul_pos hr₀ (sub_pos.mpr hr₂)
  nlinarith [sq_nonneg (‖f.coeff n‖ - ‖f.coeff 0‖),
    sq_nonneg (‖f.coeff i‖ - ‖f.coeff j‖)]


noncomputable def tri {K : Type*} [CommRing K] (n : ℕ) (z : K) : K[X] :=
  X^n + C z * X - C (1+z)

theorem tri_degree {K : Type*} [Field K] (n : ℕ) (z : K) (hn : 2 ≤ n) :
    (tri n z).natDegree ≤ n := by
  unfold tri
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by simp)
  · simp
  · exact natDegree_mul_le.trans (by simp; omega)

theorem tri_coeff {K : Type*} [CommRing K] (n i : ℕ) (z : K) :
    (tri n z).coeff i = (if i=n then 1 else 0) +
      (if i=1 then z else 0) - (if i=0 then 1+z else 0) := by
  rw [tri, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  by_cases e : i=1 <;> simp [e, Ne.symm]

theorem flip_tri {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (z : K) (hn : 2 ≤ n) :
    flip σ n (tri n z) = 1 + C (σ z) * X^(n-1) - C (1+σ z) * X^n := by
  have h : revAt n 1 = n-1 := revAt_le (by omega)
  have h' : revAt n n = 0 := by rw [revAt_le le_rfl, Nat.sub_self]
  unfold flip tri
  rw [reflect_sub, reflect_add, reflect_monomial, ← pow_one (Polynomial.X : K[X]),
    reflect_C_mul_X_pow, reflect_C, h, h', pow_zero]
  simp

theorem tri_autocorr_top {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (z : K) (hn : 3 ≤ n) :
    (tri n z * flip σ n (tri n z)).coeff (n+n) = σ (-(1+z)) := by
  rw [flip_top σ n _ (tri_degree n z (by omega)), tri_coeff, tri_coeff]
  simp [show n ≠ 1 by omega, show n ≠ 0 by omega, show 0 ≠ n by omega]

theorem tri_autocorr_next {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (z : K) (hn : 3 ≤ n) :
    (tri n z * flip σ n (tri n z)).coeff (n+n-1) = σ z := by
  rw [flip_next σ n (by omega) _ (tri_degree n z (by omega))]
  simp only [tri_coeff]
  simp [show n-1 ≠ n by omega, show n-1 ≠ 1 by omega, show n-1 ≠ 0 by omega,
    show n ≠ 1 by omega, show n ≠ 0 by omega, show 0 ≠ n by omega, show 1 ≠ n by omega]

theorem tri_energy (n : ℕ) (z : ℂ) (hn : 3 ≤ n) (hz : ‖z‖ = 1) :
    ((tri n z * flip (starRingAut : ℂ ≃+* ℂ) n (tri n z)).coeff n).re =
      2 + ‖1+z‖^2 := by
  rw [flip_energy]
  classical
  have hs : ({0,1,n} : Finset ℕ) ⊆ range (n+1) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_range]
    omega
  rw [← sum_subset hs (fun i _ hi => ?_)]
  · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
    simp [tri_coeff, show 0 ≠ n by omega, show 1 ≠ n by omega, show n ≠ 1 by omega,
      show n ≠ 0 by omega, hz]
    rw [show (-z + -1 : ℂ) = -(1+z) by ring, norm_neg]
    ring
  · simp only [mem_insert, mem_singleton, not_or] at hi
    simp [tri_coeff, hi.1, hi.2.1, hi.2.2]


theorem sparse_tri_scalar {K : Type*} [Field K] (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (n : ℕ) (hn : 3 ≤ n) (z : K) (hz' : 1+z ≠ 0)
    (g : K[X]) (hd : g.natDegree ≤ n) (he : g.eval 1 = 0)
    (hs : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ n → g.coeff i = 0)
    (h : g * flip σ n g = tri n z * flip σ n (tri n z)) :
    ∃ a : K, a ≠ 0 ∧ g = C a * tri n z := by
  have hv := congrArg (fun p : K[X] => p.coeff (n+n)) h
  have hw := congrArg (fun p : K[X] => p.coeff (n+n-1)) h
  change (g * flip σ n g).coeff (n+n) = _ at hv
  change (g * flip σ n g).coeff (n+n-1) = _ at hw
  rw [flip_top σ n g hd, tri_autocorr_top σ n z hn] at hv
  rw [flip_next σ n (by omega) g hd, tri_autocorr_next σ n z hn,
    hs (n-1) (by omega) (by omega) (by omega), zero_mul, zero_add] at hw
  have hgn : g.coeff n ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hv
    exact ((_root_.map_ne_zero σ).mpr (neg_ne_zero.mpr hz')) hv.symm
  let a := (σ (g.coeff n))⁻¹
  have ha : a ≠ 0 := inv_ne_zero ((_root_.map_ne_zero σ).mpr hgn)
  have h₀ : g.coeff 0 = a * (-(1+z)) := by
    have hh := congrArg σ hv
    change σ (g.coeff n * σ (g.coeff 0)) = σ (σ (-(1+z))) at hh
    rw [map_mul, hσ, hσ] at hh
    rw [← hh, show a = (σ (g.coeff n))⁻¹ by rfl, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero σ).mpr hgn), one_mul]
  have h₁ : g.coeff 1 = a * z := by
    have hh := congrArg σ hw
    change σ (g.coeff n * σ (g.coeff 1)) = σ (σ z) at hh
    rw [map_mul, hσ, hσ] at hh
    rw [← hh, show a = (σ (g.coeff n))⁻¹ by rfl, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero σ).mpr hgn), one_mul]
  have hrepr : g = C (g.coeff n)*X^n + C (g.coeff 1)*X + C (g.coeff 0) := by
    ext i
    by_cases h0 : i=0
    · subst i; simp [coeff_X_pow, show 0 ≠ n by omega]
    by_cases h1 : i=1
    · subst i; simp [coeff_X_pow, show 1 ≠ n by omega]
    by_cases ht : i=n
    · subst i; simp [coeff_X_pow, coeff_X, coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
    rw [hs i h0 h1 ht]
    simp [coeff_X_pow, coeff_X, coeff_C, h0, h1, Ne.symm h1, ht]
  rw [hrepr] at he
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at he
  rw [h₀, h₁] at he
  have ht : g.coeff n = a := by linear_combination he
  refine ⟨a, ha, ?_⟩
  conv_lhs => rw [hrepr]
  rw [h₀, h₁, ht]
  simp only [tri, map_mul, map_neg, mul_sub, mul_add, ← mul_assoc]
  ring


theorem sparse_tri_or_flip {K : Type*} [Field K] (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (n : ℕ) (hn : 3 ≤ n) (z : K) (hz' : 1+z ≠ 0) (hz : z ≠ 0)
    (g : K[X]) (hd : g.natDegree ≤ n) (he : g.eval 1 = 0)
    (hs : ∀ i j : ℕ, 0 < i → i < n → 0 < j → j < n → i ≠ j →
      g.coeff i = 0 ∨ g.coeff j = 0)
    (h : g * flip σ n g = tri n z * flip σ n (tri n z)) :
    (∃ a : K, a ≠ 0 ∧ g = C a * tri n z) ∨
      (∃ a : K, a ≠ 0 ∧ flip σ n g = C a * tri n z) := by
  by_cases h₁ : g.coeff 1 = 0
  · right
    have hlast : g.coeff (n-1) ≠ 0 := by
      intro hzlast
      have hh := congrArg (fun p : K[X] => p.coeff (n+n-1)) h
      change (g * flip σ n g).coeff (n+n-1) = _ at hh
      rw [flip_next σ n (by omega) g hd, tri_autocorr_next σ n z hn, h₁, hzlast] at hh
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hh
      exact ((_root_.map_ne_zero σ).mpr hz) hh.symm
    apply sparse_tri_scalar σ hσ n hn z hz' _ (flip_degree σ n g hd) (by simp [flip_eval_one, hd, he])
    · intro i h0 h1 hi
      rw [flip_coeff]
      by_cases hgt : n < i
      · rw [revAt_eq_self_of_lt hgt, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hgt), map_zero]
      · rw [revAt_le (by omega)]
        rw [(hs (n-1) (n-i) (by omega) (by omega) (by omega) (by omega) (by omega)).resolve_left hlast, map_zero]
    · rw [flip_flip σ hσ, mul_comm]
      exact h
  · left
    apply sparse_tri_scalar σ hσ n hn z hz' g hd he _ h
    intro i h0 h1 hi
    by_cases hgt : n < i
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hgt)
    · exact (hs 1 i (by decide) (by omega) (by omega) (by omega) (Ne.symm h1)).resolve_left h₁

theorem tri_geom {K : Type*} [CommRing K] (n : ℕ) (z : K) :
    tri n z = (X-1) * ((∑ i ∈ range n, (X : K[X])^i) + C z) := by
  unfold tri
  rw [mul_add, mul_comm (X-1), geom_sum_mul]
  simp
  ring

end Tuite
end

/-! ## The nonreal phase factor theorem -/

section
open Polynomial Finset
open scoped BigOperators

namespace Tuite

theorem unit_add_lt_two (z : ℂ) (h : ‖z‖ = 1) (hz : z ≠ 1) : ‖1+z‖ < 2 := by
  have hs : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  have hp : 0 < Complex.normSq (1-z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hsum : Complex.normSq (1+z) + Complex.normSq (1-z) = 4 := by
    rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_add]
    simp [hs]
    ring
  rw [Complex.normSq_eq_norm_sq (1+z)] at hsum
  nlinarith [norm_nonneg (1+z)]

theorem flip_field_sparse (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (z : K) (hn : ∃ m : ℕ, 0 < m ∧ z^m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) (h1 : z ≠ 1) (hm : z ≠ -1)
    (n : ℕ) (hN : 3 ≤ n) (g : K[X])
    (hI : ∀ i : ℕ, IsIntegral ℤ (g.coeff i))
    (hgd : g.natDegree ≤ n)
    (h : g * flip (conjK K z hn hz) n g = tri n z * flip (conjK K z hn hz) n (tri n z))
    (i j : ℕ) (hi₀ : 0 < i) (hi : i < n) (hj₀ : 0 < j) (hj : j < n) (hij : i ≠ j) :
    g.coeff i = 0 ∨ g.coeff j = 0 := by
  classical
  apply mul_eq_zero.mp
  apply integral_eq_zero_of_norm_lt_one K ((hI i).mul (hI j))
  intro φ
  let σ := conjK K z hn hz
  let gc := g.map φ
  let w := φ z
  have hc : ∀ a : K, φ (σ a) = (starRingAut : ℂ ≃+* ℂ) (φ a) := conjK_emb K z hn hz φ
  have hw₁ : ‖w‖ = 1 := by
    obtain ⟨m, hm0, hpow⟩ := hn
    apply Complex.norm_eq_one_of_pow_eq_one (n := m) _ (by omega)
    change φ z ^ m = 1
    rw [← map_pow, hpow, map_one]
  have hp : (tri n z).map φ = tri n w := by simp [tri, w]
  have hh := congrArg (Polynomial.map φ) h
  change (g * flip σ n g).map φ = (tri n z * flip σ n (tri n z)).map φ at hh
  rw [Polynomial.map_mul, Polynomial.map_mul, flip_map σ _ φ hc, flip_map σ _ φ hc, hp] at hh
  change gc * flip (starRingAut : ℂ ≃+* ℂ) n gc = tri n w * flip (starRingAut : ℂ ≃+* ℂ) n (tri n w) at hh
  have ht := congrArg (fun p : ℂ[X] => p.coeff (n+n)) hh
  change (gc * flip (starRingAut : ℂ ≃+* ℂ) n gc).coeff (n+n) = _ at ht
  rw [flip_top _ _ _ (natDegree_map_le.trans hgd), tri_autocorr_top _ n w hN] at ht
  have ht' := congrArg norm ht
  have ht'' : ‖gc.coeff n‖ * ‖gc.coeff 0‖ = ‖1+w‖ := by
    simpa only [norm_mul, starRingAut_apply, norm_star, norm_neg] using ht'
  have he := congrArg (fun p : ℂ[X] => (p.coeff n).re) hh
  change ((gc * flip (starRingAut : ℂ ≃+* ℂ) n gc).coeff n).re = _ at he
  rw [flip_energy, tri_energy n w hN hw₁] at he
  have hw_ne1 : w ≠ 1 := by
    intro hw
    apply h1 (φ.injective (by simpa [w] using hw))
  have hw_ne_neg1 : w ≠ -1 := by
    intro hw
    apply hm (φ.injective (by simpa [w] using hw))
  have hplus : 1+w ≠ 0 := fun e => hw_ne_neg1 (eq_neg_of_add_eq_zero_right e)
  simpa [gc, coeff_map] using
    two_inner_small n gc ‖1+w‖ (norm_pos_iff.mpr hplus) (unit_add_lt_two w hw₁ hw_ne1) ht'' he
      hi₀ hi hj₀ hj hij

theorem flip_tri_common {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (hn : 3 ≤ n)
    (z : K) (hz : z ≠ 0) (hσz : σ z = z⁻¹) (hp : 1+z ≠ 0)
    (D : K[X]) (hD : D ∣ tri n z) (hDf : D ∣ flip σ n (tri n z)) :
    D ∣ (X-1) * (X - C z⁻¹) := by
  have hi : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have hpoly : C (1+z) * ((X-1) * (X - C z⁻¹)) =
      X * flip σ n (tri n z) - (C z⁻¹ - C (1+z⁻¹)*X) * tri n z := by
    rw [flip_tri σ n z (by omega), hσz, tri]
    have hx : (X : K[X]) * X^(n-1) = X^n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp only [map_add, map_one] at *
    have hh : C z⁻¹ * C z = (1 : K[X]) := by rw [← map_mul, hi, map_one]
    linear_combination (X - X^2) * hh - C z⁻¹ * hx
  have hh : D ∣ C (1+z) * ((X-1) * (X - C z⁻¹)) := hpoly ▸
    dvd_sub (dvd_mul_of_dvd_right hDf _) (dvd_mul_of_dvd_right hD _)
  obtain ⟨Q, hQ⟩ := hh
  refine ⟨C ((1+z)⁻¹) * Q, ?_⟩
  have heq := congrArg (fun f : K[X] => C ((1+z)⁻¹) * f) hQ
  change C ((1+z)⁻¹) * (C (1+z) * _) = _ at heq
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp, map_one, one_mul] at heq
  simpa [mul_left_comm] using heq


theorem flip_factors (k : ℕ) (hk : 2 ≤ k) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (z : K) (hn : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (hz : K = IntermediateField.adjoin ℚ {(z : ℂ)}) (h1 : z ≠ 1) (hm : z ≠ -1)
    (U : K[X]) (hU : U.Monic) (hu : U ≠ 1)
    (hd : U ∣ ((∑ i ∈ range (k+1), X^i) + C z)) :
    U = ((∑ i ∈ range (k+1), X^i) + C z) ∨
    U = X - C z⁻¹ ∨ U * (X - C z⁻¹) = ((∑ i ∈ range (k+1), X^i) + C z) := by
  classical
  let n := k+1
  have hN : 3 ≤ n := by omega
  let f : K[X] := (∑ i ∈ range n, X^i) + C z
  let F : K[X] := tri n z
  let σ := conjK K z hn hz
  have hσ : Function.Involutive σ := conjK_involutive K z hn hz
  have hz0 : z ≠ 0 := by
    obtain ⟨m, hm, hp⟩ := hn
    intro e
    simp [e, Nat.ne_of_gt hm] at hp
  have hzp : 1+z ≠ 0 := fun e => hm (eq_neg_of_add_eq_zero_right e)
  have hFdeg : F.natDegree ≤ n := tri_degree n z (by omega)
  have hFn : F.coeff n = 1 := by
    simp [F, tri_coeff, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hFdeg' : F.natDegree = n := le_antisymm hFdeg (le_natDegree_of_ne_zero (by simp [hFn]))
  have hFm : F.Monic := by
    change F.leadingCoeff = 1
    simpa [leadingCoeff, hFdeg'] using hFn
  have hFf : F = (X-1) * f := tri_geom n z
  have hlin : (X-1 : K[X]).Monic := by simpa using monic_X_sub_C (1 : K)
  have hf : f.Monic := hlin.of_mul_monic_left (hFf ▸ hFm)
  obtain ⟨Q, hQ⟩ := hd
  change f = U*Q at hQ
  have hQm : Q.Monic := hU.of_mul_monic_left (hQ ▸ hf)
  let V : K[X] := (X-1)*Q
  have hVm : V.Monic := hlin.mul hQm
  have hFUV : F = U*V := by rw [hFf, hQ]; dsimp [V]; ring
  let u := U.natDegree
  let v := V.natDegree
  have huv : u+v = n := by
    rw [← hFdeg', hFUV, natDegree_mul hU.ne_zero hVm.ne_zero]
  let g : K[X] := U * flip σ v V
  have hgd : g.natDegree ≤ n := by
    rw [← huv]
    exact natDegree_mul_le.trans (Nat.add_le_add_left (flip_degree σ v V le_rfl) u)
  have hgf : flip σ n g = flip σ u U * V := by
    rw [← huv, show g = U * flip σ v V by rfl,
      flip_mul σ u v U _ le_rfl (flip_degree σ v V le_rfl), flip_flip σ hσ]
  have hFf' : flip σ n F = flip σ u U * flip σ v V := by
    rw [← huv, hFUV, flip_mul σ u v U V le_rfl le_rfl]
  have hcorr : g * flip σ n g = F * flip σ n F := by
    rw [hgf, hFf', hFUV]; dsimp [g]; ring
  have he : g.eval 1 = 0 := by
    simp [g, flip_eval_one, V, show V.natDegree ≤ v from le_rfl]
  have hI : ∀ i : ℕ, IsIntegral ℤ (F.coeff i) := by
    have hzI : IsIntegral ℤ z := by
      obtain ⟨m, hm0, hp⟩ := hn
      exact IsIntegral.of_pow hm0 (hp ▸ isIntegral_one)
    intro i
    rw [show F = tri n z by rfl, tri_coeff]
    have hA : IsIntegral ℤ (if i = n then (1 : K) else 0) := by
      split
      · exact isIntegral_one
      · exact isIntegral_zero
    have hB : IsIntegral ℤ (if i = 1 then z else 0) := by
      split
      · exact hzI
      · exact isIntegral_zero
    have hC : IsIntegral ℤ (if i = 0 then (1+z) else 0) := by
      split
      · exact isIntegral_one.add hzI
      · exact isIntegral_zero
    exact (hA.add hB).sub hC
  have hUI := factor_integral F U hFm hU hI (show U ∣ F from ⟨V,hFUV⟩)
  have hVI := factor_integral F V hFm hVm hI (show V ∣ F from ⟨U,by rw [hFUV,mul_comm]⟩)
  have hgI : ∀ i : ℕ, IsIntegral ℤ (g.coeff i) := by
    intro i
    rw [show g = U * flip σ v V by rfl, coeff_mul]
    apply IsIntegral.sum _
    intro ij _
    rw [flip_coeff]
    exact (hUI _).mul ((hVI _).map σ.toRingHom.toIntAlgHom)
  have hsp := flip_field_sparse K z hn hz h1 hm n hN g hgI hgd hcorr
  have hsc := sparse_tri_or_flip σ hσ n hN z hzp hz0 g hgd he hsp hcorr
  have hσz : σ z = z⁻¹ := by
    apply Subtype.ext
    change star (z : ℂ) = ((z⁻¹ : K) : ℂ)
    have hnz : ‖(z : ℂ)‖ = 1 := by
      obtain ⟨m,hm,heq⟩ := hn
      apply Complex.norm_eq_one_of_pow_eq_one (n:=m) _ hm.ne'
      exact_mod_cast heq
    rw [IntermediateField.coe_inv]
    have h := Complex.mul_conj' (z : ℂ)
    rw [hnz] at h
    simp at h
    exact (eq_inv_of_mul_eq_one_right h)
  have hl : (X-C z⁻¹ : K[X]).Monic := monic_X_sub_C _
  have mono_linear (D : K[X]) (hDm : D.Monic) (hD : D ∣ X - C z⁻¹) :
      D = 1 ∨ D = X - C z⁻¹ := by
    by_cases h0 : D.natDegree = 0
    · exact Or.inl (hDm.natDegree_eq_zero.mp h0)
    · right
      symm
      apply eq_of_monic_of_dvd_of_natDegree_le hDm hl hD
      rw [natDegree_X_sub_C]
      omega
  have hf1 : f.eval 1 ≠ 0 := by
    have heval : f.eval 1 = (n : K) + z := by simp [f]
    rw [heval]
    intro heq
    have hv : z = -(n : K) := eq_neg_of_add_eq_zero_right heq
    have hnz : ‖(z : ℂ)‖ = 1 := by
      obtain ⟨m,hm,heq⟩ := hn
      apply Complex.norm_eq_one_of_pow_eq_one (n:=m) _ hm.ne'
      exact_mod_cast heq
    have heq' : (z : ℂ) = -(n : ℂ) := by exact_mod_cast hv
    rw [heq', norm_neg, Complex.norm_natCast] at hnz
    norm_cast at hnz
    omega
  rcases hsc with ⟨a,ha,hga⟩ | ⟨a,ha,hga⟩
  · change U * flip σ v V = C a * F at hga
    rw [hFUV, mul_left_comm] at hga
    have hVV : flip σ v V = C a * V := mul_left_cancel₀ hU.ne_zero hga
    have hdV : V ∣ flip σ n F := by
      rw [hFf',hVV]
      exact ⟨flip σ u U * C a, by ring⟩
    have hdVF : V ∣ F := ⟨U,by rw [hFUV,mul_comm]⟩
    have hh := flip_tri_common σ n hN z hz0 hσz hzp V hdVF hdV
    change (X-1)*Q ∣ (X-1)*(X-C z⁻¹) at hh
    have hQL := (dvd_cancel_left_mem_nonZeroDivisors hlin.mem_nonZeroDivisors).mp hh
    rcases mono_linear Q hQm hQL with rfl | e
    · left; simpa using hQ.symm
    · exact Or.inr (Or.inr (e ▸ hQ.symm))
  · change flip σ n g = C a * F at hga
    rw [hgf,hFUV] at hga
    have hUU : flip σ u U = C a * U := mul_right_cancel₀ hVm.ne_zero (by simpa [mul_assoc] using hga)
    have hdU : U ∣ flip σ n F := by
      rw [hFf',hUU]
      exact ⟨C a * flip σ v V, by ring⟩
    have hh := flip_tri_common σ n hN z hz0 hσz hzp U ⟨V,hFUV⟩ hdU
    have hcop : IsCoprime (X-1 : K[X]) U := by
      apply ((show Irreducible (X-1 : K[X]) by simpa using irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd).mpr
      intro hu1
      have e := dvd_trans hu1 (show U ∣ f from ⟨Q,hQ⟩)
      apply hf1
      exact (dvd_iff_isRoot.mp (by simpa [f] using e : (X-C 1) ∣ f))
    exact Or.inr (Or.inl ((mono_linear U hU (hcop.symm.dvd_of_dvd_mul_left hh)).resolve_left hu))

end Tuite
end

/-! ## Rational multiplicities and packets -/

section
open Finset Polynomial
namespace Tuite
noncomputable section
open scoped Classical

def ph (k : ℕ) (a : ℂ) : ℂ := -(∑ i ∈ range (k+1), a^i)

def fz {K : Type*} [Field K] (k : ℕ) (z : K) : K[X] :=
  (∑ i ∈ range (k+1), X^i) + C z

def part (k : ℕ) (z : ℂ) (s : Multiset ℂ) : Multiset ℂ :=
  s.filter (fun x => ph k x = z)

def ps (s : Multiset ℂ) (j : ℕ) : ℂ := (s.map (fun x => x ^ j)).sum

def pat (k : ℕ) (j : ℕ) : ℂ := if j=0 then k else -1

def Packet (k : ℕ) (z : ℂ) (s : Multiset ℂ) : Prop :=
  ∃ u v : ℤ, (v = 0 ∨ z^(k+2) = 1 ∧ z ≠ 1) ∧
    ∀ j : ℕ, j < k → ps s j = (u : ℂ) * pat k j + (v : ℂ) * (z⁻¹) ^ j

theorem ps_add (s t : Multiset ℂ) (j : ℕ) : ps (s+t) j = ps s j + ps t j := by
  simp [ps]

theorem packet_add {k : ℕ} {z : ℂ} {s t : Multiset ℂ}
    (h : Packet k z s) (ht : Packet k z t) : Packet k z (s+t) := by
  obtain ⟨u,v,hv,h1⟩ := h
  obtain ⟨u',v',hv',h2⟩ := ht
  refine ⟨u+u',v+v',?_,fun j hj => ?_⟩
  · rcases hv with h|h
    · rw [h,zero_add]; exact hv'
    · exact Or.inr h
  · rw [ps_add,h1 j hj,h2 j hj,Int.cast_add,Int.cast_add]
    ring

theorem fz_map {K : Type*} [Field K] {F : Type*} [Field F] (k : ℕ)
    (f : K →+* F) (z : K) : (fz k z).map f = fz k (f z) := by
  simp [fz,Polynomial.map_sum]

theorem ph_iff {a z : ℂ} (k : ℕ) : ph k a = z ↔ (fz k z).IsRoot a := by
  rw [ph,neg_eq_iff_add_eq_zero,IsRoot.def]
  simp [fz,eval_finsetSum,add_comm]

theorem fz_inv_root {z : ℂ} (k : ℕ) (hz : z ≠ 0)
    (h : (fz k z).IsRoot z⁻¹) : z^(k+2) = 1 ∧ z ≠ 1 := by
  have h' : (∑ i ∈ range (k+1), (z⁻¹)^i) = -z := by
    simpa [ph,neg_eq_iff_eq_neg] using (ph_iff k).mpr h
  have he := geom_sum_mul (z⁻¹) (k+1)
  rw [h',neg_mul,mul_sub,mul_inv_cancel₀ hz,mul_one] at he
  have hi : (z⁻¹)^(k+1) = z := by linear_combination -he
  rw [inv_pow] at hi
  have hq := inv_mul_cancel₀ (pow_ne_zero (k+1) hz)
  rw [hi] at hq
  refine ⟨by simpa [pow_succ,mul_comm] using hq, ?_⟩
  rintro rfl
  have hbad : ((k : ℂ) + 1) = -1 := by simpa using h'
  have hfalse : (k : ℝ) + 1 = -1 := by simpa using congrArg Complex.re hbad
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem packet_irred {K : Type} [Field K] [Algebra K ℂ]
    (k : ℕ) (z : K) (zz : ℂ) (he : algebraMap K ℂ z = zz) (hz : zz ≠ 0)
    (U : K[X]) (hu : U.Monic)
    (hkind : U = fz k z ∨ U = X - C z⁻¹ ∨ U * (X - C z⁻¹) = fz k z)
    (hdiv : U ∣ fz k z)
    (hpows : ∀ j : ℕ, j < k → ps (fz k zz).roots j = pat k j) :
    Packet k zz (U.map (algebraMap K ℂ)).roots := by
  have hd : U.map (algebraMap K ℂ) ∣ fz k zz := by
    simpa [fz_map,he] using Polynomial.map_dvd (algebraMap K ℂ) hdiv
  rcases hkind with h|h|h
  · rw [h,fz_map,he]
    exact ⟨1,0,Or.inl rfl,fun j hj => by simp [hpows j hj]⟩
  · rw [h,Polynomial.map_sub,map_X,map_C,map_inv₀,he] at hd ⊢
    exact ⟨0,1,Or.inr (fz_inv_root k hz (dvd_iff_isRoot.mp hd)),
      fun j _ => by simp [ps]⟩
  · have heq := congrArg (fun F : K[X] => F.map (algebraMap K ℂ)) h
    simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_inv₀,fz_map,he] at heq
    have hr : (fz k zz).IsRoot zz⁻¹ := dvd_iff_isRoot.mp (by rw [← heq]; exact dvd_mul_left _ _)
    refine ⟨1,-1,Or.inr (fz_inv_root k hz hr), fun j hj => ?_⟩
    have hq := hpows j hj
    rw [←heq,Polynomial.roots_mul (mul_ne_zero (Polynomial.map_ne_zero hu.ne_zero)
      (X_sub_C_ne_zero _)),ps_add,roots_X_sub_C] at hq
    have hsing : ps ({zz⁻¹} : Multiset ℂ) j = (zz⁻¹)^j := by simp [ps]
    rw [hsing] at hq
    simp only [Int.cast_one,Int.cast_neg,one_mul,neg_mul]
    linear_combination hq

theorem all_packets {K : Type} [Field K] [Algebra K ℂ] (k : ℕ)
    (z : K) (zz : ℂ) (he : algebraMap K ℂ z = zz) (hz : zz ≠ 0)
    (hkind : ∀ U : K[X], U.Monic → U ≠ 1 → U ∣ fz k z →
      U = fz k z ∨ U = X - C z⁻¹ ∨ U * (X - C z⁻¹) = fz k z)
    (hpows : ∀ j : ℕ, j < k → ps (fz k zz).roots j = pat k j)
    (P : K[X]) (hm : P.Monic) :
    Packet k zz (part k zz (P.map (algebraMap K ℂ)).roots) := by
  by_cases hh : ∃ a ∈ (P.map (algebraMap K ℂ)).roots, ph k a = zz
  · obtain ⟨a,ha,haz⟩ := hh
    have hap : aeval a P = 0 := by
      rw [aeval_def]; exact (Polynomial.mem_roots_map hm.ne_zero).mp ha
    have haf : aeval a (fz k z) = 0 := by
      rw [aeval_def,eval₂_eq_eval_map,fz_map,he]
      exact (ph_iff k).mp haz
    have hia : IsIntegral K a := ⟨P,hm,hap⟩
    let U := minpoly K a
    have hu : U.Monic := minpoly.monic hia
    have hud : U ∣ fz k z := minpoly.dvd K a haf
    have hn : 0 < U.natDegree := minpoly.natDegree_pos hia
    have hne : U ≠ 1 := minpoly.ne_one K a
    obtain ⟨Q,hQ⟩ := minpoly.dvd K a hap
    change P = U * Q at hQ
    have hmq : Q.Monic := hu.of_mul_monic_left (hQ ▸ hm)
    have hlt : Q.natDegree < P.natDegree := by
      rw [hQ, natDegree_mul hu.ne_zero hmq.ne_zero]
      omega
    have hsub := all_packets k z zz he hz hkind hpows Q hmq
    have hp0 := packet_irred k z zz he hz U hu (hkind U hu hne hud) hud hpows
    have hfil : part k zz (U.map (algebraMap K ℂ)).roots = (U.map (algebraMap K ℂ)).roots := by
      apply Multiset.filter_eq_self.mpr
      intro a' ha'
      have ha'' := (Polynomial.mem_roots_map hu.ne_zero).mp ha'
      apply (ph_iff k).mpr
      rw [←he,←fz_map,IsRoot.def,eval_map]
      obtain ⟨R,hr⟩ := hud
      rw [hr,eval₂_mul,ha'',zero_mul]
    rw [hQ,Polynomial.map_mul,Polynomial.roots_mul (mul_ne_zero
      (Polynomial.map_ne_zero hu.ne_zero) (Polynomial.map_ne_zero hmq.ne_zero))]
    unfold part
    rw [Multiset.filter_add]
    unfold part at hfil
    rw [hfil]
    exact packet_add hp0 hsub
  · have hem : part k zz (P.map (algebraMap K ℂ)).roots = 0 := by
      apply Multiset.filter_eq_nil.mpr
      exact fun a ha hz => hh ⟨a,ha,hz⟩
    rw [hem]
    exact ⟨0,0,Or.inl rfl,fun j _ => by simp [ps]⟩
termination_by P.natDegree
decreasing_by exact hlt


def FlipClass (k : ℕ) : Prop :=
 ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (z : K)
    (_ : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (_ : K = IntermediateField.adjoin ℚ {(z : ℂ)})
    (_ : z ≠ 1) (_ : z ≠ -1) (U : K[X]) (_ : U.Monic) (_ : U ≠ 1)
    (_ : U ∣ fz k z), U = fz k z ∨ U = X - C z⁻¹ ∨ U * (X - C z⁻¹) = fz k z

theorem rational_packet (k : ℕ) (hflip : FlipClass k)
    (h1 : Irreducible (fz k (1 : ℚ)))
    (hpow : ∀ z : ℂ, ∀ j : ℕ, 0 < j → j < k → ps (fz k z).roots j = -1)
    (hcard : ∀ z : ℂ, (fz k z).roots.card = k)
    (P : ℚ[X]) (hm : P.Monic)
    (z : ℂ) (hr : ∃ m : ℕ, 0 < m ∧ z^m=1) (hn : z ≠ -1) :
    Packet k z (part k z (P.map (algebraMap ℚ ℂ)).roots) := by
  have hp (j : ℕ) (hj : j < k) : ps (fz k z).roots j = pat k j := by
    rcases eq_or_ne j 0 with rfl|h
    · simp [ps,pat,hcard]
    · rw [hpow z j (Nat.pos_of_ne_zero h) hj]; simp [pat,h]
  obtain ⟨m,hm',ht⟩ := hr
  have h0 : z ≠ 0 := fun h => by rw [h,zero_pow hm'.ne'] at ht; exact zero_ne_one ht
  by_cases h : z = 1
  · apply all_packets k (1 : ℚ) z (by simp [h]) h0 _ hp P hm
    intro U hU hu hv
    left
    obtain ⟨Q,hQ⟩ := hv
    have hqm : (fz k (1 : ℚ)).Monic := by
      have ht1 : 0 < (fz k (1 : ℚ)).degree := h1.degree_pos
      apply Monic.add_of_left (monic_geom_sum_X (by omega))
      by_contra! ht2
      exact (not_le.mpr ht1) ((degree_add_le _ _).trans
        (max_le (ht2.trans degree_C_le) degree_C_le))
    have hqu : IsUnit Q := (h1.2 hQ).resolve_left (fun hh => hu (hU.eq_one_of_isUnit hh))
    have hq1 : Q = 1 := (hU.of_mul_monic_left (hQ ▸ hqm)).eq_one_of_isUnit hqu
    rw [hQ,hq1,mul_one]
  · let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    have hzint : IsIntegral ℚ z :=
      ⟨X^m - C 1,monic_X_pow_sub_C _ hm'.ne',by simp [ht]⟩
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzint
    let c : K := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
    have hc : algebraMap K ℂ c = z := rfl
    have hc1 : c ≠ 1 := fun h' => h (by rw [← hc,h',map_one])
    have hcn : c ≠ -1 := fun h' => hn (by rw [← hc,h',map_neg,map_one])
    have hcm : c^m = 1 := by
      apply (algebraMap K ℂ).injective
      rw [map_pow,hc,ht,map_one]
    have hs := all_packets k c z hc h0
      (hflip K c ⟨m,hm',hcm⟩ rfl hc1 hcn) hp
      (P.map (algebraMap ℚ K)) (hm.map _)
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq ℚ K ℂ] at hs
    exact hs

end
end Tuite
end

/-! ## The joint spectrum -/

section
open Polynomial Matrix
open scoped BigOperators

namespace Tuite
noncomputable section

private def phPoly (k : ℕ) : ℂ[X] := -(∑ i ∈ Finset.range (k+1), X^i)

private theorem eval_phPoly (k : ℕ) (a : ℂ) : (phPoly k).eval a = ph k a := by
  simp [phPoly, ph, Polynomial.eval_finsetSum]

private theorem map_eq_aeval {N k : ℕ} (X Y : Matrix (Fin N) (Fin N) ℚ)
    (hXY : Y = -(∑ i ∈ Finset.range (k+1), X^i)) :
    (algebraMap ℚ ℂ).mapMatrix Y =
      aeval ((algebraMap ℚ ℂ).mapMatrix X) (phPoly k) := by
  simp only [hXY, phPoly, map_neg, map_sum, map_pow, aeval_X]

theorem spec_root_of_unity {N k M : ℕ} (X Y : Matrix (Fin N) (Fin N) ℚ)
    (hXY : Y = -(∑ i ∈ Finset.range (k+1), X^i))
    (hYM : Y ^ M = 1) :
    ∀ a ∈ (X.charpoly.map (algebraMap ℚ ℂ)).roots, (ph k a)^M = 1 := by
  classical
  let e : ℚ →+* ℂ := algebraMap ℚ ℂ
  let B := e.mapMatrix X
  let f := Matrix.toLinAlgEquiv' B
  intro a ha
  have hchar : f.charpoly = X.charpoly.map e := by
    change (B.mulVecLin).charpoly = _
    rw [Matrix.charpoly_mulVecLin]
    exact Matrix.charpoly_map X e
  have hr : f.charpoly.IsRoot a := by
    rw [hchar]
    exact Polynomial.isRoot_of_mem_roots ha
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f a).mpr hr).exists_hasEigenvector
  have hpow : aeval B ((phPoly k)^M) = 1 := by
    rw [map_pow, ← map_eq_aeval X Y hXY, ← map_pow, hYM, map_one]
  have hf : aeval f ((phPoly k)^M) = 1 := by
    rw [show f = Matrix.toLinAlgEquiv' B by rfl, Polynomial.aeval_algEquiv, AlgHom.comp_apply,
      hpow, map_one]
  have happ := Module.End.aeval_apply_of_hasEigenvector (p := (phPoly k)^M) hv
  rw [hf, Polynomial.eval_pow, eval_phPoly] at happ
  apply smul_left_injective ℂ hv.2
  simpa using happ.symm

theorem spec_trace [IsAlgClosed ℂ] {N k : ℕ} (X Y : Matrix (Fin N) (Fin N) ℚ)
    (hXY : Y = -(∑ i ∈ Finset.range (k+1), X^i)) (t j : ℕ) :
    (((X.charpoly.map (algebraMap ℚ ℂ)).roots).map
      (fun a => (ph k a)^t * a^j)).sum = ((Y^t * X^j).trace : ℂ) := by
  classical
  let e : ℚ →+* ℂ := algebraMap ℚ ℂ
  let B := e.mapMatrix X
  let p : ℂ[X] := (phPoly k)^t * Polynomial.X^j
  have hchar : B.charpoly = X.charpoly.map e := Matrix.charpoly_map X e
  have hp : aeval B p = e.mapMatrix (Y^t * X^j) := by
    simp only [p, map_mul, map_pow, aeval_X]
    rw [← map_eq_aeval X Y hXY]
  have h := trace_eval B p
  rw [hp, hchar] at h
  change ((Y^t * X^j).map e).trace =
      ((X.charpoly.map e).roots.map (fun a => p.eval a)).sum at h
  rw [← AddMonoidHom.map_trace e] at h
  simpa only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_phPoly,
    eq_ratCast] using h.symm

end
end Tuite
end

/-! ## Summing packets and the real-part identity for k at least four -/

section
open Finset Polynomial
open scoped ComplexConjugate Classical
namespace Tuite
noncomputable section

def levels (k : ℕ) (s : Multiset ℂ) : Finset ℂ := s.toFinset.image (ph k)

def tab (k : ℕ) (s : Multiset ℂ) (t j : ℕ) : ℂ :=
  ∑ z ∈ levels k s, z ^ t * ps (part k z s) j

theorem tab_aux (k : ℕ) (s : Multiset ℂ) (t j : ℕ) (U : Finset ℂ)
    (hs : ∀ a ∈ s, ph k a ∈ U) :
    (∑ z ∈ U, z^t * ps (part k z s) j)
    = (s.map (fun a => ph k a ^ t * a ^ j)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [ps,part]
  | @cons a s ih =>
    have hu : ph k a ∈ U := hs a (Multiset.mem_cons_self _ _)
    have hv : ∀ b ∈ s, ph k b ∈ U :=
      fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hid (z : ℂ) : z^t * ps (part k z (a ::ₘ s)) j =
        (if ph k a = z then ph k a ^ t * a ^ j else 0) + z^t * ps (part k z s) j := by
      by_cases h : ph k a = z
      · simp [ps,part,h,mul_add]
      · simp [ps,part,h]
    simp_rw [hid]
    rw [sum_add_distrib, Finset.sum_ite_eq, if_pos hu, ih hv]
    simp

theorem tab_eq (k : ℕ) (s : Multiset ℂ) (t j : ℕ) :
    tab k s t j = (s.map (fun a => ph k a ^ t * a ^ j)).sum := by
  exact tab_aux k s t j _ (fun a ha =>
    Finset.mem_image.mpr ⟨a, Multiset.mem_toFinset.mpr ha, rfl⟩)

theorem part_mem (k : ℕ) (s : Multiset ℂ) (z : ℂ) :
    ∀ a ∈ part k z s, ph k a = z :=
  fun _ ha => (Multiset.mem_filter.mp ha).2

theorem phase_power {k M : ℕ} {s : Multiset ℂ} (h : ∀ a ∈ s, ph k a ^ M = 1)
    (z : ℂ) (hz : z ∈ levels k s) : z^M = 1 := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact h a (Multiset.mem_toFinset.mp ha)

theorem prevpow {z : ℂ} {n : ℕ} (hn : 0<n) (h : z^n = 1) : z^(n-1)=z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,Nat.sub_add_cancel hn,h]

theorem conjroot {z : ℂ} {n : ℕ} (hn : 0<n) (h : z^n = 1) : conj z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Complex.conj_mul',Complex.norm_eq_one_of_pow_eq_one h hn.ne',Complex.ofReal_one,one_pow]

theorem real_kernel {z : ℂ} {k : ℕ} (hk : 4 ≤ k) (hz : z^(k+2) = 1) :
    ((1+z⁻¹) * (z⁻¹)^2).re = ((1+z⁻¹)*(z⁻¹)^(k-1)).re := by
  have h2 : z^2 = (z⁻¹)^k := by
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_right
    rw [←pow_add,show k+2=k+2 from rfl,hz]
  have h3 : z^3 = (z⁻¹)^(k-1) := by
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_right
    rw [←pow_add,show k-1+3=k+2 by omega,hz]
  have hcon : conj ((1+z⁻¹) * (z⁻¹)^2) = (1+z⁻¹)*(z⁻¹)^(k-1) := by
    rw [map_mul,map_add,map_one,map_pow,map_inv₀,conjroot (by omega) hz,inv_inv]
    calc
      (1+z)*z^2 = z^2+z^3 := by ring
      _ = (z⁻¹)^k + (z⁻¹)^(k-1) := by rw [h2,h3]
      _ = _ := by
        have hstep : (z⁻¹)^k = (z⁻¹)^(k-1)*z⁻¹ := by
          rw [←pow_succ,Nat.sub_add_cancel (by omega)]
        rw [hstep]
        ring
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re hcon)

theorem tab_large {k M : ℕ} {s : Multiset ℂ} (hk : 4 ≤ k)
    (hm : 0<M) (hr : ∀ a ∈ s, ph k a ^ M = 1)
    (hpack : ∀ z ∈ levels k s, z ≠ -1 → Packet k z (part k z s)) :
    (tab k s 0 2 + tab k s (M-1) 2).re =
      (tab k s 0 (k-1) + tab k s (M-1) (k-1)).re := by
  unfold tab
  rw [←sum_add_distrib, ←sum_add_distrib, Complex.re_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [pow_zero, prevpow hm (phase_power hr z hz), ←add_mul, ←add_mul]
  by_cases h : z = -1
  · simp [h]
  obtain ⟨u,v,hv,hps⟩ := hpack z hz h
  rw [hps 2 (by omega), hps (k-1) (by omega)]
  simp only [pat, if_neg (show (2:ℕ)≠0 by decide), if_neg (show k-1 ≠ 0 by omega)]
  rcases hv with rfl|⟨hzp,_⟩
  · simp
  · have ht (j : ℕ) : (1+z⁻¹)*((u:ℂ)*(-1)+(v:ℂ)*(z⁻¹)^j) =
        (1+z⁻¹)*((u:ℂ)*(-1))+(v:ℂ)*((1+z⁻¹)*(z⁻¹)^j) := by ring
    rw [ht,ht]
    simp only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      zero_mul,sub_zero] 
    have hx := real_kernel hk hzp
    simp only [Complex.mul_re,Complex.add_re] at hx
    rw [hx]

end
end Tuite
end

/-! ## Fifth roots and the phase minus one for k equal to three -/

section
open Finset
namespace Tuite

private theorem conj_at_unit {w : ℂ} (h : ‖w‖ = 1) : star w = w⁻¹ := by
  have hm : w * star w = 1 := by simpa [h] using Complex.mul_conj' w
  have hw : w ≠ 0 := by
    intro he
    simp [he] at h
  exact ((mul_eq_one_iff_inv_eq₀ hw).mp hm).symm

private theorem third_minus_one_real (x : ℂ) (hx : ph 3 x = -1) : x.re = (x^2).re := by
  have hp : x * (x^2 + x + 1) = 0 := by
    norm_num [ph, Finset.sum_range_succ] at hx
    linear_combination -hx
  rcases mul_eq_zero.mp hp with h0 | hq
  · simp [h0]
  have h3 : x^3 = 1 := by linear_combination (x-1)*hq
  have hn := Complex.norm_eq_one_of_pow_eq_one h3 (by decide)
  have hx0 : x ≠ 0 := by intro he; simp [he] at h3
  have hs : x^2 = star x := by
    rw [conj_at_unit hn]
    apply (mul_eq_one_iff_eq_inv₀ hx0).mp
    simpa only [pow_succ, mul_comm] using h3
  simp [hs]

private theorem fifth_real_diff (z : ℂ) (hz : z^5 = 1) :
    ∃ n : ℤ, (z⁻¹ - (z⁻¹)^2).re = n * (Real.sqrt 5 / 2) := by
  let w := z⁻¹
  change ∃ n : ℤ, (w - w^2).re = n * (Real.sqrt 5 / 2)
  have hw : w^5 = 1 := by simp [w, inv_pow, hz]
  by_cases h1 : w = 1
  · exact ⟨0, by simp [h1]⟩
  have h0 : w ≠ 0 := by intro hn; simp [hn] at hw
  have hwn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
  have htwo : ‖w^2‖ = 1 := by simp [norm_pow, hwn]
  have h4 : w^4 = star w := by
    rw [conj_at_unit hwn]
    apply (mul_eq_one_iff_eq_inv₀ h0).mp
    simpa only [pow_succ] using hw
  have h3 : w^3 = star (w^2) := by
    rw [conj_at_unit htwo]
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ h0)).mp
    rw [← pow_add]
    exact hw
  have hg := geom_sum_mul w 5
  rw [hw, sub_self] at hg
  have hsum := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h1)
  norm_num [Finset.sum_range_succ] at hsum
  have hre : w.re + (w^2).re = -(1/2 : ℝ) := by
    have hh := congrArg Complex.re hsum
    rw [h3, h4] at hh
    simp at hh
    have hstar : ((starRingEnd ℂ) (w^2)).re = (w^2).re := Complex.conj_re _
    rw [← map_pow, hstar] at hh
    linarith
  have hs := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply, hwn, one_pow] at hs
  have hsq : (w^2).re = 2*w.re^2 - 1 := by
    rw [pow_two, Complex.mul_re]
    nlinarith
  have hr : (w - w^2).re^2 = 5/4 := by
    rw [Complex.sub_re, show (w^2).re = -(1/2 : ℝ) - w.re by linarith]
    nlinarith
  have hs5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hd : ((w-w^2).re - Real.sqrt 5/2) * ((w-w^2).re + Real.sqrt 5/2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hd with hl | hr'
  · exact ⟨1, by simpa using sub_eq_zero.mp hl⟩
  · exact ⟨-1, by push_cast; linarith⟩

theorem packet_three (z : ℂ) (s : Multiset ℂ) (hz : ∀ x ∈ s, ph 3 x = z)
    (hp : z ≠ -1 → Packet 3 z s) :
    ∃ n : ℤ, (ps s 1 - ps s 2).re = n * (Real.sqrt 5 / 2) := by
  by_cases hn : z = -1
  · refine ⟨0, ?_⟩
    simp only [Int.cast_zero, zero_mul]
    subst z
    clear hp
    induction s using Multiset.induction_on with
    | empty => simp [ps]
    | @cons x s ih =>
      have h := third_minus_one_real x (hz x (by simp))
      have hs := ih (fun y hy => hz y (by simp [hy]))
      simp only [ps, Complex.sub_re, Multiset.map_cons, Multiset.sum_cons, Complex.add_re,
        pow_one] at hs ⊢
      linarith
  · obtain ⟨u,v,hv,H⟩ := hp hn
    rw [H 1 (by decide), H 2 (by decide)]
    simp only [show pat 3 1 = (-1 : ℂ) by simp [pat], show pat 3 2 = (-1 : ℂ) by simp [pat]]
    have hsub : (u : ℂ) * -1 + (v : ℂ) * z⁻¹ ^ 1 -
        ((u : ℂ) * -1 + (v : ℂ) * z⁻¹ ^ 2) =
        (v : ℂ) * (z⁻¹ - (z⁻¹)^2) := by ring
    rw [hsub, Complex.mul_re]
    simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    rcases hv with h0 | ⟨h5, _⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, he⟩ := fifth_real_diff z h5
      exact ⟨v*n, by rw [he, Int.cast_mul]; ring⟩

end Tuite
end

/-! ## Irrationality excludes k equal to three -/

section
open Finset
namespace Tuite

theorem no_three {d : ℕ} {s : Multiset ℂ} (hd : 2≤d)
    (hpack : ∀ z ∈ levels 3 s, z ≠ -1 → Packet 3 z (part 3 z s))
    (ht1 : tab 3 s 0 1 = -(d:ℂ)) (ht2 : tab 3 s 0 2 = -(d:ℂ)^2) : False := by
  classical
  have he (z : ℂ) : ∃ n : ℤ, z ∈ levels 3 s →
      (ps (part 3 z s) 1 - ps (part 3 z s) 2).re = n * (Real.sqrt 5 / 2) := by
    by_cases hz : z ∈ levels 3 s
    · obtain ⟨n, hn⟩ := packet_three z (part 3 z s) (part_mem 3 s z) (hpack z hz)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose n hn using he
  let N : ℤ := ∑ z ∈ levels 3 s, n z
  have hsum : (tab 3 s 0 1 - tab 3 s 0 2).re = N * (Real.sqrt 5 / 2) := by
    unfold tab
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_sub_distrib, Complex.re_sum]
    calc
      (∑ z ∈ levels 3 s, (ps (part 3 z s) 1 - ps (part 3 z s) 2).re) =
          ∑ z ∈ levels 3 s, (n z : ℝ) * (Real.sqrt 5 / 2) := Finset.sum_congr rfl hn
      _ = _ := by rw [← Finset.sum_mul]; simp [N]
  rw [ht1, ht2] at hsum
  have hh : (d:ℝ)^2 - (d:ℝ) = N * (Real.sqrt 5 / 2) := by
    simpa [Complex.sub_re, Complex.neg_re, Complex.mul_re, pow_two, sub_eq_add_neg, add_comm] using hsum
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hN : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul] at hh
    nlinarith [sq_nonneg ((d:ℝ) - 2)]
  have hin : Irrational (Real.sqrt 5) := by
    exact (show Nat.Prime 5 by decide).irrational_sqrt
  apply hin.ne_rational (2*((d:ℤ)^2-d)) N
  apply (eq_div_iff (show (N:ℝ) ≠ 0 by exact_mod_cast hN)).mpr
  push_cast
  nlinarith

end Tuite
end

/-! ## The exceptional packets for k equal to two -/

section
namespace Tuite
noncomputable section
open scoped Classical

private theorem second_minusone (s : Multiset ℂ)
    (hz : ∀ x ∈ s, ph 2 x = -1) :
    ∃ h : ℕ, (2 * ps s 1 + ps s 0).re = (s.card : ℝ) - 2 * (h : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [ps]⟩
  | cons x s ih =>
    obtain ⟨h, hh⟩ := ih (by
      intro y hy
      exact hz y (Multiset.mem_cons_of_mem hy))
    have hx := hz x (Multiset.mem_cons_self _ _)
    have hx' : x * (x + 1) = 0 := by
      norm_num [ph, Finset.sum_range_succ, pow_succ] at hx
      linear_combination -hx
    rw [mul_eq_zero, add_eq_zero_iff_eq_neg] at hx'
    have hs : (2 * ps (x ::ₘ s) 1 + ps (x ::ₘ s) 0).re =
        (2 * ps s 1 + ps s 0).re + (2 * x + 1).re := by
      rw [← Complex.add_re]
      congr 1
      unfold ps
      simp only [Multiset.map_cons, Multiset.sum_cons, pow_zero, pow_one]
      ring
    rcases hx' with he | he
    · refine ⟨h, ?_⟩
      rw [hs, hh, he]
      simp [Nat.cast_add]
      ring
    · refine ⟨h+1, ?_⟩
      rw [hs, hh, he]
      simp [Nat.cast_add]
      ring

theorem packet_two (z : ℂ) (s : Multiset ℂ)
    (hz : ∀ x ∈ s, ph 2 x = z) (hp : z ≠ -1 → Packet 2 z s) :
    let T : ℂ := 2 * ps s 1 + ps s 0
    (z^4-1)*T = 0 ∧ ∃ h : ℕ, ((2+z⁻¹)*T).re =
      (if z = -1 then (s.card : ℝ) else 0) - 2 * (h : ℝ) := by
  dsimp only
  by_cases hn : z = -1
  · subst z
    refine ⟨by ring, ?_⟩
    have hc : (2 : ℂ) + (-1 : ℂ)⁻¹ = 1 := by norm_num
    rw [hc, one_mul, if_pos rfl]
    exact second_minusone s hz
  obtain ⟨u, v, hv, ht⟩ := hp hn
  have he : 2 * ps s 1 + ps s 0 = (v : ℂ) * (1 + 2 * z⁻¹) := by
    rw [ht 1 (by decide), ht 0 (by decide)]
    norm_num [pat]
    ring
  rcases hv with hv | ⟨hv, h1⟩
  · simp [he, hv, hn]
  refine ⟨by rw [hv, sub_self, zero_mul], ⟨0, ?_⟩⟩
  have hsq : z^2 + 1 = 0 := by
    have hf : (z-1)*(z+1)*(z^2+1) = 0 := by linear_combination hv
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (sub_ne_zero.mpr h1)
      (mt (add_eq_zero_iff_eq_neg.mp) hn))
  have hi : z = Complex.I ∨ z = -Complex.I := by
    have hf : (z-Complex.I)*(z+Complex.I) = 0 := by
      calc
        _ = z^2 - Complex.I^2 := by ring
        _ = 0 := by rw [Complex.I_sq, sub_neg_eq_add, hsq]
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp hf
  have hIinv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  simp only [if_neg hn, Nat.cast_zero, mul_zero, sub_zero]
  rw [he]
  rcases hi with hi | hi
  · simp [hi, hIinv, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  · simp [hi, hIinv, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring

end
end Tuite
end

/-! ## A real-part inequality for a root of unity -/

section
namespace Tuite
noncomputable section

theorem real_square_ge_of_normSq_one (z : ℂ) (hz : Complex.normSq z = 1) :
    (if z = -1 then (8 : ℝ) else 0) + 4 * z.re - 3 ≤ (z^2).re := by
  classical
  by_cases hn : z = -1
  · norm_num [hn]
  · rw [if_neg hn, pow_two, Complex.mul_re]
    rw [Complex.normSq_apply] at hz
    nlinarith [sq_nonneg (z.re - 1)]

theorem real_square_eq_of_pow_four_one (z : ℂ) (hz : z^4 = 1) :
    (z^2).re = (if z = -1 then (4 : ℝ) else 0) + 2 * z.re - 1 := by
  classical
  by_cases hn : z = -1
  · norm_num [hn]
  rw [if_neg hn, zero_add]
  have hh : (z-1)*(z+1)*(z^2+1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hh with h | h
  · have h' : z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (mt add_eq_zero_iff_eq_neg.mp hn))
    norm_num [h']
  · have hs : z^2 = -1 := add_eq_zero_iff_eq_neg.mp h
    have hi := congrArg Complex.im hs
    rw [pow_two, Complex.mul_im, Complex.neg_im, Complex.one_im, neg_zero] at hi
    have hr : z.re = 0 := by
      by_contra he
      have hz' : z.im = 0 := by
        have hzero : z.re * z.im = 0 := by linarith only [hi]
        exact (mul_eq_zero.mp hzero).resolve_left he
      have h1 := congrArg Complex.re hs
      rw [pow_two, Complex.mul_re, hz', mul_zero, sub_zero, Complex.neg_re,
        Complex.one_re] at h1
      nlinarith [sq_nonneg z.re]
    simp [hs, hr]

end
end Tuite
end

/-! ## The two trace comparisons at k equal to two -/

section
open Finset
namespace Tuite
noncomputable section
open scoped Classical

theorem tab_two {M : ℕ} {s : Multiset ℂ} (hm : 0 < M)
    (hr : ∀ a ∈ s, ph 2 a ^ M = 1)
    (hpack : ∀ z ∈ levels 2 s, z ≠ -1 → Packet 2 z (part 2 z s)) :
    ∃ b h : ℕ,
      2 * tab 2 s 4 1 + tab 2 s 4 0 = 2 * tab 2 s 0 1 + tab 2 s 0 0 ∧
      (2*(2*tab 2 s 0 1 + tab 2 s 0 0)+(2*tab 2 s (M-1) 1 + tab 2 s (M-1) 0)).re
        = b - 2 * (h : ℝ) ∧
      8 * (b : ℝ) + 4 * (tab 2 s 1 0).re - 3 * (tab 2 s 0 0).re ≤ (tab 2 s 2 0).re ∧
      ((∀ a ∈ s, ph 2 a ^ 4 = 1) → (tab 2 s 2 0).re =
        4*(b : ℝ) + 2 * (tab 2 s 1 0).re - (tab 2 s 0 0).re) := by
  classical
  let S := levels 2 s
  let c (z : ℂ) : ℕ := (part 2 z s).card
  let g (z : ℂ) : ℕ := if z = -1 then c z else 0
  let T (z : ℂ) : ℂ := 2 * ps (part 2 z s) 1 + ps (part 2 z s) 0
  have hp (z : ℂ) (hz : z ∈ S) :
      (z^4 - 1)*T z = 0 ∧ ∃ h : ℕ, ((2+z⁻¹)*T z).re = (g z : ℝ) - 2 * (h:ℝ) := by
    have h := packet_two z (part 2 z s) (part_mem 2 s z) (hpack z hz)
    simpa [T, g, c] using h
  let f (z : ℂ) : ℕ := if hz : z ∈ S then Classical.choose (hp z hz).2 else 0
  have hf (z : ℂ) (hz : z ∈ S) : ((2+z⁻¹)*T z).re = (g z : ℝ) - 2 * (f z:ℝ) := by
    simpa only [f, dif_pos hz] using Classical.choose_spec (hp z hz).2
  have hT (j : ℕ) : 2 * tab 2 s j 1 + tab 2 s j 0 = ∑ z ∈ S, z^j * T z := by
    unfold tab
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [T]
    ring
  have htab (j : ℕ) : (tab 2 s j 0).re = ∑ z ∈ S, (z^j).re * (c z : ℝ) := by
    unfold tab
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hc : ps (part 2 z s) 0 = (c z : ℂ) := by simp [ps,c]
    simp [hc, Complex.mul_re]
  refine ⟨∑ z ∈ S, g z, ∑ z ∈ S, f z, ?_, ?_, ?_, ?_⟩
  · rw [hT, hT]
    apply Finset.sum_congr rfl
    intro z hz
    have ht := (hp z hz).1
    rw [sub_mul, one_mul, sub_eq_zero] at ht
    simpa using ht
  · rw [hT, hT, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
    simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [pow_zero, one_mul, prevpow hm (phase_power hr z hz), ←add_mul, hf z hz]
  · simp only [htab, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro z hz
    have hnorm : Complex.normSq z = 1 := by
      have hv := Complex.norm_eq_one_of_pow_eq_one (phase_power hr z hz) hm.ne'
      rw [← Complex.sq_norm, hv, one_pow]
    have h := mul_le_mul_of_nonneg_right (real_square_ge_of_normSq_one z hnorm)
      (Nat.cast_nonneg (α := ℝ) (c z))
    by_cases hn : z = -1 <;> simp [g, hn] at h ⊢ <;> linarith
  · intro hroot
    simp only [htab, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have hv := real_square_eq_of_pow_four_one z (phase_power hroot z hz)
    by_cases hn : z = -1 <;> simp [g, hn] at hv ⊢ <;>
      linear_combination (c z : ℝ) * hv

end
end Tuite
end

/-! ## Combinatorial constraints in the small degrees -/

section
open scoped BigOperators
namespace Tuite

abbrev GeoTwo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) : Prop :=
  ∀ u v, (∑ l ∈ Finset.range 3, (A ^ l) u v) ≤ 1

private theorem gtTwoSum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) {x y : ι} (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) :
    f x + f y ≤ ∑ z ∈ s, f z := by
  have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm h, hy⟩
  have hh : f y ≤ ∑ z ∈ s.erase x, f z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy'
  have he := Finset.sum_erase_add (s := s) f hx
  omega

private theorem gtGeoParts {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    (hgeo : GeoTwo A) (u v : Fin N) :
    (if u = v then 1 else 0) + A u v + (∑ w, A u w * A w v) ≤ 1 := by
  have h := hgeo u v
  simpa [Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Matrix.one_apply] using h

private theorem gtNoLoop {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    (hgeo : GeoTwo A) (u : Fin N) : A u u = 0 := by
  have h := gtGeoParts hgeo u u
  simp at h
  omega

private theorem gtAtMostOne {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    (hgeo : GeoTwo A) (u v : Fin N) : A u v ≤ 1 := by
  have h := gtGeoParts hgeo u v
  omega

private theorem gtTwoWalk {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    (hgeo : GeoTwo A) {u v w z : Fin N} (hv : v ≠ w)
    (huv : 0 < A u v) (huz : 0 < A v z) (huw : 0 < A u w) (hwz : 0 < A w z) : False := by
  have h1 : 0 < A u v * A v z := Nat.mul_pos huv huz
  have h2 : 0 < A u w * A w z := Nat.mul_pos huw hwz
  have h3 := gtTwoSum Finset.univ (fun i => A u i * A i z)
    (Finset.mem_univ v) (Finset.mem_univ w) hv
  have h4 := gtGeoParts hgeo u z
  omega

private theorem gtPositiveRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (u : Fin N)
    (h : 0 < ∑ v, A u v) : ∃ v, 0 < A u v := by
  by_contra! hn
  have hz (v : Fin N) : A u v = 0 := Nat.eq_zero_of_le_zero (hn v)
  simp [hz] at h

theorem finish_three {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ)
    (p : Equiv.Perm (Fin N)) (hgeo : GeoTwo A) (hN : 0 < N)
    (hout : ∀ u, ∑ v, A u v = 3) (hnofix : ∀ u, p u ≠ u)
    (hAuto : ∀ u v, A (p u) (p v) = A u v)
    (hAP : ∀ u v, A u (p v) = A u v) : False := by
  let u : Fin N := ⟨0, hN⟩
  obtain ⟨v, huv⟩ := gtPositiveRow A u (by rw [hout]; omega)
  obtain ⟨w, hvw⟩ := gtPositiveRow A v (by rw [hout]; omega)
  have hp : A (p v) w = A v w := (hAP (p v) w).symm.trans (hAuto v w)
  exact gtTwoWalk hgeo (Ne.symm (hnofix v)) huv hvw
    (by simpa only [hAP] using huv) (by simpa only [hp] using hvw)


abbrev MooreTwo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (p : Equiv.Perm (Fin N)) : Prop :=
  ∀ u v, (∑ l ∈ Finset.range 3, (A ^ l) u v) + (if p u = v then 1 else 0) = 1

private theorem gtMooreParts {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    {p : Equiv.Perm (Fin N)} (hM : MooreTwo A p) (u v : Fin N) :
    (if u = v then 1 else 0) + A u v + (∑ w, A u w * A w v) +
      (if p u = v then 1 else 0) = 1 := by
  simpa [Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Matrix.one_apply] using hM u v

private theorem gtAvoid {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    {p : Equiv.Perm (Fin N)} (hM : MooreTwo A p) (u : Fin N) :
    A u (p u) = 0 ∧ (∑ w, A u w * A w (p u)) = 0 := by
  have h := gtMooreParts hM u (p u)
  have h1 : (if p u = p u then (1 : ℕ) else 0) = 1 := if_pos rfl
  rw [h1] at h
  omega

private theorem gtGetWalk {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    {p : Equiv.Perm (Fin N)} (hM : MooreTwo A p) {u v : Fin N}
    (huv : u ≠ v) (hpv : p u ≠ v) :
    0 < A u v ∨ ∃ w, 0 < A u w ∧ 0 < A w v := by
  have h := gtMooreParts hM u v
  simp only [if_neg huv, if_neg hpv, zero_add, add_zero] at h
  by_cases h' : 0 < A u v
  · exact Or.inl h'
  · right
    by_contra! hc
    have hh (i : Fin N) : A u i * A i v = 0 := by
      by_cases hi : 0 < A u i
      · rw [Nat.eq_zero_of_le_zero (hc i hi), mul_zero]
      · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hi), zero_mul]
    simp [hh] at h
    omega

private theorem gtFixFour {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ}
    {p : Equiv.Perm (Fin N)} (hgeo : GeoTwo A) (hM : MooreTwo A p)
    (hAuto : ∀ u v, A (p u) (p v) = A u v)
    (hN : N ≤ 8) (htrace : N - (Finset.univ.filter (fun i => (p ^ 4) i = i)).card =
      2 * (Finset.univ.filter (fun i => A ((p ^ 4) i) i = 1)).card) : p ^ 4 = 1 := by
  have hz (u : Fin N) : A ((p ^ 4) u) u ≠ 1 := by
    intro he
    have hcap : (Finset.univ.filter (fun i => A ((p ^ 4) i) i = 1)).card ≤ N / 2 := by omega
    let q : Fin 5 → Fin N := fun j => (p ^ j.val) u
    have h4 : q 4 ≠ u := by
      intro hh
      have hl := gtNoLoop hgeo u
      change (p ^ 4) u = u at hh
      rw [hh, hl] at he
      omega
    have h1 : q 1 ≠ u := by
      intro hh
      have hh' : p u = u := by simpa [q] using hh
      exact h4 (by simp [q, pow_succ, Equiv.Perm.mul_apply, hh'])
    have h2 : q 2 ≠ u := by
      intro hh
      apply h4
      have hh' : (p ^ 2) u = u := hh
      change (p ^ 4) u = u
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, Equiv.Perm.mul_apply, hh', hh']
    have h3 : q 3 ≠ u := by
      intro hh
      have hh' : (p ^ 3) u = u := hh
      have hh4 : (p ^ 4) u = p u := by
        rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, Equiv.Perm.mul_apply, hh', pow_one]
      rw [hh4] at he
      have ha : A (p (p u)) (p u) = 1 := (hAuto (p u) u).trans he
      have hb : A u (p (p u)) = 1 := by
        have hz' : p (p (p u)) = u := by simpa [pow_succ, Equiv.Perm.mul_apply] using hh'
        simpa only [hz'] using (hAuto (p (p u)) (p u)).trans ha
      have hle := Finset.single_le_sum (f := fun i => A u i * A i (p u))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p (p u)))
      rw [hb, ha, (gtAvoid hM u).2] at hle
      omega
    have hq : Function.Injective q := by
      intro i j hij
      simp [q, pow_succ, Equiv.Perm.mul_apply] at h1 h2 h3 h4
      fin_cases i <;> fin_cases j
      all_goals first | rfl | exfalso
      all_goals
        simp [q, pow_succ, Equiv.Perm.mul_apply] at hij
        repeat first | exact h1 hij | exact h2 hij | exact h3 hij | exact h4 hij |
          exact h1 hij.symm | exact h2 hij.symm | exact h3 hij.symm | exact h4 hij.symm |
          apply p.injective at hij
    have hm : Set.MapsTo q (Finset.univ : Finset (Fin 5)) ↑(Finset.univ.filter
        (fun i => A ((p ^ 4) i) i = 1)) := by
      intro j _
      have hstep (v : Fin N) (hv : A ((p ^ 4) v) v = 1) :
          A ((p ^ 4) (p v)) (p v) = 1 := by
        have hc : (p ^ 4) (p v) = p ((p ^ 4) v) := by
          simp [pow_succ, Equiv.Perm.mul_apply]
        rw [hc, hAuto, hv]
      have hpow (n : ℕ) : A ((p ^ 4) ((p ^ n) u)) ((p ^ n) u) = 1 := by
        induction n with
        | zero => simpa using he
        | succ n ih =>
          rw [show p ^ (n + 1) = p * p ^ n from pow_succ' p n]
          simpa only [Equiv.Perm.mul_apply] using hstep _ ih
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow j.val⟩
    have hlow := Finset.card_le_card_of_injOn q hm hq.injOn
    simp at hlow
    omega
  have hzero : (Finset.univ.filter (fun i => A ((p ^ 4) i) i = 1)).card = 0 := by
    simp [hz]
  rw [hzero, mul_zero] at htrace
  have hc : (Finset.univ.filter (fun i => (p ^ 4) i = i)).card = N := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => (p ^ 4) i = i) Finset.univ)
    simp at h
    omega
  have hs : Finset.univ.filter (fun i => (p ^ 4) i = i) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [hc])
  apply Equiv.ext
  intro i
  have hi : i ∈ Finset.univ.filter (fun i => (p ^ 4) i = i) := by rw [hs]; simp
  exact (Finset.mem_filter.mp hi).2


theorem finish_two (A : Matrix (Fin 8) (Fin 8) ℕ) (p : Equiv.Perm (Fin 8))
    (hgeo : GeoTwo A) (hM : MooreTwo A p)
    (hout : ∀ u, ∑ v, A u v = 2)
    (hAuto : ∀ u v, A (p u) (p v) = A u v)
    (htrace : 8 - (Finset.univ.filter (fun i => (p ^ 4) i = i)).card =
      2 * (Finset.univ.filter (fun i => A ((p ^ 4) i) i = 1)).card)
    (hF2 : p ^ 4 = 1 → (Finset.univ.filter (fun i => (p ^ 2) i = i)).card = 4) :
    False := by
  classical
  let S : Finset (Fin 8) := Finset.univ.filter (fun i => (p ^ 2) i = i)
  have hs : S.card = 4 := hF2 (gtFixFour hgeo hM hAuto (by decide) htrace)
  have hS (u : Fin 8) : u ∈ S ↔ p (p u) = u := by
    simp [S, pow_succ, Equiv.Perm.mul_apply]
  have hex (u : Fin 8) : ∃ v ∈ S, u ≠ v ∧ p u ≠ v := by
    have hsmall : ({u, p u} : Finset (Fin 8)).card ≤ 2 := by
      simpa only [Finset.card_singleton] using Finset.card_insert_le u ({p u} : Finset (Fin 8))
    obtain ⟨v, hv, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({u, p u} : Finset (Fin 8)).card < S.card by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact ⟨v, hv, Ne.symm hm.1, Ne.symm hm.2⟩
  have hstep (u v : Fin 8) : A (p (p u)) (p (p v)) = A u v :=
    (hAuto (p u) (p v)).trans (hAuto u v)
  have hone (u : Fin 8) (hu : u ∈ S) : ∃ v ∈ S, 0 < A u v := by
    obtain ⟨v, hv, hn, hp⟩ := hex u
    rcases gtGetWalk hM hn hp with huv | ⟨w, huw, hwv⟩
    · exact ⟨v, hv, huv⟩
    have hw : w ∈ S := by
      apply (hS w).mpr
      by_contra hn'
      have h1 := hstep u w
      have h2 := hstep w v
      rw [(hS u).mp hu] at h1
      rw [(hS v).mp hv] at h2
      exact gtTwoWalk hgeo hn' (by rw [h1]; exact huw) (by rw [h2]; exact hwv) huw hwv
    exact ⟨w, hw, huw⟩
  have hclosed (u v : Fin 8) (hu : u ∈ S) (huv : 0 < A u v) : v ∈ S := by
    by_contra hnv
    obtain ⟨w, hw, huw⟩ := hone u hu
    let z := p (p v)
    have hzv : z ≠ v := fun he => hnv ((hS v).mpr he)
    have hz : z ∉ S := by
      intro he
      apply hnv
      exact (hS v).mpr (p.injective (p.injective ((hS z).mp he)))
    have hzw : z ≠ w := fun he => hz (he ▸ hw)
    have hvw : v ≠ w := fun he => hnv (he ▸ hw)
    have huz : 0 < A u z := by
      have he := hstep u v
      rw [(hS u).mp hu] at he
      change 0 < A u (p (p v))
      rwa [he]
    have hv' : v ∈ (Finset.univ : Finset (Fin 8)).erase w :=
      Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩
    have hz' : z ∈ (Finset.univ : Finset (Fin 8)).erase w :=
      Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ _⟩
    have hl := gtTwoSum _ (A u) hv' hz' (Ne.symm hzv)
    have he := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 8))) (A u) (Finset.mem_univ w)
    rw [hout] at he
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hs' : (insert (p u) S).card < (Finset.univ : Finset (Fin 8)).card := by
    have h := Finset.card_insert_le (s := S) (a := p u)
    simp
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hs'
  simp only [Finset.mem_insert, not_or] at hv
  have hun : u ≠ v := fun he => hv.2 (he ▸ hu)
  rcases gtGetWalk hM hun (Ne.symm hv.1) with huv | ⟨w, huw, hwv⟩
  · exact hv.2 (hclosed _ _ hu huv)
  · exact hv.2 (hclosed _ _ (hclosed _ _ hu huw) hwv)

end Tuite
end

/-! ## The quadratic obstruction in degree three -/

section
namespace Tuite

theorem mul_perm_eq_of_involution {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [CharZero F] (A P J : Matrix ι ι F)
    (hp : P * P = 1) (hap : A * P = P * A) (hjp : J * P = J)
    (hquad : A * A + A = J - 1 - P)
    (htrace : (A * P).trace = A.trace) : A * P = A := by
  classical
  let D := A * (P - 1)
  let B := (1 / 2 : F) • D
  have hcomm : (P - 1) * A = A * (P - 1) := by
    rw [sub_mul, mul_sub, hap, one_mul, mul_one]
  have hsq : (P - 1) * (P - 1) = -(P - 1) + -(P - 1) := by
    calc
      _ = (P * P - 1) + (-(P - 1) + -(P - 1)) := by noncomm_ring
      _ = _ := by rw [hp, sub_self, zero_add]
  have hquad' : (A * A) * (P - 1) = -D := by
    have h : (A * A + A) * (P - 1) = 0 := by
      rw [hquad]
      calc
        _ = (J * P - J) - (P * P - 1) := by noncomm_ring
        _ = 0 := by rw [hp, hjp, sub_self, sub_self, sub_zero]
    rw [add_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hD : D * D = (2 : F) • D := by
    change (A * (P - 1)) * (A * (P - 1)) = _
    calc
      _ = (A * ((P - 1) * A)) * (P - 1) := by simp only [mul_assoc]
      _ = (A * A) * ((P - 1) * (P - 1)) := by rw [hcomm]; simp only [mul_assoc]
      _ = D + D := by rw [hsq, mul_add, mul_neg, hquad', neg_neg]
      _ = _ := by rw [two_smul]
  have hB : B * B = B := by
    change ((1 / 2 : F) • D) * ((1 / 2 : F) • D) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hD, smul_smul]
    congr 1
    ring
  have htrD : D.trace = 0 := by
    change (A * (P - 1)).trace = _
    rw [mul_sub, mul_one, Matrix.trace_sub, htrace, sub_self]
  have htrB : B.trace = 0 := by
    change ((1 / 2 : F) • D).trace = _
    rw [Matrix.trace_smul, htrD, smul_zero]
  let e : Matrix ι ι F ≃ₐ[F] Module.End F (ι → F) := Matrix.toLinAlgEquiv'
  have hid : IsIdempotentElem (e B) := by
    change e B * e B = e B
    rw [← map_mul, hB]
  have hzero : e B = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (by
    change LinearMap.trace F (ι → F) B.toLin' = 0
    simpa only [Matrix.trace_toLin'_eq] using htrB)
  have hB0 : B = 0 := e.injective (by simpa only [map_zero] using hzero)
  have hD0 : D = 0 := (smul_eq_zero.mp hB0).resolve_left (by norm_num)
  change A * (P - 1) = 0 at hD0
  rw [mul_sub, mul_one, sub_eq_zero] at hD0
  exact hD0

end Tuite
end

/-! ## Exclusion of an involution in degree three -/

section
open scoped BigOperators Matrix
namespace Tuite
open Mat

private theorem gtPermRight {N : ℕ} (B : QM N) (p : Equiv.Perm (Fin N)) (i j : Fin N) :
    (B * P p) i j = B i (p.symm j) := by
  classical
  have he (a : Fin N) : p a = j ↔ a = p.symm j := p.apply_eq_iff_eq_symm_apply
  simp [Matrix.mul_apply, P, he, mul_ite, Finset.sum_ite_eq']

private theorem gtPermLeft {N : ℕ} (B : QM N) (p : Equiv.Perm (Fin N)) (i j : Fin N) :
    (P p * B) i j = B (p i) j := by
  classical
  simp [Matrix.mul_apply, P, ite_mul, Finset.sum_ite_eq']

theorem finish_three_involutive {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ)
    (p : Equiv.Perm (Fin N)) (hgeo : GeoTwo A) (hN : 0 < N)
    (hM : MooreTwo A p) (hout : ∀ u, ∑ v, A u v = 3)
    (hAuto : ∀ u v, A (p u) (p v) = A u v) (hp : p ^ 2 = 1) : False := by
  classical
  let J : QM N := fun _ _ => 1
  have hp' (u : Fin N) : p (p u) = u := by
    have hh := DFunLike.congr_fun hp u
    simpa [pow_succ, Equiv.Perm.mul_apply] using hh
  have hSymm (u : Fin N) : p.symm u = p u := by
    apply p.injective
    rw [p.apply_symm_apply, hp']
  have hPP : P p * P p = 1 := by
    ext i j
    rw [gtPermLeft]
    simp [P, hp', Matrix.one_apply]
  have hJP : J * P p = J := by
    ext i j
    rw [gtPermRight]
  have hAP : Aq A * P p = P p * Aq A := by
    ext i j
    rw [gtPermRight, gtPermLeft, hSymm]
    change (A i (p j) : ℚ) = (A (p i) j : ℚ)
    exact_mod_cast ((congrArg (A (p i)) (hp' j)).symm.trans (hAuto i (p j))).symm
  have hBase (i j : Fin N) :
      (if i = j then 1 else 0) + A i j + (∑ w, A i w * A w j) +
      (if p i = j then 1 else 0) = 1 := by
    simpa [Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Matrix.one_apply] using hM i j
  have hQuad : Aq A * Aq A + Aq A = J - 1 - P p := by
    ext i j
    have hh := congrArg (fun x : ℕ => (x : ℚ)) (hBase i j)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul] at hh
    change (∑ w, (A i w : ℚ) * (A w j : ℚ)) + (A i j : ℚ) =
      1 - (1 : QM N) i j - P p i j
    by_cases hij : i = j <;> by_cases hpj : p i = j <;>
      simp [hij, hpj, P, Matrix.one_apply] at hh ⊢ <;> linarith
  have hAvoid (u : Fin N) : A u (p u) = 0 := by
    have h := hBase u (p u)
    simp at h
    omega
  have hLoop (u : Fin N) : A u u = 0 := by
    have h := hBase u u
    simp at h
    omega
  have hTr : (Aq A * P p).trace = (Aq A).trace := by
    simp only [Matrix.trace, Matrix.diag, gtPermRight, hSymm]
    change (∑ u, (A u (p u) : ℚ)) = ∑ u, (A u u : ℚ)
    simp [hAvoid, hLoop]
  have hmul := mul_perm_eq_of_involution _ _ _ hPP hAP hJP hQuad hTr
  refine finish_three A p hgeo hN hout ?_ hAuto ?_
  · intro u heu
    have h := hBase u u
    simp [heu] at h
  · intro u v
    have he := congrFun (congrFun hmul u) v
    change (Aq A * P p) u v = Aq A u v at he
    rw [gtPermRight, hSymm] at he
    change (A u (p v) : ℚ) = (A u v : ℚ) at he
    exact_mod_cast he

end Tuite
end

/-! ## The fixed point count and final two cases -/

section
open Finset
namespace Tuite

def numFix {N : ℕ} (p : Equiv.Perm (Fin N)) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (p ^ j) i = i).card

def jump {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (p : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i => A ((p ^ 4) i) i = 1).card

theorem trace_two_end {d N : ℕ} (hd : 2 ≤ d)
    (hN : N = (∑ i ∈ Finset.range (2+1), d ^ i)+1)
    (A : Matrix (Fin N) (Fin N) ℕ) (p : Equiv.Perm (Fin N))
    (ho : ∀ u, ∑ v, A u v = d) (hp : MooreTwo A p)
    (ha : ∀ u v, A (p u) (p v) = A u v) (hg : GeoTwo A)
    (b h : ℕ)
    (hj : 2 * ((jump A p : ℂ) - d) + (numFix p 4 : ℂ) = 2 * (-(d:ℂ)) + N)
    (hb : (2 * (2 * (-(d:ℂ)) + N) + (2 * (-(d:ℂ)) + (-2))).re = b - 2 * (h:ℝ))
    (hl : 8 * (b:ℝ) + 4 * (-2) - 3 * (N:ℝ) ≤ numFix p 2)
    (he : p^4 = 1 → (numFix p 2 : ℝ) = 4 * (b:ℝ) + 2 * (-2) - N) : False := by
  classical
  have hn : N = d^2 + d + 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hN
    omega
  have hn' : (N : ℝ) = (d:ℝ)^2 + d + 2 := by exact_mod_cast hn
  have hle : numFix p 2 ≤ N := by
    simpa [numFix] using Finset.card_filter_le Finset.univ (fun i => (p^2) i=i)
  have hle' : (numFix p 2 : ℝ) ≤ N := by exact_mod_cast hle
  norm_num [Complex.add_re, Complex.mul_re] at hb
  have hh : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  have hsmall : d ≤ 3 := by
    by_contra! hbig
    have hbig' : (4:ℝ) ≤ d := by exact_mod_cast hbig
    nlinarith [sq_nonneg ((d:ℝ) - 4)]
  rcases (show d = 2 ∨ d = 3 by omega) with rfl|rfl
  · have hn8 : N = 8 := by omega
    subst hn8
    apply finish_two A p hg hp ho ha
    · have hhj : 2 * jump A p + numFix p 4 = 8 := by
        have hhj' : 2 * (jump A p:ℂ) + (numFix p 4:ℂ) = 8 := by
          norm_num at hj
          linear_combination hj
        exact_mod_cast hhj'
      unfold numFix jump at hhj
      omega
    · intro hp4
      have he' := he hp4
      norm_num at he' hb
      have hh2 : (numFix p 2:ℝ) + 4 = 8 * (h:ℝ) := by linarith
      have hh3 : numFix p 2 + 4 = 8 * h := by exact_mod_cast hh2
      change numFix p 2 = 4
      omega
  · have hnf : numFix p 2 = N := by
      have hr : (numFix p 2 : ℝ) = N := by
        norm_num at hn' hb
        linarith
      exact_mod_cast hr
    have hpf : p ^ 2 = 1 := by
      have hf : (Finset.univ.filter fun i => (p ^ 2) i = i) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [Finset.card_univ, Fintype.card_fin]
          exact hnf.ge)
      apply Equiv.ext
      intro i
      exact (Finset.mem_filter.mp (hf.symm ▸ (Finset.mem_univ i) :
        i ∈ (Finset.univ.filter fun j => (p ^ 2) j = j))).2
    exact finish_three_involutive A p hg (by omega) hp ho ha hpf

end Tuite
end

/-! ## Assembling packets and the contradiction for large k -/

section
namespace Tuite

theorem spectral_packets {k M : ℕ} (hk : 2 ≤ k) (hm : 0 < M)
    (P : Polynomial ℚ) (hP : P.Monic)
    (hr : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots, ph k a ^ M = 1)
    (z : ℂ) (hz : z ∈ levels k (P.map (algebraMap ℚ ℂ)).roots)
    (hn : z ≠ -1) : Packet k z (part k z (P.map (algebraMap ℚ ℂ)).roots) :=
  rational_packet k (flip_factors k hk) (irreducible_sum_one k hk)
    (trin_pow_general k hk) (trin_card k hk) P hP z
    ⟨M,hm,phase_power hr z hz⟩ hn

theorem no_large {d k M : ℕ} {s : Multiset ℂ} (hd : 2 ≤ d) (hk : 4 ≤ k) (hm : 0 < M)
    (hr : ∀ a ∈ s, ph k a ^ M = 1)
    (hpack : ∀ z ∈ levels k s, z ≠ -1 → Packet k z (part k z s))
    (tr : ∀ j, 1 ≤ j → j ≤ k → tab k s 0 j = -(d:ℂ)^j ∧ tab k s (M-1) j = -(d:ℂ)^j) :
    False := by
  have he := tab_large hk hm hr hpack
  have h2 := tr 2 (by omega) (by omega)
  have h3 := tr (k-1) (by omega) (by omega)
  rw [h2.1, h2.2, h3.1, h3.2] at he
  have hre (j : ℕ) : ((d:ℂ)^j).re = (d:ℝ)^j := by
    rw [← Nat.cast_pow, Complex.natCast_re, Nat.cast_pow]
  simp only [Complex.add_re, Complex.neg_re, hre] at he
  have hlt : (d:ℝ)^2 < (d:ℝ)^(k-1) :=
    pow_lt_pow_right₀ (by exact_mod_cast (show 1 < d by omega)) (by omega)
  linarith

end Tuite
end

/-! ## Nonexistence for all d and k -/

section
namespace Tuite
open Mat

theorem impossible (d k N : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hN : N = (∑ i ∈ Finset.range (k+1), d^i)+1)
    (A : Matrix (Fin N) (Fin N) ℕ) (hrow : ∀ u, d ≤ ∑ v, A u v)
    (hgeo : ∀ u v, ∑ l ∈ Finset.range (k+1), (A^l) u v ≤ 1) : False := by
  classical
  have hNpos : 0 < N := by omega
  obtain ⟨p,ho,hi,hp,ha⟩ := graph_regular d k N hd hk hN A hrow hgeo
  have hXY := (matrix_bridge d k N hN A p ho hi hp).1
  obtain ⟨M,hM,_,hY,htr,htr',hX,h4X,hfix,hper⟩ :=
    matrix_facts d k N hk hN hNpos A p ho hi hp hgeo
  let s := ((X d A).charpoly.map (algebraMap ℚ ℂ)).roots
  have hr : ∀ a ∈ s, ph k a ^ M = 1 := spec_root_of_unity (X d A) (Y p) hXY hY
  have hpack : ∀ z ∈ levels k s, z ≠ -1 → Packet k z (part k z s) :=
    spectral_packets hk hM _ (Matrix.charpoly_monic _) hr
  have ht (t j : ℕ) : tab k s t j = (((Y p)^t * (X d A)^j).trace : ℂ) :=
    (tab_eq k s t j).trans (spec_trace (X d A) (Y p) hXY t j)
  have tr (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ k) :
      tab k s 0 j = -(d:ℂ)^j ∧ tab k s (M-1) j = -(d:ℂ)^j := by
    rw [ht,ht,pow_zero,one_mul,(hX j hj hj').1,(hX j hj hj').2]
    push_cast
    exact ⟨rfl,rfl⟩
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|hbig
  · obtain ⟨b,h,hj,hb,hl,he⟩ := tab_two hM hr hpack
    have ht00 : tab 2 s 0 0 = (N:ℂ) := by
      rw [ht,pow_zero,pow_zero,one_mul,Matrix.trace_one,Fintype.card_fin]
      push_cast
      rfl
    have ht10 : tab 2 s 1 0 = -2 := by
      rw [ht,pow_one,pow_zero,mul_one,htr]
      norm_num
    have htM0 : tab 2 s (M-1) 0 = -2 := by
      rw [ht,pow_zero,mul_one,htr']
      norm_num
    have htf (t : ℕ) (h : t=2 ∨ t=4) : tab 2 s t 0 = (numFix p t:ℂ) := by
      rw [ht,pow_zero,mul_one,hfix t h]
      push_cast
      rfl
    have ht4 : tab 2 s 4 1 = (jump A p:ℂ) - d := by
      rw [ht,pow_one,h4X]
      push_cast
      rfl
    have ht1 := tr 1 (by decide) (by decide)
    simp only [pow_one] at ht1
    rw [ht4,htf 4 (Or.inr rfl),ht1.1,ht00] at hj
    rw [ht1.1,ht00,ht1.2,htM0] at hb
    rw [ht10,ht00,htf 2 (Or.inl rfl)] at hl
    refine trace_two_end hd hN A p ho hp ha hgeo b h hj hb (by simpa using hl) ?_
    intro hp4
    have he' := he (spec_root_of_unity (X d A) (Y p) hXY (hper hp4))
    rw [ht10,ht00,htf 2 (Or.inl rfl)] at he'
    simpa using he'
  · exact no_three hd hpack (by simpa using (tr 1 (by decide) (by decide)).1)
      (tr 2 (by decide) (by decide)).1
  · exact no_large hd hbig hM hr hpack tr

end Tuite
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14488.main := by
  rintro d k hd hk ⟨A,hr,hg⟩
  exact Tuite.impossible d k _ hd hk rfl A hr hg
