import OMAReductions.R_mo_190646_R1
import Mathlib

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_190646 (num antisym vandermonde)

namespace OMA.R_mo_190646_R1_H2_R1

/-- Positivity of Hall-Littlewood polynomials at `-t` for `n = 5` with a gap equal to `2`. -/
def H1 : Prop :=
  ∀ (lam : Fin 5 → ℕ),
    (∀ i j : Fin 5, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    (∃ i j : Fin 5, j.val = i.val + 1 ∧ lam i < lam j + 3) →
    ∀ P : MvPolynomial (Option (Fin 5)) ℤ,
      P * OMA.S_mo_190646.vandermonde 5 = OMA.S_mo_190646.antisym 5 lam →
      ∀ m, 0 ≤ P.coeff m

/-- Positivity of Hall-Littlewood polynomials at `-t` for `n ≥ 6` when not `(n - 2)`-separated. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (lam : Fin n → ℕ),
    (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    (∃ i j : Fin n, j.val = i.val + 1 ∧ lam i < lam j + (n - 2)) →
    ∀ P : MvPolynomial (Option (Fin n)) ℤ,
      P * OMA.S_mo_190646.vandermonde n = OMA.S_mo_190646.antisym n lam →
      ∀ m, 0 ≤ P.coeff m

/-! ### Part 1: Vandermonde nonvanishing, nonnegativity helpers, and Schur positivity via branching -/

lemma vandermonde_ne_zero (n : ℕ) : vandermonde n ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval fun o : Option (Fin n) =>
    match o with | none => (0 : ℤ) | some i => (i.val : ℤ)) h0
  simp only [vandermonde, map_prod, map_sub, MvPolynomial.eval_X, map_zero] at hev
  rw [Finset.prod_eq_zero_iff] at hev
  obtain ⟨i, _, hi⟩ := hev
  rw [Finset.prod_eq_zero_iff] at hi
  obtain ⟨j, hj, hij⟩ := hi
  rw [Finset.mem_filter] at hj
  have hlt : i.val < j.val := hj.2
  omega

private def IsNonneg {σ : Type*} (p : MvPolynomial σ ℤ) : Prop :=
  ∀ m, 0 ≤ p.coeff m

private lemma isNonneg_zero {σ : Type*} : IsNonneg (0 : MvPolynomial σ ℤ) := by
  intro m; simp

private lemma isNonneg_one {σ : Type*} [DecidableEq σ] : IsNonneg (1 : MvPolynomial σ ℤ) := by
  intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> omega

private lemma isNonneg_X {σ : Type*} [DecidableEq σ] (a : σ) : IsNonneg (X a : MvPolynomial σ ℤ) := by
  intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> omega

private lemma isNonneg_add {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsNonneg p) (hq : IsNonneg q) : IsNonneg (p + q) := by
  intro m; rw [MvPolynomial.coeff_add]; exact add_nonneg (hp m) (hq m)

private lemma isNonneg_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, IsNonneg (f i)) : IsNonneg (∑ i ∈ s, f i) := by
  intro m; rw [MvPolynomial.coeff_sum]; exact Finset.sum_nonneg fun i hi => hf i hi m

private lemma isNonneg_mul {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ ℤ}
    (hp : IsNonneg p) (hq : IsNonneg q) : IsNonneg (p * q) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun ab _ => mul_nonneg (hp ab.1) (hq ab.2)

private lemma isNonneg_pow {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℤ}
    (hp : IsNonneg p) (k : ℕ) : IsNonneg (p ^ k) := by
  induction k with
  | zero => simpa using isNonneg_one
  | succ k ih => rw [pow_succ]; exact isNonneg_mul ih hp

private lemma isNonneg_prod {σ ι : Type*} [DecidableEq σ] (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, IsNonneg (f i)) : IsNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonneg_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def altPoly {σ : Type*} {n : ℕ}
    (x : Fin n → MvPolynomial σ ℤ) (e : Fin n → ℕ) : MvPolynomial σ ℤ :=
  ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i) ^ e i

private noncomputable def vandPoly {σ : Type*} {n : ℕ}
    (x : Fin n → MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i - x j)

private lemma altPoly_eq_det {σ : Type*} {n : ℕ}
    (x : Fin n → MvPolynomial σ ℤ) (e : Fin n → ℕ) :
    altPoly x e = Matrix.det (Matrix.of fun i j : Fin n => x j ^ e i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  unfold altPoly
  refine Finset.sum_congr rfl fun τ _ => ?_
  rfl

private lemma geom_sub_pow {R : Type*} [CommRing R] (u v : R) (a b : ℕ) (hba : b < a) :
    u ^ a - v ^ (a - b) * u ^ b =
      (u - v) * ∑ k ∈ Finset.Ico b a, v ^ (a - 1 - k) * u ^ k := by
  have h1 : (u - v) * ∑ r ∈ Finset.range (a - b), v ^ (a - b - 1 - r) * u ^ r =
      u ^ (a - b) - v ^ (a - b) := by
    have ht : ∀ m : ℕ, (u - v) * ∑ r ∈ Finset.range m, v ^ (m - 1 - r) * u ^ r =
        u ^ m - v ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hshift : (∑ r ∈ Finset.range m, v ^ (m + 1 - 1 - r) * u ^ r) =
            v * ∑ r ∈ Finset.range m, v ^ (m - 1 - r) * u ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hexp : m + 1 - 1 - r = (m - 1 - r) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hshift, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, mul_add,
          show (u - v) * (v * ∑ r ∈ Finset.range m, v ^ (m - 1 - r) * u ^ r) =
            v * ((u - v) * ∑ r ∈ Finset.range m, v ^ (m - 1 - r) * u ^ r) by ring,
          ih, pow_succ, pow_succ]
        ring
    exact ht (a - b)
  have hbij : ∑ k ∈ Finset.Ico b a, v ^ (a - 1 - k) * u ^ k =
      u ^ b * ∑ r ∈ Finset.range (a - b), v ^ (a - b - 1 - r) * u ^ r := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun r _ => b + r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
    · intro r₁ _ r₂ _ h; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hexp : a - 1 - (b + r) = a - b - 1 - r := by omega
      rw [hexp, pow_add]; ring
  rw [hbij, show (u - v) * (u ^ b * ∑ r ∈ Finset.range (a - b), v ^ (a - b - 1 - r) * u ^ r) =
      u ^ b * ((u - v) * ∑ r ∈ Finset.range (a - b), v ^ (a - b - 1 - r) * u ^ r) by ring,
    h1, mul_sub, ← pow_add, Nat.add_sub_of_le (le_of_lt hba)]
  ring

private lemma vandPoly_succ {σ : Type*} {n : ℕ} (x : Fin (n + 1) → MvPolynomial σ ℤ) :
    vandPoly x =
      (∏ j : Fin n, (x j.castSucc - x (Fin.last n))) * vandPoly (fun j : Fin n => x j.castSucc) := by
  unfold vandPoly
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j)) = ∅ := by
    ext j; simp [not_lt.mpr (Fin.le_last j)]
  rw [hlast, Finset.prod_empty, mul_one]
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc < j), (x i.castSucc - x j)) =
      (x i.castSucc - x (Fin.last n)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i.castSucc - x j.castSucc) := by
    intro i
    have hset : Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc < j) =
        insert (Fin.last n)
          ((Finset.univ.filter (fun j : Fin n => i < j)).map Fin.castSuccEmb) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.castSucc_lt_last]
      · intro k
        simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_lt_castSucc_iff]
        constructor
        · intro hik; exact ⟨k, hik, rfl⟩
        · rintro ⟨m, him, hmk⟩
          have : m = k := Fin.castSucc_injective _ hmk
          subst this; exact him
    have hnotmem : Fin.last n ∉
        ((Finset.univ.filter (fun j : Fin n => i < j)).map Fin.castSuccEmb) := by
      simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]
    rfl
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]

private lemma det_last_col_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h0 : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : R) ^ ((Fin.last n).val + (Fin.last n).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul]
    congr 2
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last]
  · intro i _ hne
    obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    rw [h0 i₀, mul_zero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma schur_exists_nonneg {σ : Type*} [DecidableEq σ] :
    ∀ (n : ℕ) (x : Fin n → MvPolynomial σ ℤ) (_hx : ∀ i, IsNonneg (x i))
      (e : Fin n → ℕ) (_he : ∀ i j : Fin n, i < j → e j < e i),
      ∃ S : MvPolynomial σ ℤ, IsNonneg S ∧ S * vandPoly x = altPoly x e := by
  intro n
  induction n with
  | zero =>
    intro x _ e _
    refine ⟨1, isNonneg_one, ?_⟩
    simp [vandPoly, altPoly]
  | succ n ih =>
    intro x hx e he
    let R := MvPolynomial σ ℤ
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => x j ^ e i
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
      if i = j then 1
      else if j.val = i.val + 1 then -(x (Fin.last n) ^ (e i - e j))
      else 0
    have hL_ut : L.IsUpperTriangular := by
      intro i j hij
      dsimp [L]
      have hne : i ≠ j := ne_of_gt hij
      have hns : j.val ≠ i.val + 1 := by
        have : j.val < i.val := hij
        omega
      simp [hne, hns]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL_ut]
      refine Finset.prod_eq_one fun i _ => by simp [L]
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L * M
    have hA_det : A.det = M.det := by rw [Matrix.det_mul, hL_det, one_mul]
    have hA_last : ∀ j : Fin (n + 1), A (Fin.last n) j = x j ^ e (Fin.last n) := by
      intro j
      simp only [A, Matrix.mul_apply, L, M, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro k _ hne
        have hns : k.val ≠ (Fin.last n).val + 1 := by
          have hk := k.isLt; simp only [Fin.val_last]; omega
        rw [if_neg (Ne.symm hne), if_neg hns, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hA_cast : ∀ (i : Fin n) (j : Fin (n + 1)),
        A i.castSucc j = x j ^ e i.castSucc -
          x (Fin.last n) ^ (e i.castSucc - e i.succ) * x j ^ e i.succ := by
      intro i j
      simp only [A, Matrix.mul_apply, L, M, Matrix.of_apply]
      have hne_cs : i.castSucc ≠ i.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsum_pair : (Finset.univ : Finset (Fin (n + 1))) =
          insert i.castSucc (insert i.succ ((Finset.univ.erase i.castSucc).erase i.succ)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
        by_cases h1 : k = i.castSucc
        · exact Or.inl h1
        · by_cases h2 : k = i.succ
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
      rw [hsum_pair, Finset.sum_insert (by simp [hne_cs]), Finset.sum_insert (by simp)]
      have hrest : (∑ k ∈ (Finset.univ.erase i.castSucc).erase i.succ,
          (if i.castSucc = k then (1 : R)
           else if k.val = i.castSucc.val + 1 then -(x (Fin.last n) ^ (e i.castSucc - e k))
           else 0) * x j ^ e k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        have h1 : i.castSucc ≠ k := Ne.symm hk.2.1
        have h2 : k.val ≠ i.castSucc.val + 1 := by
          intro hval; apply hk.1; exact Fin.ext (by simpa using hval)
        rw [if_neg h1, if_neg h2, zero_mul]
      rw [hrest, add_zero, if_pos rfl, if_neg hne_cs,
        if_pos (show i.succ.val = i.castSucc.val + 1 by simp)]
      ring
    have hA_col_last : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0 := by
      intro i
      rw [hA_cast i (Fin.last n)]
      have hlt : e i.succ < e i.castSucc := he i.castSucc i.succ (by simp [Fin.lt_def])
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), sub_self]
    have hA_expand : A.det = x (Fin.last n) ^ e (Fin.last n) *
        (A.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [det_last_col_zero A hA_col_last, hA_last (Fin.last n)]
    let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
      ∑ k ∈ Finset.Ico (e i.succ) (e i.castSucc),
        x (Fin.last n) ^ (e i.castSucc - 1 - k) * x j.castSucc ^ k
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun j => x j.castSucc - x (Fin.last n)
    have hsub_eq : A.submatrix Fin.castSucc Fin.castSucc = B * D := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, B, D, Matrix.of_apply]
      rw [hA_cast i j.castSucc,
        geom_sub_pow (x j.castSucc) (x (Fin.last n)) (e i.castSucc) (e i.succ)
          (he i.castSucc i.succ (by simp [Fin.lt_def])), mul_comm]
    have hB_det : B.det =
        ∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
          (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) *
            altPoly (fun j : Fin n => x j.castSucc) (fun i : Fin n => (k i).val) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      change (∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, B.transpose (τ i) i) = _
      have hterm : ∀ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : ℤ) • (∏ i : Fin n, B.transpose (τ i) i) =
          ∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
            (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) *
              ((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i).castSucc ^ (k i).val) := by
        intro τ
        have hprod : (∏ i : Fin n, B.transpose (τ i) i) =
            ∏ i : Fin n, ∑ m : {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
              x (Fin.last n) ^ (e i.castSucc - 1 - m.val) * x (τ i).castSucc ^ m.val := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [Matrix.transpose_apply, B, Matrix.of_apply]
          rw [← Finset.sum_coe_sort]
        rw [hprod, Fintype.prod_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.prod_mul_distrib, ← mul_smul_comm]
      rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      rfl
    have hstrict_k : ∀ (k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)})
        (i j : Fin n), i < j → (k j).val < (k i).val := by
      intro k i j hij
      have hki : e i.succ ≤ (k i).val := (Finset.mem_Ico.mp (k i).property).1
      have hkj : (k j).val < e j.castSucc := (Finset.mem_Ico.mp (k j).property).2
      have hle : e j.castSucc ≤ e i.succ := by
        by_cases heq : i.succ = j.castSucc
        · rw [heq]
        · have hlt : i.succ < j.castSucc := by
            have h1 : i.val < j.val := hij
            have h2 : i.val + 1 ≠ j.val := fun h => heq (Fin.ext (by simpa using h))
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
          exact le_of_lt (he i.succ j.castSucc hlt)
      omega
    have hih_k : ∀ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
        ∃ S : R, IsNonneg S ∧
          S * vandPoly (fun j : Fin n => x j.castSucc) =
            altPoly (fun j : Fin n => x j.castSucc) (fun i : Fin n => (k i).val) :=
      fun k => ih (fun j => x j.castSucc) (fun j => hx j.castSucc)
        (fun i => (k i).val) (hstrict_k k)
    choose Sk hSk_nn hSk_eq using hih_k
    let S : R := x (Fin.last n) ^ e (Fin.last n) *
      ∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
        (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) * Sk k
    refine ⟨S, ?_, ?_⟩
    · refine isNonneg_mul (isNonneg_pow (hx (Fin.last n)) _)
        (isNonneg_sum _ _ fun k _ => isNonneg_mul
          (isNonneg_prod _ _ fun i _ => isNonneg_pow (hx (Fin.last n)) _) (hSk_nn k))
    · rw [altPoly_eq_det, ← hA_det, hA_expand, hsub_eq, Matrix.det_mul, Matrix.det_diagonal,
        hB_det, vandPoly_succ]
      dsimp [S]
      have hsum_mul :
          (∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
            (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) * Sk k) *
            vandPoly (fun j : Fin n => x j.castSucc) =
          ∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
            (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) *
              altPoly (fun j : Fin n => x j.castSucc) (fun i : Fin n => (k i).val) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hSk_eq k]
      calc x (Fin.last n) ^ e (Fin.last n) *
              (∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
                (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) * Sk k) *
              ((∏ j : Fin n, (x j.castSucc - x (Fin.last n))) *
                vandPoly (fun j : Fin n => x j.castSucc))
          = x (Fin.last n) ^ e (Fin.last n) *
              ((∑ k : (i : Fin n) → {m : ℕ // m ∈ Finset.Ico (e i.succ) (e i.castSucc)},
                (∏ i : Fin n, x (Fin.last n) ^ (e i.castSucc - 1 - (k i).val)) * Sk k) *
                vandPoly (fun j : Fin n => x j.castSucc)) *
              (∏ j : Fin n, (x j.castSucc - x (Fin.last n))) := by ring
        _ = _ := by rw [hsum_mul]; ring

/-! ### Part 2: Tournament expansion and `(n - 2)`-separated matching -/

private lemma altPoly_eq_zero_of_eq {σ : Type*} {n : ℕ}
    (x : Fin n → MvPolynomial σ ℤ) (e : Fin n → ℕ)
    {a b : Fin n} (hab : a ≠ b) (he : e a = e b) :
    altPoly x e = 0 := by
  unfold altPoly
  set sw : Equiv.Perm (Fin n) := Equiv.swap a b
  have hsign_sw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hab
  have hneg : ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i) ^ e i =
      -(∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i) ^ e i) := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.mulRight sw)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change (Equiv.Perm.sign (τ * sw) : ℤ) • ∏ i : Fin n, x ((τ * sw) i) ^ e i =
      -((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i) ^ e i)
    simp only [map_mul, hsign_sw, Units.val_neg, mul_neg, mul_one, neg_smul]
    have hprod : (∏ i : Fin n, x ((τ * sw) i) ^ e i) = ∏ i : Fin n, x (τ i) ^ e i := by
      refine Fintype.prod_equiv sw _ _ fun i => ?_
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have hsw : e (sw i) = e i := by
        by_cases h1 : i = a
        · subst h1; simp [sw, he]
        · by_cases h2 : i = b
          · subst h2; simp [sw, he]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsw]
    rw [hprod]
  ext m
  have hm := congrArg (fun p : MvPolynomial σ ℤ => p.coeff m) hneg
  rw [MvPolynomial.coeff_neg] at hm
  simp only [MvPolynomial.coeff_zero]
  omega

private lemma altPoly_comp_swap {σ : Type*} {n : ℕ}
    (x : Fin n → MvPolynomial σ ℤ) (e : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    altPoly x (e ∘ Equiv.swap a b) = -altPoly x e := by
  unfold altPoly
  set sw : Equiv.Perm (Fin n) := Equiv.swap a b
  have hsign_sw : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hab
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight sw)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change (Equiv.Perm.sign (τ * sw) : ℤ) • ∏ i : Fin n, x ((τ * sw) i) ^ e (sw i) =
    -((Equiv.Perm.sign τ : ℤ) • ∏ i : Fin n, x (τ i) ^ e i)
  simp only [map_mul, hsign_sw, Units.val_neg, mul_neg, mul_one, neg_smul]
  have hprod : (∏ i : Fin n, x ((τ * sw) i) ^ e (sw i)) = ∏ i : Fin n, x (τ i) ^ e i := by
    refine Fintype.prod_equiv sw _ _ fun i => ?_
    simp [sw]
  rw [hprod]

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def outDeg {n : ℕ} (S : Finset (Pair n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Pair n => (p ∉ S ∧ p.1.1 = i) ∨ (p ∈ S ∧ p.1.2 = i)).card

private lemma antisym_eq_tournament_sum (n : ℕ) (lam : Fin n → ℕ) :
    antisym n lam =
      ∑ S : Finset (Pair n),
        X none ^ S.card * altPoly (fun i => X (some i)) (fun i => lam i + outDeg S i) := by
  classical
  have hprod_pair :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (X (some i) + X none * X (some j) : MvPolynomial (Option (Fin n)) ℤ)) =
      ∏ p : Pair n, (X (some p.1.1) + X none * X (some p.1.2)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun (ij : Σ _ : Fin n, Fin n) h =>
        ⟨(ij.1, ij.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      have h1 : a.1 = b.1 := congrArg (fun p : Pair n => p.1.1) h
      have h2 : a.2 = b.2 := congrArg (fun p : Pair n => p.1.2) h
      cases a; cases b; simp at h1 h2; subst h1; subst h2; rfl
    · intro p _
      exact ⟨⟨p.1.1, p.1.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩, rfl⟩
    · intro _ _; rfl
  have hexpand :
      (∏ p : Pair n, (X (some p.1.1) + X none * X (some p.1.2) : MvPolynomial (Option (Fin n)) ℤ)) =
      ∑ S : Finset (Pair n),
        X none ^ S.card * ∏ i : Fin n, X (some i) ^ outDeg S i := by
    have hadd : (∏ p ∈ (Finset.univ : Finset (Pair n)),
          ((X none * X (some p.1.2)) + X (some p.1.1) : MvPolynomial (Option (Fin n)) ℤ)) =
        ∑ S ∈ (Finset.univ : Finset (Pair n)).powerset,
          (∏ p ∈ S, (X none * X (some p.1.2))) * (∏ p ∈ Finset.univ \ S, X (some p.1.1)) :=
      Finset.prod_add _ _ _
    have hcomm : (∏ p : Pair n, (X (some p.1.1) + X none * X (some p.1.2) : MvPolynomial (Option (Fin n)) ℤ)) =
        ∏ p ∈ (Finset.univ : Finset (Pair n)), ((X none * X (some p.1.2)) + X (some p.1.1)) :=
      Finset.prod_congr rfl fun p _ => add_comm _ _
    rw [hcomm, hadd, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    set f : Pair n → Fin n := fun p => if p ∈ S then p.1.2 else p.1.1
    have h1 : (∏ p ∈ S, (X (some p.1.2) : MvPolynomial (Option (Fin n)) ℤ)) *
        (∏ p ∈ Finset.univ \ S, X (some p.1.1)) =
        ∏ p : Pair n, X (some (f p)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Pair n => p ∈ S)]
      congr 1
      · refine Finset.prod_congr (by ext p; simp) fun p hp => by
          rw [Finset.mem_filter] at hp; simp [f, hp.2]
      · refine Finset.prod_congr (by ext p; simp) fun p hp => by
          rw [Finset.mem_filter] at hp; simp [f, hp.2]
    rw [h1]
    have hfiber : (∏ p : Pair n, (X (some (f p)) : MvPolynomial (Option (Fin n)) ℤ)) =
        ∏ i : Fin n, ∏ p ∈ Finset.univ.filter (fun p : Pair n => f p = i), X (some i) := by
      symm
      calc (∏ i : Fin n, ∏ p ∈ Finset.univ.filter (fun p : Pair n => f p = i),
              (X (some i) : MvPolynomial (Option (Fin n)) ℤ))
          = ∏ i : Fin n, ∏ p ∈ Finset.univ.filter (fun p : Pair n => f p = i), X (some (f p)) :=
            Finset.prod_congr rfl fun i _ =>
              Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ∏ p : Pair n, X (some (f p)) :=
            Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)
              (fun p => X (some (f p)))
    rw [hfiber]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const]
    congr 1
    unfold outDeg
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases hp : p ∈ S <;> simp [hp]
  have hnum : num n lam =
      ∑ S : Finset (Pair n),
        X none ^ S.card * ∏ i : Fin n, X (some i) ^ (lam i + outDeg S i) := by
    unfold num
    rw [hprod_pair, hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, mul_comm (∏ i : Fin n, X (some i) ^ lam i), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
  unfold antisym
  simp_rw [hnum, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold altPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [map_mul, map_pow, map_prod, rename_X, Option.map_none, Option.map_some]
  rw [mul_smul_comm]

private lemma outDeg_le {n : ℕ} (S : Finset (Pair n)) (i : Fin n) : outDeg S i ≤ n - 1 := by
  unfold outDeg
  set other : Pair n → Fin n := fun p => if p.1.1 = i then p.1.2 else p.1.1
  have hinj : Set.InjOn other
      ((Finset.univ.filter fun p : Pair n => (p ∉ S ∧ p.1.1 = i) ∨ (p ∈ S ∧ p.1.2 = i)) : Set (Pair n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp [other] at heq
    have hp1_cases : p₁.1.1 = i ∨ p₁.1.2 = i := by tauto
    have hp2_cases : p₂.1.1 = i ∨ p₂.1.2 = i := by tauto
    rcases hp1_cases with h1 | h1 <;> rcases hp2_cases with h2 | h2
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
    · have h2' : p₂.1.1 ≠ i := by intro h; exact ne_of_lt p₂.2 (h.trans h2.symm)
      simp only [h1, h2', ↓reduceIte] at heq
      have hlt1 : i < p₁.1.2 := h1 ▸ p₁.2
      have hlt2 : p₂.1.1 < i := h2 ▸ p₂.2
      rw [heq] at hlt1
      exact False.elim (lt_asymm hlt1 hlt2)
    · have h1' : p₁.1.1 ≠ i := by intro h; exact ne_of_lt p₁.2 (h.trans h1.symm)
      simp only [h1', h2, ↓reduceIte] at heq
      have hlt1 : p₁.1.1 < i := h1 ▸ p₁.2
      have hlt2 : i < p₂.1.2 := h2 ▸ p₂.2
      rw [heq] at hlt1
      exact False.elim (lt_asymm hlt1 hlt2)
    · have h1' : p₁.1.1 ≠ i := by intro h; exact ne_of_lt p₁.2 (h.trans h1.symm)
      have h2' : p₂.1.1 ≠ i := by intro h; exact ne_of_lt p₂.2 (h.trans h2.symm)
      simp only [h1', h2', ↓reduceIte] at heq
      exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
  have himg : (Finset.univ.filter fun p : Pair n =>
      (p ∉ S ∧ p.1.1 = i) ∨ (p ∈ S ∧ p.1.2 = i)).image other ⊆ Finset.univ.erase i := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    dsimp [other]
    split_ifs with h
    · exact ne_of_gt (h ▸ p.2)
    · rcases hp.2 with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact False.elim (h h1)
      · exact ne_of_lt (h2 ▸ p.2)
  calc (Finset.univ.filter fun p : Pair n => (p ∉ S ∧ p.1.1 = i) ∨ (p ∈ S ∧ p.1.2 = i)).card
      = ((Finset.univ.filter fun p : Pair n => (p ∉ S ∧ p.1.1 = i) ∨ (p ∈ S ∧ p.1.2 = i)).image other).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.erase i).card := Finset.card_le_card himg
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma outDeg_eq_zero_iff {n : ℕ} (S : Finset (Pair n)) (i : Fin n) :
    outDeg S i = 0 ↔
      (∀ (k : Fin n) (h : i < k), ⟨(i, k), h⟩ ∈ S) ∧
      (∀ (k : Fin n) (h : k < i), ⟨(k, i), h⟩ ∉ S) := by
  unfold outDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    refine ⟨fun k hik => ?_, fun k hki hmem => ?_⟩
    · by_contra hnot
      exact h (Finset.mem_univ ⟨(i, k), hik⟩) (Or.inl ⟨hnot, rfl⟩)
    · exact h (Finset.mem_univ ⟨(k, i), hki⟩) (Or.inr ⟨hmem, rfl⟩)
  · rintro ⟨h1, h2⟩ p _ hp
    rcases hp with ⟨hnot, rfl⟩ | ⟨hmem, rfl⟩
    · exact hnot (h1 p.1.2 p.2)
    · exact h2 p.1.1 p.2 hmem

private lemma outDeg_eq_max_iff {n : ℕ} (S : Finset (Pair n)) (i : Fin n) :
    outDeg S i = n - 1 ↔
      (∀ (k : Fin n) (h : i < k), ⟨(i, k), h⟩ ∉ S) ∧
      (∀ (k : Fin n) (h : k < i), ⟨(k, i), h⟩ ∈ S) := by
  have hcompl : outDeg S i + outDeg (Finset.univ \ S) i = n - 1 := by
    set inc : Finset (Pair n) := Finset.univ.filter fun p : Pair n => p.1.1 = i ∨ p.1.2 = i
    have hinc_card : inc.card = n - 1 := by
      set other : Pair n → Fin n := fun p => if p.1.1 = i then p.1.2 else p.1.1
      have hbij : inc.card = (Finset.univ.erase i).card := by
        refine Finset.card_bij (fun p _ => other p) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          dsimp [other]; split_ifs with h
          · exact ne_of_gt (h ▸ p.2)
          · rcases hp.2 with h1 | h2
            · exact False.elim (h h1)
            · exact ne_of_lt (h2 ▸ p.2)
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_filter] at hp₁ hp₂
          dsimp [other] at heq
          rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
          · simp only [h1, h2, ↓reduceIte] at heq
            exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
          · have h2' : p₂.1.1 ≠ i := fun h => ne_of_lt p₂.2 (h.trans h2.symm)
            simp only [h1, h2', ↓reduceIte] at heq
            exact False.elim (lt_asymm (heq ▸ (h1 ▸ p₁.2)) (h2 ▸ p₂.2))
          · have h1' : p₁.1.1 ≠ i := fun h => ne_of_lt p₁.2 (h.trans h1.symm)
            simp only [h1', h2, ↓reduceIte] at heq
            exact False.elim (lt_asymm (heq ▸ (h1 ▸ p₁.2)) (h2 ▸ p₂.2))
          · have h1' : p₁.1.1 ≠ i := fun h => ne_of_lt p₁.2 (h.trans h1.symm)
            have h2' : p₂.1.1 ≠ i := fun h => ne_of_lt p₂.2 (h.trans h2.symm)
            simp only [h1', h2', ↓reduceIte] at heq
            exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
        · intro k hk
          rw [Finset.mem_erase] at hk
          rcases lt_or_gt_of_ne hk.1 with hlt | hgt
          · refine ⟨⟨(k, i), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
            dsimp [other]; simp [ne_of_lt hlt]
          · refine ⟨⟨(i, k), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
            dsimp [other]; simp
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    unfold outDeg
    rw [← hinc_card, ← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [inc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      by_cases hp : p ∈ S <;> tauto
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at h1 h2
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      by_cases hp : p ∈ S <;> simp_all
  have h0 := outDeg_eq_zero_iff (Finset.univ \ S) i
  constructor
  · intro h
    have hz : outDeg (Finset.univ \ S) i = 0 := by omega
    obtain ⟨h1, h2⟩ := h0.mp hz
    exact ⟨fun k hik => (Finset.mem_sdiff.mp (h1 k hik)).2,
      fun k hki => by by_contra hnot; exact h2 k hki (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)⟩
  · rintro ⟨h1, h2⟩
    have hz : outDeg (Finset.univ \ S) i = 0 := h0.mpr
      ⟨fun k hik => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1 k hik⟩,
       fun k hki hmem => (Finset.mem_sdiff.mp hmem).2 (h2 k hki)⟩
    omega

private lemma outDeg_zero_unique {n : ℕ} (S : Finset (Pair n)) {i j : Fin n}
    (hi : outDeg S i = 0) (hj : outDeg S j = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (outDeg_eq_zero_iff S j).mp hj |>.2 i hlt ((outDeg_eq_zero_iff S i).mp hi |>.1 j hlt)
  · exact (outDeg_eq_zero_iff S i).mp hi |>.2 j hgt ((outDeg_eq_zero_iff S j).mp hj |>.1 i hgt)

private lemma outDeg_insert_erase {n : ℕ} (S : Finset (Pair n)) (p q : Pair n)
    (hp : p ∈ S) (hq : q ∉ S) (hpq : p ≠ q) (u : Fin n) :
    outDeg (insert q (S.erase p)) u =
      outDeg S u + (if p.1.1 = u then 1 else 0) + (if q.1.2 = u then 1 else 0) -
        (if p.1.2 = u then 1 else 0) - (if q.1.1 = u then 1 else 0) := by
  unfold outDeg
  set f : Finset (Pair n) → Pair n → Prop := fun T r => (r ∉ T ∧ r.1.1 = u) ∨ (r ∈ T ∧ r.1.2 = u)
  set T' := insert q (S.erase p)
  have hcard : ∀ T : Finset (Pair n),
      (Finset.univ.filter fun r : Pair n => (r ∉ T ∧ r.1.1 = u) ∨ (r ∈ T ∧ r.1.2 = u)).card =
      ∑ r : Pair n, if (r ∉ T ∧ r.1.1 = u) ∨ (r ∈ T ∧ r.1.2 = u) then 1 else 0 := fun T => by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard T', hcard S]
  have hsplit : ∀ g : Pair n → ℕ,
      (∑ r : Pair n, g r) = g p + g q + ∑ r ∈ (Finset.univ.erase p).erase q, g r := by
    intro g
    have huniv : (Finset.univ : Finset (Pair n)) =
        insert p (insert q ((Finset.univ.erase p).erase q)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      by_cases h1 : r = p
      · exact Or.inl h1
      · by_cases h2 : r = q
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
    conv_lhs => rw [huniv, Finset.sum_insert (by simp [hpq]), Finset.sum_insert (by simp), ← add_assoc]
  rw [hsplit, hsplit]
  have hrest : (∑ r ∈ (Finset.univ.erase p).erase q,
        if (r ∉ T' ∧ r.1.1 = u) ∨ (r ∈ T' ∧ r.1.2 = u) then 1 else 0) =
      ∑ r ∈ (Finset.univ.erase p).erase q,
        if (r ∉ S ∧ r.1.1 = u) ∨ (r ∈ S ∧ r.1.2 = u) then 1 else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_erase] at hr
    have hmem : r ∈ T' ↔ r ∈ S := by
      simp [T', hr.1, hr.2.1]
    simp [hmem]
  rw [hrest]
  have hp_not_T' : p ∉ T' := by simp [T', hpq]
  have hq_in_T' : q ∈ T' := by simp [T']
  have hp_ne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  have hq_ne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  simp only [hp_not_T', hq_in_T', hp, hq, not_false_eq_true, not_true_eq_false, true_and,
    false_and, or_false, false_or]
  by_cases h1 : p.1.1 = u <;> by_cases h2 : p.1.2 = u <;>
    by_cases h3 : q.1.1 = u <;> by_cases h4 : q.1.2 = u <;>
    simp_all <;> omega

private lemma sep_diff_ge {n : ℕ} (lam : Fin n → ℕ) (s : ℕ)
    (hsep : ∀ i j : Fin n, j.val = i.val + 1 → lam j + s ≤ lam i)
    {i j : Fin n} (hij : i < j) :
    lam j + (j.val - i.val) * s ≤ lam i := by
  have hall : ∀ (d : ℕ) (a b : Fin n), b.val = a.val + d → lam b + d * s ≤ lam a := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab
      have hk_lt : a.val + d < n := by have := b.isLt; omega
      set k : Fin n := ⟨a.val + d, hk_lt⟩
      have hstep := hsep k b (by simp [k]; omega)
      have hik := ih a k (by simp [k])
      calc lam b + (d + 1) * s = (lam b + s) + d * s := by ring
        _ ≤ lam k + d * s := by omega
        _ ≤ lam a := hik
  exact hall (j.val - i.val) i j (by have : i.val < j.val := hij; omega)

/-- Unconditional positivity for `n = 3` (all 2-separated weights) and all `(n - 2)`-separated weights with `n ≥ 4`. -/
lemma hall_littlewood_pos_of_sep (n : ℕ) (hn3 : 3 ≤ n) (lam : Fin n → ℕ)
    (hsep : ∀ i j : Fin n, j.val = i.val + 1 → lam j + max 2 (n - 2) ≤ lam i)
    (P : MvPolynomial (Option (Fin n)) ℤ)
    (hP : P * vandermonde n = antisym n lam) :
    ∀ m, 0 ≤ P.coeff m := by
  classical
  have hvand_eq : vandermonde n = vandPoly (fun i : Fin n => X (some i)) := rfl
  have hS_pos : ∀ (e : Fin n → ℕ), (∀ i j : Fin n, i < j → e j < e i) →
      ∃ Q : MvPolynomial (Option (Fin n)) ℤ, IsNonneg Q ∧
        Q * vandermonde n = altPoly (fun i => X (some i)) e := fun e he =>
    schur_exists_nonneg n (fun i => X (some i)) (fun i => isNonneg_X (some i)) e he
  by_cases hn4 : n = 3
  · subst hn4
    have hstep : ∀ S : Finset (Pair 3),
        ∃ Q : MvPolynomial (Option (Fin 3)) ℤ, IsNonneg Q ∧
          Q * vandermonde 3 =
            X none ^ S.card * altPoly (fun i => X (some i)) (fun i => lam i + outDeg S i) := by
      intro S
      set e : Fin 3 → ℕ := fun i => lam i + outDeg S i
      by_cases hstrict : ∀ i j : Fin 3, i < j → e j < e i
      · obtain ⟨Q₀, hQ₀nn, hQ₀eq⟩ := hS_pos e hstrict
        refine ⟨X none ^ S.card * Q₀, isNonneg_mul (isNonneg_pow (isNonneg_X none) _) hQ₀nn, ?_⟩
        rw [mul_assoc, hQ₀eq]
      · push Not at hstrict
        obtain ⟨i, j, hij, hle⟩ := hstrict
        have hdiff := sep_diff_ge lam 2 (fun a b hab => by simpa using hsep a b hab) hij
        have hdj : outDeg S j ≤ 2 := outDeg_le S j
        have heq : e i = e j := by
          have : 1 ≤ j.val - i.val := by have : i.val < j.val := hij; omega
          have : 2 ≤ (j.val - i.val) * 2 := by omega
          dsimp [e] at hle ⊢; omega
        refine ⟨0, isNonneg_zero, ?_⟩
        rw [zero_mul, altPoly_eq_zero_of_eq _ e (ne_of_lt hij) heq, mul_zero]
    choose QS hQS_nn hQS_eq using hstep
    set Q : MvPolynomial (Option (Fin 3)) ℤ := ∑ S : Finset (Pair 3), QS S
    have hQeq : Q * vandermonde 3 = antisym 3 lam := by
      rw [antisym_eq_tournament_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ => hQS_eq S
    have hPQ : P = Q := mul_right_cancel₀ (vandermonde_ne_zero 3) (hP.trans hQeq.symm)
    rw [hPQ]
    exact isNonneg_sum _ _ fun S _ => hQS_nn S
  · have hn_ge4 : 4 ≤ n := by omega
    have hsep' : ∀ i j : Fin n, j.val = i.val + 1 → lam j + (n - 2) ≤ lam i := by
      intro i j hij
      have := hsep i j hij
      have hmax : max 2 (n - 2) = n - 2 := max_eq_right (by omega)
      rw [hmax] at this; exact this
    set Neg : Finset (Finset (Pair n)) := Finset.univ.filter fun S =>
      ∃ (i : Fin n) (hi : i.val + 1 < n),
        lam i = lam ⟨i.val + 1, hi⟩ + (n - 2) ∧
        outDeg S i = 0 ∧ outDeg S ⟨i.val + 1, hi⟩ = n - 1
    have hneg_unique : ∀ S ∈ Neg, ∃! i : Fin n, ∃ hi : i.val + 1 < n,
        lam i = lam ⟨i.val + 1, hi⟩ + (n - 2) ∧
        outDeg S i = 0 ∧ outDeg S ⟨i.val + 1, hi⟩ = n - 1 := by
      intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨i, hi, hlam, hz, hmax⟩ := hS.2
      exact ⟨i, ⟨hi, hlam, hz, hmax⟩, fun i' ⟨_, _, hz', _⟩ => outDeg_zero_unique S hz' hz⟩
    -- Define the 1-edge swap map on Neg (and identity outside Neg)
    let swapT (S : Finset (Pair n)) : Finset (Pair n) :=
      if hS : S ∈ Neg then
        let i := Classical.choose (Finset.mem_filter.mp hS).2
        if hi0 : i.val = 0 then
          insert ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
            (S.erase ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩)
        else
          have hi_lt : i.val + 1 < n := Classical.choose (Classical.choose_spec (Finset.mem_filter.mp hS).2)
          have hlt_lt : 0 < i.val := by omega
          insert ⟨(⟨0, by omega⟩, i), by simp [Fin.lt_def]; exact hlt_lt⟩
            (S.erase ⟨(⟨0, by omega⟩, ⟨i.val + 1, hi_lt⟩), by simp [Fin.lt_def]⟩)
      else S
    have hswap_props : ∀ S ∈ Neg,
        ∃ (i : Fin n) (hi : i.val + 1 < n),
          let j : Fin n := ⟨i.val + 1, hi⟩
          (swapT S).card = S.card ∧
          (∀ u : Fin n, lam u + outDeg (swapT S) u =
            (fun v => lam v + outDeg S v) (Equiv.swap i j u)) ∧
          (∀ a b : Fin n, a < b → lam b + outDeg (swapT S) b < lam a + outDeg (swapT S) a) ∧
          outDeg (swapT S) i = 1 ∧ outDeg (swapT S) j = n - 2 ∧
          (if hi0 : i.val = 0 then
              ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∉ swapT S ∧
              ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∈ swapT S ∧
              (∀ (m : Fin n) (hm : (⟨0, by omega⟩ : Fin n) < m), m.val ≠ 2 → ⟨(⟨0, by omega⟩, m), hm⟩ ∈ swapT S) ∧
              S = insert ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
                ((swapT S).erase ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩)
           else
              ⟨(⟨0, by omega⟩, i), by simp [Fin.lt_def]; omega⟩ ∈ swapT S ∧
              ⟨(⟨0, by omega⟩, j), by simp [j, Fin.lt_def]⟩ ∉ swapT S ∧
              (∀ (m : Fin n) (hm : j < m), ⟨(j, m), hm⟩ ∉ swapT S) ∧
              (∀ (m : Fin n) (hm : m < j), m.val ≠ 0 → ⟨(m, j), hm⟩ ∈ swapT S) ∧
              S = insert ⟨(⟨0, by omega⟩, j), by simp [j, Fin.lt_def]⟩
                ((swapT S).erase ⟨(⟨0, by omega⟩, i), by simp [Fin.lt_def]; omega⟩)) := by
      intro S hS
      have hspec := (Finset.mem_filter.mp hS).2
      set i : Fin n := Classical.choose hspec
      have hi_ex : ∃ hi : i.val + 1 < n, lam i = lam ⟨i.val + 1, hi⟩ + (n - 2) ∧
          outDeg S i = 0 ∧ outDeg S ⟨i.val + 1, hi⟩ = n - 1 := Classical.choose_spec hspec
      obtain ⟨hi, hlam, hzi, hmaxj⟩ := hi_ex
      set j : Fin n := ⟨i.val + 1, hi⟩
      have hij_lt : i < j := by simp [j, Fin.lt_def]
      have hzi_edges := (outDeg_eq_zero_iff S i).mp hzi
      have hmaxj_edges := (outDeg_eq_max_iff S j).mp hmaxj
      have hdeg_mid : ∀ u : Fin n, u ≠ i → u ≠ j → 1 ≤ outDeg S u ∧ outDeg S u ≤ n - 2 := by
        intro u hui huj
        constructor
        · by_contra h0
          have hu0 : outDeg S u = 0 := by omega
          exact hui (outDeg_zero_unique S hu0 hzi)
        · by_contra hbig
          have hle := outDeg_le S u
          have humax : outDeg S u = n - 1 := by omega
          have hmax_u := (outDeg_eq_max_iff S u).mp humax
          rcases lt_or_gt_of_ne huj with hlt | hgt
          · exact hmax_u.1 j hlt (hmaxj_edges.2 u hlt)
          · exact hmaxj_edges.1 u hgt (hmax_u.2 j hgt)
      by_cases hi0 : i.val = 0
      · have hi_eq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj_eq1 : j = ⟨1, by omega⟩ := Fin.ext (by simp [j, hi0])
        set p : Pair n := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
        set q : Pair n := ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
        have hswap_eq : swapT S = insert q (S.erase p) := by
          dsimp only [swapT]; rw [dif_pos hS]
          change (if _ : i.val = 0 then insert q (S.erase p) else _) = _
          rw [dif_pos hi0]
        have hp_in : p ∈ S := by
          have := hzi_edges.1 ⟨2, by omega⟩ (by rw [hi_eq0]; simp [Fin.lt_def])
          simpa [p, hi_eq0] using this
        have hq_not : q ∉ S := by
          have := hmaxj_edges.1 ⟨2, by omega⟩ (by rw [hj_eq1]; simp [Fin.lt_def])
          simpa [q, hj_eq1] using this
        have hpq : p ≠ q := by
          intro h; have := congrArg (fun r : Pair n => r.1.1.val) h; simp [p, q] at this
        have hcard : (swapT S).card = S.card := by
          rw [hswap_eq, Finset.card_insert_of_notMem (by simp [hq_not]),
            Finset.card_erase_of_mem hp_in]; have := Finset.card_pos.mpr ⟨p, hp_in⟩; omega
        have hdeg_eq : ∀ u : Fin n, outDeg (swapT S) u =
            if u = i then 1 else if u = j then n - 2 else outDeg S u := by
          intro u
          rw [hswap_eq, outDeg_insert_erase S p q hp_in hq_not hpq u]
          by_cases hui : u = i
          · subst hui
            have h1 : p.1.1 = i := hi_eq0.symm
            have h2 : p.1.2 ≠ i := by intro h; have := congrArg Fin.val h; simp [p, hi0] at this
            have h3 : q.1.1 ≠ i := by intro h; have := congrArg Fin.val h; simp [q, hi0] at this
            have h4 : q.1.2 ≠ i := by intro h; have := congrArg Fin.val h; simp [q, hi0] at this
            simp [h1, h2, h3, h4, hzi]
          · by_cases huj : u = j
            · subst huj
              have h1 : p.1.1 ≠ j := by intro h; have := congrArg Fin.val h; simp [p, j, hi0] at this
              have h2 : p.1.2 ≠ j := by intro h; have := congrArg Fin.val h; simp [p, j, hi0] at this
              have h3 : q.1.1 = j := hj_eq1.symm
              have h4 : q.1.2 ≠ j := by intro h; have := congrArg Fin.val h; simp [q, j, hi0] at this
              simp [hui, h1, h2, h3, h4, hmaxj]; omega
            · have h1 : p.1.1 ≠ u := by dsimp [p]; rw [← hi_eq0]; exact Ne.symm hui
              have h3 : q.1.1 ≠ u := by dsimp [q]; rw [← hj_eq1]; exact Ne.symm huj
              have h24 : p.1.2 = q.1.2 := rfl
              simp only [hui, huj, ↓reduceIte, h1, h3]
              by_cases hu2 : p.1.2 = u
              · have hq2 : q.1.2 = u := h24.symm.trans hu2
                simp [hu2, hq2]
              · have hq2 : q.1.2 ≠ u := fun h => hu2 (h24.trans h)
                simp [hu2, hq2]
        refine ⟨i, hi, hcard, ?_, ?_, ?_, ?_, ?_⟩
        · intro u
          change lam u + outDeg (swapT S) u =
            lam (Equiv.swap i j u) + outDeg S (Equiv.swap i j u)
          rw [hdeg_eq u]
          by_cases hui : u = i
          · subst hui; simp [Equiv.swap_apply_left, hmaxj, hlam]; omega
          · by_cases huj : u = j
            · subst huj; simp [hui, Equiv.swap_apply_right, hzi, hlam]
            · simp [hui, huj, Equiv.swap_apply_of_ne_of_ne hui huj]
        · intro a b hab
          rw [hdeg_eq a, hdeg_eq b]
          have hda := hdeg_mid a
          have hdb := hdeg_mid b
          have hsep_ab := sep_diff_ge lam (n - 2) hsep' hab
          have hab_val : a.val < b.val := hab
          by_cases ha_i : a = i
          · subst ha_i
            by_cases hb_j : b = j
            · subst hb_j; simp only [↓reduceIte, ne_of_gt hij_lt]; omega
            · have hb_ge2 : 2 ≤ b.val := by
                have : b.val ≠ 0 := fun h => ne_of_lt hab (hi_eq0.trans (Fin.ext h).symm)
                have : b.val ≠ 1 := fun h => hb_j (Fin.ext (by simp [j, hi0, h]))
                omega
              have hdb' := hdb (ne_of_gt hab) hb_j
              have : 2 * (n - 2) ≤ (b.val - i.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
              simp only [↓reduceIte, ne_of_gt hab, hb_j]
              omega
          · by_cases ha_j : a = j
            · subst ha_j
              have hb_ne_i : b ≠ i := ne_of_gt (lt_trans hij_lt hab)
              have hb_ne_j : b ≠ j := ne_of_gt hab
              have hdb' := hdb hb_ne_i hb_ne_j
              have : 1 * (n - 2) ≤ (b.val - j.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
              simp only [ha_i, ↓reduceIte, hb_ne_i, hb_ne_j]
              omega
            · have hb_ne_i : b ≠ i := by
                intro h; subst h; simp [hi0] at hab_val
              have hb_ne_j : b ≠ j := by
                intro h; subst h
                have : a.val = 0 := by simp [j, hi0] at hab_val; omega
                exact ha_i (Fin.ext (by omega))
              have hda' := hda ha_i ha_j
              have hdb' := hdb hb_ne_i hb_ne_j
              have : 1 * (n - 2) ≤ (b.val - a.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
              simp only [ha_i, ha_j, hb_ne_i, hb_ne_j, ↓reduceIte]
              omega
        · simp [hdeg_eq i]
        · change outDeg (swapT S) j = n - 2
          rw [hdeg_eq j]; simp [ne_of_gt hij_lt]
        · rw [dif_pos hi0]
          refine ⟨?_, ?_, fun m hm hm2 => ?_, ?_⟩
          · change p ∉ swapT S; rw [hswap_eq]; simp [hpq]
          · change q ∈ swapT S; rw [hswap_eq]; simp
          · rw [hswap_eq]
            have hne_p : (⟨(⟨0, by omega⟩, m), hm⟩ : Pair n) ≠ p := by
              intro h; have := congrArg (fun r : Pair n => r.1.2.val) h; exact hm2 this
            have hm_in : (⟨(⟨0, by omega⟩, m), hm⟩ : Pair n) ∈ S := by
              have := hzi_edges.1 m (by rw [hi_eq0]; exact hm)
              simpa [hi_eq0] using this
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_p, hm_in⟩)
          · change S = insert p ((swapT S).erase q)
            ext r
            rw [hswap_eq]
            simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hrp : r = p
            · subst hrp; simp [hp_in]
            · by_cases hrq : r = q
              · subst hrq; simp [hq_not, hpq.symm]
              · simp [hrp, hrq]
      · have hi_pos : 0 < i.val := by omega
        set p : Pair n := ⟨(⟨0, by omega⟩, j), by simp [j, Fin.lt_def]⟩
        set q : Pair n := ⟨(⟨0, by omega⟩, i), by simp [Fin.lt_def]; omega⟩
        have hswap_eq : swapT S = insert q (S.erase p) := by
          dsimp only [swapT]; rw [dif_pos hS]
          change (if _ : i.val = 0 then _ else insert q (S.erase p)) = _
          rw [dif_neg hi0]
        have hp_in : p ∈ S := hmaxj_edges.2 ⟨0, by omega⟩ (by simp [j, Fin.lt_def])
        have hq_not : q ∉ S := hzi_edges.2 ⟨0, by omega⟩ (by simp [Fin.lt_def]; omega)
        have hpq : p ≠ q := by
          intro h; have := congrArg (fun r : Pair n => r.1.2.val) h; simp [p, q, j] at this
        have hcard : (swapT S).card = S.card := by
          rw [hswap_eq, Finset.card_insert_of_notMem (by simp [hq_not]),
            Finset.card_erase_of_mem hp_in]; have := Finset.card_pos.mpr ⟨p, hp_in⟩; omega
        have hdeg_eq : ∀ u : Fin n, outDeg (swapT S) u =
            if u = i then 1 else if u = j then n - 2 else outDeg S u := by
          intro u
          rw [hswap_eq, outDeg_insert_erase S p q hp_in hq_not hpq u]
          by_cases hui : u = i
          · subst hui
            have h1 : p.1.1 ≠ i := by intro h; have := congrArg Fin.val h; simp [p] at this; omega
            have h2 : p.1.2 ≠ i := ne_of_gt hij_lt
            have h3 : q.1.1 ≠ i := by intro h; have := congrArg Fin.val h; simp [q] at this; omega
            have h4 : q.1.2 = i := rfl
            simp [h1, h2, h3, h4, hzi]
          · by_cases huj : u = j
            · subst huj
              have h1 : p.1.1 ≠ j := by intro h; have := congrArg Fin.val h; simp [p, j] at this
              have h2 : p.1.2 = j := rfl
              have h3 : q.1.1 ≠ j := by intro h; have := congrArg Fin.val h; simp [q, j] at this
              have h4 : q.1.2 ≠ j := ne_of_lt hij_lt
              simp [hui, h1, h2, h3, h4, hmaxj]; omega
            · have h2 : p.1.2 ≠ u := Ne.symm huj
              have h4 : q.1.2 ≠ u := Ne.symm hui
              have h13 : p.1.1 = q.1.1 := rfl
              simp only [hui, huj, ↓reduceIte, h2, h4]
              by_cases hu0 : p.1.1 = u
              · have hq1 : q.1.1 = u := h13.symm.trans hu0
                simp [hu0, hq1]
              · have hq1 : q.1.1 ≠ u := fun h => hu0 (h13.trans h)
                simp [hu0, hq1]
        refine ⟨i, hi, hcard, ?_, ?_, ?_, ?_, ?_⟩
        · intro u
          change lam u + outDeg (swapT S) u =
            lam (Equiv.swap i j u) + outDeg S (Equiv.swap i j u)
          rw [hdeg_eq u]
          by_cases hui : u = i
          · subst hui; simp [Equiv.swap_apply_left, hmaxj, hlam]; omega
          · by_cases huj : u = j
            · subst huj; simp [hui, Equiv.swap_apply_right, hzi, hlam]
            · simp [hui, huj, Equiv.swap_apply_of_ne_of_ne hui huj]
        · intro a b hab
          rw [hdeg_eq a, hdeg_eq b]
          have hda := hdeg_mid a
          have hdb := hdeg_mid b
          have hsep_ab := sep_diff_ge lam (n - 2) hsep' hab
          have hab_val : a.val < b.val := hab
          by_cases ha_i : a = i
          · subst ha_i
            by_cases hb_j : b = j
            · subst hb_j; simp only [↓reduceIte, ne_of_gt hij_lt]; omega
            · have hb_ge : i.val + 2 ≤ b.val := by
                have : b.val ≠ i.val + 1 := fun h => hb_j (Fin.ext (by simp [j, h]))
                omega
              have hdb' := hdb (ne_of_gt hab) hb_j
              have : 2 * (n - 2) ≤ (b.val - i.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
              simp only [↓reduceIte, ne_of_gt hab, hb_j]
              omega
          · by_cases ha_j : a = j
            · subst ha_j
              have hb_ne_i : b ≠ i := ne_of_gt (lt_trans hij_lt hab)
              have hb_ne_j : b ≠ j := ne_of_gt hab
              have hdb' := hdb hb_ne_i hb_ne_j
              have : 1 * (n - 2) ≤ (b.val - j.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
              simp only [ha_i, ↓reduceIte, hb_ne_i, hb_ne_j]
              omega
            · by_cases hb_i : b = i
              · subst hb_i
                have hda' := hda ha_i ha_j
                have : 1 * (n - 2) ≤ (i.val - a.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
                simp only [ha_i, ha_j, ↓reduceIte]
                omega
              · by_cases hb_j : b = j
                · subst hb_j
                  have ha_le : a.val + 2 ≤ j.val := by
                    have : a.val ≠ i.val := fun h => ha_i (Fin.ext h)
                    simp only [j] at hab_val ⊢; omega
                  have hda' := hda ha_i ha_j
                  have : 2 * (n - 2) ≤ (j.val - a.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
                  simp only [ha_i, ha_j, hb_i, ↓reduceIte]
                  omega
                · have hda' := hda ha_i ha_j
                  have hdb' := hdb hb_i hb_j
                  have : 1 * (n - 2) ≤ (b.val - a.val) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
                  simp only [ha_i, ha_j, hb_i, hb_j, ↓reduceIte]
                  omega
        · simp [hdeg_eq i]
        · change outDeg (swapT S) j = n - 2
          rw [hdeg_eq j]; simp [ne_of_gt hij_lt]
        · rw [dif_neg hi0]
          refine ⟨?_, ?_, fun m hm => ?_, fun m hm hm0 => ?_, ?_⟩
          · change q ∈ swapT S; rw [hswap_eq]; simp
          · change p ∉ swapT S; rw [hswap_eq]; simp [hpq]
          · change (⟨(j, m), hm⟩ : Pair n) ∉ swapT S
            rw [hswap_eq]
            have hne_q : (⟨(j, m), hm⟩ : Pair n) ≠ q := by
              intro h; have := congrArg (fun r : Pair n => r.1.1.val) h; simp [q, j] at this
            simp only [Finset.mem_insert, Finset.mem_erase, hne_q, false_or]
            intro hmem; exact hmaxj_edges.1 m hm hmem.2
          · change (⟨(m, j), hm⟩ : Pair n) ∈ swapT S
            rw [hswap_eq]
            have hne_p : (⟨(m, j), hm⟩ : Pair n) ≠ p := by
              intro h; have := congrArg (fun r : Pair n => r.1.1.val) h; exact hm0 this
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_p, hmaxj_edges.2 m hm⟩)
          · change S = insert p ((swapT S).erase q)
            ext r
            rw [hswap_eq]
            simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hrp : r = p
            · subst hrp; simp [hp_in]
            · by_cases hrq : r = q
              · subst hrq; simp [hq_not, hpq.symm]
              · simp [hrp, hrq]
    have hdisj : Disjoint Neg (Neg.image swapT) := by
      rw [Finset.disjoint_left]
      intro T hTneg hTimg
      rw [Finset.mem_image] at hTimg
      obtain ⟨S, hSneg, rfl⟩ := hTimg
      obtain ⟨_, _, _, _, hstrict, _, _, _⟩ := hswap_props S hSneg
      rw [Finset.mem_filter] at hTneg
      obtain ⟨i', hi', hlam', hz', hmax'⟩ := hTneg.2
      have hlt := hstrict i' ⟨i'.val + 1, hi'⟩ (by simp [Fin.lt_def])
      omega
    have hinj : Set.InjOn swapT (Neg : Set (Finset (Pair n))) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      obtain ⟨i₁, hi₁, _, _, _, hd1_i, hd1_j, hedge1⟩ := hswap_props S₁ hS₁
      obtain ⟨i₂, hi₂, _, _, _, hd2_i, hd2_j, hedge2⟩ := hswap_props S₂ hS₂
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hcase : ∀ (A B : Finset (Pair n)) (a b : Fin n) (ha : a.val + 1 < n) (hb : b.val + 1 < n),
            a < b → swapT A = swapT B →
            outDeg (swapT A) ⟨a.val + 1, ha⟩ = n - 2 →
            outDeg (swapT B) b = 1 →
            (if ha0 : a.val = 0 then
                ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∉ swapT A ∧
                ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∈ swapT A ∧
                (∀ (m : Fin n) (hm : (⟨0, by omega⟩ : Fin n) < m), m.val ≠ 2 → ⟨(⟨0, by omega⟩, m), hm⟩ ∈ swapT A) ∧
                A = insert ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
                  ((swapT A).erase ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩)
             else
                ⟨(⟨0, by omega⟩, a), by simp [Fin.lt_def]; omega⟩ ∈ swapT A ∧
                ⟨(⟨0, by omega⟩, ⟨a.val + 1, ha⟩), by simp [Fin.lt_def]⟩ ∉ swapT A ∧
                (∀ (m : Fin n) (hm : ⟨a.val + 1, ha⟩ < m), ⟨(⟨a.val + 1, ha⟩, m), hm⟩ ∉ swapT A) ∧
                (∀ (m : Fin n) (hm : m < ⟨a.val + 1, ha⟩), m.val ≠ 0 → ⟨(m, ⟨a.val + 1, ha⟩), hm⟩ ∈ swapT A) ∧
                A = insert ⟨(⟨0, by omega⟩, ⟨a.val + 1, ha⟩), by simp [Fin.lt_def]⟩
                  ((swapT A).erase ⟨(⟨0, by omega⟩, a), by simp [Fin.lt_def]; omega⟩)) →
            (if hb0 : b.val = 0 then
                ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∉ swapT B ∧
                ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩ ∈ swapT B ∧
                (∀ (m : Fin n) (hm : (⟨0, by omega⟩ : Fin n) < m), m.val ≠ 2 → ⟨(⟨0, by omega⟩, m), hm⟩ ∈ swapT B) ∧
                B = insert ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
                  ((swapT B).erase ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩)
             else
                ⟨(⟨0, by omega⟩, b), by simp [Fin.lt_def]; omega⟩ ∈ swapT B ∧
                ⟨(⟨0, by omega⟩, ⟨b.val + 1, hb⟩), by simp [Fin.lt_def]⟩ ∉ swapT B ∧
                (∀ (m : Fin n) (hm : ⟨b.val + 1, hb⟩ < m), ⟨(⟨b.val + 1, hb⟩, m), hm⟩ ∉ swapT B) ∧
                (∀ (m : Fin n) (hm : m < ⟨b.val + 1, hb⟩), m.val ≠ 0 → ⟨(m, ⟨b.val + 1, hb⟩), hm⟩ ∈ swapT B) ∧
                B = insert ⟨(⟨0, by omega⟩, ⟨b.val + 1, hb⟩), by simp [Fin.lt_def]⟩
                  ((swapT B).erase ⟨(⟨0, by omega⟩, b), by simp [Fin.lt_def]; omega⟩)) →
            False := by
          intro A B a b ha hb hab hAB hda_j hdb_i hea heb
          have hb_ne0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
          rw [dif_neg hb_ne0] at heb
          by_cases hstep : b.val = a.val + 1
          · have hbeq : b = ⟨a.val + 1, ha⟩ := Fin.ext hstep
            rw [← hAB, hbeq] at hdb_i
            omega
          · have hlt_j : (⟨a.val + 1, ha⟩ : Fin n) < ⟨b.val + 1, hb⟩ := by
              have : a.val < b.val := hab
              simp only [Fin.lt_def]; omega
            by_cases ha0 : a.val = 0
            · rw [dif_pos ha0] at hea
              have hb_ge2 : 2 ≤ b.val := by omega
              have hnot_in : (⟨(⟨0, by omega⟩, ⟨b.val + 1, hb⟩), by simp [Fin.lt_def]⟩ : Pair n) ∉ swapT B :=
                heb.2.1
              have hin : (⟨(⟨0, by omega⟩, ⟨b.val + 1, hb⟩), by simp [Fin.lt_def]⟩ : Pair n) ∈ swapT A :=
                hea.2.2.1 ⟨b.val + 1, hb⟩ (by simp [Fin.lt_def]) (by dsimp; omega)
              rw [hAB] at hin; exact hnot_in hin
            · rw [dif_neg ha0] at hea
              have hnot_in := hea.2.2.1 ⟨b.val + 1, hb⟩ hlt_j
              have hin := heb.2.2.2.1 ⟨a.val + 1, ha⟩ hlt_j (by simp)
              rw [hAB] at hnot_in; exact hnot_in hin
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hcase S₁ S₂ i₁ i₂ hi₁ hi₂ hlt hEq hd1_j hd2_i hedge1 hedge2
        · exact hcase S₂ S₁ i₂ i₁ hi₂ hi₁ hgt hEq.symm hd2_j hd1_i hedge2 hedge1
      subst hi_eq
      by_cases hi0 : i₁.val = 0
      · rw [dif_pos hi0] at hedge1 hedge2
        rw [hedge1.2.2.2, hedge2.2.2.2, hEq]
      · rw [dif_neg hi0] at hedge1 hedge2
        rw [hedge1.2.2.2.2, hedge2.2.2.2.2, hEq]
    set term : Finset (Pair n) → MvPolynomial (Option (Fin n)) ℤ := fun S =>
      X none ^ S.card * altPoly (fun i => X (some i)) (fun i => lam i + outDeg S i)
    have hcancel : ∑ S ∈ Neg ∪ Neg.image swapT, term S = 0 := by
      rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS => ?_
      obtain ⟨i, hi, hcard, hdeg_swap, _, _, _, _⟩ := hswap_props S hS
      set j : Fin n := ⟨i.val + 1, hi⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
      have hfun : (fun u => lam u + outDeg (swapT S) u) =
          (fun v => lam v + outDeg S v) ∘ Equiv.swap i j := funext hdeg_swap
      dsimp [term]
      rw [hcard, hfun, altPoly_comp_swap _ _ hij, mul_neg, add_neg_cancel]
    set Rest : Finset (Finset (Pair n)) := Finset.univ \ (Neg ∪ Neg.image swapT)
    have hrest_pos : ∀ S ∈ Rest,
        ∃ Q : MvPolynomial (Option (Fin n)) ℤ, IsNonneg Q ∧ Q * vandermonde n = term S := by
      intro S hS
      have hnot_neg : S ∉ Neg := fun h => (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_left _ h)
      set e : Fin n → ℕ := fun i => lam i + outDeg S i
      by_cases hstrict : ∀ a b : Fin n, a < b → e b < e a
      · obtain ⟨Q₀, hQ₀nn, hQ₀eq⟩ := hS_pos e hstrict
        refine ⟨X none ^ S.card * Q₀, isNonneg_mul (isNonneg_pow (isNonneg_X none) _) hQ₀nn, ?_⟩
        dsimp [term]; rw [mul_assoc, hQ₀eq]
      · push Not at hstrict
        obtain ⟨a, b, hab, hle⟩ := hstrict
        have hsep_ab := sep_diff_ge lam (n - 2) hsep' hab
        have hdb := outDeg_le S b
        have hab_val : a.val < b.val := hab
        have heq_ab : e a = e b := by
          by_contra hne_ab
          have hlt_ab : e a < e b := by omega
          by_cases hstep : b.val = a.val + 1
          · have hbeq : b = ⟨a.val + 1, by omega⟩ := Fin.ext hstep
            have hlam_eq : lam a = lam ⟨a.val + 1, by omega⟩ + (n - 2) := by
              have h1 := hsep' a ⟨a.val + 1, by omega⟩ (by simp)
              rw [hbeq] at hlt_ab hdb
              dsimp [e] at hlt_ab
              omega
            have hda0 : outDeg S a = 0 := by
              rw [hbeq] at hlt_ab hdb
              dsimp [e] at hlt_ab
              omega
            have hdbmax : outDeg S ⟨a.val + 1, by omega⟩ = n - 1 := by
              rw [hbeq] at hlt_ab hdb
              dsimp [e] at hlt_ab
              omega
            exact hnot_neg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by omega, hlam_eq, hda0, hdbmax⟩)
          · have hge2 : 2 ≤ b.val - a.val := by omega
            have : 2 * (n - 2) ≤ (b.val - a.val) * (n - 2) := Nat.mul_le_mul_right _ hge2
            dsimp [e] at hlt_ab
            omega
        refine ⟨0, isNonneg_zero, ?_⟩
        dsimp [term]
        rw [zero_mul, altPoly_eq_zero_of_eq _ e (ne_of_lt hab) heq_ab, mul_zero]
    choose QR hQR_nn hQR_eq using fun S : {S // S ∈ Rest} => hrest_pos S.1 S.2
    set Q : MvPolynomial (Option (Fin n)) ℤ := ∑ S : {S // S ∈ Rest}, QR S
    have hQeq : Q * vandermonde n = antisym n lam := by
      rw [antisym_eq_tournament_sum]
      have hpart : (∑ S : Finset (Pair n), term S) =
          (∑ S ∈ Neg ∪ Neg.image swapT, term S) + ∑ S ∈ Rest, term S := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S; simp
      change Q * vandermonde n = ∑ S : Finset (Pair n), term S
      rw [hpart, hcancel, zero_add]
      dsimp [Q]
      rw [Finset.sum_mul, ← Finset.sum_coe_sort Rest term]
      exact Finset.sum_congr rfl fun S _ => hQR_eq S
    have hPQ : P = Q := mul_right_cancel₀ (vandermonde_ne_zero n) (hP.trans hQeq.symm)
    rw [hPQ]
    exact isNonneg_sum _ _ fun S _ => hQR_nn S

theorem main : H1 → H2 → OMA.R_mo_190646_R1.H2 := by
  intro h1 h2 n hn3 lam hlam P hP m
  by_cases hsep : ∀ i j : Fin n, j.val = i.val + 1 → lam j + max 2 (n - 2) ≤ lam i
  · exact hall_littlewood_pos_of_sep n hn3 lam hsep P hP m
  · push Not at hsep
    have hn5 : 5 ≤ n := by
      obtain ⟨i, j, hij, hlt⟩ := hsep
      have h2 := hlam i j hij
      have : max 2 (n - 2) > 2 := by omega
      omega
    by_cases hn_eq5 : n = 5
    · subst hn_eq5
      obtain ⟨i, j, hij, hlt⟩ := hsep
      exact h1 lam hlam ⟨i, j, hij, by simpa using hlt⟩ P hP m
    · obtain ⟨i, j, hij, hlt⟩ := hsep
      have hmax : max 2 (n - 2) = n - 2 := max_eq_right (by omega)
      rw [hmax] at hlt
      exact h2 n (by omega) lam hlam ⟨i, j, hij, hlt⟩ P hP m

end OMA.R_mo_190646_R1_H2_R1
