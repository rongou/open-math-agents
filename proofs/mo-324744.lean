import OMAStatements.S_mo_324744
import Mathlib

namespace OMA.Proof_mo_324744

open OMA.S_mo_324744
open scoped BigOperators Matrix

/-! ### Part 1: Binomial identities (`cz`), Vandermonde, and matrix factorizations -/

private lemma cz_eq_zero_of_lt {a : ℕ} {b : ℤ} (hb : b < 0) : cz a b = 0 := by
  unfold cz; rw [if_neg (by omega)]

private lemma cz_eq_zero_of_gt {a : ℕ} {b : ℤ} (hb : (a : ℤ) < b) : cz a b = 0 := by
  unfold cz
  by_cases h0 : 0 ≤ b
  · rw [if_pos h0]
    have hgt : a < b.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  · rw [if_neg h0]

private lemma cz_nat (a b : ℕ) : cz a (b : ℤ) = (a.choose b : ℤ) := by
  unfold cz
  rw [if_pos (Int.natCast_nonneg b), Int.toNat_natCast]

private lemma cz_symm (a : ℕ) (b : ℤ) : cz a ((a : ℤ) - b) = cz a b := by
  by_cases h0 : b < 0
  · rw [cz_eq_zero_of_lt h0, cz_eq_zero_of_gt (by omega)]
  · by_cases h1 : (a : ℤ) < b
    · rw [cz_eq_zero_of_gt h1, cz_eq_zero_of_lt (by omega)]
    · have hb_nn : 0 ≤ b := by omega
      have hba : b.toNat ≤ a := by omega
      have h1' : (a : ℤ) - b = ((a - b.toNat : ℕ) : ℤ) := by omega
      have h2' : b = (b.toNat : ℤ) := by omega
      rw [h1', cz_nat, Nat.choose_symm hba, ← cz_nat, ← h2']

private lemma cz_pascal (a : ℕ) (b : ℤ) : cz (a + 1) b = cz a b + cz a (b - 1) := by
  by_cases h0 : b < 0
  · rw [cz_eq_zero_of_lt h0, cz_eq_zero_of_lt h0, cz_eq_zero_of_lt (by omega)]; ring
  · by_cases hb0 : b = 0
    · subst hb0
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, cz_nat, cz_nat, cz_eq_zero_of_lt (by omega)]
      simp
    · have hpos : 1 ≤ b := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, b = ((k + 1 : ℕ) : ℤ) := ⟨(b - 1).toNat, by omega⟩
      rw [hk, cz_nat, cz_nat, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, cz_nat]
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma cz_vandermonde_aux (a b : ℕ) (s : ℤ) (N : ℕ) (hN : a ≤ N) :
    ∑ k ∈ Finset.range (N + 1), cz a (k : ℤ) * cz b (s - (k : ℤ)) = cz (a + b) s := by
  induction a generalizing s N with
  | zero =>
    rw [Finset.sum_range_succ', cz_nat, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero, zero_add]
    have hrest : ∑ k ∈ Finset.range N, cz 0 ((k + 1 : ℕ) : ℤ) * cz b (s - ((k + 1 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [cz_eq_zero_of_gt (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ)), zero_mul]
    rw [hrest, zero_add]
  | succ a ih =>
    have hsplit : ∑ k ∈ Finset.range (N + 1), cz (a + 1) (k : ℤ) * cz b (s - (k : ℤ)) =
        (∑ k ∈ Finset.range (N + 1), cz a (k : ℤ) * cz b (s - (k : ℤ))) +
        (∑ k ∈ Finset.range (N + 1), cz a ((k : ℤ) - 1) * cz b (s - (k : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [cz_pascal]; ring
    rw [hsplit, ih s N (by omega)]
    have hshift : ∑ k ∈ Finset.range (N + 1), cz a ((k : ℤ) - 1) * cz b (s - (k : ℤ)) =
        ∑ k ∈ Finset.range N, cz a (k : ℤ) * cz b ((s - 1) - (k : ℤ)) := by
      rw [Finset.sum_range_succ']
      rw [Nat.cast_zero, cz_eq_zero_of_lt (by omega : (0 : ℤ) - 1 < 0), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        show s - ((k + 1 : ℕ) : ℤ) = (s - 1) - (k : ℤ) by omega]
    have hN1 : N = (N - 1) + 1 := by omega
    rw [hshift, hN1, ih (s - 1) (N - 1) (by omega), show a + 1 + b = (a + b) + 1 by omega, cz_pascal]

private lemma cz_vandermonde_shift (a b : ℕ) (p q : ℤ) (N : ℕ) (hp : 0 ≤ p) (hN : p + a ≤ N) :
    ∑ c ∈ Finset.range (N + 1), cz a ((c : ℤ) - p) * cz b ((c : ℤ) - q) =
      cz (a + b) ((a : ℤ) + p - q) := by
  have h1 : ∑ c ∈ Finset.range (N + 1), cz a ((c : ℤ) - p) * cz b ((c : ℤ) - q) =
      ∑ c ∈ Finset.range (N + 1), cz a ((a : ℤ) - ((c : ℤ) - p)) * cz b ((c : ℤ) - q) := by
    refine Finset.sum_congr rfl fun c _ => by rw [cz_symm]
  -- Direct change of variable k = c - p (using p : ℕ since hp : 0 ≤ p)
  obtain ⟨pn, rfl⟩ : ∃ pn : ℕ, p = (pn : ℤ) := ⟨p.toNat, by omega⟩
  have hsplit : ∑ c ∈ Finset.range (N + 1), cz a ((c : ℤ) - (pn : ℤ)) * cz b ((c : ℤ) - q) =
      ∑ k ∈ Finset.range (N - pn + 1), cz a (k : ℤ) * cz b ((k : ℤ) + (pn : ℤ) - q) := by
    have hN' : N + 1 = pn + (N - pn + 1) := by omega
    rw [hN', Finset.sum_range_add]
    have hlo : ∑ c ∈ Finset.range pn, cz a ((c : ℤ) - (pn : ℤ)) * cz b ((c : ℤ) - q) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have := Finset.mem_range.mp hc
      rw [cz_eq_zero_of_lt (by omega : (c : ℤ) - (pn : ℤ) < 0), zero_mul]
    rw [hlo, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((pn + k : ℕ) : ℤ) - (pn : ℤ) = (k : ℤ) by omega,
      show ((pn + k : ℕ) : ℤ) - q = (k : ℤ) + (pn : ℤ) - q by omega]
  rw [hsplit]
  have hsym : ∑ k ∈ Finset.range (N - pn + 1), cz a (k : ℤ) * cz b ((k : ℤ) + (pn : ℤ) - q) =
      ∑ k ∈ Finset.range (N - pn + 1), cz a (k : ℤ) * cz b (((b : ℤ) - (pn : ℤ) + q) - (k : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← cz_symm b ((k : ℤ) + (pn : ℤ) - q)]
    congr 2; ring
  rw [hsym, cz_vandermonde_aux a b ((b : ℤ) - (pn : ℤ) + q) (N - pn) (by omega),
    ← cz_symm (a + b)]
  congr 1; push_cast; ring

/-- The n x (2n-1) binomial matrix L_{i, c} = C(i, c - i). -/
private def Lmat (n : ℕ) : Matrix (Fin n) (Fin (2 * n - 1)) ℤ :=
  Matrix.of fun i c => cz i.val ((c.val : ℤ) - i.val)

/-- Lower triangular matrix T_{a, b} = 1 if a = b, 2 if a > b, 0 if a < b. -/
private def Tmat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b => if a = b then 1 else if b < a then 2 else 0

/-- Lower unitriangular bidiagonal matrix Uinv_{i, k} = delta_{i,k} - 2 delta_{i, k+1}. -/
private def Uinv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => if i = k then 1 else if k.val + 1 = i.val then -2 else 0

private lemma Uinv_det (n : ℕ) : (Uinv n).det = 1 := by
  rw [← Matrix.det_transpose]
  have hlt : (Uinv n)ᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Matrix.transpose_apply, Uinv, Matrix.of_apply]
    have h1 : j ≠ i := ne_of_lt hij
    have h2 : i.val + 1 ≠ j.val := by
      have : j.val < i.val := hij
      omega
    rw [if_neg h1, if_neg h2]
  rw [Matrix.det_of_isUpperTriangular hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Uinv]

private lemma L_mul_Lt_eq_M2t {n : ℕ} (hn : 1 ≤ n) :
    Lmat n * (Lmat n)ᵀ = (M2 n)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Lmat, M2, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun c => cz i.val ((c : ℤ) - i.val) * cz j.val ((c : ℤ) - j.val))]
  have hm : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  rw [hm, cz_vandermonde_shift i.val j.val i.val j.val (2 * n - 2) (by omega) (by omega)]
  congr 1 <;> omega

private lemma L_mul_T_entry {n : ℕ} (_hn : 1 ≤ n) (i : Fin n) (b : Fin (2 * n - 1)) :
    (Lmat n * Tmat (2 * n - 1)) i b =
      cz i.val ((b.val : ℤ) - i.val) +
      2 * ∑ a ∈ Finset.range (2 * n - 1), if b.val < a then cz i.val ((a : ℤ) - i.val) else 0 := by
  simp only [Matrix.mul_apply, Lmat, Tmat, Matrix.of_apply, Fin.ext_iff, Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun a => cz i.val ((a : ℤ) - i.val) *
      (if a = b.val then (1 : ℤ) else if b.val < a then 2 else 0))]
  have h1 : ∑ a ∈ Finset.range (2 * n - 1), cz i.val ((a : ℤ) - i.val) *
      (if a = b.val then (1 : ℤ) else if b.val < a then 2 else 0) =
      (∑ a ∈ Finset.range (2 * n - 1), if a = b.val then cz i.val ((a : ℤ) - i.val) else 0) +
      (∑ a ∈ Finset.range (2 * n - 1), if b.val < a then 2 * cz i.val ((a : ℤ) - i.val) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases he : a = b.val
    · rw [if_pos he, if_pos he, if_neg (by omega)]; ring
    · by_cases hlt : b.val < a
      · rw [if_neg he, if_pos hlt, if_neg he, if_pos hlt]; ring
      · rw [if_neg he, if_neg hlt, if_neg he, if_neg hlt]; ring
  rw [h1, Finset.sum_ite_eq' (Finset.range (2 * n - 1)) b.val, if_pos (Finset.mem_range.mpr b.isLt)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private lemma sum_tail_cz_diff {k : ℕ} {M : ℕ} (hM : 2 * k + 2 ≤ M) (b : ℕ) :
    (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) -
    (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ)) else 0) =
      cz k ((b : ℤ) - (k : ℤ)) := by
  -- Shift the first sum by a' = a - 1!
  have hshift : ∑ a ∈ Finset.range M, (if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) =
      ∑ a ∈ Finset.range (M - 1), if b ≤ a then cz k ((a : ℤ) - (k : ℤ)) else 0 := by
    have hM1 : M = (M - 1) + 1 := by omega
    rw [hM1, Finset.sum_range_succ']
    rw [if_neg (by omega : ¬ b < 0), add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : b < a + 1 ↔ b ≤ a := by omega
    simp only [hiff]
    split_ifs
    · congr 1; omega
    · rfl
  have hlast : ∑ a ∈ Finset.range M, (if b < a then cz k ((a : ℤ) - (k : ℤ)) else 0) =
      ∑ a ∈ Finset.range (M - 1), if b < a then cz k ((a : ℤ) - (k : ℤ)) else 0 := by
    have hM1 : M = (M - 1) + 1 := by omega
    rw [hM1, Finset.sum_range_succ]
    have h0 : cz k (((M - 1 : ℕ) : ℤ) - (k : ℤ)) = 0 := cz_eq_zero_of_gt (by omega)
    split_ifs <;> simp [h0]
  rw [hshift, hlast, ← Finset.sum_sub_distrib]
  have hpt : ∑ a ∈ Finset.range (M - 1),
      ((if b ≤ a then cz k ((a : ℤ) - (k : ℤ)) else 0) -
       (if b < a then cz k ((a : ℤ) - (k : ℤ)) else 0)) =
      ∑ a ∈ Finset.range (M - 1), if a = b then cz k ((a : ℤ) - (k : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hlt : b < a
      · rw [if_pos (by omega), if_pos hlt, if_neg hab, sub_self]
      · rw [if_neg (by omega), if_neg hlt, if_neg hab, sub_self]
  rw [hpt, Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · symm
    have hbg : M - 1 ≤ b := by
      rw [Finset.mem_range] at hb; omega
    exact cz_eq_zero_of_gt (by omega)

private lemma sum_tail_cz_diff2 {k : ℕ} {M : ℕ} (hM : 2 * k + 3 ≤ M) (b : ℕ) :
    (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ) - 2) else 0) -
    (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ)) else 0) =
      cz k ((b : ℤ) - (k : ℤ)) + cz k ((b : ℤ) - (k : ℤ) - 1) := by
  have h1 := sum_tail_cz_diff (k := k) (M := M) (by omega) b
  -- Also shift by 2: ∑_{a>b} cz k (a - k - 2) - ∑_{a>b} cz k (a - k - 1) = cz k (b - k - 1)
  have h2 : (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ) - 2) else 0) -
      (∑ a ∈ Finset.range M, if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) =
      cz k ((b : ℤ) - (k : ℤ) - 1) := by
    have hM1 : M = (M - 1) + 1 := by omega
    have hs1 : ∑ a ∈ Finset.range M, (if b < a then cz k ((a : ℤ) - (k : ℤ) - 2) else 0) =
        ∑ a ∈ Finset.range (M - 1), if b ≤ a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0 := by
      rw [hM1, Finset.sum_range_succ', if_neg (by omega : ¬ b < 0), add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hiff : b < a + 1 ↔ b ≤ a := by omega
      simp only [hiff]; split_ifs
      · congr 1; omega
      · rfl
    have hs2 : ∑ a ∈ Finset.range M, (if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) =
        ∑ a ∈ Finset.range (M - 1), if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0 := by
      rw [hM1, Finset.sum_range_succ]
      have h0 : cz k (((M - 1 : ℕ) : ℤ) - (k : ℤ) - 1) = 0 := cz_eq_zero_of_gt (by omega)
      split_ifs <;> simp [h0]
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    have hpt : ∑ a ∈ Finset.range (M - 1),
        ((if b ≤ a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) -
         (if b < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0)) =
        ∑ a ∈ Finset.range (M - 1), if a = b then cz k ((a : ℤ) - (k : ℤ) - 1) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hlt : b < a
        · rw [if_pos (by omega), if_pos hlt, if_neg hab, sub_self]
        · rw [if_neg (by omega), if_neg hlt, if_neg hab, sub_self]
    rw [hpt, Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · symm
      have hbg : M - 1 ≤ b := by rw [Finset.mem_range] at hb; omega
      exact cz_eq_zero_of_gt (by omega)
  linarith

private lemma Uinv_mul_L_mul_T_entry {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (b : Fin (2 * n - 1)) :
    (Uinv n * (Lmat n * Tmat (2 * n - 1))) i b =
      cz (i.val + 1) ((b.val : ℤ) - i.val + 1) + cz i.val ((b.val : ℤ) - i.val + 1) := by
  by_cases hi0 : i.val = 0
  · have hrow : (Uinv n * (Lmat n * Tmat (2 * n - 1))) i b = (Lmat n * Tmat (2 * n - 1)) i b := by
      simp only [Matrix.mul_apply, Uinv, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have h1 : i ≠ k := hki.symm
        have h2 : k.val + 1 ≠ i.val := by omega
        rw [if_neg h1, if_neg h2, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hrow, L_mul_T_entry hn, hi0]
    have htail : ∑ a ∈ Finset.range (2 * n - 1), (if b.val < a then cz 0 ((a : ℤ) - (0 : ℕ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with hlt
      · exact cz_eq_zero_of_gt (by omega)
      · rfl
    rw [htail, mul_zero, add_zero]
    by_cases hb0 : b.val = 0
    · rw [hb0]; simp only [Nat.cast_zero, sub_zero, zero_add]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, cz_nat, cz_nat, cz_nat]
      norm_num
    · rw [cz_eq_zero_of_gt (by omega), cz_eq_zero_of_gt (by omega), cz_eq_zero_of_gt (by omega)]; ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    let ip : Fin n := ⟨k, by omega⟩
    have hrow : (Uinv n * (Lmat n * Tmat (2 * n - 1))) i b =
        (Lmat n * Tmat (2 * n - 1)) i b - 2 * (Lmat n * Tmat (2 * n - 1)) ip b := by
      change ∑ x : Fin n, Uinv n i x * (Lmat n * Tmat (2 * n - 1)) x b = _
      simp only [Uinv, Matrix.of_apply]
      have hpair : ∑ x : Fin n, (if i = x then (1 : ℤ) else if x.val + 1 = i.val then -2 else 0) *
          (Lmat n * Tmat (2 * n - 1)) x b =
          (if i = i then (1 : ℤ) else if i.val + 1 = i.val then -2 else 0) * (Lmat n * Tmat (2 * n - 1)) i b +
          (if i = ip then (1 : ℤ) else if ip.val + 1 = i.val then -2 else 0) * (Lmat n * Tmat (2 * n - 1)) ip b := by
        have hne : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
        rw [← Finset.sum_pair hne (f := fun x : Fin n =>
          (if i = x then (1 : ℤ) else if x.val + 1 = i.val then -2 else 0) * (Lmat n * Tmat (2 * n - 1)) x b)]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have h1 : i ≠ x := Ne.symm hx.1
        have h2 : x.val + 1 ≠ i.val := by
          intro h; apply hx.2; ext; dsimp [ip]; omega
        rw [if_neg h1, if_neg h2, zero_mul]
      rw [hpair]
      have hne : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
      have hpred : ip.val + 1 = i.val := by dsimp [ip]; omega
      rw [if_pos rfl, if_neg hne, if_pos hpred]; ring
    rw [hrow, L_mul_T_entry hn, L_mul_T_entry hn]
    have hip : ip.val = k := rfl
    rw [hk, hip]
    -- Apply Pascal to the first sum: cz (k+1) (a - (k+1)) = cz k (a - k - 1) + cz k (a - k - 2)
    have hsplit : (∑ a ∈ Finset.range (2 * n - 1), if b.val < a then cz (k + 1) ((a : ℤ) - ((k + 1 : ℕ) : ℤ)) else 0) =
        (∑ a ∈ Finset.range (2 * n - 1), if b.val < a then cz k ((a : ℤ) - (k : ℤ) - 1) else 0) +
        (∑ a ∈ Finset.range (2 * n - 1), if b.val < a then cz k ((a : ℤ) - (k : ℤ) - 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [cz_pascal]; congr 2 <;> omega
      · ring
    rw [hsplit]
    have hM1 : 2 * k + 3 ≤ 2 * n - 1 := by
      have hi_lt : k + 1 < n := by omega
      omega
    have hd1 := sum_tail_cz_diff (k := k) (M := 2 * n - 1) (by omega) b.val
    have hd2 := sum_tail_cz_diff2 (k := k) (M := 2 * n - 1) hM1 b.val
    have hp1 := cz_pascal k ((b.val : ℤ) - (k : ℤ))
    have hp2 := cz_pascal (k + 1) ((b.val : ℤ) - (k : ℤ))
    have heq1 : ((b.val : ℤ) - ((k + 1 : ℕ) : ℤ)) = (b.val : ℤ) - (k : ℤ) - 1 := by omega
    have heq2 : ((b.val : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = (b.val : ℤ) - (k : ℤ) := by omega
    rw [heq2, heq1]
    linarith

private lemma Uinv_mul_L_T_Lt_eq_M1t {n : ℕ} (hn : 1 ≤ n) :
    Uinv n * (Lmat n * Tmat (2 * n - 1) * (Lmat n)ᵀ) = (M1 n)ᵀ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext i j
  change ∑ b : Fin (2 * n - 1), (Uinv n * Lmat n * Tmat (2 * n - 1)) i b * (Lmat n) j b = (M1 n) j i
  simp only [M1, Matrix.of_apply]
  have hstep : ∀ b : Fin (2 * n - 1),
      (Uinv n * Lmat n * Tmat (2 * n - 1)) i b * (Lmat n) j b =
      (cz (i.val + 1) ((b.val : ℤ) - i.val + 1) + cz i.val ((b.val : ℤ) - i.val + 1)) *
        cz j.val ((b.val : ℤ) - j.val) := by
    intro b
    rw [Matrix.mul_assoc, Uinv_mul_L_mul_T_entry hn i b]
    rfl
  simp only [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    (cz (i.val + 1) ((b : ℤ) - i.val + 1) + cz i.val ((b : ℤ) - i.val + 1)) *
      cz j.val ((b : ℤ) - j.val))]
  have hadd : ∑ b ∈ Finset.range (2 * n - 1),
      (cz (i.val + 1) ((b : ℤ) - i.val + 1) + cz i.val ((b : ℤ) - i.val + 1)) *
        cz j.val ((b : ℤ) - j.val) =
      (∑ b ∈ Finset.range (2 * n - 1), cz (i.val + 1) ((b : ℤ) - i.val + 1) * cz j.val ((b : ℤ) - j.val)) +
      (∑ b ∈ Finset.range (2 * n - 1), cz i.val ((b : ℤ) - i.val + 1) * cz j.val ((b : ℤ) - j.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hadd]
  -- Handle i = 0 separately so p = i - 1 >= 0 for i >= 1!
  by_cases hi0 : i.val = 0
  · have h1 : ∑ b ∈ Finset.range (2 * n - 1), cz (0 + 1) ((b : ℤ) - (0 : ℕ) + 1) * cz j.val ((b : ℤ) - j.val) =
        cz (0 + j.val + 1) (0 - j.val) := by
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.cast_zero, zero_add, sub_zero]
        by_cases hj0 : j.val = 0
        · rw [hj0]; simp [cz]
        · rw [cz_eq_zero_of_lt (by omega : (0 : ℤ) - (j.val : ℤ) < 0), mul_zero,
            cz_eq_zero_of_lt (by omega : (0 : ℤ) - (j.val : ℤ) < 0)]
      · intro b _ hb0
        rw [cz_eq_zero_of_gt (by omega : ((0 + 1 : ℕ) : ℤ) < (b : ℤ) - (0 : ℕ) + 1), zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    have h2 : ∑ b ∈ Finset.range (2 * n - 1), cz 0 ((b : ℤ) - (0 : ℕ) + 1) * cz j.val ((b : ℤ) - j.val) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [cz_eq_zero_of_gt (by omega : (0 : ℤ) < (b : ℤ) - (0 : ℕ) + 1), zero_mul]
    rw [hi0, h1, h2, add_zero]
    rw [cz_eq_zero_of_lt (by omega : 2 * (((0 : ℕ) : ℤ) + 1) - ((j.val : ℤ) + 1) - 2 < 0), add_zero]
    congr 1 <;> omega
  · have hm : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [hm]
    have hp1 : ∑ b ∈ Finset.range ((2 * n - 2) + 1),
        cz (i.val + 1) ((b : ℤ) - i.val + 1) * cz j.val ((b : ℤ) - j.val) =
        cz (i.val + 1 + j.val) ((i.val + 1 : ℕ) + ((i.val : ℤ) - 1) - j.val) := by
      have := cz_vandermonde_shift (i.val + 1) j.val ((i.val : ℤ) - 1) (j.val : ℤ) (2 * n - 2) (by omega) (by omega)
      convert this using 2 with b
      ring_nf
    have hp2 : ∑ b ∈ Finset.range ((2 * n - 2) + 1),
        cz i.val ((b : ℤ) - i.val + 1) * cz j.val ((b : ℤ) - j.val) =
        cz (i.val + j.val) ((i.val : ℕ) + ((i.val : ℤ) - 1) - j.val) := by
      have := cz_vandermonde_shift i.val j.val ((i.val : ℤ) - 1) (j.val : ℤ) (2 * n - 2) (by omega) (by omega)
      convert this using 2 with b
      ring_nf
    rw [hp1, hp2]
    congr 1 <;> (congr 1 <;> omega)

private lemma M2_det_eq_LLt {n : ℕ} (hn : 1 ≤ n) :
    (M2 n).det = (Lmat n * (Lmat n)ᵀ).det := by
  rw [← Matrix.det_transpose, ← L_mul_Lt_eq_M2t hn]

private lemma M1_det_eq_LTLt {n : ℕ} (hn : 1 ≤ n) :
    (M1 n).det = (Lmat n * Tmat (2 * n - 1) * (Lmat n)ᵀ).det := by
  rw [← Matrix.det_transpose, ← Uinv_mul_L_T_Lt_eq_M1t hn, Matrix.det_mul, Uinv_det, one_mul]

/-! ### Part 2: Zero-block vanishing and staircase bijection -/

private def strictMonoFinset (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter StrictMono

private lemma det_eq_zero_of_lowerLeft_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n)
    (hzero : ∀ r c : Fin n, j ≤ r → c ≤ j → A r c = 0) : A.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  -- By pigeonhole, σ cannot map all c ≤ j into {r | r < j}
  have hex : ∃ c : Fin n, c ≤ j ∧ j ≤ σ c := by
    by_contra h
    push Not at h
    let S : Finset (Fin n) := Finset.univ.filter (fun c => c ≤ j)
    let T : Finset (Fin n) := Finset.univ.filter (fun r => r < j)
    have hmap : S.image σ ⊆ T := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h c hc
    have hcard_le : S.card ≤ T.card := by
      rw [← Finset.card_image_of_injective S σ.injective]
      exact Finset.card_le_card hmap
    have hS : S.card = j.val + 1 := by
      have : S = (Finset.range (j.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext c; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hc; exact ⟨c.val, Finset.mem_range.mpr (by exact Nat.lt_succ_of_le hc), rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; exact congrArg Fin.val hab
    have hT : T.card = j.val := by
      have : T = (Finset.range j.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext r; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hr; exact ⟨r.val, Finset.mem_range.mpr hr, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact Finset.mem_range.mp hx
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; exact congrArg Fin.val hab
    omega
  rcases hex with ⟨c, hcj, hjsc⟩
  have hprod0 : (∏ i : Fin n, A (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) (hzero (σ c) c hjsc hcj)
  rw [hprod0, smul_zero]

private lemma det_eq_zero_of_upperRight_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n)
    (hzero : ∀ r c : Fin n, r ≤ j → j ≤ c → A r c = 0) : A.det = 0 := by
  rw [← Matrix.det_transpose]
  exact det_eq_zero_of_lowerLeft_zero Aᵀ j fun r c h1 h2 => hzero c r h2 h1

private lemma L_submatrix_det_zero_outside {n : ℕ} {c : Fin n → Fin (2 * n - 1)}
    (hc : StrictMono c) (hout : ¬ ∀ j : Fin n, j.val ≤ (c j).val ∧ (c j).val ≤ 2 * j.val) :
    ((Lmat n).submatrix id c).det = 0 := by
  push Not at hout
  rcases hout with ⟨j, hj⟩
  by_cases hlo : (c j).val < j.val
  · refine det_eq_zero_of_lowerLeft_zero _ j fun r col hr hcol => ?_
    simp only [Matrix.submatrix_apply, id_eq, Lmat, Matrix.of_apply]
    have hc_le : (c col).val ≤ (c j).val := hc.monotone hcol
    have hr_ge : j.val ≤ r.val := hr
    exact cz_eq_zero_of_lt (by omega)
  · have hhi : 2 * j.val < (c j).val := hj (by omega)
    refine det_eq_zero_of_upperRight_zero _ j fun r col hr hcol => ?_
    simp only [Matrix.submatrix_apply, id_eq, Lmat, Matrix.of_apply]
    have hc_ge : (c j).val ≤ (c col).val := hc.monotone hcol
    have hr_le : r.val ≤ j.val := hr
    exact cz_eq_zero_of_gt (by omega)

private lemma sum_stair_eq_sum_strictMono_power {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    ∑ l ∈ stair n, D n l ^ p =
      ∑ c ∈ strictMonoFinset n (2 * n - 1), ((Lmat n).submatrix id c).det ^ p := by
  let Svalid : Finset (Fin n → Fin (2 * n - 1)) :=
    (strictMonoFinset n (2 * n - 1)).filter (fun c => ∀ j : Fin n, j.val ≤ (c j).val ∧ (c j).val ≤ 2 * j.val)
  have hsub : ∑ c ∈ Svalid, ((Lmat n).submatrix id c).det ^ p =
      ∑ c ∈ strictMonoFinset n (2 * n - 1), ((Lmat n).submatrix id c).det ^ p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
    have hsm : StrictMono c := (Finset.mem_filter.mp hc).2
    have hout : ¬ ∀ j : Fin n, j.val ≤ (c j).val ∧ (c j).val ≤ 2 * j.val := by
      intro h; exact hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
    rw [L_submatrix_det_zero_outside hsm hout, zero_pow (by omega)]
  rw [← hsub]
  -- Bijection between stair n and Svalid via c j' = l (rev j') + j'
  refine Finset.sum_nbij'
    (fun l j' => ⟨min (l (Fin.rev j') + j'.val) (2 * n - 2), by omega⟩)
    (fun c i => (c (Fin.rev i)).val - (Fin.rev i).val)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [stair, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl
    rcases hl with ⟨hbd, hdec⟩
    have hlt : ∀ j' : Fin n, l (Fin.rev j') + j'.val ≤ 2 * n - 2 := by
      intro j'
      have hb := hbd (Fin.rev j')
      have hrev := Fin.val_rev j'
      omega
    simp only [Svalid, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := hlt a; have h2 := hlt b
      have hrev_le : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr (le_of_lt hab)
      have hl_le : l (Fin.rev a) ≤ l (Fin.rev b) := hdec (Fin.rev b) (Fin.rev a) hrev_le
      rw [Fin.lt_def] at hab ⊢
      change min (l (Fin.rev a) + a.val) (2 * n - 2) < min (l (Fin.rev b) + b.val) (2 * n - 2)
      omega
    · intro j'
      have hb := hbd (Fin.rev j')
      have hrev := Fin.val_rev j'
      change j'.val ≤ min (l (Fin.rev j') + j'.val) (2 * n - 2) ∧ min (l (Fin.rev j') + j'.val) (2 * n - 2) ≤ 2 * j'.val
      omega
  · intro c hc
    simp only [Svalid, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨hsm, hbd⟩
    simp only [stair, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · intro i
      have hb := hbd (Fin.rev i)
      have hrev := Fin.val_rev i
      omega
    · intro i j hij
      have hrev_le : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
      have h1 := hbd (Fin.rev j); have h2 := hbd (Fin.rev i)
      rcases eq_or_lt_of_le hrev_le with heq | hlt
      · rw [heq]
      · have hstep : ∀ x y : Fin n, x ≤ y → (c x).val + (y.val - x.val) ≤ (c y).val := by
          intro x y hxy
          have haux : ∀ d : ℕ, ∀ (x : Fin n), (hx : x.val + d < n) →
              (c x).val + d ≤ (c ⟨x.val + d, hx⟩).val := by
            intro d
            induction d with
            | zero => intro x _; simp
            | succ d ih =>
              intro x hx
              have h1' := ih x (by omega)
              have h2' : c ⟨x.val + d, by omega⟩ < c ⟨x.val + (d + 1), hx⟩ :=
                hsm (by rw [Fin.lt_def]; dsimp only; omega)
              have hltv : (c ⟨x.val + d, by omega⟩).val < (c ⟨x.val + (d + 1), hx⟩).val := h2'
              omega
          have := haux (y.val - x.val) x (by omega)
          have hy : (⟨x.val + (y.val - x.val), by omega⟩ : Fin n) = y := by ext; dsimp; omega
          rw [hy] at this
          exact this
        have hs := hstep (Fin.rev j) (Fin.rev i) (le_of_lt hlt)
        have hltv : (Fin.rev j).val < (Fin.rev i).val := hlt
        omega
  · intro l hl
    funext i
    simp only [Fin.rev_rev]
    simp only [stair, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl
    have hb := hl.1 i
    have hrev := Fin.val_rev i
    change min (l i + (Fin.rev i).val) (2 * n - 2) - (Fin.rev i).val = l i
    omega
  · intro c hc
    funext j'
    simp only [Svalid, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hb := hc.2 j'
    ext
    simp only [Fin.rev_rev]
    have hlt := (c j').isLt
    omega
  · intro l hl
    congr 1
    let revPerm : Equiv.Perm (Fin n) := Fin.revPerm
    have hdet_eq : D n l =
        ((Matrix.of fun i j : Fin n =>
          cz (n - ((i : ℕ) + 1)) ((l j : ℤ) - ((j : ℤ) + 1) + ((i : ℤ) + 1))).submatrix revPerm revPerm).det := by
      unfold D
      rw [Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Lmat, revPerm, Fin.revPerm_apply]
    have hri := Fin.val_rev i
    have hrj := Fin.val_rev j
    congr 1
    · omega
    · simp only [stair, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl
      have hb := hl.1 (Fin.rev j)
      have hmin : min (l (Fin.rev j) + j.val) (2 * n - 2) = l (Fin.rev j) + j.val := by omega
      change ((l (Fin.rev j) : ℤ) - ((Fin.rev j : ℕ) + 1) + ((Fin.rev i : ℕ) + 1)) = ((min (l (Fin.rev j) + j.val) (2 * n - 2) : ℕ) : ℤ) - (i.val : ℤ)
      rw [hmin]; omega

/-! ### Part 3: Cauchy-Binet over any commutative ring (gives Identity 2) -/

private lemma exists_unique_strictMono_perm {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f) :
    ∃! p : { c : Fin n → Fin m // StrictMono c } × Equiv.Perm (Fin n),
      ∀ i : Fin n, f i = p.1.1 (p.2 i) := by
  let S : Finset (Fin m) := Finset.univ.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let eIso : Fin n ≃o S := S.orderIsoOfFin hcard
  let c : Fin n → Fin m := fun i => (eIso i).1
  have hc_sm : StrictMono c := fun a b hab => eIso.strictMono hab
  have hmem : ∀ i : Fin n, f i ∈ S := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective
    (fun i => eIso.symm ⟨f i, hmem i⟩)
    ((Finite.injective_iff_bijective).mp fun a b hab => by
      have h1 := congrArg (fun x => (eIso x).1) hab
      simp only [OrderIso.apply_symm_apply] at h1
      exact hf h1)
  refine ⟨⟨⟨c, hc_sm⟩, σ⟩, ?_, ?_⟩
  · intro i
    change f i = (eIso (eIso.symm ⟨f i, hmem i⟩)).1
    simp
  · rintro ⟨⟨c', hc'⟩, σ'⟩ h'
    have hrange : ∀ y : Fin m, (∃ i, c' i = y) ↔ (∃ i, c i = y) := by
      intro y
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨σ (σ'.symm i), ?_⟩
        have h1 := h' (σ'.symm i)
        simp only [Equiv.apply_symm_apply] at h1
        have h2 : f (σ'.symm i) = c (σ (σ'.symm i)) := by
          dsimp [c, σ]; simp
        rw [← h2, h1]
      · rintro ⟨i, rfl⟩
        refine ⟨σ' (σ.symm i), ?_⟩
        have h1 := h' (σ.symm i)
        have h2 : f (σ.symm i) = c i := by
          have hs : σ (σ.symm i) = i := Equiv.apply_symm_apply σ i
          have hf : f (σ.symm i) = c (σ (σ.symm i)) := by dsimp [c, σ]; simp
          rw [hf, hs]
        exact h1.symm.trans h2
    have hc_eq : c' = c := by
      have hSet : Finset.univ.image c' = Finset.univ.image c := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact hrange y
      suffices h : ∀ (idx : ℕ) (hidx : idx < n), c' ⟨idx, hidx⟩ = c ⟨idx, hidx⟩ from
        funext fun i => h i.val i.isLt
      intro idx
      induction idx using Nat.strong_induction_on with
      | _ idx ih =>
        intro hidx
        let i : Fin n := ⟨idx, hidx⟩
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          obtain ⟨k, hk⟩ := (hrange (c i)).mpr ⟨i, rfl⟩
          have hki : k < i := by
            by_contra hge; push Not at hge
            have := hc'.monotone hge; rw [hk] at this; exact not_lt_of_ge this hgt
          have hck := ih k.val hki k.isLt
          rw [hck] at hk
          exact ne_of_lt hki (hc_sm.injective hk)
        · by_contra hgt
          push Not at hgt
          obtain ⟨k, hk⟩ := (hrange (c' i)).mp ⟨i, rfl⟩
          have hki : k < i := by
            by_contra hge; push Not at hge
            have := hc_sm.monotone hge; rw [hk] at this; exact not_lt_of_ge this hgt
          have hck := ih k.val hki k.isLt
          rw [← hck] at hk
          exact ne_of_lt hki (hc'.injective hk)
    cases hc_eq
    have hσ_eq : σ' = σ := by
      refine Equiv.ext fun i => hc_sm.injective ?_
      have h1 := h' i
      have h2 : f i = c (σ i) := by dsimp [c, σ]; simp
      exact h1.symm.trans h2
    subst hσ_eq; rfl

private lemma sum_injective_eq_sum_strictMono_perm {n m : ℕ} {α : Type*} [AddCommMonoid α]
    (g : (Fin n → Fin m) → α) (hzero : ∀ f, ¬ Function.Injective f → g f = 0) :
    ∑ f : Fin n → Fin m, g f =
      ∑ c ∈ strictMonoFinset n m, ∑ τ : Equiv.Perm (Fin n), g (c ∘ τ) := by
  have h1 : ∑ f : Fin n → Fin m, g f =
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin m => Function.Injective f), g f := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_
    exact hzero f (fun hf => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩))
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_bij (fun (p : (Fin n → Fin m) × Equiv.Perm (Fin n)) _ => p.1 ∘ p.2)
    ?_ ?_ ?_ ?_ |>.symm
  · intro p hp
    simp only [Finset.mem_product, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.injective.comp p.2.injective⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp1 hp2
    have hf : Function.Injective (p1.1 ∘ p1.2) := hp1.injective.comp p1.2.injective
    rcases exists_unique_strictMono_perm hf with ⟨q, hq1, hq2⟩
    have h1' : (⟨⟨p1.1, hp1⟩, p1.2⟩ : { c : Fin n → Fin m // StrictMono c } × Equiv.Perm (Fin n)) = q :=
      hq2 ⟨⟨p1.1, hp1⟩, p1.2⟩ (fun _ => rfl)
    have h2' : (⟨⟨p2.1, hp2⟩, p2.2⟩ : { c : Fin n → Fin m // StrictMono c } × Equiv.Perm (Fin n)) = q :=
      hq2 ⟨⟨p2.1, hp2⟩, p2.2⟩ (fun i => congrFun heq i)
    have h12 := h1'.trans h2'.symm
    cases p1; cases p2
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h12
    exact Prod.ext h12.1 h12.2
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases exists_unique_strictMono_perm hf with ⟨⟨⟨c, hc⟩, τ⟩, hfact, _⟩
    refine ⟨(c, τ), ?_, ?_⟩
    · simp [strictMonoFinset, hc]
    · funext i; exact (hfact i).symm
  · intro _ _; rfl

private lemma det_submatrix_perm_col {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    (M.submatrix id τ).det = (Equiv.Perm.sign τ : R) * M.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

private lemma det_submatrix_perm_row {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    (M.submatrix τ id).det = (Equiv.Perm.sign τ : R) * M.det := by
  rw [Matrix.det_permute]

private lemma cauchy_binet {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).det = ∑ c ∈ strictMonoFinset n m, (A.submatrix id c).det * (B.submatrix c id).det := by
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (A * B) (σ i) i) =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, A (σ i) (f i)) * (∏ i : Fin n, B (f i) i) := by
    intro σ
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  simp only [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hgroup : ∀ f : Fin n → Fin m,
      (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ((∏ i : Fin n, A (σ i) (f i)) * (∏ i : Fin n, B (f i) i))) =
      (A.submatrix id f).det * (∏ i : Fin n, B (f i) i) := by
    intro f
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  simp only [hgroup]
  rw [sum_injective_eq_sum_strictMono_perm (fun f => (A.submatrix id f).det * (∏ i : Fin n, B (f i) i))]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hinner : ∀ τ : Equiv.Perm (Fin n),
        (A.submatrix id (c ∘ τ)).det * (∏ i : Fin n, B (c (τ i)) i) =
        (A.submatrix id c).det * (Equiv.Perm.sign τ • ∏ i : Fin n, (B.submatrix c id) (τ i) i) := by
      intro τ
      have hsub : A.submatrix id (c ∘ τ) = (A.submatrix id c).submatrix id τ := rfl
      rw [hsub, det_submatrix_perm_col]
      simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
      ring
    simp only [Function.comp_apply] at hinner ⊢
    calc ∑ τ : Equiv.Perm (Fin n), (A.submatrix id (fun x => c (τ x))).det * ∏ i : Fin n, B (c (τ i)) i
        = ∑ τ : Equiv.Perm (Fin n), (A.submatrix id c).det * (Equiv.Perm.sign τ • ∏ i : Fin n, (B.submatrix c id) (τ i) i) :=
          Finset.sum_congr rfl fun τ _ => hinner τ
      _ = (A.submatrix id c).det * (B.submatrix c id).det := by
          rw [← Finset.mul_sum, ← Matrix.det_apply]
  · intro f hni
    have hdup : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
      by_contra h; push Not at h; exact hni fun a b hab => by_contra fun hne => h a b hne hab
    rcases hdup with ⟨i, j, hij, hfij⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      rw [← Matrix.det_transpose]
      exact Matrix.det_zero_of_row_eq hij (funext fun k => by simp [hfij])
    rw [hdet0, zero_mul]

private lemma identity2 {n : ℕ} (hn : 1 ≤ n) :
    (M2 n).det = ∑ l ∈ stair n, D n l ^ 2 := by
  rw [M2_det_eq_LLt hn, cauchy_binet, sum_stair_eq_sum_strictMono_power hn 2 (by omega)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have htr : ((Lmat n)ᵀ.submatrix c id) = ((Lmat n).submatrix id c)ᵀ := rfl
  rw [htr, Matrix.det_transpose, sq]

/-! ### Part 4: Pfaffian over Q, det = pf^2, Cauchy-Binet Pfaffian, and Identity 1 -/

private def pf {r : ℕ} (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ) : ℚ :=
  ((2 : ℚ) ^ r * (r.factorial : ℚ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * r)),
      (Equiv.Perm.sign σ : ℚ) *
      ∏ k : Fin r, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)

private lemma pf_zero_size (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℚ) : pf A = 1 := by
  unfold pf
  simp

private lemma pf_cauchy_binet {r m : ℕ}
    (L : Matrix (Fin (2 * r)) (Fin m) ℚ) (J : Matrix (Fin m) (Fin m) ℚ) :
    pf (L * J * Lᵀ) =
      ∑ c ∈ strictMonoFinset (2 * r) m, (L.submatrix id c).det * pf (J.submatrix c c) := by
  unfold pf
  -- Expand each entry (L * J * L^T)_{a, b} = ∑ p, ∑ q, L a p * J p q * L b q
  let pairEquiv : Fin (2 * r) ≃ Fin r × Fin 2 :=
    { toFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun ⟨k, b⟩ => by ext <;> dsimp <;> omega }
  have hexp : ∀ σ : Equiv.Perm (Fin (2 * r)),
      (∏ k : Fin r, (L * J * Lᵀ) (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
      ∑ f : Fin (2 * r) → Fin m,
        (∏ i : Fin (2 * r), L (σ i) (f i)) *
        (∏ k : Fin r, J (f ⟨2 * k.val, by omega⟩) (f ⟨2 * k.val + 1, by omega⟩)) := by
    intro σ
    have hterm : ∀ k : Fin r,
        (L * J * Lᵀ) (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        ∑ p : Fin m × Fin m,
          L (σ ⟨2 * k.val, by omega⟩) p.1 * L (σ ⟨2 * k.val + 1, by omega⟩) p.2 * J p.1 p.2 := by
      intro k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp only [hterm]
    rw [Fintype.prod_sum]
    -- Reindex (Fin r → Fin m × Fin m) ≃ (Fin (2 * r) → Fin m)
    let fEquiv : (Fin r → Fin m × Fin m) ≃ (Fin (2 * r) → Fin m) :=
      { toFun := fun g i => if i.val % 2 = 0 then (g ⟨i.val / 2, by omega⟩).1 else (g ⟨i.val / 2, by omega⟩).2
        invFun := fun f k => (f ⟨2 * k.val, by omega⟩, f ⟨2 * k.val + 1, by omega⟩)
        left_inv := fun g => by
          funext k
          ext <;> simp [show (2 * k.val) % 2 = 0 by omega, show (2 * k.val) / 2 = k.val by omega,
            show (2 * k.val + 1) % 2 = 1 by omega, show (2 * k.val + 1) / 2 = k.val by omega]
        right_inv := fun f => by
          funext i
          by_cases h : i.val % 2 = 0
          · simp only [h, ↓reduceIte]; congr 1; ext; dsimp; omega
          · simp only [h, ↓reduceIte]; congr 1; ext; dsimp; omega }
    rw [Fintype.sum_equiv fEquiv]
    intro g
    rw [Finset.prod_mul_distrib]
    congr 1
    · -- Product over k : Fin r of L(σ(2k), (g k).1) * L(σ(2k+1), (g k).2) = prod over i : Fin (2*r)
      have hp : (∏ i : Fin (2 * r), L (σ i) (fEquiv g i)) =
          ∏ p : Fin r × Fin 2, L (σ (pairEquiv.symm p)) (fEquiv g (pairEquiv.symm p)) :=
        (Fintype.prod_equiv pairEquiv.symm _ _ (fun _ => rfl)).symm
      rw [hp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_univ_two]
      simp only [pairEquiv, fEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
      simp [show (2 * k.val) % 2 = 0 by omega, show (2 * k.val) / 2 = k.val by omega,
        show (2 * k.val + 1) % 2 = 1 by omega, show (2 * k.val + 1) / 2 = k.val by omega]
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp only [fEquiv, Equiv.coe_fn_mk]
      simp [show (2 * k.val) % 2 = 0 by omega, show (2 * k.val) / 2 = k.val by omega,
        show (2 * k.val + 1) % 2 = 1 by omega, show (2 * k.val + 1) / 2 = k.val by omega]
  have hsum_step : (∑ σ : Equiv.Perm (Fin (2 * r)),
      (Equiv.Perm.sign σ : ℚ) *
        ∏ k : Fin r, (L * J * Lᵀ) (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
      ∑ f : Fin (2 * r) → Fin m,
        (L.submatrix id f).det * ∏ k : Fin r, J (f ⟨2 * k.val, by omega⟩) (f ⟨2 * k.val + 1, by omega⟩) := by
    simp only [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hsum_step]
  rw [sum_injective_eq_sum_strictMono_perm
    (fun f => (L.submatrix id f).det * ∏ k : Fin r, J (f ⟨2 * k.val, by omega⟩) (f ⟨2 * k.val + 1, by omega⟩))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinner : ∀ τ : Equiv.Perm (Fin (2 * r)),
        (L.submatrix id (c ∘ τ)).det * ∏ k : Fin r, J (c (τ ⟨2 * k.val, by omega⟩)) (c (τ ⟨2 * k.val + 1, by omega⟩)) =
        (L.submatrix id c).det * ((Equiv.Perm.sign τ : ℚ) *
          ∏ k : Fin r, (J.submatrix c c) (τ ⟨2 * k.val, by omega⟩) (τ ⟨2 * k.val + 1, by omega⟩)) := by
      intro τ
      have hsub : L.submatrix id (c ∘ τ) = (L.submatrix id c).submatrix id τ := rfl
      rw [hsub, det_submatrix_perm_col]
      simp only [Matrix.submatrix_apply]
      ring
    simp only [Function.comp_apply] at hinner ⊢
    rw [Finset.sum_congr rfl fun τ _ => hinner τ, ← Finset.mul_sum]
    ring
  · intro f hni
    have hdup : ∃ i j : Fin (2 * r), i ≠ j ∧ f i = f j := by
      by_contra h; push Not at h; exact hni fun a b hab => by_contra fun hne => h a b hne hab
    rcases hdup with ⟨i, j, hij, hfij⟩
    have hdet0 : (L.submatrix id f).det = 0 := by
      rw [← Matrix.det_transpose]
      exact Matrix.det_zero_of_row_eq hij (funext fun k => by simp [hfij])
    rw [hdet0, zero_mul]

private lemma strictMono_self_eq_id {k : ℕ} (c : Fin k → Fin k) (hc : StrictMono c) : c = id := by
  have hge : ∀ (idx : ℕ) (hidx : idx < k), idx ≤ (c ⟨idx, hidx⟩).val := by
    intro idx
    induction idx with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (c ⟨m, by omega⟩).val < (c ⟨m + 1, hm⟩).val := hc (by rw [Fin.lt_def]; simp)
      omega
  have hbij : Function.Bijective c := (Finite.injective_iff_bijective).mp hc.injective
  suffices h : ∀ (idx : ℕ) (hidx : idx < k), c ⟨idx, hidx⟩ = ⟨idx, hidx⟩ from
    funext fun i => h i.val i.isLt
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro hidx
    let i : Fin k := ⟨idx, hidx⟩
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨j, hj⟩ := hbij.2 i
      have hji : j < i := by
        by_contra hle; push Not at hle
        have := hc.monotone hle; rw [hj] at this; exact not_lt_of_ge this hgt
      have hcj := ih j.val hji j.isLt
      rw [hcj] at hj
      exact ne_of_lt hji hj
    · exact Fin.le_iff_val_le_val.mpr (hge idx hidx)

private lemma pf_congr {r : ℕ} (P A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ) :
    pf (P * A * Pᵀ) = P.det * pf A := by
  rw [pf_cauchy_binet]
  have hsing : strictMonoFinset (2 * r) (2 * r) = {id} := by
    ext c
    simp only [strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨strictMono_self_eq_id c, fun h => h ▸ strictMono_id⟩
  rw [hsing, Finset.sum_singleton]
  simp

private def pfLiftPerm {r : ℕ} (τ : Equiv.Perm (Fin (2 * r))) : Equiv.Perm (Fin (2 * (r + 1))) :=
  { toFun := fun i => if h : i.val < 2 then i else ⟨(τ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
    invFun := fun i => if h : i.val < 2 then i else ⟨(τ.symm ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
    left_inv := fun i => by
      by_cases h : i.val < 2
      · simp [h]
      · simp only [h, ↓reduceDIte]
        have h2 : ¬ ((τ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
        simp only [h2, ↓reduceDIte]
        ext; dsimp
        have hlt := (τ ⟨i.val - 2, by omega⟩).isLt
        have heq : (⟨(τ ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * r)) = τ ⟨i.val - 2, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun i => by
      by_cases h : i.val < 2
      · simp [h]
      · simp only [h, ↓reduceDIte]
        have h2 : ¬ ((τ.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
        simp only [h2, ↓reduceDIte]
        ext; dsimp
        have hlt := (τ.symm ⟨i.val - 2, by omega⟩).isLt
        have heq : (⟨(τ.symm ⟨i.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin (2 * r)) = τ.symm ⟨i.val - 2, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, Equiv.apply_symm_apply]; dsimp; omega }

private lemma pfLiftPerm_sign {r : ℕ} (τ : Equiv.Perm (Fin (2 * r))) :
    Equiv.Perm.sign (pfLiftPerm τ) = Equiv.Perm.sign τ := by
  let emb : Fin (2 * r) ↪ Fin (2 * (r + 1)) :=
    ⟨fun x => ⟨x.val + 2, by omega⟩, fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hEq : pfLiftPerm τ = Equiv.Perm.extendDomain τ (Equiv.ofInjective emb emb.injective) := by
    refine Equiv.ext fun i => ?_
    by_cases h : i.val < 2
    · simp only [pfLiftPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
      symm
      apply Equiv.Perm.extendDomain_apply_not_subtype
      rintro ⟨x, hx⟩
      have hxv : x.val + 2 = i.val := congrArg Fin.val hx
      omega
    · simp only [pfLiftPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
      have hi_lt : i.val - 2 < 2 * r := by have := i.isLt; omega
      let x0 : Fin (2 * r) := ⟨i.val - 2, hi_lt⟩
      have hx0 : emb x0 = i := Fin.ext (by change x0.val + 2 = i.val; dsimp [x0]; omega)
      have h1 := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective emb emb.injective) x0
      have h2 : ((Equiv.ofInjective emb emb.injective x0 : Set.range emb) : Fin (2 * (r + 1))) = i := hx0
      rw [h2] at h1
      rw [h1]
      rfl
  rw [hEq, Equiv.Perm.sign_extendDomain]

private def pfBlockSwap {r : ℕ} (k : Fin (r + 1)) : Equiv.Perm (Fin (2 * (r + 1))) :=
  if k.val = 0 then 1 else
    Equiv.swap ⟨0, by omega⟩ ⟨2 * k.val, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2 * k.val + 1, by omega⟩

private lemma pfBlockSwap_sign {r : ℕ} (k : Fin (r + 1)) :
    Equiv.Perm.sign (pfBlockSwap k) = 1 := by
  unfold pfBlockSwap
  split_ifs with hk0
  · simp
  · have hne0 : (⟨0, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨2 * k.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne1 : (⟨1, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨2 * k.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [map_mul, Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1]
    simp

private lemma pfBlockSwap_apply_val {r : ℕ} (k : Fin (r + 1)) (x : Fin (2 * (r + 1))) :
    (pfBlockSwap k x).val =
      if k.val = 0 then x.val
      else if x.val = 0 then 2 * k.val
      else if x.val = 2 * k.val then 0
      else if x.val = 1 then 2 * k.val + 1
      else if x.val = 2 * k.val + 1 then 1
      else x.val := by
  unfold pfBlockSwap
  by_cases hk0 : k.val = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> (simp_all; try omega)

private lemma pfBlockSwap_2k {r : ℕ} (k : Fin (r + 1)) :
    pfBlockSwap k ⟨2 * k.val, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext; rw [pfBlockSwap_apply_val]; dsimp only; split_ifs <;> omega

private lemma pfBlockSwap_2k1 {r : ℕ} (k : Fin (r + 1)) :
    pfBlockSwap k ⟨2 * k.val + 1, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext; rw [pfBlockSwap_apply_val]
  by_cases hk : k.val = 0
  · rw [if_pos hk]; change 2 * k.val + 1 = 1; omega
  · rw [if_neg hk, if_neg (by change 2 * k.val + 1 ≠ 0; omega),
        if_neg (by change 2 * k.val + 1 ≠ 2 * k.val; omega),
        if_neg (by change 2 * k.val + 1 ≠ 1; omega), if_pos rfl]

private def pfPairFlip (r : ℕ) : Equiv.Perm (Fin (2 * (r + 1))) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

private lemma pfPairFlip_sign (r : ℕ) : Equiv.Perm.sign (pfPairFlip r) = -1 :=
  Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)

private lemma pfPairFlip_ge2 {r : ℕ} (x : Fin (2 * (r + 1))) (hx : 2 ≤ x.val) :
    pfPairFlip r x = x :=
  Equiv.swap_apply_of_ne_of_ne
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)

private def pfMkPerm {r : ℕ} (p : Fin (r + 1) × Bool × Equiv.Perm (Fin (2 * r))) :
    Equiv.Perm (Fin (2 * (r + 1))) :=
  pfLiftPerm p.2.2 * (if p.2.1 then pfPairFlip r else 1) * pfBlockSwap p.1

private lemma pfMkPerm_eval {r : ℕ} (k : Fin (r + 1)) (b : Bool) (τ : Equiv.Perm (Fin (2 * r))) :
    (pfMkPerm (k, b, τ) ⟨2 * k.val, by omega⟩ = if b then ⟨1, by omega⟩ else ⟨0, by omega⟩) ∧
    (pfMkPerm (k, b, τ) ⟨2 * k.val + 1, by omega⟩ = if b then ⟨0, by omega⟩ else ⟨1, by omega⟩) := by
  have hl0 : pfLiftPerm τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [pfLiftPerm, Equiv.coe_fn_mk]; rw [dif_pos (by omega)]
  have hl1 : pfLiftPerm τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; simp only [pfLiftPerm, Equiv.coe_fn_mk]; rw [dif_pos (by omega)]
  cases b
  · constructor
    · change pfLiftPerm τ ((1 : Equiv.Perm (Fin (2 * (r + 1)))) (pfBlockSwap k ⟨2 * k.val, by omega⟩)) = ⟨0, by omega⟩
      rw [pfBlockSwap_2k, Equiv.Perm.one_apply, hl0]
    · change pfLiftPerm τ ((1 : Equiv.Perm (Fin (2 * (r + 1)))) (pfBlockSwap k ⟨2 * k.val + 1, by omega⟩)) = ⟨1, by omega⟩
      rw [pfBlockSwap_2k1, Equiv.Perm.one_apply, hl1]
  · constructor
    · change pfLiftPerm τ (pfPairFlip r (pfBlockSwap k ⟨2 * k.val, by omega⟩)) = ⟨1, by omega⟩
      rw [pfBlockSwap_2k, pfPairFlip, Equiv.swap_apply_left, hl1]
    · change pfLiftPerm τ (pfPairFlip r (pfBlockSwap k ⟨2 * k.val + 1, by omega⟩)) = ⟨0, by omega⟩
      rw [pfBlockSwap_2k1, pfPairFlip, Equiv.swap_apply_right, hl0]

private lemma pfMkPerm_sign {r : ℕ} (k : Fin (r + 1)) (b : Bool) (τ : Equiv.Perm (Fin (2 * r))) :
    (Equiv.Perm.sign (pfMkPerm (k, b, τ)) : ℚ) =
      (if b then (-1 : ℚ) else 1) * (Equiv.Perm.sign τ : ℚ) := by
  unfold pfMkPerm
  rw [map_mul, map_mul, pfLiftPerm_sign, pfBlockSwap_sign, mul_one]
  cases b <;> simp [pfPairFlip_sign]

private lemma pfMkPerm_inj {r : ℕ} : Function.Injective (@pfMkPerm r) := by
  rintro ⟨k1, b1, τ1⟩ ⟨k2, b2, τ2⟩ heq
  have hz01 : (⟨0, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hk_eq : k1 = k2 := by
    have h1 := pfMkPerm_eval k1 b1 τ1
    have h2 := pfMkPerm_eval k2 b2 τ2
    have h0in1 : (pfMkPerm (k1, b1, τ1))⁻¹ ⟨0, by omega⟩ =
        if b1 then ⟨2 * k1.val + 1, by omega⟩ else ⟨2 * k1.val, by omega⟩ := by
      cases b1
      · exact (Equiv.symm_apply_eq _).mpr h1.1.symm
      · exact (Equiv.symm_apply_eq _).mpr h1.2.symm
    have h0in2 : (pfMkPerm (k2, b2, τ2))⁻¹ ⟨0, by omega⟩ =
        if b2 then ⟨2 * k2.val + 1, by omega⟩ else ⟨2 * k2.val, by omega⟩ := by
      cases b2
      · exact (Equiv.symm_apply_eq _).mpr h2.1.symm
      · exact (Equiv.symm_apply_eq _).mpr h2.2.symm
    rw [heq] at h0in1
    have hv := congrArg Fin.val (h0in1.symm.trans h0in2)
    cases b1 <;> cases b2 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hv; exact Fin.ext (by omega))
  subst hk_eq
  have hb_eq : b1 = b2 := by
    have h1 := (pfMkPerm_eval k1 b1 τ1).1
    have h2 := (pfMkPerm_eval k1 b2 τ2).1
    rw [heq] at h1
    have h12 := h1.symm.trans h2
    cases b1 <;> cases b2
    · rfl
    · exact absurd h12 hz01
    · exact absurd h12.symm hz01
    · rfl
  subst hb_eq
  have hτ_eq : τ1 = τ2 := by
    have hmul : pfLiftPerm τ1 = pfLiftPerm τ2 := by
      unfold pfMkPerm at heq
      exact mul_right_cancel (mul_right_cancel heq)
    refine Equiv.ext fun x => Fin.ext ?_
    have hx := congrArg (fun f : Equiv.Perm (Fin (2 * (r + 1))) => (f ⟨x.val + 2, by omega⟩).val) hmul
    have hv1 : (pfLiftPerm τ1 ⟨x.val + 2, by omega⟩).val = (τ1 x).val + 2 := by
      dsimp [pfLiftPerm]; congr 2
    have hv2 : (pfLiftPerm τ2 ⟨x.val + 2, by omega⟩).val = (τ2 x).val + 2 := by
      dsimp [pfLiftPerm]; congr 2
    omega
  subst hτ_eq; rfl

private lemma pfMkPerm_surj {r : ℕ} (σ : Equiv.Perm (Fin (2 * (r + 1)))) (k : Fin (r + 1))
    (hpair : (σ ⟨2 * k.val, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨1, by omega⟩) ∨
             (σ ⟨2 * k.val, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨0, by omega⟩)) :
    ∃ (b : Bool) (τ : Equiv.Perm (Fin (2 * r))), pfMkPerm (k, b, τ) = σ := by
  have build : ∀ (σ0 : Equiv.Perm (Fin (2 * (r + 1)))),
      σ0 ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ0 ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      ∃ τ : Equiv.Perm (Fin (2 * r)), pfLiftPerm τ = σ0 := by
    intro σ0 hfix0 hfix1
    have hge2 : ∀ x : Fin (2 * r), 2 ≤ (σ0 ⟨x.val + 2, by omega⟩).val := by
      intro x
      have hne0 : σ0 ⟨x.val + 2, by omega⟩ ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val (σ0.injective (h.trans hfix0.symm)); dsimp only at this; omega
      have hne1 : σ0 ⟨x.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val (σ0.injective (h.trans hfix1.symm)); dsimp only at this; omega
      have hv0 : (σ0 ⟨x.val + 2, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : (σ0 ⟨x.val + 2, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
      omega
    let τ : Equiv.Perm (Fin (2 * r)) := Equiv.ofBijective
      (fun x => ⟨(σ0 ⟨x.val + 2, by omega⟩).val - 2, by have := (σ0 ⟨x.val + 2, by omega⟩).isLt; have := hge2 x; omega⟩)
      ((Finite.injective_iff_bijective).mp fun a b hab => by
        have hv := congrArg Fin.val hab; dsimp only at hv
        have ha := hge2 a; have hb := hge2 b
        have heq : σ0 ⟨a.val + 2, by omega⟩ = σ0 ⟨b.val + 2, by omega⟩ := Fin.ext (by omega)
        have := congrArg Fin.val (σ0.injective heq); dsimp only at this; exact Fin.ext (by omega))
    refine ⟨τ, Equiv.ext fun i => ?_⟩
    by_cases h : i.val < 2
    · simp only [pfLiftPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, hfix0]
      · have hi : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [hi, hfix1]
    · simp only [pfLiftPerm, Equiv.coe_fn_mk, h, ↓reduceDIte]
      have hi_lt : i.val - 2 < 2 * r := by have := i.isLt; omega
      let x0 : Fin (2 * r) := ⟨i.val - 2, hi_lt⟩
      have hx0 : (⟨x0.val + 2, by omega⟩ : Fin (2 * (r + 1))) = i := by ext; dsimp [x0]; omega
      have h1 := hge2 x0
      ext; dsimp [τ]; rw [hx0] at h1 ⊢; omega
  have hinv0 : (pfBlockSwap k)⁻¹ ⟨0, by omega⟩ = ⟨2 * k.val, by omega⟩ :=
    (Equiv.symm_apply_eq _).mpr (pfBlockSwap_2k k).symm
  have hinv1 : (pfBlockSwap k)⁻¹ ⟨1, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ :=
    (Equiv.symm_apply_eq _).mpr (pfBlockSwap_2k1 k).symm
  rcases hpair with h01 | h10
  · let σ0 := σ * (pfBlockSwap k)⁻¹
    have hfix0 : σ0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      change σ ((pfBlockSwap k)⁻¹ ⟨0, by omega⟩) = _; rw [hinv0]; exact h01.1
    have hfix1 : σ0 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      change σ ((pfBlockSwap k)⁻¹ ⟨1, by omega⟩) = _; rw [hinv1]; exact h01.2
    obtain ⟨τ, hτ⟩ := build σ0 hfix0 hfix1
    refine ⟨false, τ, ?_⟩
    unfold pfMkPerm; simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hτ, σ0, inv_mul_cancel_right]
  · let σ0 := σ * (pfBlockSwap k)⁻¹ * pfPairFlip r
    have hfix0 : σ0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      change σ ((pfBlockSwap k)⁻¹ (pfPairFlip r ⟨0, by omega⟩)) = _
      rw [pfPairFlip, Equiv.swap_apply_left, hinv1]; exact h10.2
    have hfix1 : σ0 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      change σ ((pfBlockSwap k)⁻¹ (pfPairFlip r ⟨1, by omega⟩)) = _
      rw [pfPairFlip, Equiv.swap_apply_right, hinv0]; exact h10.1
    obtain ⟨τ, hτ⟩ := build σ0 hfix0 hfix1
    refine ⟨true, τ, ?_⟩
    unfold pfMkPerm; simp only [↓reduceIte, hτ, σ0]
    have hpf2 : pfPairFlip r * pfPairFlip r = 1 := Equiv.swap_mul_self _ _
    calc σ * (pfBlockSwap k)⁻¹ * pfPairFlip r * pfPairFlip r * pfBlockSwap k
        = σ * (pfBlockSwap k)⁻¹ * (pfPairFlip r * pfPairFlip r) * pfBlockSwap k := by group
      _ = σ * (pfBlockSwap k)⁻¹ * 1 * pfBlockSwap k := by rw [hpf2]
      _ = σ := by group

private lemma pf_block_diag_step {r : ℕ} (a : ℚ) (C : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ) :
    let B : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ := Matrix.of fun i j =>
      if hi : i.val < 2 then
        if hj : j.val < 2 then
          if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 ∧ j.val = 0 then -a else 0
        else 0
      else
        if hj : j.val < 2 then 0 else C ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    pf B = a * pf C := by
  intro B
  unfold pf
  let Spaired : Finset (Equiv.Perm (Fin (2 * (r + 1)))) :=
    Finset.univ.filter fun σ =>
      ∃ k : Fin (r + 1),
        (σ ⟨2 * k.val, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨1, by omega⟩) ∨
        (σ ⟨2 * k.val, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨0, by omega⟩)
  have hfilt : (∑ σ : Equiv.Perm (Fin (2 * (r + 1))),
      (Equiv.Perm.sign σ : ℚ) * ∏ k : Fin (r + 1), B (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
      ∑ σ ∈ Spaired, (Equiv.Perm.sign σ : ℚ) * ∏ k : Fin (r + 1), B (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
    have hunp : ∀ k : Fin (r + 1), ¬ ((σ ⟨2 * k.val, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨1, by omega⟩) ∨
        (σ ⟨2 * k.val, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨2 * k.val + 1, by omega⟩ = ⟨0, by omega⟩)) := by
      intro k hk; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨k, hk⟩⟩)
    let p0 := σ.symm ⟨0, by omega⟩
    let k0 : Fin (r + 1) := ⟨p0.val / 2, by omega⟩
    have h0_eq : σ p0 = ⟨0, by omega⟩ := σ.apply_symm_apply _
    have hprod0 : (∏ k : Fin (r + 1), B (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
      by_cases hev : p0.val % 2 = 0
      · have hp0 : (⟨2 * k0.val, by omega⟩ : Fin (2 * (r + 1))) = p0 := by ext; dsimp [k0]; omega
        rw [hp0, h0_eq]
        have hne1 : σ ⟨2 * k0.val + 1, by omega⟩ ≠ ⟨1, by omega⟩ := fun h1 => hunp k0 (Or.inl ⟨by rw [hp0, h0_eq], h1⟩)
        have hne0 : σ ⟨2 * k0.val + 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
          intro h0'; have := congrArg Fin.val (σ.injective (h0'.trans h0_eq.symm)); dsimp [k0] at this; omega
        have hge2 : ¬ (σ ⟨2 * k0.val + 1, by omega⟩).val < 2 := by
          intro hlt
          have h0v : (σ ⟨2 * k0.val + 1, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have h1v : (σ ⟨2 * k0.val + 1, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        dsimp [B]; simp [hge2]
      · have hp1 : (⟨2 * k0.val + 1, by omega⟩ : Fin (2 * (r + 1))) = p0 := by ext; dsimp [k0]; omega
        rw [hp1, h0_eq]
        have hne1 : σ ⟨2 * k0.val, by omega⟩ ≠ ⟨1, by omega⟩ := fun h1 => hunp k0 (Or.inr ⟨h1, by rw [hp1, h0_eq]⟩)
        have hne0 : σ ⟨2 * k0.val, by omega⟩ ≠ ⟨0, by omega⟩ := by
          intro h0'; have := congrArg Fin.val (σ.injective (h0'.trans h0_eq.symm)); dsimp [k0] at this; omega
        have hge2 : ¬ (σ ⟨2 * k0.val, by omega⟩).val < 2 := by
          intro hlt
          have h0v : (σ ⟨2 * k0.val, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have h1v : (σ ⟨2 * k0.val, by omega⟩).val ≠ 1 := fun h => hne1 (Fin.ext h)
          omega
        dsimp [B]; simp [hge2]
    rw [hprod0, mul_zero]
  rw [hfilt]
  have hbij : (∑ σ ∈ Spaired, (Equiv.Perm.sign σ : ℚ) * ∏ k : Fin (r + 1), B (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
      ∑ p : Fin (r + 1) × Bool × Equiv.Perm (Fin (2 * r)),
        (Equiv.Perm.sign (pfMkPerm p) : ℚ) *
          ∏ j : Fin (r + 1), B (pfMkPerm p ⟨2 * j.val, by omega⟩) (pfMkPerm p ⟨2 * j.val + 1, by omega⟩) := by
    symm
    refine Finset.sum_bij (fun p _ => pfMkPerm p) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨k, b, τ⟩ _
      simp only [Spaired, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨k, ?_⟩
      have he := pfMkPerm_eval k b τ
      cases b
      · left; simpa using he
      · right; simpa using he
    · intro p1 _ p2 _ h; exact pfMkPerm_inj h
    · intro σ hσ
      simp only [Spaired, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨k, hpair⟩
      obtain ⟨b, τ, heq⟩ := pfMkPerm_surj σ k hpair
      exact ⟨(k, b, τ), Finset.mem_univ _, heq⟩
  rw [hbij]
  have heval_term : ∀ (k : Fin (r + 1)) (b : Bool) (τ : Equiv.Perm (Fin (2 * r))),
      (Equiv.Perm.sign (pfMkPerm (k, b, τ)) : ℚ) *
        (∏ j : Fin (r + 1), B (pfMkPerm (k, b, τ) ⟨2 * j.val, by omega⟩) (pfMkPerm (k, b, τ) ⟨2 * j.val + 1, by omega⟩)) =
      a * ((Equiv.Perm.sign τ : ℚ) * ∏ j : Fin r, C (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩)) := by
    intro k b τ
    rw [pfMkPerm_sign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hjk : B (pfMkPerm (k, b, τ) ⟨2 * k.val, by omega⟩) (pfMkPerm (k, b, τ) ⟨2 * k.val + 1, by omega⟩) =
        if b then -a else a := by
      have he := pfMkPerm_eval k b τ
      have h1m : 1 % (2 * (r + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
        rw [he.1, he.2]; simp [B, h1m]
      · simp only [↓reduceIte] at he ⊢
        rw [he.1, he.2]; simp [B, h1m]
    rw [hjk]
    have hrest : (∏ j ∈ Finset.univ.erase k,
        B (pfMkPerm (k, b, τ) ⟨2 * j.val, by omega⟩) (pfMkPerm (k, b, τ) ⟨2 * j.val + 1, by omega⟩)) =
        ∏ j : Fin r, C (τ ⟨2 * j.val, by omega⟩) (τ ⟨2 * j.val + 1, by omega⟩) := by
      refine Finset.prod_bij (fun j hj =>
          (⟨if j.val = 0 then k.val - 1 else j.val - 1, by
            have hjn : j.val ≠ k.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
            have hjlt := j.isLt; have hklt := k.isLt; split_ifs <;> omega⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 heq
        have hjn1 : j1.val ≠ k.val := fun h => Finset.ne_of_mem_erase hj1 (Fin.ext h)
        have hjn2 : j2.val ≠ k.val := fun h => Finset.ne_of_mem_erase hj2 (Fin.ext h)
        have hv := congrArg Fin.val heq; dsimp at hv
        by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
        · exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceIte] at hv; exfalso; omega
        · simp only [h1, h2, ↓reduceIte] at hv; exfalso; omega
        · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega)
      · intro m _
        have hmlt := m.isLt
        by_cases hm : m.val + 1 = k.val
        · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
          ext; dsimp; omega
        · refine ⟨⟨m.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
          ext; simp
      · intro j hj
        have hjn : j.val ≠ k.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        have hjlt := j.isLt; have hklt := k.isLt
        let m : Fin r := ⟨if j.val = 0 then k.val - 1 else j.val - 1, by split_ifs <;> omega⟩
        have hbs_j0 : pfBlockSwap k ⟨2 * j.val, by omega⟩ = ⟨2 * m.val + 2, by omega⟩ := by
          apply Fin.ext; rw [pfBlockSwap_apply_val]; dsimp only; dsimp [m]; split_ifs <;> omega
        have hbs_j1 : pfBlockSwap k ⟨2 * j.val + 1, by omega⟩ = ⟨2 * m.val + 3, by omega⟩ := by
          apply Fin.ext; rw [pfBlockSwap_apply_val]; dsimp only; dsimp [m]; split_ifs <;> omega
        have hpf0 : (if b then pfPairFlip r else 1) ⟨2 * m.val + 2, by omega⟩ = ⟨2 * m.val + 2, by omega⟩ := by
          cases b; · rfl
          · exact pfPairFlip_ge2 _ (by dsimp only; omega)
        have hpf1 : (if b then pfPairFlip r else 1) ⟨2 * m.val + 3, by omega⟩ = ⟨2 * m.val + 3, by omega⟩ := by
          cases b; · rfl
          · exact pfPairFlip_ge2 _ (by dsimp only; omega)
        have hmk0 : pfMkPerm (k, b, τ) ⟨2 * j.val, by omega⟩ = ⟨(τ ⟨2 * m.val, by omega⟩).val + 2, by omega⟩ := by
          change pfLiftPerm τ ((if b then pfPairFlip r else 1) (pfBlockSwap k ⟨2 * j.val, by omega⟩)) = _
          rw [hbs_j0, hpf0]; dsimp [pfLiftPerm]
          refine Fin.ext ?_; dsimp only
          have harg : (⟨2 * m.val + 2 - 2, by omega⟩ : Fin (2 * r)) = ⟨2 * m.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [harg]
        have hmk1 : pfMkPerm (k, b, τ) ⟨2 * j.val + 1, by omega⟩ = ⟨(τ ⟨2 * m.val + 1, by omega⟩).val + 2, by omega⟩ := by
          change pfLiftPerm τ ((if b then pfPairFlip r else 1) (pfBlockSwap k ⟨2 * j.val + 1, by omega⟩)) = _
          rw [hbs_j1, hpf1]; dsimp [pfLiftPerm]
          refine Fin.ext ?_; dsimp only
          have harg : (⟨2 * m.val + 3 - 2, by omega⟩ : Fin (2 * r)) = ⟨2 * m.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [harg]
        rw [hmk0, hmk1]; dsimp [B]
        congr 1 <;> (apply Fin.ext; dsimp only; omega)
    rw [hrest]
    cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; ring)
  simp only [Fintype.sum_prod_type, heval_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hfac : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℚ) ^ (r + 1) = 2 * (2 : ℚ) ^ r := by ring
  have hne1 : (2 : ℚ) ^ r ≠ 0 := by positivity
  have hne2 : (r.factorial : ℚ) ≠ 0 := by positivity
  have hne3 : (r : ℚ) + 1 ≠ 0 := by positivity
  rw [hfac, hpow]
  field_simp [hne1, hne2, hne3]

private lemma sum_fin_three_support {m : ℕ} (hm : 2 < m) (f : Fin m → ℚ) (i : Fin m) (hi : ¬ i.val < 2)
    (hzero : ∀ k : Fin m, k.val ≠ 0 → k.val ≠ 1 → k ≠ i → f k = 0) :
    ∑ k : Fin m, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f i := by
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; dsimp [z0, z1] at this; omega
  have h0i : z0 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega
  have h1i : z1 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [z1] at this; omega
  have hsub : ∑ k : Fin m, f k = ∑ k ∈ ({z0, z1, i} : Finset (Fin m)), f k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hzero k (fun h => hnot.1 (Fin.ext h)) (fun h => hnot.2.1 (Fin.ext h)) hnot.2.2
  rw [hsub, Finset.sum_insert (by simp [h01, h0i]), Finset.sum_insert (by simp [h1i]), Finset.sum_singleton]
  ring

private lemma det_block_diag_step {r : ℕ} (a : ℚ) (C : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ) :
    let B : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ := Matrix.of fun i j =>
      if hi : i.val < 2 then
        if hj : j.val < 2 then
          if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 ∧ j.val = 0 then -a else 0
        else 0
      else
        if hj : j.val < 2 then 0 else C ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    B.det = a ^ 2 * C.det := by
  intro B
  let e : Fin (2 * (r + 1)) ≃ Fin 2 ⊕ Fin (2 * r) :=
    { toFun := fun i => if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr i => ⟨i.val + 2, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < 2
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl i => simp [i.isLt]
        | inr i =>
          have h : ¬ (i.val + 2 < 2) := by omega
          simp only [h, ↓reduceDIte]
          congr 1 }
  have hsub : B.submatrix e.symm e.symm =
      Matrix.fromBlocks (Matrix.of fun i j : Fin 2 => if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 ∧ j.val = 0 then -a else 0) 0 0 C := by
    ext s t
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, B, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₁, i.isLt, j.isLt, ↓reduceDIte]
      | inr j =>
        have hj : ¬ (j.val + 2 < 2) := by omega
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, B, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, i.isLt, hj, ↓reduceDIte]
    | inr i =>
      cases t with
      | inl j =>
        have hi : ¬ (i.val + 2 < 2) := by omega
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, B, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hi, j.isLt, ↓reduceDIte]
      | inr j =>
        have hi : ¬ (i.val + 2 < 2) := by omega
        have hj : ¬ (j.val + 2 < 2) := by omega
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, B, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₂, hi, hj, ↓reduceDIte]
        congr 1 <;> (ext; dsimp; omega)
  rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, true_and, and_true, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_false, false_and]
  ring

private lemma det_eq_pf_sq {r : ℕ} (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ) (hskew : Aᵀ = -A) :
    A.det = pf A ^ 2 := by
  induction r with
  | zero =>
    rw [pf_zero_size, one_pow]
    simp [Matrix.det_apply]
  | succ r ih =>
    have hdiag : ∀ i : Fin (2 * (r + 1)), A i i = 0 := by
      intro i
      have h := congrFun (congrFun hskew i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have hanti : ∀ i j : Fin (2 * (r + 1)), A j i = -A i j := by
      intro i j
      have h := congrFun (congrFun hskew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    by_cases hrow0 : ∀ j : Fin (2 * (r + 1)), A ⟨0, by omega⟩ j = 0
    · have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow0
      have hpf0 : pf A = 0 := by
        unfold pf
        have hsum0 : ∑ σ : Equiv.Perm (Fin (2 * (r + 1))),
            (Equiv.Perm.sign σ : ℚ) * ∏ k : Fin (r + 1), A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          let p0 := σ.symm ⟨0, by omega⟩
          let k0 : Fin (r + 1) := ⟨p0.val / 2, by omega⟩
          have hprod0 : (∏ k : Fin (r + 1), A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
            have h0eq : σ p0 = ⟨0, by omega⟩ := σ.apply_symm_apply _
            by_cases hev : p0.val % 2 = 0
            · have hp : (⟨2 * k0.val, by omega⟩ : Fin (2 * (r + 1))) = p0 := by ext; dsimp [k0]; omega
              rw [hp, h0eq, hrow0]
            · have hp : (⟨2 * k0.val + 1, by omega⟩ : Fin (2 * (r + 1))) = p0 := by ext; dsimp [k0]; omega
              rw [hp, h0eq, hanti, hrow0, neg_zero]
          rw [hprod0, mul_zero]
        rw [hsum0, mul_zero]
      rw [hdet0, hpf0, zero_pow (by norm_num)]
    · push Not at hrow0
      rcases hrow0 with ⟨j0, hj0_ne⟩
      have hj0_pos : j0 ≠ ⟨0, by omega⟩ := fun h => hj0_ne (h ▸ hdiag ⟨0, by omega⟩)
      -- Step 1: swap index 1 with j0 by permutation matrix P1
      let sw : Equiv.Perm (Fin (2 * (r + 1))) := Equiv.swap ⟨1, by omega⟩ j0
      let P1 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ := Matrix.of fun i j => if sw i = j then 1 else 0
      have hP1_mul : ∀ M : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ,
          P1 * M * P1ᵀ = M.submatrix sw sw := by
        intro M; ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P1, Matrix.of_apply, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single (sw j)]
        · rw [if_pos rfl, mul_one, Finset.sum_eq_single (sw i)]
          · simp
          · intro x _ hx; rw [if_neg hx.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; rw [if_neg hx.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hP1_det_sq : P1.det ^ 2 = 1 := by
        have h1 : P1 = (1 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ).submatrix sw id := by
          ext i j; simp [P1, Matrix.one_apply]
        rw [h1, det_submatrix_perm_row, Matrix.det_one, mul_one]
        have := Int.units_eq_one_or (Equiv.Perm.sign sw)
        rcases this with h | h <;> simp [h]
      let A1 := P1 * A * P1ᵀ
      have hA1_skew : A1ᵀ = -A1 := by
        dsimp [A1]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew]
        simp [Matrix.mul_assoc]
      have hA1_01 : A1 ⟨0, by omega⟩ ⟨1, by omega⟩ = A ⟨0, by omega⟩ j0 := by
        dsimp [A1]; rw [hP1_mul]; simp only [Matrix.submatrix_apply, sw]
        have h10 : (⟨0, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hsw0 : Equiv.swap (⟨1, by omega⟩ : Fin (2 * (r + 1))) j0 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne h10 hj0_pos.symm
        change A (Equiv.swap (⟨1, by omega⟩ : Fin (2 * (r + 1))) j0 ⟨0, by omega⟩)
          (Equiv.swap (⟨1, by omega⟩ : Fin (2 * (r + 1))) j0 ⟨1, by omega⟩) = A ⟨0, by omega⟩ j0
        rw [hsw0, Equiv.swap_apply_left]
      set a : ℚ := A1 ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha_ne : a ≠ 0 := by rw [show a = A ⟨0, by omega⟩ j0 from hA1_01]; exact hj0_ne
      -- Step 2: eliminate rows/cols 0 and 1 using lower unitriangular P2!
      let P2 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ := Matrix.of fun i j =>
        if i = j then 1
        else if i.val < 2 then 0
        else if j.val = 0 then -A1 i ⟨1, by omega⟩ / a
        else if j.val = 1 then A1 i ⟨0, by omega⟩ / a
        else 0
      have hP2_det : P2.det = 1 := by
        rw [← Matrix.det_transpose]
        have hlt : P2ᵀ.BlockTriangular id := by
          intro i j hij
          simp only [Matrix.transpose_apply, P2, Matrix.of_apply]
          have h1 : j ≠ i := ne_of_lt hij
          have hltv : j.val < i.val := hij
          rw [if_neg h1]
          by_cases hj2 : j.val < 2
          · rw [if_pos hj2]
          · rw [if_neg hj2, if_neg (by omega), if_neg (by omega)]
        rw [Matrix.det_of_isUpperTriangular hlt]
        refine Finset.prod_eq_one fun i _ => by simp [P2]
      let B := P2 * A1 * P2ᵀ
      have hB_skew : Bᵀ = -B := by
        dsimp [B]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA1_skew]
        simp [Matrix.mul_assoc]
      have hA1_diag : ∀ i, A1 i i = 0 := fun i => by
        have h := congrFun (congrFun hA1_skew i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
      have hA1_anti : ∀ i j, A1 j i = -A1 i j := fun i j => by
        have h := congrFun (congrFun hA1_skew i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
      -- Compute P2 * A1 rows 0, 1 and >= 2, then B = (P2 * A1) * P2ᵀ!
      have hP2_row_lt2 : ∀ (i : Fin (2 * (r + 1))), i.val < 2 → ∀ k, P2 i k = if i = k then 1 else 0 := by
        intro i hi k; dsimp [P2]; split_ifs <;> rfl
      have hP2A1_lt2 : ∀ (i : Fin (2 * (r + 1))), i.val < 2 → ∀ j, (P2 * A1) i j = A1 i j := by
        intro i hi j
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [hP2_row_lt2 i hi i, if_pos rfl, one_mul]
        · intro k _ hki; rw [hP2_row_lt2 i hi k, if_neg hki.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hP2A1_ge2 : ∀ (i : Fin (2 * (r + 1))), ¬ i.val < 2 → ∀ j,
          (P2 * A1) i j = A1 i j - (A1 i ⟨1, by omega⟩ / a) * A1 ⟨0, by omega⟩ j +
            (A1 i ⟨0, by omega⟩ / a) * A1 ⟨1, by omega⟩ j := by
        intro i hi j
        simp only [Matrix.mul_apply]
        have hm2 : 2 < 2 * (r + 1) := by have := i.isLt; omega
        rw [sum_fin_three_support hm2 (fun k => P2 i k * A1 k j) i hi]
        · have h0i : i ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have h1i : i ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hP0 : P2 i ⟨0, by omega⟩ = -A1 i ⟨1, by omega⟩ / a := by
            simp only [P2, Matrix.of_apply, h0i, hi, ↓reduceIte]
          have hP1 : P2 i ⟨1, by omega⟩ = A1 i ⟨0, by omega⟩ / a := by
            simp only [P2, Matrix.of_apply, h1i, hi, Nat.one_ne_zero, ↓reduceIte]
          have hPi : P2 i i = 1 := by simp [P2]
          rw [hP0, hP1, hPi]; ring
        · intro k hk0 hk1 hki
          simp only [P2, Matrix.of_apply]; rw [if_neg hki.symm, if_neg hi, if_neg hk0, if_neg hk1, zero_mul]
      let C : Matrix (Fin (2 * r)) (Fin (2 * r)) ℚ :=
        Matrix.of fun i j => B ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      have hC_skew : Cᵀ = -C := by
        ext i j; dsimp [C]; exact congrFun (congrFun hB_skew ⟨i.val + 2, by omega⟩) ⟨j.val + 2, by omega⟩
      have hB_eq : B = Matrix.of fun i j =>
          if hi : i.val < 2 then
            if hj : j.val < 2 then
              if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 ∧ j.val = 0 then -a else 0
            else 0
          else
            if hj : j.val < 2 then 0 else C ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
        ext i j
        have hB_col_lt2 : ∀ (x y : Fin (2 * (r + 1))), y.val < 2 → B x y = (P2 * A1) x y := by
          intro x y hy
          dsimp [B]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_single y]
          · rw [hP2_row_lt2 y hy y, if_pos rfl, mul_one]
          · intro k _ hky; rw [hP2_row_lt2 y hy k, if_neg hky.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ y) h
        simp only [Matrix.of_apply]
        by_cases hi : i.val < 2
        · by_cases hj : j.val < 2
          · simp only [hi, hj, ↓reduceDIte]
            rw [hB_col_lt2 i j hj, hP2A1_lt2 i hi j]
            by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hi', hj']; simp [hA1_diag]
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              have hj' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi', hj']; simp [a]
            · have hi' : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hi', hj', hA1_anti ⟨0, by omega⟩ ⟨1, by omega⟩]; simp [a]
            · have hi' : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hj' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi', hj']; simp [hA1_diag]
          · simp only [hi, hj, ↓reduceDIte]
            have hantiB := congrFun (congrFun hB_skew j) i
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hantiB
            -- B i j = -B j i = -(P2 * A1) j i!
            rw [hantiB, hB_col_lt2 j i hi, hP2A1_ge2 j hj i]
            by_cases hi0 : i.val = 0
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi', hA1_diag, hA1_anti ⟨0, by omega⟩ ⟨1, by omega⟩]
              field_simp [ha_ne]; ring
            · have hi' : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi', hA1_diag]
              field_simp [ha_ne]; ring
        · by_cases hj : j.val < 2
          · simp only [hi, hj, ↓reduceDIte]
            rw [hB_col_lt2 i j hj, hP2A1_ge2 i hi j]
            by_cases hj0 : j.val = 0
            · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj', hA1_diag, hA1_anti ⟨0, by omega⟩ ⟨1, by omega⟩]
              field_simp [ha_ne]; ring
            · have hj' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hj', hA1_diag]
              field_simp [ha_ne]; ring
          · simp only [hi, hj, ↓reduceDIte, C, Matrix.of_apply]
            congr 1 <;> (ext; dsimp; omega)
      have hB_det : B.det = a ^ 2 * C.det := by
        rw [hB_eq]; exact det_block_diag_step a C
      have hB_pf : pf B = a * pf C := by
        rw [hB_eq]; exact pf_block_diag_step a C
      have hB_det_A : B.det = A.det := by
        dsimp [B, A1]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP2_det, one_mul, mul_one,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        linear_combination A.det * hP1_det_sq
      have hB_pf_A : pf B ^ 2 = pf A ^ 2 := by
        dsimp [B, A1]
        rw [pf_congr, hP2_det, one_mul, pf_congr, mul_pow, hP1_det_sq, one_mul]
      rw [← hB_det_A, hB_det, ih C hC_skew, ← mul_pow, ← hB_pf, hB_pf_A]

/-- The skew-symmetric sign matrix J_{a, b} = 1 if a > b, -1 if a < b, 0 if a = b. -/
private def Jmat (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b => if b < a then 1 else if a < b then -1 else 0

private lemma Jmat_skew (m : ℕ) : (Jmat m)ᵀ = -Jmat m := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Jmat, Matrix.of_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
  · simp
  · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]

private lemma Jmat_submatrix_strictMono {k m : ℕ} (c : Fin k → Fin m) (hc : StrictMono c) :
    (Jmat m).submatrix c c = Jmat k := by
  ext a b
  simp only [Matrix.submatrix_apply, Jmat, Matrix.of_apply, hc.lt_iff_lt]

private lemma Jmat_det_even (r : ℕ) : (Jmat (2 * r)).det = 1 := by
  induction r with
  | zero => simp [Matrix.det_apply]
  | succ r ih =>
    -- Subtract row 1 from row 0? Even cleaner: eliminate row 0, 1 using congruence P2 just like det_eq_pf_sq!
    -- Specifically, Jmat (2*(r+1)) has J(0, 1) = -1, J(i, 0) = 1, J(i, 1) = 1 for i >= 2!
    -- Let P be lower unitriangular subtracting row 1 from row i and adding row 0 to row i for i >= 2!
    let P : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) ℚ := Matrix.of fun i j =>
      if i = j then 1
      else if i.val < 2 then 0
      else if j.val = 0 then 1
      else if j.val = 1 then -1
      else 0
    have hP_det : P.det = 1 := by
      rw [← Matrix.det_transpose]
      have hlt : Pᵀ.BlockTriangular id := by
        intro i j hij
        simp only [Matrix.transpose_apply, P, Matrix.of_apply]
        have h1 : j ≠ i := ne_of_lt hij
        have hltv : j.val < i.val := hij
        rw [if_neg h1]
        by_cases hj2 : j.val < 2
        · rw [if_pos hj2]
        · rw [if_neg hj2, if_neg (by omega), if_neg (by omega)]
      rw [Matrix.det_of_isUpperTriangular hlt]
      refine Finset.prod_eq_one fun i _ => by simp [P]
    have hprod : P * Jmat (2 * (r + 1)) * Pᵀ =
        Matrix.of fun i j =>
          if hi : i.val < 2 then
            if hj : j.val < 2 then
              if i.val = 0 ∧ j.val = 1 then (-1 : ℚ) else if i.val = 1 ∧ j.val = 0 then -(-1 : ℚ) else 0
            else 0
          else
            if hj : j.val < 2 then 0 else Jmat (2 * r) ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
      -- First compute (P * J) i j!
      have hPJ : ∀ i j : Fin (2 * (r + 1)),
          (P * Jmat (2 * (r + 1))) i j =
            if i.val < 2 then Jmat (2 * (r + 1)) i j
            else Jmat (2 * (r + 1)) i j + Jmat (2 * (r + 1)) ⟨0, by omega⟩ j - Jmat (2 * (r + 1)) ⟨1, by omega⟩ j := by
        intro i j
        simp only [Matrix.mul_apply]
        by_cases hi : i.val < 2
        · rw [if_pos hi, Finset.sum_eq_single i]
          · simp [P]
          · intro k _ hki; dsimp [P]; rw [if_neg hki.symm, if_pos hi, zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [if_neg hi]
          have hm2 : 2 < 2 * (r + 1) := by have := i.isLt; omega
          rw [sum_fin_three_support hm2 (fun k => P i k * Jmat (2 * (r + 1)) k j) i hi]
          · have h0i : i ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have h1i : i ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hP0 : P i ⟨0, by omega⟩ = 1 := by simp only [P, Matrix.of_apply, h0i, hi, ↓reduceIte]
            have hP1 : P i ⟨1, by omega⟩ = -1 := by simp only [P, Matrix.of_apply, h1i, hi, Nat.one_ne_zero, ↓reduceIte]
            have hPi : P i i = 1 := by simp [P]
            rw [hP0, hP1, hPi]; ring
          · intro k hk0 hk1 hki
            simp only [P, Matrix.of_apply]; rw [if_neg hki.symm, if_neg hi, if_neg hk0, if_neg hk1, zero_mul]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hj : j.val < 2
      · change ∑ k : Fin (2 * (r + 1)), (P * Jmat (2 * (r + 1))) i k * P j k = _
        rw [Finset.sum_eq_single j]
        · have hPjj : P j j = 1 := by simp [P]
          rw [hPjj, mul_one, hPJ i j]
          by_cases hi : i.val < 2
          · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, Jmat, Matrix.of_apply]
            have hi' : i.val = 0 ∨ i.val = 1 := by omega
            have hj' : j.val = 0 ∨ j.val = 1 := by omega
            rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2 <;>
              (simp [Fin.lt_def, h1, h2]; try norm_num)
          · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, Jmat, Matrix.of_apply]
            have hj' : j.val = 0 ∨ j.val = 1 := by omega
            have h1m : 1 % (2 * (r + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
            rcases hj' with h2 | h2 <;>
              (simp [Fin.lt_def, h2, h1m, show 0 < i.val by omega, show 1 < i.val by omega]; try norm_num)
        · intro k _ hkj; dsimp [P]; rw [if_neg hkj.symm, if_pos hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · have hm2 : 2 < 2 * (r + 1) := by have := j.isLt; omega
        change ∑ k : Fin (2 * (r + 1)), (P * Jmat (2 * (r + 1))) i k * P j k = _
        rw [sum_fin_three_support hm2 (fun k => (P * Jmat (2 * (r + 1))) i k * P j k) j hj]
        swap
        · intro k hk0 hk1 hkj
          simp only [P, Matrix.of_apply]; rw [if_neg hkj.symm, if_neg hj, if_neg hk0, if_neg hk1, mul_zero]
        have h0j : j ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have h1j : j ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hPj0 : P j ⟨0, by omega⟩ = 1 := by simp only [P, Matrix.of_apply, h0j, hj, ↓reduceIte]
        have hPj1 : P j ⟨1, by omega⟩ = -1 := by simp only [P, Matrix.of_apply, h1j, hj, Nat.one_ne_zero, ↓reduceIte]
        have hPjj : P j j = 1 := by simp [P]
        rw [hPj0, hPj1, hPjj, hPJ, hPJ, hPJ]
        by_cases hi : i.val < 2
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, Jmat, Matrix.of_apply]
          have hi' : i.val = 0 ∨ i.val = 1 := by omega
          have h1m : 1 % (2 * (r + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          have hj_ne0 : j ≠ 0 := by intro h; subst h; simp at hj
          rcases hi' with h1 | h1 <;>
            (simp [Fin.lt_def, h1, h1m, hj_ne0, show 0 < j.val by omega, show 1 < j.val by omega]; try ring)
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, Jmat, Matrix.of_apply]
          have hgt0i : (⟨0, by omega⟩ : Fin (2 * (r + 1))) < i := Fin.lt_def.mpr (by dsimp only; omega)
          have hgt1i : (⟨1, by omega⟩ : Fin (2 * (r + 1))) < i := Fin.lt_def.mpr (by dsimp only; omega)
          have hgt0j : (⟨0, by omega⟩ : Fin (2 * (r + 1))) < j := Fin.lt_def.mpr (by dsimp only; omega)
          have hgt1j : (⟨1, by omega⟩ : Fin (2 * (r + 1))) < j := Fin.lt_def.mpr (by dsimp only; omega)
          have h01lt : (⟨0, by omega⟩ : Fin (2 * (r + 1))) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
          have h10nlt : ¬ (⟨1, by omega⟩ : Fin (2 * (r + 1))) < ⟨0, by omega⟩ := not_lt_of_gt h01lt
          simp only [hgt0i, hgt1i, hgt0j, hgt1j,
            not_lt_of_gt hgt0j, not_lt_of_gt hgt1j, h01lt, h10nlt, ↓reduceIte, lt_irrefl]
          have hiff1 : (⟨j.val - 2, by omega⟩ : Fin (2 * r)) < ⟨i.val - 2, by omega⟩ ↔ j < i := by
            simp only [Fin.lt_def]; omega
          have hiff2 : (⟨i.val - 2, by omega⟩ : Fin (2 * r)) < ⟨j.val - 2, by omega⟩ ↔ i < j := by
            simp only [Fin.lt_def]; omega
          simp only [hiff1, hiff2]
          split_ifs <;> ring
    have hdet1 : (P * Jmat (2 * (r + 1)) * Pᵀ).det = (Jmat (2 * (r + 1))).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP_det, one_mul, mul_one]
    rw [← hdet1, hprod, det_block_diag_step, ih]
    ring

private lemma det_LJLt_even {r m : ℕ} (L : Matrix (Fin (2 * r)) (Fin m) ℚ) :
    (L * Jmat m * Lᵀ).det = (∑ c ∈ strictMonoFinset (2 * r) m, (L.submatrix id c).det) ^ 2 := by
  have hskew : (L * Jmat m * Lᵀ)ᵀ = -(L * Jmat m * Lᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Jmat_skew]
    simp [Matrix.mul_assoc]
  rw [det_eq_pf_sq _ hskew, pf_cauchy_binet]
  have hsub : ∀ c ∈ strictMonoFinset (2 * r) m, pf ((Jmat m).submatrix c c) = pf (Jmat (2 * r)) := by
    intro c hc
    rw [Jmat_submatrix_strictMono c (Finset.mem_filter.mp hc).2]
  rw [Finset.sum_congr rfl fun c hc => by rw [hsub c hc], ← Finset.sum_mul, mul_pow,
    ← det_eq_pf_sq _ (Jmat_skew (2 * r)), Jmat_det_even, mul_one]

/-- Key Schur + multilinearity identity: for ANY skew-symmetric A (n x n) and vector v,
    det(A + v vᵀ) = det(A) + det([[0, -vᵀ], [v, A]]). -/
private lemma det_add_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    (A + Matrix.vecMulVec v v).det =
      A.det + (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℚ)
        (Matrix.of fun (_ : Fin 1) j => -v j) (Matrix.of fun i (_ : Fin 1) => v i) A).det := by
  let M1 := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ)
    (Matrix.of fun (_ : Fin 1) j => -v j) (Matrix.of fun i (_ : Fin 1) => v i) A
  -- 1) By Schur complement (det_fromBlocks₁₁), M1.det = (A - v * 1 * (-vᵀ)).det = (A + v vᵀ).det!
  have hschur : M1.det = (A + Matrix.vecMulVec v v).det := by
    dsimp [M1]
    let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℚ) := invertibleOne
    rw [Matrix.det_fromBlocks₁₁]
    simp only [Matrix.det_one, one_mul]
    congr 1; ext i j
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← hschur]
  -- 2) Split row (Sum.inl 0) of M1 as (1, 0) + (0, -vᵀ) using Matrix.det_updateRow_add!
  let rowA : Fin 1 ⊕ Fin n → ℚ := fun x => match x with | Sum.inl _ => 1 | Sum.inr _ => 0
  let rowB : Fin 1 ⊕ Fin n → ℚ := fun x => match x with | Sum.inl _ => 0 | Sum.inr j => -v j
  have hupd : M1 = M1.updateRow (Sum.inl 0) (rowA + rowB) := by
    ext x y
    cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, rowA, rowB, M1, Matrix.fromBlocks]
      cases y with
      | inl j => have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
      | inr j => simp
    | inr i => simp [Matrix.updateRow_ne]
  rw [hupd, Matrix.det_updateRow_add]
  congr 1
  · have hAeq : M1.updateRow (Sum.inl 0) rowA =
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 (Matrix.of fun i (_ : Fin 1) => v i) A := by
      ext x y
      cases x with
      | inl i =>
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        cases y with
        | inl j => have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [M1, rowA]
        | inr j => simp [M1, rowA]
      | inr i =>
        cases y <;> simp [M1, Matrix.fromBlocks]
    rw [hAeq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  · congr 1
    ext x y
    cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      cases y <;> simp [M1, rowB, Matrix.fromBlocks]
    | inr i =>
      cases y <;> simp [M1, Matrix.fromBlocks]

private lemma det_skew_odd_zero {n : ℕ} (hodd : Odd n) (A : Matrix (Fin n) (Fin n) ℚ) (hskew : Aᵀ = -A) :
    A.det = 0 := by
  have h1 : A.det = (-1 : ℚ) ^ n * A.det := by
    calc A.det = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hskew]
      _ = (-1 : ℚ) ^ Fintype.card (Fin n) * A.det := Matrix.det_neg A
      _ = (-1 : ℚ) ^ n * A.det := by simp
  rw [hodd.neg_one_pow] at h1
  linarith

private lemma det_LTLt_universal {n m : ℕ} (L : Matrix (Fin n) (Fin m) ℚ) :
    (L * (Tmat m).map (Int.cast : ℤ → ℚ) * Lᵀ).det =
      (∑ c ∈ strictMonoFinset n m, (L.submatrix id c).det) ^ 2 := by
  -- Tmat = 1 * 1ᵀ + Jmat!
  let ones : Fin m → ℚ := fun _ => 1
  have hT_split : (Tmat m).map (Int.cast : ℤ → ℚ) = Jmat m + Matrix.vecMulVec ones ones := by
    ext a b
    simp only [Matrix.map_apply, Tmat, Matrix.of_apply, Matrix.add_apply, Jmat, Matrix.vecMulVec_apply, ones, mul_one]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_neg (not_lt_of_gt h), if_neg (not_lt_of_gt h), if_pos h]; norm_num
    · simp
    · rw [if_neg (ne_of_gt h), if_pos h, if_pos h]; norm_num
  let A : Matrix (Fin n) (Fin n) ℚ := L * Jmat m * Lᵀ
  let v : Fin n → ℚ := fun i => ∑ a : Fin m, L i a
  have hmat_eq : L * (Tmat m).map (Int.cast : ℤ → ℚ) * Lᵀ = A + Matrix.vecMulVec v v := by
    rw [hT_split, Matrix.mul_add, Matrix.add_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, ones, mul_one, v]
    rw [← Finset.mul_sum]
  have hA_skew : Aᵀ = -A := by
    dsimp [A]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Jmat_skew]
    simp [Matrix.mul_assoc]
  rw [hmat_eq, det_add_vecMulVec]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- Even case n = 2*r: bordered matrix has odd size 2*r+1 and is skew-symmetric, so det = 0!
    have hn : n = 2 * r := by omega
    subst hn
    let B := Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (Matrix.of fun (_ : Fin 1) j => -v j) (Matrix.of fun i (_ : Fin 1) => v i) A
    have hB_skew : Bᵀ = -B := by
      ext x y
      cases x <;> cases y <;> simp [B, Matrix.fromBlocks]
      exact congrFun (congrFun hA_skew _) _
    have hB0 : B.det = 0 := by
      let e : Fin (2 * r + 1) ≃ Fin 1 ⊕ Fin (2 * r) :=
        { toFun := fun i => if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
          invFun := fun s => match s with | Sum.inl _ => ⟨0, by omega⟩ | Sum.inr j => ⟨j.val + 1, by omega⟩
          left_inv := fun i => by by_cases h : i.val = 0 <;> (simp [h]; ext; dsimp; omega)
          right_inv := fun s => by cases s with | inl i => simp [Subsingleton.elim i 0] | inr j => simp }
      rw [← Matrix.det_submatrix_equiv_self e]
      refine det_skew_odd_zero ⟨r, rfl⟩ (B.submatrix e e) ?_
      rw [Matrix.transpose_submatrix, hB_skew]; rfl
    rw [hB0, add_zero]
    exact det_LJLt_even L
  · -- Odd case n = 2*r + 1: A.det = 0, and bordered matrix B = L̃ * Jmat (m+1) * L̃ᵀ has even size 2*(r+1)!
    have hn : n = 2 * r + 1 := by omega
    subst hn
    rw [det_skew_odd_zero ⟨r, rfl⟩ A hA_skew, zero_add]
    let eRow : Fin (2 * (r + 1)) ≃ Fin 1 ⊕ Fin (2 * r + 1) :=
      { toFun := fun i => if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
        invFun := fun s => match s with | Sum.inl _ => ⟨0, by omega⟩ | Sum.inr j => ⟨j.val + 1, by omega⟩
        left_inv := fun i => by by_cases h : i.val = 0 <;> (simp [h]; ext; dsimp; omega)
        right_inv := fun s => by cases s with | inl i => simp [Subsingleton.elim i 0] | inr j => simp }
    let Laug : Matrix (Fin (2 * (r + 1))) (Fin (m + 1)) ℚ := Matrix.of fun i c =>
      if hi : i.val = 0 then (if c.val = 0 then 1 else 0)
      else (if hc : c.val = 0 then 0 else L ⟨i.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩)
    have hB_eq : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℚ)
        (Matrix.of fun (_ : Fin 1) j => -v j) (Matrix.of fun i (_ : Fin 1) => v i) A).submatrix eRow eRow =
        Laug * Jmat (m + 1) * Laugᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp only [eRow, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        symm
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Laug, Jmat]
          · intro c _ hc; simp only [Laug, Matrix.of_apply]; rw [dif_pos hi, if_neg (fun h => hc (Fin.ext h)), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc; simp only [Laug, Matrix.of_apply]; rw [dif_pos hj, if_neg (fun h => hc (Fin.ext h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [eRow, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, v]
        symm
        have hi0 : i = 0 := Fin.ext hi
        have hjne : j ≠ 0 := fun h => hj (congrArg Fin.val h)
        have hrow0 : ∀ b : Fin (m + 1), (∑ a : Fin (m + 1), Laug i a * Jmat (m + 1) a b) = Jmat (m + 1) ⟨0, by omega⟩ b := by
          intro b
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Laug, hi0]
          · intro c _ hc; simp only [Laug, Matrix.of_apply]; rw [dif_pos hi, if_neg (fun h => hc (Fin.ext h)), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hrow0]
        rw [Fin.sum_univ_succ]
        have h0 : Laug j 0 = 0 := by simp [Laug, hjne]
        rw [h0, mul_zero, zero_add, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hJ : Jmat (m + 1) ⟨0, by omega⟩ c.succ = -1 := by
          simp only [Jmat, Matrix.of_apply]
          rw [if_neg (by rw [Fin.lt_def, Fin.val_succ]; dsimp only; omega), if_pos (by rw [Fin.lt_def, Fin.val_succ]; dsimp only; omega)]
        have hL : Laug j c.succ = L ⟨j.val - 1, by omega⟩ c := by
          simp [Laug, hjne]
        rw [hJ, hL]; ring
      · simp only [eRow, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, v]
        symm
        have hine : i ≠ 0 := fun h => hi (congrArg Fin.val h)
        have hj0 : j = 0 := Fin.ext hj
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hL0 : Laug j ⟨0, by omega⟩ = 1 := by simp [Laug, hj0]
          rw [hL0, mul_one, Fin.sum_univ_succ]
          have h0 : Laug i 0 = 0 := by simp [Laug, hine]
          rw [h0, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hJ : Jmat (m + 1) c.succ ⟨0, by omega⟩ = 1 := by
            simp only [Jmat, Matrix.of_apply]
            rw [if_pos (by rw [Fin.lt_def, Fin.val_succ]; dsimp only; omega)]
          have hL : Laug i c.succ = L ⟨i.val - 1, by omega⟩ c := by
            simp [Laug, hine]
          rw [hJ, hL, mul_one]
        · intro c _ hc; simp only [Laug, Matrix.of_apply]; rw [dif_pos hj, if_neg (fun h => hc (Fin.ext h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [eRow, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, A]
        symm
        have hine : i ≠ 0 := fun h => hi (congrArg Fin.val h)
        have hjne : j ≠ 0 := fun h => hj (congrArg Fin.val h)
        rw [Fin.sum_univ_succ]
        have h0j : Laug j 0 = 0 := by simp [Laug, hjne]
        rw [h0j, mul_zero, zero_add]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hLb : Laug j b.succ = L ⟨j.val - 1, by omega⟩ b := by
          simp [Laug, hjne]
        rw [hLb]
        congr 1
        rw [Fin.sum_univ_succ]
        have h0i : Laug i 0 = 0 := by simp [Laug, hine]
        rw [h0i, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hLa : Laug i a.succ = L ⟨i.val - 1, by omega⟩ a := by
          simp [Laug, hine]
        have hJ : Jmat (m + 1) a.succ b.succ = Jmat m a b := by
          simp only [Jmat, Matrix.of_apply, Fin.lt_def, Fin.val_succ, Nat.add_lt_add_iff_right]
        rw [hLa, hJ]
    rw [← Matrix.det_submatrix_equiv_self eRow, hB_eq, det_LJLt_even]
    congr 1
    -- Only strictMono c with c 0 = 0 have nonzero minor in Laug, and those match strictMonoFinset (2*r+1) m!
    let S0 : Finset (Fin (2 * (r + 1)) → Fin (m + 1)) :=
      (strictMonoFinset (2 * (r + 1)) (m + 1)).filter fun c => (c ⟨0, by omega⟩).val = 0
    have hfilt : ∑ c ∈ S0, (Laug.submatrix id c).det =
        ∑ c ∈ strictMonoFinset (2 * (r + 1)) (m + 1), (Laug.submatrix id c).det := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
      have hsm : StrictMono c := (Finset.mem_filter.mp hc).2
      have hc0 : (c ⟨0, by omega⟩).val ≠ 0 := fun h => hnot (Finset.mem_filter.mpr ⟨hc, h⟩)
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j => ?_
      have hge : (c ⟨0, by omega⟩).val ≤ (c j).val := hsm.monotone (Fin.zero_le j)
      have hne : c j ≠ 0 := fun h => by have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      simp [Laug, hne]
    rw [← hfilt]
    refine Finset.sum_bij
      (fun (c : Fin (2 * r + 1) → Fin m) _ =>
        fun i : Fin (2 * (r + 1)) => if h : i.val = 0 then ⟨0, by omega⟩ else (c ⟨i.val - 1, by omega⟩).succ)
      ?_ ?_ ?_ ?_ |>.symm
    · intro c hc
      have hsm : StrictMono c := (Finset.mem_filter.mp hc).2
      simp only [S0, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simp⟩
      intro a b hab
      by_cases ha : a.val = 0
      · have hb : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        simp only [ha, hb, ↓reduceDIte, Fin.lt_def, Fin.val_succ]; omega
      · have hb : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        simp only [ha, hb, ↓reduceDIte, Fin.lt_def, Fin.val_succ]
        have hlt : (⟨a.val - 1, by omega⟩ : Fin (2 * r + 1)) < ⟨b.val - 1, by omega⟩ := by
          have : a.val < b.val := hab; simp only [Fin.lt_def]; omega
        have := hsm hlt
        simp only [Fin.lt_def] at this; omega
    · intro c1 _ c2 _ heq
      funext j
      have hj := congrFun heq ⟨j.val + 1, by omega⟩
      simp only [Nat.succ_ne_zero, ↓reduceDIte] at hj
      have hsub : (⟨j.val + 1 - 1, by omega⟩ : Fin (2 * r + 1)) = j := by ext; simp
      rw [hsub] at hj
      exact Fin.succ_injective _ hj
    · intro c' hc'
      simp only [S0, strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨hsm', hc0'⟩
      have hpos : ∀ j : Fin (2 * r + 1), 0 < (c' ⟨j.val + 1, by omega⟩).val := by
        intro j
        have hlt : c' ⟨0, by omega⟩ < c' ⟨j.val + 1, by omega⟩ := hsm' (by simp [Fin.lt_def])
        simp only [Fin.lt_def] at hlt; omega
      let c : Fin (2 * r + 1) → Fin m := fun j => ⟨(c' ⟨j.val + 1, by omega⟩).val - 1, by have := (c' ⟨j.val + 1, by omega⟩).isLt; have := hpos j; omega⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [strictMonoFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a b hab
        have h1 := hpos a; have h2 := hpos b
        have hlt := hsm' (show (⟨a.val + 1, by omega⟩ : Fin (2 * (r + 1))) < ⟨b.val + 1, by omega⟩ by
          simp only [Fin.lt_def] at hab ⊢; omega)
        simp only [Fin.lt_def] at hlt ⊢; dsimp [c]; omega
      · funext i
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; ext; dsimp; have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0]; exact hc0'.symm
        · simp only [hi, ↓reduceDIte, c]
          ext; dsimp
          have h1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * (r + 1))) = i := by ext; dsimp; omega
          have h2 := hpos ⟨i.val - 1, by omega⟩
          rw [h1] at h2 ⊢; omega
    · intro c _
      -- Block triangular expansion of Laug.submatrix id c': top-left 1, top row 0, bottom-right L.submatrix id c!
      rw [← Matrix.det_submatrix_equiv_self eRow.symm]
      have hblk : (Laug.submatrix id (fun i : Fin (2 * (r + 1)) =>
            if h : i.val = 0 then ⟨0, by omega⟩ else (c ⟨i.val - 1, by omega⟩).succ)).submatrix eRow.symm eRow.symm =
          Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 (L.submatrix id c) := by
        ext x y
        cases x with
        | inl i =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          cases y with
          | inl j =>
            have hj : j = 0 := Subsingleton.elim j 0; subst hj
            simp [eRow, Laug]
          | inr j => simp [eRow, Laug]
        | inr i =>
          cases y with
          | inl j =>
            have hj : j = 0 := Subsingleton.elim j 0; subst hj
            simp [eRow, Laug]
          | inr j =>
            simp only [Matrix.submatrix_apply, id_eq, eRow, Equiv.coe_fn_symm_mk, Laug, Matrix.of_apply,
              Nat.succ_ne_zero, ↓reduceDIte, Fin.val_succ, Matrix.fromBlocks_apply₂₂]
            congr 1 <;> (ext; dsimp; omega)
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma identity1 {n : ℕ} (hn : 1 ≤ n) :
    (M1 n).det = (∑ l ∈ stair n, D n l) ^ 2 := by
  have hp1 : ∑ l ∈ stair n, D n l = ∑ l ∈ stair n, D n l ^ 1 := by simp
  rw [M1_det_eq_LTLt hn, hp1, sum_stair_eq_sum_strictMono_power hn 1 (by omega)]
  simp only [pow_one]
  suffices hq : (((Lmat n * Tmat (2 * n - 1) * (Lmat n)ᵀ).det : ℤ) : ℚ) =
      (((∑ c ∈ strictMonoFinset n (2 * n - 1), ((Lmat n).submatrix id c).det) ^ 2 : ℤ) : ℚ) by
    exact_mod_cast hq
  let Lq : Matrix (Fin n) (Fin (2 * n - 1)) ℚ := (Lmat n).map (Int.cast : ℤ → ℚ)
  have h1 : (((Lmat n * Tmat (2 * n - 1) * (Lmat n)ᵀ).det : ℤ) : ℚ) =
      (Lq * (Tmat (2 * n - 1)).map (Int.cast : ℤ → ℚ) * Lqᵀ).det := by
    change (Int.castRingHom ℚ) (Lmat n * Tmat (2 * n - 1) * (Lmat n)ᵀ).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Lq, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : (((∑ c ∈ strictMonoFinset n (2 * n - 1), ((Lmat n).submatrix id c).det) ^ 2 : ℤ) : ℚ) =
      (∑ c ∈ strictMonoFinset n (2 * n - 1), (Lq.submatrix id c).det) ^ 2 := by
    push_cast
    congr 1
  rw [h1, h2]
  exact det_LTLt_universal Lq

end OMA.Proof_mo_324744

theorem OMA.solution : type_of% @OMA.S_mo_324744.main := by
  intro n hn
  exact ⟨OMA.Proof_mo_324744.identity1 hn, OMA.Proof_mo_324744.identity2 hn⟩

