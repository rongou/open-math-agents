import OMAStatements.S_mo_442057

namespace MO442057Proof

open OMA.S_mo_442057
open scoped BigOperators

private abbrev bs := bernsteinBasis
private abbrev rg := Finset.range
private abbrev ic {α : Type*} [Preorder α] (a b : α) := Set.Icc a b

section BernsteinMoments

private lemma bernsteinBasis_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ ic (0 : ℝ) 1) :
    0 ≤ bs n k x := by
  unfold bs bernsteinBasis
  have h1 : 0 ≤ x := hx.1
  have h2 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity

private lemma sum_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), bs n k x = 1 := by
  have h := add_pow x (1 - x) n
  have h1 : (x + (1 - x)) ^ n = 1 := by ring_nf
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bs bernsteinBasis
  ring

private lemma bernsteinOp_one (n : ℕ) (x : ℝ) :
    bernsteinOp n (fun _ => 1) x = 1 := by
  unfold bernsteinOp bernsteinPoly
  simp [sum_bernsteinBasis]

private lemma bernsteinOp_const (n : ℕ) (c x : ℝ) :
    bernsteinOp n (fun _ => c) x = c := by
  unfold bernsteinOp bernsteinPoly
  rw [← Finset.mul_sum, sum_bernsteinBasis, mul_one]

private lemma bernsteinOp_add (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    bernsteinOp n (fun t => f t + g t) x = bernsteinOp n f x + bernsteinOp n g x := by
  unfold bernsteinOp bernsteinPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma bernsteinOp_sub (n : ℕ) (f g : ℝ → ℝ) (x : ℝ) :
    bernsteinOp n (fun t => f t - g t) x = bernsteinOp n f x - bernsteinOp n g x := by
  unfold bernsteinOp bernsteinPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma bernsteinOp_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinOp n (fun t => c * f t) x = c * bernsteinOp n f x := by
  unfold bernsteinOp bernsteinPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma grid_mem_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ rg (n + 1)) :
    ((k : ℝ) / n) ∈ ic (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  exact Nat.cast_le.mpr hkn

private lemma bernsteinOp_contraction {n : ℕ} {x M : ℝ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) (_hM : 0 ≤ M)
    (hh : ∀ y ∈ ic (0 : ℝ) 1, |h y| ≤ M) :
    |bernsteinOp n h x| ≤ M := by
  unfold bernsteinOp bernsteinPoly
  calc |∑ k ∈ rg (n + 1), h ((k : ℝ) / n) * bs n k x|
      ≤ ∑ k ∈ rg (n + 1), |h ((k : ℝ) / n) * bs n k x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ rg (n + 1), |h ((k : ℝ) / n)| * bs n k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg hx)]
    _ ≤ ∑ k ∈ rg (n + 1), M * bs n k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hh _ (grid_mem_Icc hn hk)) (bernsteinBasis_nonneg hx)
    _ = M * ∑ k ∈ rg (n + 1), bs n k x := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_bernsteinBasis, mul_one]

private lemma sum_mul_bernsteinBasis (m : ℕ) (φ : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ rg (m + 2), (k : ℝ) * φ k * bs (m + 1) k x =
      ((m : ℝ) + 1) * x * ∑ j ∈ rg (m + 1), φ (j + 1) * bs m j x := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold bs bernsteinBasis
  have hch : (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) =
      (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
  rw [hsub, pow_succ]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hch
  calc ((j + 1 : ℕ) : ℝ) * φ (j + 1) *
        ((Nat.choose (m + 1) (j + 1) : ℝ) * (x ^ j * x) * (1 - x) ^ (m - j))
      = φ (j + 1) * ((Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
        x * x ^ j * (1 - x) ^ (m - j) := by ring
    _ = φ (j + 1) * (((m : ℝ) + 1) * (Nat.choose m j : ℝ)) *
        x * x ^ j * (1 - x) ^ (m - j) := by rw [← hch]
    _ = ((m : ℝ) + 1) * x * (φ (j + 1) * ((Nat.choose m j : ℝ) * x ^ j * (1 - x) ^ (m - j))) := by
        ring

private lemma falling_moment_1 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), (k : ℝ) * bs n k x = (n : ℝ) * x := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bernsteinBasis m (fun _ => 1) x
    simp only [mul_one, one_mul, sum_bernsteinBasis] at h
    simpa [Nat.cast_succ] using h

private lemma falling_moment_2 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bernsteinBasis m (fun k => (k : ℝ) - 1) x
    have hinner : ∑ j ∈ rg (m + 1), (((j + 1 : ℕ) : ℝ) - 1) * bs m j x =
        (m : ℝ) * x := by
      have heq : ∑ j ∈ rg (m + 1), (((j + 1 : ℕ) : ℝ) - 1) * bs m j x =
          ∑ j ∈ rg (m + 1), (j : ℝ) * bs m j x := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [heq, falling_moment_1]
    rw [hinner] at h
    push_cast at h ⊢
    linarith

private lemma falling_moment_3 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bernsteinBasis m (fun k => ((k : ℝ) - 1) * ((k : ℝ) - 2)) x
    have hlhs : ∑ k ∈ rg (m + 2),
        (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2)) * bs (m + 1) k x =
        ∑ k ∈ rg (m + 2),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bs (m + 1) k x := by
      refine Finset.sum_congr rfl fun k _ => by ring
    have hinner : ∑ j ∈ rg (m + 1),
        ((((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2)) * bs m j x =
        (m : ℝ) * ((m : ℝ) - 1) * x ^ 2 := by
      have heq : ∑ j ∈ rg (m + 1),
          ((((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2)) * bs m j x =
          ∑ j ∈ rg (m + 1), (j : ℝ) * ((j : ℝ) - 1) * bs m j x := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [heq, falling_moment_2]
    rw [hlhs, hinner] at h
    push_cast at h ⊢
    linarith

private lemma falling_moment_4 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * x ^ 4 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := sum_mul_bernsteinBasis m
      (fun k => ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) x
    have hlhs : ∑ k ∈ rg (m + 2),
        (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) * bs (m + 1) k x =
        ∑ k ∈ rg (m + 2),
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bs (m + 1) k x := by
      refine Finset.sum_congr rfl fun k _ => by ring
    have hinner : ∑ j ∈ rg (m + 1),
        ((((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2) * (((j + 1 : ℕ) : ℝ) - 3)) *
          bs m j x =
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * x ^ 3 := by
      have heq : ∑ j ∈ rg (m + 1),
          ((((j + 1 : ℕ) : ℝ) - 1) * (((j + 1 : ℕ) : ℝ) - 2) * (((j + 1 : ℕ) : ℝ) - 3)) *
            bs m j x =
          ∑ j ∈ rg (m + 1),
            (j : ℝ) * ((j : ℝ) - 1) * ((j : ℝ) - 2) * bs m j x := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [heq, falling_moment_3]
    rw [hlhs, hinner] at h
    push_cast at h ⊢
    linarith

private lemma raw_moment_2 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 + (n : ℝ) * x := by
  have heq : ∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k x =
      ∑ k ∈ rg (n + 1),
        ((k : ℝ) * ((k : ℝ) - 1) * bs n k x + (k : ℝ) * bs n k x) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, Finset.sum_add_distrib, falling_moment_2, falling_moment_1]

private lemma raw_moment_3 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), (k : ℝ) ^ 3 * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3 +
        3 * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) + (n : ℝ) * x := by
  have heq : ∑ k ∈ rg (n + 1), (k : ℝ) ^ 3 * bs n k x =
      ∑ k ∈ rg (n + 1),
        (((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bs n k x +
          3 * ((k : ℝ) * ((k : ℝ) - 1) * bs n k x)) +
          (k : ℝ) * bs n k x) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    falling_moment_3, falling_moment_2, falling_moment_1]

private lemma raw_moment_4 (n : ℕ) (x : ℝ) :
    ∑ k ∈ rg (n + 1), (k : ℝ) ^ 4 * bs n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * x ^ 4 +
        6 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3) +
        7 * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) + (n : ℝ) * x := by
  have heq : ∑ k ∈ rg (n + 1), (k : ℝ) ^ 4 * bs n k x =
      ∑ k ∈ rg (n + 1),
        ((((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bs n k x +
          6 * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bs n k x)) +
          7 * ((k : ℝ) * ((k : ℝ) - 1) * bs n k x)) +
          (k : ℝ) * bs n k x) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    falling_moment_4, falling_moment_3, falling_moment_2, falling_moment_1]

private lemma central_moment_1 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) * bs n k x = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) * bs n k x =
      (1 / (n : ℝ)) * (∑ k ∈ rg (n + 1), (k : ℝ) * bs n k x) -
        x * (∑ k ∈ rg (n + 1), bs n k x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, falling_moment_1, sum_bernsteinBasis]
  field_simp [hn0]
  ring

private lemma central_moment_2 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x =
      x * (1 - x) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x =
      (1 / (n : ℝ) ^ 2) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k x) -
      (2 * x / (n : ℝ)) * (∑ k ∈ rg (n + 1), (k : ℝ) * bs n k x) +
      x ^ 2 * (∑ k ∈ rg (n + 1), bs n k x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, raw_moment_2, falling_moment_1, sum_bernsteinBasis]
  field_simp [hn0]
  ring

private lemma central_moment_3 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x =
      x * (1 - x) * (1 - 2 * x) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x =
      (1 / (n : ℝ) ^ 3) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 3 * bs n k x) -
      (3 * x / (n : ℝ) ^ 2) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k x) +
      (3 * x ^ 2 / (n : ℝ)) * (∑ k ∈ rg (n + 1), (k : ℝ) * bs n k x) -
      x ^ 3 * (∑ k ∈ rg (n + 1), bs n k x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, raw_moment_3, raw_moment_2, falling_moment_1, sum_bernsteinBasis]
  field_simp [hn0]
  ring

private lemma central_moment_4 {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x =
      3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
        x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x =
      (1 / (n : ℝ) ^ 4) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 4 * bs n k x) -
      (4 * x / (n : ℝ) ^ 3) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 3 * bs n k x) +
      (6 * x ^ 2 / (n : ℝ) ^ 2) * (∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k x) -
      (4 * x ^ 3 / (n : ℝ)) * (∑ k ∈ rg (n + 1), (k : ℝ) * bs n k x) +
      x ^ 4 * (∑ k ∈ rg (n + 1), bs n k x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, raw_moment_4, raw_moment_3, raw_moment_2, falling_moment_1, sum_bernsteinBasis]
  field_simp [hn0]
  ring

private lemma central_moment_2_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (_hx : x ∈ ic (0 : ℝ) 1) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x ≤
      1 / (4 * (n : ℝ)) := by
  rw [central_moment_2 hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [div_le_div_iff₀ hn_pos (by positivity)]
  nlinarith

private lemma central_moment_3_abs_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ ic (0 : ℝ) 1) :
    |∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x| ≤
      1 / (8 * (n : ℝ) ^ 2) := by
  rw [central_moment_3 hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  have hpoly : |x * (1 - x) * (1 - 2 * x)| ≤ 1 / 8 := by
    let u := 1 - 2 * x
    have hu_sq : u ^ 2 ≤ 1 := by
      have h1 : -1 ≤ u := by dsimp [u]; linarith [hx.2]
      have h2 : u ≤ 1 := by dsimp [u]; linarith [hx.1]
      nlinarith
    have h1mu : 0 ≤ 1 - u ^ 2 := by linarith
    have h1mu_le : 1 - u ^ 2 ≤ 1 := by linarith [sq_nonneg u]
    have hamgm : u ^ 2 * (1 - u ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
    have hsq : (x * (1 - x) * (1 - 2 * x)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      have hid : x * (1 - x) * (1 - 2 * x) = u * (1 - u ^ 2) / 4 := by dsimp [u]; ring
      rw [hid]
      have hprod : (u * (1 - u ^ 2)) ^ 2 = (u ^ 2 * (1 - u ^ 2)) * (1 - u ^ 2) := by ring
      have hprod_le : (u * (1 - u ^ 2)) ^ 2 ≤ 1 / 4 := by
        rw [hprod]
        calc (u ^ 2 * (1 - u ^ 2)) * (1 - u ^ 2)
            ≤ (1 / 4) * 1 := mul_le_mul hamgm h1mu_le h1mu (by norm_num)
          _ = 1 / 4 := mul_one _
      nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
  nlinarith [sq_pos_of_pos hn_pos]

private lemma central_moment_4_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ ic (0 : ℝ) 1) :
    ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x ≤
      3 / (16 * (n : ℝ) ^ 2) := by
  rw [central_moment_4 hn]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let t := x * (1 - x)
  have ht0 : 0 ≤ t := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have ht1 : t ≤ 1 / 4 := by dsimp [t]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hrew : 3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
      x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3 =
      (3 * t ^ 2 + t * (1 - 6 * t) / (n : ℝ)) / (n : ℝ) ^ 2 := by
    dsimp [t]; field_simp [ne_of_gt hn_pos]
  rw [hrew]
  have hnum : 3 * t ^ 2 + t * (1 - 6 * t) / (n : ℝ) ≤ 3 / 16 := by
    rcases le_total (1 - 6 * t) 0 with hneg | hpos
    · have hterm : t * (1 - 6 * t) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht0 hneg) hn_pos.le
      nlinarith
    · have hterm : t * (1 - 6 * t) / (n : ℝ) ≤ t * (1 - 6 * t) :=
        div_le_self (mul_nonneg ht0 hpos) hn_ge1
      nlinarith [sq_nonneg (t - 1 / 6)]
  have hdiv : (3 * t ^ 2 + t * (1 - 6 * t) / (n : ℝ)) / (n : ℝ) ^ 2 ≤ (3 / 16) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have heq : (3 / 16 : ℝ) / (n : ℝ) ^ 2 = 3 / (16 * (n : ℝ) ^ 2) := by ring
  linarith

theorem part1_moments (n : ℕ) (x : ℝ) (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) :
    bernsteinOp n (fun _ => 1) x = 1 ∧
    (∀ k : ℕ, 0 ≤ bs n k x) ∧
    (∀ (h : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ y ∈ ic (0 : ℝ) 1, |h y| ≤ M) →
      |bernsteinOp n h x| ≤ M) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) * bs n k x = 0) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x =
      x * (1 - x) / n) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x ≤
      1 / (4 * (n : ℝ))) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x =
      x * (1 - x) * (1 - 2 * x) / (n : ℝ) ^ 2) ∧
    (|∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x| ≤
      1 / (8 * (n : ℝ) ^ 2)) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x =
      3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
        x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3) ∧
    (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x ≤
      3 / (16 * (n : ℝ) ^ 2)) :=
  ⟨bernsteinOp_one n x,
   fun _ => bernsteinBasis_nonneg hx,
   fun _ _ hM hh => bernsteinOp_contraction hn hx hM hh,
   central_moment_1 hn x,
   central_moment_2 hn x,
   central_moment_2_le hn hx,
   central_moment_3 hn x,
   central_moment_3_abs_le hn hx,
   central_moment_4 hn x,
   central_moment_4_le hn hx⟩

end BernsteinMoments

section Popoviciu

private lemma modCont_bddAbove {f : ℝ → ℝ} (hf : ContinuousOn f (ic (0 : ℝ) 1)) (δ : ℝ) :
    BddAbove {d : ℝ | ∃ x ∈ ic (0 : ℝ) 1, ∃ y ∈ ic (0 : ℝ) 1,
      |y - x| ≤ δ ∧ d = |f y - f x|} := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf with ⟨B, hB⟩
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨x, hx, y, hy, _, rfl⟩
  have h1 : |f x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
  have h2 : |f y| ≤ B := by simpa [Real.norm_eq_abs] using hB y hy
  calc |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
    _ ≤ B + B := add_le_add h2 h1
    _ = 2 * B := by ring

private lemma abs_sub_le_modCont {f : ℝ → ℝ} (hf : ContinuousOn f (ic (0 : ℝ) 1))
    {δ x y : ℝ} (hx : x ∈ ic (0 : ℝ) 1) (hy : y ∈ ic (0 : ℝ) 1) (hxy : |y - x| ≤ δ) :
    |f y - f x| ≤ modCont f δ :=
  le_csSup (modCont_bddAbove hf δ) ⟨x, hx, y, hy, hxy, rfl⟩

private lemma modCont_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (ic (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ modCont f δ := by
  have h := abs_sub_le_modCont hf (x := 0) (y := 0) ⟨le_refl 0, zero_le_one⟩
    ⟨le_refl 0, zero_le_one⟩ (by simpa using hδ)
  simpa using h

private lemma abs_sub_le_modCont_quad {f : ℝ → ℝ} (hf : ContinuousOn f (ic (0 : ℝ) 1))
    {δ x y : ℝ} (hδ : 0 < δ) (hx : x ∈ ic (0 : ℝ) 1) (hy : y ∈ ic (0 : ℝ) 1) :
    |f y - f x| ≤ modCont f δ * (1 + (y - x) ^ 2 / δ ^ 2) := by
  have hω_nn : 0 ≤ modCont f δ := modCont_nonneg hf hδ.le
  by_cases hle : |y - x| ≤ δ
  · have h1 := abs_sub_le_modCont hf hx hy hle
    have h2 : (0 : ℝ) ≤ (y - x) ^ 2 / δ ^ 2 := by positivity
    nlinarith
  · push Not at hle
    let m : ℕ := Nat.floor (|y - x| / δ)
    have hm_le : (m : ℝ) ≤ |y - x| / δ :=
      Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
    have hm_lt : |y - x| / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let z : ℕ → ℝ := fun j => x + ((j : ℝ) / ((m : ℝ) + 1)) * (y - x)
    have hz_mem : ∀ j ≤ m + 1, z j ∈ ic (0 : ℝ) 1 := by
      intro j hj
      let t : ℝ := (j : ℝ) / ((m : ℝ) + 1)
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) hm1_pos.le
      have ht1 : t ≤ 1 := (div_le_one hm1_pos).mpr (by exact_mod_cast hj)
      have hconv : z j = (1 - t) * x + t * y := by dsimp [z, t]; ring
      rw [hconv]
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hz_step : ∀ j < m + 1, |z (j + 1) - z j| ≤ δ := by
      intro j _
      have hdiff : z (j + 1) - z j = (y - x) / ((m : ℝ) + 1) := by
        dsimp [z]; push_cast; field_simp [ne_of_gt hm1_pos]; ring
      rw [hdiff, abs_div, abs_of_pos hm1_pos, div_le_iff₀ hm1_pos]
      have h1 := (div_lt_iff₀ hδ).mp hm_lt
      linarith
    have htele : f y - f x = ∑ j ∈ rg (m + 1), (f (z (j + 1)) - f (z j)) := by
      have hsum := Finset.sum_range_sub (fun j => f (z j)) (m + 1)
      have hz0 : z 0 = x := by simp [z]
      have hzm : z (m + 1) = y := by
        dsimp [z]; push_cast; field_simp [ne_of_gt hm1_pos]; ring
      rw [hz0, hzm] at hsum
      exact hsum.symm
    have habs_le : |f y - f x| ≤ ((m : ℝ) + 1) * modCont f δ := by
      rw [htele]
      calc |∑ j ∈ rg (m + 1), (f (z (j + 1)) - f (z j))|
          ≤ ∑ j ∈ rg (m + 1), |f (z (j + 1)) - f (z j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ rg (m + 1), modCont f δ := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjlt : j < m + 1 := Finset.mem_range.mp hj
              exact abs_sub_le_modCont hf (hz_mem j (le_of_lt hjlt)) (hz_mem (j + 1) hjlt)
                (hz_step j hjlt)
        _ = ((m : ℝ) + 1) * modCont f δ := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hgt1 : 1 < |y - x| / δ := (one_lt_div hδ).mpr hle
    have hsq : |y - x| / δ ≤ (y - x) ^ 2 / δ ^ 2 := by
      have h1 : (|y - x| / δ) ^ 2 = (y - x) ^ 2 / δ ^ 2 := by
        rw [div_pow, sq_abs]
      nlinarith
    have hm1_le : (m : ℝ) + 1 ≤ 1 + (y - x) ^ 2 / δ ^ 2 := by linarith
    calc |f y - f x| ≤ ((m : ℝ) + 1) * modCont f δ := habs_le
      _ ≤ (1 + (y - x) ^ 2 / δ ^ 2) * modCont f δ := mul_le_mul_of_nonneg_right hm1_le hω_nn
      _ = modCont f δ * (1 + (y - x) ^ 2 / δ ^ 2) := mul_comm _ _

theorem popoviciu_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContinuousOn f (ic (0 : ℝ) 1)) (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) :
    |bernsteinOp n f x - f x| ≤ (5 / 4 : ℝ) * modCont f (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hδ_pos : 0 < 1 / Real.sqrt n := div_pos one_pos (Real.sqrt_pos.mpr hn_pos)
  have hδ_sq : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hdiff : bernsteinOp n f x - f x =
      ∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x := by
    unfold bernsteinOp bernsteinPoly
    calc (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) - f x
        = (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) -
            f x * ∑ k ∈ rg (n + 1), bs n k x := by
            rw [sum_bernsteinBasis, mul_one]
      _ = ∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hω_nn : 0 ≤ modCont f (1 / Real.sqrt n) := modCont_nonneg hf hδ_pos.le
  calc |∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x|
      ≤ ∑ k ∈ rg (n + 1), |(f ((k : ℝ) / n) - f x) * bs n k x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ rg (n + 1), |f ((k : ℝ) / n) - f x| * bs n k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg hx)]
    _ ≤ ∑ k ∈ rg (n + 1),
          (modCont f (1 / Real.sqrt n) *
            (1 + ((k : ℝ) / n - x) ^ 2 / (1 / Real.sqrt n) ^ 2)) * bs n k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right
            (abs_sub_le_modCont_quad hf hδ_pos hx (grid_mem_Icc hn hk))
            (bernsteinBasis_nonneg hx)
    _ = modCont f (1 / Real.sqrt n) *
          ((∑ k ∈ rg (n + 1), bs n k x) +
            (n : ℝ) * ∑ k ∈ rg (n + 1),
              ((k : ℝ) / n - x) ^ 2 * bs n k x) := by
          rw [hδ_sq, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by field_simp [ne_of_gt hn_pos]
    _ = modCont f (1 / Real.sqrt n) * (1 + x * (1 - x)) := by
          rw [sum_bernsteinBasis, central_moment_2 hn, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    _ ≤ modCont f (1 / Real.sqrt n) * (5 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hω_nn
          nlinarith [sq_nonneg (x - 1 / 2)]
    _ = (5 / 4 : ℝ) * modCont f (1 / Real.sqrt n) := mul_comm _ _

end Popoviciu

section TaylorAndSmoothness

private lemma hasDerivWithinAt_Ici_of_Icc {h h' : ℝ → ℝ} {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Set.Ico a b)
    (hd : HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t) :
    HasDerivWithinAt h (h' t) (Set.Ici t) t := by
  refine hd.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Set.Iio 1, isOpen_Iio, lt_of_lt_of_le ht.2 hb, fun z hz => ?_⟩
  exact ⟨le_trans ha (le_trans ht.1 hz.2), le_of_lt hz.1⟩

private lemma hasDerivWithinAt_Iic_of_Icc {h h' : ℝ → ℝ} {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Set.Ioc a b)
    (hd : HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t) :
    HasDerivWithinAt h (h' t) (Set.Iic t) t := by
  refine hd.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Set.Ioi 0, isOpen_Ioi, lt_of_le_of_lt ha ht.1, fun z hz => ?_⟩
  exact ⟨le_of_lt hz.1, le_trans hz.2 (le_trans ht.2 hb)⟩

private lemma abs_le_of_deriv_le_pow_right {h h' : ℝ → ℝ} {a b C : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) (_hC : 0 ≤ C)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t)
    (h0 : h a = 0)
    (hbd : ∀ t ∈ Set.Ico a b, |h' t| ≤ C * (t - a) ^ m) :
    ∀ t ∈ ic a b, |h t| ≤ C / ((m : ℝ) + 1) * (t - a) ^ (m + 1) := by
  have hsub : ic a b ⊆ ic (0 : ℝ) 1 := fun t ht =>
    ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  have hcont0 : ContinuousOn h (ic (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hcont : ContinuousOn h (ic a b) := hcont0.mono hsub
  have hderiv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt h (h' t) (Set.Ici t) t :=
    fun t ht => hasDerivWithinAt_Ici_of_Icc ha hb ht (hd t (hsub ⟨ht.1, ht.2.le⟩))
  let B : ℝ → ℝ := fun t => C / ((m : ℝ) + 1) * (t - a) ^ (m + 1)
  let B' : ℝ → ℝ := fun t => C * (t - a) ^ m
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s - a) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (t - a) ^ (m + 1 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const a).pow (m + 1)
    have h2 := h1.const_mul (C / ((m : ℝ) + 1))
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have heq : C / ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * (t - a) ^ (m + 1 - 1) * 1) = B' t := by
      dsimp [B']; push_cast; field_simp [hm1]
    rwa [heq] at h2
  have hBa : ‖h a‖ ≤ B a := by simp [h0, B]
  have hbound : ∀ t ∈ Set.Ico a b, ‖h' t‖ ≤ B' t := fun t ht => by
    simpa [Real.norm_eq_abs, B'] using hbd t ht
  intro t ht
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv hBa hB hbound ht
  simpa [Real.norm_eq_abs, B] using hres

private lemma abs_le_of_deriv_le_pow_left {h h' : ℝ → ℝ} {b a C : ℝ} {m : ℕ}
    (hb : 0 ≤ b) (_hba : b ≤ a) (ha : a ≤ 1) (_hC : 0 ≤ C)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t)
    (h0 : h a = 0)
    (hbd : ∀ t ∈ Set.Ioc b a, |h' t| ≤ C * (a - t) ^ m) :
    ∀ t ∈ ic b a, |h t| ≤ C / ((m : ℝ) + 1) * (a - t) ^ (m + 1) := by
  let g : ℝ → ℝ := fun s => h (a - s)
  let g' : ℝ → ℝ := fun s => -h' (a - s)
  have hmaps : Set.MapsTo (fun s => a - s) (ic 0 (a - b)) (ic (0 : ℝ) 1) := by
    intro s hs
    exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hcont0 : ContinuousOn h (ic (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hcont : ContinuousOn g (ic 0 (a - b)) :=
    hcont0.comp (continuousOn_const.sub continuousOn_id) hmaps
  have hderiv : ∀ s ∈ Set.Ico 0 (a - b), HasDerivWithinAt g (g' s) (Set.Ici s) s := by
    intro s hs
    have hmem : a - s ∈ Set.Ioc b a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : HasDerivWithinAt h (h' (a - s)) (Set.Iic (a - s)) (a - s) :=
      hasDerivWithinAt_Iic_of_Icc hb ha hmem
        (hd (a - s) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    have h2 : HasDerivWithinAt (fun u : ℝ => a - u) (-1) (Set.Ici s) s := by
      have h2' : HasDerivAt (fun u : ℝ => a - u) (0 - 1) s :=
        (hasDerivAt_const s a).sub (hasDerivAt_id s)
      rw [zero_sub] at h2'
      exact h2'.hasDerivWithinAt
    have hmaps_s : Set.MapsTo (fun u : ℝ => a - u) (Set.Ici s) (Set.Iic (a - s)) := by
      intro u hu; change a - u ≤ a - s; linarith [show s ≤ u from hu]
    have hcomp := h1.comp s h2 hmaps_s
    rw [mul_neg_one] at hcomp
    exact hcomp
  let B : ℝ → ℝ := fun s => C / ((m : ℝ) + 1) * s ^ (m + 1)
  let B' : ℝ → ℝ := fun s => C * s ^ m
  have hB : ∀ s : ℝ, HasDerivAt B (B' s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => u ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ (m + 1 - 1)) s :=
      hasDerivAt_pow (m + 1) s
    have h2 := h1.const_mul (C / ((m : ℝ) + 1))
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have heq : C / ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * s ^ (m + 1 - 1)) = B' s := by
      dsimp [B']; push_cast; field_simp [hm1]
    rwa [heq] at h2
  have hB0 : ‖g 0‖ ≤ B 0 := by simp [g, h0, B]
  have hbound : ∀ s ∈ Set.Ico 0 (a - b), ‖g' s‖ ≤ B' s := by
    intro s hs
    have hmem : a - s ∈ Set.Ioc b a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := hbd (a - s) hmem
    have hsub : a - (a - s) = s := by ring
    rw [hsub] at h
    simpa [Real.norm_eq_abs, g', B', abs_neg] using h
  intro t ht
  have hs_mem : a - t ∈ ic 0 (a - b) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hderiv hB0 hB hbound hs_mem
  have hat : a - (a - t) = t := by ring
  simpa [Real.norm_eq_abs, g, B, hat] using hres

private lemma abs_le_of_deriv_le_pow {h h' : ℝ → ℝ} {x C : ℝ} {m : ℕ}
    (hx : x ∈ ic (0 : ℝ) 1) (hC : 0 ≤ C)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t)
    (h0 : h x = 0)
    (hbd : ∀ t ∈ ic (0 : ℝ) 1, |h' t| ≤ C * |t - x| ^ m) :
    ∀ y ∈ ic (0 : ℝ) 1, |h y| ≤ C / ((m : ℝ) + 1) * |y - x| ^ (m + 1) := by
  intro y hy
  rcases le_total x y with hxy | hyx
  · have h := abs_le_of_deriv_le_pow_right hx.1 hxy hy.2 hC hd h0
      (fun t ht => by
        have h1 := hbd t ⟨le_trans hx.1 ht.1, le_trans ht.2.le hy.2⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1)
      y ⟨hxy, le_refl y⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have h := abs_le_of_deriv_le_pow_left hy.1 hyx hx.2 hC hd h0
      (fun t ht => by
        have h1 := hbd t ⟨le_trans hy.1 ht.1.le, le_trans ht.2 hx.2⟩
        have habs : |t - x| = x - t := by
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; ring
        rwa [habs] at h1)
      y ⟨le_refl y, hyx⟩
    have habs : |y - x| = x - y := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)]; ring
    rwa [habs]

private lemma mvt_lip_on_Icc {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t)
    (hbd : ∀ t ∈ ic (0 : ℝ) 1, |f' t| ≤ M)
    {x y : ℝ} (hx : x ∈ ic (0 : ℝ) 1) (hy : y ∈ ic (0 : ℝ) 1) :
    |f y - f x| ≤ M * |y - x| := by
  have h := abs_le_of_deriv_le_pow (h := fun t => f t - f x) (h' := f') (m := 0) hx hM
    (fun t ht => (hd t ht).sub_const (f x)) (sub_self _)
    (fun t ht => by simpa using hbd t ht) y hy
  simpa using h

private lemma taylor1_rem {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t)
    (hlip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f' v - f' u| ≤ L * |v - u|)
    {x y : ℝ} (hx : x ∈ ic (0 : ℝ) 1) (hy : y ∈ ic (0 : ℝ) 1) :
    |f y - f x - f' x * (y - x)| ≤ L / 2 * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun t => f t - f x - f' x * (t - x)
  let h' : ℝ → ℝ := fun t => f' t - f' x
  have hderiv : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt h (h' t) (ic (0 : ℝ) 1) t := by
    intro t ht
    have h1 := (hd t ht).sub_const (f x)
    have h2 : HasDerivWithinAt (fun s : ℝ => f' x * (s - x)) (f' x * 1) (ic (0 : ℝ) 1) t :=
      (((hasDerivAt_id t).sub_const x).const_mul (f' x)).hasDerivWithinAt
    have hsub := h1.sub h2
    rw [mul_one] at hsub
    exact hsub
  have hres := abs_le_of_deriv_le_pow (m := 1) hx hL hderiv (by simp [h])
    (fun t ht => by simpa [h'] using hlip x hx t ht) y hy
  have hcast : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [hcast, sq_abs] at hres
  exact hres

private lemma taylor3_rem {f f' f'' f''' : ℝ → ℝ} {L₃ : ℝ} (hL₃ : 0 ≤ L₃)
    (hd1 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t)
    (hd2 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (ic (0 : ℝ) 1) t)
    (hd3 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f'' (f''' t) (ic (0 : ℝ) 1) t)
    (hlip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f''' v - f''' u| ≤ L₃ * |v - u|)
    {x y : ℝ} (hx : x ∈ ic (0 : ℝ) 1) (hy : y ∈ ic (0 : ℝ) 1) :
    |f y - (f x + f' x * (y - x) + f'' x / 2 * (y - x) ^ 2 + f''' x / 6 * (y - x) ^ 3)| ≤
      L₃ / 24 * (y - x) ^ 4 := by
  let r₂ : ℝ → ℝ := fun t => f'' t - f'' x - f''' x * (t - x)
  let r₁ : ℝ → ℝ := fun t => f' t - f' x - f'' x * (t - x) - f''' x / 2 * (t - x) ^ 2
  let r₀ : ℝ → ℝ := fun t =>
    f t - (f x + f' x * (t - x) + f'' x / 2 * (t - x) ^ 2 + f''' x / 6 * (t - x) ^ 3)
  have hr₂_bd : ∀ t ∈ ic (0 : ℝ) 1, |r₂ t| ≤ L₃ / 2 * |t - x| ^ 2 := by
    intro t ht
    have h := taylor1_rem hL₃ hd3 hlip hx ht
    rwa [← sq_abs (t - x)] at h
  have hr₁_deriv : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt r₁ (r₂ t) (ic (0 : ℝ) 1) t := by
    intro t ht
    have h1 := (hd2 t ht).sub_const (f' x)
    have h2 : HasDerivWithinAt (fun s : ℝ => f'' x * (s - x)) (f'' x * 1) (ic (0 : ℝ) 1) t :=
      (((hasDerivAt_id t).sub_const x).const_mul (f'' x)).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s : ℝ => f''' x / 2 * (s - x) ^ 2)
        (f''' x / 2 * (2 * (t - x) ^ (2 - 1) * 1)) (ic (0 : ℝ) 1) t :=
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (f''' x / 2)).hasDerivWithinAt
    have hcomb := (h1.sub h2).sub h3
    have heq : f'' t - f'' x * 1 - f''' x / 2 * (2 * (t - x) ^ (2 - 1) * 1) = r₂ t := by
      dsimp [r₂]; ring
    rwa [heq] at hcomb
  have hr₁_bd : ∀ t ∈ ic (0 : ℝ) 1, |r₁ t| ≤ L₃ / 6 * |t - x| ^ 3 := by
    intro t ht
    have h := abs_le_of_deriv_le_pow (m := 2) hx (by positivity) hr₁_deriv (by simp [r₁]) hr₂_bd t ht
    have hdiv : L₃ / 2 / ((2 : ℕ) + 1 : ℝ) = L₃ / 6 := by norm_num; ring
    rwa [hdiv] at h
  have hr₀_deriv : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt r₀ (r₁ t) (ic (0 : ℝ) 1) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s : ℝ => f' x * (s - x)) (f' x * 1) (ic (0 : ℝ) 1) t :=
      (((hasDerivAt_id t).sub_const x).const_mul (f' x)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s : ℝ => f'' x / 2 * (s - x) ^ 2)
        (f'' x / 2 * (2 * (t - x) ^ (2 - 1) * 1)) (ic (0 : ℝ) 1) t :=
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (f'' x / 2)).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s : ℝ => f''' x / 6 * (s - x) ^ 3)
        (f''' x / 6 * (3 * (t - x) ^ (3 - 1) * 1)) (ic (0 : ℝ) 1) t :=
      ((((hasDerivAt_id t).sub_const x).pow 3).const_mul (f''' x / 6)).hasDerivWithinAt
    have hpoly := (((hasDerivAt_const t (f x)).hasDerivWithinAt.add h1).add h2).add h3
    have hcomb := (hd1 t ht).sub hpoly
    have heq : f' t - (0 + f' x * 1 + f'' x / 2 * (2 * (t - x) ^ (2 - 1) * 1) +
        f''' x / 6 * (3 * (t - x) ^ (3 - 1) * 1)) = r₁ t := by
      dsimp [r₁]; ring
    rwa [heq] at hcomb
  have hr₀_bd := abs_le_of_deriv_le_pow (m := 3) hx (by positivity) hr₀_deriv (by simp [r₀])
    hr₁_bd y hy
  have hdiv : L₃ / 6 / ((3 : ℕ) + 1 : ℝ) = L₃ / 24 := by norm_num; ring
  have hpow4 : |y - x| ^ 4 = (y - x) ^ 4 := by
    have h1 : |y - x| ^ 4 = (|y - x| ^ 2) ^ 2 := by ring
    have h2 : (y - x) ^ 4 = ((y - x) ^ 2) ^ 2 := by ring
    rw [h1, h2, sq_abs]
  rwa [hdiv, hpow4] at hr₀_bd

theorem lipschitz_bound (f : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ)
    (hL : 0 ≤ L)
    (hlip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f v - f u| ≤ L * |v - u|)
    (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) :
    |bernsteinOp n f x - f x| ≤ L / (2 * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdiff : bernsteinOp n f x - f x =
      ∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x := by
    unfold bernsteinOp bernsteinPoly
    calc (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) - f x
        = (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) -
            f x * ∑ k ∈ rg (n + 1), bs n k x := by
            rw [sum_bernsteinBasis, mul_one]
      _ = ∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
  have hcs_sq : (∑ k ∈ rg (n + 1), |(k : ℝ) / n - x| * bs n k x) ^ 2 ≤
      1 / (4 * (n : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (rg (n + 1))
      (fun k => Real.sqrt (bs n k x))
      (fun k => Real.sqrt (bs n k x) * |(k : ℝ) / n - x|)
    have hlhs : ∑ k ∈ rg (n + 1),
        Real.sqrt (bs n k x) *
          (Real.sqrt (bs n k x) * |(k : ℝ) / n - x|) =
        ∑ k ∈ rg (n + 1), |(k : ℝ) / n - x| * bs n k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (bernsteinBasis_nonneg hx), mul_comm]
    have hrhs1 : ∑ k ∈ rg (n + 1), Real.sqrt (bs n k x) ^ 2 = 1 := by
      have heq : ∑ k ∈ rg (n + 1), Real.sqrt (bs n k x) ^ 2 =
          ∑ k ∈ rg (n + 1), bs n k x :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (bernsteinBasis_nonneg hx)
      rw [heq, sum_bernsteinBasis]
    have hrhs2 : ∑ k ∈ rg (n + 1),
        (Real.sqrt (bs n k x) * |(k : ℝ) / n - x|) ^ 2 =
        ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (bernsteinBasis_nonneg hx), sq_abs, mul_comm]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact le_trans hcs (central_moment_2_le hn hx)
  have hcs : ∑ k ∈ rg (n + 1), |(k : ℝ) / n - x| * bs n k x ≤
      1 / (2 * Real.sqrt n) := by
    have hsqrt := Real.sqrt_le_sqrt hcs_sq
    have hnn : 0 ≤ ∑ k ∈ rg (n + 1), |(k : ℝ) / n - x| * bs n k x :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (bernsteinBasis_nonneg hx)
    rw [Real.sqrt_sq hnn] at hsqrt
    have hrhs : Real.sqrt (1 / (4 * (n : ℝ))) = 1 / (2 * Real.sqrt n) := by
      have h1 : 0 ≤ Real.sqrt (1 / (4 * (n : ℝ))) := Real.sqrt_nonneg _
      have h2 : 0 ≤ 1 / (2 * Real.sqrt n) := by positivity
      have hsq : Real.sqrt (1 / (4 * (n : ℝ))) ^ 2 = (1 / (2 * Real.sqrt n)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), div_pow, one_pow, mul_pow,
          Real.sq_sqrt hn_pos.le]
        ring
      nlinarith
    linarith
  rw [hdiff]
  calc |∑ k ∈ rg (n + 1), (f ((k : ℝ) / n) - f x) * bs n k x|
      ≤ ∑ k ∈ rg (n + 1), |(f ((k : ℝ) / n) - f x) * bs n k x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ rg (n + 1), |f ((k : ℝ) / n) - f x| * bs n k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg hx)]
    _ ≤ ∑ k ∈ rg (n + 1), (L * |(k : ℝ) / n - x|) * bs n k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hlip x hx _ (grid_mem_Icc hn hk))
            (bernsteinBasis_nonneg hx)
    _ = L * ∑ k ∈ rg (n + 1), |(k : ℝ) / n - x| * bs n k x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ L * (1 / (2 * Real.sqrt n)) := mul_le_mul_of_nonneg_left hcs hL
    _ = L / (2 * Real.sqrt n) := by ring

theorem c11_bound (f f' : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ)
    (hL : 0 ≤ L)
    (hd : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t)
    (hlip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f' v - f' u| ≤ L * |v - u|)
    (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) :
    |bernsteinOp n f x - f x| ≤ L / (8 * (n : ℝ)) := by
  have hdiff : bernsteinOp n f x - f x =
      ∑ k ∈ rg (n + 1),
        (f ((k : ℝ) / n) - f x - f' x * ((k : ℝ) / n - x)) * bs n k x := by
    unfold bernsteinOp bernsteinPoly
    have hlin : ∑ k ∈ rg (n + 1),
        (f' x * ((k : ℝ) / n - x)) * bs n k x = 0 := by
      have heq : ∑ k ∈ rg (n + 1),
          (f' x * ((k : ℝ) / n - x)) * bs n k x =
          f' x * ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) * bs n k x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq, central_moment_1 hn, mul_zero]
    calc (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) - f x
        = (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k x) -
            f x * ∑ k ∈ rg (n + 1), bs n k x -
            ∑ k ∈ rg (n + 1), (f' x * ((k : ℝ) / n - x)) * bs n k x := by
            rw [sum_bernsteinBasis, mul_one, hlin, sub_zero]
      _ = ∑ k ∈ rg (n + 1),
            (f ((k : ℝ) / n) - f x - f' x * ((k : ℝ) / n - x)) * bs n k x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  calc |∑ k ∈ rg (n + 1),
          (f ((k : ℝ) / n) - f x - f' x * ((k : ℝ) / n - x)) * bs n k x|
      ≤ ∑ k ∈ rg (n + 1),
          |(f ((k : ℝ) / n) - f x - f' x * ((k : ℝ) / n - x)) * bs n k x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ rg (n + 1),
          |f ((k : ℝ) / n) - f x - f' x * ((k : ℝ) / n - x)| * bs n k x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg hx)]
    _ ≤ ∑ k ∈ rg (n + 1),
          (L / 2 * ((k : ℝ) / n - x) ^ 2) * bs n k x := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (taylor1_rem hL hd hlip hx (grid_mem_Icc hn hk))
            (bernsteinBasis_nonneg hx)
    _ = L / 2 * ∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ L / 2 * (1 / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (central_moment_2_le hn hx) (by positivity)
    _ = L / (8 * (n : ℝ)) := by ring

end TaylorAndSmoothness

section BooleanSumAndQuadratic

theorem booleanSum2_bernsteinPoly (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    booleanSum2 n f x =
      bernsteinPoly n (fun k => 2 * f ((k : ℝ) / n) - bernsteinOp n f ((k : ℝ) / n)) x := by
  unfold booleanSum2 bernsteinOp bernsteinPoly
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem booleanSum2_c31_bound (f f' f'' f''' : ℝ → ℝ) (M₂ M₃ L₃ : ℝ) (n : ℕ) (x : ℝ)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hL₃ : 0 ≤ L₃)
    (hd1 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t)
    (hd2 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (ic (0 : ℝ) 1) t)
    (hd3 : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f'' (f''' t) (ic (0 : ℝ) 1) t)
    (hbd2 : ∀ t ∈ ic (0 : ℝ) 1, |f'' t| ≤ M₂)
    (hbd3 : ∀ t ∈ ic (0 : ℝ) 1, |f''' t| ≤ M₃)
    (hlip3 : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f''' v - f''' u| ≤ L₃ * |v - u|)
    (hn : 1 ≤ n) (hx : x ∈ ic (0 : ℝ) 1) :
    |booleanSum2 n f x - f x| ≤
      M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let g : ℝ → ℝ := fun t => (t * (1 - t) / 2) * f'' t
  let g' : ℝ → ℝ := fun t => ((1 - 2 * t) / 2) * f'' t + (t * (1 - t) / 2) * f''' t
  have hg_deriv : ∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt g (g' t) (ic (0 : ℝ) 1) t := by
    intro t ht
    have hq : HasDerivWithinAt (fun s : ℝ => s * (1 - s) / 2) ((1 - 2 * t) / 2)
        (ic (0 : ℝ) 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * (0 - 1)) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have h2 := h1.div_const 2
      have heq : (1 * (1 - t) + t * (0 - 1)) / 2 = (1 - 2 * t) / 2 := by ring
      rw [heq] at h2
      exact h2.hasDerivWithinAt
    have hprod := hq.mul (hd3 t ht)
    exact hprod
  have hf''_lip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1,
      |f'' v - f'' u| ≤ M₃ * |v - u| :=
    fun _ hu _ hv => mvt_lip_on_Icc hM₃ hd3 hbd3 hu hv
  have hg'_lip : ∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1,
      |g' v - g' u| ≤ (M₂ + M₃ + L₃ / 8) * |v - u| := by
    intro u hu v hv
    have hdecomp : g' v - g' u =
        (-(v - u) * f'' v + ((1 - 2 * u) / 2) * (f'' v - f'' u)) +
        (((1 - u - v) / 2) * (v - u) * f''' v + (u * (1 - u) / 2) * (f''' v - f''' u)) := by
      dsimp [g']; ring
    rw [hdecomp]
    have h1 : |-(v - u) * f'' v| ≤ M₂ * |v - u| := by
      rw [abs_mul, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd2 v hv) (abs_nonneg _)
    have h2 : |((1 - 2 * u) / 2) * (f'' v - f'' u)| ≤ (M₃ / 2) * |v - u| := by
      rw [abs_mul]
      have hcoef : |(1 - 2 * u) / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have habs : |1 - 2 * u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        linarith
      calc |(1 - 2 * u) / 2| * |f'' v - f'' u|
          ≤ (1 / 2) * (M₃ * |v - u|) := mul_le_mul hcoef (hf''_lip u hu v hv) (abs_nonneg _) (by norm_num)
        _ = (M₃ / 2) * |v - u| := by ring
    have h3 : |((1 - u - v) / 2) * (v - u) * f''' v| ≤ (M₃ / 2) * |v - u| := by
      rw [abs_mul, abs_mul]
      have hcoef : |(1 - u - v) / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have habs : |1 - u - v| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        linarith
      calc |(1 - u - v) / 2| * |v - u| * |f''' v|
          ≤ (1 / 2 * |v - u|) * M₃ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
                (hbd3 v hv) (abs_nonneg _) (by positivity)
        _ = (M₃ / 2) * |v - u| := by ring
    have h4 : |(u * (1 - u) / 2) * (f''' v - f''' u)| ≤ (L₃ / 8) * |v - u| := by
      rw [abs_mul]
      have hcoef : |u * (1 - u) / 2| ≤ 1 / 8 := by
        have hnn : 0 ≤ u * (1 - u) / 2 := div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (by norm_num)
        rw [abs_of_nonneg hnn]
        nlinarith [sq_nonneg (u - 1 / 2)]
      calc |u * (1 - u) / 2| * |f''' v - f''' u|
          ≤ (1 / 8) * (L₃ * |v - u|) :=
              mul_le_mul hcoef (hlip3 u hu v hv) (abs_nonneg _) (by norm_num)
        _ = (L₃ / 8) * |v - u| := by ring
    have htri1 := abs_add_le
      (-(v - u) * f'' v + ((1 - 2 * u) / 2) * (f'' v - f'' u))
      (((1 - u - v) / 2) * (v - u) * f''' v + (u * (1 - u) / 2) * (f''' v - f''' u))
    have htri2 := abs_add_le (-(v - u) * f'' v) (((1 - 2 * u) / 2) * (f'' v - f'' u))
    have htri3 := abs_add_le (((1 - u - v) / 2) * (v - u) * f''' v)
      ((u * (1 - u) / 2) * (f''' v - f''' u))
    linarith
  have hg_err : |bernsteinOp n g x - g x| ≤ (M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ)) :=
    c11_bound g g' (M₂ + M₃ + L₃ / 8) n x (by positivity) hg_deriv hg'_lip hn hx
  let R : ℝ → ℝ := fun t => bernsteinOp n f t - f t - g t / (n : ℝ)
  have hR_bd : ∀ t ∈ ic (0 : ℝ) 1,
      |R t| ≤ M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2) := by
    intro t ht
    have hR_eq : R t =
        (f''' t / 6) *
          (∑ k ∈ rg (n + 1), ((k : ℝ) / n - t) ^ 3 * bs n k t) +
        ∑ k ∈ rg (n + 1),
          (f ((k : ℝ) / n) - (f t + f' t * ((k : ℝ) / n - t) +
            f'' t / 2 * ((k : ℝ) / n - t) ^ 2 + f''' t / 6 * ((k : ℝ) / n - t) ^ 3)) *
          bs n k t := by
      dsimp [R, g]
      unfold bernsteinOp bernsteinPoly
      have h0 : f t = ∑ k ∈ rg (n + 1), f t * bs n k t := by
        rw [← Finset.mul_sum, sum_bernsteinBasis, mul_one]
      have h1 : (0 : ℝ) = ∑ k ∈ rg (n + 1),
          (f' t * ((k : ℝ) / n - t)) * bs n k t := by
        have : ∑ k ∈ rg (n + 1), (f' t * ((k : ℝ) / n - t)) * bs n k t =
            f' t * ∑ k ∈ rg (n + 1), ((k : ℝ) / n - t) * bs n k t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, central_moment_1 hn, mul_zero]
      have h2 : t * (1 - t) / 2 * f'' t / (n : ℝ) =
          ∑ k ∈ rg (n + 1),
            (f'' t / 2 * ((k : ℝ) / n - t) ^ 2) * bs n k t := by
        have : ∑ k ∈ rg (n + 1),
            (f'' t / 2 * ((k : ℝ) / n - t) ^ 2) * bs n k t =
            f'' t / 2 * ∑ k ∈ rg (n + 1),
              ((k : ℝ) / n - t) ^ 2 * bs n k t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, central_moment_2 hn]
        ring
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_lhs => rw [h0, h2]
      have hcomb : (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k t) -
          (∑ k ∈ rg (n + 1), f t * bs n k t) -
          (∑ k ∈ rg (n + 1),
            (f'' t / 2 * ((k : ℝ) / n - t) ^ 2) * bs n k t) =
          (∑ k ∈ rg (n + 1), f ((k : ℝ) / n) * bs n k t) -
          (∑ k ∈ rg (n + 1), f t * bs n k t) -
          (∑ k ∈ rg (n + 1), (f' t * ((k : ℝ) / n - t)) * bs n k t) -
          (∑ k ∈ rg (n + 1),
            (f'' t / 2 * ((k : ℝ) / n - t) ^ 2) * bs n k t) := by
        rw [← h1]; ring
      rw [hcomb, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hR_eq]
    have hterm1 : |(f''' t / 6) *
        ∑ k ∈ rg (n + 1), ((k : ℝ) / n - t) ^ 3 * bs n k t| ≤
        M₃ / (48 * (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc |f''' t| / 6 *
            |∑ k ∈ rg (n + 1), ((k : ℝ) / n - t) ^ 3 * bs n k t|
          ≤ (M₃ / 6) * (1 / (8 * (n : ℝ) ^ 2)) :=
              mul_le_mul (div_le_div_of_nonneg_right (hbd3 t ht) (by norm_num))
                (central_moment_3_abs_le hn ht) (abs_nonneg _) (by positivity)
        _ = M₃ / (48 * (n : ℝ) ^ 2) := by ring
    have hterm2 : |∑ k ∈ rg (n + 1),
        (f ((k : ℝ) / n) - (f t + f' t * ((k : ℝ) / n - t) +
          f'' t / 2 * ((k : ℝ) / n - t) ^ 2 + f''' t / 6 * ((k : ℝ) / n - t) ^ 3)) *
        bs n k t| ≤ L₃ / (128 * (n : ℝ) ^ 2) := by
      calc |∑ k ∈ rg (n + 1),
            (f ((k : ℝ) / n) - (f t + f' t * ((k : ℝ) / n - t) +
              f'' t / 2 * ((k : ℝ) / n - t) ^ 2 + f''' t / 6 * ((k : ℝ) / n - t) ^ 3)) *
            bs n k t|
          ≤ ∑ k ∈ rg (n + 1),
              |(f ((k : ℝ) / n) - (f t + f' t * ((k : ℝ) / n - t) +
                f'' t / 2 * ((k : ℝ) / n - t) ^ 2 + f''' t / 6 * ((k : ℝ) / n - t) ^ 3)) *
              bs n k t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ rg (n + 1),
              |f ((k : ℝ) / n) - (f t + f' t * ((k : ℝ) / n - t) +
                f'' t / 2 * ((k : ℝ) / n - t) ^ 2 + f''' t / 6 * ((k : ℝ) / n - t) ^ 3)| *
              bs n k t := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg ht)]
        _ ≤ ∑ k ∈ rg (n + 1),
              (L₃ / 24 * ((k : ℝ) / n - t) ^ 4) * bs n k t := by
              refine Finset.sum_le_sum fun k hk => ?_
              exact mul_le_mul_of_nonneg_right
                (taylor3_rem hL₃ hd1 hd2 hd3 hlip3 ht (grid_mem_Icc hn hk))
                (bernsteinBasis_nonneg ht)
        _ = L₃ / 24 * ∑ k ∈ rg (n + 1),
              ((k : ℝ) / n - t) ^ 4 * bs n k t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ L₃ / 24 * (3 / (16 * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (central_moment_4_le hn ht) (by positivity)
        _ = L₃ / (128 * (n : ℝ) ^ 2) := by ring
    exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
  have hdecomp : booleanSum2 n f x - f x =
      (g x - bernsteinOp n g x) / (n : ℝ) + (R x - bernsteinOp n R x) := by
    have hB : bernsteinOp n (fun t => bernsteinOp n f t - f t) x =
        bernsteinOp n (fun t => (1 / (n : ℝ)) * g t + R t) x := by
      congr 1; ext t; dsimp [R]; ring
    rw [bernsteinOp_sub, bernsteinOp_add, bernsteinOp_smul] at hB
    have hRx : R x = bernsteinOp n f x - f x - g x / (n : ℝ) := rfl
    have hdiv : 1 / (n : ℝ) * bernsteinOp n g x = bernsteinOp n g x / (n : ℝ) := by ring
    have hsub : (g x - bernsteinOp n g x) / (n : ℝ) =
        g x / (n : ℝ) - bernsteinOp n g x / (n : ℝ) := by ring
    unfold booleanSum2
    linarith
  rw [hdecomp]
  have hpart1 : |(g x - bernsteinOp n g x) / (n : ℝ)| ≤
      (M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos hn_pos, abs_sub_comm]
    calc |bernsteinOp n g x - g x| / (n : ℝ)
        ≤ ((M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hg_err hn_pos.le
      _ = (M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ) ^ 2) := by ring
  have hMR_nn : 0 ≤ M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2) := by positivity
  have hBR : |bernsteinOp n R x| ≤ M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2) :=
    bernsteinOp_contraction hn hx hMR_nn hR_bd
  have hpart2 : |R x - bernsteinOp n R x| ≤
      2 * (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) := by
    calc |R x - bernsteinOp n R x| ≤ |R x| + |bernsteinOp n R x| := abs_sub _ _
      _ ≤ (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) +
          (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) :=
            add_le_add (hR_bd x hx) hBR
      _ = 2 * (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) := by ring
  have hsum_eq : (M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ) ^ 2) +
      2 * (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) =
      M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2) := by ring
  calc |(g x - bernsteinOp n g x) / (n : ℝ) + (R x - bernsteinOp n R x)|
      ≤ |(g x - bernsteinOp n g x) / (n : ℝ)| + |R x - bernsteinOp n R x| := abs_add_le _ _
    _ ≤ (M₂ + M₃ + L₃ / 8) / (8 * (n : ℝ) ^ 2) +
        2 * (M₃ / (48 * (n : ℝ) ^ 2) + L₃ / (128 * (n : ℝ) ^ 2)) := add_le_add hpart1 hpart2
    _ = M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2) := hsum_eq

theorem quadratic_comparison (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    bernsteinOp n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ∧
    booleanSum2 n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ^ 2 ∧
    |bernsteinOp n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ)) ∧
    |booleanSum2 n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hB1 : ∀ y : ℝ, bernsteinOp n (fun t => t) y = y := by
    intro y
    unfold bernsteinOp bernsteinPoly
    have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n) * bs n k y =
        (1 / (n : ℝ)) * ∑ k ∈ rg (n + 1), (k : ℝ) * bs n k y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, falling_moment_1]
    field_simp [hn0]
  have hB2 : ∀ y : ℝ, bernsteinOp n (fun t => t ^ 2) y = y ^ 2 + y * (1 - y) / (n : ℝ) := by
    intro y
    unfold bernsteinOp bernsteinPoly
    have heq : ∑ k ∈ rg (n + 1), ((k : ℝ) / n) ^ 2 * bs n k y =
        (1 / (n : ℝ) ^ 2) * ∑ k ∈ rg (n + 1), (k : ℝ) ^ 2 * bs n k y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, raw_moment_2]
    field_simp [hn0]
    ring
  have hU2 : ∀ y : ℝ, booleanSum2 n (fun t => t ^ 2) y - y ^ 2 = y * (1 - y) / (n : ℝ) ^ 2 := by
    intro y
    unfold booleanSum2
    have hfun : bernsteinOp n (fun t => t ^ 2) =
        fun t => (1 - 1 / (n : ℝ)) * t ^ 2 + (1 / (n : ℝ)) * t := by
      ext t; rw [hB2 t]; ring
    have hBB : bernsteinOp n (bernsteinOp n (fun t => t ^ 2)) y =
        (1 - 1 / (n : ℝ)) * (y ^ 2 + y * (1 - y) / (n : ℝ)) + (1 / (n : ℝ)) * y := by
      rw [hfun, bernsteinOp_add, bernsteinOp_smul, bernsteinOp_smul, hB2 y, hB1 y]
    rw [hBB, hB2 y]
    field_simp [hn0]
    ring
  refine ⟨by linarith [hB2 x], hU2 x, ?_, ?_⟩
  · have h := hB2 (1 / 2)
    have hsub : bernsteinOp n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2 = 1 / (4 * (n : ℝ)) := by
      rw [h]; ring
    rw [hsub, abs_of_pos (by positivity)]
  · have h := hU2 (1 / 2)
    have hsub : booleanSum2 n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2 =
        1 / (4 * (n : ℝ) ^ 2) := by
      rw [h]; ring
    rw [hsub, abs_of_pos (by positivity)]

end BooleanSumAndQuadratic

theorem main :
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → x ∈ ic (0 : ℝ) 1 →
      bernsteinOp n (fun _ => 1) x = 1 ∧
      (∀ k : ℕ, 0 ≤ bs n k x) ∧
      (∀ (h : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ y ∈ ic (0 : ℝ) 1, |h y| ≤ M) →
        |bernsteinOp n h x| ≤ M) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) * bs n k x = 0) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x =
        x * (1 - x) / n) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 2 * bs n k x ≤
        1 / (4 * (n : ℝ))) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x =
        x * (1 - x) * (1 - 2 * x) / (n : ℝ) ^ 2) ∧
      (|∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 3 * bs n k x| ≤
        1 / (8 * (n : ℝ) ^ 2)) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x =
        3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
          x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3) ∧
      (∑ k ∈ rg (n + 1), ((k : ℝ) / n - x) ^ 4 * bs n k x ≤
        3 / (16 * (n : ℝ) ^ 2))) ∧
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ContinuousOn f (ic (0 : ℝ) 1) → 1 ≤ n → x ∈ ic (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ (5 / 4 : ℝ) * modCont f (1 / Real.sqrt n)) ∧
    (∀ (f : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L → (∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f v - f u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ ic (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (2 * Real.sqrt n)) ∧
    (∀ (f f' : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L →
      (∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t) →
      (∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f' v - f' u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ ic (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (8 * (n : ℝ))) ∧
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      booleanSum2 n f x =
        bernsteinPoly n (fun k => 2 * f ((k : ℝ) / n) - bernsteinOp n f ((k : ℝ) / n)) x) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ) (M₂ M₃ L₃ : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ M₂ → 0 ≤ M₃ → 0 ≤ L₃ →
      (∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f (f' t) (ic (0 : ℝ) 1) t) →
      (∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (ic (0 : ℝ) 1) t) →
      (∀ t ∈ ic (0 : ℝ) 1, HasDerivWithinAt f'' (f''' t) (ic (0 : ℝ) 1) t) →
      (∀ t ∈ ic (0 : ℝ) 1, |f'' t| ≤ M₂) →
      (∀ t ∈ ic (0 : ℝ) 1, |f''' t| ≤ M₃) →
      (∀ u ∈ ic (0 : ℝ) 1, ∀ v ∈ ic (0 : ℝ) 1, |f''' v - f''' u| ≤ L₃ * |v - u|) →
      1 ≤ n → x ∈ ic (0 : ℝ) 1 →
      |booleanSum2 n f x - f x| ≤
        M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2)) ∧
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n →
      bernsteinOp n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ∧
      booleanSum2 n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ^ 2 ∧
      |bernsteinOp n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ)) ∧
      |booleanSum2 n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ) ^ 2)) :=
  ⟨part1_moments,
   popoviciu_bound,
   lipschitz_bound,
   c11_bound,
   booleanSum2_bernsteinPoly,
   booleanSum2_c31_bound,
   quadratic_comparison⟩

end MO442057Proof

theorem OMA.solution : type_of% @OMA.S_mo_442057.main := @MO442057Proof.main
