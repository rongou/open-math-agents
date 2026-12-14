import OMAStatements.S_mo_491762
import Mathlib.Algebra.Group.ForwardDiff

/-!
At a fixed degree the coefficient of the Turán difference has a finite Newton
expansion. Two forward differences are gained by writing the determinant in
terms of the first and second differences of the input polynomials.
-/

namespace OMA.R_mo_491762_R1

open Finset Polynomial OMA.S_mo_491762
open scoped fwdDiff

lemma difference_zero (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (0 : ℕ → ℤ) = 0 := by
  ext n
  simp [fwdDiff_iter_eq_sum_shift]

lemma difference_weaken (f : ℕ → ℤ) {d k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hd : d ≤ k) : (fwdDiff 1)^[k] f = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm, Function.iterate_add_apply, h, difference_zero]

lemma difference_product (k : ℕ) (f g : ℕ → ℤ) (p q : ℕ)
    (hf : (fwdDiff 1)^[p] f = 0) (hg : (fwdDiff 1)^[q] g = 0)
    (hk : p + q ≤ k + 1) : (fwdDiff 1)^[k] (f * g) = 0 := by
  induction k generalizing f g p q with
  | zero =>
    rcases (show p = 0 ∨ q = 0 by omega) with rfl | rfl
    · simp [show f = 0 from hf]
    · simp [show g = 0 from hg]
  | succ k ih =>
    cases p with
    | zero => simpa [show f = 0 from hf] using difference_zero (k+1)
    | succ p =>
      cases q with
      | zero => simpa [show g = 0 from hg] using difference_zero (k+1)
      | succ q =>
        have hshift : (fwdDiff 1)^[q+1] (fun x => g (x+1)) = 0 := by
          ext x
          rw [fwdDiff_iter_comp_add, hg]
          rfl
        have hprod : fwdDiff 1 (f*g) =
            fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
          ext x
          simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
          ring
        rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add,
          ih _ _ p (q+1) (by simpa only [Function.iterate_succ_apply] using hf) hshift (by omega),
          ih _ _ (p+1) q hf (by simpa only [Function.iterate_succ_apply] using hg) (by omega),
          add_zero]

lemma difference_choose (i : ℕ) :
    (fwdDiff 1)^[i+1] (fun n : ℕ => (n.choose i : ℤ)) = 0 := by
  have h := fwdDiff_iter_choose 0 i
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [Function.iterate_succ_apply', h, fwdDiff_const]
  rfl

lemma difference_choose_squared (i : ℕ) :
    (fwdDiff 1)^[2*i+1] (fun n : ℕ => (n.choose i : ℤ)^2) = 0 := by
  simpa only [pow_two, Pi.mul_def] using difference_product (2*i+1)
    (fun n : ℕ => (n.choose i : ℤ)) (fun n : ℕ => (n.choose i : ℤ))
    (i+1) (i+1) (difference_choose i) (difference_choose i) (by omega)

lemma row_coefficient (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  classical
  let weight (i j : ℕ) : ℤ :=
    (n.choose i : ℤ)^2 * (n.choose j : ℤ)^2 * ((i+j).choose i : ℤ)
  have gather (i : ℕ) :
      (∑ j ∈ range (n+1), if m = i+j then weight i j else 0) =
      if i ≤ m then weight i (m-i) else 0 := by
    by_cases hi : i ≤ m
    · rw [if_pos hi]
      by_cases hj : m-i ≤ n
      · rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega)]
        · intro j _ hne
          rw [if_neg (by omega)]
      · rw [sum_eq_zero]
        · simp [weight, Nat.choose_eq_zero_of_lt (show n < m-i by omega)]
        · intro j hj'
          have := mem_range.mp hj'
          rw [if_neg (by omega)]
    · rw [if_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  unfold a
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Nat.cast_mul, Nat.cast_pow]
  change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if m = i+j then weight i j else 0) = _
  simp_rw [gather]
  let F (i : ℕ) : ℤ := if i ≤ m then weight i (m-i) else 0
  have support : ∑ i ∈ range (n+1), F i = ∑ i ∈ range (m+1), F i := by
    rcases le_total n m with h | h
    · apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : n < i := by omega
      simp [F, weight, Nat.choose_eq_zero_of_lt this]
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : ¬i ≤ m := by omega
      simp [F, this]
  change ∑ i ∈ range (n+1), F i = _
  rw [support]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [F, weight, h, Nat.add_sub_of_le h]

lemma difference_row (m : ℕ) :
    (fwdDiff 1)^[2*m+1] (fun n => (a n).coeff m) = 0 := by
  classical
  have rows : (fun n => (a n).coeff m) =
      ∑ i ∈ range (m+1), (m.choose i : ℤ) •
        ((fun n : ℕ => (n.choose i : ℤ)^2) * (fun n : ℕ => (n.choose (m-i) : ℤ)^2)) := by
    funext n
    rw [row_coefficient]
    simp [Finset.sum_apply, mul_comm]
  rw [rows, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [fwdDiff_iter_const_smul, difference_product (2*m+1) _ _ (2*i+1) (2*(m-i)+1)
    (difference_choose_squared i) (difference_choose_squared (m-i)) (by omega), smul_zero]

lemma difference_sub (k : ℕ) (f g : ℕ → ℤ) :
    (fwdDiff 1)^[k] (f-g) = (fwdDiff 1)^[k] f - (fwdDiff 1)^[k] g := by
  funext n
  simp [fwdDiff_iter_eq_sum_shift, mul_sub, sum_sub_distrib]

lemma difference_after (f : ℕ → ℤ) {d t k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hk : d ≤ k+t) :
    (fwdDiff 1)^[k] ((fwdDiff 1)^[t] f) = 0 := by
  rw [← Function.iterate_add_apply]
  exact difference_weaken f h hk

lemma difference_gap (m : ℕ) :
    (fwdDiff 1)^[2*m-2+1] (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) = 0 := by
  let row (i : ℕ) (n : ℕ) : ℤ := (a n).coeff i
  have shape : (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) =
      ∑ ij ∈ antidiagonal m,
        (row ij.1 * (fwdDiff 1)^[2] (row ij.2) -
          fwdDiff 1 (row ij.1) * fwdDiff 1 (row ij.2)) := by
    funext n
    have det : a n * a (n+2) - a (n+1)^2 =
        a n * ((a (n+2) - a (n+1)) - (a (n+1) - a n)) -
          (a (n+1) - a n) * (a (n+1) - a n) := by ring
    rw [det, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib, Finset.sum_apply]
    apply sum_congr rfl
    intro ij _
    simp [row, fwdDiff, coeff_sub, Function.iterate_succ_apply]
  rw [shape, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hsum : i+j=m := mem_antidiagonal.mp hij
  rw [difference_sub]
  have hsecond (s : ℕ) :
      (fwdDiff 1)^[2*s-1] ((fwdDiff 1)^[2] (row s)) = 0 :=
    difference_after _ (difference_row s) (by omega)
  have hfirst (s : ℕ) :
      (fwdDiff 1)^[2*s] (fwdDiff 1 (row s)) = 0 := by
    simpa only [Function.iterate_one] using
      (difference_after (row s) (d := 2*s+1) (k := 2*s) (t := 1) (difference_row s) (by omega))
  have hleft : (fwdDiff 1)^[2*m-2+1] (row i * (fwdDiff 1)^[2] (row j)) = 0 := by
    by_cases hj : j = 0
    · subst j
      have h : (fwdDiff 1)^[2] (row 0) = 0 := hsecond 0
      rw [h, mul_zero, difference_zero]
    · exact difference_product _ _ _ (2*i+1) (2*j-1) (difference_row i) (hsecond j) (by omega)
  have hright := difference_product (2*m-2+1) _ _ (2*i) (2*j)
    (hfirst i) (hfirst j) (by omega)
  exact sub_eq_zero.mpr (hleft.trans hright.symm)

lemma newton_evaluation (f : ℕ → ℤ) (d n : ℕ)
    (h : (fwdDiff 1)^[d+1] f = 0) :
    f n = ∑ r ∈ range (d+1), (n.choose r : ℤ) * (fwdDiff 1)^[r] f 0 := by
  have hn := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [zero_add, nsmul_eq_mul, Nat.cast_id, mul_one] at hn
  rw [hn]
  rcases le_total n d with hnd | hdn
  · apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [Nat.choose_eq_zero_of_lt (show n < r by omega)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    rw [difference_weaken _ h hr]
    simp

lemma choose_increasing_up_to (n d r : ℕ) (hr : r ≤ d) (hd : 2*d ≤ n) :
    n.choose r ≤ n.choose d := by
  induction d with
  | zero => simp [show r = 0 by omega]
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hr with rfl | h
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma top_choose_dominates (d n b : ℕ) (hn : (d+1)*(b+2) ≤ n) :
    n.choose d * b ≤ n.choose (d+1) := by
  refine Nat.le_of_mul_le_mul_right (c := d+1) ?_ (by omega)
  rw [Nat.choose_succ_right_eq, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h : b*(d+1)+d ≤ n := by nlinarith only [hn]
  omega

lemma newton_tail (c : ℕ → ℤ) (n d : ℕ) (htop : 0 < c d)
    (hn : (d+1)*((∑ k ∈ range (d+1), (-c k).toNat)+2) ≤ n) :
    0 ≤ ∑ k ∈ range (d+1), (n.choose k : ℤ) * c k := by
  cases d with
  | zero => simpa using htop.le
  | succ d =>
    let b := ∑ k ∈ range (d+1), (-c k).toNat
    have hb : (d+1)*(b+2) ≤ n := by
      apply le_trans _ hn
      apply Nat.mul_le_mul (by omega)
      simp [b, sum_range_succ]
    rw [sum_range_succ]
    have htop : (1 : ℤ) ≤ c (d+1) := htop
    have hd : 2*d ≤ n := by nlinarith only [hb]
    have hcost : -((n.choose d : ℤ) * (b : ℤ)) ≤
        ∑ k ∈ range (d+1), (n.choose k : ℤ)*c k := by
      have h := sum_le_sum (s := range (d+1)) (f := fun k => -((n.choose d : ℤ)*((-c k).toNat : ℤ)))
        (g := fun k => (n.choose k : ℤ)*c k) (fun k hk => by
          have hkd : (n.choose k : ℤ) ≤ n.choose d := by
            exact_mod_cast choose_increasing_up_to n d k (Nat.lt_succ_iff.mp (mem_range.mp hk)) hd
          have h₁ : -((-c k).toNat : ℤ) ≤ c k := by omega
          have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (n.choose k))
          have h₃ := mul_le_mul_of_nonneg_right hkd (Int.natCast_nonneg (-c k).toNat)
          linarith)
      simpa only [b, Nat.cast_sum, sum_neg_distrib, ← mul_sum] using h
    have hdom : (n.choose d : ℤ)*(b : ℤ) ≤ n.choose (d+1) := by
      exact_mod_cast top_choose_dominates d n b hb
    have hlast := mul_le_mul_of_nonneg_left htop (Int.natCast_nonneg (n.choose (d+1)))
    linarith

/-- This coefficient formula uses only binomial coefficients and integer arithmetic. -/
lemma gap_samples (n m : ℕ) :
    let row (t j : ℕ) : ℤ := ∑ i ∈ range (j+1),
      (t.choose i : ℤ)^2 * (t.choose (j-i) : ℤ)^2 * (j.choose i : ℤ)
    (a n * a (n+2) - a (n+1)^2).coeff m =
      ∑ j ∈ range (m+1), (row n j * row (n+2) (m-j) - row (n+1) j * row (n+1) (m-j)) := by
  dsimp only
  rw [pow_two, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [row_coefficient]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma small_differences (m r : ℕ) (hm : m ≤ 10) (hr : r ≤ 2*m-2) :
    0 ≤ (fwdDiff 1)^[r] (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id, zero_add, zsmul_eq_mul]
  simp_rw [gap_samples]
  let row (n j : ℕ) : ℤ := ∑ i ∈ range (j+1),
    (n.choose i : ℤ)^2 * (n.choose (j-i) : ℤ)^2 * (j.choose i : ℤ)
  let gap (m n : ℕ) : ℤ := ∑ j ∈ range (m+1),
    (row n j * row (n+2) (m-j) - row (n+1) j * row (n+1) (m-j))
  have table : ∀ i : Fin 11, ∀ s : Fin (2*i.val-2+1),
      0 ≤ ∑ k ∈ range (s.val+1), ((-1 : ℤ)^(s.val-k) * s.val.choose k) * gap i.val k := by
    dsimp only [gap, row]
    simp only [Nat.choose_eq_fast_choose]
    decide
  exact table ⟨m, by omega⟩ ⟨r, by dsimp; omega⟩

lemma gap_nonneg_of_differences (m n : ℕ)
    (h : ∀ r ≤ 2*m-2,
      0 ≤ (fwdDiff 1)^[r] (fun t => (a t * a (t+2) - a (t+1)^2).coeff m) 0) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  let g (t : ℕ) := (a t * a (t+2) - a (t+1)^2).coeff m
  change 0 ≤ g n
  rw [newton_evaluation g (2*m-2) n (difference_gap m)]
  apply sum_nonneg
  intro r hr
  exact mul_nonneg (Int.natCast_nonneg _) (h r (Nat.lt_succ_iff.mp (mem_range.mp hr)))

/-- The conjectured inequality holds in the first eleven degrees for every row. -/
lemma small_degrees (n m : ℕ) (hm : m ≤ 10) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  exact gap_nonneg_of_differences m n (fun r => small_differences m r hm)

/-- Positivity of the highest Newton coefficient in each remaining degree. -/
def H1 : Prop := ∀ m : ℕ, 10 < m →
  let g (n : ℕ) := (a n * a (n+2) - a (n+1)^2).coeff m
  0 < (fwdDiff 1)^[2*m-2] g 0

/-- A bounded set of rows suffices in degrees with a negative Newton coefficient. -/
def H2 : Prop := ∀ m : ℕ, 10 < m →
  let g (n : ℕ) := (a n * a (n+2) - a (n+1)^2).coeff m
  let d := 2*m-2
  let c (r : ℕ) := (fwdDiff 1)^[r] g 0
  let b := ∑ r ∈ range (d+1), (-c r).toNat
  0 < b → ∀ n : ℕ, n < (d+1)*(b+2) → 0 ≤ g n

theorem main : H1 → H2 → type_of% @OMA.S_mo_491762.main := by
  intro htop hprefix n m
  let g (t : ℕ) := (a t * a (t+2) - a (t+1)^2).coeff m
  let d := 2*m-2
  let c (r : ℕ) := (fwdDiff 1)^[r] g 0
  let b := ∑ r ∈ range (d+1), (-c r).toNat
  change 0 ≤ g n
  by_cases hm : m ≤ 10
  · exact small_degrees n m hm
  by_cases hb : b = 0
  · apply gap_nonneg_of_differences
    intro r hr
    have hr' : r ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le hr)
    change 0 ≤ c r
    have hcost : (-c r).toNat ≤ b := single_le_sum (fun i _ => Nat.zero_le ((-c i).toNat)) hr'
    omega
  by_cases hn : n < (d+1)*(b+2)
  · exact hprefix m (Nat.lt_of_not_ge hm) (Nat.pos_of_ne_zero hb) n hn
  · rw [newton_evaluation g d n (difference_gap m)]
    exact newton_tail c n d (htop m (Nat.lt_of_not_ge hm)) (Nat.le_of_not_gt hn)

end OMA.R_mo_491762_R1
