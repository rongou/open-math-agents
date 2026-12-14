import OMAStatements.S_mo_393308
import Mathlib

namespace OMA.P393308
open OMA.S_mo_393308 Finset PowerSeries

theorem p1 : mobius * (1 - X) = X := by
  unfold mobius
  have h := (invOneSubPow ℚ 1).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  rw [mul_assoc, h, mul_one]

theorem invOneSubPow_pow (r : ℕ) : (invOneSubPow ℚ 1) ^ r = invOneSubPow ℚ r := by
  induction r with
  | zero => simp [invOneSubPow_zero]
  | succ r ih => rw [pow_succ, ih, invOneSubPow_add]

theorem p2 (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius ^ r) = if r ≤ j then ((j-1).choose (r-1) : ℚ) else 0 := by
  unfold mobius
  rw [mul_pow, ← Units.val_pow_eq_pow_val, invOneSubPow_pow, coeff_X_pow_mul',
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hr]
  split_ifs with h
  · rw [coeff_mk]
    have : r - 1 + (j - r) = j - 1 := by omega
    rw [this]
  · rfl

theorem hall_transform {n d : ℕ} (f : Profile n) (g : Profile (n+d)) :
    hall (transform d f) g = ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a) := by
  unfold hall transform density
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (shape p a)]
  · rw [if_pos rfl]; ring
  · intro q _ hq
    rw [if_neg (Ne.symm hq)]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_part {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

theorem part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

theorem prod_invOneSubPow {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    ∏ i ∈ s, (invOneSubPow ℚ (c i)).val = (invOneSubPow ℚ (∑ i ∈ s, c i)).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invOneSubPow_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, invOneSubPow_add, Units.val_mul]

theorem sum_weight {n d : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n+d-1).choose (n-1) : ℚ) := by
  have h1 : ∑ a : Alloc p d, weight p a = ∑ a ∈ allocations p d,
      ∏ i, ((part p i - 1 + a i).choose (part p i - 1) : ℚ) := by
    unfold weight
    exact Finset.sum_coe_sort (allocations p d)
      (fun a => ∏ i, ((part p i - 1 + a i).choose (part p i - 1) : ℚ))
  rw [h1]
  have h2 := coeff_prod (fun i : Idx p => (invOneSubPow ℚ (part p i)).val) d Finset.univ
  rw [prod_invOneSubPow, sum_part, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn,
    coeff_mk] at h2
  have h3 : n + d - 1 = n - 1 + d := by omega
  rw [h3, h2]
  refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => ?_
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (part_pos p i), coeff_mk]

theorem card_shape {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape]

noncomputable def S (θ : ℚ) (n : ℕ) : ℚ := ∑ p : Nat.Partition n, θ ^ p.parts.card / z n p.parts

theorem factor_ne_zero {r a : ℕ} (hr : r ≠ 0) : factor r a ≠ 0 := by
  unfold factor
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

theorem z_ne_zero (N : ℕ) (s : Multiset ℕ) : z N s ≠ 0 := by
  unfold z
  refine Finset.prod_ne_zero_iff.mpr fun r hr => factor_ne_zero ?_
  have := (Finset.mem_Icc.mp hr).1
  omega

theorem z_cons {N a : ℕ} (ha : a ∈ Finset.Icc 1 N) (s : Multiset ℕ) :
    z N (a ::ₘ s) = z N s * ((a:ℚ) * (s.count a + 1)) := by
  unfold z
  have key : ∀ r ∈ Finset.Icc 1 N, factor r ((a ::ₘ s).count r) =
      factor r (s.count r) * (if r = a then (a:ℚ) * (s.count a + 1) else 1) := by
    intro r _
    by_cases h : r = a
    · subst h
      rw [Multiset.count_cons_self, if_pos rfl]
      unfold factor
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
    · rw [Multiset.count_cons_of_ne h, if_neg h, mul_one]
  rw [Finset.prod_congr rfl key, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos ha]

theorem z_eq_of_le {M N : ℕ} (hMN : M ≤ N) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ M) :
    z N s = z M s := by
  unfold z
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc_right hMN)
  intro r hr hr'
  have : r ∉ s := by
    intro h; exact hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hs r h⟩)
  simp [factor, Multiset.count_eq_zero_of_notMem this]

theorem S_rec (θ : ℚ) (n : ℕ) :
    (n:ℚ) * S θ n = θ * ∑ a ∈ Finset.Icc 1 n, S θ (n - a) := by
  unfold S
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ p : Nat.Partition n, (n:ℚ) * (θ ^ p.parts.card / z n p.parts) =
      ∑ a ∈ Finset.Icc 1 n,
        ((p.parts.count a * a : ℕ) : ℚ) * (θ ^ p.parts.card / z n p.parts) := by
    intro p
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    congr 2
    exact (Finset.mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1.symm
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 := (Finset.mem_Icc.mp ha).1
  have ha2 := (Finset.mem_Icc.mp ha).2
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective
    (fun q => ((Nat.Partition.partitionWithPartEquiv ha1 ha2).symm q).1)
  · exact Subtype.val_injective.comp (Equiv.injective _)
  · intro p hp
    have : a ∉ p.parts := by
      intro h
      exact hp ⟨Nat.Partition.partitionWithPartEquiv ha1 ha2 ⟨p, h⟩, by simp⟩
    simp [Multiset.count_eq_zero_of_notMem this]
  · intro q
    simp only [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
    rw [Multiset.count_cons_self, Multiset.card_cons, z_cons ha,
      z_eq_of_le (Nat.sub_le n a) q.parts (fun x hx => Nat.Partition.le_of_mem_parts hx)]
    have hz := z_ne_zero (n - a) q.parts
    have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hc : ((Multiset.count a q.parts : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem S_zero (θ : ℚ) : S θ 0 = 1 := by
  unfold S
  rw [Fintype.sum_unique]
  simp [z]

theorem S_succ (θ : ℚ) (n : ℕ) : ((n:ℚ) + 1) * S θ (n+1) = ((n:ℚ) + θ) * S θ n := by
  have key : ∀ m : ℕ, (m:ℚ) * S θ m = θ * ∑ k ∈ Finset.range m, S θ k := by
    intro m
    rw [S_rec]
    congr 1
    refine Finset.sum_nbij' (fun a => m - a) (fun k => m - k) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have := Finset.mem_Icc.mp ha
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr (by omega)
    · intro a ha
      have := Finset.mem_Icc.mp ha
      show m - (m - a) = a
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      show m - (m - k) = k
      omega
    · intro a _
      rfl
  have h1 := key (n+1)
  have h2 := key n
  rw [Finset.sum_range_succ, mul_add, ← h2] at h1
  push_cast at h1
  linarith

theorem S_two (n : ℕ) : S 2 n = n + 1 := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    have h := S_succ 2 n
    rw [ih] at h
    have h0 : ((n:ℚ) + 1) ≠ 0 := by positivity
    push_cast
    apply mul_left_cancel₀ h0
    rw [h]; ring

theorem S_half (n : ℕ) : rowScale n * S (1/2) n = (Nat.doubleFactorial (2*n-1) : ℚ) := by
  induction n with
  | zero => simp [S_zero, rowScale]
  | succ n ih =>
    have h := S_succ (1/2) n
    have hd : (Nat.doubleFactorial (2*(n+1)-1) : ℚ) =
        (2*n+1) * Nat.doubleFactorial (2*n-1) := by
      have : 2 * (n+1) - 1 = 2 * n + 1 := by omega
      rw [this, Nat.doubleFactorial_add_one]
      push_cast
      ring
    rw [hd, ← ih]
    unfold rowScale
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    linear_combination (2 * 2^n * (n.factorial:ℚ)) * h

theorem row_mul_density {n : ℕ} (p : Nat.Partition n) :
    row n p * (2 ^ p.parts.card * z n p.parts) = rowScale n := by
  unfold row
  have := z_ne_zero n p.parts
  field_simp

theorem col_mul_density {n : ℕ} (p : Nat.Partition n) :
    col n p * (2 ^ p.parts.card * z n p.parts) =
      (-1:ℚ) ^ (n + p.parts.card) * n.factorial * 2 ^ p.parts.card := by
  unfold col
  have := z_ne_zero n p.parts
  field_simp

theorem sum_row (n : ℕ) : ∑ p : Nat.Partition n, row n p = rowScale n * S (1/2) n := by
  unfold S row
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := z_ne_zero n p.parts
  rw [one_div, inv_pow]
  field_simp

theorem hall_row (N : ℕ) :
    hall (row N) (row N) = rowScale N * Nat.doubleFactorial (2*N-1) := by
  unfold hall
  have key : ∀ q : Nat.Partition N,
      row N q * row N q * (2 ^ q.parts.card * z N q.parts) = rowScale N * row N q := by
    intro q
    rw [mul_assoc, row_mul_density, mul_comm]
  rw [Finset.sum_congr rfl fun q _ => key q, ← Finset.mul_sum, sum_row, S_half]

theorem hall_col (N : ℕ) :
    hall (col N) (col N) = ((N.factorial:ℚ)) ^ 2 * ((N:ℚ) + 1) := by
  unfold hall
  have key : ∀ q : Nat.Partition N,
      col N q * col N q * (2 ^ q.parts.card * z N q.parts) =
        ((N.factorial:ℚ)) ^ 2 * (2 ^ q.parts.card / z N q.parts) := by
    intro q
    rw [mul_assoc, col_mul_density]
    unfold col
    have hsq : ((-1:ℚ) ^ (N + q.parts.card)) * ((-1:ℚ) ^ (N + q.parts.card)) = 1 := by
      rw [← mul_pow]; simp
    linear_combination ((N.factorial:ℚ) ^ 2 * 2 ^ q.parts.card / z N q.parts) * hsq
  have hS := S_two N
  unfold S at hS
  rw [Finset.sum_congr rfl fun q _ => key q, ← Finset.mul_sum, hS]

theorem p4 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n+d)) =
      ((n+d-1).choose (n-1) : ℚ) * Nat.doubleFactorial (2*n-1) /
        Nat.doubleFactorial (2*(n+d)-1) := by
  unfold projection
  rw [hall_transform, hall_row]
  have h1 : ∀ p : Nat.Partition n,
      row n p * ∑ a : Alloc p d, weight p a * row (n+d) (shape p a) * density (shape p a) =
        row n p * (((n+d-1).choose (n-1) : ℚ) * rowScale (n+d)) := by
    intro p
    rw [← sum_weight hn p, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold density
    rw [mul_assoc, row_mul_density]
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.sum_mul, sum_row, S_half]
  have hr : rowScale (n+d) ≠ 0 := by unfold rowScale; positivity
  have hdf : (Nat.doubleFactorial (2*(n+d)-1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  field_simp

theorem p5 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n+d)) =
      (-1:ℚ) ^ (n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial /
        (n+d+1).factorial := by
  unfold projection
  rw [hall_transform, hall_col]
  have h1 : ∀ p : Nat.Partition n,
      col n p * ∑ a : Alloc p d, weight p a * col (n+d) (shape p a) * density (shape p a) =
        ((-1:ℚ) ^ (n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * n.factorial * (n+d).factorial) *
          (2 ^ p.parts.card / z n p.parts) := by
    intro p
    have h : ∀ a : Alloc p d,
        weight p a * col (n+d) (shape p a) * density (shape p a) =
          weight p a * ((-1:ℚ) ^ (n+d+p.parts.card) * (n+d).factorial * 2 ^ p.parts.card) := by
      intro a
      unfold density
      rw [mul_assoc, col_mul_density, card_shape]
    rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, sum_weight hn p]
    unfold col
    have hsq : ((-1:ℚ) ^ p.parts.card) * ((-1:ℚ) ^ p.parts.card) = 1 := by
      rw [← mul_pow]; simp
    simp only [pow_add]
    linear_combination ((-1:ℚ) ^ n * (-1:ℚ) ^ n * (-1:ℚ) ^ d * (n.factorial:ℚ) *
      ((n+d-1).choose (n-1) : ℚ) * ((n+d).factorial:ℚ) * 2 ^ p.parts.card / z n p.parts) * hsq
  have hS := S_two n
  unfold S at hS
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum, hS]
  have hf : (((n+d).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hf2 : (((n:ℚ) + d) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ n, Nat.factorial_succ (n+d)]
  push_cast
  field_simp

end OMA.P393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main := by
  refine ⟨OMA.P393308.p1, OMA.P393308.p2, fun n d f g => ?_, OMA.P393308.p4, OMA.P393308.p5⟩
  unfold OMA.S_mo_393308.projection
  rw [OMA.P393308.hall_transform]
