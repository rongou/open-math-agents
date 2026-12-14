import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1

-- Step Erdos396.erdos_396.R6.H2.R3.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R3.H2.R1.H2.R2.H1.R1
-- H1 := digit sieve: 16^d good^2 <= 9^d p^d pairs.
-- Proof: for good t each of the d digits of the block (n t / p) mod p^d is at most (p-1)/2 (from the carry-free
-- condition at r = j+2), so the blocks of good elements take at most c^d values, c = (p-1)/2 + 1, and
-- Cauchy-Schwarz over these values gives good^2 <= c^d * pairs; finally 16 c <= 9 p for p >= 11.

open scoped Classical

namespace OMA.ST0dig

lemma eq_of_digits (p : ℕ) (hp : 0 < p) : ∀ d v w : ℕ, v < p ^ d → w < p ^ d →
    (∀ j < d, v / p ^ j % p = w / p ^ j % p) → v = w := by
  intro d
  induction d with
  | zero =>
    intro v w hv hw _
    simp at hv hw
    omega
  | succ d ih =>
    intro v w hv hw h
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hv' : v / p < p ^ d := by
      rw [Nat.div_lt_iff_lt_mul hp]
      rw [pow_succ] at hv
      exact hv
    have hw' : w / p < p ^ d := by
      rw [Nat.div_lt_iff_lt_mul hp]
      rw [pow_succ] at hw
      exact hw
    have hq : v / p = w / p := by
      apply ih (v / p) (w / p) hv' hw'
      intro j hj
      have := h (j + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact this
    rw [← Nat.div_add_mod v p, ← Nat.div_add_mod w p, hq, h0]

lemma block_digit (a p d j : ℕ) (hp : 0 < p) (hj : j < d) : (a % p ^ d) / p ^ j % p = a / p ^ j % p := by
  have e : p ^ d = p ^ j * p ^ (d - j) := by
    rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

lemma digit_small (x p j : ℕ) (hp : 0 < p) (h : 2 * (x % p ^ (j + 2)) < p ^ (j + 2)) :
    2 * (x / p ^ (j + 1) % p) < p := by
  have e1 := @Nat.mod_pow_succ x p (j + 1)
  have e2 : p ^ (j + 2) = p ^ (j + 1) * p := pow_succ p (j + 1)
  rw [e1, e2] at h
  have hP : 0 < p ^ (j + 1) := pow_pos hp _
  have : p ^ (j + 1) * (2 * (x / p ^ (j + 1) % p)) < p ^ (j + 1) * p := by
    calc p ^ (j + 1) * (2 * (x / p ^ (j + 1) % p)) = 2 * (p ^ (j + 1) * (x / p ^ (j + 1) % p)) := by ring
      _ ≤ 2 * (x % p ^ (j + 1) + p ^ (j + 1) * (x / p ^ (j + 1) % p)) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
      _ < p ^ (j + 1) * p := h
  exact Nat.lt_of_mul_lt_mul_left this

end OMA.ST0dig

open OMA.ST0dig in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro D n p d hp
  intro blk pairs good
  have hp0 : 0 < p := by omega
  set c := (p - 1) / 2 + 1 with hc
  set V := good.image blk with hV
  set N := fun v => (good.filter fun t => blk t = v).card with hN
  -- Cauchy-Schwarz
  have hgood : good.card = ∑ v ∈ V, N v := Finset.card_eq_sum_card_image blk good
  have hsq : ∑ v ∈ V, N v ^ 2 ≤ pairs := by
    have e : ∑ t ∈ good, N (blk t) = ∑ v ∈ V, N v ^ 2 := by
      rw [Finset.sum_comp]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_eq_mul, sq]
    rw [← e]
    have hsub : good ⊆ D := Finset.filter_subset _ _
    calc ∑ t ∈ good, N (blk t) ≤ ∑ t ∈ good, (D.filter fun s => blk s = blk t).card := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ ∑ t ∈ D, (D.filter fun s => blk s = blk t).card :=
          Finset.sum_le_sum_of_subset hsub
      _ = pairs := rfl
  have hcs : good.card ^ 2 ≤ V.card * pairs := by
    rw [hgood]
    calc (∑ v ∈ V, N v) ^ 2 ≤ V.card * ∑ v ∈ V, N v ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ V.card * pairs := Nat.mul_le_mul_left _ hsq
  -- few blocks
  have hV : V.card ≤ c ^ d := by
    have hpi : (Fintype.piFinset fun _ : Fin d => Finset.range c).card = c ^ d := by
      rw [Fintype.card_piFinset_const, Finset.card_range]
    rw [← hpi]
    refine Finset.card_le_card_of_injOn (fun v => fun j : Fin d => v / p ^ (j : ℕ) % p) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, hV, Finset.mem_image] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro j
      have htg := (Finset.mem_filter.mp ht).2
      have hj : (j : ℕ) < d := j.isLt
      have e : blk t / p ^ (j : ℕ) % p = n t / p ^ ((j : ℕ) + 1) % p := by
        show (n t / p) % p ^ d / p ^ (j : ℕ) % p = _
        rw [block_digit _ p d _ hp0 hj, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [e]
      have := digit_small (n t) p j hp0 (htg ((j : ℕ) + 2) (by omega))
      omega
    · intro v hv w hw hvw
      simp only [Finset.mem_coe, hV, Finset.mem_image] at hv hw
      obtain ⟨t, _, rfl⟩ := hv
      obtain ⟨s, _, rfl⟩ := hw
      have hpd : 0 < p ^ d := pow_pos hp0 d
      apply eq_of_digits p hp0 d
      · exact Nat.mod_lt _ hpd
      · exact Nat.mod_lt _ hpd
      · intro j hj
        have := congrFun hvw ⟨j, hj⟩
        exact this
  -- combine
  have h16 : 16 * c ≤ 9 * p := by omega
  calc 16 ^ d * good.card ^ 2 ≤ 16 ^ d * (V.card * pairs) := Nat.mul_le_mul_left _ hcs
    _ ≤ 16 ^ d * (c ^ d * pairs) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hV)
    _ = (16 * c) ^ d * pairs := by rw [mul_pow]; ring
    _ ≤ (9 * p) ^ d * pairs := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h16 d)
    _ = 9 ^ d * (p ^ d * pairs) := by rw [mul_pow]; ring
