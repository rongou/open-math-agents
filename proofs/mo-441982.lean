import OMAStatements.S_mo_441982
import Mathlib

open Finset Polynomial Filter
open scoped Topology

namespace OMA.S_mo_441982.W261
open Finset Polynomial Filter

theorem nonempty_iff (d : ℕ) (s : Finset ℕ) :
    (intersection d s).Nonempty ↔ s.card ≤ d := by
  constructor
  · rintro ⟨p, ⟨hm, hd⟩, hs⟩
    have hp0 : p ≠ 0 := hm.ne_zero
    have h := Polynomial.card_le_degree_of_subset_roots (p := p) (Z := s.image (fun i : ℕ => (i : ℝ))) (by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Polynomial.mem_roots hp0]
      exact hs i hi)
    rw [Finset.card_image_of_injective _ Nat.cast_injective] at h
    omega
  · intro h
    refine ⟨(∏ i ∈ s, (X - C (i : ℝ))) * X ^ (d - s.card), ⟨?_, ?_⟩, ?_⟩
    · exact (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)).mul (monic_X_pow _)
    · have hm : (∏ i ∈ s, (X - C (i : ℝ))).Monic :=
        monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
      rw [hm.natDegree_mul (monic_X_pow _),
        natDegree_prod_of_monic s (fun i : ℕ => X - C (i : ℝ)) (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, natDegree_X_pow]
      omega
    · intro i hi
      simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow]
      rw [Finset.prod_eq_zero hi (by simp), zero_mul]

theorem coeff_eq (d j : ℕ) : coeff d j = if j ≤ d then (2*d).choose (d-j) else 0 := by
  classical
  unfold coeff
  have key : ∀ s : Finset ℕ, ((intersection d s).Nonempty ∧ d - s.card = j) ↔
      (j ≤ d ∧ s.card = d - j) := by
    intro s; rw [nonempty_iff]; omega
  simp_rw [key]
  split_ifs with hj
  · simp only [hj, true_and]
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_range]
  · simp [hj]

theorem choose_lt_succ' (d k : ℕ) (hk : k < d) : (2*d).choose k < (2*d).choose (k+1) := by
  have h := Nat.choose_succ_right_eq (2*d) k
  have hpos : 0 < (2*d).choose k := Nat.choose_pos (by omega)
  by_contra hc
  push Not at hc
  have : (2*d).choose k * (2*d - k) ≤ (2*d).choose k * (k+1) := by
    rw [← h]; exact Nat.mul_le_mul_right _ hc
  have := Nat.le_of_mul_le_mul_left this hpos
  omega

theorem choose_lt_mid_aux (d : ℕ) : ∀ t k, k + t + 1 = d →
    (2*d).choose k < (2*d).choose d
  | 0, k, h => by
    have := choose_lt_succ' d k (by omega)
    rwa [show k + 1 = d by omega] at this
  | t + 1, k, h => (choose_lt_succ' d k (by omega)).trans (choose_lt_mid_aux d t (k+1) (by omega))

theorem part2 (d j : ℕ) (hj : 0 < j) : coeff d j < coeff d 0 := by
  rw [coeff_eq, coeff_eq]
  simp only [Nat.zero_le, if_true, Nat.sub_zero]
  split_ifs with h
  · exact choose_lt_mid_aux d (j - 1) (d - j) (by omega)
  · exact Nat.choose_pos (by omega)

theorem num_aux (d : ℕ) : ∀ m, m ≤ d →
    2 * ∑ k ∈ range (m+1), (d - k) * (2*d).choose k = (m+1) * (2*d).choose (m+1)
  | 0, _ => by
    have := Nat.choose_succ_right_eq (2*d) 0
    simp at this ⊢
  | m + 1, hm => by
    rw [Finset.sum_range_succ, mul_add, num_aux d m (by omega)]
    have h := Nat.choose_succ_right_eq (2*d) (m+1)
    obtain ⟨e, rfl⟩ : ∃ e, d = m + 1 + e := ⟨d - (m+1), by omega⟩
    have h1 : m + 1 + e - (m + 1) = e := by omega
    have h2 : 2 * (m + 1 + e) - (m + 1) = m + 1 + 2 * e := by omega
    rw [h1]
    rw [h2] at h
    rw [mul_comm (m + 1 + 1), h]
    ring

theorem num_eq (d : ℕ) :
    2 * ∑ j ∈ range (d+1), j * coeff d j = d * d.centralBinom := by
  have e1 : ∑ j ∈ range (d+1), j * coeff d j =
      ∑ j ∈ range (d+1), (d - (d - j)) * (2*d).choose (d - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_eq, if_pos (by omega)]
    congr 1; omega
  rw [e1]
  have e2 := Finset.sum_range_reflect (fun k => (d - k) * (2*d).choose k) (d+1)
  simp only [Nat.add_sub_cancel] at e2
  rw [e2, num_aux d d le_rfl]
  have h := Nat.choose_succ_right_eq (2*d) d
  rw [Nat.centralBinom_eq_two_mul_choose, mul_comm, h]
  rw [show 2 * d - d = d by omega, mul_comm]

theorem half_sum (d : ℕ) :
    2 * ∑ k ∈ range (d+1), (2*d).choose k = 4 ^ d + d.centralBinom := by
  have htot := Nat.sum_range_choose (2*d)
  rw [show 2 * d + 1 = (d + 1) + d by omega, Finset.sum_range_add] at htot
  have hsym : ∑ k ∈ range d, (2*d).choose (d + 1 + k) = ∑ k ∈ range d, (2*d).choose k := by
    rw [← Finset.sum_range_reflect (fun k => (2*d).choose k) d]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Nat.choose_symm (show d - 1 - k ≤ 2 * d by omega)]
    congr 1; omega
  rw [hsym, Finset.sum_range_succ] at htot
  rw [Finset.sum_range_succ, Nat.centralBinom_eq_two_mul_choose,
    show (4 : ℕ) ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num]
  omega

theorem den_eq (d : ℕ) :
    2 * ∑ j ∈ range (d+1), coeff d j = 4 ^ d + d.centralBinom := by
  have e1 : ∑ j ∈ range (d+1), coeff d j = ∑ j ∈ range (d+1), (2*d).choose (d - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_eq, if_pos (by omega)]
  rw [e1]
  have e2 := Finset.sum_range_reflect (fun k => (2*d).choose k) (d+1)
  simp only [Nat.add_sub_cancel] at e2
  rw [e2, half_sum]

theorem part3 (d : ℕ) :
    arrangementMean d = (d : ℝ)*d.centralBinom / (4^d + (d.centralBinom : ℝ)) := by
  unfold arrangementMean
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  have hn := num_eq d
  have hd := den_eq d
  have hpos2 : (0 : ℝ) < 4 ^ d + (d.centralBinom : ℝ) := by positivity
  have hn' : (2 : ℝ) * ((∑ j ∈ range (d+1), j * coeff d j : ℕ) : ℝ) = d * d.centralBinom := by
    exact_mod_cast hn
  have hd' : (2 : ℝ) * ((∑ j ∈ range (d+1), coeff d j : ℕ) : ℝ) = 4 ^ d + d.centralBinom := by
    exact_mod_cast hd
  have hpos : (0 : ℝ) < ((∑ j ∈ range (d+1), coeff d j : ℕ) : ℝ) := by linarith
  rw [div_eq_div_iff hpos.ne' hpos2.ne']
  rw [← hd', ← hn']
  ring

end OMA.S_mo_441982.W261

namespace OMA.S_mo_441982.W261
open Finset

theorem combine (A0 A1 A2 B0 B1 B2 : ℝ) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hA1 : 0 ≤ A1)
    (hB1 : 0 ≤ B1) (hu : A1 ≤ 3 * A2) (hv : B1 ≤ 3 * B2)
    (hA : 4 * A1 ^ 2 + A1 * A0 ≤ 3 * A2 * A0) (hB : 4 * B1 ^ 2 + B1 * B0 ≤ 3 * B2 * B0) :
    4 * (A1 + B1) ^ 2 + (A1 + B1) * (A0 + B0) ≤ 3 * (A2 + B2) * (A0 + B0) := by
  set u := 3 * A2 - A1 with hu'
  set v := 3 * B2 - B1 with hv'
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have ha : 4 * A1 ^ 2 ≤ u * A0 := by nlinarith
  have hb : 4 * B1 ^ 2 ≤ v * B0 := by nlinarith
  have hab : (4 * A1 ^ 2) * (4 * B1 ^ 2) ≤ (u * A0) * (v * B0) :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h1 : (8 * A1 * B1) ^ 2 ≤ (u * B0 + v * A0) ^ 2 := by
    nlinarith [sq_nonneg (u * B0 - v * A0)]
  have h2 : 8 * A1 * B1 ≤ u * B0 + v * A0 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  nlinarith

theorem sum_id (n : ℕ) : 2 * ∑ y ∈ range n, (y : ℝ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_sq (n : ℕ) : 6 * ∑ y ∈ range n, (y : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem oneSided (L : ℕ) : ∀ q : ℕ → ℝ, (∀ y ≤ L, 0 ≤ q y) → (∀ y < L, q (y+1) ≤ q y) →
    4 * (∑ y ∈ range (L+1), q y * y) ^ 2 +
      (∑ y ∈ range (L+1), q y * y) * (∑ y ∈ range (L+1), q y) ≤
    3 * (∑ y ∈ range (L+1), q y * (y : ℝ) ^ 2) * (∑ y ∈ range (L+1), q y) := by
  induction L with
  | zero => intro q _ _; simp
  | succ L ih =>
    intro q hq hmono
    set t := q (L+1) with ht
    have ht0 : 0 ≤ t := hq (L+1) le_rfl
    set q' : ℕ → ℝ := fun y => q y - t with hq'
    have hq'0 : ∀ y ≤ L, 0 ≤ q' y := by
      intro y hy
      simp only [hq']
      have h : ∀ k, y + k ≤ L + 1 → q (y + k) ≤ q y := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have := hmono (y + k) (by omega)
          rw [← add_assoc]; linarith [ihk (by omega)]
      have := h (L + 1 - y) (by omega)
      rw [show y + (L + 1 - y) = L + 1 by omega] at this
      linarith
    have hq'm : ∀ y < L, q' (y+1) ≤ q' y := by
      intro y hy; simp only [hq']; linarith [hmono y (by omega)]
    have IH := ih q' hq'0 hq'm
    have split : ∀ f : ℕ → ℝ, ∑ y ∈ range (L+1+1), q y * f y =
        ∑ y ∈ range (L+1), q' y * f y + t * ∑ y ∈ range (L+1+1), f y := by
      intro f
      rw [Finset.mul_sum, sum_range_succ, sum_range_succ (fun y => t * f y)]
      have : ∑ y ∈ range (L+1), q y * f y = ∑ y ∈ range (L+1), q' y * f y +
          ∑ y ∈ range (L+1), t * f y := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro y _; simp only [hq']; ring
      rw [this]; ring
    have e0 := split (fun _ => 1)
    have e1 := split (fun y => (y : ℝ))
    have e2 := split (fun y => (y : ℝ) ^ 2)
    simp only [mul_one] at e0
    rw [e0, e1, e2]
    have hs1 := sum_id (L + 1 + 1)
    have hs2 := sum_sq (L + 1 + 1)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    set A0 := ∑ y ∈ range (L+1), q' y
    set A1 := ∑ y ∈ range (L+1), q' y * y
    set A2 := ∑ y ∈ range (L+1), q' y * (y : ℝ) ^ 2
    set U1 := ∑ y ∈ range (L+1+1), (y : ℝ)
    set U2 := ∑ y ∈ range (L+1+1), (y : ℝ) ^ 2
    have hA0 : 0 ≤ A0 := sum_nonneg (fun y hy => hq'0 y (by rw [mem_range] at hy; omega))
    have hA1 : 0 ≤ A1 := sum_nonneg (fun y hy =>
      mul_nonneg (hq'0 y (by rw [mem_range] at hy; omega)) (Nat.cast_nonneg y))
    have hu : A1 ≤ 3 * A2 := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro y hy
      have h0 := hq'0 y (by rw [mem_range] at hy; omega)
      have hy1 : (y : ℝ) ≤ 3 * (y : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos y with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ y := by exact_mod_cast h
          nlinarith
      nlinarith
    have hU1 : 0 ≤ U1 := sum_nonneg (fun y _ => Nat.cast_nonneg y)
    have hv : t * U1 ≤ 3 * (t * U2) := by
      have : U1 ≤ 3 * U2 := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro y _
        rcases Nat.eq_zero_or_pos y with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ y := by exact_mod_cast h
          nlinarith
      nlinarith
    have hB : 4 * (t * U1) ^ 2 + (t * U1) * (t * ((L + 1 + 1 : ℕ) : ℝ)) ≤
        3 * (t * U2) * (t * ((L + 1 + 1 : ℕ) : ℝ)) := by
      have e1 : U1 = ((L + 1 + 1 : ℕ) : ℝ) * (((L + 1 + 1 : ℕ) : ℝ) - 1) / 2 := by linarith
      have e2 : U2 = ((L + 1 + 1 : ℕ) : ℝ) * (((L + 1 + 1 : ℕ) : ℝ) - 1) *
          (2 * ((L + 1 + 1 : ℕ) : ℝ) - 1) / 6 := by linarith
      rw [e1, e2]; apply le_of_eq; ring
    have key := combine A0 A1 A2 (t * ((L + 1 + 1 : ℕ) : ℝ)) (t * U1) (t * U2) hA0
      (by positivity) hA1 (mul_nonneg ht0 hU1) hu hv IH hB
    simpa only [mul_comm t] using key

theorem finalIneq (E1 E2 a0 a1 a2 : ℝ) (h : 4 * a1 ^ 2 + a1 * a0 ≤ 3 * a2 * a0)
    (_ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (hu : a1 ≤ 3 * a2) (hE : |E1| ≤ a1) (hE2 : a2 ≤ E2) :
    4 * E1 ^ 2 + |E1| ≤ 3 * E2 := by
  have h1 : 4 * a1 ^ 2 ≤ 3 * a2 - a1 := by nlinarith
  have h2 : |E1| ^ 2 ≤ a1 ^ 2 := by
    have := abs_nonneg E1
    nlinarith
  rw [← sq_abs E1]
  nlinarith

theorem split_right (p f : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n+1), p j * f j =
      ∑ j ∈ range m, p j * f j + ∑ y ∈ range (n-m+1), p (m+y) * f (m+y) := by
  rw [show n + 1 = m + (n - m + 1) by omega, sum_range_add]

theorem split_left (p f : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n+1), p j * f j =
      ∑ y ∈ range (m+1), p (m-y) * f (m-y) + ∑ k ∈ range (n-m), p (m+1+k) * f (m+1+k) := by
  rw [show n + 1 = (m + 1) + (n - m) by omega, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun j => p j * f j) (m+1)]
  simp only [Nat.add_sub_cancel]

theorem part6 (P : ℤ[X]) (hP : P ≠ 0) (m : ℕ) (hm : m ≤ P.natDegree)
    (hinc : ∀ i < m, coeffLaw P i ≤ coeffLaw P (i+1))
    (hdec : ∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i+1) ≤ coeffLaw P i) :
    |mean (coeffLaw P) P.natDegree - m| * (|mean (coeffLaw P) P.natDegree - m| + 1) ≤
      3 * variance (coeffLaw P) P.natDegree := by
  set n := P.natDegree with hn
  set p := coeffLaw P with hpdef
  have hS : 0 < ∑ i ∈ range (n+1), |(P.coeff i : ℝ)| := by
    have hlc : (P.coeff n : ℝ) ≠ 0 := by
      have : P.coeff n ≠ 0 := by
        rw [hn, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.2 hP
      exact_mod_cast this
    calc (0 : ℝ) < |(P.coeff n : ℝ)| := abs_pos.2 hlc
      _ ≤ _ := single_le_sum (f := fun i => |(P.coeff i : ℝ)|) (fun i _ => abs_nonneg _)
          (mem_range.2 (Nat.lt_succ_self n))
  have hp0 : ∀ j, 0 ≤ p j := fun j => div_nonneg (abs_nonneg _) hS.le
  have hsum : ∑ j ∈ range (n+1), p j = 1 := by
    simp only [hpdef, coeffLaw, ← hn]
    rw [← Finset.sum_div, div_self hS.ne']
  set μ := mean p n with hμ
  have hμ' : μ = ∑ j ∈ range (n+1), p j * (j : ℝ) := rfl
  set E1 := μ - m with hE1
  set E2 := ∑ j ∈ range (n+1), p j * ((j : ℝ) - m) ^ 2 with hE2
  have hE1s : E1 = ∑ j ∈ range (n+1), p j * ((j : ℝ) - m) := by
    rw [hE1, hμ']
    have : ∑ j ∈ range (n+1), p j * ((j : ℝ) - m) =
        ∑ j ∈ range (n+1), p j * (j : ℝ) - m * ∑ j ∈ range (n+1), p j := by
      rw [Finset.mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
    rw [this, hsum, mul_one]
  have hvar : variance p n = E2 - E1 ^ 2 := by
    have : variance p n = E2 - 2 * E1 * (∑ j ∈ range (n+1), p j * ((j : ℝ) - m)) +
        E1 ^ 2 * ∑ j ∈ range (n+1), p j := by
      simp only [variance, hE2, ← hμ]
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro j _; rw [hE1]; ring
    rw [this, ← hE1s, hsum]; ring
  have key : 4 * E1 ^ 2 + |E1| ≤ 3 * E2 := by
    rcases le_or_gt 0 E1 with hpos | hneg
    · -- right part
      have hR := oneSided (n - m) (fun y => p (m + y)) (fun y _ => hp0 _) (by
        intro y hy; exact hdec (m + y) (by omega) (by omega))
      have s0 := split_right p (fun _ => 1) n m hm
      have s1 := split_right p (fun j => (j : ℝ) - m) n m hm
      have s2 := split_right p (fun j => ((j : ℝ) - m) ^ 2) n m hm
      simp only [mul_one, Nat.cast_add, add_sub_cancel_left] at s0 s1 s2
      rw [hsum] at s0
      rw [← hE1s] at s1
      rw [← hE2] at s2
      have l0 : 0 ≤ ∑ j ∈ range m, p j := sum_nonneg (fun j _ => hp0 j)
      have l1 : ∑ j ∈ range m, p j * ((j : ℝ) - m) ≤ 0 := by
        apply sum_nonpos; intro j hj
        have : (j : ℝ) < m := by exact_mod_cast mem_range.1 hj
        exact mul_nonpos_of_nonneg_of_nonpos (hp0 j) (by linarith)
      have l2 : 0 ≤ ∑ j ∈ range m, p j * ((j : ℝ) - m) ^ 2 :=
        sum_nonneg (fun j _ => mul_nonneg (hp0 j) (sq_nonneg _))
      have r0 : 0 ≤ ∑ y ∈ range (n - m + 1), p (m + y) := sum_nonneg (fun j _ => hp0 _)
      have r1 : 0 ≤ ∑ y ∈ range (n - m + 1), p (m + y) * (y : ℝ) :=
        sum_nonneg (fun j _ => mul_nonneg (hp0 _) (Nat.cast_nonneg _))
      have ru : ∑ y ∈ range (n - m + 1), p (m + y) * (y : ℝ) ≤
          3 * ∑ y ∈ range (n - m + 1), p (m + y) * (y : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; apply sum_le_sum; intro y _
        have hy1 : (y : ℝ) ≤ 3 * (y : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos y with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ y := by exact_mod_cast h
            nlinarith
        nlinarith [hp0 (m + y)]
      exact finalIneq E1 E2 _ _ _ hR r0 (by linarith) ru
        (by rw [abs_of_nonneg hpos]; linarith) (by linarith)
    · -- left part
      have hL := oneSided m (fun y => p (m - y)) (fun y _ => hp0 _) (by
        intro y hy
        have := hinc (m - y - 1) (by omega)
        rw [show m - (y + 1) = m - y - 1 by omega]
        rwa [show m - y - 1 + 1 = m - y by omega] at this)
      have cast_sub : ∀ y ∈ range (m+1), ((m - y : ℕ) : ℝ) - m = -(y : ℝ) := by
        intro y hy; rw [mem_range] at hy; rw [Nat.cast_sub (by omega)]; ring
      have s0 := split_left p (fun _ => 1) n m hm
      have s1 := split_left p (fun j => (j : ℝ) - m) n m hm
      have s2 := split_left p (fun j => ((j : ℝ) - m) ^ 2) n m hm
      simp only [mul_one] at s0 s1 s2
      rw [hsum] at s0
      rw [← hE1s] at s1
      rw [← hE2] at s2
      rw [sum_congr rfl (fun y hy => by rw [cast_sub y hy])] at s1 s2
      simp only [Nat.cast_add, Nat.cast_one] at s1 s2
      have l0 : 0 ≤ ∑ k ∈ range (n - m), p (m + 1 + k) := sum_nonneg (fun j _ => hp0 _)
      have l1 : 0 ≤ ∑ k ∈ range (n - m), p (m + 1 + k) * ((m : ℝ) + 1 + k - m) :=
        sum_nonneg (fun k _ => mul_nonneg (hp0 _) (by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith))
      have l2 : 0 ≤ ∑ k ∈ range (n - m), p (m + 1 + k) * ((m : ℝ) + 1 + k - m) ^ 2 :=
        sum_nonneg (fun j _ => mul_nonneg (hp0 _) (sq_nonneg _))
      have r0 : 0 ≤ ∑ y ∈ range (m + 1), p (m - y) := sum_nonneg (fun j _ => hp0 _)
      have e1' : ∑ y ∈ range (m + 1), p (m - y) * -(y : ℝ) =
          -∑ y ∈ range (m + 1), p (m - y) * (y : ℝ) := by
        rw [← sum_neg_distrib]; apply sum_congr rfl; intro y _; ring
      have e2' : ∑ y ∈ range (m + 1), p (m - y) * (-(y : ℝ)) ^ 2 =
          ∑ y ∈ range (m + 1), p (m - y) * (y : ℝ) ^ 2 := by
        apply sum_congr rfl; intro y _; ring
      rw [e1'] at s1
      rw [e2'] at s2
      have ru : ∑ y ∈ range (m + 1), p (m - y) * (y : ℝ) ≤
          3 * ∑ y ∈ range (m + 1), p (m - y) * (y : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; apply sum_le_sum; intro y _
        have hy1 : (y : ℝ) ≤ 3 * (y : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos y with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ y := by exact_mod_cast h
            nlinarith
        nlinarith [hp0 (m - y)]
      exact finalIneq E1 E2 _ _ _ hL r0 (by linarith) ru
        (by rw [abs_of_neg hneg]; linarith) (by linarith)
  rw [hvar]
  have : |E1| ^ 2 = E1 ^ 2 := sq_abs E1
  nlinarith [abs_nonneg E1]

end OMA.S_mo_441982.W261

namespace OMA.S_mo_441982.W261
open Finset Filter Real
open scoped Topology Nat

theorem ratio_eq (d : ℕ) (hd : d ≠ 0) :
    (d.centralBinom : ℝ) * √(d : ℝ) / 4 ^ d =
      Stirling.stirlingSeq (2 * d) / Stirling.stirlingSeq d ^ 2 := by
  have hfac : ((2 * d)! : ℝ) = d.centralBinom * d ! * d ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rw [show 2 * d - d = d by omega] at this
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast this.symm
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hs1 : √(2 * ((2 * d : ℕ) : ℝ)) = 2 * √(d : ℝ) := by
    rw [show 2 * ((2 * d : ℕ) : ℝ) = 2 ^ 2 * d by push_cast; ring, sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]
  have hs2 : √(2 * (d : ℝ)) ^ 2 = 2 * d := sq_sqrt (by positivity)
  have hpow : (((2 * d : ℕ) : ℝ) / exp 1) ^ (2 * d) = 4 ^ d * ((d : ℝ) / exp 1) ^ (2 * d) := by
    rw [show ((2 * d : ℕ) : ℝ) / exp 1 = 2 * ((d : ℝ) / exp 1) by push_cast; ring, mul_pow,
      pow_mul]; norm_num
  unfold Stirling.stirlingSeq
  rw [hs1, hpow, hfac, show 2 * d = d * 2 by ring, pow_mul]
  have hy : 0 < ((d : ℝ) / exp 1) ^ d := by positivity
  generalize ((d : ℝ) / exp 1) ^ d = y at hy ⊢
  rw [div_pow, mul_pow, hs2]
  have hsd : 0 < √(d : ℝ) := sqrt_pos.2 hdpos
  have hsq : √(d : ℝ) ^ 2 = d := sq_sqrt hdpos.le
  have he : (0 : ℝ) < ((d : ℝ) / exp 1) := by positivity
  have hf : (0 : ℝ) < (d ! : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hf' : (0 : ℝ) < d ! := hf
  field_simp
  set t := √(d : ℝ) with ht
  have hd' : (d : ℝ) = t ^ 2 := hsq.symm
  rw [hd']

theorem ratio_tendsto : Tendsto (fun d : ℕ => (d.centralBinom : ℝ) * √(d : ℝ) / 4 ^ d)
    atTop (𝓝 (1 / √π)) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) (by positivity)
  have hlim : √π / √π ^ 2 = 1 / √π := by
    have : √π ≠ 0 := by positivity
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with d hd
  rw [ratio_eq d hd]
  rfl

theorem part5 : Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ)/Real.pi))
    atTop (𝓝 1) := by
  have hsq : Tendsto (fun d : ℕ => √(d : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun d : ℕ => (√(d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hr := ratio_tendsto
  have hpi : 0 < √π := by positivity
  have hlim := ((tendsto_const_nhds (x := √π)).mul hr).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hr.mul hinv)) (by norm_num)
  have h1 : √π * (1 / √π) / (1 + 1 / √π * 0) = 1 := by
    rw [mul_zero, add_zero, div_one, mul_one_div_cancel hpi.ne']
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with d hd
  rw [part3]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hsd : 0 < √(d : ℝ) := sqrt_pos.2 hdpos
  have hsqd : √(d : ℝ) ^ 2 = d := sq_sqrt hdpos.le
  have hc : (0 : ℝ) < d.centralBinom := by exact_mod_cast Nat.centralBinom_pos d
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  simp only [Pi.div_apply]
  rw [sqrt_div hdpos.le]
  set t := √(d : ℝ) with ht
  have hd' : (d : ℝ) = t ^ 2 := hsqd.symm
  field_simp
  rw [hd']

theorem part4 : Tendsto arrangementMean atTop atTop := by
  have h5 := part5
  have hs : Tendsto (fun d : ℕ => √((d : ℝ) / π)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  have := h5.pos_mul_atTop one_pos hs
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have : 0 < √((d : ℝ) / π) := sqrt_pos.2 (by positivity)
  field_simp

end OMA.S_mo_441982.W261

open OMA.S_mo_441982.W261 in
theorem OMA.solution : type_of% @OMA.S_mo_441982.main := by
  refine ⟨coeff_eq, part2, part3, part4, part5, ?_⟩
  intro P hP m hm hinc hdec
  exact part6 P hP m hm hinc hdec
