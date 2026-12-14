import OMAStatements.S_mo_191486
import Mathlib

namespace LabD
open OMA.S_mo_191486

/-- Each summand is a floor division of integers. -/
theorem floor_term (n : ℕ) (hn : 0 < n) (p : ℤ) (w : ℝ) (k : ℕ) :
    ⌊w + (k : ℝ) * ((p : ℝ) / (n : ℝ))⌋ = (⌊(n : ℝ) * w⌋ + (k : ℤ) * p) / (n : ℤ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : w + (k : ℝ) * ((p : ℝ) / (n : ℝ)) =
      ((n : ℝ) * w + (((k : ℤ) * p : ℤ) : ℝ)) / (n : ℝ) := by
    push_cast
    field_simp
  rw [h1, Int.floor_div_natCast, Int.floor_add_intCast]

/-- The residue of `m + k p` modulo `n`, as a natural number. -/
def res (n : ℕ) (p m : ℤ) (k : ℕ) : ℕ := ((m + (k : ℤ) * p) % (n : ℤ)).toNat

theorem res_cast (n : ℕ) (hn : 0 < n) (p m : ℤ) (k : ℕ) :
    ((res n p m k : ℕ) : ℤ) = (m + (k : ℤ) * p) % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem res_lt (n : ℕ) (hn : 0 < n) (p m : ℤ) (k : ℕ) : res n p m k < n := by
  have h : ((res n p m k : ℕ) : ℤ) < (n : ℤ) := by
    rw [res_cast n hn]
    exact Int.emod_lt_of_pos _ (by omega)
  exact_mod_cast h

theorem res_injOn (n : ℕ) (hn : 0 < n) (p : ℤ) (hp : Nat.Coprime p.natAbs n) (m : ℤ) :
    Set.InjOn (res n p m) (Finset.range n : Set ℕ) := by
  intro k hk k' hk' h
  have hk1 : k < n := by simpa using hk
  have hk2 : k' < n := by simpa using hk'
  have h2 : (m + (k : ℤ) * p) % (n : ℤ) = (m + (k' : ℤ) * p) % (n : ℤ) := by
    rw [← res_cast n hn, ← res_cast n hn, h]
  have h4 : (n : ℤ) ∣ (m + (k' : ℤ) * p) - (m + (k : ℤ) * p) :=
    Int.ModEq.dvd (show Int.ModEq (n : ℤ) _ _ from h2)
  have h3 : (n : ℤ) ∣ ((k' : ℤ) - k) * p := by
    have h5 : ((k' : ℤ) - k) * p = (m + (k' : ℤ) * p) - (m + (k : ℤ) * p) := by ring
    rw [h5]
    exact h4
  have hg : Int.gcd (n : ℤ) p = 1 := by
    rw [Int.gcd_comm, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hp
  have h6 : (n : ℤ) ∣ (k' : ℤ) - k := Int.dvd_of_dvd_mul_left_of_gcd_one h3 hg
  have h7 : (k' : ℤ) - k = 0 :=
    Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- The residues of `m + k p` modulo `n`, for `k < n`, are a rearrangement of `0, ..., n - 1`. -/
theorem sum_emod (n : ℕ) (hn : 0 < n) (p : ℤ) (hp : Nat.Coprime p.natAbs n) (m : ℤ) :
    ∑ k ∈ Finset.range n, ((m + (k : ℤ) * p) % (n : ℤ)) = ∑ j ∈ Finset.range n, (j : ℤ) := by
  have hinj := res_injOn n hn p hp m
  have himg : (Finset.range n).image (res n p m) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (res_lt n hn p m k)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ k ∈ Finset.range n, ((m + (k : ℤ) * p) % (n : ℤ))
      = ∑ k ∈ Finset.range n, ((res n p m k : ℕ) : ℤ) :=
        Finset.sum_congr rfl (fun k _ => (res_cast n hn p m k).symm)
    _ = ∑ j ∈ (Finset.range n).image (res n p m), (j : ℤ) := (Finset.sum_image hinj).symm
    _ = ∑ j ∈ Finset.range n, (j : ℤ) := by rw [himg]

theorem sum_range_cast (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The integer form: `n` times the sum of the floor divisions. -/
theorem int_sum (n : ℕ) (hn : 0 < n) (p : ℤ) (hp : Nat.Coprime p.natAbs n) (m : ℤ) :
    (n : ℤ) * ∑ k ∈ Finset.range n, (m + (k : ℤ) * p) / (n : ℤ) =
      (n : ℤ) * m + (p - 1) * ∑ j ∈ Finset.range n, (j : ℤ) := by
  have h1 : ∀ k ∈ Finset.range n, (n : ℤ) * ((m + (k : ℤ) * p) / (n : ℤ)) =
      (m + (k : ℤ) * p) - (m + (k : ℤ) * p) % (n : ℤ) := by
    intro k _
    rw [Int.emod_def]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sum_emod n hn p hp m,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem floor_sum :
    ∀ (n : ℕ), 0 < n → ∀ (p : ℤ), Nat.Coprime p.natAbs n → ∀ w : ℝ,
      ∑ k ∈ Finset.range n, (⌊w + (k : ℝ) * ((p : ℝ) / (n : ℝ))⌋ : ℝ) =
        (⌊(n : ℝ) * w⌋ : ℝ) + ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2 := by
  intro n hn p hp w
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ k ∈ Finset.range n, (⌊w + (k : ℝ) * ((p : ℝ) / (n : ℝ))⌋ : ℝ) =
      ∑ k ∈ Finset.range n, (((⌊(n : ℝ) * w⌋ + (k : ℤ) * p) / (n : ℤ) : ℤ) : ℝ) :=
    Finset.sum_congr rfl (fun k _ => by rw [floor_term n hn p w k])
  rw [hsum]
  generalize ⌊(n : ℝ) * w⌋ = m
  have hR := congrArg (Int.cast : ℤ → ℝ) (int_sum n hn p hp m)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_sum,
    Int.cast_natCast] at hR
  rw [sum_range_cast] at hR
  apply mul_left_cancel₀ hn'
  rw [hR]
  ring

end LabD

namespace LabA
open OMA.S_mo_191486

/-- A1. Real model of the closed half circle. -/
theorem mem_ball_iff (x : ℝ) :
    ((x : UnitAddCircle) ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4)) ↔
      ∃ m : ℤ, (m : ℝ) ≤ x ∧ x ≤ (m : ℝ) + 1 / 2 := by
  have h := AddCircle.coe_real_preimage_closedBall_eq_iUnion (1 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ)
  have h2 : x ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹'
      Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4) ↔
      x ∈ ⋃ z : ℤ, Metric.closedBall ((1 / 4 : ℝ) + z • (1 : ℝ)) (1 / 4) := by
    rw [h]
  rw [Set.mem_preimage] at h2
  rw [h2, Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, zsmul_eq_mul, mul_one] at hm
    exact ⟨m, by linarith [hm.1], by linarith [hm.2]⟩
  · rintro ⟨m, hm1, hm2⟩
    refine ⟨m, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, zsmul_eq_mul, mul_one]
    exact ⟨by linarith, by linarith⟩

/-- A2. Floor formula for the step in the real model. -/
theorem step_coe (x : ℝ) :
    step (x : UnitAddCircle) = 2 * ((⌊x⌋ : ℝ) + (⌊1 / 2 - x⌋ : ℝ)) + 1 := by
  by_cases h : (x : UnitAddCircle) ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4)
  · have hs : step (x : UnitAddCircle) = 1 := by
      unfold step
      exact if_pos h
    obtain ⟨m, hm1, hm2⟩ := (mem_ball_iff x).mp h
    have h1 : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hm1, by linarith⟩
    have h2 : ⌊1 / 2 - x⌋ = -m :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hs, h1, h2]
    push_cast
    ring
  · have hs : step (x : UnitAddCircle) = -1 := by
      unfold step
      exact if_neg h
    have hx : (⌊x⌋ : ℝ) + 1 / 2 < x := by
      by_contra hc
      exact h ((mem_ball_iff x).mpr ⟨⌊x⌋, Int.floor_le x, not_lt.mp hc⟩)
    have h2 : ⌊1 / 2 - x⌋ = -⌊x⌋ - 1 :=
      Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [Int.lt_floor_add_one x], by push_cast; linarith⟩
    rw [hs, h2]
    push_cast
    ring

/-- A3. The bound at a good denominator, in the real model. -/
theorem real_bound
    (hD : ∀ (n : ℕ), 0 < n → ∀ (p : ℤ), Nat.Coprime p.natAbs n → ∀ w : ℝ,
      ∑ k ∈ Finset.range n, (⌊w + (k : ℝ) * ((p : ℝ) / (n : ℝ))⌋ : ℝ) =
        (⌊(n : ℝ) * w⌋ : ℝ) + ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2)
    (α : ℝ) (n : ℕ) (hn : 0 < n) (p : ℤ) (hp : Nat.Coprime p.natAbs n)
    (hα : |α - (p : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) ^ 2) (x : ℝ) :
    |∑ k ∈ Finset.range n,
        (2 * ((⌊x + (k : ℝ) * α⌋ : ℝ) + (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ)) + 1)| ≤ 6 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have key : ∀ k ∈ Finset.range n,
      |(k : ℝ) * α - (k : ℝ) * ((p : ℝ) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
    intro k hk
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * |α - (p : ℝ) / (n : ℝ)| ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul hk' hα (abs_nonneg _) hnR.le
      _ = 1 / (n : ℝ) := by field_simp
  have hp' : Nat.Coprime (-p).natAbs n := by rwa [Int.natAbs_neg]
  have e : ∀ k : ℕ, (k : ℝ) * (-(p : ℝ) / (n : ℝ)) = -((k : ℝ) * ((p : ℝ) / (n : ℝ))) := by
    intro k
    ring
  have u1 : ∑ k ∈ Finset.range n, (⌊x + (k : ℝ) * α⌋ : ℝ) ≤
      (⌊(n : ℝ) * (x + 1 / (n : ℝ))⌋ : ℝ) + ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2 := by
    rw [← hD n hn p hp (x + 1 / (n : ℝ))]
    apply Finset.sum_le_sum
    intro k hk
    have hk2 := abs_le.mp (key k hk)
    exact Int.cast_le.mpr (Int.floor_le_floor (by linarith [hk2.1, hk2.2]))
  have l1 : (⌊(n : ℝ) * (x - 1 / (n : ℝ))⌋ : ℝ) + ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2 ≤
      ∑ k ∈ Finset.range n, (⌊x + (k : ℝ) * α⌋ : ℝ) := by
    rw [← hD n hn p hp (x - 1 / (n : ℝ))]
    apply Finset.sum_le_sum
    intro k hk
    have hk2 := abs_le.mp (key k hk)
    exact Int.cast_le.mpr (Int.floor_le_floor (by linarith [hk2.1, hk2.2]))
  have u2 : ∑ k ∈ Finset.range n, (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ) ≤
      (⌊(n : ℝ) * (1 / 2 - x + 1 / (n : ℝ))⌋ : ℝ) + (-(p : ℝ) - 1) * ((n : ℝ) - 1) / 2 := by
    have hDD := hD n hn (-p) hp' (1 / 2 - x + 1 / (n : ℝ))
    rw [Int.cast_neg] at hDD
    rw [← hDD]
    apply Finset.sum_le_sum
    intro k hk
    have hk2 := abs_le.mp (key k hk)
    refine Int.cast_le.mpr (Int.floor_le_floor ?_)
    rw [e k]
    linarith [hk2.1, hk2.2]
  have l2 : (⌊(n : ℝ) * (1 / 2 - x - 1 / (n : ℝ))⌋ : ℝ) + (-(p : ℝ) - 1) * ((n : ℝ) - 1) / 2 ≤
      ∑ k ∈ Finset.range n, (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ) := by
    have hDD := hD n hn (-p) hp' (1 / 2 - x - 1 / (n : ℝ))
    rw [Int.cast_neg] at hDD
    rw [← hDD]
    apply Finset.sum_le_sum
    intro k hk
    have hk2 := abs_le.mp (key k hk)
    refine Int.cast_le.mpr (Int.floor_le_floor ?_)
    rw [e k]
    linarith [hk2.1, hk2.2]
  have hsum : ∑ k ∈ Finset.range n,
        (2 * ((⌊x + (k : ℝ) * α⌋ : ℝ) + (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ)) + 1) =
      2 * (∑ k ∈ Finset.range n, (⌊x + (k : ℝ) * α⌋ : ℝ) +
        ∑ k ∈ Finset.range n, (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ)) + (n : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  have f1 := Int.floor_le ((n : ℝ) * (x + 1 / (n : ℝ)))
  have f2 := Int.floor_le ((n : ℝ) * (1 / 2 - x + 1 / (n : ℝ)))
  have f3 := Int.lt_floor_add_one ((n : ℝ) * (x - 1 / (n : ℝ)))
  have f4 := Int.lt_floor_add_one ((n : ℝ) * (1 / 2 - x - 1 / (n : ℝ)))
  have c1 : (n : ℝ) * (x + 1 / (n : ℝ)) = (n : ℝ) * x + 1 := by field_simp
  have c2 : (n : ℝ) * (1 / 2 - x + 1 / (n : ℝ)) = (n : ℝ) / 2 - (n : ℝ) * x + 1 := by
    field_simp
  have c3 : (n : ℝ) * (x - 1 / (n : ℝ)) = (n : ℝ) * x - 1 := by field_simp
  have c4 : (n : ℝ) * (1 / 2 - x - 1 / (n : ℝ)) = (n : ℝ) / 2 - (n : ℝ) * x - 1 := by
    field_simp
  have hc : ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2 + (-(p : ℝ) - 1) * ((n : ℝ) - 1) / 2 =
      -((n : ℝ) - 1) := by ring
  rw [hsum, abs_le]
  constructor <;> linarith

/-- A4, first half: multiples k α with 1 ≤ k ≤ M stay away from the integers. -/
theorem exists_delta (α : ℝ) (hα : Irrational α) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 0 < k → k ≤ M → ∀ j : ℤ, δ ≤ |(k : ℝ) * α - (j : ℝ)| := by
  induction M with
  | zero => exact ⟨1, one_pos, fun k hk hk0 => absurd hk0 (by omega)⟩
  | succ M ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    have hirr : Irrational (((M + 1 : ℕ) : ℝ) * α) := hα.natCast_mul (Nat.succ_ne_zero M)
    have hpos : 0 < |((M + 1 : ℕ) : ℝ) * α - (round (((M + 1 : ℕ) : ℝ) * α) : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_int _))
    refine ⟨min δ |((M + 1 : ℕ) : ℝ) * α - (round (((M + 1 : ℕ) : ℝ) * α) : ℝ)|,
      lt_min hδ hpos, ?_⟩
    intro k hk hkM j
    rcases Nat.lt_or_ge k (M + 1) with hlt | hge
    · exact (min_le_left _ _).trans (h k hk (by omega) j)
    · have hkeq : k = M + 1 := le_antisymm hkM hge
      subst hkeq
      exact (min_le_right _ _).trans (round_le _ j)

/-- A4. Good denominators are unbounded. -/
theorem exists_good (α : ℝ) (hα : Irrational α) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ ∃ p : ℤ, Nat.Coprime p.natAbs n ∧
      |α - (p : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_delta α hα M
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNR : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hδ) hN
  have hNpos : 0 < N := Nat.cast_pos.mp hNR
  obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le α hNpos
  have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hdN : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq2
  have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hcast] at hq1
  refine ⟨q.den, ?_, q.pos, q.num, q.reduced, ?_⟩
  · by_contra hlt
    have hle : q.den ≤ M := (not_le.mp hlt).le
    have hlow := h q.den q.pos hle q.num
    have heq : (q.den : ℝ) * α - (q.num : ℝ) =
        (q.den : ℝ) * (α - (q.num : ℝ) / (q.den : ℝ)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hd] at hlow
    have hup : (q.den : ℝ) * |α - (q.num : ℝ) / (q.den : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
      calc (q.den : ℝ) * |α - (q.num : ℝ) / (q.den : ℝ)|
          ≤ (q.den : ℝ) * (1 / (((N : ℝ) + 1) * (q.den : ℝ))) :=
            mul_le_mul_of_nonneg_left hq1 hd.le
        _ = 1 / ((N : ℝ) + 1) := by field_simp
    have hlt2 : 1 / ((N : ℝ) + 1) < δ := by
      rw [one_div_lt (by linarith) hδ]
      linarith
    linarith
  · refine hq1.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

/-- Part A: bounded sums at unboundedly many lengths. -/
theorem dk
    (hD : ∀ (n : ℕ), 0 < n → ∀ (p : ℤ), Nat.Coprime p.natAbs n → ∀ w : ℝ,
      ∑ k ∈ Finset.range n, (⌊w + (k : ℝ) * ((p : ℝ) / (n : ℝ))⌋ : ℝ) =
        (⌊(n : ℝ) * w⌋ : ℝ) + ((p : ℝ) - 1) * ((n : ℝ) - 1) / 2)
    (α : ℝ) (hα : Irrational α) :
    ∃ C : ℝ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ z : UnitAddCircle,
        |∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ C := by
  refine ⟨6, fun M => ?_⟩
  obtain ⟨n, hMn, hn, p, hp, hpn⟩ := exists_good α hα M
  refine ⟨n, hMn, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hstep : ∀ k : ℕ, step ((x : UnitAddCircle) + (((k : ℝ) * α : ℝ) : UnitAddCircle)) =
      2 * ((⌊x + (k : ℝ) * α⌋ : ℝ) + (⌊1 / 2 - (x + (k : ℝ) * α)⌋ : ℝ)) + 1 := by
    intro k
    rw [← AddCircle.coe_add, step_coe]
  simp_rw [hstep]
  exact real_bound hD α n hn p hp hpn x

end LabA

namespace LabB

open OMA.S_mo_191486

/-- The interpolated sum of a coefficient sequence `c` at time `s`
(the ordinate with the steps replaced by arbitrary real coefficients). -/
noncomputable def F (c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊s⌋₊ + 1), max 0 (min 1 (s - (k : ℝ))) * c k

/-- Any longer range gives the same sum: the extra terms have a vanishing clamp factor. -/
theorem F_eq_of_le (c : ℕ → ℝ) (s : ℝ) (K : ℕ) (hK : ⌊s⌋₊ + 1 ≤ K) :
    F c s = ∑ k ∈ Finset.range K, max 0 (min 1 (s - (k : ℝ))) * c k := by
  unfold F
  apply Finset.sum_subset (Finset.range_mono hK)
  intro k _ hk
  have hk' : ⌊s⌋₊ + 1 ≤ k := by simpa using hk
  have h1 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have h2 : ((⌊s⌋₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk'
  have h3 : min 1 (s - (k : ℝ)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h3, zero_mul]

/-- Joint continuity in the coefficient sequence (product topology) and the time. -/
theorem continuous_F : Continuous (fun p : (ℕ → ℝ) × ℝ => F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c0, s0⟩
  have hcont : Continuous (fun p : (ℕ → ℝ) × ℝ =>
      ∑ k ∈ Finset.range (⌊s0⌋₊ + 1), max 0 (min 1 (p.2 - (k : ℝ))) * p.1 k) := by
    apply continuous_finsetSum
    intro k _
    fun_prop
  refine hcont.continuousAt.congr ?_
  have hopen : IsOpen {p : (ℕ → ℝ) × ℝ | p.2 < ((⌊s0⌋₊ + 1 : ℕ) : ℝ)} :=
    isOpen_lt continuous_snd continuous_const
  have hmem : (c0, s0) ∈ {p : (ℕ → ℝ) × ℝ | p.2 < ((⌊s0⌋₊ + 1 : ℕ) : ℝ)} := by
    show s0 < ((⌊s0⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one s0
  filter_upwards [hopen.mem_nhds hmem] with p hp
  have h1 : ⌊p.2⌋₊ < ⌊s0⌋₊ + 1 := (Nat.floor_lt' (Nat.succ_ne_zero _)).2 hp
  exact (F_eq_of_le p.1 p.2 (⌊s0⌋₊ + 1) (by omega)).symm

/-- B1: for a fixed coefficient sequence the interpolated sum is continuous in the time. -/
theorem continuous_F_right (c : ℕ → ℝ) : Continuous (F c) := by
  have h : Continuous (fun s : ℝ => ((c, s) : (ℕ → ℝ) × ℝ)) := by fun_prop
  exact continuous_F.comp h

/-- The rescaled path attached to a coefficient sequence. -/
noncomputable def G (N : ℕ) (r : ℝ) (c : ℕ → ℝ) : C(Set.Ici (0 : ℝ), ℝ) :=
  ⟨fun t => F c ((N : ℝ) * (t : ℝ)) / r, by
    have h : Continuous (fun t : Set.Ici (0 : ℝ) =>
        ((c, (N : ℝ) * (t : ℝ)) : (ℕ → ℝ) × ℝ)) := by fun_prop
    exact (continuous_F.comp h).div_const r⟩

/-- The map from coefficient sequences to paths is continuous for the compact-open topology. -/
theorem continuous_G (N : ℕ) (r : ℝ) : Continuous (G N r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : (ℕ → ℝ) × Set.Ici (0 : ℝ) =>
      ((p.1, (N : ℝ) * (p.2 : ℝ)) : (ℕ → ℝ) × ℝ)) := by fun_prop
  exact (continuous_F.comp h).div_const r

/-- Hence it is measurable for any Borel structure on the path space. -/
theorem measurable_G [MeasurableSpace C(Set.Ici (0 : ℝ), ℝ)] [BorelSpace C(Set.Ici (0 : ℝ), ℝ)]
    (N : ℕ) (r : ℝ) : Measurable (G N r) :=
  (continuous_G N r).measurable

/-- The sequence of steps along the orbit of `z`. -/
noncomputable def cseq (α : ℝ) (z : UnitAddCircle) (k : ℕ) : ℝ :=
  step (z + (((k : ℝ) * α : ℝ) : UnitAddCircle))

theorem measurable_step : Measurable step := by
  have h : MeasurableSet
      {z : UnitAddCircle | z ∈ Metric.closedBall ((1 / 4 : ℝ) : UnitAddCircle) (1 / 4)} :=
    Metric.isClosed_closedBall.measurableSet
  exact Measurable.ite h measurable_const measurable_const

theorem measurable_cseq (α : ℝ) : Measurable (cseq α) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_step.comp (measurable_add_const _)

/-- B1 for the ordinate itself: continuity in the time variable. -/
theorem continuous_ordinate (α : ℝ) (z : UnitAddCircle) : Continuous (ordinate α z) :=
  continuous_F_right (cseq α z)

theorem exists_B (α : ℝ) (a : ℕ → ℝ) :
    ∃ B : ℕ → UnitAddCircle → C(Set.Ici (0 : ℝ), ℝ),
      (∀ N, @Measurable UnitAddCircle C(Set.Ici (0 : ℝ), ℝ) _ (borel C(Set.Ici (0 : ℝ), ℝ)) (B N)) ∧
      ∀ (N : ℕ) (z : UnitAddCircle) (t : Set.Ici (0 : ℝ)),
        B N z t = ordinate α z ((N : ℝ) * (t : ℝ)) / a N := by
  refine ⟨fun N z => G N (a N) (cseq α z), ?_, ?_⟩
  · intro N
    exact (@measurable_G (borel _) (@BorelSpace.mk _ _ (borel _) rfl) N (a N)).comp
      (measurable_cseq α)
  · intro N z t
    rfl

end LabB

namespace LabC
open OMA.S_mo_191486
open Filter MeasureTheory Set Topology

theorem abs_step_le (z : UnitAddCircle) : |step z| ≤ 1 := by
  unfold step
  split_ifs <;> simp

theorem ordinate_sub_sum (α : ℝ) (z : UnitAddCircle) (s : ℝ) (hs : 0 ≤ s) :
    |ordinate α z s - ∑ k ∈ Finset.range ⌊s⌋₊, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ 1 := by
  unfold ordinate
  rw [Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range ⌊s⌋₊,
        max 0 (min 1 (s - (k : ℝ))) * step (z + (((k : ℝ) * α) : UnitAddCircle))
      = ∑ k ∈ Finset.range ⌊s⌋₊, step (z + (((k : ℝ) * α) : UnitAddCircle)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k + 1 ≤ ⌊s⌋₊ := Finset.mem_range.mp hk
    have h2 : ((k : ℝ) + 1) ≤ s := by
      have h3 : ((k + 1 : ℕ) : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast hk'
      have h4 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
      push_cast at h3
      linarith
    have h5 : min 1 (s - (k : ℝ)) = 1 := min_eq_left (by linarith)
    rw [h5, max_eq_right zero_le_one, one_mul]
  rw [h1, add_sub_cancel_left, abs_mul]
  have h6 : |max 0 (min 1 (s - (⌊s⌋₊ : ℝ)))| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  calc |max 0 (min 1 (s - (⌊s⌋₊ : ℝ)))| * |step (z + (((⌊s⌋₊ : ℝ) * α) : UnitAddCircle))|
      ≤ 1 * 1 := mul_le_mul h6 (abs_step_le _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem ordinate_bound (α : ℝ) (C : ℝ) (n : ℕ)
    (hn : ∀ z : UnitAddCircle,
      |∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ C)
    (s t : ℝ) (h1 : (n : ℝ) ≤ s) (h2 : s < n + t) (z : UnitAddCircle) :
    |ordinate α z s| ≤ C + t + 1 := by
  have hs0 : (0 : ℝ) ≤ s := le_trans (Nat.cast_nonneg n) h1
  have hnm : n ≤ ⌊s⌋₊ := Nat.le_floor h1
  have hm_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have e1 := ordinate_sub_sum α z s hs0
  have e2 : |∑ k ∈ Finset.range ⌊s⌋₊, step (z + (((k : ℝ) * α) : UnitAddCircle))
        - ∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle))|
        ≤ (⌊s⌋₊ : ℝ) - n := by
    rw [← Finset.sum_Ico_eq_sub _ hnm]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun k _ => abs_step_le _)) ?_
    simp [Nat.cast_sub hnm]
  have e3 := hn z
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem small (α : ℝ)
    (hA : ∃ C : ℝ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ z : UnitAddCircle,
          |∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ C)
    (a : ℕ → ℝ) (ha : ∀ N, 0 < a N) (hlim : Tendsto a atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, ∀ z : UnitAddCircle, |ordinate α z ((N : ℝ) * t) / a N| ≤ ε := by
  obtain ⟨C, hC⟩ := hA
  have hfreq : ∃ᶠ N : ℕ in atTop, ∀ z : UnitAddCircle,
      |ordinate α z ((N : ℝ) * t)| ≤ C + t + 1 := by
    rw [frequently_atTop]
    intro M
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      refine ⟨M, le_refl M, fun z => ?_⟩
      obtain ⟨n, -, hn⟩ := hC 0
      have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hn z)
      have h0' : ordinate α z ((M : ℝ) * 0) = 0 := by
        unfold ordinate
        simp
      rw [h0', abs_zero]
      linarith
    · obtain ⟨n, hnM, hn⟩ := hC ⌈(M : ℝ) * t⌉₊
      have hMn : (M : ℝ) * t ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hnM)
      have hN1 : (n : ℝ) / t ≤ (⌈(n : ℝ) / t⌉₊ : ℝ) := Nat.le_ceil _
      have hN2 : (⌈(n : ℝ) / t⌉₊ : ℝ) < (n : ℝ) / t + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) ht)
      have hNt1 : (n : ℝ) ≤ (⌈(n : ℝ) / t⌉₊ : ℝ) * t := by
        rwa [div_le_iff₀ hpos] at hN1
      have hNt2 : (⌈(n : ℝ) / t⌉₊ : ℝ) * t < n + t := by
        have h := mul_lt_mul_of_pos_right hN2 hpos
        have e : ((n : ℝ) / t + 1) * t = n + t := by
          field_simp
        linarith
      refine ⟨⌈(n : ℝ) / t⌉₊, ?_, fun z => ?_⟩
      · have h2 : (M : ℝ) ≤ (n : ℝ) / t := by
          rw [le_div_iff₀ hpos]
          exact hMn
        have h3 : (M : ℝ) ≤ (⌈(n : ℝ) / t⌉₊ : ℝ) := le_trans h2 hN1
        exact_mod_cast h3
      · exact ordinate_bound α C n hn _ t hNt1 hNt2 z
  have hev : ∀ᶠ N : ℕ in atTop, (C + t + 1) / ε ≤ a N := hlim.eventually_ge_atTop _
  refine (hfreq.and_eventually hev).mono ?_
  rintro N ⟨h1, h2⟩ z
  rw [abs_div, abs_of_pos (ha N), div_le_iff₀ (ha N)]
  have h3 : C + t + 1 ≤ ε * a N := by
    rw [div_le_iff₀ hε] at h2
    linarith
  exact le_trans (h1 z) h3

theorem exists_test (t : Set.Ici (0 : ℝ)) :
    ∃ φ : BoundedContinuousFunction C(Set.Ici (0 : ℝ), ℝ) ℝ, ∀ f : C(Set.Ici (0 : ℝ), ℝ), φ f = min |f t| 1 := by
  have hcont : Continuous (fun f : C(Set.Ici (0 : ℝ), ℝ) => min |f t| 1) :=
    (continuous_abs.comp (continuous_eval_const t)).min continuous_const
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f : C(Set.Ici (0 : ℝ), ℝ) => min |f t| 1) hcont 1 ?_, fun f => rfl⟩
  intro f
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
  exact min_le_right _ _

theorem ae_eval_zero
    [MeasurableSpace C(Set.Ici (0 : ℝ), ℝ)] [BorelSpace C(Set.Ici (0 : ℝ), ℝ)]
    [IsProbabilityMeasure (volume : Measure UnitAddCircle)]
    (B : ℕ → UnitAddCircle → C(Set.Ici (0 : ℝ), ℝ))
    (hB : ∀ N, Measurable (B N))
    (hsmall : ∀ (t : Set.Ici (0 : ℝ)) (ε : ℝ), 0 < ε →
      ∃ᶠ N : ℕ in atTop, ∀ z : UnitAddCircle, |B N z t| ≤ ε)
    (μ : ProbabilityMeasure C(Set.Ici (0 : ℝ), ℝ))
    (hμ : Tendsto
      (fun N ↦ ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure UnitAddCircle)
        (hB N).aemeasurable)
      atTop (𝓝 μ))
    (t : Set.Ici (0 : ℝ)) :
    ∀ᵐ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)), f t = 0 := by
  obtain ⟨φ, hφ⟩ := exists_test t
  have hnn : ∀ f, 0 ≤ φ f := fun f => by
    rw [hφ]
    exact le_min (abs_nonneg _) zero_le_one
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) φ
  have hle : ∀ ε : ℝ, 0 < ε → ∫ f, φ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)) ≤ ε := by
    intro ε hε
    refine isClosed_Iic.mem_of_frequently_of_tendsto ?_ hlim
    refine (hsmall t ε hε).mono ?_
    intro N hN
    change ∫ f, φ f ∂(Measure.map (B N) (volume : Measure UnitAddCircle)) ≤ ε
    rw [integral_map (hB N).aemeasurable φ.continuous.aestronglyMeasurable]
    have hb : ‖∫ z, φ (B N z) ∂(volume : Measure UnitAddCircle)‖
        ≤ ε * (volume : Measure UnitAddCircle).real univ := by
      refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun z => ?_))
      rw [hφ, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact le_trans (min_le_left _ _) (hN z)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at hb
    exact le_trans (le_abs_self _) hb
  have h0 : 0 ≤ ∫ f, φ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)) := integral_nonneg hnn
  have hzero : ∫ f, φ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)) = 0 := by
    refine le_antisymm ?_ h0
    by_contra hcon
    have hpos := not_le.mp hcon
    have := hle _ (half_pos hpos)
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn (φ.integrable _)).mp hzero
  filter_upwards [hae] with f hf
  have hf' : min |f t| 1 = 0 := by
    rw [← hφ]
    exact hf
  rcases min_choice |f t| 1 with h | h
  · rw [h] at hf'
    exact abs_eq_zero.mp hf'
  · rw [h] at hf'
    exact absurd hf' one_ne_zero

theorem core
    [MeasurableSpace C(Set.Ici (0 : ℝ), ℝ)] [BorelSpace C(Set.Ici (0 : ℝ), ℝ)]
    [IsProbabilityMeasure (volume : Measure UnitAddCircle)]
    (B : ℕ → UnitAddCircle → C(Set.Ici (0 : ℝ), ℝ))
    (hB : ∀ N, Measurable (B N))
    (hsmall : ∀ (t : Set.Ici (0 : ℝ)) (ε : ℝ), 0 < ε →
      ∃ᶠ N : ℕ in atTop, ∀ z : UnitAddCircle, |B N z t| ≤ ε)
    (μ : ProbabilityMeasure C(Set.Ici (0 : ℝ), ℝ))
    (hμ : Tendsto
      (fun N ↦ ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure UnitAddCircle)
        (hB N).aemeasurable)
      atTop (𝓝 μ)) :
    (μ : Measure C(Set.Ici (0 : ℝ), ℝ)) = Measure.dirac (0 : C(Set.Ici (0 : ℝ), ℝ)) := by
  have hall : ∀ᵐ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)),
      ∀ n : ℕ, f (TopologicalSpace.denseSeq (Set.Ici (0 : ℝ)) n) = 0 :=
    ae_all_iff.mpr (fun n => ae_eval_zero B hB hsmall μ hμ _)
  have hae : ∀ᵐ f ∂(μ : Measure C(Set.Ici (0 : ℝ), ℝ)), f = 0 := by
    filter_upwards [hall] with f hf
    have hfun : (f : Set.Ici (0 : ℝ) → ℝ) = fun _ => (0 : ℝ) := by
      refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq _) f.continuous
        continuous_const ?_
      rintro _ ⟨n, rfl⟩
      exact hf n
    exact ContinuousMap.ext (fun x => by rw [hfun]; rfl)
  calc (μ : Measure C(Set.Ici (0 : ℝ), ℝ))
      = Measure.map id (μ : Measure C(Set.Ici (0 : ℝ), ℝ)) := Measure.map_id.symm
    _ = Measure.map (fun _ => (0 : C(Set.Ici (0 : ℝ), ℝ)))
          (μ : Measure C(Set.Ici (0 : ℝ), ℝ)) := Measure.map_congr hae
    _ = Measure.dirac (0 : C(Set.Ici (0 : ℝ), ℝ)) := by
      rw [Measure.map_const, measure_univ, one_smul]

theorem finish
    (hA : ∀ α : ℝ, Irrational α → ∃ C : ℝ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ z : UnitAddCircle,
          |∑ k ∈ Finset.range n, step (z + (((k : ℝ) * α) : UnitAddCircle))| ≤ C)
    (hB : ∀ (α : ℝ) (a : ℕ → ℝ), ∃ B : ℕ → UnitAddCircle → C(Set.Ici (0 : ℝ), ℝ),
        (∀ N, @Measurable UnitAddCircle C(Set.Ici (0 : ℝ), ℝ) _ (borel C(Set.Ici (0 : ℝ), ℝ)) (B N)) ∧
        ∀ (N : ℕ) (z : UnitAddCircle) (t : Set.Ici (0 : ℝ)),
          B N z t = ordinate α z ((N : ℝ) * (t : ℝ)) / a N) :
    type_of% @OMA.S_mo_191486.main := by
  intro α hα a ha hlim
  obtain ⟨B, hBm, hBf⟩ := hB α a
  refine ⟨B, hBm, hBf, ?_⟩
  intro μ hμ
  refine @core (borel _) (@BorelSpace.mk _ _ (borel _) rfl) ⟨UnitAddCircle.measure_univ⟩
    B hBm ?_ μ hμ
  intro t ε hε
  have h := small α (hA α hα) a ha hlim (t : ℝ) t.2 ε hε
  refine h.mono ?_
  intro N hN z
  rw [hBf N z t]
  exact hN z

end LabC

namespace LabA

/-- The statement: the bounded sums at good denominators, the measurable path-valued family, and the
limit argument put together. -/
theorem result : type_of% @OMA.S_mo_191486.main :=
  LabC.finish (fun α hα => LabA.dk LabD.floor_sum α hα) LabB.exists_B

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_191486.main := LabA.result
