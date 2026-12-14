import OMAReductions.R_oeis_a087707_R1_H2_R2_H1_R1

-- Reduction oeis-a087707.R1.H2.R2.H1.R1.H2.R1 of step oeis-a087707.R1.H2.R2.H1.R1.H2
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a087707
open OMA.R_oeis_a087707_R1 (iter_f iter_ge iter_periodic)

/- At the ninth ceiling iterate x, reuse the six-step table from R1.
Only 64 of 729 classes survive. For a surviving orbit the correction
digits in 3*x' = 5*x + d are all 1 or 2. Unrolling eliminates the
orbit from the remaining tail test: each binary word must eventually
fail a divisibility condition. The two sets index the first digit. -/

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200} : Finset ℕ) →
    n % 19683 ∉ ({17, 29, 110, 179, 746, 758, 767, 836,
      908, 917, 929, 1475, 1487, 1496, 1568, 1637,
      2204, 2216, 2225, 2294, 2366, 2387, 3023, 3026,
      3095, 3104, 3116, 3662, 3674, 3683, 3752, 3755,
      3824, 3845, 4481, 4484, 4562, 5132, 5141, 5210,
      5213, 5282, 5291, 5303, 5849, 5861, 5870, 5939,
      5942, 6020, 6590, 6599, 6671, 6749, 6761, 7307,
      7328, 7397, 7469, 7478, 7490, 8036, 8048, 8057,
      8129, 8207, 8219, 8765, 8786, 8927, 8948, 9494,
      9506, 9584, 9656, 9665, 9677, 10223, 10235, 10244,
      10316, 10385, 10406, 10952, 10964, 11042, 11114, 11123,
      11693, 11771, 11774, 11843, 11852, 11864, 12410, 12422,
      12431, 12500, 12503, 12572, 12581, 13151, 13229, 13232,
      13868, 13889, 13958, 13961, 14030, 14039, 14051, 14597,
      14609, 14618, 14687, 14690, 15326, 15347, 15419, 15488,
      15497, 15509, 16076, 16145, 16217, 16226, 16238, 16784,
      16796, 16805, 16877, 16946, 16955, 16967, 17534, 17603,
      17684, 17696, 18242, 18254, 18332, 18335, 18404, 18413,
      18425, 18971, 18983, 18992, 19061, 19064, 19142, 19154} : Finset ℕ) →
      let x := (fun k : ℕ => (5 * k + 2) / 3)^[9] n
      x % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
    373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
      ∀ d : ℕ → ℕ, (∀ i, d i = 1 ∨ d i = 2) →
        ∃ t : ℕ, ¬ 3 ^ t ∣ 5 ^ t * x +
          ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200} : Finset ℕ) →
    n % 19683 ∉ ({17, 29, 110, 179, 746, 758, 767, 836,
      908, 917, 929, 1475, 1487, 1496, 1568, 1637,
      2204, 2216, 2225, 2294, 2366, 2387, 3023, 3026,
      3095, 3104, 3116, 3662, 3674, 3683, 3752, 3755,
      3824, 3845, 4481, 4484, 4562, 5132, 5141, 5210,
      5213, 5282, 5291, 5303, 5849, 5861, 5870, 5939,
      5942, 6020, 6590, 6599, 6671, 6749, 6761, 7307,
      7328, 7397, 7469, 7478, 7490, 8036, 8048, 8057,
      8129, 8207, 8219, 8765, 8786, 8927, 8948, 9494,
      9506, 9584, 9656, 9665, 9677, 10223, 10235, 10244,
      10316, 10385, 10406, 10952, 10964, 11042, 11114, 11123,
      11693, 11771, 11774, 11843, 11852, 11864, 12410, 12422,
      12431, 12500, 12503, 12572, 12581, 13151, 13229, 13232,
      13868, 13889, 13958, 13961, 14030, 14039, 14051, 14597,
      14609, 14618, 14687, 14690, 15326, 15347, 15419, 15488,
      15497, 15509, 16076, 16145, 16217, 16226, 16238, 16784,
      16796, 16805, 16877, 16946, 16955, 16967, 17534, 17603,
      17684, 17696, 18242, 18254, 18332, 18335, 18404, 18413,
      18425, 18971, 18983, 18992, 19061, 19064, 19142, 19154} : Finset ℕ) →
      let x := (fun k : ℕ => (5 * k + 2) / 3)^[9] n
      x % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
    404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) →
      ∀ d : ℕ → ℕ, (∀ i, d i = 1 ∨ d i = 2) →
        ∃ t : ℕ, ¬ 3 ^ t ∣ 5 ^ t * x +
          ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i

lemma expansion (x d : ℕ → ℕ) (step : ∀ i, 3 * x (i+1) = 5 * x i + d i)
    (t : ℕ) : 5 ^ t * x 0 + (∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i)
      = 3 ^ t * x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have shift : (∑ i ∈ Finset.range t, 5 ^ (t + 1 - 1 - i) * 3 ^ i * d i) =
        5 * ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show t + 1 - 1 - i = t - 1 - i + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, shift, show t + 1 - 1 - t = 0 by omega,
      pow_zero, pow_succ, pow_succ]
    nlinarith only [congrArg (fun v : ℕ => 5 * v) ih,
      congrArg (fun v : ℕ => 3 ^ t * v) (step t)]

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn h729 h19683
  let g := fun k : ℕ => (5 * k + 2) / 3
  by_contra bad
  have avoid (j : ℕ) : ¬ 3 ∣ g^[j] n := by
    intro h3
    apply bad
    change 3 ∣ (fun k : ℕ => (5 * k + 2) / 3)^[j] n at h3
    obtain ⟨t, ht⟩ := h3
    have hge := iter_ge n j
    refine ⟨j + 1, ?_, ?_⟩
    · rw [iter_f, ht]
      have : (5 / 3 : ℚ) * ((3 * t : ℕ) : ℚ) = ((5 * t : ℕ) : ℚ) := by push_cast; ring
      rw [this, Rat.den_natCast]
    · rw [iter_f, ht]
      have h4 : n < 5 * t := by omega
      have h5 : (n : ℚ) < (5 * t : ℕ) := by exact_mod_cast h4
      push_cast at h5 ⊢
      linarith

  let x : ℕ → ℕ := fun i => g^[9+i] n
  let d : ℕ → ℕ := fun i => x i % 3
  have digits (i : ℕ) : d i = 1 ∨ d i = 2 := by
    have h : ¬ 3 ∣ x i := avoid (9+i)
    dsimp only [d]
    omega
  have step (i : ℕ) : 3 * x (i+1) = 5 * x i + d i := by
    have he : x (i+1) = g (x i) := Function.iterate_succ_apply' g (9+i) n
    rw [he]
    dsimp only [g, d]
    omega
  have allDvd (t : ℕ) : 3 ^ t ∣ 5 ^ t * x 0 +
      ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i :=
    ⟨x t, expansion x d step t⟩
  rcases OMA.R_oeis_a087707_R1.check (x 0 % 729) (Nat.mod_lt _ (by decide)) with
    ha | hb | ⟨j, hj, hdiv⟩
  · obtain ⟨t, ht⟩ := h1 n hn h729 h19683 ha d digits
    exact ht (allDvd t)
  · obtain ⟨t, ht⟩ := h2 n hn h729 h19683 hb d digits
    exact ht (allDvd t)
  · have hp := iter_periodic (x 0 / 729) (x 0 % 729) j (by omega)
    rw [Nat.div_add_mod] at hp
    apply avoid (j + 9)
    rw [Function.iterate_add_apply]
    change 3 ∣ (fun k : ℕ => (5 * k + 2) / 3)^[j] (x 0)
    rw [hp]
    have hpow : 3 ∣ 3 ^ (6 - j) := dvd_pow_self 3 (by omega)
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpow _) _) (Nat.dvd_of_mod_eq_zero hdiv)

end OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1
