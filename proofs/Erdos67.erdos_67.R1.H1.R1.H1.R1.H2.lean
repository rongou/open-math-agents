import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026.
Original proof for the minor arcs step, by a finite-prime Katai argument.
-/

/-! Finite prime divisor variance for the qualitative minor arc argument. -/

open Finset

namespace OMA.MinorArcAux

noncomputable def primeMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

def primeCount (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0

lemma primeMass_nonneg (P : Finset ℕ) : 0 ≤ primeMass P := by
  exact Finset.sum_nonneg fun p _ => by positivity

lemma divisorIndicator_sum (N p : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, if p ∣ n then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]

lemma cast_div_lower (N p : ℕ) : (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
  have h := Nat.sub_one_lt_floor ((N : ℝ) / p)
  rw [Nat.floor_div_eq_div] at h
  exact h.le

lemma primeCount_sum_lower (P : Finset ℕ) (N : ℕ) :
    (N : ℝ) * primeMass P - P.card ≤ ∑ n ∈ Finset.Icc 1 N, primeCount P n := by
  unfold primeCount primeMass
  rw [Finset.sum_comm]
  simp_rw [divisorIndicator_sum]
  calc
    (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / p) - P.card =
        ∑ p ∈ P, ((N : ℝ) / p - 1) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one_div]
    _ ≤ ∑ p ∈ P, ((N / p : ℕ) : ℝ) :=
      Finset.sum_le_sum fun p _ => cast_div_lower N p

lemma indicator_pair_bound (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Finset.Icc 1 N,
      (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0)) ≤
      (N : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) +
        if p = q then (N : ℝ) / p else 0 := by
  by_cases h : p = q
  · subst q
    have heq : ∀ n : ℕ,
        (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then (1 : ℝ) else 0) =
          if p ∣ n then (1 : ℝ) else 0 := by
      intro n
      split_ifs <;> norm_num
    simp_rw [heq]
    rw [divisorIndicator_sum]
    simp only [ite_true]
    have hb : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have hpos : 0 ≤ (N : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / p) := by positivity
    linarith
  · have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 h
    have heq : ∀ n : ℕ,
        (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) =
          if p * q ∣ n then (1 : ℝ) else 0 := by
      intro n
      have hd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun hn => ⟨dvd_trans (dvd_mul_right p q) hn, dvd_trans (dvd_mul_left q p) hn⟩,
          fun hn => hc.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [hpn, hqn, hd]
    simp_rw [heq]
    rw [divisorIndicator_sum, if_neg h, add_zero]
    calc
      ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / (p * q : ℕ) := Nat.cast_div_le
      _ = (N : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) := by
        push_cast
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

lemma primeCount_second_moment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, primeCount P n ^ 2) ≤
      (N : ℝ) * (primeMass P ^ 2 + primeMass P) := by
  have hexp : ∀ n : ℕ, primeCount P n ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P,
        (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) := by
    intro n
    rw [primeCount, pow_two, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 N)]
  calc
    (∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.Icc 1 N,
        (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0)) ≤
        ∑ p ∈ P, ∑ q ∈ P,
          ((N : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q) +
            if p = q then (N : ℝ) / p else 0) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq => indicator_pair_bound N p q (hP p hp) (hP q hq)
    _ = (N : ℝ) * (primeMass P ^ 2 + primeMass P) := by
      simp_rw [Finset.sum_add_distrib]
      have hd : ∀ p ∈ P, (∑ q ∈ P, if p = q then (N : ℝ) / p else 0) = (N : ℝ) / p := by
        intro p hp
        simp [hp]
      rw [Finset.sum_congr rfl (fun p hp => hd p hp)]
      have hmain : (∑ p ∈ P, ∑ q ∈ P,
          (N : ℝ) * ((1 : ℝ) / p) * ((1 : ℝ) / q)) =
          (N : ℝ) * primeMass P ^ 2 := by
        rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
        unfold primeMass
        ring
      have hlinear : (∑ p ∈ P, (N : ℝ) / p) = (N : ℝ) * primeMass P := by
        unfold primeMass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hmain, hlinear]
      ring

lemma primeCount_variance (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (primeCount P n - primeMass P) ^ 2) ≤
      (N : ℝ) * primeMass P + 2 * primeMass P * P.card := by
  have h1 := primeCount_sum_lower P N
  have h2 := primeCount_second_moment P hP N
  have hA := primeMass_nonneg P
  have hexp : (∑ n ∈ Finset.Icc 1 N, (primeCount P n - primeMass P) ^ 2) =
      (∑ n ∈ Finset.Icc 1 N, primeCount P n ^ 2) -
      2 * primeMass P * (∑ n ∈ Finset.Icc 1 N, primeCount P n) +
      (N : ℝ) * primeMass P ^ 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hexp]
  nlinarith [mul_nonneg hA
    (sub_nonneg.mpr h1)]

end OMA.MinorArcAux

open Finset

namespace OMA.MinorArcAux

lemma geometric_norm_bound (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ k ∈ range n, z ^ k‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

lemma geometric_norm_le (z : ℂ) (hz : ‖z‖ = 1) (η : ℝ) (hη : 0 < η)
    (hsep : η ≤ ‖z - 1‖) (n : ℕ) :
    ‖∑ k ∈ range n, z ^ k‖ ≤ 2 / η := by
  apply (le_div_iff₀ hη).2
  calc ‖∑ k ∈ range n, z ^ k‖ * η ≤ ‖∑ k ∈ range n, z ^ k‖ * ‖z - 1‖ := by gcongr
    _ ≤ 2 := geometric_norm_bound z hz n

lemma abel_norm_bound (z : ℂ) (hz : ‖z‖ = 1) (η L : ℝ) (hη : 0 < η)
    (hL : 0 ≤ L) (hsep : η ≤ ‖z - 1‖) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hinc : ∀ n, ‖c (n + 1) - c n‖ ≤ L) (n : ℕ) :
    ‖∑ k ∈ range n, c k * z ^ k‖ ≤ (2 / η) * (1 + n * L) := by
  have he := Finset.sum_range_by_parts c (fun k => z ^ k) n
  simp only [smul_eq_mul] at he
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hfirst : ‖c (n - 1) * ∑ k ∈ range n, z ^ k‖ ≤ 2 / η := by
    rw [norm_mul]
    calc _ ≤ 1 * (2 / η) := by
          exact mul_le_mul (hc _) (geometric_norm_le z hz η hη hsep n)
            (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hsecond : ‖∑ k ∈ range (n - 1), (c (k + 1) - c k) * ∑ j ∈ range (k + 1), z ^ j‖
      ≤ (n : ℝ) * (L * (2 / η)) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ range (n - 1), L * (2 / η) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul]
          exact mul_le_mul (hinc k) (geometric_norm_le z hz η hη hsep (k + 1))
            (norm_nonneg _) hL
      _ ≤ (n : ℝ) * (L * (2 / η)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          gcongr
          exact_mod_cast Nat.sub_le n 1
  linarith

lemma exponential_norm_lower (x : ℝ) :
    4 * |x - (round x : ℝ)| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * x) - 1‖ := by
  let k := round x
  have hk : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have he : Complex.exp (2 * Real.pi * Complex.I * x) =
      Complex.exp (Complex.I * ((2 * Real.pi * (x - (k : ℝ)) : ℝ) : ℂ)) := by
    have hs : (2 * Real.pi * Complex.I * (x : ℂ)) =
        Complex.I * ((2 * Real.pi * (x - (k : ℝ)) : ℝ) : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hs, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : |Real.pi * (x - (k : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin harg
  rw [show 2 * Real.pi * (x - (k : ℝ)) / 2 = Real.pi * (x - (k : ℝ)) by ring]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [abs_mul, abs_of_pos hpi] at hs
  have hh : 2 / Real.pi * (Real.pi * |x - (k : ℝ)|) = 2 * |x - (k : ℝ)| := by field_simp
  rw [hh] at hs
  change 4 * |x - (k : ℝ)| ≤ _
  linarith

lemma exponential_separation (α : ℝ) (a d : ℤ) (q : ℕ)
    (hcop : Int.gcd a q = 1) (hd : d ≠ 0) (hlarge : 2 * d.natAbs ≤ q)
    (hα : |(q : ℝ) * α - a| ≤ 1 / q) :
    2 / (q : ℝ) ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (α * d : ℝ)) - 1‖ := by
  have hdpos : 0 < d.natAbs := Int.natAbs_pos.2 hd
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let k : ℤ := round (α * (d : ℝ))
  have hne : d * a - k * (q : ℤ) ≠ 0 := by
    intro he
    have hqd : (q : ℤ) ∣ d * a := by
      refine ⟨k, ?_⟩
      linarith
    have hdd : (q : ℤ) ∣ d :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hqd (by simpa [Int.gcd_comm] using hcop)
    have hle := Int.natAbs_le_of_dvd_ne_zero hdd hd
    simp only [Int.natAbs_natCast] at hle
    omega
  have hone : (1 : ℝ) ≤ |(d : ℝ) * a - k * q| := by
    exact_mod_cast Int.one_le_abs hne
  have hdq : |(d : ℝ)| ≤ (q : ℝ) / 2 := by
    have hh : 2 * (d.natAbs : ℝ) ≤ q := by exact_mod_cast hlarge
    have hdabs : (d.natAbs : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hdabs] at hh
    linarith
  have herr : |(d : ℝ)| * |(q : ℝ) * α - a| ≤ 1 / 2 := by
    calc _ ≤ ((q : ℝ) / 2) * (1 / q) := by gcongr
      _ = 1 / 2 := by field_simp
  have heq : (d : ℝ) * a - k * q =
      (q : ℝ) * (α * d - k) - d * (q * α - a) := by ring
  have htri : |(d : ℝ) * a - k * q| ≤
      (q : ℝ) * |α * d - k| + |(d : ℝ)| * |(q : ℝ) * α - a| := by
    rw [heq]
    calc _ ≤ |(q : ℝ) * (α * d - k)| + |(d : ℝ) * ((q : ℝ) * α - a)| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hqr]
  have hdist : 2 / (q : ℝ) ≤ 4 * |α * d - k| := by
    apply (div_le_iff₀ hqr).2
    nlinarith
  exact hdist.trans (exponential_norm_lower (α * d))

lemma step_variation (b : ℕ → ℂ) (L : ℝ) (hstep : ∀ n, ‖b (n + 1) - b n‖ ≤ L)
    (n k : ℕ) : ‖b (n + k) - b n‖ ≤ (k : ℝ) * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : b (n + (k + 1)) - b n = (b (n + k + 1) - b (n + k)) + (b (n + k) - b n) := by
      simp only [Nat.add_assoc]; ring
    rw [he]
    calc _ ≤ ‖b (n + k + 1) - b (n + k)‖ + ‖b (n + k) - b n‖ := norm_add_le _ _
      _ ≤ L + (k : ℝ) * L := add_le_add (hstep _) ih
      _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring

lemma product_step_variation (b : ℕ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hstep : ∀ n, ‖b (n + 1) - b n‖ ≤ L) (p r m : ℕ) :
    ‖b (p * (m + 1)) * star (b (r * (m + 1))) - b (p * m) * star (b (r * m))‖ ≤
      ((p : ℝ) + r) * L := by
  have he : b (p * (m + 1)) * star (b (r * (m + 1))) - b (p * m) * star (b (r * m)) =
      (b (p * (m + 1)) - b (p * m)) * star (b (r * (m + 1))) +
      b (p * m) * star (b (r * (m + 1)) - b (r * m)) := by rw [star_sub]; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  have hp := step_variation b L hstep (p * m) p
  have hr := step_variation b L hstep (r * m) r
  have hp : ‖b (p * (m + 1)) - b (p * m)‖ ≤ (p : ℝ) * L := by simpa [Nat.mul_add] using hp
  have hr : ‖b (r * (m + 1)) - b (r * m)‖ ≤ (r : ℝ) * L := by simpa [Nat.mul_add] using hr
  have h1 : ‖b (p * (m + 1)) - b (p * m)‖ * ‖b (r * (m + 1))‖ ≤ (p : ℝ) * L := by
    calc _ ≤ ((p : ℝ) * L) * 1 := mul_le_mul hp (hb _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h2 : ‖b (p * m)‖ * ‖b (r * (m + 1)) - b (r * m)‖ ≤ (r : ℝ) * L := by
    calc _ ≤ 1 * ((r : ℝ) * L) := mul_le_mul (hb _) hr (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  nlinarith

end OMA.MinorArcAux

open Finset

namespace OMA.MinorArcAux

lemma abel_Icc_norm_bound (z : ℂ) (hz : ‖z‖ = 1) (η L : ℝ) (hη : 0 < η)
    (hL : 0 ≤ L) (hsep : η ≤ ‖z - 1‖) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hinc : ∀ n, ‖c (n + 1) - c n‖ ≤ L) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, c k * z ^ k‖ ≤ (2 / η) * (1 + n * L) := by
  have hshift : (∑ m ∈ Icc 1 n, c m * z ^ m) =
      z * ∑ k ∈ range n, c (k + 1) * z ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun m : ℕ => m - 1) (fun k => k + 1)
    · intro m hm
      simp only [mem_Icc, mem_range] at hm ⊢
      omega
    · intro k hk
      simp only [mem_Icc, mem_range] at hk ⊢
      omega
    · intro m hm
      simp only [mem_Icc] at hm
      omega
    · intro k hk
      omega
    · intro m hm
      have hm1 := (mem_Icc.1 hm).1
      have he : m - 1 + 1 = m := by omega
      have hp : z ^ m = z ^ (m - 1) * z := by
        calc z ^ m = z ^ (m - 1 + 1) := congrArg (fun j => z ^ j) he.symm
          _ = _ := pow_succ z (m - 1)
      rw [hp, he]
      ring
  rw [hshift, norm_mul, hz, one_mul]
  exact abel_norm_bound z hz η L hη hL hsep (fun k => c (k + 1))
    (fun k => hc (k + 1)) (fun k => hinc (k + 1)) n

lemma smooth_phase_correlation (b : ℕ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hstep : ∀ n, ‖b (n + 1) - b n‖ ≤ L)
    (α : ℝ) (a : ℤ) (q N p r R : ℕ)
    (hcop : Int.gcd a q = 1) (hpr : p ≠ r) (hpR : p ≤ R) (hrR : r ≤ R)
    (hq : 2 * R ≤ q) (happrox : |(q : ℝ) * α - a| ≤ 1 / q) :
    ‖∑ m ∈ Icc 1 N,
      (Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) * b (p * m)) *
        star (Complex.exp (2 * Real.pi * Complex.I * α * ((r * m : ℕ) : ℂ)) * b (r * m))‖ ≤
      (q : ℝ) * (1 + 2 * (N : ℝ) * R * L) := by
  let d : ℤ := (p : ℤ) - r
  have hd : d ≠ 0 := by
    dsimp [d]
    intro he
    have : p = r := by exact_mod_cast sub_eq_zero.mp he
    exact hpr this
  have hdR : d.natAbs ≤ R := by
    simpa [d] using Int.natAbs_coe_sub_coe_le_of_le hpR hrR
  have hqpos : 0 < q := by
    have := Int.natAbs_pos.2 hd
    omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((α * d : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 * Real.pi * Complex.I * ((α * d : ℝ) : ℂ)) =
      (((2 * Real.pi * (α * d) : ℝ)) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsep : 2 / (q : ℝ) ≤ ‖z - 1‖ :=
    exponential_separation α a d q hcop hd (by omega) happrox
  let c : ℕ → ℂ := fun m => b (p * m) * star (b (r * m))
  have hc : ∀ m, ‖c m‖ ≤ 1 := by
    intro m
    simp only [c, norm_mul, norm_star]
    nlinarith [hb (p * m), hb (r * m), norm_nonneg (b (p * m)), norm_nonneg (b (r * m))]
  have hinc : ∀ m, ‖c (m + 1) - c m‖ ≤ 2 * (R : ℝ) * L := by
    intro m
    refine (product_step_variation b L hL hb hstep p r m).trans ?_
    have hp' : (p : ℝ) ≤ R := by exact_mod_cast hpR
    have hr' : (r : ℝ) ≤ R := by exact_mod_cast hrR
    have := mul_le_mul_of_nonneg_right (show (p : ℝ) + r ≤ 2 * R by linarith) hL
    exact this
  have hphase : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * α * ((r * m : ℕ) : ℂ))) = z ^ m := by
    intro m
    simp only [z, d, Complex.star_def]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  have he : (∑ m ∈ Icc 1 N,
      (Complex.exp (2 * Real.pi * Complex.I * α * ((p * m : ℕ) : ℂ)) * b (p * m)) *
        star (Complex.exp (2 * Real.pi * Complex.I * α * ((r * m : ℕ) : ℂ)) * b (r * m))) =
      ∑ m ∈ Icc 1 N, c m * z ^ m := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [star_mul', ← hphase m]
    dsimp [c]
    ring
  rw [he]
  have hh := abel_Icc_norm_bound z hz (2 / q) (2 * (R : ℝ) * L) (by positivity)
    (by positivity) hsep c hc hinc N
  have htwo : (2 : ℝ) / (2 / q) = q := by field_simp
  rw [htwo] at hh
  convert hh using 1 <;> ring

end OMA.MinorArcAux

open Finset

namespace OMA.MinorArcAux

lemma norm_sum_sq (s : Finset ℕ) (F : ℕ → ℂ) :
    ‖∑ n ∈ s, F n‖ ^ 2 ≤ s.card * ∑ n ∈ s, ‖F n‖ ^ 2 := by
  have h := norm_sum_le s F
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun n => ‖F n‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans h2

lemma norm_sq_eq_re_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_dilates (N p : ℕ) (hp : 0 < p) (F : ℕ → ℂ)
    (hs : ∀ n, N < n → F n = 0) :
    (∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), F n) =
      ∑ m ∈ Icc 1 N, F (p * m) := by
  have hshort : (∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), F n) =
      ∑ m ∈ Icc 1 (N / p), F (p * m) := by
    apply Finset.sum_nbij' (fun n : ℕ => n / p) (fun m : ℕ => p * m)
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
      have hn0 : n ≠ 0 := by omega
      have hle : p ≤ n := Nat.le_of_dvd hn.1.1 hn.2
      exact (Nat.le_div_iff_mul_le hp).2 (by simpa using hle)
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
      have := (Nat.le_div_iff_mul_le hp).1 hm.2
      nlinarith
    · intro n hn
      exact Nat.mul_div_cancel' (mem_filter.1 hn).2
    · intro m hm
      exact Nat.mul_div_cancel_left m hp
    · intro n hn
      rw [Nat.mul_div_cancel' (mem_filter.1 hn).2]
  rw [hshort]
  apply Finset.sum_subset
  · intro m hm
    exact mem_Icc.2 ⟨(mem_Icc.1 hm).1, (mem_Icc.1 hm).2.trans (Nat.div_le_self N p)⟩
  · intro m hm hnot
    apply hs
    have hbig : N / p < m := by
      simp only [mem_Icc] at hm hnot
      omega
    have h := (Nat.div_lt_iff_lt_mul hp).1 hbig
    nlinarith

lemma multiplicative_prime_weight (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (N : ℕ) (g a : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n)
    (hs : ∀ n, N < n → a n = 0) :
    (∑ n ∈ Icc 1 N, (primeCount P n : ℂ) * (g n * a n)) =
      ∑ m ∈ Icc 1 N, g m * ∑ p ∈ P, g p * a (p * m) := by
  unfold primeCount
  simp only [Complex.ofReal_sum, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he : ∀ p ∈ P,
      (∑ n ∈ Icc 1 N, (if p ∣ n then (1 : ℂ) else 0) * (g n * a n)) =
        ∑ m ∈ Icc 1 N, g m * (g p * a (p * m)) := by
    intro p hp
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    rw [sum_dilates N p (hP p hp).pos (fun n => g n * a n) (by intro n hn; rw [hs n hn, mul_zero])]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hmul]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]

lemma dilation_diagonal (N p : ℕ) (hp : 0 < p) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hs : ∀ n, N < n → a n = 0) :
    ‖∑ m ∈ Icc 1 N, a (p * m) * star (a (p * m))‖ ≤ (N : ℝ) / p := by
  simp_rw [mul_star_eq_norm_sq]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun m hm => sq_nonneg _)]
  have he : (∑ m ∈ Icc 1 N, ‖a (p * m)‖ ^ 2) =
      ∑ m ∈ Icc 1 (N / p), ‖a (p * m)‖ ^ 2 := by
    symm
    apply Finset.sum_subset
    · intro m hm
      exact mem_Icc.2 ⟨(mem_Icc.1 hm).1, (mem_Icc.1 hm).2.trans (Nat.div_le_self N p)⟩
    · intro m hm hnot
      have hbig : N / p < m := by
        simp only [mem_Icc] at hm hnot
        omega
      have hbig' : N < p * m := by
        have := (Nat.div_lt_iff_lt_mul hp).1 hbig
        nlinarith
      simp [hs _ hbig']
  rw [he]
  calc _ ≤ ∑ m ∈ Icc 1 (N / p), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        have hn := ha (p * m)
        nlinarith [norm_nonneg (a (p * m))]
    _ = ((N / p : ℕ) : ℝ) := by simp
    _ ≤ (N : ℝ) / p := Nat.cast_div_le

lemma prime_dilate_moment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ)
    (g a : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hs : ∀ n, N < n → a n = 0) (B : ℝ) (hB : 0 ≤ B)
    (hcorr : ∀ p ∈ P, ∀ r ∈ P, p ≠ r →
      ‖∑ m ∈ Icc 1 N, a (p * m) * star (a (r * m))‖ ≤ B) :
    (∑ m ∈ Icc 1 N, ‖∑ p ∈ P, g p * a (p * m)‖ ^ 2) ≤
      (N : ℝ) * primeMass P + (P.card : ℝ) ^ 2 * B := by
  have he : ∀ m,
      ‖∑ p ∈ P, g p * a (p * m)‖ ^ 2 =
        ∑ p ∈ P, ∑ r ∈ P,
          ((g p * star (g r)) * (a (p * m) * star (a (r * m)))).re := by
    intro m
    rw [norm_sq_eq_re_star, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [star_mul']
    congr 1
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Icc 1 N)]
  have hterm : ∀ p ∈ P, ∀ r ∈ P,
      (∑ m ∈ Icc 1 N,
        ((g p * star (g r)) * (a (p * m) * star (a (r * m)))).re) ≤
        (if p = r then (N : ℝ) / p else 0) + B := by
    intro p hp r hr
    rw [← Complex.re_sum, ← Finset.mul_sum]
    have hcoeff : ‖g p * star (g r)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      nlinarith [hg p, hg r, norm_nonneg (g p), norm_nonneg (g r)]
    have hh : ((g p * star (g r)) * ∑ m ∈ Icc 1 N, a (p * m) * star (a (r * m))).re ≤
        ‖∑ m ∈ Icc 1 N, a (p * m) * star (a (r * m))‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hcoeff
        (norm_nonneg (∑ m ∈ Icc 1 N, a (p * m) * star (a (r * m))))
    by_cases hpr : p = r
    · subst r
      simp only [ite_true]
      exact hh.trans ((dilation_diagonal N p (hP p hp).pos a ha hs).trans (by linarith))
    · simp only [if_neg hpr, zero_add]
      exact hh.trans (hcorr p hp r hr hpr)
  calc _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((if p = r then (N : ℝ) / p else 0) + B) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hterm p hp r hr
    _ = (N : ℝ) * primeMass P + (P.card : ℝ) ^ 2 * B := by
        simp_rw [Finset.sum_add_distrib]
        have hd : ∀ p ∈ P, (∑ r ∈ P, if p = r then (N : ℝ) / p else 0) = (N : ℝ) / p := by
          intro p hp
          simp [hp]
        rw [Finset.sum_congr rfl hd]
        simp only [Finset.sum_const, nsmul_eq_mul]
        unfold primeMass
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun p hp => by ring
        · ring

lemma katai_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ)
    (g a : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n)
    (hg : ∀ n, ‖g n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hs : ∀ n, N < n → a n = 0) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hcorr : ∀ p ∈ P, ∀ r ∈ P, p ≠ r →
      ‖∑ m ∈ Icc 1 N, a (p * m) * star (a (r * m))‖ ≤ B)
    (hN : 2 * P.card ≤ N) (hBA : (P.card : ℝ)^2 * B ≤ (N : ℝ) * primeMass P)
    (hA : 8 ≤ δ ^ 2 * primeMass P) :
    ‖∑ n ∈ Icc 1 N, g n * a n‖ ≤ δ * N := by
  let A := primeMass P
  have hA0 : 0 < A := by
    have hnon := primeMass_nonneg P
    dsimp [A]
    by_contra hc
    have hh : primeMass P = 0 := by linarith
    rw [hh, mul_zero] at hA
    norm_num at hA
  let S : ℂ := ∑ n ∈ Icc 1 N, g n * a n
  let T : ℂ := ∑ n ∈ Icc 1 N, (primeCount P n : ℂ) * (g n * a n)
  let E : ℂ := ∑ n ∈ Icc 1 N, ((A - primeCount P n : ℝ) : ℂ) * (g n * a n)
  have hrelation : (A : ℂ) * S = T + E := by
    dsimp [S, T, E]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    ring
  have hT : ‖T‖^2 ≤ 2 * (N : ℝ)^2 * A := by
    dsimp [T]
    rw [multiplicative_prime_weight P hP N g a hmul hs]
    refine (norm_sum_sq _ _).trans ?_
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hmom := prime_dilate_moment P hP N g a hg ha hs B hB hcorr
    have hterm : ∀ m ∈ Icc 1 N,
        ‖g m * ∑ p ∈ P, g p * a (p * m)‖^2 ≤ ‖∑ p ∈ P, g p * a (p * m)‖^2 := by
      intro m hm
      rw [norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      simpa using mul_le_mul_of_nonneg_right (hg m) (norm_nonneg (∑ p ∈ P, g p * a (p * m)))
    have hh := Finset.sum_le_sum hterm
    dsimp [A]
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sub_nonneg.mpr hh),
      mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sub_nonneg.mpr hmom),
      mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sub_nonneg.mpr hBA)]
  have hE : ‖E‖^2 ≤ 2 * (N : ℝ)^2 * A := by
    dsimp [E]
    refine (norm_sum_sq _ _).trans ?_
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hterm : ∀ n ∈ Icc 1 N,
        ‖((A - primeCount P n : ℝ) : ℂ) * (g n * a n)‖^2 ≤ (primeCount P n - A)^2 := by
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      have hga : ‖g n‖ * ‖a n‖ ≤ 1 := by
        nlinarith [hg n, ha n, norm_nonneg (g n), norm_nonneg (a n)]
      have hh : |A - primeCount P n| * (‖g n‖ * ‖a n‖) ≤ |A - primeCount P n| := by
        simpa using mul_le_mul_of_nonneg_left hga (abs_nonneg (A - primeCount P n))
      calc _ ≤ |A - primeCount P n|^2 := pow_le_pow_left₀ (by positivity) hh 2
        _ = (primeCount P n - A)^2 := by rw [sq_abs]; ring
    have hh := Finset.sum_le_sum hterm
    have hv := primeCount_variance P hP N
    have hNr : 2 * (P.card : ℝ) ≤ N := by exact_mod_cast hN
    have hnon : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    dsimp [A] at *
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hh),
      mul_nonneg hnon (sub_nonneg.mpr hv),
      mul_nonneg (mul_nonneg hnon hA0.le) (sub_nonneg.mpr hNr)]
  have hS : A * ‖S‖ ≤ ‖T‖ + ‖E‖ := by
    have hh := norm_add_le T E
    rw [← hrelation, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0] at hh
    exact hh
  have hSq : A^2 * ‖S‖^2 ≤ 8 * (N : ℝ)^2 * A := by
    have hss := pow_le_pow_left₀ (by positivity : 0 ≤ A * ‖S‖) hS 2
    nlinarith [sq_nonneg (‖T‖ - ‖E‖)]
  have hAr : 8 ≤ δ^2 * A := hA
  have hfinal : ‖S‖^2 ≤ (δ * N)^2 := by
    have hh : 8 * (N : ℝ)^2 * A ≤ (δ * N)^2 * A^2 := by
      have := mul_le_mul_of_nonneg_right hAr (by positivity : 0 ≤ (N : ℝ)^2 * A)
      nlinarith
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hA0)).1 (by nlinarith [hSq, hh])
  exact (sq_le_sq₀ (norm_nonneg S) (by positivity)).1 hfinal

end OMA.MinorArcAux

/-! Smooth dual weights for averaged short sums. -/

open Finset

namespace OMA.MinorArcAux

lemma shifted_Icc_sum (F : ℕ → ℂ) (n H : ℕ) :
    (∑ j ∈ Finset.Icc 1 H, F (n + j)) =
      ∑ m ∈ Finset.Icc (n + 1) (n + H), F m := by
  apply Finset.sum_nbij' (fun j : ℕ => n + j) (fun m : ℕ => m - n)
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro j _
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    omega
  · intro j _
    rfl

lemma sliding_sum_step_bound (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (H m : ℕ) (hH : 0 < H) :
    ‖(∑ n ∈ Finset.Ico (m + 1 - H) (m + 1), w n) -
      (∑ n ∈ Finset.Ico (m - H) m, w n)‖ ≤ 2 := by
  by_cases hHm : H ≤ m
  · have hmH : m - H < m := by omega
    have hlo : m + 1 - H = (m - H) + 1 := by omega
    rw [hlo, Finset.sum_Ico_succ_top (by omega : m - H + 1 ≤ m),
      Finset.sum_eq_sum_Ico_succ_bot hmH w]
    have heq : (∑ n ∈ Finset.Ico (m - H + 1) m, w n) + w m -
        (w (m - H) + ∑ n ∈ Finset.Ico (m - H + 1) m, w n) =
          w m - w (m - H) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hw m, hw (m - H)])
  · have h0 : m - H = 0 := by omega
    have h1 : m + 1 - H = 0 := by omega
    rw [h0, h1, Finset.sum_Ico_succ_top (Nat.zero_le m), add_sub_cancel_left]
    exact (hw m).trans (by norm_num)

lemma short_sum_smooth_dual (F : ℕ → ℂ) (H Y : ℕ) (hH : 0 < H) :
    ∃ b : ℕ → ℂ, b 0 = 0 ∧
      (∀ n, 2 * Y + H < n → b n = 0) ∧
      (∀ n, ‖b n‖ ≤ 1) ∧
      (∀ n, ‖b (n + 1) - b n‖ ≤ 2 / (H : ℝ)) ∧
      (∑ n ∈ Finset.Ico Y (2 * Y), ‖∑ j ∈ Finset.Icc 1 H, F (n + j)‖) =
        (H : ℝ) * ‖∑ m ∈ Finset.Icc 1 (2 * Y + H), F m * b m‖ := by
  classical
  choose c hc hceq using fun n : ℕ =>
    Complex.exists_norm_eq_mul_self (∑ j ∈ Finset.Icc 1 H, F (n + j))
  let T := Finset.Ico Y (2 * Y)
  let w : ℕ → ℂ := fun n => if n ∈ T then c n else 0
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ico (m - H) m, w n
  let b : ℕ → ℂ := fun m => (H : ℂ)⁻¹ * S m
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    dsimp [w]
    split_ifs <;> simp [hc]
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · simp [b, S]
  · intro m hm
    have hS : S m = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hnT : n ∉ T := by
        simp only [T, Finset.mem_Ico]
        omega
      simp [w, hnT]
    simp [b, hS]
  · intro m
    have hSc : ‖S m‖ ≤ ((Finset.Ico (m - H) m).card : ℝ) := by
      calc
        ‖S m‖ ≤ ∑ n ∈ Finset.Ico (m - H) m, ‖w n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (m - H) m, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hw n
        _ = _ := by simp
    have hcard : ((Finset.Ico (m - H) m).card : ℝ) ≤ H := by
      rw [Nat.card_Ico]
      exact_mod_cast (show m - (m - H) ≤ H by omega)
    change ‖(H : ℂ)⁻¹ * S m‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (H : ℝ)⁻¹ * ‖S m‖ ≤ (H : ℝ)⁻¹ * H := by gcongr; exact hSc.trans hcard
      _ = 1 := inv_mul_cancel₀ hHr.ne'
  · intro m
    change ‖(H : ℂ)⁻¹ * S (m + 1) - (H : ℂ)⁻¹ * S m‖ ≤ 2 / (H : ℝ)
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (H : ℝ)⁻¹ * ‖S (m + 1) - S m‖ ≤ (H : ℝ)⁻¹ * 2 := by
        gcongr
        exact sliding_sum_step_bound w hw H m hH
      _ = 2 / (H : ℝ) := by ring
  · have hSexpand : ∀ m : ℕ, S m =
        ∑ n ∈ T, if n < m ∧ m ≤ n + H then c n else 0 := by
      intro m
      change (∑ n ∈ Finset.Ico (m - H) m, if n ∈ T then c n else 0) = _
      rw [← Finset.sum_filter]
      have hset : (Finset.Ico (m - H) m).filter (fun n => n ∈ T) =
          T.filter (fun n => n < m ∧ m ≤ n + H) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ico, Nat.sub_le_iff_le_add]
        tauto
      rw [hset, Finset.sum_filter]
    have hinner : ∀ n ∈ T,
        (∑ m ∈ Finset.Icc 1 (2 * Y + H),
          if n < m ∧ m ≤ n + H then F m * c n else 0) =
            c n * (∑ j ∈ Finset.Icc 1 H, F (n + j)) := by
      intro n hn
      have hn' : Y ≤ n ∧ n < 2 * Y := by simpa [T] using hn
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 (2 * Y + H)).filter (fun m => n < m ∧ m ≤ n + H) =
          Finset.Icc (n + 1) (n + H) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hset, ← Finset.sum_mul, ← shifted_Icc_sum F n H]
      ring
    have hsum : (H : ℂ) * (∑ m ∈ Finset.Icc 1 (2 * Y + H), F m * b m) =
        ((∑ n ∈ T, ‖∑ j ∈ Finset.Icc 1 H, F (n + j)‖ : ℝ) : ℂ) := by
      calc
        (H : ℂ) * (∑ m ∈ Finset.Icc 1 (2 * Y + H), F m * b m) =
            ∑ m ∈ Finset.Icc 1 (2 * Y + H), F m * S m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [b]
          field_simp
        _ = ∑ m ∈ Finset.Icc 1 (2 * Y + H), ∑ n ∈ T,
            if n < m ∧ m ≤ n + H then F m * c n else 0 := by
          simp_rw [hSexpand, Finset.mul_sum, mul_ite, mul_zero]
        _ = ∑ n ∈ T, ∑ m ∈ Finset.Icc 1 (2 * Y + H),
            if n < m ∧ m ≤ n + H then F m * c n else 0 := Finset.sum_comm
        _ = ∑ n ∈ T, c n * (∑ j ∈ Finset.Icc 1 H, F (n + j)) :=
          Finset.sum_congr rfl hinner
        _ = ((∑ n ∈ T, ‖∑ j ∈ Finset.Icc 1 H, F (n + j)‖ : ℝ) : ℂ) := by
          simp_rw [← hceq]
          simp
    have hnorm := congrArg norm hsum
    have hnonneg : 0 ≤ ∑ n ∈ T, ‖∑ j ∈ Finset.Icc 1 H, F (n + j)‖ :=
      Finset.sum_nonneg fun n _ => norm_nonneg _
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg] at hnorm
    exact hnorm.symm

lemma phase_short_sum_norm (g : ℕ → ℂ) (α : ℝ) (n H : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 H, g (n + j) *
      Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ =
    ‖∑ j ∈ Finset.Icc 1 H, g (n + j) *
      Complex.exp (2 * Real.pi * Complex.I * α * ((n + j : ℕ) : ℂ))‖ := by
  have heq : (∑ j ∈ Finset.Icc 1 H, g (n + j) *
      Complex.exp (2 * Real.pi * Complex.I * α * ((n + j : ℕ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * α * (n : ℂ)) *
        (∑ j ∈ Finset.Icc 1 H, g (n + j) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, mul_add, Complex.exp_add]
    ring
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * α * (n : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * α * (n : ℂ) =
        (((2 * Real.pi * α * n : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [heq, norm_mul, hnorm, one_mul]

lemma short_exp_smooth_dual (g : ℕ → ℂ) (α : ℝ) (H Y : ℕ) (hH : 0 < H) :
    ∃ b : ℕ → ℂ, b 0 = 0 ∧
      (∀ n, 2 * Y + H < n → b n = 0) ∧
      (∀ n, ‖b n‖ ≤ 1) ∧
      (∀ n, ‖b (n + 1) - b n‖ ≤ 2 / (H : ℝ)) ∧
      (∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖) =
        (H : ℝ) * ‖∑ m ∈ Finset.Icc 1 (2 * Y + H),
          g m * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) * b m‖ := by
  obtain ⟨b, hb0, hbsupp, hbnorm, hbstep, heq⟩ :=
    short_sum_smooth_dual
      (fun m => g m * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))) H Y hH
  refine ⟨b, hb0, hbsupp, hbnorm, hbstep, ?_⟩
  rw [← heq]
  exact Finset.sum_congr rfl fun n _ => phase_short_sum_norm g α n H

end OMA.MinorArcAux

/-! Parameter choices for the qualitative minor arc estimate. -/

open Finset Filter

namespace OMA.MinorArcAux

lemma exists_primeMass_gt (L : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ L < primeMass P := by
  classical
  have hlarge : ∃ s : Finset Nat.Primes, L < ∑ p ∈ s, (1 : ℝ) / (p : ℕ) := by
    by_contra h
    have hbound : ∀ s : Finset Nat.Primes, (∑ p ∈ s, (1 : ℝ) / (p : ℕ)) ≤ L := by
      intro s
      exact le_of_not_gt (fun hs => h ⟨s, hs⟩)
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by positivity) hbound)
  obtain ⟨s, hs⟩ := hlarge
  refine ⟨s.image (fun p : Nat.Primes => (p : ℕ)), ?_, ?_⟩
  · intro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact r.property
  · unfold primeMass
    rw [Finset.sum_image]
    · exact hs
    · intro p _ q _ hpq
      exact Subtype.ext hpq

lemma log_three_halves_ge (x : ℝ) (hx : 1 ≤ x) : x ≤ x ^ (3 / 2 : ℝ) := by
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma minor_arc_scales (A : ℝ) (hA : 0 < A) (k R : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      0 < H ∧ 1 ≤ Real.log H ^ (3 / 2 : ℝ) ∧
      (2 * R : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) ∧
      8 * R * (k : ℝ) ^ 2 ≤ (Real.log H ^ (3 / 2 : ℝ)) * A ∧
      ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
        H ≤ Y ∧ 2 * k ≤ 2 * Y + H ∧
        2 * H * (k : ℝ) ^ 2 ≤ ((2 * Y + H : ℕ) : ℝ) * A := by
  let T : ℝ := max 1 (max (2 * R : ℝ) (8 * R * (k : ℝ) ^ 2 / A))
  have hevent : ∀ᶠ H : ℕ in atTop, T ≤ Real.log (H : ℝ) ∧ 1 ≤ H := by
    have hlog : ∀ᶠ x : ℝ in atTop, T ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop T)
    exact (tendsto_natCast_atTop_atTop.eventually hlog).and (eventually_ge_atTop 1)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hevent
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨hlog, hH1⟩ := hH₀ H hH
  have ht1 : 1 ≤ T := le_max_left _ _
  have htR : (2 * R : ℝ) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have htA : 8 * R * (k : ℝ) ^ 2 / A ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlog1 : 1 ≤ Real.log (H : ℝ) := ht1.trans hlog
  have hW := log_three_halves_ge _ hlog1
  refine ⟨hH1, hlog1.trans hW, htR.trans (hlog.trans hW), ?_, ?_⟩
  · exact (div_le_iff₀ hA).1 (htA.trans (hlog.trans hW))
  · let Y₀ := H + 2 * k + ⌈2 * (H : ℝ) * (k : ℝ) ^ 2 / A⌉₊ + 1
    refine ⟨Y₀, fun Y hY => ?_⟩
    have hHY : H ≤ Y := by dsimp [Y₀] at hY; omega
    have hkY : 2 * k ≤ Y := by dsimp [Y₀] at hY; omega
    have hceilY : ⌈2 * (H : ℝ) * (k : ℝ) ^ 2 / A⌉₊ ≤ Y := by
      dsimp [Y₀] at hY
      omega
    have hdivY : 2 * (H : ℝ) * (k : ℝ) ^ 2 / A ≤ Y := Nat.ceil_le.1 hceilY
    have hprodY : 2 * (H : ℝ) * (k : ℝ) ^ 2 ≤ (Y : ℝ) * A :=
      (div_le_iff₀ hA).1 hdivY
    refine ⟨hHY, by omega, ?_⟩
    calc
      2 * (H : ℝ) * (k : ℝ) ^ 2 ≤ (Y : ℝ) * A := hprodY
      _ ≤ ((2 * Y + H : ℕ) : ℝ) * A := by
        gcongr
        exact_mod_cast (show Y ≤ 2 * Y + H by omega)

lemma minor_arc_numeric_bound (A W H N k R q : ℝ)
    (hA : 0 < A) (hW : 0 < W) (hH : 0 < H) (hN : 0 ≤ N)
    (hk : 0 ≤ k) (hR : 0 ≤ R) (hq : 0 ≤ q) (hW1 : 1 ≤ W)
    (hqW : q ≤ H / W) (hlarge : 8 * R * k ^ 2 ≤ W * A)
    (hsize : 2 * H * k ^ 2 ≤ N * A) :
    k ^ 2 * (q * (1 + 4 * N * R / H)) ≤ N * A := by
  have hqH : q ≤ H := hqW.trans (div_le_self hH.le hW1)
  have hqmul : q * W ≤ H := (le_div_iff₀ hW).1 hqW
  have hratio : q / H ≤ 1 / W := by
    apply (div_le_div_iff₀ hH hW).2
    simpa using hqmul
  have hmain : 4 * N * R * k ^ 2 / W ≤ N * A / 2 := by
    apply (div_le_iff₀ hW).2
    have hh := mul_le_mul_of_nonneg_left hlarge hN
    nlinarith
  calc
    k ^ 2 * (q * (1 + 4 * N * R / H)) =
        k ^ 2 * q + (4 * N * R * k ^ 2) * (q / H) := by ring
    _ ≤ k ^ 2 * H + (4 * N * R * k ^ 2) * (1 / W) := by
      gcongr
    _ ≤ N * A / 2 + N * A / 2 := by
      apply add_le_add
      · nlinarith
      · simpa only [div_eq_mul_inv, one_mul] using hmain
    _ = N * A := by ring

end OMA.MinorArcAux

open Finset

namespace OMA.MinorArcAux

theorem minor_arc_theorem :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), Int.gcd a q = 1 →
        Real.log H ^ (3 / 2 : ℝ) < q → (q : ℝ) ≤ H / Real.log H ^ (3 / 2 : ℝ) →
        |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
        (∑ n ∈ Finset.Ico Y (2 * Y),
          ‖∑ j ∈ Finset.Icc 1 H, g (n + j) *
            Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖) ≤
          ε * H * Y := by
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, hP, hmass⟩ := exists_primeMass_gt (8 / δ ^ 2)
  have hApos : 0 < primeMass P := lt_trans (by positivity) hmass
  have hA : 8 ≤ δ ^ 2 * primeMass P := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hδ)).1 hmass
    nlinarith
  let R : ℕ := P.sup id
  have hpR : ∀ p ∈ P, p ≤ R := by
    intro p hp
    exact Finset.le_sup (f := id) hp
  obtain ⟨H₀, hH₀⟩ := minor_arc_scales (primeMass P) hApos P.card R
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨hHpos, hW1, hWR, hWA, Y₀, hY₀⟩ := hH₀ H hH
  refine ⟨Y₀, fun Y hY g _hg1 hmul hg α a q hcop hqlo hqhi happrox => ?_⟩
  obtain ⟨hHY, hNsize, hbig⟩ := hY₀ Y hY
  let N : ℕ := 2 * Y + H
  let W : ℝ := Real.log H ^ (3 / 2 : ℝ)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  have hqr : (0 : ℝ) < q := hWpos.trans hqlo
  have hqR : 2 * R ≤ q := by
    have hh : (2 * R : ℝ) ≤ q := hWR.trans hqlo.le
    exact_mod_cast hh
  have hqmul : (q : ℝ) * W ≤ H := (le_div_iff₀ hWpos).1 hqhi
  have hfrac : W / (H : ℝ) ≤ 1 / q := by
    apply (div_le_div_iff₀ hHr hqr).2
    simpa [mul_comm] using hqmul
  have happrox' : |(q : ℝ) * α - a| ≤ 1 / q := happrox.trans hfrac
  obtain ⟨b, _hb0, hbsupp, hb, hbstep, hdual⟩ := short_exp_smooth_dual g α H Y hHpos
  let u : ℕ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * α * (n : ℂ)) * b n
  have hphase : ∀ n : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * α * (n : ℂ))‖ = 1 := by
    intro n
    rw [show 2 * Real.pi * Complex.I * α * (n : ℂ) =
        (((2 * Real.pi * α * n : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu : ∀ n, ‖u n‖ ≤ 1 := by
    intro n
    dsimp [u]
    rw [norm_mul, hphase n, one_mul]
    exact hb n
  have husupp : ∀ n, N < n → u n = 0 := by
    intro n hn
    simp [u, hbsupp n hn]
  let B : ℝ := (q : ℝ) * (1 + 4 * (N : ℝ) * R / H)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcorr : ∀ p ∈ P, ∀ r ∈ P, p ≠ r →
      ‖∑ m ∈ Finset.Icc 1 N, u (p * m) * star (u (r * m))‖ ≤ B := by
    intro p hp r hr hpr
    have hh := smooth_phase_correlation b (2 / (H : ℝ)) (by positivity) hb hbstep
      α a q N p r R hcop hpr (hpR p hp) (hpR r hr) hqR happrox'
    change _ ≤ (q : ℝ) * (1 + 4 * (N : ℝ) * R / H)
    convert hh using 1 <;> ring
  have hBA : (P.card : ℝ) ^ 2 * B ≤ (N : ℝ) * primeMass P := by
    exact minor_arc_numeric_bound (primeMass P) W H N P.card R q
      hApos hWpos hHr (by positivity) (by positivity) (by positivity) (by positivity)
      hW1 hqhi hWA hbig
  have hK := katai_bound P hP N g u hmul hg hu husupp B δ hB hδ hcorr hNsize hBA hA
  have hK' : ‖∑ m ∈ Finset.Icc 1 N, g m *
      Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) * b m‖ ≤ δ * N := by
    simpa [u, mul_assoc] using hK
  have hNupper : (N : ℝ) ≤ 3 * Y := by
    dsimp [N]
    exact_mod_cast (show 2 * Y + H ≤ 3 * Y by omega)
  have hδN : δ * (N : ℝ) ≤ ε * Y := by
    calc
      δ * (N : ℝ) ≤ δ * (3 * Y) := mul_le_mul_of_nonneg_left hNupper hδ.le
      _ = ε * Y := by dsimp [δ]; ring
  calc
    (∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) *
          Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖) =
        (H : ℝ) * ‖∑ m ∈ Finset.Icc 1 N, g m *
          Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ)) * b m‖ := hdual
    _ ≤ (H : ℝ) * (δ * N) := mul_le_mul_of_nonneg_left hK' hHr.le
    _ ≤ (H : ℝ) * (ε * Y) := mul_le_mul_of_nonneg_left hδN hHr.le
    _ = ε * H * Y := by ring

end OMA.MinorArcAux

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1.H2 := by
  exact OMA.MinorArcAux.minor_arc_theorem
