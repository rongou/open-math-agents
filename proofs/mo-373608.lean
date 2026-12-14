import OMAStatements.S_mo_373608
import Mathlib

open Finset ArithmeticFunction OMA.S_mo_373608
open scoped ArithmeticFunction.sigma

lemma pH (n e : ℕ) (hn : n ≠ 0) (he : e ∣ n) : phiHat n e = √(J2 e) * σ 1 (n / e) / n := by
  rw [phiHat, ← Nat.sum_div_divisors, sum_congr rfl fun d hd => (?_ : phi (n / d) e =
    if d ∣ n / e then √(J2 e) / n * d else 0), ← sum_filter, sigma_one_apply,
    show n.divisors.filter (· ∣ n / e) = (n / e).divisors by
      ext d; simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, (Nat.div_pos (Nat.le_of_dvd (by omega) he) (Nat.pos_of_dvd_of_pos he (by omega))).ne'⟩, fun h => ⟨⟨h.1.trans (Nat.div_dvd_of_dvd he), hn⟩, h.1⟩⟩,
    ← mul_sum]
  · push_cast; field_simp
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdn; omega
  simp only [phi, Nat.dvd_div_iff_mul_dvd hdn, Nat.dvd_div_iff_mul_dvd he, mul_comm e d]
  split_ifs
  · rw [Nat.cast_div hdn (by exact_mod_cast hd0)]; field_simp
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_373608.main := by
  have z0 (e : ℕ) (he : ∀ k, e ≠ 2 ^ k) : OMA.S_mo_373608.zeta 2 e = 0 := by
    simp [OMA.S_mo_373608.zeta, phi, Nat.dvd_prime_pow Nat.prime_two, he]
  have z1 : OMA.S_mo_373608.zeta 2 1 = 4 / 3 := by
    rw [OMA.S_mo_373608.zeta]
    convert (hasSum_geometric_of_lt_one (r := (4:ℝ)⁻¹) (by norm_num) (by norm_num)).tsum_eq using 1
    · congr 1; ext l
      simp [phi, J2]
      rw [← mul_inv, ← mul_pow]; norm_num
    · norm_num
  have z2 : OMA.S_mo_373608.zeta 2 2 = √3 / 3 := by
    rw [OMA.S_mo_373608.zeta]
    convert (((hasSum_geometric_of_lt_one (r := (4:ℝ)⁻¹) (by norm_num) (by norm_num)).sub
      (hasSum_ite_eq 0 1)).mul_left √3).tsum_eq using 1
    · congr 1; ext (_|l)
      · simp [phi]
      · simp [phi, J2, Nat.Prime.primeFactors Nat.prime_two, pow_succ]
        norm_num
        field_simp
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]; ring
    · ring
  have hI (n : ℕ) (hn : n ≠ 0) : ip (phiHat n) (OMA.S_mo_373608.zeta 2) =
      ∑ e ∈ n.divisors, phiHat n e * OMA.S_mo_373608.zeta 2 e :=
    tsum_eq_sum fun e he => by
      rw [phiHat, sum_eq_zero fun d hd => by
        simp [phi]; exact fun h => absurd (Nat.mem_divisors.2 ⟨h.trans (Nat.dvd_of_mem_divisors hd), hn⟩) he,
        zero_mul]
  have t1 (n : ℕ) (hn : n ≠ 0) : phiHat n 1 * OMA.S_mo_373608.zeta 2 1 = 4 / 3 * σ 1 n / n := by
    rw [pH n 1 hn (one_dvd n), z1]; simp [J2]; ring
  have t2 (n : ℕ) (hn : n ≠ 0) (h2 : 2 ∣ n) :
      phiHat n 2 * OMA.S_mo_373608.zeta 2 2 = σ 1 (n / 2) / n := by
    rw [pH n 2 hn h2, z2]
    simp [J2, Nat.Prime.primeFactors Nat.prime_two]
    norm_num
    field_simp
    rw [Real.sq_sqrt (by norm_num)]; ring
  have sg (N : ℕ) (hN : N ≠ 0) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ N) : ∑ d ∈ s, d ≤ σ 1 N := by
    rw [sigma_one_apply]
    exact sum_le_sum_of_subset fun d hd => Nat.mem_divisors.2 ⟨hs d hd, hN⟩
  have ev (n : ℕ) (hn0 : 0 < n) (hn : Even n) : ip (phiHat n) (OMA.S_mo_373608.zeta 2) ≠ 8 / 3 := by
    obtain ⟨k, rfl⟩ := hn
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨r, rfl⟩
    · have hle := sum_le_sum_of_subset_of_nonneg (f := fun e => phiHat (j + j + (j + j)) e *
        OMA.S_mo_373608.zeta 2 e) (s := {1, 2}) (t := (j + j + (j + j)).divisors)
        (by intro e he; simp at he; rcases he with rfl | rfl <;> simp <;> omega) fun e _ _ =>
          mul_nonneg (sum_nonneg fun d _ => by unfold phi; split_ifs <;> positivity)
            (tsum_nonneg fun l => mul_nonneg (by positivity) (by unfold phi; split_ifs <;> positivity))
      rw [← hI _ (by omega), sum_pair (by norm_num), t1 _ (by omega), t2 _ (by omega) ⟨j + j, by ring⟩,
        show (j + j + (j + j)) / 2 = 2 * j by omega] at hle
      have g4 := sg (j + j + (j + j)) (by omega) {j, 2 * j, 4 * j} (by
        simp only [mem_insert, mem_singleton]; rintro d (rfl | rfl | rfl) <;>
          [exact ⟨4, by ring⟩; exact ⟨2, by ring⟩; exact ⟨1, by ring⟩])
      have g2 := sg (2 * j) (by omega) {2 * j} (by simp)
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at g4
      rw [sum_singleton] at g2
      have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have g4' : (7 * j : ℝ) ≤ σ 1 (j + j + (j + j)) := by exact_mod_cast (by omega : 7 * j ≤ σ 1 _)
      have g2' : (2 * j : ℝ) ≤ σ 1 (2 * j) := by exact_mod_cast g2
      intro h
      rw [h] at hle
      push_cast at hle
      rw [← add_div, div_le_iff₀ (by positivity)] at hle
      nlinarith
    have hn : 2 * r + 1 + (2 * r + 1) ≠ 0 := by omega
    rw [hI _ hn, sum_eq_add 1 2 (by norm_num) (fun e he ⟨h1, h2⟩ => by
        rw [z0 e ?_, mul_zero]
        rintro (_ | _ | j) rfl
        · exact h1 rfl
        · exact h2 rfl
        obtain ⟨c, hc⟩ := (pow_dvd_pow 2 (by omega : 2 ≤ j + 2)).trans (Nat.dvd_of_mem_divisors he)
        simp [pow_succ] at hc; omega) (by simp) (by simp; omega), t1 _ hn, t2 _ hn ⟨2 * r + 1, by ring⟩,
      show 2 * r + 1 + (2 * r + 1) = 2 * (2 * r + 1) by ring, Nat.mul_div_cancel_left _ (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.2 (odd_two_mul_add_one r))]
    intro h
    have : (0:ℝ) < 2 * r + 1 := by positivity
    push_cast at h
    field_simp at h
    have h' : 15 * σ 1 (2 * r + 1) = 16 * (2 * r + 1) := by
      rw [show σ 1 2 = 3 from rfl] at h; push_cast at h; exact_mod_cast (by linarith : (15 * σ 1 (2 * r + 1) : ℝ) = 16 * (2 * r + 1))
    obtain ⟨t, ht⟩ : 15 ∣ 2 * r + 1 := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 15 16)).1 ⟨_, h'.symm⟩
    have := sg (2 * r + 1) (by omega) {5 * t, 15 * t} (by simp [ht]; exact ⟨3, by ring⟩)
    rw [sum_insert (by simp; omega), sum_singleton] at this
    omega
  refine ⟨fun n hn0 => ?_, fun n hp he => ev n hp.2 he⟩
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn0, ← sigma_one_apply]
  rcases Nat.even_or_odd n with he | ho
  · simp [Nat.not_odd_iff_even.2 he, ev n hn0 he]
  rw [hI _ hn0.ne', sum_eq_single 1 (fun e he he1 => by
      rw [z0 e ?_, mul_zero]
      rintro (_ | k) rfl
      · exact he1 rfl
      · exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 ((dvd_pow_self 2 k.succ_ne_zero).trans
          (Nat.dvd_of_mem_divisors he))))
    (by simp; omega), t1 n hn0.ne']
  simp only [ho, true_and]
  have : (n : ℝ) ≠ 0 := by positivity
  constructor <;> intro h
  · field_simp at h; exact_mod_cast (by linarith : (σ 1 n : ℝ) = 2 * n)
  · rw [h]; push_cast; field_simp; ring
