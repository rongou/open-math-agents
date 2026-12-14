import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Put N = z⁵. Inverting v modulo N determines a representative t for
−u/v, necessarily a cube root of 2. This excludes several prime
divisors of z. Substituting u = N m − t v and dividing out N reduces
the remaining problem to binary cubic forms representing one.
-/
-- Source: reductions/BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H2.R1.lean
namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

private def form (N t c m v : ℤ) : ℤ :=
  N ^ 2 * m ^ 3 - 3 * N * t * m ^ 2 * v + 3 * t ^ 2 * m * v ^ 2 - c * v ^ 3

private theorem descend {u v N : ℤ} (hN : 0 < N) (hv : IsCoprime v N)
    (he : u ^ 3 + 2 * v ^ 3 = N) :
    ∃ t c m : ℤ, 0 ≤ t ∧ t < N ∧ t ^ 3 - 2 = N * c ∧
      u = N * m - t * v ∧ form N t c m v = 1 := by
  have hcop : IsCoprime N (v ^ 3) := hv.symm.pow_right
  obtain ⟨A, B, hab⟩ := hv
  let s := -u * A
  let t := s % N
  have hdiv : N ∣ u + t * v := by
    refine ⟨u * B - (s / N) * v, ?_⟩
    unfold t
    rw [Int.emod_def]
    unfold s
    linear_combination -u * hab
  obtain ⟨m, hm⟩ := hdiv
  have hroot : N ∣ t ^ 3 - 2 := by
    apply hcop.dvd_of_dvd_mul_right
    refine ⟨m * (u ^ 2 - u * t * v + (t * v) ^ 2) - 1, ?_⟩
    linear_combination (u ^ 2 - u * t * v + (t * v) ^ 2) * hm - he
  obtain ⟨c, hc⟩ := hroot
  have hu : u = N * m - t * v := eq_sub_iff_add_eq.mpr hm
  refine ⟨t, c, m, Int.emod_nonneg s hN.ne', Int.emod_lt_of_pos s hN, hc, hu, ?_⟩
  apply mul_left_cancel₀ hN.ne'
  rw [hu] at he
  unfold form
  linear_combination he + v ^ 3 * hc

private theorem obstruction {t : ℤ} {d : ℕ}
    (h : ∀ x : ZMod d, x ^ 3 ≠ 2) (hd : (d : ℤ) ∣ t ^ 3 - 2) : False := by
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hx
  exact h (t : ZMod d) (sub_eq_zero.mp hx)

/-- The fixed cubic Thue equation for z = 1. -/
def H1 : Prop :=
  ∀ u v : ℤ, u % 2 = 1 → v % 2 = 1 → u ^ 3 + 2 * v ^ 3 = 1 →
    u.natAbs = 1 ∧ v.natAbs = 1

/-- Binary cubic forms for the allowed roots of two at nontrivial fifth powers. -/
def H2 : Prop :=
  ∀ z : ℕ, 1 < z → z % 2 = 1 → ¬ 3 ∣ z → ¬ 7 ∣ z → ¬ 13 ∣ z → ¬ 19 ∣ z →
    let N := (z : ℤ) ^ 5
    ∀ t c m v : ℤ, 0 ≤ t → t < N → t ^ 3 - 2 = N * c →
      (N * m - t * v) % 2 = 1 → v % 2 = 1 → v.natAbs.Coprime z →
      (N * m - t * v + 2 * v) % 8 = (z : ℤ) % 8 →
      form N t c m v ≠ 1

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 u v z _ _ hz hn _ _ hvz hu hv hz2 h8 he
  by_cases hz1 : z = 1
  · subst z
    exact hn (h1 u v hu hv (by simpa using he))
  have hv' : IsCoprime v (z : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hvz
  obtain ⟨t, c, m, ht, htN, hc, hum, hf⟩ :=
    descend (N := (z : ℤ) ^ 5) (by positivity) hv'.pow_right he
  have hroot : (z : ℤ) ^ 5 ∣ t ^ 3 - 2 := ⟨c, hc⟩
  have h3 : ¬ 3 ∣ z := by
    intro h
    have hd : (3 : ℤ) ∣ (z : ℤ) := by exact_mod_cast h
    have hd9 : (9 : ℤ) ∣ (z : ℤ) ^ 5 :=
      (show (9 : ℤ) ∣ (z : ℤ) ^ 2 by
        rw [show (9 : ℤ) = 3 ^ 2 by norm_num]
        exact pow_dvd_pow_of_dvd hd 2).trans
        (pow_dvd_pow _ (by decide : 2 ≤ 5))
    exact obstruction (d := 9) (by decide) (hd9.trans hroot)
  have bad (d : ℕ) (hd : ∀ x : ZMod d, x ^ 3 ≠ 2) : ¬ d ∣ z := by
    intro h
    have hdz : (d : ℤ) ∣ (z : ℤ) := by exact_mod_cast h
    exact obstruction hd ((dvd_pow hdz (by decide : 5 ≠ 0)).trans hroot)
  rw [hum] at hu h8
  exact h2 z (by omega) hz2 h3 (bad 7 (by decide)) (bad 13 (by decide))
    (bad 19 (by decide)) t c m v ht htN hc hu hv hvz h8 hf

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
