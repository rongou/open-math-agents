import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Middle-coordinate descent for `u < v` with good heptagonal coordinate (`OeisA287616...H1.R1.H1`)

When `15 u^2 + 5 v^2 + 3 w^2 = 120 n + 23` is primitive with `u, v, w` odd, `w % 10 = 1`,
`v % 6 ≠ 1`, `¬ (v % 6 = 5 ∧ (u % 4 ≠ v % 4 ∨ 3 * u < v))`, and `u < v`, we have
`v % 6 = 5`, `u % 4 = v % 4`, and `v ≤ 3 * u`. The rational isometry
`(x, y, z) = ((u + v) / 2, (3 * u - v) / 2, w)` preserves the quadratic form, primitivity,
all-odd parity, and `w % 10 = 1`, keeps the defect score at most `6`, and strictly lowers
`x + y + w = 2 * u + w < u + v + w`.
-/

open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score
  OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.rank
  from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n u v w ⟨hq, hp, hu2, hv2, hw2, hw10, hv6, hnot⟩ huv
  have hv3 : v % 3 ≠ 0 := by
    intro h3
    have hm : (5 * v ^ 2) % 3 = 2 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, h3] at hm
    norm_num at hm
  have hv6_5 : v % 6 = 5 := by omega
  have hu4 : u % 4 = v % 4 := by
    by_contra h
    exact hnot ⟨hv6_5, Or.inl h⟩
  have hv3u : v ≤ 3 * u := by
    by_contra h
    exact hnot ⟨hv6_5, Or.inr (by omega)⟩
  let x : ℕ := (u + v) / 2
  let y : ℕ := (3 * u - v) / 2
  have hx2 : 2 * x = u + v := by dsimp [x]; omega
  have hy2 : 2 * y + v = 3 * u := by dsimp [y]; omega
  have hx_odd : x % 2 = 1 := by dsimp [x]; omega
  have hy_odd : y % 2 = 1 := by dsimp [y]; omega
  have hq' : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 := by
    zify at hq hx2 hy2 ⊢
    nlinarith only [hq,
      show 15 * (2 * (x : ℤ) + u + v) * (2 * x - (u + v)) = 0 by
        rw [sub_eq_zero.mpr hx2, mul_zero],
      show 5 * (2 * (y : ℤ) + 3 * u - v) * (2 * y + v - 3 * u) = 0 by
        rw [sub_eq_zero.mpr hy2, mul_zero]]
  have hp' : x.gcd (y.gcd w) = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
    intro p hp_prime hpd
    have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpyw : p ∣ y.gcd w := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpy : p ∣ y := hpyw.trans (Nat.gcd_dvd_left _ _)
    have hpw : p ∣ w := hpyw.trans (Nat.gcd_dvd_right _ _)
    have hp_not_dvd_2 : ¬ p ∣ 2 := by
      intro h2
      have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2
      subst hpeq
      omega
    have hpu : p ∣ u := by
      have h2u : p ∣ 2 * u := by
        rw [show 2 * u = x + y by omega]
        exact dvd_add hpx hpy
      exact (hp_prime.dvd_mul.mp h2u).resolve_left hp_not_dvd_2
    have hpv : p ∣ v := by
      have h2v : p ∣ 2 * v := by
        have hsum : p ∣ 2 * v + y := by
          rw [show 2 * v + y = 3 * x by omega]
          exact dvd_mul_of_dvd_right hpx 3
        exact (Nat.dvd_add_left hpy).mp hsum
      exact (hp_prime.dvd_mul.mp h2v).resolve_left hp_not_dvd_2
    exact hp_prime.not_dvd_one (hp ▸ Nat.dvd_gcd hpu (Nat.dvd_gcd hpv hpw))
  refine ⟨x, y, w, hq', hp', ?_⟩
  have hsu : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score u v w = 6 := by
    unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score
    simp [hu2, hv2, hw2, hw10, hv6, hu4]
  have hsx : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score x y w ≤ 6 := by
    unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score
    simp only [hx_odd, hy_odd, hw2, hw10, true_and, and_true, if_true]
    split_ifs <;> omega
  have hmul :
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score x y w * (3 * (120 * n + 23) + 1) ≤
      OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score u v w * (3 * (120 * n + 23) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.rank
  omega
