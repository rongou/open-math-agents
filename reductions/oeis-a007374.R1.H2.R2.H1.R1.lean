import OMAReductions.R_oeis_a007374_R1_H2_R2
import Mathlib

/-!
Reduction `oeis-a007374.R1.H2.R2.H1.R1` of step `H1` of `oeis-a007374.R1.H2.R2`:
extending the totient-switching prime-square chain in the `4 ∥ x`, `9 ∥ x` branch (`13² ∣ x`, `3613² ∣ x`)
to force `79²..303493² ∣ x`, then splitting on `5 ∣ x` (which forces `5² ∣ x` and `11²..661² ∣ x`).
-/

namespace OMA.R_oeis_a007374_R1_H2_R2_H1_R1

/-- Subcase `5 ∤ x` with twelve forced prime squares `79², …, 303493² ∣ x`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x → ¬ 5 ∣ x →
    13 ^ 2 ∣ x → 3613 ^ 2 ∣ x →
    79 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 1093 ^ 2 ∣ x ∧ 3319 ^ 2 ∣ x ∧ 6163 ^ 2 ∣ x ∧
    6709 ^ 2 ∣ x ∧ 40507 ^ 2 ∣ x ∧ 42667 ^ 2 ∣ x ∧ 46957 ^ 2 ∣ x ∧ 74419 ^ 2 ∣ x ∧ 303493 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Subcase `5 ∣ x` forcing `5² ∣ x` and 22 prime squares `11², …, 303493² ∣ x`. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x →
    5 ^ 2 ∣ x → 11 ^ 2 ∣ x → 13 ^ 2 ∣ x → 23 ^ 2 ∣ x → 31 ^ 2 ∣ x → 61 ^ 2 ∣ x →
    67 ^ 2 ∣ x → 71 ^ 2 ∣ x → 79 ^ 2 ∣ x → 157 ^ 2 ∣ x → 211 ^ 2 ∣ x → 331 ^ 2 ∣ x →
    421 ^ 2 ∣ x → 547 ^ 2 ∣ x → 661 ^ 2 ∣ x → 1093 ^ 2 ∣ x → 3319 ^ 2 ∣ x → 3613 ^ 2 ∣ x →
    6163 ^ 2 ∣ x → 6709 ^ 2 ∣ x → 40507 ^ 2 ∣ x → 42667 ^ 2 ∣ x → 46957 ^ 2 ∣ x →
    74419 ^ 2 ∣ x → 303493 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

section Helpers

private theorem phi_mul_dvd {b t : ℕ} (hb : 0 < b) (h : b ∣ t) :
    (b * t).totient = b * t.totient := by
  have he := Nat.totient_gcd_mul_totient_mul b t
  rw [Nat.gcd_eq_left h] at he
  have ht := Nat.totient_pos.mpr hb
  exact Nat.eq_of_mul_eq_mul_left ht (he.trans (by ring))

private theorem switch_square {x a p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (ha : a ∣ x) (hne : a ≠ p)
    (hf : ∀ t, x = a * t → (a * t).totient = (p - 1) * t.totient)
    (hr : ∀ t, x = p * t → p - 1 ∣ t)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  by_contra hsq
  have hpos := hp.two_le
  by_cases hpx : p ∣ x
  · obtain ⟨t, he⟩ := hpx
    have ht : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega, Nat.mul_zero] at he
      omega
    have hpt : ¬ p ∣ t := by
      intro hd
      exact hsq (he ▸ (by simpa [pow_two] using Nat.mul_dvd_mul_left p hd))
    have hphi : ((p - 1) * t).totient = x.totient := by
      rw [phi_mul_dvd (by omega) (hr t he), he, Nat.totient_mul_of_prime_of_not_dvd hp hpt]
    have hh := (hu _ (Nat.mul_pos (by omega) ht) hphi).trans he
    have := Nat.eq_of_mul_eq_mul_right ht hh
    omega
  · obtain ⟨t, he⟩ := ha
    have ht : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega, Nat.mul_zero] at he
      omega
    have hpt : ¬ p ∣ t := fun hd => hpx (he ▸ dvd_mul_of_dvd_right hd a)
    have hphi : (p * t).totient = x.totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpt, he, hf t he]
    exact hne (Nat.eq_of_mul_eq_mul_right ht ((hu _ (Nat.mul_pos hp.pos ht) hphi).trans he)).symm

private theorem phi36 {z : ℕ} (h2 : ¬ 2 ∣ z) (h3 : ¬ 3 ∣ z) :
    (36 * z).totient = 12 * z.totient := by
  have h : Nat.Coprime 36 z := by
    rw [show 36 = 2 ^ 2 * 3 ^ 2 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2⟩
  rw [Nat.totient_mul h, show Nat.totient 36 = 12 by decide]

private theorem phi_triple {b t : ℕ} (hb : 0 < b) (h3 : 3 ∣ b) (hd : b ∣ t) :
    (3 * (b * t)).totient = 3 * b * t.totient := by
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_left h3 t),
    phi_mul_dvd hb hd, mul_assoc]

private theorem odd_and_three_free {x z : ℕ} (he : x = 36 * z)
    (h8 : ¬ 8 ∣ x) (h27 : ¬ 27 ∣ x) : ¬ 2 ∣ z ∧ ¬ 3 ∣ z := by
  constructor
  · rintro ⟨u, rfl⟩
    exact h8 ⟨9 * u, by rw [he]; ring⟩
  · rintro ⟨u, rfl⟩
    exact h27 ⟨4 * u, by rw [he]; ring⟩

private theorem coprime6_pos {d : ℕ} (hcop6 : Nat.Coprime 6 d) : 0 < d := by
  by_contra! hd0
  rw [show d = 0 by omega] at hcop6
  simp at hcop6

private theorem force_5_sq {x : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h5 : 5 ∣ x)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 5 ^ 2 ∣ x := by
  by_contra hsq
  obtain ⟨t, he⟩ := h5
  have ht : 0 < t := by
    by_contra! hz
    rw [show t = 0 by omega, Nat.mul_zero] at he
    omega
  have h5t : ¬ 5 ∣ t := fun hd => hsq (he ▸ (by simpa [pow_two] using Nat.mul_dvd_mul_left 5 hd))
  have h4t : 4 ∣ t := (show Nat.Coprime 4 5 by decide).dvd_of_dvd_mul_left (he ▸ h4)
  have hphi : (4 * t).totient = x.totient := by
    rw [phi_mul_dvd (by decide) h4t, he, Nat.totient_mul_of_prime_of_not_dvd (by decide) h5t]
  have hh := (hu (4 * t) (by omega) hphi).trans he
  have h45 : 4 = 5 := Nat.eq_of_mul_eq_mul_right ht hh
  omega

private theorem force_2d {x d p : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h8 : ¬ 8 ∣ x)
    (hp : p.Prime) (hcop6 : Nat.Coprime 6 d) (hd2 : d ^ 2 ∣ x) (hdp : p = 2 * d + 1)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  have hd_pos := coprime6_pos hcop6
  have h2d_cop : Nat.Coprime 2 d := hcop6.coprime_dvd_left (by decide : 2 ∣ 6)
  have h4d_cop : Nat.Coprime 4 d := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact h2d_cop.pow_left 2
  have hd1 : d ∣ x := (dvd_pow_self d (by decide)).trans hd2
  have ha : 4 * d ∣ x := h4d_cop.mul_dvd_of_dvd_of_dvd h4 hd1
  have h2d_x : 2 * d ∣ x := h2d_cop.mul_dvd_of_dvd_of_dvd ((by decide : 2 ∣ 4).trans h4) hd1
  apply switch_square (a := 4 * d) hx hp ha (by omega) _ _ hu
  · intro t he
    have h2t : ¬ 2 ∣ t := fun ⟨u, hu2⟩ => h8 ⟨d * u, by rw [he, hu2]; ring⟩
    have h4t_cop : Nat.Coprime 4 (d * t) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact (h2d_cop.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h2t)).pow_left 2
    have hdt : d ∣ t := by
      have hd4 : d ^ 2 ∣ 4 * (d * t) := by rw [← mul_assoc, ← he]; exact hd2
      have hd_sq : d ^ 2 ∣ d * t := (h4d_cop.pow_right 2).symm.dvd_of_dvd_mul_left hd4
      rw [pow_two] at hd_sq
      exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hd_sq
    rw [mul_assoc, Nat.totient_mul h4t_cop, show (4 : ℕ).totient = 2 by decide,
      phi_mul_dvd hd_pos hdt, hdp, add_tsub_cancel_right]
    ring
  · intro t he
    have hcp : Nat.Coprime (2 * d) p := (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega)).symm
    rw [hdp, add_tsub_cancel_right]
    exact hcp.dvd_of_dvd_mul_left (he ▸ h2d_x)

private theorem force_6d {x d p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hcop6 : Nat.Coprime 6 d) (h36 : 36 ∣ x) (hd2 : d ^ 2 ∣ x) (hdp : p = 6 * d + 1)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  have hd_pos := coprime6_pos hcop6
  have hcop36d : Nat.Coprime 36 d := by
    rw [show (36 : ℕ) = 6 ^ 2 by decide]
    exact hcop6.pow_left 2
  have h6d2 : (6 * d) ^ 2 ∣ x := by
    rw [mul_pow, show (6 : ℕ) ^ 2 = 36 by decide]
    exact (hcop36d.pow_right 2).mul_dvd_of_dvd_of_dvd h36 hd2
  have ha : 6 * d ∣ x := (dvd_pow_self (6 * d) (by decide)).trans h6d2
  apply switch_square (a := 6 * d) hx hp ha (by omega) _ _ hu
  · intro t he
    have h6dt : 6 * d ∣ t := by
      have hsq : 6 * d * (6 * d) ∣ 6 * d * t := by
        rw [← pow_two, ← he]
        exact h6d2
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 6 * d)).mp hsq
    rw [phi_mul_dvd (by omega) h6dt, hdp, add_tsub_cancel_right]
  · intro t he
    have hcp : Nat.Coprime (6 * d) p := (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega)).symm
    rw [hdp, add_tsub_cancel_right]
    exact hcp.dvd_of_dvd_mul_left (he ▸ ha)

private theorem force_12d {x d p : ℕ} (hx : 0 < x) (h36 : 36 ∣ x) (h8 : ¬ 8 ∣ x) (h27 : ¬ 27 ∣ x)
    (hp : p.Prime) (hcop6 : Nat.Coprime 6 d) (hd2 : d ^ 2 ∣ x) (hdp : p = 12 * d + 1)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  have hd_pos := coprime6_pos hcop6
  have hcop36d : Nat.Coprime 36 d := by
    rw [show (36 : ℕ) = 6 ^ 2 by decide]
    exact hcop6.pow_left 2
  have hd1 : d ∣ x := (dvd_pow_self d (by decide)).trans hd2
  have ha : 36 * d ∣ x := hcop36d.mul_dvd_of_dvd_of_dvd h36 hd1
  have h12d : 12 * d ∣ x := (Nat.mul_dvd_mul_right (by decide : 12 ∣ 36) d).trans ha
  apply switch_square (a := 36 * d) hx hp ha (by omega) _ _ hu
  · intro t he
    have he' : x = 36 * (d * t) := by rw [he]; ring
    obtain ⟨h2, h3⟩ := odd_and_three_free he' h8 h27
    have hdt : d ∣ t := by
      have hsq : d ^ 2 ∣ 36 * (d * t) := by rw [← he']; exact hd2
      have hd_sq : d ^ 2 ∣ d * t := (hcop36d.pow_right 2).symm.dvd_of_dvd_mul_left hsq
      rw [pow_two] at hd_sq
      exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hd_sq
    rw [show 36 * d * t = 36 * (d * t) by ring, phi36 h2 h3, phi_mul_dvd hd_pos hdt,
      hdp, add_tsub_cancel_right]
    ring
  · intro t he
    have hcp : Nat.Coprime (12 * d) p := (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega)).symm
    rw [hdp, add_tsub_cancel_right]
    exact hcp.dvd_of_dvd_mul_left (he ▸ h12d)

private theorem force_18d {x d p : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (h27 : 27 ∣ x)
    (hp : p.Prime) (hcop6 : Nat.Coprime 6 d) (hd2 : d ^ 2 ∣ x) (hdp : p = 18 * d + 1)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  have hd_pos := coprime6_pos hcop6
  have h108 : 108 ∣ x := (show Nat.Coprime 4 27 by decide).mul_dvd_of_dvd_of_dvd h4 h27
  have hcop108d : Nat.Coprime 108 d := (hcop6.pow_left 3).coprime_dvd_left (by decide : 108 ∣ 6 ^ 3)
  have h108d2 : 108 * d ^ 2 ∣ x := (hcop108d.pow_right 2).mul_dvd_of_dvd_of_dvd h108 hd2
  have ha : 18 * d ∣ x := (show 18 * d ∣ 108 * d ^ 2 by
    rw [show 108 * d ^ 2 = (18 * d) * (6 * d) by ring]
    exact dvd_mul_right _ _).trans h108d2
  apply switch_square (a := 18 * d) hx hp ha (by omega) _ _ hu
  · intro t he
    have h6dt : 6 * d ∣ t := by
      have hsq : (18 * d) * (6 * d) ∣ (18 * d) * t := by
        rw [← he, show (18 * d) * (6 * d) = 108 * d ^ 2 by ring]
        exact h108d2
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 18 * d)).mp hsq
    rw [show 18 * d * t = 3 * (6 * d * t) by ring,
      phi_triple (by omega : 0 < 6 * d) (by omega : 3 ∣ 6 * d) h6dt, hdp, add_tsub_cancel_right]
    ring
  · intro t he
    have hcp : Nat.Coprime (18 * d) p := (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega)).symm
    rw [hdp, add_tsub_cancel_right]
    exact hcp.dvd_of_dvd_mul_left (he ▸ ha)


private theorem sq_mul_dvd {a b x : ℕ} (hab : Nat.Coprime a b) (ha : a ^ 2 ∣ x) (hb : b ^ 2 ∣ x) :
    (a * b) ^ 2 ∣ x := by
  rw [mul_pow]
  exact ((hab.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd ha hb

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1_H2_R2.H1 := by
  intro hlow hhigh x hx hbase h8 h27 h13 h3613
  by_contra! hu
  have unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hf
    by_contra hne
    exact hu y hy hne hf
  have h4 : 4 ∣ x := (by decide : 4 ∣ 1806 ^ 2).trans hbase
  have h36 : 36 ∣ x := (by decide : 36 ∣ 1806 ^ 2).trans hbase
  have h7 : 7 ^ 2 ∣ x := (by decide : 7 ^ 2 ∣ 1806 ^ 2).trans hbase
  have h43 : 43 ^ 2 ∣ x := (by decide : 43 ^ 2 ∣ 1806 ^ 2).trans hbase
  have s79 : 79 ^ 2 ∣ x := force_6d hx (by norm_num) (by norm_num) h36 h13 rfl unique
  have s157 : 157 ^ 2 ∣ x := force_12d hx h36 h8 h27 (by norm_num) (by norm_num) h13 rfl unique
  have s547 : 547 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) h7 h13) rfl unique
  have s1093 : 1093 ^ 2 ∣ x :=
    force_12d hx h36 h8 h27 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) h7 h13) rfl unique
  have s3319 : 3319 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) h7 s79) rfl unique
  have s6163 : 6163 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) h13 s79) rfl unique
  have s6709 : 6709 ^ 2 ∣ x :=
    force_12d hx h36 h8 h27 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) h13 h43) rfl unique
  have s40507 : 40507 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) h43 s157) rfl unique
  have s42667 : 42667 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) h13 s547) rfl unique
  have s46957 : 46957 ^ 2 ∣ x :=
    force_12d hx h36 h8 h27 (by norm_num) (by norm_num)
      (sq_mul_dvd (by norm_num) (sq_mul_dvd (by norm_num) h7 h13) h43) rfl unique
  have s74419 : 74419 ^ 2 ∣ x :=
    force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) s79 s157) rfl unique
  have s303493 : 303493 ^ 2 ∣ x :=
    force_12d hx h36 h8 h27 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) h7 h3613) rfl unique
  by_cases h5 : 5 ∣ x
  · have s5 : 5 ^ 2 ∣ x := force_5_sq hx h4 h5 unique
    have s11 : 11 ^ 2 ∣ x := force_2d hx h4 h8 (by norm_num) (by norm_num) s5 rfl unique
    have s31 : 31 ^ 2 ∣ x := force_6d hx (by norm_num) (by norm_num) h36 s5 rfl unique
    have s61 : 61 ^ 2 ∣ x := force_12d hx h36 h8 h27 (by norm_num) (by norm_num) s5 rfl unique
    have s23 : 23 ^ 2 ∣ x := force_2d hx h4 h8 (by norm_num) (by norm_num) s11 rfl unique
    have s67 : 67 ^ 2 ∣ x := force_6d hx (by norm_num) (by norm_num) h36 s11 rfl unique
    have s71 : 71 ^ 2 ∣ x :=
      force_2d hx h4 h8 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) s5 h7) rfl unique
    have s211 : 211 ^ 2 ∣ x :=
      force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) s5 h7) rfl unique
    have s421 : 421 ^ 2 ∣ x :=
      force_12d hx h36 h8 h27 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) s5 h7) rfl unique
    have s331 : 331 ^ 2 ∣ x :=
      force_6d hx (by norm_num) (by norm_num) h36 (sq_mul_dvd (by norm_num) s5 s11) rfl unique
    have s661 : 661 ^ 2 ∣ x :=
      force_12d hx h36 h8 h27 (by norm_num) (by norm_num) (sq_mul_dvd (by norm_num) s5 s11) rfl unique
    exact (hhigh x hx hbase h8 h27 s5 s11 h13 s23 s31 s61 s67 s71 s79 s157 s211 s331 s421
      s547 s661 s1093 s3319 h3613 s6163 s6709 s40507 s42667 s46957 s74419 s303493).elim
      (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))
  · exact (hlow x hx hbase h8 h27 h5 h13 h3613
      ⟨s79, s157, s547, s1093, s3319, s6163, s6709, s40507, s42667, s46957, s74419, s303493⟩).elim
      (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))

end OMA.R_oeis_a007374_R1_H2_R2_H1_R1
