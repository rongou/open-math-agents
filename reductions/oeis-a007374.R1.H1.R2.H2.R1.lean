import OMAReductions.R_oeis_a007374_R1_H1_R2
import Mathlib.Tactic

/-!
Reduction `oeis-a007374.R1.H1.R2.H2.R1` of step `H2` of `oeis-a007374.R1.H1.R2`:
forcing 23 prime squares (`5²..3613² ∣ x`) unconditionally from `16 ∣ x` and `1806² ∣ x`,
and splitting on `27 ∣ x` (which forces 8 more prime squares `19²..10837² ∣ x`).
-/

namespace OMA.R_oeis_a007374_R1_H1_R2_H2_R1

/-- Subcase `27 ∤ x` with 23 unconditionally forced prime squares `5², …, 3613² ∣ x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x → ¬ (27 ∣ x) →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    (5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧ 41 ^ 2 ∣ x ∧ 53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 89 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 281 ^ 2 ∣ x ∧ 313 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧ 521 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 1033 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Subcase `27 ∣ x` forcing 31 prime squares `5², …, 10837² ∣ x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x → 27 ∣ x →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    (5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 19 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧ 37 ^ 2 ∣ x ∧ 41 ^ 2 ∣ x ∧ 53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 73 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 89 ^ 2 ∣ x ∧ 127 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧ 157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 281 ^ 2 ∣ x ∧ 313 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧ 521 ^ 2 ∣ x ∧ 547 ^ 2 ∣ x ∧ 937 ^ 2 ∣ x ∧ 1033 ^ 2 ∣ x ∧ 1549 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x ∧ 5419 ^ 2 ∣ x ∧ 10837 ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

section Helpers

private theorem mul_totient_of_supported (v m : ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m) :
    (v * m).totient = v * m.totient := by
  induction v using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q v hq ih =>
    have hd : q ∣ m := hs q hq (dvd_mul_right q v)
    have hsub : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ m :=
      fun p hp hpv => hs p hp (hpv.trans (dvd_mul_left v q))
    rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_of_dvd_right hd v), ih hsub,
      ← mul_assoc]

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

private theorem force_smooth {x m r d p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hm_pos : 0 < m) (hrm : r ∣ m) (hm_pow : m ∣ r ^ 4)
    (hcop : Nat.Coprime r d) (hmr_x : m * r ∣ x) (hd2 : d ^ 2 ∣ x) (hdp : p = m * d + 1)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p ^ 2 ∣ x := by
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrm hm_pos
  have hd_pos : 0 < d := by
    by_contra! hd0
    have h0 : d = 0 := by omega
    rw [h0, mul_zero, zero_add] at hdp
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hcop_md : Nat.Coprime m d := (hcop.pow_left 4).coprime_dvd_left hm_pow
  have hcop_mr_d : Nat.Coprime (m * r) d := hcop_md.mul_left hcop
  have hmrd2 : (m * r) * d ^ 2 ∣ x := (hcop_mr_d.pow_right 2).mul_dvd_of_dvd_of_dvd hmr_x hd2
  have ha : m * d ∣ x := (show m * d ∣ (m * r) * d ^ 2 by
    rw [show (m * r) * d ^ 2 = (m * d) * (r * d) by ring]
    exact dvd_mul_right _ _).trans hmrd2
  apply switch_square (a := m * d) hx hp ha (by rw [hdp]; omega) _ _ hu
  · intro t he
    have hrd_t : r * d ∣ t := by
      have hsq : (m * d) * (r * d) ∣ (m * d) * t := by
        rw [← he, show (m * d) * (r * d) = (m * r) * d ^ 2 by ring]
        exact hmrd2
      exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hm_pos hd_pos)).mp hsq
    have hs : ∀ q : ℕ, q.Prime → q ∣ m * d → q ∣ t := by
      intro q hq hqmd
      rcases hq.dvd_mul.mp hqmd with hqm | hqd
      · exact ((hq.dvd_of_dvd_pow (hqm.trans hm_pow)).trans (dvd_mul_right r d)).trans hrd_t
      · exact (hqd.trans (dvd_mul_left d r)).trans hrd_t
    rw [mul_totient_of_supported (m * d) t hs, hdp, add_tsub_cancel_right]
  · intro t he
    have hcp : Nat.Coprime (m * d) p := (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
      have hle := Nat.le_of_dvd (Nat.mul_pos hm_pos hd_pos) hdvd
      omega)).symm
    rw [hdp, add_tsub_cancel_right]
    exact hcp.dvd_of_dvd_mul_left (he ▸ ha)

private theorem sq_mul_dvd {a b x : ℕ} (hab : Nat.Coprime a b) (ha : a ^ 2 ∣ x) (hb : b ^ 2 ∣ x) :
    (a * b) ^ 2 ∣ x := by
  rw [mul_pow]
  exact ((hab.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd ha hb

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1_H1_R2.H2 := by
  intro hlow hhigh x hx hbase h8 h16 hsmooth
  by_contra! hu
  have unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hf
    by_contra hne
    exact hu y hy hne hf
  have h4 : 4 ∣ x := (by decide : 4 ∣ 16).trans h16
  have h9 : 9 ∣ x := (by decide : 9 ∣ 1806 ^ 2).trans hbase
  have h36 : 36 ∣ x := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
  have h72 : 72 ∣ x := (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd h8 h9
  have h144 : 144 ∣ x := (show Nat.Coprime 16 9 by decide).mul_dvd_of_dvd_of_dvd h16 h9
  have h7 : 7 ^ 2 ∣ x := (by decide : 7 ^ 2 ∣ 1806 ^ 2).trans hbase
  have h43 : 43 ^ 2 ∣ x := (by decide : 43 ^ 2 ∣ 1806 ^ 2).trans hbase
  have s5 : 5 ^ 2 ∣ x := force_smooth (m := 4) (r := 2) (d := 1)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h8 (by simp : 1 ^ 2 ∣ x) rfl unique
  have s11 : 11 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 5)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 s5 rfl unique
  have s13 : 13 ^ 2 ∣ x := force_smooth (m := 12) (r := 6) (d := 1)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h72 (by simp : 1 ^ 2 ∣ x) rfl unique
  have s29 : 29 ^ 2 ∣ x := force_smooth (m := 4) (r := 2) (d := 7)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h8 h7 rfl unique
  have s31 : 31 ^ 2 ∣ x := force_smooth (m := 6) (r := 6) (d := 5)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h36 s5 rfl unique
  have s53 : 53 ^ 2 ∣ x := force_smooth (m := 4) (r := 2) (d := 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h8 s13 rfl unique
  have s59 : 59 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 29)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 s29 rfl unique
  have s71 : 71 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 5 * 7)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 (sq_mul_dvd (by norm_num) s5 h7) rfl unique
  have s79 : 79 ^ 2 ∣ x := force_smooth (m := 6) (r := 6) (d := 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h36 s13 rfl unique
  have s131 : 131 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 5 * 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 (sq_mul_dvd (by norm_num) s5 s13) rfl unique
  have s157 : 157 ^ 2 ∣ x := force_smooth (m := 12) (r := 6) (d := 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h72 s13 rfl unique
  have s173 : 173 ^ 2 ∣ x := force_smooth (m := 4) (r := 2) (d := 43)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h8 h43 rfl unique
  have s211 : 211 ^ 2 ∣ x := force_smooth (m := 6) (r := 6) (d := 5 * 7)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h36 (sq_mul_dvd (by norm_num) s5 h7) rfl unique
  have s347 : 347 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 173)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 s173 rfl unique
  have s431 : 431 ^ 2 ∣ x := force_smooth (m := 2) (r := 2) (d := 5 * 43)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h4 (sq_mul_dvd (by norm_num) s5 h43) rfl unique
  have s547 : 547 ^ 2 ∣ x := force_smooth (m := 6) (r := 6) (d := 7 * 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h36 (sq_mul_dvd (by norm_num) h7 s13) rfl unique
  have s3613 : 3613 ^ 2 ∣ x := force_smooth (m := 12) (r := 6) (d := 7 * 43)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h72 (sq_mul_dvd (by norm_num) h7 h43) rfl unique
  have s41 : 41 ^ 2 ∣ x := force_smooth (m := 8) (r := 2) (d := 5)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h16 s5 rfl unique
  have s89 : 89 ^ 2 ∣ x := force_smooth (m := 8) (r := 2) (d := 11)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h16 s11 rfl unique
  have s281 : 281 ^ 2 ∣ x := force_smooth (m := 8) (r := 2) (d := 5 * 7)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h16 (sq_mul_dvd (by norm_num) s5 h7) rfl unique
  have s313 : 313 ^ 2 ∣ x := force_smooth (m := 24) (r := 6) (d := 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h144 s13 rfl unique
  have s521 : 521 ^ 2 ∣ x := force_smooth (m := 8) (r := 2) (d := 5 * 13)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h16 (sq_mul_dvd (by norm_num) s5 s13) rfl unique
  have s1033 : 1033 ^ 2 ∣ x := force_smooth (m := 24) (r := 6) (d := 43)
    hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h144 h43 rfl unique
  by_cases h27 : 27 ∣ x
  · have h108 : 108 ∣ x := (show Nat.Coprime 4 27 by decide).mul_dvd_of_dvd_of_dvd h4 h27
    have h216 : 216 ∣ x := (show Nat.Coprime 8 27 by decide).mul_dvd_of_dvd_of_dvd h8 h27
    have h432 : 432 ∣ x := (show Nat.Coprime 16 27 by decide).mul_dvd_of_dvd_of_dvd h16 h27
    have s19 : 19 ^ 2 ∣ x := force_smooth (m := 18) (r := 6) (d := 1)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h108 (by simp : 1 ^ 2 ∣ x) rfl unique
    have s37 : 37 ^ 2 ∣ x := force_smooth (m := 36) (r := 6) (d := 1)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h216 (by simp : 1 ^ 2 ∣ x) rfl unique
    have s73 : 73 ^ 2 ∣ x := force_smooth (m := 72) (r := 6) (d := 1)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h432 (by simp : 1 ^ 2 ∣ x) rfl unique
    have s127 : 127 ^ 2 ∣ x := force_smooth (m := 18) (r := 6) (d := 7)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h108 h7 rfl unique
    have s937 : 937 ^ 2 ∣ x := force_smooth (m := 72) (r := 6) (d := 13)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h432 s13 rfl unique
    have s1549 : 1549 ^ 2 ∣ x := force_smooth (m := 36) (r := 6) (d := 43)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h216 h43 rfl unique
    have s5419 : 5419 ^ 2 ∣ x := force_smooth (m := 18) (r := 6) (d := 7 * 43)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h108 (sq_mul_dvd (by norm_num) h7 h43) rfl unique
    have s10837 : 10837 ^ 2 ∣ x := force_smooth (m := 36) (r := 6) (d := 7 * 43)
      hx (by norm_num) (by decide) (by decide) (by decide) (by norm_num) h216 (sq_mul_dvd (by norm_num) h7 h43) rfl unique
    exact (hhigh x hx hbase h8 h16 h27 hsmooth ⟨s5, s11, s13, s19, s29, s31, s37, s41, s53, s59, s71, s73, s79, s89, s127, s131, s157, s173, s211, s281, s313, s347, s431, s521, s547, s937, s1033, s1549, s3613, s5419, s10837⟩).elim
      (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))
  · exact (hlow x hx hbase h8 h16 h27 hsmooth ⟨s5, s11, s13, s29, s31, s41, s53, s59, s71, s79, s89, s131, s157, s173, s211, s281, s313, s347, s431, s521, s547, s1033, s3613⟩).elim
      (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))

end OMA.R_oeis_a007374_R1_H1_R2_H2_R1
