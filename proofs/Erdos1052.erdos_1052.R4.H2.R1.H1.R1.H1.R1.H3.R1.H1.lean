import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2.H1,
-- solved in proofs/Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1.R1.H3.R2.H1.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1.R1.H3.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro q e hq he hd
  have hp : Nat.Prime 5 := by decide
  letI : Fact (Nat.Prime 5) := ⟨hp⟩
  have hnq : ¬ 5 ∣ q := by
    intro h
    have := dvd_trans h (dvd_pow_self q he.ne')
    omega
  have hfour : 5 ∣ q ^ 4 - 1 :=
    Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr hnq).symm)
  have hgt : 1 < q ^ 4 := one_lt_pow₀ hq.one_lt (by decide)
  have hbig : 1 < (q ^ 4) ^ e := one_lt_pow₀ hgt he.ne'
  have hdiv : 1 + q ^ e ∣ (q ^ 4) ^ e - 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    let x := q ^ e
    change 1 + x ∣ x ^ 4 - 1
    have hx : 1 ≤ x := Nat.pow_pos hq.pos
    refine ⟨(x - 1) * (x ^ 2 + 1), ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hx
    rw [hk]
    simp only [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  have hle := (Nat.factorization_le_iff_dvd (by omega : 1 + q ^ e ≠ 0)
    (Nat.sub_ne_zero_of_lt hbig)).mpr hdiv 5
  simp only [Nat.factorization_def _ hp] at hle ⊢
  have hlte := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5) hgt hfour
    (fun h => hnq (hp.dvd_of_dvd_pow h)) he.ne'
  simpa only [one_pow] using hle.trans_eq (by simpa only [one_pow] using hlte)
