import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

open Int in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p q x y w hp hq hp2 hpq hx hy hw hcop heq
  have g {u v : ℤ} (c : IsCoprime u v) :=
    gcd_eq_natAbs.symm.trans (isCoprime_iff_gcd_eq_one.1 c)
  have hc {i j} {u v : ℤ} (hi : 0 < i) (c : IsCoprime u v) (e : v ^ j + u ^ i = ↑w ^ 4) :
      u.natAbs.Coprime w := by
    have h' := (c.pow : IsCoprime (u ^ i) (v ^ j)).add_mul_left_right 1
    rw [mul_one, e, IsCoprime.pow_iff (by omega) (by decide)] at h'
    exact g h'
  refine ⟨natAbs_pos.2 hx, natAbs_pos.2 hy, g hcop,
    hc hp.pos hcop (by rwa [add_comm]), hc hq.pos hcop.symm heq, ?_, ?_⟩
  · by_contra h
    simp only [Nat.prime_two.dvd_mul, not_or] at h
    have o {z : ℤ} (n : ¬ 2 ∣ z.natAbs) :=
      not_even_iff_odd.1 fun e => n (natCast_dvd.1 (even_iff_two_dvd.1 e))
    exact not_even_iff_odd.2 (o (z := w) h.2).pow (heq ▸ (o h.1.1).pow.add_odd (o h.1.2).pow)
  · rcases natAbs_eq x with h | h <;> rcases natAbs_eq y with k | k <;>
      rw [h, k] at heq <;>
      simp only [(hp.odd_of_ne_two hp2.ne').neg_pow, (hq.odd_of_ne_two (by omega)).neg_pow,
        ← Nat.cast_pow] at heq
    · left; omega
    · right; left; omega
    · right; right; omega
    · have := pow_pos hw 4; omega
