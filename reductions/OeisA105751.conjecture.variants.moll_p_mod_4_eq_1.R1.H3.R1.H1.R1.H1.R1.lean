import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1

-- Source: reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1.R1.lean
/-! Bound the prime checks for the valuation inequality in the range up to 1000. -/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1

private theorem val_le_one {p : ℕ} (hp : p.Prime) (z : ℤ)
    (h : z ≠ 0 → p * p ≤ z.natAbs → ¬ ((p * p : ℕ) : ℤ) ∣ z) :
    padicValInt p z ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  by_contra hv
  have hpow : (p : ℤ) ^ 2 ∣ z :=
    (padicValInt_dvd_iff_of_ne_one hp.ne_one 2 z).2 (Or.inr (by omega))
  have hdvd : ((p * p : ℕ) : ℤ) ∣ z := by
    simpa only [Nat.cast_mul, pow_two] using hpow
  have hbound : p * p ≤ z.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hdvd)
  exact h hz hbound hdvd

/-- For primes at most the index plus one, check the original inequality. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ n + 1 →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

/-- For larger primes, exclude square divisibility of the nonzero term within the size bound. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → ∀ p : ℕ, p.Prime → p % 4 = 1 → n + 1 < p →
    let z : ℤ := OeisA105751.a n
    z ≠ 0 → p * p ≤ z.natAbs → ¬ ((p * p : ℕ) : ℤ) ∣ z

theorem main : H1 → H2 →
    OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p hp hmod n hn
  by_cases hsmall : p ≤ n + 1
  · exact h1 n hn p hp hmod hsmall
  · have hv : padicValInt p (OeisA105751.a n) ≤ 1 :=
      val_le_one hp (OeisA105751.a n) (h2 n hn p hp hmod (by omega))
    calc
      (p - 1) * padicValInt p (OeisA105751.a n) ≤ (p - 1) * 1 :=
        Nat.mul_le_mul_left _ hv
      _ ≤ (p - 1) * (Nat.log p (n + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ n + (p - 1) * (Nat.log p (n + 1) + 1) := Nat.le_add_left _ _

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1
