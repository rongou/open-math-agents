import FormalConjectures.Wikipedia.Oppermann
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! A lower bound for the von Mangoldt mass in each half of an Oppermann interval
suffices. For every exponent at least two, at most one power with that exponent
fits into either half. This bounds the contribution from all proper prime powers.
The exponent encoding follows @Raimo33's Legendre square-interval proof, and the
mass comparison is adapted from @connoranderson's Legendre reduction. -/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R2

open ArithmeticFunction Filter Finset

private lemma fixedExponent {a b w p q k : ℕ} (hs : (w - 1) ^ 2 ≤ a)
    (hw : b ≤ a + w) (hk : 2 ≤ k) (hpq : p < q)
    (hp : p ^ k ∈ Ioo a b) (hq : q ^ k ∈ Ioo a b) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hap, _⟩ := mem_Ioo.mp hp
  obtain ⟨haq, hqb⟩ := mem_Ioo.mp hq
  have hsq : q ^ (j + 2) ≤ (q ^ (j + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hscale : w ≤ q ^ (j + 1) := by
    by_contra! h
    have hle : q ^ (j + 1) ≤ w - 1 := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  have hsep : p ^ (j + 2) + q ^ (j + 1) ≤ q ^ (j + 2) := calc
    p ^ (j + 2) + q ^ (j + 1) = p * p ^ (j + 1) + q ^ (j + 1) := by
      rw [pow_succ' p (j + 1)]
    _ ≤ p * q ^ (j + 1) + q ^ (j + 1) := by gcongr
    _ = (p + 1) * q ^ (j + 1) := by ring
    _ ≤ q * q ^ (j + 1) := Nat.mul_le_mul_right _ hpq
    _ = q ^ (j + 2) := (pow_succ' q (j + 1)).symm
  omega

private lemma exponentOfPower {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).factorization (p ^ k).minFac = k := by
  rw [Nat.pow_minFac hk, hp.minFac_eq, hp.factorization_pow]
  simp

private lemma properPowerCount {a b w : ℕ} (hs : (w - 1) ^ 2 ≤ a) (hw : b ≤ a + w) :
    ((Ioo a b).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤ Nat.log 2 b := by
  classical
  let S := (Ioo a b).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have repr (m : ℕ) (hm : m ∈ S) : ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = m := by
    obtain ⟨_, hpow, hnp⟩ := mem_filter.mp hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpow
    refine ⟨p, k, hp, ?_, rfl⟩
    by_contra! h
    obtain rfl : k = 1 := by omega
    exact hnp (by simpa using hp)
  calc
    S.card ≤ (Icc 1 (Nat.log 2 b)).card := by
      apply card_le_card_of_injOn (fun m : ℕ => m.factorization m.minFac)
      · intro m hm
        obtain ⟨p, k, hp, hk, rfl⟩ := repr m hm
        have hm' := (mem_Ioo.mp (mem_filter.mp hm).1).2
        change (p ^ k).factorization (p ^ k).minFac ∈ Icc 1 (Nat.log 2 b)
        rw [mem_Icc, exponentOfPower hp (by omega)]
        exact ⟨by omega, Nat.le_log_of_pow_le (by decide)
          ((Nat.pow_le_pow_left hp.two_le k).trans hm'.le)⟩
      · intro m hm n hn he
        obtain ⟨p, k, hp, hk, rfl⟩ := repr m hm
        obtain ⟨q, l, hq, hl, rfl⟩ := repr n hn
        change (p ^ k).factorization (p ^ k).minFac =
          (q ^ l).factorization (q ^ l).minFac at he
        rw [exponentOfPower hp (by omega), exponentOfPower hq (by omega)] at he
        subst l
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · exact (fixedExponent hs hw hk hpq (mem_filter.mp hm).1 (mem_filter.mp hn).1).elim
        · rfl
        · exact (fixedExponent hs hw hk hqp (mem_filter.mp hn).1 (mem_filter.mp hm).1).elim
    _ = _ := by simp

private lemma primeOfMass {a b w : ℕ} (hs : (w - 1) ^ 2 ≤ a) (hw : b ≤ a + w)
    (hmass : (Nat.log 2 b : ℝ) * Real.log b < ∑ m ∈ Ioo a b, vonMangoldt m) :
    ∃ p ∈ Ioo a b, p.Prime := by
  classical
  by_contra hnone
  let S := (Ioo a b).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have heq : (∑ m ∈ Ioo a b, vonMangoldt m) = ∑ m ∈ S, vonMangoldt m := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hout
    apply vonMangoldt_eq_zero_iff.mpr
    intro hpow
    exact hout (mem_filter.mpr ⟨hm, hpow, fun hp => hnone ⟨m, hm, hp⟩⟩)
  apply hmass.not_ge
  calc
    (∑ m ∈ Ioo a b, vonMangoldt m) = ∑ m ∈ S, vonMangoldt m := heq
    _ ≤ ∑ _m ∈ S, Real.log b := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp (mem_filter.mp hm).1
      exact vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hhi.le))
    _ = (S.card : ℝ) * Real.log b := by simp
    _ ≤ (Nat.log 2 b : ℝ) * Real.log b := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg b)
      exact_mod_cast properPowerCount hs hw

/-- The von Mangoldt mass immediately below a square eventually exceeds the
possible contribution from proper prime powers. -/
def H1 : Prop := ∀ᶠ x : ℕ in atTop,
  (Nat.log 2 (x ^ 2) : ℝ) * Real.log (x ^ 2 : ℕ) <
    ∑ m ∈ Ioo (x * (x - 1)) (x ^ 2), vonMangoldt m

/-- The corresponding short-interval estimate immediately above a square. -/
def H2 : Prop := ∀ᶠ x : ℕ in atTop,
  (Nat.log 2 (x * (x + 1)) : ℝ) * Real.log (x * (x + 1) : ℕ) <
    ∑ m ∈ Ioo (x ^ 2) (x * (x + 1)), vonMangoldt m

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.ferreira_large_x := by
  intro hl hr
  unfold H1 at hl
  unfold H2 at hr
  filter_upwards [hl, hr, eventually_ge_atTop (1 : ℕ)] with x hx₁ hx₂ hx
  have hleft : x * (x - 1) + x = x ^ 2 := by
    calc
      x * (x - 1) + x = x * (x - 1 + 1) := by ring
      _ = x ^ 2 := by rw [Nat.sub_add_cancel hx]; ring
  constructor
  · apply primeOfMass (w := x) _ hleft.ge hx₁
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.sub_le x 1)
  · exact primeOfMass (w := x) (Nat.pow_le_pow_left (Nat.sub_le x 1) 2)
      (by simp [Nat.mul_add, pow_two]) hx₂

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R2
