import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1

/-!
# A local obstruction at five after removing exponent-one factors

The equation survives deletion of every prime of exponent one. In the remaining
powerful divisor, a prime-power sum must vanish modulo five. At residue one
its length is a multiple of five. Otherwise the prime has order two or four,
and that order divides the length of the sum.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

-- Source: reductions/OeisA63880.mod_216_of_a.R1.H3.R1.H1.R2.lean
-- Credit: @Alewawa
private theorem powerful_core (m : ℕ) (hm : m ≠ 0)
    (hr : 7 * σ 1 m = 10 * usigma m) :
    ∃ t, t ∣ m ∧ t.Powerful ∧ 7 * σ 1 t = 10 * usigma t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hpow : m.Powerful
    · exact ⟨m, dvd_rfl, hpow, hr⟩
    · change ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m) at hpow
      push Not at hpow
      obtain ⟨p, hp, hsq⟩ := hpow
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.1 hp
      obtain ⟨u, hu⟩ := hdvd
      rw [mul_comm] at hu
      have hu0 : u ≠ 0 := by
        intro h
        simp [h] at hu
        exact hm hu
      have hpu : ¬ p ∣ u := by
        intro hd
        apply hsq
        rw [hu, pow_two, mul_comm u]
        exact Nat.mul_dvd_mul_left p hd
      have hlt : u < m := by
        rw [hu]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hu0) hprime.one_lt
      rw [hu, sigma_mul_prime hprime hpu,
        usigma_mul_prime (Nat.pos_of_ne_zero hu0) hprime hpu,
        ← mul_assoc, ← mul_assoc] at hr
      have hru := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) hr
      obtain ⟨t, htu, htp, htr⟩ := ih u hlt hu0 hru
      exact ⟨t, htu.trans (hu ▸ dvd_mul_right u p), htp, htr⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem local_five {p e : ℕ}
    (hd : 5 ∣ ∑ i ∈ Finset.range (e + 1), p ^ i) :
    (p % 5 = 1 ∧ 5 ∣ e + 1) ∨
    (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 3) := by
  have hz := (ZMod.natCast_eq_zero_iff _ 5).2 hd
  push_cast at hz
  by_cases hp : (p : ZMod 5) = 1
  · refine Or.inl ⟨(ZMod.natCast_eq_natCast_iff' p 1 5).1 (by simpa using hp), ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ 5).1
    simpa [hp] using hz
  have hpow : (p : ZMod 5) ^ (e + 1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hn : (p : ZMod 5) ≠ 0 := by
    intro h
    simp [h] at hpow
  have h4 : (p : ZMod 5) ^ 4 = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hr : (p : ZMod 5) ^ (e % 4 + 1) = 1 := by
    conv at hpow =>
      lhs
      arg 2
      arg 1
      rw [← Nat.mod_add_div e 4]
    simpa [pow_add, pow_mul, h4] using hpow
  have table : ∀ a : Fin 5, ∀ r : Fin 4, (a.val : ZMod 5) ≠ 1 →
      (a.val : ZMod 5) ^ (r.val + 1) = 1 →
      (a.val = 4 ∧ r.val % 2 = 1) ∨ ((a.val = 2 ∨ a.val = 3) ∧ r.val = 3) := by
    decide
  have ht := table ⟨p % 5, Nat.mod_lt _ (by decide)⟩ ⟨e % 4, Nat.mod_lt _ (by decide)⟩
  simp only [ZMod.natCast_mod] at ht
  rcases ht hp hr with ⟨h, hr2⟩ | h
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exact Or.inr (Or.inr h)

/-- Some local sum consists of blocks of five terms congruent to one. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful → ¬ IsPrimePow t → 7 ∣ usigma t →
    (∃ p ∈ t.primeFactors, p % 5 = 1 ∧ 5 ∣ t.factorization p + 1) →
    7 * σ 1 t ≠ 10 * usigma t

/-- With no such blocks, a local sum runs through full periods of order two or four. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → t.Powerful → ¬ IsPrimePow t → 7 ∣ usigma t →
    (∀ p ∈ t.primeFactors, p % 5 = 1 → ¬ 5 ∣ t.factorization p + 1) →
    (∃ p ∈ t.primeFactors, (p % 5 = 4 ∧ t.factorization p % 2 = 1) ∨
      ((p % 5 = 2 ∨ p % 5 = 3) ∧ t.factorization p % 4 = 3)) →
    7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m ho hm3 _ _ _ heq
  have hm : m ≠ 0 := by
    rintro rfl
    simp at ho
  obtain ⟨t, ht, hpow, hr⟩ := powerful_core m hm heq
  have hto := ho.of_dvd_nat ht
  have ht3 : ¬ 3 ∣ t := fun h => hm3 (h.trans ht)
  have ht0 : t ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ ht))
  have hnp := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1.not_primepow_of_equation10 ht3 hr
  have h7 : 7 ∣ usigma t := by
    apply (by decide : Nat.Coprime 7 10).dvd_of_dvd_mul_left
    rw [← hr]
    exact dvd_mul_right _ _
  by_cases h : ∃ p ∈ t.primeFactors, p % 5 = 1 ∧ 5 ∣ t.factorization p + 1
  · exact h1 t hto ht3 hpow hnp h7 h hr
  have h5 : 5 ∣ σ 1 t := by
    apply (by decide : Nat.Coprime 5 7).dvd_of_dvd_mul_left
    rw [hr]
    exact dvd_mul_of_dvd_left (by decide : 5 ∣ 10) _
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ht0] at h5
  obtain ⟨p, hp, hd⟩ := ((by decide : Nat.Prime 5).prime.dvd_finsetProd_iff _).1 h5
  simp only [mul_one] at hd
  refine h2 t hto ht3 hpow hnp h7 (fun q hq hres he => h ⟨q, hq, hres, he⟩) ?_ hr
  exact ⟨p, hp, (local_five hd).resolve_left (fun hc => h ⟨p, hp, hc⟩)⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H2_R1_H2_R1
