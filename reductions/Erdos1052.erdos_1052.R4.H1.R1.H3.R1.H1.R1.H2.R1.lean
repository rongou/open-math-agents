import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1

/-! Assign each source to a simple prime dividing its geometric quotient. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1

open scoped Classical

/-- Count simple receiving primes whose divisibility disappears when an odd
prime is removed from an intermediate exponent. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ ∃ m r t : ℕ, r.Prime ∧ Odd r ∧ Odd t ∧
        n.factorization q = m * r * t ∧ p ∣ 1 + q ^ (m * r) ∧ ¬ p ∣ 1 + q ^ m)).card ≤ C

/-- Two distinct source factors cannot both consume the unique copy of an
odd prime on the right side of the unitary divisor sum identity. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors,
    p ≠ 2 → n.factorization p = 1 → ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors,
    p ∣ 1 + a ^ n.factorization a → p ∣ 1 + b ^ n.factorization b → a = b

lemma count_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : H2)
    {S T : Finset ℕ} (hw : ∀ q ∈ S, ∃ p ∈ T, p ∈ n.primeFactors ∧ p ≠ 2 ∧
      n.factorization p = 1 ∧ q ∈ n.primeFactors ∧ p ∣ 1 + q ^ n.factorization q) :
    S.card ≤ T.card := by
  classical
  let f := fun q => if h : q ∈ S then (hw q h).choose else 0
  have spec (q) (hq : q ∈ S) := (hw q hq).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro q hq
    change q ∈ S at hq
    change f q ∈ T
    simpa [f, hq] using (spec q hq).1
  · intro a ha b hb hab
    change a ∈ S at ha
    change b ∈ S at hb
    change f a = f b at hab
    simp only [f, dif_pos ha, dif_pos hb] at hab
    obtain ⟨_, hp, hp2, he, hA, hda⟩ := spec a ha
    obtain ⟨_, _, _, _, hB, hdb⟩ := spec b hb
    exact hu n hn _ hp hp2 he a hA b hB hda (by rw [hab]; exact hdb)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨C, hC⟩ huniq
  refine ⟨C, fun n hn => ?_⟩
  let simple := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let s := ∏ p ∈ simple, p
  let receivers := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ ∃ m r t : ℕ, r.Prime ∧ Odd r ∧ Odd t ∧
      n.factorization q = m * r * t ∧ p ∣ 1 + q ^ (m * r) ∧ ¬ p ∣ 1 + q ^ m)
  apply le_trans (b := receivers.card) _ (hC n hn)
  apply count_sources hn huniq
  intro q hq
  obtain ⟨hqn, hq2, _, m, r, t, hr, hro, ht, he, hc, hg⟩ := Finset.mem_filter.mp hq
  let D := (1 + q ^ (m * r)) / (1 + q ^ m)
  change 1 < Nat.gcd s D at hg
  change Nat.Coprime s (1 + q ^ m) at hc
  let p := (Nat.gcd s D).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ Nat.gcd s D := Nat.minFac_dvd _
  have hps := hpg.trans (Nat.gcd_dvd_left s D)
  obtain ⟨u, hu, hpu⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hps
  have hup := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1
  have hEq : p = u := (Nat.dvd_prime hup).mp hpu |>.resolve_left hp.ne_one
  subst u
  obtain ⟨hpn, hp2, he1⟩ := Finset.mem_filter.mp hu
  have hdiv : 1 + q ^ m ∣ 1 + q ^ (m * r) := by
    simpa [pow_mul] using hro.nat_add_dvd_pow_add_pow (x := 1) (y := q ^ m)
  have hd : p ∣ 1 + q ^ (m * r) := (hpg.trans (Nat.gcd_dvd_right s D)).trans
    ⟨_, (Nat.div_mul_cancel hdiv).symm⟩
  have hnd : ¬ p ∣ 1 + q ^ m := fun h => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hps h)
  refine ⟨p, Finset.mem_filter.mpr ⟨hpn, hp2, he1, q, hqn, hq2, m, r, t, hr, hro,
    ht, he, hd, hnd⟩, hpn, hp2, he1, hqn, hd.trans ?_⟩
  rw [he]
  simpa [pow_mul] using ht.nat_add_dvd_pow_add_pow (x := 1) (y := q ^ (m * r))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1
