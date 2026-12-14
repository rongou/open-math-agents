import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer

/-! A Mersenne prime greater than three cannot divide a number of the form `2 ^ a + 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k
  refine ⟨0, ?_⟩
  intro m Q _ _ hprimes _
  apply Nat.le_of_eq
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro q hq hd
  change q ∈ Q.filter (fun r => ((r + 1).primeFactorsList.filter fun p => p != 2).length = 0) at hq
  obtain ⟨hqQ, hlen⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp, hexcl⟩ := hprimes q hqQ
  have hlarge : 3 < q := by
    have := hp.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hexcl
    omega
  have hall : ∀ p ∈ (q + 1).primeFactorsList, p = 2 := by
    simpa [List.filter_eq_nil_iff] using hlen
  let t := (q + 1).primeFactorsList.length
  have ht : q + 1 = 2 ^ t :=
    (Nat.prod_primeFactorsList (Nat.succ_ne_zero q)).symm.trans
      (List.prod_eq_pow_card _ 2 hall)
  have hM : mersenne t = q := by
    unfold mersenne
    omega
  have hprime : t.Prime := Nat.Prime.of_mersenne (hM.symm ▸ hp)
  have hodd : Odd t := by
    apply hprime.odd_of_ne_two
    intro he
    rw [he] at ht
    omega
  let a := 2 ^ k * m
  change q ∣ 2 ^ a + 1 at hd
  have ha : (2 : ZMod q) ^ a = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have htmod : (2 : ZMod q) ^ t = 1 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod q)) ht.symm
  let _ : Fact (2 < q) := ⟨by omega⟩
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = (-1 : ZMod q) ^ t := hodd.neg_one_pow.symm
    _ = ((2 : ZMod q) ^ a) ^ t := by rw [ha]
    _ = ((2 : ZMod q) ^ t) ^ a := by rw [← pow_mul, Nat.mul_comm a t, pow_mul]
    _ = 1 := by rw [htmod, one_pow]
