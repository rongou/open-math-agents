import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2

/-! Count matched sources by the multiplicative order of two modulo each source. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2_H2_R1

/-- Count occupied order layers among the divisors of twice the binary exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (((2 * n.factorization 2).divisors).filter fun d =>
      ∃ p ∈ n.primeFactors, 3 < p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d).card ≤ B

/-- Within a single order layer count surplus recipients. The order must divide
twice the shortened exponent but cannot divide the shortened exponent itself. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n d : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter fun q =>
      (1 + 2 ^ n.factorization 2).factorization q < n.factorization q ∧
      d ∣ 2 * (ordCompl[q] (n.factorization 2)) ∧
      (¬ d ∣ (ordCompl[q] (n.factorization 2))) ∧
      ∃ p ∈ n.primeFactors, 3 < p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d ∧ (ordCompl[2] (p + 1)).minFac = q).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨K, hK⟩
  refine ⟨K * B, ?_⟩
  intro n hn ha T
  dsimp only
  intro hi _ hs
  let a := n.factorization 2
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  have layer (p) (hp : p ∈ T) :
      ord p ∣ 2 * (ordCompl[f p] a) ∧ ¬ ord p ∣ (ordCompl[f p] a) := by
    obtain ⟨hpr, hgt, _, hd, _⟩ := hs p hp
    let : Fact p.Prime := ⟨hpr⟩
    have hz : (2 : ZMod p) ^ (ordCompl[f p] a) = -1 := by
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      push_cast at he
      change 1 + (2 : ZMod p) ^ (ordCompl[f p] a) = 0 at he
      linear_combination he
    constructor
    · apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm, pow_mul, hz]
      norm_num
    · intro h
      have he := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hz] at he
      have hzero : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hzero)
      omega
  apply le_trans (Finset.card_le_mul_card_image T K (f := ord) ?_) (Nat.mul_le_mul_left K ?_)
  · intro d _
    let U := T.filter fun p => ord p = d
    have hsub : U ⊆ T := Finset.filter_subset _ _
    rw [← Finset.card_image_of_injOn (f := f) (s := U) (hi.mono hsub)]
    apply le_trans (Finset.card_le_card ?_) (hK n d hn ha)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hgt, he, _, hv⟩ := hs p ht
    obtain ⟨hl, hnot⟩ := layer p ht
    subst d
    apply Finset.mem_filter.mpr
    refine ⟨?_, hv, hl, hnot, p, ?_, hgt, he, rfl, rfl⟩
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hv)
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      decide
  · apply le_trans (Finset.card_le_card ?_) (hB n hn ha)
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_, hgt, he, _, _⟩ := hs p hp
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨(layer p hp).1.trans
      (Nat.mul_dvd_mul_left 2 (Nat.ordCompl_dvd a (f p))), by omega⟩, p, ?_, hgt, he, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    decide

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2_H2_R1
