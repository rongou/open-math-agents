import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1

/-- Each carry in doubling reduces the total digit sum by one less than the base.
The factorial valuation formula identifies the carry count with the valuation. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    (p - 1) * m.centralBinom.factorization p + (p.digits (2 * m)).sum =
      2 * (p.digits m).sum

/-- Simultaneous digit-sum inequalities for the prime-free cofactors of a block. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a : ℕ, ∀ j < K, ∀ p : ℕ, p.Prime →
    let n := a + 1 + j
    let e := n.factorization p
    let m := n / p ^ e
    (p - 1) * e + (p.digits (2 * m)).sum ≤ 2 * (p.digits m).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2.H2 := by
  intro hval hblock K
  obtain ⟨a, ha⟩ := hblock K
  refine ⟨a, fun j hj p hp => ?_⟩
  let n := a + 1 + j
  let e := n.factorization p
  let m := n / p ^ e
  have h : (p - 1) * e + (p.digits (2 * m)).sum ≤ 2 * (p.digits m).sum :=
    ha j hj p hp
  rw [← hval p m hp] at h
  have hmul := Nat.le_of_add_le_add_right h
  have hp2 := hp.two_le
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1
