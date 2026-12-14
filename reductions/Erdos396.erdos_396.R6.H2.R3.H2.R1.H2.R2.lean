import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1

/-! Finite base-digit tests and logarithmic decay for smooth multiples. -/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2

open Finset Nat
open scoped Classical

/-- Exponential upper bound for survival through a finite initial block of
digit tests in the smooth progression. The block occupies at most a quarter
of the available digits, and the first digit is already fixed. -/
def H1 : Prop := ∀ k u : ℕ, 0 < u →
  let M := (k+1).factorial * primorial (k+2)
  ∃ C L : ℕ, ∀ T ≥ L, ∀ i ≤ k,
    let S := (range T).filter fun t =>
      ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ M*(t+1)-1-j → q^u ≤ T
    ∀ p : ℕ, p.Prime → C < p → p^u ≤ T →
      let d := Nat.log p T / 4
      4^d * (S.filter fun t => p ∣ M*(t+1)-1-i ∧
        ∀ r ≤ d+1, 2*((M*(t+1)-1) % p^r) < p^r).card ≤
      2*3^d * (S.filter fun t => p ∣ M*(t+1)-1-i).card

/-- Exponential decay in the number of available digits absorbs a linear
logarithmic weight uniformly over the base. -/
def H2 : Prop := ∀ A M : ℕ, ∃ u L : ℕ, 0 < u ∧ ∀ T ≥ L,
  ∀ p : ℕ, 2 ≤ p → p^u ≤ T →
    let d := Nat.log p T / 4
    Nat.log 2 (M*T) * A * (2*3^d) ≤ Nat.log 2 p * 4^d

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1.H2 := by
  classical
  intro block decay k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨u,L,hu,hnum⟩ := decay (2*(k+1)) M
  obtain ⟨C,K,hblock⟩ := block k u hu
  refine ⟨u,C,max L K,hu,?_⟩
  intro T hT i hi
  let S := (range T).filter fun t =>
    ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ M*(t+1)-1-j → q^u ≤ T
  intro _ p hp hC hpow
  let d := Nat.log p T / 4
  let D := (S.filter fun t => p ∣ M*(t+1)-1-i).card
  let B := Nat.log 2 (M*T) * (2*(k+1))
  let F := (S.filter fun t => p ∣ M*(t+1)-1-i ∧
    ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r).card
  have hb : 4^d * F ≤ 2*3^d * D := by
    apply le_trans _ (hblock T ((le_max_right L K).trans hT) i hi p hp hC hpow)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro t ht
    obtain ⟨hs,hd,hr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs,hd,fun r _ => hr r⟩
  have hn := hnum T ((le_max_left L K).trans hT) p hp.two_le hpow
  change B * F ≤ Nat.log 2 p * D
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^d by positivity)
  calc
    4^d * (B*F) = B*(4^d*F) := by ring
    _ ≤ B*((2*3^d)*D) := Nat.mul_le_mul_left _ hb
    _ = (B*(2*3^d))*D := by ring
    _ ≤ (Nat.log 2 p * 4^d)*D := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2
