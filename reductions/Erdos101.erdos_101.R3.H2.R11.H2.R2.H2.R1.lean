import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Sparse directed incidences on four-point lines avoiding the anchor set. -/
def H1 : Prop :=
  ∀ t C q : ℕ, 0 < t → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    t * (∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card) < T.card ^ 2

/-- Each color fiber lies on at most one secant per other anchor, plus
the anchor itself. Each neighbor edge extends to a colored rectangle
by choosing another pole and a point in the same fiber. Lines through
an anchor account for at most twelve directed edges per line. -/
def H2 : Prop :=
  ∀ T B : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    ∀ f : ℝ² → ℝ², (∀ x ∈ T, f x ∈ B ∧
      (f x = x ∨ ∃ b ∈ B, f x ≠ b ∧ x ∈ line[ℝ,f x,b])) →
    let D := fun x : ℝ² => T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)
    B.card * (∑ yz ∈ T.offDiag, ∑ a ∈ B,
      ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card) ≤
      4 * B.card ^ 2 * T.card * ((∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card) + 12 * B.card * T.card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2.H2 := by
  intro sparse count t C q ht
  let k := 8 * (C+1) * t
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨M, hM⟩ := sparse k C q hk
  refine ⟨max M ((12*k)^2*C+1), ?_⟩
  intro T B size cap sub budget gen supp f hf
  have hs := hM T B (by omega) cap sub budget gen supp
  have hc := count T B cap sub f hf
  let E := (∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∀ a ∈ B, a ∉ line[ℝ,x,y]).card)
  change k * E < T.card^2 at hs
  have hn : 0 < T.card := by omega
  have hb : 12*k*B.card ≤ T.card := by
    have hh : (12*k*B.card)^2 ≤ T.card^2 := calc
      _ = (12*k)^2 * B.card^2 := by ring
      _ ≤ (12*k)^2 * (C*T.card) := Nat.mul_le_mul_left _ budget
      _ ≤ T.card*T.card := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    nlinarith only [hh]
  have hsum : k * (E + 12*B.card*T.card) < 2*T.card^2 := by
    nlinarith only [hs, Nat.mul_le_mul_right T.card hb]
  calc
    _ = t * (B.card * _) := by rw [Nat.mul_assoc]
    _ ≤ t * (4 * B.card^2 * T.card * (E + 12*B.card*T.card)) :=
      Nat.mul_le_mul_left t hc
    _ ≤ 4*t*C * (E + 12*B.card*T.card) * T.card^2 := by
      nlinarith only [Nat.mul_le_mul_right (4*t*T.card*(E+12*B.card*T.card)) budget]
    _ < T.card^4 := by
      have hcoef : 2*(4*t*C) ≤ k := by dsimp [k]; nlinarith
      have hhalf := Nat.mul_le_mul_right (E+12*B.card*T.card) hcoef
      have hh : 4*t*C*(E+12*B.card*T.card) < T.card^2 := by nlinarith only [hhalf, hsum]
      simpa only [← pow_add] using Nat.mul_lt_mul_of_pos_right hh (pow_pos hn 2)

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2_H2_R1
