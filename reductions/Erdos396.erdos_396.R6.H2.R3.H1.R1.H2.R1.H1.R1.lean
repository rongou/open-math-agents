import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1

/-! Recover smooth runs by inclusion–exclusion on large prime factors. -/
namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1

open Finset Nat Filter
open scoped Classical Topology

/-- Density of integers having a prime factor above the threshold. -/
def H1 : Prop := ∀ u : ℕ, 0 < u → ∃ b : ℝ,
  Tendsto (fun T : ℕ => (((range T).filter fun t =>
    ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u).card : ℝ) / T) atTop (𝓝 b)

/-- Joint upper tails at distinct shifts factor asymptotically. -/
def H2 : Prop := ∀ u : ℕ, 0 < u → ∀ S : Finset ℕ,
  Tendsto (fun T : ℕ =>
    (((range T).filter fun t => ∀ i ∈ S,
      ∃ p : ℕ, p.Prime ∧ p ∣ t+1+i ∧ T < p^u).card : ℝ) / T -
    ((((range T).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ p ∣ t+1 ∧ T < p^u).card : ℝ) / T)^S.card)
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1.H1 := by
  classical
  intro single joint u hu
  obtain ⟨b, hb⟩ := single u hu
  refine ⟨1-b, ?_⟩
  let bad (T t i : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ t+1+i ∧ T < p^u
  let cell (A B : Finset ℕ) (T : ℕ) := (range T).filter fun t =>
    (∀ i ∈ A, ¬ bad T t i) ∧ ∀ i ∈ B, bad T t i
  have mixed (A : Finset ℕ) : ∀ B : Finset ℕ, Disjoint A B →
      Tendsto (fun T => ((cell A B T).card : ℝ) / T) atTop
        (𝓝 ((1-b)^A.card * b^B.card)) := by
    induction A using Finset.induction_on with
    | empty =>
      intro B _
      simpa [cell, bad] using ((joint u hu B).add (hb.pow B.card))
    | @insert i A hi ih =>
      intro B hd
      have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hd (mem_insert_self _ _) h
      have hAB : Disjoint A B := hd.mono_left (subset_insert _ _)
      have hABi : Disjoint A (insert i B) := by
        rw [Finset.disjoint_left] at hAB ⊢
        intro j hj h
        rcases mem_insert.mp h with rfl | hjB
        · exact hi hj
        · exact hAB hj hjB
      have partition (T : ℕ) :
          (cell (insert i A) B T).card + (cell A (insert i B) T).card = (cell A B T).card := by
        have hunion : cell (insert i A) B T ∪ cell A (insert i B) T = cell A B T := by
          ext t
          simp [cell]
          tauto
        have hdis : Disjoint (cell (insert i A) B T) (cell A (insert i B) T) := by
          rw [Finset.disjoint_left]
          intro t ht ht'
          simp [cell] at ht ht'
          exact ht.2.1.1 ht'.2.2.1
        rw [← card_union_of_disjoint hdis, hunion]
      have split (T : ℕ) : ((cell (insert i A) B T).card : ℝ) / T =
          (cell A B T).card / (T : ℝ) - (cell A (insert i B) T).card / (T : ℝ) := by
        rw [← sub_div, ← partition T, Nat.cast_add, add_sub_cancel_right]
      simp_rw [split]
      convert (ih B hAB).sub (ih (insert i B) hABi) using 2
      rw [card_insert_of_notMem hi, card_insert_of_notMem hiB, pow_succ, pow_succ b]
      ring
  intro m
  simpa [cell, bad] using mixed (range m) ∅ (by simp)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H1_R1
