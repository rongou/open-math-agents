-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
import Mathlib

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    bs.length = 2 → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C

def H2 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 bs D C hne hpos hD hdvd
  rcases bs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · exact hne rfl
  · have ha : 1 ≤ a := hpos a (by simp)
    have hD_eq : D = (2 : ℤ) ^ (a + 1) - 9 := by
      dsimp only [D]
      simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        add_zero, zero_add]
      ring
    have hC_eq : C = 3 + (2 : ℤ) ^ a := by
      dsimp only [C]
      simp only [List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
      try dsimp only
      ring
    rw [hD_eq] at hD
    rw [hD_eq, hC_eq] at hdvd
    have hle : (2 : ℤ) ^ (a + 1) - 9 ≤ 15 := by
      have hdvd15 : (2 : ℤ) ^ (a + 1) - 9 ∣ 15 := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨2 * k - 1, ?_⟩
        have h2 : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ]; ring
        calc (15 : ℤ) = 2 * (3 + (2 : ℤ) ^ a) - ((2 : ℤ) ^ (a + 1) - 9) := by
              rw [h2]; ring
          _ = 2 * (((2 : ℤ) ^ (a + 1) - 9) * k) - ((2 : ℤ) ^ (a + 1) - 9) := by rw [hk]
          _ = ((2 : ℤ) ^ (a + 1) - 9) * (2 * k - 1) := by ring
      exact Int.le_of_dvd (by norm_num) hdvd15
    by_cases ha4 : a < 4
    · have ha13 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha13 with rfl | rfl | rfl
      · norm_num at hD
      · norm_num at hD
      · rcases hdvd with ⟨k, hk⟩
        norm_num at hk
        omega
    · have hpow : ∀ m : ℕ, (32 : ℤ) ≤ (2 : ℤ) ^ (m + 5) := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih => rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; linarith
      have h5 := hpow (a - 4)
      rw [show a - 4 + 5 = a + 1 by omega] at h5
      linarith
  · rcases cs with _ | ⟨c, cs'⟩
    · exact h1 [a, b] (by simp) hpos hD hdvd
    · exact h2 (a :: b :: c :: cs') (by simp only [List.length_cons]; omega) hpos hD hdvd

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1
