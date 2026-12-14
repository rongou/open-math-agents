import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3: split off c = D(k+1): the T/B term is at most T/2, and for T at least 16c^2(M+1) both 4c*sqrt(MT) and 4c stay below T
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  show ∀ D k B M : ℕ, 0 < D → 2 * D * (k + 1) ≤ B → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T
  intro D k B M hD hB
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = D * (k + 1) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact Nat.mul_pos hD (Nat.succ_pos k)
  have hB2 : 2 * c ≤ B := by
    have e0 : 2 * c = 2 * D * (k + 1) := by rw [hc]; ring
    omega
  refine ⟨16 * (c * c) * (M + 1), ?_⟩
  intro T hT
  obtain ⟨s, hs0⟩ : ∃ s : ℕ, s = Nat.sqrt (M * T) := ⟨_, rfl⟩
  have e : D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) = c * (T / B) + c * s + c := by
    rw [hc, hs0]
    ring
  rw [e]
  have h1 : 2 * (c * (T / B)) ≤ T := by
    calc 2 * (c * (T / B)) = (2 * c) * (T / B) := by ring
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ hB2
      _ ≤ T := Nat.mul_div_le T B
  have hs : s * s ≤ M * T := by
    rw [hs0]
    exact Nat.sqrt_le (M * T)
  have h2 : 4 * (c * s) ≤ T := by
    by_contra hcon
    have hcon' : T < 4 * (c * s) := by omega
    have a1 : T * T < (4 * (c * s)) * (4 * (c * s)) := Nat.mul_self_lt_mul_self hcon'
    have a2 : (4 * (c * s)) * (4 * (c * s)) = 16 * (c * c) * (s * s) := by ring
    have a3 : 16 * (c * c) * (s * s) ≤ 16 * (c * c) * (M * T) := Nat.mul_le_mul_left _ hs
    have a4 : 16 * (c * c) * (M * T) ≤ (16 * (c * c) * (M + 1)) * T := by
      have e4 : 16 * (c * c) * (M * T) = (16 * (c * c) * M) * T := by ring
      rw [e4]
      exact Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ (Nat.le_succ M))
    have a5 : (16 * (c * c) * (M + 1)) * T ≤ T * T := Nat.mul_le_mul_right T hT
    have a6 : T * T < T * T := by
      calc T * T < (4 * (c * s)) * (4 * (c * s)) := a1
        _ = 16 * (c * c) * (s * s) := a2
        _ ≤ 16 * (c * c) * (M * T) := a3
        _ ≤ (16 * (c * c) * (M + 1)) * T := a4
        _ ≤ T * T := a5
    exact lt_irrefl _ a6
  have h3 : 4 * c < T := by
    have q1 : c ≤ c * c := Nat.le_mul_self c
    have q2 : 16 * (c * c) * (M + 1) = 16 * (c * c) + 16 * (c * c) * M := by ring
    rw [q2] at hT
    omega
  omega
