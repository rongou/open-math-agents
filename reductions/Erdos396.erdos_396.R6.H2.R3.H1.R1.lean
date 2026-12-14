import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1

open Finset Nat
open scoped Classical

/-- One shifted form has a positive lower density of smooth values. -/
def H1 : Prop := ∀ k u i : ℕ, 0 < u → i ≤ k →
  let M := (k+1).factorial * primorial (k+2)
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
    b * T ≤ ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T).card

/-- One-sided decorrelation between a smooth prefix and the next smooth
shift, measured against the product of their empirical densities. -/
def H2 : Prop := ∀ k u j : ℕ, 0 < u → j ≤ k →
  let M := (k+1).factorial * primorial (k+2)
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T ≥ N,
    let good := fun (t i : ℕ) => ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T
    let A := (range T).filter fun t => ∀ i < j, good t i
    let B := (range T).filter fun t => good t j
    (A.card : ℝ) * B.card ≤ T * ((A ∩ B).card : ℝ) + ε * T^2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3.H1 := by
  classical
  intro marginal correlation k u hu
  let M := (k+1).factorial * primorial (k+2)
  let good := fun (T t i : ℕ) => ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T
  let prefixSet := fun (T j : ℕ) => (range T).filter fun t => ∀ i < j, good T t i
  have lower (j : ℕ) (hj : j ≤ k+1) :
      ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N, a*T ≤ (prefixSet T j).card := by
    induction j with
    | zero =>
      exact ⟨1, by norm_num, 0, fun T _ => by simp [prefixSet]⟩
    | succ j ih =>
      have hjk : j ≤ k := by omega
      obtain ⟨a, ha, N, hN⟩ := ih (by omega)
      obtain ⟨b, hb, P, hP⟩ := marginal k u j hu hjk
      obtain ⟨Q, hQ⟩ := correlation k u j hu hjk (a*b/2) (by positivity)
      refine ⟨a*b/2, by positivity, max 1 (max N (max P Q)), ?_⟩
      intro T hT
      simp only [max_le_iff] at hT
      let B := (range T).filter fun t => good T t j
      have hB : b*T ≤ B.card := hP T hT.2.2.1
      have hprod := mul_le_mul (hN T hT.2.1) hB (by positivity) (by positivity)
      have eqSets : prefixSet T j ∩ B = prefixSet T (j+1) := by
        ext t
        simp only [prefixSet, B, mem_inter, mem_filter, Nat.forall_lt_succ_right]
        tauto
      have h := hQ T hT.2.2.2
      change (prefixSet T j).card * (B.card : ℝ) ≤
        T * ((prefixSet T j ∩ B).card : ℝ) + a*b/2 * (T : ℝ)^2 at h
      rw [eqSets] at h
      have hpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
      apply le_of_mul_le_mul_left (a := (T : ℝ)) _ hpos
      nlinarith only [hprod.trans h]
  obtain ⟨a, ha, N, hN⟩ := lower (k+1) le_rfl
  refine ⟨a, ha, fun L => ⟨max L N, le_max_left .., ?_⟩⟩
  simpa only [prefixSet, Nat.lt_succ_iff, good, M] using hN (max L N) (le_max_right ..)

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1
