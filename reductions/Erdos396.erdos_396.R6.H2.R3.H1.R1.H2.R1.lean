import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1

open Finset Nat Filter
open scoped Classical Topology

/-- The unrestricted density of a run of smooth integers factors by run length. -/
def H1 : Prop := ∀ u : ℕ, 0 < u → ∃ d : ℝ, ∀ m : ℕ,
  Tendsto (fun T : ℕ => (((range T).filter fun t =>
    ∀ i < m, ∀ p : ℕ, p.Prime → p ∣ t+1+i → p^u ≤ T).card : ℝ) / T)
    atTop (𝓝 (d^m))

/-- Sampling the right endpoint in a fixed progression preserves the run density. -/
def H2 : Prop := ∀ q a m u : ℕ, 0 < q → 0 < u →
  Tendsto (fun T : ℕ =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T -
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ t+1+i → p^u ≤ T).card : ℝ) / T) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1.H2 := by
  classical
  intro runs progression k u j hu hj
  let M := (k+1).factorial * primorial (k+2)
  have hM : 0 < M := Nat.mul_pos (factorial_pos _) (primorial_pos _)
  obtain ⟨d, hd⟩ := runs u hu
  let good := fun T t i => ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T
  let block := fun (T a m : ℕ) => (range T).filter fun t =>
    ∀ i < m, good T t (a+i)
  have limit (a m : ℕ) : Tendsto (fun T => ((block T a m).card : ℝ) / T)
      atTop (𝓝 (d^m)) := by
    simpa [block, good, Nat.sub_sub, Nat.add_assoc] using ((progression M a m u hM hu).add (hd m))
  let A := fun T => block T 0 j
  let B := fun T => (range T).filter fun t => good T t j
  have hB (T : ℕ) : block T j 1 = B T := by simp [block, B]
  have hAB (T : ℕ) : A T ∩ B T = block T 0 (j+1) := by
    ext t
    simp only [A, B, block, mem_inter, mem_filter, zero_add, Nat.forall_lt_succ_right]
    tauto
  have hlim := ((limit 0 j).mul (limit j 1)).sub (limit 0 (j+1))
  simp only [hB, pow_succ, pow_zero, one_mul, sub_self] at hlim
  change ∀ ε : ℝ, 0 < ε → _
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨max N 1, ?_⟩
  intro T hT
  have ht : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have h := hN T (by omega)
  change (A T).card / (T : ℝ) * ((B T).card / (T : ℝ)) -
    (block T 0 (j+1)).card / (T : ℝ) < ε at h
  rw [← hAB] at h
  field_simp [ht.ne'] at h
  have eqA : (range T).filter (fun t => ∀ i < j, good T t i) = A T := by simp [A, block]
  change (((range T).filter fun t => ∀ i < j, good T t i).card : ℝ) * (B T).card ≤ _
  rw [eqA]
  change (A T).card * ((B T).card : ℝ) ≤ T * ((A T ∩ B T).card : ℝ) + ε * (T : ℝ)^2
  nlinarith only [h]

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1
