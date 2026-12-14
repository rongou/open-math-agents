import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R1.H1.R1 of step Erdos687.erdos_687.variants.maier_pomerance.R1.H1.
-- Credit: @PetrouilFan

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1

open Asymptotics Erdos687 Filter
open scoped Topology

/-- Strictly stronger open core: the Maier-Pomerance estimate with no log-log factor (C = 0). -/
def H1 : Prop :=
  (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ))

/-- Proved transfer: `loglog x ^ 0 = 1`, so `C = 0` witnesses the parent's existential H1. -/
def H2 : Prop :=
  ((fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ))) →
  ∃ C : ℝ, 0 ≤ C ∧
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 : ℝ) * Real.log (Real.log x) ^ C)

lemma transfer_is_proved : H2 := by
  intro hY
  refine ⟨0, le_rfl, ?_⟩
  simpa using hY

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1
