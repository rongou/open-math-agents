import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H1_R1

open Erdos142

/-- Density Hales–Jewett for the alphabet of size k. A nonempty set of
coordinates varies synchronously and all remaining letters are fixed. -/
def H1 : Prop :=
  ∀ k q : ℕ, 3 ≤ k → 0 < q → ∃ d : ℕ,
    ∀ S : Finset (Fin d → Fin k), k ^ d ≤ q * S.card →
      ∃ (I : Finset (Fin d)) (w : Fin d → Fin k), I.Nonempty ∧
        ∀ a : Fin k, (fun i => if i ∈ I then a else w i) ∈ S

/-- Average translates of the digit-sum map against an extremal set.
With N large compared to the digit-sum range, boundary losses cost at
most half the density. A line would map to a progression of step I.card. -/
def H2 : Prop :=
  ∀ k q d L : ℕ, 3 ≤ k → 0 < q → ∃ N : ℕ, L ≤ N ∧
    (N < q * r k N → ∃ S : Finset (Fin d → Fin k),
      k ^ d ≤ (2 * q) * S.card ∧
      ∀ (I : Finset (Fin d)) (w : Fin d → Fin k), I.Nonempty →
        ¬ ∀ a : Fin k, (fun i => if i ∈ I then a else w i) ∈ S)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2.H1 := by
  intro lines transfer k hk _ j L
  let q : ℕ := 2 ^ (3 * j)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨d, hd⟩ := lines k (2 * q) hk (by omega)
  obtain ⟨N, hL, hN⟩ := transfer k q d L hk hq
  refine ⟨N, hL, ?_⟩
  change q * r k N ≤ N
  by_contra! h
  obtain ⟨S, hsize, hfree⟩ := hN h
  obtain ⟨I, w, hI, hline⟩ := hd S hsize
  exact hfree I w hI hline

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H1_R1
