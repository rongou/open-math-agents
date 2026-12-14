import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1

open Finset Filter

/-- Dyadic form of the quasipolynomial density bound for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 (2 ^ (s ^ C)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      2 ^ s * A.card < 2 ^ (s ^ C)

/-- Some color fiber attains at least the average size in any finite set. -/
def H2 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (A : Finset ℕ) (c : ℕ → Fin r),
    ∃ j : Fin r, A.card ≤ r * (A.filter (fun x => c x = j)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2.H1 := by
  intro hdensity hfiber k hk
  obtain ⟨C, hC⟩ := hdensity k hk
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs
  intro c
  let I := Icc 1 (2 ^ (s ^ C))
  obtain ⟨j, hj⟩ := hfiber (2 ^ s) (by positivity) I c
  let A := I.filter (fun x => c x = j)
  have hcard : 2 ^ (s ^ C) ≤ 2 ^ s * A.card := by
    simpa only [I, Nat.card_Icc, Nat.add_sub_cancel] using hj
  have hex : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    by_contra h
    exact (Nat.not_lt_of_ge hcard) (hs A (filter_subset _ _) h)
  obtain ⟨a, d, hd, ha⟩ := hex
  have hzero := (mem_filter.mp (ha 0 (by omega))).2
  simp only [zero_mul, add_zero] at hzero
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hm, hc⟩ := mem_filter.mp (ha i hi)
  exact ⟨hm, hc.trans hzero.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1
