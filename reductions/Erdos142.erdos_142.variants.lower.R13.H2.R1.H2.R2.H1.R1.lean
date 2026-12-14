import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1

open Filter

/-- An extremal bound on the size of a progression-free subset at dyadic scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ (m ^ C)) →
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ S) →
      2 ^ m * S.card < 2 ^ (m ^ C)

/-- A finite coloring of an interval has a fiber at least as large as the average. -/
def H2 : Prop :=
  ∀ N r : ℕ, 0 < r → ∀ c : ℕ → Fin r, ∃ t : Fin r,
    N ≤ r * ((Finset.Icc 1 N).filter (fun x => c x = t)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2.H1 := by
  classical
  intro extremal pigeon k hk
  obtain ⟨C, hC⟩ := extremal k hk
  refine ⟨C, ?_⟩
  filter_upwards [hC] with m hm
  intro c
  obtain ⟨t, ht⟩ := pigeon (2 ^ (m ^ C)) (2 ^ m) (by positivity) c
  let S := (Finset.Icc 1 (2 ^ (m ^ C))).filter (fun x => c x = t)
  have hprog : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    by_contra! h
    exact (Nat.not_lt_of_ge ht) (hm S (Finset.filter_subset _ _) h)
  obtain ⟨a, d, hd, hp⟩ := hprog
  have ha : a ∈ S := by simpa using hp 0 (by omega)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp (hp i hi)
  exact ⟨hx, hc.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1
