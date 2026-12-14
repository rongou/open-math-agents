import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1

open scoped Classical

-- A generic projection separates the stereographic images.
def H1 : Prop :=
  ∀ U : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    ∃ t : ℝ, Set.InjOn (fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)) (↑U)

-- A pair of distinct points determines the normalized line uniquely.
def H2 : Prop :=
  ∀ U C : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n ∈ C, n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
    let I := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
    ∀ n ∈ C, ∀ m ∈ C, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      I n u → I n v → I m u → I m v → n = m

-- Ordered extraction for a linear four-uniform incidence system.
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (α β : Type) (U : Finset α) (C : Finset β) (I : β → α → Prop) (h : α → ℝ),
      M ≤ U.card → Set.InjOn h (↑U) →
      (∀ n ∈ C, (U.filter (I n)).card = 4) →
      (∀ n ∈ C, ∀ m ∈ C, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        I n u → I n v → I m u → I m v → n = m) →
      η * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ (D : Finset β) (cut : Fin 3 → ℝ), D ⊆ C ∧ δ * (U.card : ℝ) ^ 2 ≤ D.card ∧
        StrictMono cut ∧ ∀ n ∈ D, ∀ i : Fin 3,
          (U.filter (fun u => I n u ∧ h u < cut i)).card = i.val + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2.H1 := by
  intro project unique extract η hη
  obtain ⟨δ, hδ, M, hM⟩ := extract η hη
  refine ⟨δ, hδ, M, ?_⟩
  intro U C hsize hsphere hlines hdense
  obtain ⟨t, ht⟩ := project U hsphere
  let I := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  obtain ⟨D, cut, hsub, hlarge, hmono, hcounts⟩ :=
    hM _ _ U C I _ hsize ht (fun n hn => (hlines n hn).2)
      (unique U C hsphere (fun n hn => (hlines n hn).1)) hdense
  exact ⟨D, t, cut, hsub, hlarge, hmono, hcounts⟩

end OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R1
