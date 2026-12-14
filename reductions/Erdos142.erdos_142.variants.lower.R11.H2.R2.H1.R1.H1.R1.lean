import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1_H1_R1

open scoped BigOperators

/-- Each letter-count profile has total weight one. Positive equal-slices
density forces a line in sufficiently high dimension. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ m : ℕ,
    let weight := fun x : Fin m → Fin k =>
      (((Finset.univ.filter fun y : Fin m → Fin k =>
        ∀ a : Fin k, (Finset.univ.filter fun i => y i = a).card =
          (Finset.univ.filter fun i => x i = a).card).card : ℕ) : ℝ)⁻¹
    ∀ A : Finset (Fin m → Fin k),
      δ * (∑ x, weight x) ≤ ∑ x ∈ A, weight x →
      ∃ V : Finset (Fin m), V.Nonempty ∧ ∃ w : Fin m → Fin k,
        ∀ t : Fin k, (fun p => if p ∈ V then t else w p) ∈ A

/-- Restricting a uniformly dense family to a coordinate subspace can
retain half its density under the equal-slices distribution. The right
summands are free coordinates, and every free coordinate occurs. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    let weight := fun x : Fin m → Fin k =>
      (((Finset.univ.filter fun y : Fin m → Fin k =>
        ∀ a : Fin k, (Finset.univ.filter fun i => y i = a).card =
          (Finset.univ.filter fun i => x i = a).card).card : ℕ) : ℝ)⁻¹
    ∃ n : ℕ, ∀ B : Finset (Fin n → Fin k), ε * (k : ℝ) ^ n ≤ B.card →
      ∃ c : Fin n → Fin k ⊕ Fin m, (∀ i : Fin m, ∃ p, c p = Sum.inr i) ∧
        ∃ A : Finset (Fin m → Fin k),
          (ε / 2) * (∑ x, weight x) ≤ ∑ x ∈ A, weight x ∧
          ∀ x ∈ A, (fun p => (c p).elim id x) ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1.H1 := by
  classical
  intro hline htransfer k hk ε hε
  obtain ⟨m, hm⟩ := hline k hk (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := htransfer k hk ε hε m
  refine ⟨n, ?_⟩
  intro B hB
  obtain ⟨c, hc, A, hA, hmap⟩ := hn B hB
  obtain ⟨V, ⟨i, hi⟩, w, hw⟩ := hm A hA
  let U := Finset.univ.filter fun p => (c p).elim (fun _ => False) (fun j => j ∈ V)
  obtain ⟨p, hp⟩ := hc i
  refine ⟨U, ⟨p, by simpa [U, hp] using hi⟩, fun q => (c q).elim id w, ?_⟩
  intro t
  have h := hmap _ (hw t)
  convert h using 1
  funext q
  cases he : c q with
  | inl a => simp [U, he]
  | inr j => simp [U, he]

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H1_R1_H1_R1
