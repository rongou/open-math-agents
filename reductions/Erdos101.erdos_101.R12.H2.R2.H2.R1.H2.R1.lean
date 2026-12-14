import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/- Choose a generic projective chart so that distinct determined lines have
distinct finite slopes. The finite incidence pattern can be realized over
the real algebraic numbers by real closed field transfer. Dualize each
point to an affine function. At the time corresponding to a counted line,
its four points give a single collision and three lost image values. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²),
    (∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (u v w : ℝ),
    ∃ (a b : Fin S.card → ℝ) (T : Finset ℝ),
      (∀ i, IsAlgebraic ℚ (a i) ∧ IsAlgebraic ℚ (b i)) ∧
      Function.Injective a ∧
      (∀ t : ℝ, S.card ≤ (Finset.univ.image (fun i => a i * t + b i)).card + 3) ∧
      (∀ t ∈ T, (Finset.univ.image (fun i => a i * t + b i)).card + 3 = S.card) ∧
      (∀ t : ℝ, ∀ i j k l, i ≠ j → k ≠ l →
        a i * t + b i = a j * t + b j → a k * t + b k = a l * t + b l →
        a i * t + b i = a k * t + b k) ∧
      ((S ×ˢ S).filter fun p => f p.1 < u ∧ w < f p.2 ∧
        ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
          (1-s) • p.1 + s • p.2 ∈ S ∧ (1-t) • p.1 + t • p.2 ∈ S ∧
          u < f ((1-s) • p.1 + s • p.2) ∧ f ((1-s) • p.1 + s • p.2) < v ∧
          v < f ((1-t) • p.1 + t • p.2) ∧ f ((1-t) • p.1 + t • p.2) < w).card ≤ T.card

/- Sparsity of times of maximal image loss in a one-parameter family of
linear evaluations. The last condition allows only one repeated value at
each time, so loss three is a single fourfold coincidence. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (a b : Fin n → ℝ) (T : Finset ℝ),
      (∀ i, IsAlgebraic ℚ (a i) ∧ IsAlgebraic ℚ (b i)) →
      Function.Injective a →
      (∀ t : ℝ, n ≤ (Finset.univ.image (fun i => a i * t + b i)).card + 3) →
      (∀ t ∈ T, (Finset.univ.image (fun i => a i * t + b i)).card + 3 = n) →
      (∀ t : ℝ, ∀ i j k l, i ≠ j → k ≠ l →
        a i * t + b i = a j * t + b j → a k * t + b k = a l * t + b l →
        a i * t + b i = a k * t + b k) →
      (T.card : ℝ) < δ * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1.H2 := by
  intro encode bound δ hδ
  obtain ⟨N, hN⟩ := bound δ hδ
  refine ⟨N, ?_⟩
  intro S hn hf f u v w
  obtain ⟨a, b, T, hab, ha, hmin, hT, huniq, hcard⟩ := encode S hf f u v w
  exact lt_of_le_of_lt (Nat.cast_le.mpr hcard) (hN S.card hn a b T hab ha hmin hT huniq)

end OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H2_R1
