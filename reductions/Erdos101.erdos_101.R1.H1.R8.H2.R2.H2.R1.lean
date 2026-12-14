import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2

/-! Prune low-incidence points before testing monomial evaluations on each strip. -/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Peel vertices of low degree in the four-partite transversal hypergraph.
At most four times n vertices can be deleted. -/
def H1 : Prop :=
  ∀ (ε : ℝ) (n : ℕ) (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ × ℝ)),
    0 < ε → 0 < n → (∀ i, (B i).card ≤ n) →
    ε * (n : ℝ)^2 ≤ E.card →
    (∀ e ∈ E, ∀ i, ∃ p ∈ B i, p 1 = e.1 * p 0 + e.2) →
    ∃ (C : Fin 4 → Finset ℝ²) (F : Finset (ℝ × ℝ)),
      F ⊆ E ∧ (∀ i, C i ⊆ B i) ∧ ε / 2 * (n : ℝ)^2 ≤ F.card ∧
      (∀ e ∈ F, ∀ i, ∃ p ∈ C i, p 1 = e.1 * p 0 + e.2) ∧
      ∀ i, ∀ p ∈ C i, ε / 8 * n ≤
        (F.filter fun e => p 1 = e.1 * p 0 + e.2).card

/-- Geometric inverse problem on the surviving pencils. A positive fraction
of their centers in each strip obey a common bivariate relation. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (C : Fin 4 → Finset ℝ²) (F : Finset (ℝ × ℝ)),
      N ≤ n → (∀ i, (C i).card ≤ n) →
      NonCollinearFor 5 (⋃ i, (C i : Set ℝ²)) →
      (∀ i k, i < k → ∀ p ∈ C i, ∀ q ∈ C k, p 0 < q 0) →
      α * (n : ℝ)^2 ≤ F.card →
      (∀ e ∈ F, ∀ i, ∃ p ∈ C i, p 1 = e.1 * p 0 + e.2) →
      (∀ i, ∀ p ∈ C i, α * n ≤ (F.filter fun e => p 1 = e.1 * p 0 + e.2).card) →
      ∀ j : Fin 4, ∃ U ⊆ C j, c * n ≤ U.card ∧
        ∃ a : Fin (d+1) × Fin (d+1) → ℝ, a ≠ 0 ∧
          ∀ p ∈ U, (∑ k, a k * (p 0 ^ k.1.val * p 1 ^ k.2.val)) = 0

/-- Every ordered sample from the annihilated subset gives a singular
matrix, by its common nonzero right kernel vector. -/
def H3 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (V U : Finset ℝ²)
    (v : ℝ² → I → ℝ) (a : I → ℝ), U ⊆ V → a ≠ 0 →
    (∀ p ∈ U, (∑ k, a k * v p k) = 0) →
    U.card ^ Fintype.card I ≤
      (Finset.univ.filter fun q : I → ↥V => Matrix.det (fun i => v (q i).val) = 0).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H2 := by
  intro peel capture samples ε hε
  obtain ⟨d,c,hc,N,core⟩ := capture (ε/8) (by positivity)
  let I := Fin (d+1) × Fin (d+1)
  refine ⟨d, c ^ Fintype.card I, by positivity, max 1 N, ?_⟩
  intro n B E hn hB hcap hord hE hmeet j
  obtain ⟨C,F,_,hsub,hmass,hmeet',hdeg⟩ := peel ε n B E hε (by omega) hB hE hmeet
  have hcap' : NonCollinearFor 5 (⋃ i, (C i : Set ℝ²)) :=
    NonCollinearFor.subset (Set.iUnion_mono fun i => Finset.coe_subset.mpr (hsub i)) hcap
  obtain ⟨U,hU,hsize,a,ha,hrel⟩ := core n C F (by omega)
    (fun i => (Finset.card_le_card (hsub i)).trans (hB i)) hcap'
    (fun i k hik p hp q hq => hord i k hik p (hsub i hp) q (hsub k hq))
    ((mul_le_mul_of_nonneg_right (by linarith : ε/8 ≤ ε/2) (sq_nonneg _)).trans hmass)
    hmeet' hdeg j
  let v (p : ℝ²) (k : I) := p 0 ^ k.1.val * p 1 ^ k.2.val
  have h := samples I (B j) U v a (hU.trans (hsub j)) ha hrel
  change c ^ Fintype.card I * (n : ℝ) ^ Fintype.card I ≤ _
  rw [← mul_pow]
  have hcast := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_pow] at hcast
  exact (pow_le_pow_left₀ (mul_nonneg hc.le (Nat.cast_nonneg n)) hsize (Fintype.card I)).trans hcast

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
