import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R3

/-! Four-color thinning of packed pencils. -/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Color each block independently and give each uncovered point its own
independent color. A transversal four-point line receives all four colors
with probability 24/256. Averaging first over colors and then over marked
points retains a positive density of pencils. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧
    ∀ (S M U : Finset ℝ²) (Q : ℝ² → Finset ℝ²), M ⊆ S → η*S.card ≤ M.card →
    (∀ w ∈ U, ∀ v ∈ U, w ≠ v → Disjoint (Q w) (Q v)) →
    (∀ p ∈ M, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ w ∈ U, ((Q w).filter (fun q => q ∈ L)).card ≤ 1) →
    ∃ χ : ℝ² → Fin 4, (∀ w ∈ U, ∀ x ∈ Q w, ∀ y ∈ Q w, χ x = χ y) ∧
    ∃ T ⊆ M, δ*S.card ≤ T.card ∧
      ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ*S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ((S.filter (fun q => q ∈ L)).image χ).card = 4

/-- Curve capture for pencils of transversals of four fixed color classes
with each packed common neighbor the same color as its companions. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k → ∃ d e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S M : Finset ℝ², N ≤ S.card → M ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → η * S.card ≤ M.card →
      ∀ (as : List ℝ²) (U : Finset ℝ²) (f : ℝ² → ℝ² → Fin 2 → ℝ²),
        as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) →
        (∀ a ∈ as, a ∈ S) →
        (∀ a ∈ as, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
          (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) →
        U ⊆ S →
        S.card ≤ (2*k)*(4*k)^as.length *
          (2 * ((1 + 2 * as.length) * (1 + 3 * as.length))) * U.card →
        (∀ a ∈ as, ∀ w ∈ U, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ a ∈ as, ∀ w ∈ U, ∀ i,
          f a w i ∈ S ∧ f a w i ∉ U ∧ f a w i ∉ as ∧ f a w i ∈ line[ℝ, a, w]) →
        Set.InjOn (fun t : ℝ² × ℝ² × Fin 2 => f t.1 t.2.1 t.2.2)
          ((as.toFinset : Set ℝ²) ×ˢ ((U : Set ℝ²) ×ˢ Set.univ)) →
        ∀ χ : ℝ² → Fin 4,
        (∀ a ∈ as, ∀ w ∈ U, ∀ i, χ (f a w i) = χ w) →
        (∀ p ∈ M, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ((S.filter (fun q => q ∈ L)).image χ).card = 4) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
          c * S.card ≤ (M.filter fun p => eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H2 := by
  intro color capture η hη k hk
  obtain ⟨δ, hδ, hδη, pick⟩ := color η hη
  obtain ⟨d,e,c,hc,N,cap⟩ := capture δ hδ k hk
  refine ⟨d,e,c,hc,N,?_⟩
  intro S M hN hMS h5 hM as U f hlen has ha hdet hUS hsize hline hf hi hp
  let pairs := as.toFinset ×ˢ (Finset.univ : Finset (Fin 2))
  let Q (w : ℝ²) := insert w (pairs.image (fun v => f v.1 w v.2))
  have anchor {v : ℝ² × Fin 2} (hv : v ∈ pairs) : v.1 ∈ as :=
    List.mem_toFinset.mp (Finset.mem_product.mp hv).1
  have disj : ∀ w ∈ U, ∀ v ∈ U, w ≠ v → Disjoint (Q w) (Q v) := by
    intro w hw v hv hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with he | hy
      · exact hne he
      · obtain ⟨j,hj,rfl'⟩ := Finset.mem_image.mp hy
        exact (hf _ (anchor hj) _ hv j.2).2.1 (rfl' ▸ hw)
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hy with he | hy
      · exact (hf _ (anchor hi') _ hw i.2).2.1 (he ▸ hv)
      · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hy
        have eq := @hi (i.1,w,i.2) ⟨(Finset.mem_product.mp hi').1,hw,Set.mem_univ _⟩
          (j.1,v,j.2) ⟨(Finset.mem_product.mp hj).1,hv,Set.mem_univ _⟩ he.symm
        exact hne (congrArg (fun t : ℝ² × ℝ² × Fin 2 => t.2.1) eq)
  obtain ⟨χ,hχ,T,hTM,hT,stars⟩ := pick S M U Q hMS hM disj hp
  obtain ⟨F,hF,hd,hr⟩ := cap S T hN (hTM.trans hMS) h5 hT as U f hlen has
    (fun a h => by
      obtain ⟨A,hA,hl⟩ := ha a h
      exact ⟨A,(mul_le_mul_of_nonneg_right hδη (Nat.cast_nonneg _)).trans hA,hl⟩)
    hdet hUS hsize hline hf hi χ (by
      intro a ah w wh i
      apply hχ w wh _ _ w (Finset.mem_insert_self ..)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(a,i),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ah,Finset.mem_univ _⟩,rfl⟩)) stars
  exact ⟨F,hF,hd,hr.trans (by
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) hTM))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3_H2_R1
