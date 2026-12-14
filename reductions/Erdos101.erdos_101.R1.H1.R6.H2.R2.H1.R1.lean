import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Put two anchors at infinity and one at the origin. Each exceptional
ray contains at most three common neighbors besides its anchor. -/
def H1 : Prop :=
  ∀ S B W : Finset ℝ², B ⊆ S → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ¬ Collinear ℝ (B : Set ℝ²) →
    (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²),
      let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
      let U := (S.filter (fun p => (φ (1,p)).1 ≠ 0)).image f
      (∀ i : Fin 2, ∀ t : ℝ, (U.filter (fun u => u i = t)).card ≤ 3) ∧
      ∃ V ⊆ U, W.card ≤ V.card + 16 ∧
        ∀ v ∈ V, (∀ i : Fin 2, (U.filter (fun u => u i = v i)).card = 3) ∧
          v ≠ 0 ∧ line[ℝ,0,v] ∈ linesWithPointsFor 4 (U : Set ℝ²)

/-- In any affine chart, finite point sets lose at most four points and
each surviving pencil loses at most one line per removed point. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)),
    NonCollinearFor 5 (S : Set ℝ²) →
    let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
    let keep (T : Finset ℝ²) := T.filter (fun p => (φ (1,p)).1 ≠ 0)
    let U := (keep S).image f
    U.card ≤ S.card ∧ NonCollinearFor 5 (U : Set ℝ²) ∧
    (∀ T ⊆ S, T.card ≤ ((keep T).image f).card + 4) ∧
    ∀ p ∈ keep S, ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ D : Finset (AffineSubspace ℝ ℝ²), A.card ≤ D.card + 4 ∧
        ∀ L ∈ D, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H1 := by
  intro frame transport τ δ ht hd _
  obtain ⟨N,hn⟩ := exists_nat_ge (max (8 / τ) (32 / δ))
  refine ⟨max 8 N,?_⟩
  intro S T B W hs ts bs ws nc bc mass wm links stars
  obtain ⟨φ,cap,V,vu,loss,good⟩ := frame S B W bs ws nc bc links
  let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
  let keep (X : Finset ℝ²) := X.filter (fun p => (φ (1,p)).1 ≠ 0)
  let U := (keep S).image f
  have subset : keep T ⊆ keep S := filter_subset_filter _ ts
  obtain ⟨ub,unc,bound,pencils⟩ := transport S φ nc
  have us := bound S (Subset.rfl)
  have pt := bound T ts
  change S.card ≤ U.card + 4 at us
  change T.card ≤ ((keep T).image f).card + 4 at pt
  have sn : (N : ℝ) ≤ S.card := by exact_mod_cast (le_max_right 8 N).trans hs
  have x := (div_le_iff₀ ht).mp ((le_max_left _ _).trans (hn.trans sn))
  have y := (div_le_iff₀ hd).mp ((le_max_right _ _).trans (hn.trans sn))
  have ur : (U.card : ℝ) ≤ S.card := by exact_mod_cast ub
  have tx := mul_le_mul_of_nonneg_left ur ht.le
  have dy := mul_le_mul_of_nonneg_left ur hd.le
  refine ⟨φ,U,keep T,V,filter_subset _ _,fun p hp => (mem_filter.mp hp).2,
    by omega,unc,image_subset_image subset,?_,?_,cap,vu,?_,good⟩
  · have pr : (T.card : ℝ) ≤ ((keep T).image f).card + 4 := by exact_mod_cast pt
    linarith
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨A,ac,inc⟩ := stars p (mem_filter.mp hp).1
    obtain ⟨D,dc,rich⟩ := pencils p (subset hp) A inc
    have dr : (A.card : ℝ) ≤ D.card + 4 := by exact_mod_cast dc
    exact ⟨D,by linarith,rich⟩
  · have vr : (W.card : ℝ) ≤ V.card + 16 := by exact_mod_cast loss
    linarith

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1
