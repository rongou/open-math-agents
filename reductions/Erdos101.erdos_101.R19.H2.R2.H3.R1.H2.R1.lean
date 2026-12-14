import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/- Each deleted point damages at most one line through each fixed center.
Discard its sites for the radial test, then for the join test at each mark. -/
def H1 : Prop :=
  ∀ (S D Q : Finset ℝ²) (p : ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    p ∈ S → p ∉ D → Q ⊆ S →
    (∀ z ∈ Q, line[ℝ,p,z] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let U := S \ D
    ∃ V ⊆ Q, V ⊆ U ∧ Q.card ≤ V.card + 5 * D.card ∧ ∀ z ∈ V,
      line[ℝ,p,z] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      (S.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,y,z] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤
      (U.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        line[ℝ,y,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))).card + 9 * D.card

/- Take the line ab to infinity and translate the image of p to the origin.
The chart is injective on its domain and preserves rich surviving joins. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (p a b : ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    p ∈ S → a ∈ S → b ∈ S → p ≠ a → b ∉ line[ℝ,p,a] →
    let D := S.filter (fun x => x ∈ line[ℝ,a,b])
    let U := S \ D
    p ∉ D ∧ D.card ≤ 4 ∧ ∃ f : ℝ² → ℝ², Set.InjOn f (U : Set ℝ²) ∧ f p = 0 ∧
      let T := U.image f
      NonCollinearFor 5 (T : Set ℝ²) ∧
      (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) ∧
      (∀ z ∈ U, line[ℝ,a,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        line[ℝ,b,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        ∀ i : Fin 2, (T.filter (fun x => x i = f z i)).card = 3) ∧
      ∀ x ∈ U, ∀ y ∈ U, line[ℝ,x,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) →
        line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (T : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H2 := by
  classical
  intro prune chart S Q p a b d cap hp ha hb hpa hab sub rich
  let D := S.filter (fun x => x ∈ line[ℝ,a,b])
  let U := S \ D
  obtain ⟨off, small, f, inj, origin, capT, axes, full, transport⟩ :=
    chart S p a b cap hp ha hb hpa hab
  change p ∉ D at off
  change D.card ≤ 4 at small
  have hpU : p ∈ U := Finset.mem_sdiff.mpr ⟨hp, off⟩
  obtain ⟨V, vQ, vU, loss, kept⟩ := prune S D Q p cap hp off sub (fun z hz => (rich z hz).1)
  let T := U.image f
  have size : T.card = U.card := Finset.card_image_of_injOn inj
  have sizeV : (V.image f).card = V.card := Finset.card_image_of_injOn (inj.mono vU)
  have sum : U.card + D.card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  refine ⟨T, V.image f, Finset.image_subset_image vU, by omega, by omega, by omega,
    origin ▸ Finset.mem_image_of_mem f hpU, capT, axes, ?_⟩
  intro w hw
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨_, az, bz, degree⟩ := rich z (vQ hz)
  obtain ⟨rad, budget⟩ := kept z hz
  have carry := fun y hy h => transport p hpU y hy h
  simp only [origin] at carry
  refine ⟨full z (vU hz) az bz, carry z (vU hz) rad, ?_⟩
  let A := U.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
    line[ℝ,y,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))
  let B := T.filter (fun y => line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    line[ℝ,y,f z] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  have mapped : A.image f ⊆ B := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hyU, hpy, hyz⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hyU, carry y hyU hpy,
      transport y hyU z (vU hz) hyz⟩
  have ac : (A.image f).card = A.card :=
    Finset.card_image_of_injOn (inj.mono (Finset.filter_subset ..))
  have ab := Finset.card_le_card mapped
  change _ ≤ A.card + 9 * D.card at budget
  have bound : (S.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ,y,z] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤ B.card + 36 := by omega
  exact degree.trans (by exact_mod_cast bound)

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H2_R1
