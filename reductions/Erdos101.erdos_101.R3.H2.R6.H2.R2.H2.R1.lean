import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2

/-! Change of affine chart and transport of finite line incidences. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- In coordinates with poles at (0,0) and (1,0), use (x/y,(x-1)/y).
The two coordinates recover the original point and encode the two pencils. -/
def H1 : Prop :=
  ∀ p q : ℝ², p ≠ q →
    let D := {x : ℝ² | x ∉ line[ℝ,p,q]}
    ∃ f : ℝ² → ℝ², D.InjOn f ∧
      (∀ a ∈ D, ∀ b ∈ D, ∀ x ∈ D,
        f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) ∧
      ∀ i : Fin 2, ∀ x ∈ D, ∀ y ∈ D,
        (f y).ofLp i = (f x).ofLp i ↔ y ∈ line[ℝ, (if i = 0 then p else q), x]

/-- A faithful realization of a finite incidence configuration preserves its
five-point cap and the intersections constructed from its anchors. -/
def H2 : Prop :=
  ∀ (U B : Finset ℝ²) (f : ℝ² → ℝ²), B ⊆ U → Set.InjOn f (U : Set ℝ²) →
    (∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ z ∈ U, z ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) →
    let S := U.image f
    let A := B.image f
    NonCollinearFor 5 (S : Set ℝ²) ∧
      ∀ z ∈ S, z ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]

/-- A pencil line through a retained point loses exactly the pole when its
baseline is deleted. The remaining points constitute the whole fiber. -/
def H3 : Prop :=
  ∀ (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (r : ℝ²) (f : ℝ² → ℝ²) (i : Fin 2),
    let U := T.filter (fun x => x ∉ L)
    let S := U.image f
    NonCollinearFor 5 (T : Set ℝ²) → r ∈ T → r ∈ L →
    (∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L) → Set.InjOn f (U : Set ℝ²) →
    (∀ x ∈ U, ∀ y ∈ U, (f y).ofLp i = (f x).ofLp i ↔ y ∈ line[ℝ,r,x]) →
    (∀ t : ℝ, (S.filter (fun y => y.ofLp i = t)).card ≤ 3) ∧
      ∀ x ∈ U, line[ℝ,r,x] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
        (S.filter (fun y => y.ofLp i = (f x).ofLp i)).card = 3

/-- Transport a family of four-point lines with marked incidences through
an incidence embedding. A line is recovered from any two retained points. -/
def H4 : Prop :=
  ∀ (T U : Finset ℝ²) (f : ℝ² → ℝ²) (P : ℝ² → Prop) (G : Finset (AffineSubspace ℝ ℝ²)),
    U ⊆ T → Set.InjOn f (U : Set ℝ²) →
    (∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) →
    (↑G : Set _) ⊆ linesWithPointsFor 4 (T : Set ℝ²) →
    (∀ M ∈ G, ∀ x ∈ T, x ∈ M → x ∈ U) →
    (∀ M ∈ G, 2 ≤ (U.filter (fun x => x ∈ M ∧ P (f x))).card) →
    ∃ J : Finset (AffineSubspace ℝ ℝ²), J.card = G.card ∧
      (↑J : Set _) ⊆ linesWithPointsFor 4 ((U.image f : Finset ℝ²) : Set ℝ²) ∧
      ∀ M ∈ J, 2 ≤ ((U.image f).filter (fun y => y ∈ M ∧ P y)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2.H2 := by
  intro chart transport pencil sides T B L p q R cap sub rich clean hp hq hpL hqL hpq gen
    G richG avoid marks
  obtain ⟨⟨a, _, b, _, hab, he⟩, count⟩ := rich
  have base : line[ℝ,p,q] = L := by
    rw [← he] at hpL hqL ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
  obtain ⟨f, inj, inc, coords⟩ := chart p q hpq
  rw [base] at inj inc coords
  let U := T.filter (fun x => x ∉ L)
  let S := U.image f
  have hu (x : ℝ²) (hx : x ∈ U) := (Finset.mem_filter.mp hx).2
  have uT : U ⊆ T := Finset.filter_subset _ _
  have bu : B ⊆ U := fun x hx => Finset.mem_filter.mpr ⟨sub hx, clean x hx⟩
  have iu : Set.InjOn f (U : Set ℝ²) := inj.mono (fun _ hx => hu _ hx)
  have incid := fun a (ha : a ∈ U) b (hb : b ∈ U) x (hx : x ∈ U) =>
    inc a (hu _ ha) b (hu _ hb) x (hu _ hx)
  obtain ⟨capS, genS⟩ := transport U B f bu iu incid
    (fun Z hZ => cap Z (hZ.trans (Finset.coe_subset.mpr uT)))
    (fun z hz => gen z (uT hz))
  have degrees (i : Fin 2) := pencil T L (if i = 0 then p else q) f i cap
    (by split <;> assumption) (by split <;> assumption) ⟨a,b,hab,he⟩ iu
    (fun x hx y hy => coords i x (hu _ hx) y (hu _ hy))
  have eqset : (↑(T.filter (fun x => x ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext x
    simp [and_comm]
  have four : (T.filter (fun x => x ∈ L)).card = 4 := by
    rwa [← Set.ncard_coe_finset, eqset]
  refine ⟨S, B.image f, ?_, Finset.card_image_of_injOn (iu.mono (Finset.coe_subset.mpr bu)),
    Finset.image_subset_image bu, capS, genS, fun i => (degrees i).1, ?_⟩
  · change (U.image f).card + 4 = T.card
    rw [Finset.card_image_of_injOn iu, ← four, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not ..
  · obtain ⟨J, cardJ, richJ, countJ⟩ := sides T U f (fun x => ∀ i : Fin 2, (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3)
      G uT iu incid richG (by
      intro M hM x hx hxM
      exact Finset.mem_filter.mpr ⟨hx, fun hxL => avoid M hM x hx hxL hxM⟩) (by
      intro M hM
      apply (marks M hM).trans
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxT,hxM,hxL,hpx,hqx⟩ := Finset.mem_filter.mp hx
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxT,hxL⟩
      simp only [Finset.mem_filter]
      refine ⟨hxU,hxM,fun i => (degrees i).2 x hxU ?_⟩
      split <;> assumption)
    refine ⟨J,cardJ,richJ,fun M hM => ?_⟩
    convert countJ M hM using 2
    ext x
    simp only [Finset.mem_filter, S]

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
