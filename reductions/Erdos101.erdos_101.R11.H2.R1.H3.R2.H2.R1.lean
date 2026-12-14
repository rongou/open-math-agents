import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2

/-! Change affine chart, then count the surviving four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1

open scoped Classical

/- Normalize the anchors to zero and one. The difference of the two chart
coordinates recovers the reciprocal imaginary part. Pulling affine lines
back through the chart gives the three occupancy bounds. -/
def H1 : Prop :=
  ∀ (Z : Finset ℂ) (p q : ℂ), p ∈ Z → q ∈ Z → p ≠ q →
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0)) →
    let U := Z.filter (fun z => ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0)
    let f := fun z : ℂ =>
      let u := (z - p) / (q - p)
      (u.re / u.im, (u.re - 1) / u.im)
    let P := U.image f
    Set.InjOn f (↑U : Set ℂ) ∧ Z.card ≤ U.card + 4 ∧
      (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) ∧
      (∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3) ∧
      ∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4

/- Three companions survive on each pinned four-point line, including z. -/
def H2 : Prop :=
  ∀ (Z F G : Finset ℂ) (p q z : ℂ), p ≠ q →
    ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0 →
    F ⊆ Z → F.card = 4 →
    (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
    G ⊆ Z → G.card = 4 →
    (∀ a ∈ G, ∀ b ∈ G, ∀ t ∈ G, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
    p ∈ F → z ∈ F → q ∈ G → z ∈ G →
    let U := Z.filter (fun z => ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0)
    let f := fun z : ℂ =>
      let u := (z - p) / (q - p)
      (u.re / u.im, (u.re - 1) / u.im)
    let P := U.image f
    3 ≤ (P.filter (fun w => w.1 = (f z).1)).card ∧
    3 ≤ (P.filter (fun w => w.2 = (f z).2)).card

/- Deleting arbitrary points costs at most one incident quadruple per point,
since distinct incident quadruples are disjoint away from their center. -/
def H3 : Prop :=
  ∀ (Z U : Finset ℂ) (Q : Finset (Finset ℂ)) (z : ℂ), U ⊆ Z → z ∈ U →
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0)) →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
    (Q.filter (fun F => z ∈ F)).card ≤
      (Q.filter (fun F => z ∈ F ∧ F ⊆ U)).card + (Z.card - U.card)

/- Surviving quadruples through one point give distinct finite slopes:
a vertical chart line has only three points, and each affine graph has
at most four. -/
def H4 : Prop :=
  ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)) (p q z : ℂ), p ≠ q →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0) →
    let U := Z.filter (fun z => ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0)
    let f := fun z : ℂ =>
      let u := (z - p) / (q - p)
      (u.re / u.im, (u.re - 1) / u.im)
    let P := U.image f
    z ∈ U → Set.InjOn f (↑U : Set ℂ) →
    (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) →
    (∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4) →
    ∃ M : Finset ℝ, (Q.filter (fun F => z ∈ F ∧ F ⊆ U)).card ≤ M.card ∧
      ∀ m ∈ M, (P.filter (fun w => w.2 - (f z).2 = m * (w.1 - (f z).1))).card = 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H2 := by
  classical
  intro chart pinned deletion slopes Z Q p q S D hp hq hpq hSZ h5 hQ hpin hdeg
  let U := Z.filter (fun z => ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0)
  let f := fun z : ℂ =>
      let u := (z - p) / (q - p)
      (u.re / u.im, (u.re - 1) / u.im)
  let P := U.image f
  obtain ⟨hinj, hsize, hx, hy, hg⟩ := chart Z p q hp hq hpq h5
  change Z.card ≤ U.card + 4 at hsize
  have hUZ : U ⊆ Z := Finset.filter_subset _ _
  have hSU : S ⊆ U := fun z hz => Finset.mem_filter.mpr ⟨hSZ hz, (hpin z hz).1⟩
  have hcard : P.card = U.card := Finset.card_image_of_injOn hinj
  refine ⟨P, S.image f, hcard.le.trans (Finset.card_le_card hUZ), by omega,
    Finset.image_subset_image hSU, Finset.card_image_of_injOn (hinj.mono hSU),
    hx, hy, hg, ?_⟩
  intro v hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hoff, ⟨F, hF, hpF, hzF⟩, G, hG, hqG, hzG⟩ := hpin z hz
  obtain ⟨hrow, hcol⟩ := pinned Z F G p q z hpq hoff
    (hQ F hF).1 (hQ F hF).2.1 (hQ F hF).2.2
    (hQ G hG).1 (hQ G hG).2.1 (hQ G hG).2.2 hpF hzF hqG hzG
  obtain ⟨M, hM, hm⟩ := slopes Z Q p q z hpq hQ (hSU hz) hinj hx hg
  change (Q.filter (fun F => z ∈ F ∧ F ⊆ U)).card ≤ M.card at hM
  have hloss := deletion Z U Q z hUZ (hSU hz) h5 hQ
  have hd := hdeg z hz
  refine ⟨le_antisymm (hx _) hrow, le_antisymm (hy _) hcol, M, ?_, hm⟩
  omega

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1
