import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1

-- Credit: @zy32tang
/-
A dense triple system has a vertex with many pairs in its link. Cauchy–Schwarz
then gives many common neighbors in aggregate. Only four collinear choices
per nonempty row can fail the geometric condition. Their contribution is
too small to account for this second moment.
-/

open EuclideanGeometry Finset
open scoped Classical

namespace CommonLink

/-- A vertex of maximum degree has a dense link. Each incident triple is represented
by an ordered pair in the link after removing the distinguished vertex. -/
private theorem dense_triple {α : Type} [DecidableEq α] (U : Finset α)
    (G : Finset (Finset α)) (hG : G ⊆ U.powersetCard 3) (hu : U.Nonempty) :
    ∃ v ∈ U, 3 * G.card ≤ U.card * ∑ y ∈ U, (U.filter (fun x => ({v,x,y} : Finset α) ∈ G)).card := by
  let star (v : α) := G.filter (fun s => v ∈ s)
  obtain ⟨v, hv, hmax⟩ := U.exists_max_image (fun w => (star w).card) hu
  refine ⟨v, hv, ?_⟩
  calc
    3 * G.card = G.card * 3 := Nat.mul_comm _ _
    _ ≤ U.card * (star v).card := by
      refine card_mul_le_card_mul (fun (s : Finset α) (w : α) => w ∈ s) ?_ hmax
      intro s hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hG hs)
      rw [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.mpr hsub, hcard]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      let L (y : α) := U.filter (fun x => ({v,x,y} : Finset α) ∈ G)
      change (star v).card ≤ ∑ y ∈ U, (L y).card
      rw [← card_sigma (σ := fun _ : α => α) U L]
      apply card_le_card_of_surjOn (fun p => ({v,p.2,p.1} : Finset α))
      intro s hs
      obtain ⟨hsG, hvs⟩ := mem_filter.mp hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hG hsG)
      have htwo : (s.erase v).card = 2 := by rw [card_erase_of_mem hvs, hcard]
      obtain ⟨x, y, _, hxy⟩ := card_eq_two.mp htwo
      have heq : ({v,x,y} : Finset α) = s := by rw [← hxy, insert_erase hvs]
      have hx : x ∈ U := hsub (by rw [← heq]; simp)
      have hy : y ∈ U := hsub (by rw [← heq]; simp)
      exact ⟨⟨y, x⟩, mem_sigma.mpr ⟨hy, mem_filter.mpr ⟨hx, heq.symm ▸ hsG⟩⟩, heq⟩

private theorem codegree_bound {α : Type} [DecidableEq α] (U : Finset α) (F : α → Finset α)
    (sub : ∀ x ∈ U, F x ⊆ U) :
    (∑ y ∈ U, (U.filter (fun x => y ∈ F x)).card) ^ 2 ≤
      U.card * (∑ x ∈ U, ∑ z ∈ U, (F x ∩ F z).card) := by
  calc
    _ ≤ U.card * ∑ y ∈ U, (U.filter (fun x => y ∈ F x)).card ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := U)
        (f := fun y => (U.filter (fun x => y ∈ F x)).card))
    _ = _ := by
      apply congrArg (U.card * ·)
      simp only [Finset.card_filter, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h : F x ∩ F z = U.filter (fun y => y ∈ F x ∧ y ∈ F z) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun hy => ⟨sub x hx hy.1, hy⟩, fun hy => hy.2⟩
      rw [h, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ F x <;> simp [hy]

/-- Even if all collinear pairs contribute the full row size, they cannot
account for the second moment forced by the density of the link. -/
private lemma large_common {α : Type} [DecidableEq α]
    (U : Finset α) (F : α → Finset α) (sub : ∀ x ∈ U, F x ⊆ U)
    (bad : α → α → Prop) [∀ x, DecidablePred (bad x)] (c n : ℕ)
    (size : U.card ≤ n) (large : c ^ 2 ≤ n) (pos : 0 < n)
    (few : ∀ x ∈ U, (F x).Nonempty → (U.filter (bad x)).card ≤ 4)
    (mass : 3 * n ^ 2 ≤ c * ∑ y ∈ U, (U.filter (fun x => y ∈ F x)).card) :
    ∃ x ∈ U, ∃ z ∈ U, ¬ bad x z ∧ n ≤ c ^ 2 * (F x ∩ F z).card := by
  by_contra! small
  have row (x) (hx : x ∈ U) : c ^ 2 * (∑ z ∈ U, (F x ∩ F z).card) ≤ 5 * n ^ 2 := by
    by_cases hempty : F x = ∅
    · simp [hempty]
    have count := few x hx (nonempty_iff_ne_empty.mpr hempty)
    calc
      _ = ∑ z ∈ U, c ^ 2 * (F x ∩ F z).card := Finset.mul_sum ..
      _ ≤ ∑ z ∈ U, (n + if bad x z then c ^ 2 * n else 0) := by
        refine Finset.sum_le_sum fun z hz => ?_
        split
        · have h : (F x ∩ F z).card ≤ n :=
            (Finset.card_le_card (Finset.inter_subset_left.trans (sub x hx))).trans size
          exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)
        · rename_i h
          exact (small x hx z hz h).le.trans (Nat.le_add_right _ _)
      _ = U.card * n + (U.filter (bad x)).card * (c ^ 2 * n) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
      _ ≤ n * n + 4 * (n * n) := Nat.add_le_add (Nat.mul_le_mul_right _ size)
        (Nat.mul_le_mul count (Nat.mul_le_mul_right _ large))
      _ = 5 * n ^ 2 := by ring
  have total : 9 * n ^ 4 ≤ 5 * n ^ 4 := calc
    _ = (3 * n ^ 2) ^ 2 := by ring
    _ ≤ (c * ∑ y ∈ U, (U.filter (fun x => y ∈ F x)).card) ^ 2 :=
      Nat.pow_le_pow_left mass 2
    _ ≤ c ^ 2 * (U.card * (∑ x ∈ U, ∑ z ∈ U, (F x ∩ F z).card)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (codegree_bound U F sub)
    _ = U.card * ∑ x ∈ U, c ^ 2 * (∑ z ∈ U, (F x ∩ F z).card) := by
      rw [mul_left_comm]
      exact congrArg (U.card * ·) (Finset.mul_sum ..)
    _ ≤ n * ∑ _x ∈ U, 5 * n ^ 2 := Nat.mul_le_mul size (Finset.sum_le_sum row)
    _ = n * (U.card * (5 * n ^ 2)) := by simp
    _ ≤ n * (n * (5 * n ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)
    _ = 5 * n ^ 4 := by ring
  exact (show 9 ≤ 5 from Nat.le_of_mul_le_mul_right total (by positivity)).not_gt (by decide)

end CommonLink

open CommonLink

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1.H1 := by
  intro c C hc
  refine ⟨c ^ 2, ?_⟩
  intro U B W G col large _ _ _ lines triples _ _ dense
  let n := U.card + B.card
  have pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < c ^ 2) large
  have hu : U.Nonempty := by
    have hg : 0 < G.card := Nat.pos_of_mul_pos_left
      (lt_of_lt_of_le (pow_pos pos 3) dense)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hg
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp (triples hs)
    exact Finset.card_pos.mp (by have := Finset.card_le_card sub; omega)
  obtain ⟨v, hv, deg⟩ := dense_triple U G triples hu
  let F (x : ℝ²) := U.filter (fun y => ({v, x, y} : Finset ℝ²) ∈ G)
  have sub (x) (_ : x ∈ U) : F x ⊆ U := Finset.filter_subset _ _
  have size : U.card ≤ n := Nat.le_add_right _ _
  have mass : 3 * n ^ 2 ≤ c * ∑ y ∈ U, (U.filter (fun x => y ∈ F x)).card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 3 * n ^ 3 := by ring
      _ ≤ 3 * (c * G.card) := Nat.mul_le_mul_left _ dense
      _ = c * (3 * G.card) := by ring
      _ ≤ c * (n * ∑ y ∈ U, (U.filter (fun x => ({v,x,y} : Finset ℝ²) ∈ G)).card) :=
        Nat.mul_le_mul_left _ (deg.trans (Nat.mul_le_mul_right _ size))
      _ = _ := by
        rw [mul_left_comm]
        congr 2
        refine Finset.sum_congr rfl fun y hy => ?_
        congr 1
        ext x
        simp [F, hy]
  have distinct {x y : ℝ²} (h : y ∈ F x) : v ≠ x ∧ v ≠ y ∧ x ≠ y := by
    have h3 := (Finset.mem_powersetCard.mp (triples (Finset.mem_filter.mp h).2)).2
    have two (a b : ℝ²) : ({a, b} : Finset ℝ²).card ≤ 2 := by
      simpa using Finset.card_insert_le a ({b} : Finset ℝ²)
    have few (a b : ℝ²) : ({a, b} : Finset ℝ²).card ≠ 3 := by
      have := two a b
      omega
    constructor
    · rintro rfl
      simp only [Finset.insert_idem] at h3
      exact few _ _ h3
    constructor
    · rintro rfl
      rw [Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h3
      exact few _ _ h3
    · rintro rfl
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h3
      exact few _ _ h3
  have few (x) (hx : x ∈ U) (h : (F x).Nonempty) :
      (U.filter (col v x)).card ≤ 4 := by
    obtain ⟨y, hy⟩ := h
    exact lines v hv x hx (distinct hy).1
  obtain ⟨x, hx, z, hz, hcol, count⟩ := large_common U F sub (col v) c n size large pos few mass
  refine ⟨v, hv, x, hx, z, hz, F x ∩ F z, Finset.inter_subset_left.trans (sub x hx),
    ?_, ?_, ?_, hcol, count, ?_⟩
  · rintro rfl
    exact hcol (by simp [col])
  · rintro rfl
    exact hcol (by simp [col])
  · rintro rfl
    exact hcol (by simp [col, mul_comm])
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
    exact ⟨(distinct h1).2.1, (distinct h1).2.2, (distinct h2).2.2,
      (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
