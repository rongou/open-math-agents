import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R2_H2_R1

-- Credit: @zy32tang
/-
Select nonanchors by a single random subset and keep only isolated points.
Each point conflicts with at most two others. The four points of a line
avoiding the anchors never conflict with each other, so forcing four choices
in and at most eight choices out suffices to keep the whole line.
-/

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2

namespace SecantMatching

private noncomputable def pairsAt (A : Finset ℝ²) (p : ℝ²) :=
  (A.powersetCard 2).filter (fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²))

private noncomputable def others (V : Finset ℝ²) (p : ℝ²) (X : Finset ℝ²) :=
  (V.erase p).filter (fun q => q ∈ affineSpan ℝ (X : Set ℝ²))

private noncomputable def conflicts (V A : Finset ℝ²) (p : ℝ²) :=
  (pairsAt A p).biUnion (others V p)

/-- A secant already contains its two anchors and the given nonanchor. -/
private lemma one_other {S A : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²))
    (sub : A ⊆ S) {p : ℝ²} (hp : p ∈ S \ A) {X : Finset ℝ²} (hX : X ∈ pairsAt A p) :
    (others (S \ A) p X).card ≤ 1 := by
  obtain ⟨hpair, hpX⟩ := Finset.mem_filter.mp hX
  obtain ⟨hA, ht⟩ := Finset.mem_powersetCard.mp hpair
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht
  have ha : a ∈ A := hA (by simp)
  have hb : b ∈ A := hA (by simp)
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx', hxL⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hyL⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxp, hxV⟩ := Finset.mem_erase.mp hx'
  obtain ⟨hyp, hyV⟩ := Finset.mem_erase.mp hy'
  obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hxV
  obtain ⟨hyS, hyA⟩ := Finset.mem_sdiff.mp hyV
  obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.mp hp
  by_contra hxy
  have avoid {z : ℝ²} (hz : z ∉ A) : z ∉ ({a,b} : Finset ℝ²) := fun h => hz (hA h)
  let D : Finset ℝ² := {x, y, p, a, b}
  have hDS : D ⊆ S := by
    simp [D, Finset.insert_subset_iff, hxS, hyS, hpS, sub ha, sub hb]
  have hD : D.card = 5 := by
    have hy' : y ∉ ({p,a,b} : Finset ℝ²) :=
      fun h => (avoid hyA) ((Finset.mem_insert.mp h).resolve_left hyp)
    have hx' : x ∉ ({y,p,a,b} : Finset ℝ²) := by
      intro h
      exact avoid hxA ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left hxy)).resolve_left hxp)
    dsimp [D]
    rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
      Finset.card_insert_of_notMem (avoid hpA), Finset.card_pair hab]
  apply cap D (Finset.coe_subset.mpr hDS) D.finite_toSet (by rw [Set.ncard_coe_finset, hD])
  simp only [Finset.coe_insert, Finset.coe_singleton] at hxL hyL hpX
  simpa only [D, Finset.coe_insert, Finset.coe_singleton] using
    collinear_insert_insert_insert_of_mem_affineSpan_pair hxL hyL hpX

/-- Two points sharing an anchor pair determine its secant. -/
private lemma free_on_line {V A : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (gen : ∃ a b : ℝ², line[ℝ,a,b] = L) (clean : ∀ a ∈ A, a ∉ L)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) : q ∉ conflicts V A p := by
  intro h
  obtain ⟨X, hX, hx⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hpair, hpX⟩ := Finset.mem_filter.mp hX
  obtain ⟨hA, ht⟩ := Finset.mem_powersetCard.mp hpair
  obtain ⟨hne, hqX⟩ := Finset.mem_filter.mp hx
  have hqp := (Finset.mem_erase.mp hne).1
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp ht
  obtain ⟨u, v, rfl⟩ := gen
  simp only [Finset.coe_insert, Finset.coe_singleton] at hpX hqX
  have e : line[ℝ,u,v] = line[ℝ,a,b] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hq hp hqp).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hqX hpX hqp)
  apply clean a (hA (by simp))
  rw [e]
  exact left_mem_affineSpan_pair ..

/-- On an independent set, all pairs attached to distinct points are disjoint
as collections of pairs. Each point may therefore order its two pairs freely. -/
private lemma label_pairs (T V A : Finset ℝ²) (hT : T ⊆ V)
    (indep : ∀ p ∈ T, Disjoint T (conflicts V A p))
    (two : ∀ p ∈ V, (pairsAt A p).card = 2) :
    ∃ f g : ℝ² → Finset ℝ², Set.InjOn f (T : Set ℝ²) ∧ Set.InjOn g (T : Set ℝ²) ∧
      Disjoint (T.image f) (T.image g) ∧
      ∀ p ∈ T, f p ∈ A.powersetCard 2 ∧ g p ∈ A.powersetCard 2 ∧
        p ∈ affineSpan ℝ (f p : Set ℝ²) ∧ p ∈ affineSpan ℝ (g p : Set ℝ²) := by
  have unique {p q : ℝ²} (hp : p ∈ T) (hq : q ∈ T) {X : Finset ℝ²}
      (hX : X ∈ pairsAt A p) (hY : X ∈ pairsAt A q) : q = p := by
    by_contra h
    exact Finset.disjoint_left.mp (indep p hp) hq (Finset.mem_biUnion.mpr
      ⟨X, hX, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h, hT hq⟩,
        (Finset.mem_filter.mp hY).2⟩⟩)
  choose! f g hfg using fun p (hp : p ∈ T) => Finset.card_eq_two.mp (two p (hT hp))
  have hf (p) (hp : p ∈ T) : f p ∈ pairsAt A p := by rw [(hfg p hp).2]; simp
  have hg (p) (hp : p ∈ T) : g p ∈ pairsAt A p := by rw [(hfg p hp).2]; simp
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq e
    exact unique hq hp (hf q hq) (e ▸ hf p hp)
  · intro p hp q hq e
    exact unique hq hp (hg q hq) (e ▸ hg p hp)
  · apply Finset.disjoint_left.mpr
    intro X hX hY
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hY
    have eq := unique hp hq (hf p hp) (e ▸ hg q hq)
    subst q
    exact (hfg p hp).1 e.symm
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp (hf p hp)
    obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp (hg p hp)
    exact ⟨h₁, h₃, h₂, h₄⟩

/-- Lines through an anchor are covered by the lines determined by an anchor and a point. -/
private theorem line_count (S A : Finset ℝ²) :
    ∃ G : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∀ a ∈ A, a ∉ L) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ A.card * S.card + G.card := by
  have finite := (Finset.finite_toSet _).subset (four_lines_subset S)
  let good := finite.toFinset.filter (fun L => ∀ a ∈ A, a ∉ L)
  let through := (A.product S).image (fun pq => line[ℝ, pq.1, pq.2])
  have cover : finite.toFinset ⊆ through ∪ good := by
    intro L hL
    by_cases hgood : ∀ a ∈ A, a ∉ L
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hgood⟩)
    · push Not at hgood
      obtain ⟨a, ha, haL⟩ := hgood
      obtain ⟨⟨p, hp, q, hq, hpq, he⟩, _⟩ := finite.mem_toFinset.mp hL
      have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
      have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
      obtain ⟨b, hb, hbL, hab⟩ : ∃ b ∈ S, b ∈ L ∧ a ≠ b := by
        by_cases hap : a = p
        · exact ⟨q, hq, hqL, hap.trans_ne hpq⟩
        · exact ⟨p, hp, hpL, hap⟩
      apply Finset.mem_union_left _
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      rw [← he] at haL hbL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab
  refine ⟨good, ?_, ?_⟩
  · intro L hL
    obtain ⟨hL, hgood⟩ := Finset.mem_filter.mp hL
    exact ⟨finite.mem_toFinset.mp hL, hgood⟩
  · rw [Set.ncard_eq_toFinset_card _ finite]
    calc
      finite.toFinset.card ≤ (through ∪ good).card := Finset.card_le_card cover
      _ ≤ through.card + good.card := Finset.card_union_le ..
      _ ≤ A.card * S.card + good.card := by
        apply Nat.add_le_add_right
        rw [← Finset.card_product]
        exact Finset.card_image_le

/-- Conditioning on at most twelve decisions retains a 1/4096 fraction of the lines. -/
private theorem selection {α β : Type} [DecidableEq α] (V : Finset α) (G : Finset β)
    (patch : β → Finset α) (B : α → Finset α)
    (hpatch : ∀ l ∈ G, patch l ⊆ V ∧ (patch l).card = 4)
    (hB : ∀ p ∈ V, (B p).card ≤ 2)
    (hfree : ∀ l ∈ G, ∀ p ∈ patch l, Disjoint (patch l) (B p)) :
    ∃ T ⊆ V, (∀ p ∈ T, Disjoint T (B p)) ∧
      ∃ F ⊆ G, (∀ l ∈ F, patch l ⊆ T) ∧ G.card ≤ 4096 * F.card := by
  classical
  let safe (Y : Finset α) := Y.filter fun p => Disjoint Y (B p)
  have pins (l : β) (hl : l ∈ G) :
      ∃ P Q : Finset α, P ⊆ Q ∧ Q ⊆ V ∧ P.card + (V.card - Q.card) ≤ 12 ∧
        ∀ Y ∈ Finset.Icc P Q, patch l ⊆ safe Y := by
    obtain ⟨hsub, hfour⟩ := hpatch l hl
    let forbidden := (patch l).biUnion B
    have hforbidden : forbidden.card ≤ 8 := calc
      _ ≤ ∑ p ∈ patch l, (B p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ patch l, (2 : ℕ) := Finset.sum_le_sum fun p hp => hB p (hsub hp)
      _ = 8 := by norm_num [hfour]
    refine ⟨patch l, V \ forbidden, ?_, Finset.sdiff_subset, ?_, ?_⟩
    · intro q hq
      apply Finset.mem_sdiff.mpr
      refine ⟨hsub hq, ?_⟩
      intro hq'
      obtain ⟨p, hp, hb⟩ := Finset.mem_biUnion.mp hq'
      exact Finset.disjoint_left.mp (hfree l hl p hp) hq hb
    · have hcount : V.card ≤ (V \ forbidden).card + forbidden.card :=
        Finset.card_le_card_sdiff_add_card
      omega
    · intro Y hY p hp
      obtain ⟨hlower, hupper⟩ := Finset.mem_Icc.mp hY
      refine Finset.mem_filter.mpr ⟨hlower hp, Finset.disjoint_left.mpr ?_⟩
      intro q hq hb
      exact (Finset.mem_sdiff.mp (hupper hq)).2
        (Finset.mem_biUnion.mpr ⟨p, hp, hb⟩)
  obtain ⟨Y, hY, hkept⟩ := average_intervals
    G V 12 (fun l Y => patch l ⊆ safe Y) pins
  have hsafe : safe Y ⊆ Y := Finset.filter_subset _ _
  refine ⟨safe Y, hsafe.trans hY, ?_, _, ?_, ?_, hkept⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.mono_left hsafe
  · intro l hl
    simp only [Finset.mem_filter] at hl
    exact hl.1
  · intro l hl
    simp only [Finset.mem_filter] at hl
    exact hl.2

/-- A line whose entire intersection with S was retained is still a four-point line. -/
private lemma retained_count (S T : Finset ℝ²) (hT : T ⊆ S)
    (G : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (retained : ∀ L ∈ G, S.filter (fun p => p ∈ L) ⊆ T) :
    G.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((Finset.finite_toSet _).subset (four_lines_subset T))
  intro L hL
  have keep := retained L hL
  obtain ⟨⟨a, ha, b, hb, hab, e⟩, four⟩ := rich L hL
  have haL : a ∈ L := e ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := e ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, keep (Finset.mem_filter.mpr ⟨ha, haL⟩),
    b, keep (Finset.mem_filter.mpr ⟨hb, hbL⟩), hab, e⟩, ?_⟩
  have eq : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
    Set.Subset.antisymm (fun _ h => ⟨h.1, hT h.2⟩)
      (fun _ h => ⟨h.1, keep (Finset.mem_filter.mpr ⟨h.2, h.1⟩)⟩)
  rwa [eq]

end SecantMatching

open SecantMatching

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2_H2_R1.H1 := by
  intro S A cap sub pairs
  let V := S \ A
  have two (p) (hp : p ∈ V) : (pairsAt A p).card = 2 := pairs p hp
  have bound (p) (hp : p ∈ V) : (conflicts V A p).card ≤ 2 := calc
    _ ≤ ∑ X ∈ pairsAt A p, (others V p X).card := Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ pairsAt A p, (1 : ℕ) :=
      Finset.sum_le_sum fun _ hX => one_other cap sub hp hX
    _ = 2 := by simp [two p hp]
  obtain ⟨G, good, count⟩ := line_count S A
  let patch (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have four (L) (hL : L ∈ G) : patch L ⊆ V ∧ (patch L).card = 4 := by
    obtain ⟨rich, clean⟩ := good L hL
    constructor
    · intro p hp
      obtain ⟨hS, hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hS, fun hA => clean p hA hl⟩
    · have eq : (↑(patch L) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext x
        simp [patch, and_comm]
      rw [← Set.ncard_coe_finset, eq]
      exact rich.2
  have free (L) (hL : L ∈ G) (p) (hp : p ∈ patch L) :
      Disjoint (patch L) (conflicts V A p) := by
    obtain ⟨⟨⟨a, _, b, _, _, e⟩, _⟩, clean⟩ := good L hL
    exact Finset.disjoint_left.mpr fun _ hq =>
      free_on_line ⟨a, b, e⟩ clean (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  obtain ⟨T, hT, indep, F, hF, kept, lower⟩ :=
    selection V G patch (conflicts V A) four bound free
  obtain ⟨f, g, hf, hg, dis, marks⟩ := label_pairs T V A hT indep two
  refine ⟨T, hT, f, g, hf, hg, dis, marks, count.trans (Nat.add_le_add_left ?_ _)⟩
  exact lower.trans (Nat.mul_le_mul_left 4096
    (retained_count S T (hT.trans Finset.sdiff_subset) F
      (fun L hL => (good L (hF hL)).1) kept))
