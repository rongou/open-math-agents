import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2

/-! Partition the abscissas into consecutive blocks and charge each repeated block
on a four-point line to a pair in that block. -/

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open OMA.R_Erdos101_erdos_101_R5
open scoped Classical

private lemma extend_labels {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    [LinearOrder γ] [OrderBot γ] [Fintype α] (f : α ↪o β) (g : α → γ) (hg : Monotone g) :
    ∃ h : β → γ, Monotone h ∧ ∀ i, h (f i) = g i := by
  classical
  let S (b : β) := Finset.univ.filter fun i => f i ≤ b
  refine ⟨fun b => (S b).sup g, ?_, ?_⟩
  · intro x y h
    apply Finset.sup_mono
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans h⟩
  · intro i
    apply le_antisymm
    · exact Finset.sup_le fun j hj => hg (f.le_iff_le.mp (Finset.mem_filter.mp hj).2)
    · exact Finset.le_sup (f := g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)

private lemma fiber_bound (U : Finset ℝ²) (hnc : NonCollinearFor 5 (U : Set ℝ²)) (x : ℝ) :
    (U.filter (fun p => p 0 = x)).card ≤ 4 := by
  let F := U.filter fun p => p 0 = x
  have hcol : Collinear ℝ (F : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
    intro p hp
    have hx := (Finset.mem_filter.mp (show p ∈ F from hp)).2
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i <;> simp [hx]
  change F.card ≤ 4
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ F.card by omega)
  exact hnc B (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset _ _))) B.finite_toSet
    (by simpa using hcard) (hcol.subset (Finset.coe_subset.mpr hB))

private lemma blocks (U : Finset ℝ²) (hnc : NonCollinearFor 5 (U : Set ℝ²))
    (m : ℕ) (hm : 0 < m) :
    ∃ b : ℝ → Fin m, Monotone b ∧ ∀ j, (U.filter (fun p => b (p 0) = j)).card ≤
      (U.card / m + 1) * 4 := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let X : Finset ℝ := U.image (fun p => p 0)
  let s := U.card / m + 1
  have hs : 0 < s := Nat.succ_pos _
  have hn : X.card < m * s := by
    have hd := Nat.lt_mul_div_succ U.card hm
    exact Finset.card_image_le.trans_lt (by simpa [s, Nat.mul_comm] using hd)
  let g (i : Fin X.card) : Fin m :=
    ⟨i.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (i.isLt.trans hn)⟩
  obtain ⟨b, hb, he⟩ := extend_labels (X.orderEmbOfFin rfl) g
    (fun i j hij => show i.val / s ≤ j.val / s from Nat.div_le_div_right hij)
  refine ⟨b, hb, fun j => ?_⟩
  let Y := X.filter (fun x => b x = j)
  have hY : Y.card ≤ s := by
    let e := (X.orderIsoOfFin rfl).symm
    let idx (x : ℝ) := if h : x ∈ X then (e ⟨x,h⟩).val else 0
    have hdiv (x : ℝ) (hx : x ∈ Y) : idx x / s = j.val := by
      obtain ⟨hxX, hxj⟩ := Finset.mem_filter.mp hx
      have heq := he (e ⟨x,hxX⟩)
      rw [← Finset.coe_orderIsoOfFin_apply] at heq
      simp [e] at heq
      simpa [idx, hxX, g, e] using congrArg Fin.val (heq.symm.trans hxj)
    rw [← Finset.card_range s]
    apply Finset.card_le_card_of_injOn (fun x => idx x % s)
    · exact fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hs)
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have hd := (hdiv x hx).trans (hdiv y hy).symm
      have eqi : idx x = idx y := by
        simpa [Nat.mod_add_div] using congrArg₂ (fun a b => a + s * b) hxy hd
      exact congrArg Subtype.val (e.injective (Fin.ext (by simpa [idx,hx',hy'] using eqi)))
  refine (Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℝ² => p 0)
    (t := Y) (fun p hp => Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩) 4
    (fun x _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ U))).trans
      (fiber_bound U hnc x))).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 4 hY)

private lemma repeated_bound {U : Finset ℝ²} {m k : ℕ} (b : ℝ → Fin m)
    (hb : ∀ j, (U.filter (fun p => b (p 0) = j)).card ≤ k)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (F.filter fun L => ¬ Set.InjOn (fun p : ℝ² => b (p 0))
      (↑(U.filter fun p => p ∈ L) : Set ℝ²)).card ≤ k * U.card := by
  classical
  let D := (U ×ˢ U).filter fun t => b (t.1 0) = b (t.2 0)
  have hD : D.card ≤ k * U.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
    intro p hp
    refine (Finset.card_le_card_of_injOn (t := U.filter fun q => b (q 0) = b (p 0))
      Prod.snd ?_ ?_).trans (hb _)
    · intro t ht
      obtain ⟨hd, he⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hu).2, he ▸ hc.symm⟩
    · intro x hx y hy h
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
  refine (Finset.card_le_card (t := D.image fun t => line[ℝ, t.1, t.2]) ?_).trans
    (Finset.card_image_le.trans hD)
  intro L hL
  obtain ⟨hL, hbad⟩ := Finset.mem_filter.mp hL
  simp only [Set.InjOn, not_forall] at hbad
  obtain ⟨p, hp, q, hq, he, hn⟩ := hbad
  obtain ⟨hpu, hpl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqu, hql⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpu,hqu⟩,he⟩,
    line_through (hF L hL) hpl hql hn⟩

private lemma pack_lines (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (χ : ℝ → Fin 4)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hr : ∀ L ∈ A, ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L) :
    ∃ T : Finset (U × U × U), A.card = T.card ∧ ExplicitDisjoint T ∧
      ∀ a b c : U, (a,b,c) ∈ T → χ (a.val 0) = 0 ∧ χ (b.val 0) = 1 ∧ χ (c.val 0) = 2 ∧
        ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), a.val ∈ L ∧ b.val ∈ L ∧ c.val ∈ L ∧
          ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L := by
  classical
  choose p hp using fun (L : A) (i : Fin 4) => hr L L.property i
  let t (L : A) := (p L 0, p L 1, p L 2)
  have uniq {L M : A} {i j : Fin 4} (hij : i ≠ j)
      (hi : p L i = p M i) (hj : p L j = p M j) : L = M := by
    have hne : (p L i).val ≠ (p L j).val := fun e =>
      hij ((hp L i).1.symm.trans ((congrArg (fun u : ℝ² => χ (u 0)) e).trans (hp L j).1))
    apply Subtype.ext
    exact (line_through (hA _ L.property) (hp L i).2 (hp L j).2 hne).symm.trans
      (line_through (hA _ M.property) (hi ▸ (hp M i).2) (hj ▸ (hp M j).2) hne)
  let T := Finset.univ.image t
  have ht {a b c : U} (h : (a,b,c) ∈ T) :
      ∃ L : A, p L 0 = a ∧ p L 1 = b ∧ p L 2 = c := by
    obtain ⟨L, _, he⟩ := Finset.mem_image.mp h
    exact ⟨L, (Prod.mk.inj he).1, (Prod.mk.inj (Prod.mk.inj he).2).1,
      (Prod.mk.inj (Prod.mk.inj he).2).2⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · have hi : Function.Injective t := fun L M he =>
      uniq (i := 0) (j := 1) (by decide) (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1
    simp [T, Finset.card_image_of_injective _ hi]
  · constructor
    · intro a b c a' h h'
      obtain ⟨L, rfl, rfl, rfl⟩ := ht h
      obtain ⟨M, rfl, hb, hc⟩ := ht h'
      rw [uniq (by decide : (1 : Fin 4) ≠ 2) hb hc]
    · intro a b c b' h h'
      obtain ⟨L, rfl, rfl, rfl⟩ := ht h
      obtain ⟨M, ha, rfl, hc⟩ := ht h'
      rw [uniq (by decide : (0 : Fin 4) ≠ 2) ha hc]
    · intro a b c c' h h'
      obtain ⟨L, rfl, rfl, rfl⟩ := ht h
      obtain ⟨M, ha, hb, rfl⟩ := ht h'
      rw [uniq (by decide : (0 : Fin 4) ≠ 1) ha hb]
  · intro a b c h
    obtain ⟨L, rfl, rfl, rfl⟩ := ht h
    exact ⟨(hp L 0).1, (hp L 1).1, (hp L 2).1, L, hA _ L.property,
      (hp L 0).2, (hp L 1).2, (hp L 2).2, hr _ L.property⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2.H1 := by
  classical
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (16 / δ)
  have hmδ := (div_lt_iff₀ hδ).mp hm
  have hm' : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    norm_num [this] at hmδ
  let C := Fintype.card (Finset (Fin m))
  have hC : 0 < (C : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨δ / 2 / C, by positivity, m, ?_⟩
  intro U hn hnc hd
  obtain ⟨b, hb, hsize⟩ := blocks U hnc m hm'
  let F := (four_lines_finite U).toFinset
  have hF (L) : L ∈ F ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := Set.Finite.mem_toFinset _
  let pts (L : AffineSubspace ℝ ℝ²) := U.filter (fun p => p ∈ L)
  let label := fun p : ℝ² => b (p 0)
  let good := fun L => Set.InjOn label (pts L : Set ℝ²)
  let G := F.filter good
  have hbad := repeated_bound b hsize F (fun L h => (hF L).mp h)
  change (F.filter (fun L => ¬ good L)).card ≤ _ at hbad
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U)] at hd
  change δ * (U.card : ℝ)^2 ≤ F.card at hd
  have hsum := F.card_filter_add_card_filter_not good
  change G.card + _ = F.card at hsum
  have htot : F.card ≤ G.card + ((U.card / m + 1) * 4) * U.card := by omega
  have hs : (U.card / m + 1) * m ≤ 2 * U.card := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self U.card m
    omega
  have hnR : 0 < (U.card : ℝ) := by exact_mod_cast hm'.trans_le hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hsR : ((U.card / m + 1 : ℕ) : ℝ) * m ≤ 2 * U.card := by exact_mod_cast hs
  have hsδ : ((U.card / m + 1 : ℕ) : ℝ) * 4 ≤ δ / 2 * U.card := by
    apply le_of_mul_le_mul_right _ hmR
    nlinarith [mul_le_mul_of_nonneg_right hmδ.le hnR.le]
  have htotR : (F.card : ℝ) ≤ G.card + ((U.card / m + 1 : ℕ) : ℝ) * 4 * U.card := by
    exact_mod_cast htot
  have hG : δ / 2 * (U.card : ℝ)^2 ≤ G.card := by
    nlinarith [mul_le_mul_of_nonneg_right hsδ hnR.le]
  have hGpos : 0 < G.card := by
    have hp : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hG
    exact_mod_cast hp
  let pat := fun L => (pts L).image label
  let group := fun s => G.filter (fun L => pat L = s)
  obtain ⟨s, hs, hmax⟩ := (G.image pat).exists_max_image (fun s => (group s).card)
    ((Finset.card_pos.mp hGpos).image pat)
  let A := group s
  have hcount : G.card ≤ A.card * C := by
    simpa [C] using Finset.card_le_mul_card_image_of_maps_to (f := pat) (s := G)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) A.card (by
        intro t _
        by_cases ht : t ∈ G.image pat
        · exact hmax t ht
        · have he : group t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
            intro L h
            obtain ⟨hL, he⟩ := Finset.mem_filter.mp h
            exact ht (Finset.mem_image.mpr ⟨L,hL,he⟩))
          change (group t).card ≤ _
          simp [he])
  have h4 : s.card = 4 := by
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hf, hi⟩ := Finset.mem_filter.mp hL
    exact (Finset.card_image_of_injOn hi).trans (four_points ((hF L).mp hf))
  obtain ⟨r, hr, her⟩ := extend_labels (s.orderEmbOfFin h4) id monotone_id
  let χ := r ∘ b
  have hA (L) (h : L ∈ A) := (hF L).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  obtain ⟨T, hT, hdis, hrole⟩ := pack_lines U A χ hA (by
    intro L hL i
    have hmemb := s.orderEmbOfFin_mem h4 i
    have hpat : (s.orderEmbOfFin h4) i ∈ pat L :=
      (Finset.mem_filter.mp hL).2.symm ▸ hmemb
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hpat
    exact ⟨⟨p,(Finset.mem_filter.mp hp).1⟩, (congrArg r he).trans (her i),
      (Finset.mem_filter.mp hp).2⟩)
  refine ⟨χ, hr.comp hb, T, ?_, hdis, hrole⟩
  rw [← hT]
  have hc : (G.card : ℝ) ≤ A.card * (C : ℝ) := by exact_mod_cast hcount
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  exact hG.trans hc
