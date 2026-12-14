import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2

/-! Disjoint seven-point configurations from a bounded-degree greedy packing. -/

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5 (four_points line_through)

private lemma greedy {α : Type*} (R : α → α → Prop) (refl : ∀ p, R p p)
    (sym : ∀ p q, R p q → R q p) (B : Finset α)
    (bound : ∀ p ∈ B, (B.filter (R p)).card ≤ 63) :
    ∃ S ⊆ B, B.card ≤ 63 * S.card ∧ ∀ p ∈ S, ∀ q ∈ S, R p q → p = q := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, by simp⟩
    let D := B.filter (R p)
    let T := B \ D
    have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hp, refl p⟩
    have hTB : T ⊆ B := Finset.sdiff_subset
    have hpT : p ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hpD
    obtain ⟨S, hS, hm, hi⟩ := ih T (Finset.ssubset_iff_subset_ne.mpr
      ⟨hTB, fun h => hpT (h ▸ hp)⟩) (fun q hq =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hTB)).trans (bound q (hTB hq)))
    have hpS : p ∉ S := fun h => hpT (hS h)
    refine ⟨insert p S, Finset.insert_subset hp (hS.trans hTB), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpS]
      have ht : T.card + D.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hd := bound p hp
      change D.card ≤ 63 at hd
      omega
    · have sep (q) (hq : q ∈ S) : ¬ R p q := fun hr =>
        (Finset.mem_sdiff.mp (hS hq)).2 (Finset.mem_filter.mpr ⟨hTB (hS hq), hr⟩)
      intro a ha b hb hr
      rcases Finset.mem_insert.mp ha with ha₁ | ha₁ <;> rcases Finset.mem_insert.mp hb with hb₁ | hb₁
      · exact ha₁.trans hb₁.symm
      · exact (sep _ hb₁ (ha₁ ▸ hr)).elim
      · exact (sep _ ha₁ (hb₁ ▸ sym _ _ hr)).elim
      · exact hi _ ha₁ _ hb₁ hr

private lemma companions (V : Finset ℝ²) (a p : ℝ²) (ha : a ∈ V) (hp : p ∈ V)
    (hne : a ≠ p) (hL : line[ℝ,a,p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ f : Bool ↪ ℝ², ∀ b, f b ∈ V ∧ f b ∈ line[ℝ,a,p] ∧ f b ≠ a ∧ f b ≠ p := by
  classical
  let T := V.filter (fun x => x ∈ line[ℝ,a,p])
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
  have hpT : p ∈ T.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr
    ⟨hp, right_mem_affineSpan_pair ..⟩⟩
  have hc : ((T.erase a).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpT, Finset.card_erase_of_mem haT, show T.card = 4 from four_points hL]
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hc
  let f : Bool ↪ ℝ² := ⟨fun b => if b then y else x, by
    intro b c h
    cases b <;> cases c <;> simp_all⟩
  refine ⟨f, fun b => ?_⟩
  have hb : f b ∈ (T.erase a).erase p := by
    rw [he]
    change (if b then y else x) ∈ ({x,y} : Finset _)
    cases b <;> simp
  obtain ⟨hnp,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hna,hb⟩ := Finset.mem_erase.mp hb
  exact ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hna, hnp⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2.H1 := by
  classical
  intro V B u v w hBV hu hv hw htri hweb
  let F : Fin 3 → ℝ² := ![u,v,w]
  have distinct : Function.Injective F := (affineIndependent_iff_not_collinear_set.mpr htri).injective
  have hf (i) : F i ∈ V := by fin_cases i <;> assumption
  have off (p) (hp : p ∈ B) (i j : Fin 3) (hij : i ≠ j) : p ∉ line[ℝ,F i,F j] := by
    obtain ⟨h₀,h₁,h₂,_⟩ := hweb p hp
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption |
      rw [Set.pair_comm]; assumption
  have rich (p) (hp : p ∈ B) (i) : line[ℝ,F i,p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨_,_,_,h₀,h₁,h₂⟩ := hweb p hp
    fin_cases i <;> assumption
  have diff (p) (hp : p ∈ B) (i : Fin 3) : F i ≠ p := by
    intro h
    obtain ⟨j,hj⟩ := exists_ne i
    exact off p hp i j hj.symm (h ▸ left_mem_affineSpan_pair ℝ (F i) (F j))
  have other (p) (hp : p ∈ B) (i j : Fin 3) (hij : i ≠ j) :
      F j ∉ line[ℝ,F i,p] := by
    intro h
    have he := line_through (rich p hp i) (left_mem_affineSpan_pair ℝ (F i) p) h (distinct.ne hij)
    exact off p hp i j hij (he ▸ right_mem_affineSpan_pair ℝ (F i) p)
  choose f spec using fun (p : B) i => companions V (F i) p (hf i) (hBV p.prop)
    (diff p p.prop i) (rich p p.prop i)
  let g (p : B) : Option (Fin 3 × Bool) → ℝ²
    | none => p
    | some (i,b) => f p i b
  have ing (p : B) (k) : g p k ∈ V := by
    cases k with
    | none => exact hBV p.prop
    | some z => exact (spec p z.1 z.2).1
  have nf (p : B) (k) (j) : g p k ≠ F j := by
    cases k with
    | none => exact (diff p p.prop j).symm
    | some z =>
      obtain ⟨i,b⟩ := z
      change f p i b ≠ F j
      by_cases h : i = j
      · subst j; exact (spec p i b).2.2.1
      · exact fun he => other p p.prop i j h (he ▸ (spec p i b).2.1)
  have ray (p : B) (k) : ∃ i, g p k ∈ line[ℝ,F i,(p : ℝ²)] := by
    cases k with
    | none => exact ⟨0, right_mem_affineSpan_pair ..⟩
    | some z => exact ⟨z.1,(spec p z.1 z.2).2.1⟩
  have inj (p : B) : Function.Injective (g p) := by
    rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
    · rfl
    · exact ((spec p j c).2.2.2 h.symm).elim
    · exact ((spec p i b).2.2.2 h).elim
    · change f p i b = f p j c at h
      have he : i = j := by
        by_contra hn
        have eq₁ := line_through (rich p p.prop i) (spec p i b).2.1
          (right_mem_affineSpan_pair ℝ (F i) (p : ℝ²)) (spec p i b).2.2.2
        have eq₂ := line_through (rich p p.prop j) (spec p j c).2.1
          (right_mem_affineSpan_pair ℝ (F j) (p : ℝ²)) (spec p j c).2.2.2
        rw [h] at eq₁
        exact other p p.prop i j hn ((eq₁.symm.trans eq₂).symm ▸ left_mem_affineSpan_pair ℝ (F j) (p : ℝ²))
      subst j
      rw [(f p i).injective h]
  let U : Finset (↥B) := Finset.univ
  let R (p q : B) := ∃ k l, g p k = g q l
  have fiber (p : B) (k) (i) :
      (U.filter (fun q : B => g p k ∈ line[ℝ,F i,(q : ℝ²)])).card ≤ 3 := by
    let T := U.filter (fun q : B => g p k ∈ line[ℝ,F i,(q : ℝ²)])
    change T.card ≤ 3
    rcases T.eq_empty_or_nonempty with he | ⟨q,hq⟩
    · simp [he]
    let L := line[ℝ,F i,g p k]
    have eqL (r : B) (hr : r ∈ T) : L = line[ℝ,F i,(r : ℝ²)] :=
      line_through (rich r r.prop i) (left_mem_affineSpan_pair ..) (Finset.mem_filter.mp hr).2
        (nf p k i).symm
    let A := V.filter (fun x => x ∈ L)
    have ha : F i ∈ A := Finset.mem_filter.mpr ⟨hf i,left_mem_affineSpan_pair ..⟩
    calc
      T.card ≤ (A.erase (F i)).card := Finset.card_le_card_of_injOn Subtype.val
        (fun r hr => Finset.mem_erase.mpr ⟨(diff r r.prop i).symm, Finset.mem_filter.mpr
          ⟨hBV r.prop, (eqL r hr).symm ▸ right_mem_affineSpan_pair ..⟩⟩)
        (fun _ _ _ _ => Subtype.ext)
      _ ≤ 3 := by
        rw [Finset.card_erase_of_mem ha, show A.card = 4 from four_points ((eqL q hq).symm ▸ rich q q.prop i)]
  let K := Option (Fin 3 × Bool)
  have bound (p : B) : (U.filter (R p)).card ≤ 63 := by
    let A (z : K × Fin 3) := U.filter (fun q : B => g p z.1 ∈ line[ℝ,F z.2,(q : ℝ²)])
    calc
      _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card (by
        intro q hq
        obtain ⟨k,l,he⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨i,hi⟩ := ray q l
        exact Finset.mem_biUnion.mpr ⟨(k,i),Finset.mem_univ _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he.symm ▸ hi⟩⟩)
      _ ≤ ∑ z, (A z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z : K × Fin 3, 3 := Finset.sum_le_sum fun z _ => fiber p z.1 z.2
      _ = 63 := by simp [K, Fintype.card_option]
  obtain ⟨T,_,hm,hi⟩ := greedy R (fun p => ⟨none,none,rfl⟩)
    (fun _ _ ⟨k,l,h⟩ => ⟨l,k,h.symm⟩) U (fun p _ => by convert bound p using 3)
  let S := T.map (Function.Embedding.subtype _)
  have hS : S ⊆ B := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
    exact q.prop
  let lift (p : S) : B := ⟨p,hS p.prop⟩
  have memT (p : S) : lift p ∈ T := by
    obtain ⟨q,hq,he⟩ := Finset.mem_map.mp p.prop
    exact (show q = lift p from Subtype.ext he) ▸ hq
  let e : (↥S × K) ↪ ℝ² := ⟨fun a => g (lift a.1) a.2, by
    rintro ⟨p,k⟩ ⟨q,l⟩ h
    have he := hi _ (memT p) _ (memT q) ⟨k,l,h⟩
    have hpq : p = q := Subtype.ext (congrArg (fun z : B => z.val) he)
    subst q
    exact congrArg (Prod.mk p) (inj (lift p) h)⟩
  refine ⟨S,hS,by simpa [S,U] using hm,e,?_,fun _ => rfl,fun p i b => (spec (lift p) i b).2.1⟩
  intro a
  refine ⟨ing _ _, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨nf (lift a.1) a.2 0,nf (lift a.1) a.2 1,nf (lift a.1) a.2 2⟩
