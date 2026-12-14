import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R3

open EuclideanGeometry
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

-- Greedy packing argument adapted from the step proof by @futurum-dev.
private lemma pack (α β : Type) (I : Finset α) (B : α → Finset β) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hBa : ∀ i ∈ I, (B i).card ≤ a)
    (hdeg : ∀ (x : β) (J : Finset α), J ⊆ I → (∀ i ∈ J, x ∈ B i) → J.card ≤ b) :
    ∃ S ⊆ I, I.card ≤ a * b * S.card ∧ (S : Set α).PairwiseDisjoint B := by
  have main : ∀ n : ℕ, ∀ I : Finset α, I.card = n → (∀ i ∈ I, (B i).card ≤ a) →
      (∀ (x : β) (J : Finset α), J ⊆ I → (∀ i ∈ J, x ∈ B i) → J.card ≤ b) →
      ∃ S ⊆ I, I.card ≤ a * b * S.card ∧ (S : Set α).PairwiseDisjoint B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hn hBa hdeg
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨∅, by simp, by simp, by simp⟩
      have hNI : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆ I := Finset.filter_subset _ _
      have hiN : i ∈ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) :=
        Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
      have hNcard : (I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card ≤ a * b := by
        rcases (B i).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
        · have hsub : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆ {i} := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with h | h
            · simp [h]
            · exact absurd (by rw [he]; exact Finset.disjoint_empty_right _) h
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact Nat.mul_pos ha hb)
        · have hsub : I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i)) ⊆
              (B i).biUnion (fun x => I.filter (fun j => x ∈ B j)) := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_biUnion]
            rcases hj.2 with h | h
            · exact ⟨x0, hx0, Finset.mem_filter.mpr ⟨hj.1, h ▸ hx0⟩⟩
            · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h
              exact ⟨x, hx2, Finset.mem_filter.mpr ⟨hj.1, hx1⟩⟩
          calc (I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card
              ≤ ((B i).biUnion (fun x => I.filter (fun j => x ∈ B j))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ x ∈ B i, (I.filter (fun j => x ∈ B j)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ B i, b := Finset.sum_le_sum (fun x _ =>
                hdeg x _ (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2))
            _ = (B i).card * b := by simp
            _ ≤ a * b := Nat.mul_le_mul_right _ (hBa i hi)
      have hlt : (I \ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hNI ⟨i, hiN⟩)
      obtain ⟨S, hS, hcard, hdisj⟩ := ih _ hlt
        (I \ I.filter (fun j => j = i ∨ ¬ Disjoint (B j) (B i))) rfl
        (fun j hj => hBa j (Finset.mem_sdiff.mp hj).1)
        (fun x J hJ hx => hdeg x J (hJ.trans Finset.sdiff_subset) hx)
      have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 hiN
      refine ⟨insert i S, Finset.insert_subset hi (hS.trans Finset.sdiff_subset), ?_, ?_⟩
      · have hsplit := Finset.card_sdiff_add_card_eq_card hNI
        rw [Finset.card_insert_of_notMem hiS, Nat.mul_succ]
        omega
      · rw [Finset.coe_insert]
        refine Set.PairwiseDisjoint.insert hdisj (fun s hs _ => ?_)
        by_contra hnd
        exact (Finset.mem_sdiff.mp (hS hs)).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (hS hs)).1, Or.inr (fun h => hnd h.symm)⟩)
  exact main I.card I rfl hBa hdeg
private lemma triple_card {V : Finset ℝ²} {q p : ℝ²} (hq : q ∈ V)
    (h : line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ((V.filter (fun x => x ∈ line[ℝ, q, p])).erase q).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ℝ q p⟩),
    four_points h]

/-- Once x and the focus are fixed, all centers whose triples contain x lie on
one line. Removing the focus leaves only three possible centers. -/
private lemma triple_load {V I : Finset ℝ²} {q : ℝ²} (hq : q ∈ V)
    (hIV : I ⊆ V) (hqI : q ∉ I)
    (hfour : ∀ p ∈ I, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) (x : ℝ²) :
    (I.filter (fun p => x ∈ (V.filter (fun y => y ∈ line[ℝ, q, p])).erase q)).card ≤ 3 := by
  let T := I.filter (fun p => x ∈ (V.filter (fun y => y ∈ line[ℝ, q, p])).erase q)
  change T.card ≤ 3
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp⟩ := hT
    obtain ⟨hpI, hxp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxq, hx⟩ := Finset.mem_erase.mp hxp
    have same (r : ℝ²) (hr : r ∈ I) (hxr : x ∈ line[ℝ, q, r]) :
        line[ℝ, q, x] = line[ℝ, q, r] :=
      line_through (hfour r hr) (left_mem_affineSpan_pair ℝ q r) hxr hxq.symm
    have heq := same p hpI (Finset.mem_filter.mp hx).2
    have hsub : T ⊆ (V.filter (fun y => y ∈ line[ℝ, q, x])).erase q := by
      intro r hr
      obtain ⟨hrI, hxr⟩ := Finset.mem_filter.mp hr
      have hline := same r hrI (Finset.mem_filter.mp (Finset.mem_erase.mp hxr).2).2
      refine Finset.mem_erase.mpr ⟨fun e => hqI (e ▸ hrI), Finset.mem_filter.mpr ⟨hIV hrI, ?_⟩⟩
      rw [hline]
      exact right_mem_affineSpan_pair ℝ q r
    exact (Finset.card_le_card hsub).trans_eq (triple_card hq (heq ▸ hfour p hpI))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

private lemma union_bound {α β : Type*} [DecidableEq β] (A : Finset α)
    (F : α → Finset β) (k : ℕ) (h : ∀ a ∈ A, (F a).card ≤ k) :
    (A.biUnion F).card ≤ k * A.card := by
  calc
    _ ≤ ∑ a ∈ A, (F a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1 := by
  classical
  intro D hD S W as hsize has hWS hden hlines
  let A := as.toFinset
  have hA : A.card ≤ as.length := List.toFinset_card_le _
  have memA {a : ℝ²} : a ∈ A ↔ a ∈ as := List.mem_toFinset
  let bad (t : ℝ² × ℝ²) := W.filter (fun w => t.1 ≠ t.2 ∧ w ∈ line[ℝ, t.1,t.2])
  let E := (A ×ˢ A).biUnion bad
  let I := W \ E
  have hIW : I ⊆ W := Finset.sdiff_subset
  have hbad (t) (ht : t ∈ A ×ˢ A) : (bad t).card ≤ 4 := by
    rcases (bad t).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · simp [he]
    obtain ⟨hwW, _, hwL⟩ := Finset.mem_filter.mp hw
    have hl := hlines t.1 (memA.mp (Finset.mem_product.mp ht).1) w hwW
    have eqL := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ t.1 t.2) hwL hl.1
    apply (Finset.card_le_card (show bad t ⊆ S.filter (fun x => x ∈ line[ℝ,t.1,t.2]) from
      fun x hx => Finset.mem_filter.mpr ⟨hWS (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2⟩)).trans_eq
    exact four_points (eqL ▸ hl.2)
  have hE := union_bound _ _ _ hbad
  rw [Finset.card_product] at hE
  have hW : W.card ≤ 2 * I.card := by
    have hsum := Finset.card_le_card (show W ⊆ I ∪ E from by
      intro w hw
      by_cases he : w ∈ E
      · exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw,he⟩))
    have hsmall : E.card ≤ 4 * as.length^2 :=
      hE.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hA))
    have hh : D * (8 * as.length^2) ≤ D * W.card := by
      calc
        _ = 8 * D * as.length^2 := by ring
        _ ≤ _ := hsize.trans hden
    have := Nat.le_of_mul_le_mul_left hh hD
    have := Finset.card_union_le I E
    omega
  have clean {a b w : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hw : w ∈ I)
      (hab : a ≠ b) (h : b ∈ line[ℝ,a,w]) : False := by
    have hl := hlines a (memA.mp ha) w (hIW hw)
    have eqL := line_through hl.2 (left_mem_affineSpan_pair ℝ a w) h hab
    apply (Finset.mem_sdiff.mp hw).2
    exact Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,
      Finset.mem_filter.mpr ⟨hIW hw,hab,eqL.symm ▸ right_mem_affineSpan_pair ℝ a w⟩⟩
  let T (a w : ℝ²) := (S.filter (fun x => x ∈ line[ℝ,a,w])).erase a
  let C (a w : ℝ²) := (T a w).erase w
  let B (w : ℝ²) := insert w (A.biUnion (fun a => C a w))
  have hc (a) (ha : a ∈ A) (w) (hw : w ∈ I) : (C a w).card = 2 := by
    have hl := hlines a (memA.mp ha) w (hIW hw)
    have hm : w ∈ T a w := Finset.mem_erase.mpr ⟨hl.1.symm,
      Finset.mem_filter.mpr ⟨hWS (hIW hw), right_mem_affineSpan_pair ℝ a w⟩⟩
    rw [show C a w = (T a w).erase w from rfl, Finset.card_erase_of_mem hm]
    exact congrArg (fun n : ℕ => n - 1) (triple_card (has a (memA.mp ha)) hl.2)
  have bs (w) (hw : w ∈ I) : (B w).card ≤ 1 + 2 * as.length := by
    have := union_bound A (fun a => C a w) 2 (fun a ha => (hc a ha w hw).le)
    have := Finset.card_insert_le w (A.biUnion (fun a => C a w))
    dsimp only [B]
    omega
  have load (x : ℝ²) (J : Finset ℝ²) (hJ : J ⊆ I) (hx : ∀ w ∈ J, x ∈ B w) :
      J.card ≤ 1 + 3 * as.length := by
    let F (a : ℝ²) := I.filter (fun w => x ∈ T a w)
    have sub : J ⊆ insert x (A.biUnion F) := by
      intro w hw
      rcases Finset.mem_insert.mp (hx w hw) with e | h
      · simp [e]
      · obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨a,ha,Finset.mem_filter.mpr ⟨hJ hw,(Finset.mem_erase.mp hm).2⟩⟩)
    have hf (a) (ha : a ∈ A) : (F a).card ≤ 3 :=
      triple_load (has a (memA.mp ha)) (hIW.trans hWS)
        (fun hw => (hlines a (memA.mp ha) a (hIW hw)).1 rfl)
        (fun w hw => (hlines a (memA.mp ha) w (hIW hw)).2) x
    have := union_bound A F 3 hf
    have := Finset.card_insert_le x (A.biUnion F)
    have := Finset.card_le_card sub
    omega
  obtain ⟨U,hU,hcount,hd⟩ := pack _ _ I B _ _ (by omega) (by omega) bs load
  refine ⟨U,hU.trans hIW,?_,?_⟩
  · calc
      _ ≤ D * W.card := hden
      _ ≤ D * (2 * (((1 + 2 * as.length) * (1 + 3 * as.length)) * U.card)) :=
        Nat.mul_le_mul_left _ (hW.trans (Nat.mul_le_mul_left _ hcount))
      _ = _ := by ring
  let f (a w : ℝ²) (i : Fin 2) : ℝ² := if h : (C a w).card = 2 then
    (((C a w).equivFinOfCardEq h).symm i).val else w
  have fm {a w} (ha : a ∈ A) (hw : w ∈ U) (i) : f a w i ∈ C a w := by
    simp only [f, dif_pos (hc a ha w (hU hw))]
    exact Subtype.property _
  have block {a w x} (ha : a ∈ A) (hx : x ∈ C a w) : x ∈ B w :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  have same {v w x} (hv : v ∈ U) (hw : w ∈ U) (hx : x ∈ B v) (hy : x ∈ B w) : v = w := by
    by_contra h
    exact Finset.disjoint_left.mp (hd hv hw h) hx hy
  refine ⟨f,?_,?_⟩
  · intro a ha w hw i
    have h := fm (memA.mpr ha) hw i
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp h
    obtain ⟨hna,hs⟩ := Finset.mem_erase.mp ht
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hs
    exact ⟨hs,fun hu => hne (same hu hw (Finset.mem_insert_self _ _) (block (memA.mpr ha) h)),
      fun hb => clean (memA.mpr ha) (memA.mpr hb) (hU hw) hna.symm hl,hl⟩
  · rintro ⟨a,w,i⟩ ⟨ha,hw,_⟩ ⟨b,v,j⟩ ⟨hb,hv,_⟩ he
    change f a w i = f b v j at he
    have hi := fm ha hw i
    have hj := fm hb hv j
    obtain rfl : w = v := same hw hv (block ha hi) (he.symm ▸ block hb hj)
    have hr := Finset.mem_erase.mp hi
    have lh := (Finset.mem_filter.mp (Finset.mem_erase.mp hr.2).2).2
    have rh := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2
    have hla := (hlines a (memA.mp ha) w (hIW (hU hw))).2
    have hlb := (hlines b (memA.mp hb) w (hIW (hU hw))).2
    have eql := (line_through hla (right_mem_affineSpan_pair ℝ a w) lh hr.1.symm).symm.trans
      (line_through hlb (right_mem_affineSpan_pair ℝ b w) (he ▸ rh) hr.1.symm)
    have hab : a = b := by
      by_contra h
      exact clean ha hb (hU hw) h (eql.symm ▸ left_mem_affineSpan_pair ℝ b w)
    subst b
    simp only [f,dif_pos (hc a ha w (hU hw))] at he
    obtain rfl := ((C a w).equivFinOfCardEq (hc a ha w (hU hw))).symm.injective (Subtype.ext he)
    rfl
