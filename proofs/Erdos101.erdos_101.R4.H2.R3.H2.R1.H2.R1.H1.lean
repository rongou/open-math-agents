import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1

/-! Encode four-strip secants by their unique outer pairs. -/

open EuclideanGeometry
open scoped Classical Finset

private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

private lemma distinct_of_lt {p q : ℝ²} (h : p 0 < q 0) : p ≠ q :=
  fun e => (e ▸ h).false

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro V cap s t u hst htu
  let sec := fun e : ℝ² × ℝ² => line[ℝ,e.1,e.2]
  let E := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧
    (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ sec e) ∧
    (∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ sec e))
  let A := E.image sec
  have inj : Set.InjOn sec (E : Set _) := by
    intro ⟨a,d⟩ he ⟨p,q⟩ hf eq
    obtain ⟨had, ha, hd, ⟨b,hb,sb,bt,bl⟩, c,hc,tc,cu,cl⟩ := Finset.mem_filter.mp he
    obtain ⟨hpq,hp,hq,_⟩ := Finset.mem_filter.mp hf
    obtain ⟨av,dv⟩ := Finset.mem_product.mp had
    obtain ⟨pv,qv⟩ := Finset.mem_product.mp hpq
    change a 0 < s at ha
    change u < d 0 at hd
    change p 0 < s at hp
    change u < q 0 at hq
    let T : Finset ℝ² := {a,b,c,d}
    let F := V.filter (fun w => w ∈ line[ℝ,a,d])
    have sub : T ⊆ F := by
      intro w hw
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [Finset.mem_filter.mpr ⟨av,left_mem_affineSpan_pair ..⟩,
        Finset.mem_filter.mpr ⟨hb,bl⟩, Finset.mem_filter.mpr ⟨hc,cl⟩,
        Finset.mem_filter.mpr ⟨dv,right_mem_affineSpan_pair ..⟩]
    have card : T.card = 4 := by
      have ab := distinct_of_lt (ha.trans sb)
      have bc := distinct_of_lt (bt.trans tc)
      have cd := distinct_of_lt (cu.trans hd)
      have ac := distinct_of_lt (ha.trans (hst.trans tc))
      have bd := distinct_of_lt (bt.trans (htu.trans hd))
      have ad := distinct_of_lt (ha.trans (hst.trans (htu.trans hd)))
      simp [T,ab,bc,cd,ac,bd,ad]
    have full := Finset.eq_of_subset_of_card_le sub (card ▸ line_card V cap a d)
    have pl : p ∈ sec (a,d) := eq.symm ▸ left_mem_affineSpan_pair ℝ p q
    have ql : q ∈ sec (a,d) := eq.symm ▸ right_mem_affineSpan_pair ℝ p q
    have pm : p ∈ T := full.symm ▸ (show p ∈ F from Finset.mem_filter.mpr ⟨pv,pl⟩)
    have qm : q ∈ T := full.symm ▸ (show q ∈ F from Finset.mem_filter.mpr ⟨qv,ql⟩)
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at pm qm
    apply Prod.ext
    · rcases pm with rfl | rfl | rfl | rfl <;> first | rfl | linarith
    · rcases qm with rfl | rfl | rfl | rfl <;> first | rfl | linarith
  have rep : ∀ L ∈ A, ∃ a b d : ℝ², a ∈ V ∧ b ∈ V ∧ d ∈ V ∧
      a 0 < s ∧ s < b 0 ∧ b 0 < t ∧ u < d 0 ∧ L = line[ℝ,a,d] ∧ b ∈ L ∧
      ∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ L := by
    intro L hL
    obtain ⟨⟨a,d⟩,he,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨had,ha,hd,⟨b,hb,sb,bt,bl⟩,hc⟩ := Finset.mem_filter.mp he
    obtain ⟨av,dv⟩ := Finset.mem_product.mp had
    exact ⟨a,b,d,av,hb,dv,ha,sb,bt,hd,rfl,bl,hc⟩
  choose! x y z pts using rep
  refine ⟨A,x,y,z,(Finset.card_image_of_injOn inj).ge,pts,?_⟩
  have lines (L) (hL : L ∈ A) :
      line[ℝ,x L,y L] = L ∧ line[ℝ,y L,z L] = L ∧ line[ℝ,z L,x L] = L := by
    obtain ⟨_,_,_,hx,hy,ht,hz,e,yl,_⟩ := pts L hL
    have yl' : y L ∈ line[ℝ,x L,z L] := (congrArg (fun K : AffineSubspace ℝ ℝ² => y L ∈ K) e).mp yl
    have xl := left_mem_affineSpan_pair ℝ (x L) (z L)
    have zl := right_mem_affineSpan_pair ℝ (x L) (z L)
    exact ⟨(affineSpan_pair_eq_of_mem_of_mem_of_ne xl yl' (distinct_of_lt (hx.trans hy))).trans e.symm,
      (affineSpan_pair_eq_of_mem_of_mem_of_ne yl' zl (distinct_of_lt (ht.trans (htu.trans hz)))).trans e.symm,
      (affineSpan_pair_eq_of_mem_of_mem_of_ne zl xl (distinct_of_lt (hx.trans (hst.trans (htu.trans hz)))).symm).trans e.symm⟩
  constructor
  · intro L hl M hm e
    rw [← (lines L hl).1, ← (lines M hm).1, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  constructor
  · intro L hl M hm e
    rw [← (lines L hl).2.1, ← (lines M hm).2.1, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · intro L hl M hm e
    rw [← (lines L hl).2.2, ← (lines M hm).2.2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
