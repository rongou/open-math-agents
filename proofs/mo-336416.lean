import OMAStatements.S_mo_336416

open OMA.S_mo_336416

namespace Mo336416Proof

/-! ### Section 1: Basic Incidence Helpers & Part 1 (Finite Projective Plane Order) -/

section ProjectivePlane

variable (P : AxiomaticProjectivePlane)

private noncomputable def joinLine {p q : P.Point} (h : p ≠ q) : P.Line :=
  Classical.choose (P.join_unique p q h)

private lemma joinLine_inc_left {p q : P.Point} (h : p ≠ q) : P.Inc p (joinLine P h) :=
  (Classical.choose_spec (P.join_unique p q h)).1.1

private lemma joinLine_inc_right {p q : P.Point} (h : p ≠ q) : P.Inc q (joinLine P h) :=
  (Classical.choose_spec (P.join_unique p q h)).1.2

private lemma joinLine_unique {p q : P.Point} (h : p ≠ q) {L : P.Line}
    (hp : P.Inc p L) (hq : P.Inc q L) : L = joinLine P h :=
  (Classical.choose_spec (P.join_unique p q h)).2 L ⟨hp, hq⟩

private noncomputable def meetPoint {L M : P.Line} (h : L ≠ M) : P.Point :=
  Classical.choose (P.meet_unique L M h)

private lemma meetPoint_inc_left {L M : P.Line} (h : L ≠ M) : P.Inc (meetPoint P h) L :=
  (Classical.choose_spec (P.meet_unique L M h)).1.1

private lemma meetPoint_inc_right {L M : P.Line} (h : L ≠ M) : P.Inc (meetPoint P h) M :=
  (Classical.choose_spec (P.meet_unique L M h)).1.2

private lemma meetPoint_unique {L M : P.Line} (h : L ≠ M) {p : P.Point}
    (hL : P.Inc p L) (hM : P.Inc p M) : p = meetPoint P h :=
  (Classical.choose_spec (P.meet_unique L M h)).2 p ⟨hL, hM⟩

private lemma exists_line_not_through (p : P.Point) : ∃ L : P.Line, ¬ P.Inc p L := by
  rcases P.exists_quadrangle with ⟨a, b, c, _, hab, hac, _, hbc, _, _, hnc⟩
  by_cases h1 : ¬ P.Inc p (joinLine P hab)
  · exact ⟨joinLine P hab, h1⟩
  · push Not at h1
    by_cases h2 : ¬ P.Inc p (joinLine P hac)
    · exact ⟨joinLine P hac, h2⟩
    · push Not at h2
      have hne : joinLine P hab ≠ joinLine P hac := by
        intro heq
        have hcL : P.Inc c (joinLine P hab) := heq ▸ joinLine_inc_right P hac
        exact (hnc (joinLine P hab)).1 ⟨joinLine_inc_left P hab, joinLine_inc_right P hab, hcL⟩
      have hpa : p = a := by
        have h1' := meetPoint_unique P hne h1 h2
        have h2' := meetPoint_unique P hne (joinLine_inc_left P hab) (joinLine_inc_left P hac)
        exact h1'.trans h2'.symm
      refine ⟨joinLine P hbc, ?_⟩
      intro hpbc
      rw [hpa] at hpbc
      exact (hnc (joinLine P hbc)).1 ⟨hpbc, joinLine_inc_left P hbc, joinLine_inc_right P hbc⟩

private lemma exists_point_not_on_two (L₁ L₂ : P.Line) :
    ∃ o : P.Point, ¬ P.Inc o L₁ ∧ ¬ P.Inc o L₂ := by
  rcases P.exists_quadrangle with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hnc⟩
  by_cases ha : ¬ P.Inc a L₁ ∧ ¬ P.Inc a L₂
  · exact ⟨a, ha⟩
  by_cases hb : ¬ P.Inc b L₁ ∧ ¬ P.Inc b L₂
  · exact ⟨b, hb⟩
  by_cases hc : ¬ P.Inc c L₁ ∧ ¬ P.Inc c L₂
  · exact ⟨c, hc⟩
  by_cases hd : ¬ P.Inc d L₁ ∧ ¬ P.Inc d L₂
  · exact ⟨d, hd⟩
  -- Every quadrangle vertex lies on L₁ or L₂. Since no 3 are collinear, each line has at most 2,
  -- hence exactly 2 of {a, b, c, d} lie on L₁ and the other 2 on L₂.
  have hpair : ∀ u v w z : P.Point,
      u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      (∀ L : P.Line, ¬ (P.Inc u L ∧ P.Inc v L ∧ P.Inc w L) ∧
        ¬ (P.Inc u L ∧ P.Inc v L ∧ P.Inc z L) ∧
        ¬ (P.Inc u L ∧ P.Inc w L ∧ P.Inc z L) ∧
        ¬ (P.Inc v L ∧ P.Inc w L ∧ P.Inc z L)) →
      P.Inc u L₁ → P.Inc v L₁ → P.Inc w L₂ → P.Inc z L₂ →
      ∃ o : P.Point, ¬ P.Inc o L₁ ∧ ¬ P.Inc o L₂ := by
    intro u v w z huv huw huz hvw hvz hwz hquad hu1 hv1 hw2 hz2
    have hLuw_ne_Lvz : joinLine P huw ≠ joinLine P hvz := by
      intro heq
      have hv_on : P.Inc v (joinLine P huw) := heq ▸ joinLine_inc_left P hvz
      exact (hquad (joinLine P huw)).1 ⟨joinLine_inc_left P huw, hv_on, joinLine_inc_right P huw⟩
    let o := meetPoint P hLuw_ne_Lvz
    have ho_uw : P.Inc o (joinLine P huw) := meetPoint_inc_left P hLuw_ne_Lvz
    have ho_vz : P.Inc o (joinLine P hvz) := meetPoint_inc_right P hLuw_ne_Lvz
    refine ⟨o, ?_, ?_⟩
    · intro ho1
      have hL1_ne_uw : L₁ ≠ joinLine P huw := by
        intro heq
        have hw1 : P.Inc w L₁ := heq.symm ▸ joinLine_inc_right P huw
        exact (hquad L₁).1 ⟨hu1, hv1, hw1⟩
      have hou : o = u := by
        have e1 := meetPoint_unique P hL1_ne_uw ho1 ho_uw
        have e2 := meetPoint_unique P hL1_ne_uw hu1 (joinLine_inc_left P huw)
        exact e1.trans e2.symm
      rw [hou] at ho_vz
      exact (hquad (joinLine P hvz)).2.1 ⟨ho_vz, joinLine_inc_left P hvz, joinLine_inc_right P hvz⟩
    · intro ho2
      have hL2_ne_uw : L₂ ≠ joinLine P huw := by
        intro heq
        have hu2 : P.Inc u L₂ := heq.symm ▸ joinLine_inc_left P huw
        exact (hquad L₂).2.2.1 ⟨hu2, hw2, hz2⟩
      have how : o = w := by
        have e1 := meetPoint_unique P hL2_ne_uw ho2 ho_uw
        have e2 := meetPoint_unique P hL2_ne_uw hw2 (joinLine_inc_right P huw)
        exact e1.trans e2.symm
      rw [how] at ho_vz
      exact (hquad (joinLine P hvz)).2.2.2 ⟨joinLine_inc_left P hvz, ho_vz, joinLine_inc_right P hvz⟩
  have ha' : P.Inc a L₁ ∨ P.Inc a L₂ := by tauto
  have hb' : P.Inc b L₁ ∨ P.Inc b L₂ := by tauto
  have hc' : P.Inc c L₁ ∨ P.Inc c L₂ := by tauto
  have hd' : P.Inc d L₁ ∨ P.Inc d L₂ := by tauto
  rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2 <;>
    rcases hc' with hc1 | hc2 <;> rcases hd' with hd1 | hd2
  · exact False.elim ((hnc L₁).1 ⟨ha1, hb1, hc1⟩)
  · exact False.elim ((hnc L₁).1 ⟨ha1, hb1, hc1⟩)
  · exact False.elim ((hnc L₁).2.1 ⟨ha1, hb1, hd1⟩)
  · exact hpair a b c d hab hac had hbc hbd hcd hnc ha1 hb1 hc2 hd2
  · exact False.elim ((hnc L₁).2.2.1 ⟨ha1, hc1, hd1⟩)
  · exact hpair a c b d hac hab had hbc.symm hcd hbd
      (fun L => ⟨fun ⟨h1, h2, h3⟩ => (hnc L).1 ⟨h1, h3, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.1 ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.1 ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.2 ⟨h2, h1, h3⟩⟩) ha1 hc1 hb2 hd2
  · exact hpair a d b c had hab hac hbd.symm hcd.symm hbc
      (fun L => ⟨fun ⟨h1, h2, h3⟩ => (hnc L).2.1 ⟨h1, h3, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.1 ⟨h1, h3, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).1 ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.2 ⟨h2, h3, h1⟩⟩) ha1 hd1 hb2 hc2
  · exact False.elim ((hnc L₂).2.2.2 ⟨hb2, hc2, hd2⟩)
  · exact False.elim ((hnc L₁).2.2.2 ⟨hb1, hc1, hd1⟩)
  · exact hpair b c a d hbc hab.symm hbd hac.symm hcd had
      (fun L => ⟨fun ⟨h1, h2, h3⟩ => (hnc L).1 ⟨h3, h1, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.2 ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.1 ⟨h2, h1, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.1 ⟨h2, h1, h3⟩⟩) hb1 hc1 ha2 hd2
  · exact hpair b d a c hbd hab.symm hbc had.symm hcd.symm hac
      (fun L => ⟨fun ⟨h1, h2, h3⟩ => (hnc L).2.1 ⟨h3, h1, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.2 ⟨h1, h3, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).1 ⟨h2, h1, h3⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.1 ⟨h2, h3, h1⟩⟩) hb1 hd1 ha2 hc2
  · exact False.elim ((hnc L₂).2.2.1 ⟨ha2, hc2, hd2⟩)
  · exact hpair c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab
      (fun L => ⟨fun ⟨h1, h2, h3⟩ => (hnc L).2.2.1 ⟨h3, h1, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.2.2 ⟨h3, h1, h2⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).1 ⟨h2, h3, h1⟩,
        fun ⟨h1, h2, h3⟩ => (hnc L).2.1 ⟨h2, h3, h1⟩⟩) hc1 hd1 ha2 hb2
  · exact False.elim ((hnc L₂).2.1 ⟨ha2, hb2, hd2⟩)
  · exact False.elim ((hnc L₂).1 ⟨ha2, hb2, hc2⟩)
  · exact False.elim ((hnc L₂).1 ⟨ha2, hb2, hc2⟩)

variable [Fintype P.Point] [Fintype P.Line]

private lemma card_pointsOn_eq_linesThrough {o : P.Point} {L : P.Line} (ho : ¬ P.Inc o L) :
    (pointsOn P L).card = (linesThrough P o).card := by
  classical
  refine Finset.card_bij (fun x hx => joinLine P (show o ≠ x from fun h => ho (h ▸ (Finset.mem_filter.mp hx).2)))
    ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinLine_inc_left P _⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx1L : P.Inc x₁ L := (Finset.mem_filter.mp hx₁).2
    have hx2L : P.Inc x₂ L := (Finset.mem_filter.mp hx₂).2
    have hLne : L ≠ joinLine P (show o ≠ x₁ from fun h => ho (h ▸ hx1L)) :=
      fun h => ho (h ▸ joinLine_inc_left P _)
    have e1 := meetPoint_unique P hLne hx1L (joinLine_inc_right P _)
    have e2 := meetPoint_unique P hLne hx2L (heq ▸ joinLine_inc_right P _)
    exact e1.trans e2.symm
  · intro M hM
    have hoM : P.Inc o M := (Finset.mem_filter.mp hM).2
    have hML : M ≠ L := fun h => ho (h ▸ hoM)
    let x := meetPoint P hML
    have hxL : P.Inc x L := meetPoint_inc_right P hML
    have hxM : P.Inc x M := meetPoint_inc_left P hML
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩, ?_⟩
    exact (joinLine_unique P (show o ≠ x from fun h => ho (h ▸ hxL)) hoM hxM).symm

private lemma card_pointsOn_eq (L₁ L₂ : P.Line) :
    (pointsOn P L₁).card = (pointsOn P L₂).card := by
  rcases exists_point_not_on_two P L₁ L₂ with ⟨o, ho1, ho2⟩
  rw [card_pointsOn_eq_linesThrough P ho1, card_pointsOn_eq_linesThrough P ho2]

private lemma card_linesThrough_eq_pointsOn (p : P.Point) (L : P.Line) :
    (linesThrough P p).card = (pointsOn P L).card := by
  rcases exists_line_not_through P p with ⟨M, hpM⟩
  rw [← card_pointsOn_eq_linesThrough P hpM, card_pointsOn_eq P M L]

private lemma part1_structure (q : ℕ) (hord : HasOrder P q) :
    (∀ L : P.Line, (pointsOn P L).card = q + 1) ∧
    (∀ p : P.Point, (linesThrough P p).card = q + 1) ∧
    Fintype.card P.Point = q ^ 2 + q + 1 ∧
    Fintype.card P.Line = q ^ 2 + q + 1 := by
  classical
  rcases hord with ⟨_, L₀, hL₀⟩
  have hLine : ∀ L : P.Line, (pointsOn P L).card = q + 1 := fun L =>
    (card_pointsOn_eq P L L₀).trans hL₀
  have hPt : ∀ p : P.Point, (linesThrough P p).card = q + 1 := fun p =>
    (card_linesThrough_eq_pointsOn P p L₀).trans hL₀
  -- Total points: partition univ \ {p₀} by linesThrough P p₀
  have hCardPt : Fintype.card P.Point = q ^ 2 + q + 1 := by
    rcases P.exists_quadrangle with ⟨p₀, _⟩
    have hsplit : (Finset.univ : Finset P.Point).card =
        ((Finset.univ : Finset P.Point).erase p₀).card + 1 :=
      (Finset.card_erase_add_one (Finset.mem_univ p₀)).symm
    have hpart : ((Finset.univ : Finset P.Point).erase p₀).card =
        ∑ L ∈ linesThrough P p₀, ((pointsOn P L).erase p₀).card := by
      have hbi : (Finset.univ : Finset P.Point).erase p₀ =
          (linesThrough P p₀).biUnion (fun L => (pointsOn P L).erase p₀) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
          linesThrough, pointsOn, Finset.mem_filter, true_and]
        constructor
        · intro hne
          exact ⟨joinLine P hne.symm, joinLine_inc_left P _, hne, joinLine_inc_right P _⟩
        · rintro ⟨_, _, hne, _⟩; exact hne
      rw [hbi, Finset.card_biUnion]
      intro L₁ hL₁ L₂ hL₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx1' := Finset.mem_erase.mp hx1
      have hx2' := Finset.mem_erase.mp hx2
      have hxL1 : P.Inc x L₁ := (Finset.mem_filter.mp hx1'.2).2
      have hxL2 : P.Inc x L₂ := (Finset.mem_filter.mp hx2'.2).2
      have hpL1 : P.Inc p₀ L₁ := (Finset.mem_filter.mp hL₁).2
      have hpL2 : P.Inc p₀ L₂ := (Finset.mem_filter.mp hL₂).2
      have e1 := meetPoint_unique P hne hxL1 hxL2
      have e2 := meetPoint_unique P hne hpL1 hpL2
      exact hx1'.1 (e1.trans e2.symm)
    have hsum : ∑ L ∈ linesThrough P p₀, ((pointsOn P L).erase p₀).card = (q + 1) * q := by
      have hterm : ∀ L ∈ linesThrough P p₀, ((pointsOn P L).erase p₀).card = q := by
        intro L hL
        have hpL : p₀ ∈ pointsOn P L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2⟩
        have hc := Finset.card_erase_add_one hpL
        rw [hLine L] at hc
        omega
      rw [Finset.sum_const_nat hterm, hPt p₀]
    change (Finset.univ : Finset P.Point).card = q ^ 2 + q + 1
    rw [hsplit, hpart, hsum]
    have : (q + 1) * q + 1 = q ^ 2 + q + 1 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.one_mul]
    exact this
  -- Total lines: partition univ \ {L₀} by pointsOn P L₀
  have hCardLn : Fintype.card P.Line = q ^ 2 + q + 1 := by
    have hsplit : (Finset.univ : Finset P.Line).card =
        ((Finset.univ : Finset P.Line).erase L₀).card + 1 :=
      (Finset.card_erase_add_one (Finset.mem_univ L₀)).symm
    have hpart : ((Finset.univ : Finset P.Line).erase L₀).card =
        ∑ p ∈ pointsOn P L₀, ((linesThrough P p).erase L₀).card := by
      have hbi : (Finset.univ : Finset P.Line).erase L₀ =
          (pointsOn P L₀).biUnion (fun p => (linesThrough P p).erase L₀) := by
        ext M
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
          linesThrough, pointsOn, Finset.mem_filter, true_and]
        constructor
        · intro hne
          exact ⟨meetPoint P hne.symm, meetPoint_inc_left P _, hne, meetPoint_inc_right P _⟩
        · rintro ⟨_, _, hne, _⟩; exact hne
      rw [hbi, Finset.card_biUnion]
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      have hM1' := Finset.mem_erase.mp hM1
      have hM2' := Finset.mem_erase.mp hM2
      have hp1M : P.Inc p₁ M := (Finset.mem_filter.mp hM1'.2).2
      have hp2M : P.Inc p₂ M := (Finset.mem_filter.mp hM2'.2).2
      have hp1L : P.Inc p₁ L₀ := (Finset.mem_filter.mp hp₁).2
      have hp2L : P.Inc p₂ L₀ := (Finset.mem_filter.mp hp₂).2
      have e1 := joinLine_unique P hne hp1M hp2M
      have e2 := joinLine_unique P hne hp1L hp2L
      exact hM1'.1 (e1.trans e2.symm)
    have hsum : ∑ p ∈ pointsOn P L₀, ((linesThrough P p).erase L₀).card = (q + 1) * q := by
      have hterm : ∀ p ∈ pointsOn P L₀, ((linesThrough P p).erase L₀).card = q := by
        intro p hp
        have hLp : L₀ ∈ linesThrough P p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        have hc := Finset.card_erase_add_one hLp
        rw [hPt p] at hc
        omega
      rw [Finset.sum_const_nat hterm, hLine L₀]
    change (Finset.univ : Finset P.Line).card = q ^ 2 + q + 1
    rw [hsplit, hpart, hsum]
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul]
  exact ⟨hLine, hPt, hCardPt, hCardLn⟩

/-! ### Section 2: Part 2 — Bose's Bound & Qvist's Nucleus Theorem -/

omit [Fintype P.Point] [Fintype P.Line] in
private lemma arc_join_inj (S : Finset P.Point) (harc : IsMArc P 2 S)
    {p x₁ x₂ : P.Point} (hp : p ∈ S) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (h1 : p ≠ x₁) (h2 : p ≠ x₂) (heq : joinLine P h1 = joinLine P h2) :
    x₁ = x₂ := by
  classical
  by_contra hne
  let L := joinLine P h1
  have hsub : ({p, x₁, x₂} : Finset P.Point) ⊆ S.filter (fun z => P.Inc z L) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_filter.mpr ?_
    rcases hz with rfl | rfl | rfl
    · exact ⟨hp, joinLine_inc_left P h1⟩
    · exact ⟨hx₁, joinLine_inc_right P h1⟩
    · exact ⟨hx₂, by show P.Inc z (joinLine P h1); rw [heq]; exact joinLine_inc_right P h2⟩
  have h3 : ({p, x₁, x₂} : Finset P.Point).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩
  have hle := Finset.card_le_card hsub
  have h2c := harc L
  omega

omit [Fintype P.Point] in
private lemma arc_partition_from_outside (S : Finset P.Point) {x : P.Point} (hx : x ∉ S) :
    S.card = ∑ L ∈ linesThrough P x, (by classical exact (S.filter (fun p => P.Inc p L)).card) := by
  classical
  have hbi : S = (linesThrough P x).biUnion (fun L => S.filter (fun p => P.Inc p L)) := by
    ext p
    simp only [Finset.mem_biUnion, linesThrough, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpS
      have hne : x ≠ p := fun h => hx (h ▸ hpS)
      exact ⟨joinLine P hne, joinLine_inc_left P hne, hpS, joinLine_inc_right P hne⟩
    · rintro ⟨_, _, hpS, _⟩; exact hpS
  conv_lhs => rw [hbi]
  rw [Finset.card_biUnion]
  intro L₁ hL₁ L₂ hL₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpL1 : P.Inc p L₁ := (Finset.mem_filter.mp hp1).2
  have hpL2 : P.Inc p L₂ := (Finset.mem_filter.mp hp2).2
  have hxL1 : P.Inc x L₁ := (Finset.mem_filter.mp hL₁).2
  have hxL2 : P.Inc x L₂ := (Finset.mem_filter.mp hL₂).2
  have e1 := meetPoint_unique P hne hpL1 hpL2
  have e2 := meetPoint_unique P hne hxL1 hxL2
  have hpx : p = x := e1.trans e2.symm
  exact hx (hpx ▸ (Finset.mem_filter.mp hp1).1)

private lemma part2_bose_qvist (q : ℕ) (hord : HasOrder P q)
    (S : Finset P.Point) (harc : IsMArc P 2 S) :
    S.card ≤ q + 2 ∧
    (q % 2 = 1 → S.card ≤ q + 1) ∧
    (q % 2 = 0 → S.card = q + 1 →
      ∃! N : P.Point, N ∉ S ∧
        (∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L) ∧
        IsMArc P 2 (by classical exact insert N S)) := by
  classical
  have ⟨hLine, hPt, hCardPt, _⟩ := part1_structure P q hord
  have hq2 : 2 ≤ q := hord.1
  obtain ⟨L_def, _⟩ := hord.2
  -- 1. S.card ≤ q + 2
  have hle2 : S.card ≤ q + 2 := by
    by_cases hempty : S = ∅
    · rw [hempty, Finset.card_empty]; omega
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨p, hp⟩
      have hcard_er : (S.erase p).card ≤ (linesThrough P p).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if h : p ≠ x then joinLine P h else L_def) ?_ ?_
        · intro x hx
          have hne : p ≠ x := (Finset.mem_erase.mp hx).1.symm
          simp only [dif_pos hne]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinLine_inc_left P hne⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : p ≠ x₁ := (Finset.mem_erase.mp hx₁).1.symm
          have h2 : p ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
          simp only [dif_pos h1, dif_pos h2] at heq
          exact arc_join_inj P S harc hp (Finset.mem_erase.mp hx₁).2 (Finset.mem_erase.mp hx₂).2 h1 h2 heq
      have hadd := Finset.card_erase_add_one hp
      rw [hPt p] at hcard_er
      omega
  -- 2. Odd q → S.card ≤ q + 1
  have hodd : q % 2 = 1 → S.card ≤ q + 1 := by
    intro hqodd
    by_contra hgt
    have hScard : S.card = q + 2 := by omega
    have hex_out : ∃ x : P.Point, x ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset P.Point) ⊆ S := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      change Fintype.card P.Point ≤ S.card at hle
      rw [hCardPt, hScard] at hle
      have : q * q ≥ 2 * q := Nat.mul_le_mul_right q hq2
      rw [Nat.pow_two] at hle
      omega
    rcases hex_out with ⟨x, hx⟩
    have hno_tang : ∀ L ∈ linesThrough P x, (S.filter (fun p => P.Inc p L)).card ≠ 1 := by
      intro L _ h1
      rcases Finset.card_eq_one.mp h1 with ⟨p, hp_eq⟩
      have hp_mem : p ∈ S.filter (fun z => P.Inc z L) := hp_eq ▸ Finset.mem_singleton_self p
      have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
      have hpL : P.Inc p L := (Finset.mem_filter.mp hp_mem).2
      have hL_in : L ∈ linesThrough P p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpL⟩
      -- Injection from S.erase p into (linesThrough P p).erase L
      have hcard_er : (S.erase p).card ≤ ((linesThrough P p).erase L).card := by
        refine Finset.card_le_card_of_injOn
          (fun y => if h : p ≠ y then joinLine P h else L) ?_ ?_
        · intro y hy
          have hne : p ≠ y := (Finset.mem_erase.mp hy).1.symm
          have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
          simp only [dif_pos hne]
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinLine_inc_left P hne⟩⟩
          intro hjeq
          have hyL : P.Inc y L := hjeq ▸ joinLine_inc_right P hne
          have hy_in : y ∈ S.filter (fun z => P.Inc z L) := Finset.mem_filter.mpr ⟨hyS, hyL⟩
          rw [hp_eq, Finset.mem_singleton] at hy_in
          exact hne hy_in.symm
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 : p ≠ y₁ := (Finset.mem_erase.mp hy₁).1.symm
          have h2 : p ≠ y₂ := (Finset.mem_erase.mp hy₂).1.symm
          simp only [dif_pos h1, dif_pos h2] at heq
          exact arc_join_inj P S harc hpS (Finset.mem_erase.mp hy₁).2 (Finset.mem_erase.mp hy₂).2 h1 h2 heq
      have he1 := Finset.card_erase_add_one hpS
      have he2 := Finset.card_erase_add_one hL_in
      rw [hPt p] at he2
      omega
    have heven_term : ∀ L ∈ linesThrough P x,
        (S.filter (fun p => P.Inc p L)).card % 2 = 0 := by
      intro L hL
      have hle := harc L
      have hne1 := hno_tang L hL
      omega
    have hsum_even : ∀ (A : Finset P.Line) (f : P.Line → ℕ),
        (∀ a ∈ A, f a % 2 = 0) → (∑ a ∈ A, f a) % 2 = 0 := by
      intro A f hf
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
        omega
    have hpart := arc_partition_from_outside P S hx
    have hSev : S.card % 2 = 0 := by
      rw [hpart]
      exact hsum_even (linesThrough P x) (fun L => (S.filter (fun p => P.Inc p L)).card) heven_term
    omega
  -- 3. Even q, S.card = q + 1 → Qvist's nucleus theorem
  have hqvist : q % 2 = 0 → S.card = q + 1 →
      ∃! N : P.Point, N ∉ S ∧
        (∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L) ∧
        IsMArc P 2 (insert N S) := by
    intro hqeven hScard
    -- Every p ∈ S has a unique tangent line
    have hex_tang : ∀ p ∈ S, ∃! L : P.Line, IsTangentAt P S p L := by
      intro p hp
      let secLines : Finset P.Line :=
        (S.erase p).image (fun y => if h : p ≠ y then joinLine P h else L_def)
      have hsub : secLines ⊆ linesThrough P p := by
        intro L hL
        rcases Finset.mem_image.mp hL with ⟨y, hy, rfl⟩
        have hne : p ≠ y := (Finset.mem_erase.mp hy).1.symm
        simp only [dif_pos hne]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, joinLine_inc_left P hne⟩
      have hsec_card : secLines.card = q := by
        rw [Finset.card_image_of_injOn]
        · have := Finset.card_erase_add_one hp; omega
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 : p ≠ y₁ := (Finset.mem_erase.mp hy₁).1.symm
          have h2 : p ≠ y₂ := (Finset.mem_erase.mp hy₂).1.symm
          simp only [dif_pos h1, dif_pos h2] at heq
          exact arc_join_inj P S harc hp (Finset.mem_erase.mp hy₁).2 (Finset.mem_erase.mp hy₂).2 h1 h2 heq
      have hdiff_card : (linesThrough P p \ secLines).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hPt p, hsec_card]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨L₀, hL₀_eq⟩
      have hL₀_mem : L₀ ∈ linesThrough P p \ secLines := hL₀_eq ▸ Finset.mem_singleton_self L₀
      have hL₀_thru : P.Inc p L₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hL₀_mem).1).2
      have hL₀_not_sec : L₀ ∉ secLines := (Finset.mem_sdiff.mp hL₀_mem).2
      have hL₀_tang : IsTangentAt P S p L₀ := by
        refine ⟨hp, hL₀_thru, ?_⟩
        have heq_sing : S.filter (fun z => P.Inc z L₀) = {p} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hzL⟩
            by_contra hne
            have hmem : L₀ ∈ secLines := by
              refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, hzS⟩, ?_⟩
              simp only [dif_pos (Ne.symm hne)]
              exact (joinLine_unique P (Ne.symm hne) hL₀_thru hzL).symm
            exact hL₀_not_sec hmem
          · rintro rfl; exact ⟨hp, hL₀_thru⟩
        rw [heq_sing, Finset.card_singleton]
      refine ⟨L₀, hL₀_tang, ?_⟩
      intro L hL
      have hL_in : L ∈ linesThrough P p \ secLines := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL.2.1⟩, ?_⟩
        intro hsec
        rcases Finset.mem_image.mp hsec with ⟨y, hy, rfl⟩
        have hne : p ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
        simp only [dif_pos hne] at hL
        have hsub2 : ({p, y} : Finset P.Point) ⊆ S.filter (fun z => P.Inc z (joinLine P hne)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hp, joinLine_inc_left P hne⟩
          · exact Finset.mem_filter.mpr ⟨hyS, joinLine_inc_right P hne⟩
        have h2le := Finset.card_le_card hsub2
        rw [Finset.card_pair hne] at h2le
        have h1 := hL.2.2
        omega
      rw [hL₀_eq, Finset.mem_singleton] at hL_in
      exact hL_in
    -- Define tang : P.Point → P.Line picking the unique tangent for p ∈ S
    let tang : P.Point → P.Line := fun p =>
      if h : p ∈ S then Classical.choose (hex_tang p h) else L_def
    have htang_spec : ∀ p ∈ S, IsTangentAt P S p (tang p) := by
      intro p hp
      simp only [tang, dif_pos hp]
      exact (Classical.choose_spec (hex_tang p hp)).1
    have htang_uniq : ∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → L = tang p := by
      intro p hp L hL
      simp only [tang, dif_pos hp]
      exact (Classical.choose_spec (hex_tang p hp)).2 L hL
    have htang_inj : Set.InjOn tang S := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := htang_spec p₁ hp₁
      have h2 := htang_spec p₂ hp₂
      by_contra hne
      have hsub : ({p₁, p₂} : Finset P.Point) ⊆ S.filter (fun z => P.Inc z (tang p₁)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp₁, h1.2.1⟩
        · exact Finset.mem_filter.mpr ⟨hp₂, heq ▸ h2.2.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle
      have h1c := h1.2.2
      omega
    let T : Finset P.Line := S.image tang
    have hT_card : T.card = q + 1 := by
      rw [Finset.card_image_of_injOn htang_inj, hScard]
    have hmem_T_iff : ∀ L : P.Line, L ∈ T ↔ (S.filter (fun z => P.Inc z L)).card = 1 := by
      intro L
      constructor
      · intro hL
        rcases Finset.mem_image.mp hL with ⟨p, hp, rfl⟩
        exact (htang_spec p hp).2.2
      · intro h1
        rcases Finset.card_eq_one.mp h1 with ⟨p, hp_eq⟩
        have hpm : p ∈ S.filter (fun z => P.Inc z L) := hp_eq ▸ Finset.mem_singleton_self p
        have hpS : p ∈ S := (Finset.mem_filter.mp hpm).1
        have hpL : P.Inc p L := (Finset.mem_filter.mp hpm).2
        have heq := htang_uniq p hpS L ⟨hpS, hpL, h1⟩
        exact Finset.mem_image.mpr ⟨p, hpS, heq.symm⟩
    -- Exterior points U := univ \ S
    let U : Finset P.Point := Finset.univ \ S
    have hU_card : U.card = q ^ 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S)]
      change Fintype.card P.Point - S.card = q ^ 2
      rw [hCardPt, hScard]; omega
    -- Tangent multiplicity t(x) for x ∈ U
    let t : P.Point → ℕ := fun x => (T.filter (fun L => P.Inc x L)).card
    -- Every x ∈ U has t(x) odd, hence 1 ≤ t(x)
    have ht_pos : ∀ x ∈ U, 1 ≤ t x := by
      intro x hxU
      have hx : x ∉ S := (Finset.mem_sdiff.mp hxU).2
      have hpart := arc_partition_from_outside P S hx
      have hmod : ∀ (A : Finset P.Line) (f : P.Line → ℕ),
          (∑ L ∈ A, f L) % 2 = (∑ L ∈ A, f L % 2) % 2 := by
        intro A f
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          omega
      have hSmod : S.card % 2 = (∑ L ∈ linesThrough P x,
          (S.filter (fun z => P.Inc z L)).card % 2) % 2 := by
        rw [hpart]; exact hmod _ _
      have hsum_eq_tx : (∑ L ∈ linesThrough P x, (S.filter (fun z => P.Inc z L)).card % 2) = t x := by
        have hstep : ∀ L ∈ linesThrough P x,
            (S.filter (fun z => P.Inc z L)).card % 2 = if L ∈ T then 1 else 0 := by
          intro L _
          have hle := harc L
          by_cases h1 : (S.filter (fun z => P.Inc z L)).card = 1
          · rw [if_pos ((hmem_T_iff L).mpr h1), h1]
          · rw [if_neg (fun h => h1 ((hmem_T_iff L).mp h))]
            omega
        rw [Finset.sum_congr rfl hstep, ← Finset.card_filter]
        congr 1
        ext L
        simp only [Finset.mem_filter, linesThrough, Finset.mem_univ, true_and, and_comm]
      rw [hsum_eq_tx, hScard] at hSmod
      have : t x % 2 = 1 := by omega
      omega
    -- Double-counting ∑ x ∈ U, t x = (q + 1) * q
    have hsum_t : ∑ x ∈ U, t x = (q + 1) * q := by
      have h1 : ∑ x ∈ U, t x = ∑ x ∈ U, ∑ L ∈ T, if P.Inc x L then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [t, Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ L ∈ T, (∑ x ∈ U, if P.Inc x L then 1 else 0) = q := by
        intro L hL
        rw [← Finset.card_filter]
        have heq_set : U.filter (fun x => P.Inc x L) =
            pointsOn P L \ (S.filter (fun x => P.Inc x L)) := by
          ext x
          simp only [U, pointsOn, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        have hsubL : S.filter (fun x => P.Inc x L) ⊆ pointsOn P L := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        rw [heq_set, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubL, hLine L, (hmem_T_iff L).mp hL]
        omega
      rw [Finset.sum_const_nat h2, hT_card]
    -- Therefore ∑ x ∈ U, (t x - 1) = q
    have hsum_tm1 : ∑ x ∈ U, (t x - 1) = q := by
      have hadd : (∑ x ∈ U, (t x - 1)) + U.card = ∑ x ∈ U, t x := by
        have hU1 : U.card = ∑ _x ∈ U, (1 : ℕ) := by simp
        rw [hU1, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have := ht_pos x hx
        omega
      rw [hU_card, hsum_t] at hadd
      rw [Nat.pow_two, Nat.add_mul, Nat.one_mul] at hadd
      omega
    -- Key Qvist lemma: for any tangent L₀ ∈ T and any x ∈ U with ¬ P.Inc x L₀, t x = 1
    have hqvist_outside : ∀ L₀ ∈ T, ∀ x ∈ U, ¬ P.Inc x L₀ → t x = 1 := by
      intro L₀ hL₀ x hxU hxL₀
      let A : Finset P.Point := U.filter (fun y => P.Inc y L₀)
      have hA_sub : A ⊆ U := Finset.filter_subset _ U
      -- ∑ y ∈ A, (t y - 1) = q
      have hsum_A : ∑ y ∈ A, (t y - 1) = q := by
        have hstep : ∀ y ∈ A, t y - 1 = ((T.erase L₀).filter (fun L => P.Inc y L)).card := by
          intro y hy
          have hyL₀ : P.Inc y L₀ := (Finset.mem_filter.mp hy).2
          have hmem : L₀ ∈ T.filter (fun L => P.Inc y L) := Finset.mem_filter.mpr ⟨hL₀, hyL₀⟩
          have heq : (T.erase L₀).filter (fun L => P.Inc y L) =
              (T.filter (fun L => P.Inc y L)).erase L₀ := by
            ext L; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq]
          have := Finset.card_erase_add_one hmem
          simp only [t]; omega
        rw [Finset.sum_congr rfl hstep]
        have h1 : (∑ y ∈ A, ((T.erase L₀).filter (fun L => P.Inc y L)).card) =
            ∑ y ∈ A, ∑ L ∈ T.erase L₀, if P.Inc y L then 1 else 0 := by
          apply Finset.sum_congr rfl; intro y _; rw [Finset.card_filter]
        rw [h1, Finset.sum_comm]
        have h2 : ∀ L ∈ T.erase L₀, (∑ y ∈ A, if P.Inc y L then 1 else 0) = 1 := by
          intro L hL
          rw [← Finset.card_filter]
          have hne : L ≠ L₀ := (Finset.mem_erase.mp hL).1
          have hLT : L ∈ T := (Finset.mem_erase.mp hL).2
          let z := meetPoint P hne
          have hzL : P.Inc z L := meetPoint_inc_left P hne
          have hzL₀ : P.Inc z L₀ := meetPoint_inc_right P hne
          have hzU : z ∈ U := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hzS
            rcases Finset.mem_image.mp hL₀ with ⟨p₀, hp₀, rfl⟩
            rcases Finset.mem_image.mp hLT with ⟨p, hp, rfl⟩
            have hz_eq_p₀ : z = p₀ := by
              have h1' := (htang_spec p₀ hp₀).2.2
              rcases Finset.card_eq_one.mp h1' with ⟨w, hw⟩
              have e1 : z ∈ S.filter (fun u => P.Inc u (tang p₀)) := Finset.mem_filter.mpr ⟨hzS, hzL₀⟩
              have e2 : p₀ ∈ S.filter (fun u => P.Inc u (tang p₀)) :=
                Finset.mem_filter.mpr ⟨hp₀, (htang_spec p₀ hp₀).2.1⟩
              rw [hw, Finset.mem_singleton] at e1 e2
              exact e1.trans e2.symm
            have hz_eq_p : z = p := by
              have h1' := (htang_spec p hp).2.2
              rcases Finset.card_eq_one.mp h1' with ⟨w, hw⟩
              have e1 : z ∈ S.filter (fun u => P.Inc u (tang p)) := Finset.mem_filter.mpr ⟨hzS, hzL⟩
              have e2 : p ∈ S.filter (fun u => P.Inc u (tang p)) :=
                Finset.mem_filter.mpr ⟨hp, (htang_spec p hp).2.1⟩
              rw [hw, Finset.mem_singleton] at e1 e2
              exact e1.trans e2.symm
            have hp_eq : p = p₀ := hz_eq_p.symm.trans hz_eq_p₀
            exact hne (congrArg tang hp_eq)
          have hsing : A.filter (fun y => P.Inc y L) = {z} := by
            ext y
            simp only [A, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hyL₀⟩, hyL⟩
              exact meetPoint_unique P hne hyL hyL₀
            · rintro rfl; exact ⟨⟨hzU, hzL₀⟩, hzL⟩
          rw [hsing, Finset.card_singleton]
        rw [Finset.sum_const_nat h2, mul_one]
        have := Finset.card_erase_add_one hL₀
        rw [hT_card] at this
        omega
      have hsplit : ∑ y ∈ A, (t y - 1) + ∑ y ∈ U \ A, (t y - 1) = ∑ y ∈ U, (t y - 1) := by
        rw [add_comm]; exact Finset.sum_sdiff hA_sub
      rw [hsum_A, hsum_tm1] at hsplit
      have hzero : ∑ y ∈ U \ A, (t y - 1) = 0 := by omega
      have hx_in : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hxU, fun h => hxL₀ (Finset.mem_filter.mp h).2⟩
      have htx0 : t x - 1 = 0 := Finset.sum_eq_zero_iff.mp hzero x hx_in
      have hge1 := ht_pos x hxU
      omega
    -- Pick two distinct points p₁, p₂ ∈ S and intersect their tangents to get the nucleus N
    have h2S : 2 ≤ S.card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨p₁, hp₁, p₂, hp₂, hp12⟩
    have hL12 : tang p₁ ≠ tang p₂ := fun h => hp12 (htang_inj hp₁ hp₂ h)
    let N := meetPoint P hL12
    have hN1 : P.Inc N (tang p₁) := meetPoint_inc_left P hL12
    have hN2 : P.Inc N (tang p₂) := meetPoint_inc_right P hL12
    have hN_not_S : N ∉ S := by
      intro hNS
      have h1 := (htang_spec p₁ hp₁).2.2
      have h2 := (htang_spec p₂ hp₂).2.2
      have e1 : N = p₁ := by
        rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
        have m1 : N ∈ S.filter (fun u => P.Inc u (tang p₁)) := Finset.mem_filter.mpr ⟨hNS, hN1⟩
        have m2 : p₁ ∈ S.filter (fun u => P.Inc u (tang p₁)) :=
          Finset.mem_filter.mpr ⟨hp₁, (htang_spec p₁ hp₁).2.1⟩
        rw [hw, Finset.mem_singleton] at m1 m2
        exact m1.trans m2.symm
      have e2 : N = p₂ := by
        rcases Finset.card_eq_one.mp h2 with ⟨w, hw⟩
        have m1 : N ∈ S.filter (fun u => P.Inc u (tang p₂)) := Finset.mem_filter.mpr ⟨hNS, hN2⟩
        have m2 : p₂ ∈ S.filter (fun u => P.Inc u (tang p₂)) :=
          Finset.mem_filter.mpr ⟨hp₂, (htang_spec p₂ hp₂).2.1⟩
        rw [hw, Finset.mem_singleton] at m1 m2
        exact m1.trans m2.symm
      exact hp12 (e1.symm.trans e2)
    have hNU : N ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hN_not_S⟩
    have htN_ge2 : 2 ≤ t N := by
      have hsub : ({tang p₁, tang p₂} : Finset P.Line) ⊆ T.filter (fun L => P.Inc N L) := by
        intro L hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tang hp₁, hN1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tang hp₂, hN2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hL12] at hle
      exact hle
    have hN_all_tang : ∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L := by
      intro p hp L hL
      have heq := htang_uniq p hp L hL
      rw [heq]
      by_contra hnot
      have h1 := hqvist_outside (tang p) (Finset.mem_image_of_mem tang hp) N hNU hnot
      omega
    have hN_arc : IsMArc P 2 (insert N S) := by
      intro L
      by_cases hNL : P.Inc N L
      · by_cases hS_meet : ∃ p ∈ S, P.Inc p L
        · rcases hS_meet with ⟨p, hp, hpL⟩
          have hNp : N ≠ p := fun h => hN_not_S (h ▸ hp)
          have hL_eq : L = tang p := by
            have hNt := hN_all_tang p hp (tang p) (htang_spec p hp)
            have e1 := joinLine_unique P hNp hNL hpL
            have e2 := joinLine_unique P hNp hNt (htang_spec p hp).2.1
            exact e1.trans e2.symm
          rw [hL_eq]
          have hfilt : (insert N S).filter (fun z => P.Inc z (tang p)) =
              insert N (S.filter (fun z => P.Inc z (tang p))) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzS, hzL⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hzS, hzL⟩
            · rintro (rfl | ⟨hzS, hzL⟩)
              · exact ⟨Or.inl rfl, hN_all_tang p hp (tang p) (htang_spec p hp)⟩
              · exact ⟨Or.inr hzS, hzL⟩
          rw [hfilt, Finset.card_insert_of_notMem (fun h => hN_not_S (Finset.mem_filter.mp h).1),
            (htang_spec p hp).2.2]
        · push Not at hS_meet
          have hfilt : (insert N S).filter (fun z => P.Inc z L) = {N} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hzS, hzL⟩
              · rfl
              · exact False.elim (hS_meet z hzS hzL)
            · rintro rfl; exact ⟨Or.inl rfl, hNL⟩
          rw [hfilt, Finset.card_singleton]
          omega
      · have hfilt : (insert N S).filter (fun z => P.Inc z L) = S.filter (fun z => P.Inc z L) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzS, hzL⟩
            · exact False.elim (hNL hzL)
            · exact ⟨hzS, hzL⟩
          · rintro ⟨hzS, hzL⟩; exact ⟨Or.inr hzS, hzL⟩
        rw [hfilt]
        exact harc L
    refine ⟨N, ⟨hN_not_S, hN_all_tang, hN_arc⟩, ?_⟩
    intro N' ⟨_, hN'_tang, _⟩
    have h1 := hN'_tang p₁ hp₁ (tang p₁) (htang_spec p₁ hp₁)
    have h2 := hN'_tang p₂ hp₂ (tang p₂) (htang_spec p₂ hp₂)
    exact meetPoint_unique P hL12 h1 h2
  exact ⟨hle2, hodd, hqvist⟩

/-! ### Section 3: Part 3A — Buekenhout Oval Involutions -/

omit [Fintype P.Line] in
private lemma part3a_buekenhout (q : ℕ) (_hord : HasOrder P q)
    (S : Finset P.Point) (harc : IsMArc P 2 S) (_hcard : S.card = q + 1)
    (p : P.Point) (hp : p ∉ S) :
    ∃ σ : P.Point → P.Point,
      (∀ x ∈ S, σ x ∈ S) ∧
      (∀ x ∈ S, σ (σ x) = x) ∧
      (∀ x ∈ S, IsCollinear3 P p x (σ x)) ∧
      (∀ x ∈ S, σ x = x ↔ ∃ L : P.Line, P.Inc p L ∧ IsTangentAt P S x L) := by
  classical
  let hasPartner : P.Point → Prop := fun x =>
    ∃ h : p ≠ x, ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinLine P h)
  let σ : P.Point → P.Point := fun x =>
    if h : hasPartner x then Classical.choose (Classical.choose_spec h) else x
  have hunique_partner : ∀ x ∈ S, ∀ (h : p ≠ x), ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      y₁ ≠ x → y₂ ≠ x → P.Inc y₁ (joinLine P h) → P.Inc y₂ (joinLine P h) → y₁ = y₂ := by
    intro x hx h y₁ hy₁ y₂ hy₂ h1x h2x h1L h2L
    by_contra hne
    have hsub : ({x, y₁, y₂} : Finset P.Point) ⊆ S.filter (fun z => P.Inc z (joinLine P h)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, joinLine_inc_right P h⟩
      · exact Finset.mem_filter.mpr ⟨hy₁, h1L⟩
      · exact Finset.mem_filter.mpr ⟨hy₂, h2L⟩
    have h3 : ({x, y₁, y₂} : Finset P.Point).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1x.symm, h2x.symm⟩
    have hle := Finset.card_le_card hsub
    have h2 := harc (joinLine P h)
    omega
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : hasPartner x
    · simp only [σ, dif_pos h]
      exact (Classical.choose_spec (Classical.choose_spec h)).1
    · simp only [σ, dif_neg h]; exact hx
  · intro x hx
    by_cases h : hasPartner x
    · have hσx : σ x = Classical.choose (Classical.choose_spec h) := dif_pos h
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      have hyS : σ x ∈ S := hσx ▸ hspec.1
      have hyx : σ x ≠ x := hσx ▸ hspec.2.1
      have hpx : p ≠ x := Classical.choose h
      have hyL : P.Inc (σ x) (joinLine P hpx) := hσx ▸ hspec.2.2
      have hpy : p ≠ σ x := fun heq => hp (heq ▸ hyS)
      have hL_eq : joinLine P hpy = joinLine P hpx :=
        (joinLine_unique P hpy (joinLine_inc_left P hpx) hyL).symm
      have hpart_y : hasPartner (σ x) :=
        ⟨hpy, x, hx, hyx.symm, hL_eq.symm ▸ joinLine_inc_right P hpx⟩
      have hσy : σ (σ x) = Classical.choose (Classical.choose_spec hpart_y) := dif_pos hpart_y
      have hspec_y := Classical.choose_spec (Classical.choose_spec hpart_y)
      have hzS : σ (σ x) ∈ S := hσy ▸ hspec_y.1
      have hzy : σ (σ x) ≠ σ x := hσy ▸ hspec_y.2.1
      have hzL : P.Inc (σ (σ x)) (joinLine P hpy) := hσy ▸ hspec_y.2.2
      exact hunique_partner (σ x) hyS hpy (σ (σ x)) hzS x hx hzy hyx.symm hzL
        (hL_eq.symm ▸ joinLine_inc_right P hpx)
    · simp only [σ, dif_neg h]
  · intro x hx
    have hpx : p ≠ x := fun heq => hp (heq ▸ hx)
    refine ⟨joinLine P hpx, joinLine_inc_left P hpx, joinLine_inc_right P hpx, ?_⟩
    by_cases h : hasPartner x
    · simp only [σ, dif_pos h]
      exact (Classical.choose_spec (Classical.choose_spec h)).2.2
    · simp only [σ, dif_neg h]; exact joinLine_inc_right P hpx
  · intro x hx
    have hpx : p ≠ x := fun heq => hp (heq ▸ hx)
    constructor
    · intro hfix
      have hnot : ¬ hasPartner x := by
        intro h
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        have hσx : σ x = Classical.choose (Classical.choose_spec h) := dif_pos h
        rw [hσx] at hfix
        exact hspec.2.1 hfix
      refine ⟨joinLine P hpx, joinLine_inc_left P hpx, hx, joinLine_inc_right P hpx, ?_⟩
      have hsing : S.filter (fun z => P.Inc z (joinLine P hpx)) = {x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hzL⟩
          by_contra hne
          exact hnot ⟨hpx, z, hzS, hne, hzL⟩
        · rintro rfl; exact ⟨hx, joinLine_inc_right P hpx⟩
      rw [hsing, Finset.card_singleton]
    · rintro ⟨L, hpL, _, hxL, hcard1⟩
      have hL_eq : L = joinLine P hpx := joinLine_unique P hpx hpL hxL
      rw [hL_eq] at hcard1 hxL
      have hnot : ¬ hasPartner x := by
        rintro ⟨_, y, hyS, hyx, hyL⟩
        rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
        have e1 : y ∈ S.filter (fun z => P.Inc z (joinLine P hpx)) := Finset.mem_filter.mpr ⟨hyS, hyL⟩
        have e2 : x ∈ S.filter (fun z => P.Inc z (joinLine P hpx)) := Finset.mem_filter.mpr ⟨hx, hxL⟩
        rw [hw, Finset.mem_singleton] at e1 e2
        exact hyx (e1.trans e2.symm)
      exact dif_neg hnot

end ProjectivePlane

/-! ### Section 4: Part 3B — Manin's Combinatorial Cubic Curves (CH-Quasigroups) -/

private lemma part3b_manin (Q : TotallySymmQuasigroup) (e : Q.Carrier) :
    (∀ x y : Q.Carrier, chAdd Q e x y = chAdd Q e y x) ∧
    (∀ x : Q.Carrier, chAdd Q e x e = x) ∧
    (∀ x : Q.Carrier, chAdd Q e x (chNeg Q e x) = e) ∧
    ((∀ x y z : Q.Carrier,
        chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) ↔ IsMedial Q) ∧
    (IsMedial Q →
      (∀ x y : Q.Carrier,
        Q.mul x y = chAdd Q e (Q.mul e e) (chNeg Q e (chAdd Q e x y))) ∧
      (∀ e' : Q.Carrier,
        let φ : Q.Carrier → Q.Carrier := fun x => Q.mul e (Q.mul e' x)
        Function.Bijective φ ∧
        ∀ x y : Q.Carrier, φ (chAdd Q e x y) = chAdd Q e' (φ x) (φ y))) := by
  have hcomm : ∀ x y : Q.Carrier, chAdd Q e x y = chAdd Q e y x := fun x y => by
    simp only [chAdd, Q.mul_comm x y]
  have hid : ∀ x : Q.Carrier, chAdd Q e x e = x := fun x => by
    simp only [chAdd, Q.mul_comm x e, Q.mul_left_cancel_invol]
  have hinv : ∀ x : Q.Carrier, chAdd Q e x (chNeg Q e x) = e := fun x => by
    simp only [chAdd, chNeg]
    rw [Q.mul_comm (Q.mul e e) x, Q.mul_left_cancel_invol, Q.mul_left_cancel_invol]
  have hmul_of_assoc :
      (∀ x y z : Q.Carrier, chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) →
      ∀ x y : Q.Carrier, Q.mul x y = chAdd Q e (Q.mul e e) (chNeg Q e (chAdd Q e x y)) := by
    intro hassoc x y
    -- First show for all z: Q.mul e z = chAdd Q e (Q.mul e e) (chNeg Q e z)
    have hmul_e : ∀ z : Q.Carrier, Q.mul e z = chAdd Q e (Q.mul e e) (chNeg Q e z) := by
      intro z
      have h1 : chAdd Q e (Q.mul e z) z = Q.mul e e := by
        simp only [chAdd]
        rw [Q.mul_comm (Q.mul e z) z, Q.mul_comm e z, Q.mul_left_cancel_invol]
      calc Q.mul e z
          = chAdd Q e (Q.mul e z) e := (hid _).symm
        _ = chAdd Q e (Q.mul e z) (chAdd Q e z (chNeg Q e z)) := by rw [hinv]
        _ = chAdd Q e (chAdd Q e (Q.mul e z) z) (chNeg Q e z) := (hassoc _ _ _).symm
        _ = chAdd Q e (Q.mul e e) (chNeg Q e z) := by rw [h1]
    have hxy : Q.mul x y = Q.mul e (chAdd Q e x y) := by
      simp only [chAdd, Q.mul_left_cancel_invol]
    rw [hxy, hmul_e]
  have hiff : (∀ x y z : Q.Carrier,
      chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) ↔ IsMedial Q := by
    constructor
    · intro hassoc a b c d
      have hneg_add : ∀ u v : Q.Carrier, chNeg Q e (chAdd Q e u v) = chAdd Q e (chNeg Q e u) (chNeg Q e v) := by
        intro u v
        have hsum : chAdd Q e (chAdd Q e u v) (chAdd Q e (chNeg Q e u) (chNeg Q e v)) = e := by
          calc chAdd Q e (chAdd Q e u v) (chAdd Q e (chNeg Q e u) (chNeg Q e v))
              = chAdd Q e u (chAdd Q e v (chAdd Q e (chNeg Q e u) (chNeg Q e v))) := hassoc _ _ _
            _ = chAdd Q e u (chAdd Q e (chAdd Q e v (chNeg Q e v)) (chNeg Q e u)) := by
                rw [hcomm (chNeg Q e u) (chNeg Q e v), hassoc]
            _ = chAdd Q e u (chAdd Q e e (chNeg Q e u)) := by rw [hinv]
            _ = chAdd Q e u (chNeg Q e u) := by rw [hcomm e, hid]
            _ = e := hinv u
        calc chNeg Q e (chAdd Q e u v)
            = chAdd Q e (chNeg Q e (chAdd Q e u v)) e := (hid _).symm
          _ = chAdd Q e (chNeg Q e (chAdd Q e u v))
                (chAdd Q e (chAdd Q e u v) (chAdd Q e (chNeg Q e u) (chNeg Q e v))) := by rw [hsum]
          _ = chAdd Q e (chAdd Q e (chNeg Q e (chAdd Q e u v)) (chAdd Q e u v))
                (chAdd Q e (chNeg Q e u) (chNeg Q e v)) := (hassoc _ _ _).symm
          _ = chAdd Q e e (chAdd Q e (chNeg Q e u) (chNeg Q e v)) := by
                rw [hcomm (chNeg Q e _), hinv]
          _ = chAdd Q e (chNeg Q e u) (chNeg Q e v) := by rw [hcomm e, hid]
      have hneg_neg : ∀ u : Q.Carrier, chNeg Q e (chNeg Q e u) = u := by
        intro u; simp only [chNeg, Q.mul_left_cancel_invol]
      have hform := hmul_of_assoc hassoc
      have hcalc : ∀ x y z w : Q.Carrier,
          Q.mul (Q.mul x y) (Q.mul z w) =
            chAdd Q e (chNeg Q e (Q.mul e e)) (chAdd Q e (chAdd Q e x y) (chAdd Q e z w)) := by
        intro x y z w
        rw [hform (Q.mul x y) (Q.mul z w), hform x y, hform z w]
        simp only [hneg_add, hneg_neg]
        -- Simplify c + ((-c + (x + y)) + (-c + (z + w))) = -c + ((x + y) + (z + w))
        let c := Q.mul e e
        have : chAdd Q e c (chAdd Q e (chAdd Q e (chNeg Q e c) (chAdd Q e x y))
            (chAdd Q e (chNeg Q e c) (chAdd Q e z w))) =
            chAdd Q e (chNeg Q e c) (chAdd Q e (chAdd Q e x y) (chAdd Q e z w)) := by
          calc chAdd Q e c (chAdd Q e (chAdd Q e (chNeg Q e c) (chAdd Q e x y))
                  (chAdd Q e (chNeg Q e c) (chAdd Q e z w)))
              = chAdd Q e (chAdd Q e c (chAdd Q e (chNeg Q e c) (chAdd Q e x y)))
                  (chAdd Q e (chNeg Q e c) (chAdd Q e z w)) := (hassoc _ _ _).symm
            _ = chAdd Q e (chAdd Q e x y) (chAdd Q e (chNeg Q e c) (chAdd Q e z w)) := by
                    rw [← hassoc c (chNeg Q e c), hinv, hcomm e, hid]
            _ = chAdd Q e (chNeg Q e c) (chAdd Q e (chAdd Q e x y) (chAdd Q e z w)) := by
                    rw [← hassoc, hcomm (chAdd Q e x y) (chNeg Q e c), hassoc]
        exact this
      rw [hcalc a b c d, hcalc a c b d]
      congr 1
      calc chAdd Q e (chAdd Q e a b) (chAdd Q e c d)
          = chAdd Q e a (chAdd Q e b (chAdd Q e c d)) := hassoc _ _ _
        _ = chAdd Q e a (chAdd Q e c (chAdd Q e b d)) := by
            rw [← hassoc b c d, hcomm b c, hassoc c b d]
        _ = chAdd Q e (chAdd Q e a c) (chAdd Q e b d) := (hassoc _ _ _).symm
    · intro hmed x y z
      simp only [chAdd]
      congr 1
      calc Q.mul (Q.mul e (Q.mul x y)) z
          = Q.mul (Q.mul e (Q.mul x y)) (Q.mul e (Q.mul e z)) := by
              rw [Q.mul_left_cancel_invol]
        _ = Q.mul (Q.mul e e) (Q.mul (Q.mul x y) (Q.mul e z)) := hmed _ _ _ _
        _ = Q.mul (Q.mul e e) (Q.mul (Q.mul x e) (Q.mul y z)) := by rw [hmed x y e z]
        _ = Q.mul (Q.mul e (Q.mul x e)) (Q.mul e (Q.mul y z)) := (hmed _ _ _ _).symm
        _ = Q.mul x (Q.mul e (Q.mul y z)) := by rw [Q.mul_comm x e, Q.mul_left_cancel_invol]
  refine ⟨hcomm, hid, hinv, hiff, ?_⟩
  intro hmed
  have hassoc := hiff.mpr hmed
  refine ⟨hmul_of_assoc hassoc, ?_⟩
  intro e'
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : Q.mul e' (Q.mul e (Q.mul e (Q.mul e' x))) =
          Q.mul e' (Q.mul e (Q.mul e (Q.mul e' y))) := congrArg (fun t => Q.mul e' (Q.mul e t)) hxy
      simpa only [Q.mul_left_cancel_invol] using h1
    · intro y
      refine ⟨Q.mul e' (Q.mul e y), ?_⟩
      simp only [Q.mul_left_cancel_invol]
  · intro x y
    have hadd_e' : ∀ u v : Q.Carrier,
        chAdd Q e' u v = chAdd Q e (chAdd Q e u v) (chNeg Q e e') := by
      intro u v
      have hform := hmul_of_assoc hassoc
      have hneg_add : ∀ a b : Q.Carrier,
          chNeg Q e (chAdd Q e a b) = chAdd Q e (chNeg Q e a) (chNeg Q e b) := by
        intro a b
        have hsum : chAdd Q e (chAdd Q e a b) (chAdd Q e (chNeg Q e a) (chNeg Q e b)) = e := by
          calc chAdd Q e (chAdd Q e a b) (chAdd Q e (chNeg Q e a) (chNeg Q e b))
              = chAdd Q e a (chAdd Q e b (chAdd Q e (chNeg Q e a) (chNeg Q e b))) := hassoc _ _ _
            _ = chAdd Q e a (chAdd Q e (chAdd Q e b (chNeg Q e b)) (chNeg Q e a)) := by
                rw [hcomm (chNeg Q e a) (chNeg Q e b), hassoc]
            _ = chAdd Q e a (chAdd Q e e (chNeg Q e a)) := by rw [hinv]
            _ = chAdd Q e a (chNeg Q e a) := by rw [hcomm e, hid]
            _ = e := hinv a
        calc chNeg Q e (chAdd Q e a b)
            = chAdd Q e (chNeg Q e (chAdd Q e a b)) e := (hid _).symm
          _ = chAdd Q e (chNeg Q e (chAdd Q e a b))
                (chAdd Q e (chAdd Q e a b) (chAdd Q e (chNeg Q e a) (chNeg Q e b))) := by rw [hsum]
          _ = chAdd Q e (chAdd Q e (chNeg Q e (chAdd Q e a b)) (chAdd Q e a b))
                (chAdd Q e (chNeg Q e a) (chNeg Q e b)) := (hassoc _ _ _).symm
          _ = chAdd Q e e (chAdd Q e (chNeg Q e a) (chNeg Q e b)) := by
                rw [hcomm (chNeg Q e _), hinv]
          _ = chAdd Q e (chNeg Q e a) (chNeg Q e b) := by rw [hcomm e, hid]
      have hneg_neg : ∀ a : Q.Carrier, chNeg Q e (chNeg Q e a) = a := fun a => by
        simp only [chNeg, Q.mul_left_cancel_invol]
      change Q.mul e' (Q.mul u v) = _
      rw [hform e' (Q.mul u v), hform u v]
      simp only [hneg_add, hneg_neg]
      let c := Q.mul e e
      calc chAdd Q e c (chAdd Q e (chNeg Q e e') (chAdd Q e (chNeg Q e c) (chAdd Q e u v)))
          = chAdd Q e c (chAdd Q e (chAdd Q e (chNeg Q e c) (chAdd Q e u v)) (chNeg Q e e')) := by
              rw [hcomm (chNeg Q e e') _]
        _ = chAdd Q e (chAdd Q e c (chAdd Q e (chNeg Q e c) (chAdd Q e u v))) (chNeg Q e e') :=
              (hassoc _ _ _).symm
        _ = chAdd Q e (chAdd Q e u v) (chNeg Q e e') := by
              rw [← hassoc c (chNeg Q e c), hinv, hcomm e, hid]
    have hphi_eq : ∀ z : Q.Carrier, Q.mul e (Q.mul e' z) = chAdd Q e z e' := fun z => by
      simp only [chAdd, Q.mul_comm z e']
    dsimp only
    rw [hadd_e', hphi_eq, hphi_eq, hphi_eq]
    calc chAdd Q e (chAdd Q e x y) e'
        = chAdd Q e (chAdd Q e (chAdd Q e x y) e') e := (hid _).symm
      _ = chAdd Q e (chAdd Q e (chAdd Q e x y) e') (chAdd Q e e' (chNeg Q e e')) := by rw [hinv]
      _ = chAdd Q e (chAdd Q e (chAdd Q e (chAdd Q e x y) e') e') (chNeg Q e e') := (hassoc _ _ _).symm
      _ = chAdd Q e (chAdd Q e (chAdd Q e x e') (chAdd Q e y e')) (chNeg Q e e') := by
            congr 1
            calc chAdd Q e (chAdd Q e (chAdd Q e x y) e') e'
                = chAdd Q e x (chAdd Q e (chAdd Q e y e') e') := by
                    rw [hassoc x y e', hassoc x (chAdd Q e y e') e']
              _ = chAdd Q e x (chAdd Q e e' (chAdd Q e y e')) := by rw [hcomm (chAdd Q e y e') e']
              _ = chAdd Q e (chAdd Q e x e') (chAdd Q e y e') := (hassoc _ _ _).symm

/-! ### Section 5: Part 4 — Explicit Cyclic Singer Planes P²(F₂) and P²(F₃) -/

private def fanoInc (p L : Fin 7) : Prop :=
  (p.1 + L.1) % 7 = 0 ∨ (p.1 + L.1) % 7 = 1 ∨ (p.1 + L.1) % 7 = 3

private instance : DecidableRel fanoInc := fun p L => by
  unfold fanoInc; infer_instance

private def fanoPlane : AxiomaticProjectivePlane where
  Point := Fin 7
  Line := Fin 7
  Inc := fanoInc
  join_unique := by
    simp only [ExistsUnique]
    decide
  meet_unique := by
    simp only [ExistsUnique]
    decide
  exists_quadrangle := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    decide

private def p3Inc (p L : Fin 13) : Prop :=
  (p.1 + L.1) % 13 = 0 ∨ (p.1 + L.1) % 13 = 1 ∨ (p.1 + L.1) % 13 = 3 ∨ (p.1 + L.1) % 13 = 9

private instance : DecidableRel p3Inc := fun p L => by
  unfold p3Inc; infer_instance

private def p3Plane : AxiomaticProjectivePlane where
  Point := Fin 13
  Line := Fin 13
  Inc := p3Inc
  join_unique := by
    simp only [ExistsUnique]
    decide
  meet_unique := by
    simp only [ExistsUnique]
    decide
  exists_quadrangle := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    decide

private def fanoArc : Finset (Fin 7) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩}

private lemma fano_line0_iff : ∀ x : Fin 7,
    fanoInc x ⟨0, by decide⟩ ↔
      x ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 7)) := by
  decide

private lemma fano_arc_card : fanoArc.card = 4 := by decide

private lemma fano_arc_le : ∀ L : Fin 7, (fanoArc.filter (fun p => fanoInc p L)).card ≤ 2 := by
  decide

private def p3Arc : Finset (Fin 13) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩}

private lemma p3_line0_iff : ∀ x : Fin 13,
    p3Inc x ⟨0, by decide⟩ ↔
      x ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩} : Finset (Fin 13)) := by
  decide

private lemma p3_arc_card : p3Arc.card = 4 := by decide

private lemma p3_arc_le : ∀ L : Fin 13, (p3Arc.filter (fun p => p3Inc p L)).card ≤ 2 := by
  decide

private instance : Fintype fanoPlane.Point := inferInstanceAs (Fintype (Fin 7))
private instance : Fintype fanoPlane.Line := inferInstanceAs (Fintype (Fin 7))
private instance : Fintype p3Plane.Point := inferInstanceAs (Fintype (Fin 13))
private instance : Fintype p3Plane.Line := inferInstanceAs (Fintype (Fin 13))

private lemma part4_fano :
    ∃ (P₂ : AxiomaticProjectivePlane) (_ : Fintype P₂.Point) (_ : Fintype P₂.Line),
      HasOrder P₂ 2 ∧
      ∃ S : Finset P₂.Point, IsMArc P₂ 2 S ∧ S.card = 4 := by
  refine ⟨fanoPlane, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨by decide, (⟨0, by decide⟩ : Fin 7), ?_⟩
    have h : pointsOn fanoPlane (⟨0, by decide⟩ : Fin 7) =
        ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 7)) := by
      ext x
      simp only [pointsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fano_line0_iff x
    rw [h]; decide
  · refine ⟨fanoArc, ?_, fano_arc_card⟩
    intro L
    let L' : Fin 7 := L
    have hle := fano_arc_le L'
    have heq : @Finset.filter (Fin 7) (fun p => fanoInc p L')
        (Classical.decPred _) fanoArc =
        fanoArc.filter (fun p => fanoInc p L') := by
      exact Finset.ext fun x => (@Finset.mem_filter _ (fun p => fanoInc p L') (Classical.decPred _) _ _).trans (@Finset.mem_filter _ (fun p => fanoInc p L') inferInstance _ _).symm
    exact le_trans (le_of_eq (congrArg Finset.card heq)) hle

private lemma part4_p3 :
    ∃ (P₃ : AxiomaticProjectivePlane) (_ : Fintype P₃.Point) (_ : Fintype P₃.Line),
      HasOrder P₃ 3 ∧
      (∃ S : Finset P₃.Point, IsMArc P₃ 2 S ∧ S.card = 4) ∧
      (∀ S : Finset P₃.Point, IsMArc P₃ 2 S → S.card ≤ 4) := by
  have hord : HasOrder p3Plane 3 := by
    refine ⟨by decide, (⟨0, by decide⟩ : Fin 13), ?_⟩
    have h : pointsOn p3Plane (⟨0, by decide⟩ : Fin 13) =
        ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩} : Finset (Fin 13)) := by
      ext x
      simp only [pointsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact p3_line0_iff x
    rw [h]; decide
  refine ⟨p3Plane, inferInstance, inferInstance, hord, ?_, ?_⟩
  · refine ⟨p3Arc, ?_, p3_arc_card⟩
    intro L
    let L' : Fin 13 := L
    have hle := p3_arc_le L'
    have heq : @Finset.filter (Fin 13) (fun p => p3Inc p L')
        (Classical.decPred _) p3Arc =
        p3Arc.filter (fun p => p3Inc p L') := by
      exact Finset.ext fun x => (@Finset.mem_filter _ (fun p => p3Inc p L') (Classical.decPred _) _ _).trans (@Finset.mem_filter _ (fun p => p3Inc p L') inferInstance _ _).symm
    exact le_trans (le_of_eq (congrArg Finset.card heq)) hle
  · intro S hS
    exact (part2_bose_qvist p3Plane 3 hord S hS).2.1 (by decide)

end Mo336416Proof

open OMA.S_mo_336416 in
theorem OMA.solution : type_of% @OMA.S_mo_336416.main :=
  ⟨fun P _ _ q h => Mo336416Proof.part1_structure P q h,
   fun P _ _ q h S hS => Mo336416Proof.part2_bose_qvist P q h S hS,
   fun P _ _ q h S hS hc p hp => Mo336416Proof.part3a_buekenhout P q h S hS hc p hp,
   fun Q e => Mo336416Proof.part3b_manin Q e,
   Mo336416Proof.part4_fano,
   Mo336416Proof.part4_p3⟩
