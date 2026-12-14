import OMAStatements.S_mo_352830

open OMA.S_mo_352830

namespace OMA.P_mo_352830

/-! ### Part 1: Universal Closure Laws for RLP, ROrth, LLP, LOrth -/

private theorem rorth_closed (C : SmallCat) (S : MorClass C) : RightClosed (ROrth S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Isomorphisms
    intro X Y f ⟨g, hgf, hfg⟩ A B l _ u v hsq
    refine ⟨C.comp g v, ⟨?_, ?_⟩, ?_⟩
    · calc
        C.comp (C.comp g v) l = C.comp g (C.comp v l) := C.assoc g v l
        _ = C.comp g (C.comp f u) := by rw [hsq]
        _ = C.comp (C.comp g f) u := (C.assoc g f u).symm
        _ = u := by rw [hgf, C.id_comp]
    · calc
        C.comp f (C.comp g v) = C.comp (C.comp f g) v := (C.assoc f g v).symm
        _ = v := by rw [hfg, C.id_comp]
    · intro d' _ hd'
      calc
        d' = C.comp (C.id X) d' := (C.id_comp d').symm
        _ = C.comp (C.comp g f) d' := by rw [hgf]
        _ = C.comp g (C.comp f d') := C.assoc g f d'
        _ = C.comp g v := by rw [hd']
  · -- Composition
    intro X Y Z g f hg hf A B l hl u v hsq
    have hsq1 : C.comp g (C.comp f u) = C.comp v l := by
      rw [← C.assoc g f u]; exact hsq
    obtain ⟨d2, ⟨hd2l, hd2g⟩, huniq2⟩ := hg l hl (C.comp f u) v hsq1
    obtain ⟨d1, ⟨hd1l, hd1f⟩, huniq1⟩ := hf l hl u d2 hd2l.symm
    refine ⟨d1, ⟨hd1l, ?_⟩, ?_⟩
    · rw [C.assoc g f d1, hd1f, hd2g]
    · intro d' hd'l hd'gf
      have hfd' : C.comp f d' = d2 := by
        apply huniq2 (C.comp f d')
        · rw [C.assoc f d' l, hd'l]
        · rw [← C.assoc g f d']; exact hd'gf
      exact huniq1 d' hd'l hfd'
  · -- Retracts in C^{[1]}
    intro A B X Y f g ⟨i1, r1, i2, r2, hr1, hr2, hgi, hfr⟩ hg U V l hl u v hsq
    have hsqg : C.comp g (C.comp i1 u) = C.comp (C.comp i2 v) l := by
      calc
        C.comp g (C.comp i1 u) = C.comp (C.comp g i1) u := (C.assoc g i1 u).symm
        _ = C.comp (C.comp i2 f) u := by rw [hgi]
        _ = C.comp i2 (C.comp f u) := C.assoc i2 f u
        _ = C.comp i2 (C.comp v l) := by rw [hsq]
        _ = C.comp (C.comp i2 v) l := (C.assoc i2 v l).symm
    obtain ⟨dg, ⟨hdgl, hdgg⟩, huniqg⟩ := hg l hl (C.comp i1 u) (C.comp i2 v) hsqg
    refine ⟨C.comp r1 dg, ⟨?_, ?_⟩, ?_⟩
    · calc
        C.comp (C.comp r1 dg) l = C.comp r1 (C.comp dg l) := C.assoc r1 dg l
        _ = C.comp r1 (C.comp i1 u) := by rw [hdgl]
        _ = C.comp (C.comp r1 i1) u := (C.assoc r1 i1 u).symm
        _ = u := by rw [hr1, C.id_comp]
    · calc
        C.comp f (C.comp r1 dg) = C.comp (C.comp f r1) dg := (C.assoc f r1 dg).symm
        _ = C.comp (C.comp r2 g) dg := by rw [hfr]
        _ = C.comp r2 (C.comp g dg) := C.assoc r2 g dg
        _ = C.comp r2 (C.comp i2 v) := by rw [hdgg]
        _ = C.comp (C.comp r2 i2) v := (C.assoc r2 i2 v).symm
        _ = v := by rw [hr2, C.id_comp]
    · intro d' hd'l hd'f
      have hid' : C.comp i1 d' = dg := by
        apply huniqg (C.comp i1 d')
        · rw [C.assoc i1 d' l, hd'l]
        · calc
            C.comp g (C.comp i1 d') = C.comp (C.comp g i1) d' := (C.assoc g i1 d').symm
            _ = C.comp (C.comp i2 f) d' := by rw [hgi]
            _ = C.comp i2 (C.comp f d') := C.assoc i2 f d'
            _ = C.comp i2 v := by rw [hd'f]
      calc
        d' = C.comp (C.id A) d' := (C.id_comp d').symm
        _ = C.comp (C.comp r1 i1) d' := by rw [hr1]
        _ = C.comp r1 (C.comp i1 d') := C.assoc r1 i1 d'
        _ = C.comp r1 dg := by rw [hid']
  · -- Pullbacks (base-change)
    intro P X Y Z p1 p2 r g ⟨hpb_sq, hpb_up⟩ hr A B l hl u v hsq
    have hsqr : C.comp r (C.comp p1 u) = C.comp (C.comp g v) l := by
      calc
        C.comp r (C.comp p1 u) = C.comp (C.comp r p1) u := (C.assoc r p1 u).symm
        _ = C.comp (C.comp g p2) u := by rw [hpb_sq]
        _ = C.comp g (C.comp p2 u) := C.assoc g p2 u
        _ = C.comp g (C.comp v l) := by rw [hsq]
        _ = C.comp (C.comp g v) l := (C.assoc g v l).symm
    obtain ⟨dr, ⟨hdrl, hdrr⟩, huniqr⟩ := hr l hl (C.comp p1 u) (C.comp g v) hsqr
    obtain ⟨d, ⟨hdp1, hdp2⟩, huniqpb⟩ := hpb_up dr v hdrr
    have hdl : C.comp d l = u := by
      obtain ⟨k, ⟨_, _⟩, huniqk⟩ := hpb_up (C.comp p1 u) (C.comp p2 u)
        (by rw [← C.assoc r p1 u, hpb_sq, C.assoc g p2 u])
      have hk1 : C.comp d l = k := huniqk (C.comp d l)
        (by rw [← C.assoc p1 d l, hdp1, hdrl])
        (by rw [← C.assoc p2 d l, hdp2, hsq])
      have hk2 : u = k := huniqk u rfl rfl
      exact hk1.trans hk2.symm
    refine ⟨d, ⟨hdl, hdp2⟩, ?_⟩
    intro d' hd'l hd'p2
    have hp1d' : C.comp p1 d' = dr := by
      apply huniqr (C.comp p1 d')
      · rw [C.assoc p1 d' l, hd'l]
      · rw [← C.assoc r p1 d', hpb_sq, C.assoc g p2 d', hd'p2]
    exact huniqpb d' hp1d' hd'p2

private theorem rlp_closed (C : SmallCat) (S : MorClass C) : RightClosed (RLP S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f ⟨g, hgf, hfg⟩ A B l _ u v hsq
    refine ⟨C.comp g v, ?_, ?_⟩
    · rw [C.assoc g v l, ← hsq, ← C.assoc g f u, hgf, C.id_comp]
    · rw [← C.assoc f g v, hfg, C.id_comp]
  · intro X Y Z g f hg hf A B l hl u v hsq
    have hsq1 : C.comp g (C.comp f u) = C.comp v l := by rw [← C.assoc g f u]; exact hsq
    obtain ⟨d2, hd2l, hd2g⟩ := hg l hl (C.comp f u) v hsq1
    obtain ⟨d1, hd1l, hd1f⟩ := hf l hl u d2 hd2l.symm
    exact ⟨d1, hd1l, by rw [C.assoc g f d1, hd1f, hd2g]⟩
  · intro A B X Y f g ⟨i1, r1, i2, r2, hr1, hr2, hgi, hfr⟩ hg U V l hl u v hsq
    have hsqg : C.comp g (C.comp i1 u) = C.comp (C.comp i2 v) l := by
      rw [← C.assoc g i1 u, hgi, C.assoc i2 f u, hsq, ← C.assoc i2 v l]
    obtain ⟨dg, hdgl, hdgg⟩ := hg l hl (C.comp i1 u) (C.comp i2 v) hsqg
    refine ⟨C.comp r1 dg, ?_, ?_⟩
    · rw [C.assoc r1 dg l, hdgl, ← C.assoc r1 i1 u, hr1, C.id_comp]
    · rw [← C.assoc f r1 dg, hfr, C.assoc r2 g dg, hdgg, ← C.assoc r2 i2 v, hr2, C.id_comp]
  · intro P X Y Z p1 p2 r g ⟨hpb_sq, hpb_up⟩ hr A B l hl u v hsq
    have hsqr : C.comp r (C.comp p1 u) = C.comp (C.comp g v) l := by
      rw [← C.assoc r p1 u, hpb_sq, C.assoc g p2 u, hsq, ← C.assoc g v l]
    obtain ⟨dr, hdrl, hdrr⟩ := hr l hl (C.comp p1 u) (C.comp g v) hsqr
    obtain ⟨d, ⟨hdp1, hdp2⟩, _⟩ := hpb_up dr v hdrr
    have hdl : C.comp d l = u := by
      obtain ⟨k, _, huniqk⟩ := hpb_up (C.comp p1 u) (C.comp p2 u)
        (by rw [← C.assoc r p1 u, hpb_sq, C.assoc g p2 u])
      exact (huniqk (C.comp d l) (by rw [← C.assoc p1 d l, hdp1, hdrl])
        (by rw [← C.assoc p2 d l, hdp2, hsq])).trans (huniqk u rfl rfl).symm
    exact ⟨d, hdl, hdp2⟩

private theorem lorth_closed (C : SmallCat) (T : MorClass C) : LeftClosed (LOrth T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Isomorphisms
    intro X Y f ⟨g, hgf, hfg⟩ A B r _ u v hsq
    refine ⟨C.comp u g, ⟨?_, ?_⟩, ?_⟩
    · rw [C.assoc u g f, hgf, C.comp_id]
    · rw [← C.assoc r u g, hsq, C.assoc v f g, hfg, C.comp_id]
    · intro d' hd' _
      calc
        d' = C.comp d' (C.id Y) := (C.comp_id d').symm
        _ = C.comp d' (C.comp f g) := by rw [hfg]
        _ = C.comp (C.comp d' f) g := (C.assoc d' f g).symm
        _ = C.comp u g := by rw [hd']
  · -- Composition
    intro X Y Z g f hg hf A B r hr u v hsq
    have hsq1 : C.comp r u = C.comp (C.comp v g) f := by rw [C.assoc v g f]; exact hsq
    obtain ⟨d1, ⟨hd1f, hd1r⟩, huniq1⟩ := hf r hr u (C.comp v g) hsq1
    obtain ⟨d2, ⟨hd2g, hd2r⟩, huniq2⟩ := hg r hr d1 v hd1r
    refine ⟨d2, ⟨?_, hd2r⟩, ?_⟩
    · rw [← C.assoc d2 g f, hd2g, hd1f]
    · intro d' hd'gf hd'r
      have hd'g : C.comp d' g = d1 := by
        apply huniq1 (C.comp d' g)
        · rw [C.assoc d' g f]; exact hd'gf
        · rw [← C.assoc r d' g, hd'r]
      exact huniq2 d' hd'g hd'r
  · -- Retracts in C^{[1]}
    intro A B X Y f g ⟨i1, r1, i2, r2, hr1, hr2, hgi, hfr⟩ hg U V r hr u v hsq
    have hsqg : C.comp r (C.comp u r1) = C.comp (C.comp v r2) g := by
      calc
        C.comp r (C.comp u r1) = C.comp (C.comp r u) r1 := (C.assoc r u r1).symm
        _ = C.comp (C.comp v f) r1 := by rw [hsq]
        _ = C.comp v (C.comp f r1) := C.assoc v f r1
        _ = C.comp v (C.comp r2 g) := by rw [hfr]
        _ = C.comp (C.comp v r2) g := (C.assoc v r2 g).symm
    obtain ⟨dg, ⟨hdgg, hdgr⟩, huniqg⟩ := hg r hr (C.comp u r1) (C.comp v r2) hsqg
    refine ⟨C.comp dg i2, ⟨?_, ?_⟩, ?_⟩
    · calc
        C.comp (C.comp dg i2) f = C.comp dg (C.comp i2 f) := C.assoc dg i2 f
        _ = C.comp dg (C.comp g i1) := by rw [hgi]
        _ = C.comp (C.comp dg g) i1 := (C.assoc dg g i1).symm
        _ = C.comp (C.comp u r1) i1 := by rw [hdgg]
        _ = C.comp u (C.comp r1 i1) := C.assoc u r1 i1
        _ = u := by rw [hr1, C.comp_id]
    · calc
        C.comp r (C.comp dg i2) = C.comp (C.comp r dg) i2 := (C.assoc r dg i2).symm
        _ = C.comp (C.comp v r2) i2 := by rw [hdgr]
        _ = C.comp v (C.comp r2 i2) := C.assoc v r2 i2
        _ = v := by rw [hr2, C.comp_id]
    · intro d' hd'f hd'r
      have hd'r2 : C.comp d' r2 = dg := by
        apply huniqg (C.comp d' r2)
        · rw [C.assoc d' r2 g, ← hfr, ← C.assoc d' f r1, hd'f]
        · rw [← C.assoc r d' r2, hd'r]
      calc
        d' = C.comp d' (C.id B) := (C.comp_id d').symm
        _ = C.comp d' (C.comp r2 i2) := by rw [hr2]
        _ = C.comp (C.comp d' r2) i2 := (C.assoc d' r2 i2).symm
        _ = C.comp dg i2 := by rw [hd'r2]
  · -- Pushouts (cobase-change)
    intro X Y Z Q l g q1 q2 ⟨hpo_sq, hpo_up⟩ hl A B r hr u v hsq
    have hsql : C.comp r (C.comp u g) = C.comp (C.comp v q1) l := by
      calc
        C.comp r (C.comp u g) = C.comp (C.comp r u) g := (C.assoc r u g).symm
        _ = C.comp (C.comp v q2) g := by rw [hsq]
        _ = C.comp v (C.comp q2 g) := C.assoc v q2 g
        _ = C.comp v (C.comp q1 l) := by rw [hpo_sq]
        _ = C.comp (C.comp v q1) l := (C.assoc v q1 l).symm
    obtain ⟨dl, ⟨hdll, hdlr⟩, huniql⟩ := hl r hr (C.comp u g) (C.comp v q1) hsql
    obtain ⟨d, ⟨hdq1, hdq2⟩, huniqpo⟩ := hpo_up dl u hdll
    have hdr : C.comp r d = v := by
      obtain ⟨k, _, huniqk⟩ := hpo_up (C.comp v q1) (C.comp v q2)
        (by rw [C.assoc v q1 l, hpo_sq, ← C.assoc v q2 g])
      exact (huniqk (C.comp r d)
        (by rw [C.assoc r d q1, hdq1, hdlr])
        (by rw [C.assoc r d q2, hdq2, hsq])).trans (huniqk v rfl rfl).symm
    refine ⟨d, ⟨hdq2, hdr⟩, ?_⟩
    intro d' hd'q2 hd'r
    have hd'q1 : C.comp d' q1 = dl := by
      apply huniql (C.comp d' q1)
      · rw [C.assoc d' q1 l, hpo_sq, ← C.assoc d' q2 g, hd'q2]
      · rw [← C.assoc r d' q1, hd'r]
    exact huniqpo d' hd'q1 hd'q2

private theorem llp_closed (C : SmallCat) (T : MorClass C) : LeftClosed (LLP T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f ⟨g, hgf, hfg⟩ A B r _ u v hsq
    refine ⟨C.comp u g, ?_, ?_⟩
    · rw [C.assoc u g f, hgf, C.comp_id]
    · rw [← C.assoc r u g, hsq, C.assoc v f g, hfg, C.comp_id]
  · intro X Y Z g f hg hf A B r hr u v hsq
    have hsq1 : C.comp r u = C.comp (C.comp v g) f := by rw [C.assoc v g f]; exact hsq
    obtain ⟨d1, hd1f, hd1r⟩ := hf r hr u (C.comp v g) hsq1
    obtain ⟨d2, hd2g, hd2r⟩ := hg r hr d1 v hd1r
    exact ⟨d2, by rw [← C.assoc d2 g f, hd2g, hd1f], hd2r⟩
  · intro A B X Y f g ⟨i1, r1, i2, r2, hr1, hr2, hgi, hfr⟩ hg U V r hr u v hsq
    have hsqg : C.comp r (C.comp u r1) = C.comp (C.comp v r2) g := by
      rw [← C.assoc r u r1, hsq, C.assoc v f r1, hfr, ← C.assoc v r2 g]
    obtain ⟨dg, hdgg, hdgr⟩ := hg r hr (C.comp u r1) (C.comp v r2) hsqg
    refine ⟨C.comp dg i2, ?_, ?_⟩
    · rw [C.assoc dg i2 f, ← hgi, ← C.assoc dg g i1, hdgg, C.assoc u r1 i1, hr1, C.comp_id]
    · rw [← C.assoc r dg i2, hdgr, C.assoc v r2 i2, hr2, C.comp_id]
  · intro X Y Z Q l g q1 q2 ⟨hpo_sq, hpo_up⟩ hl A B r hr u v hsq
    have hsql : C.comp r (C.comp u g) = C.comp (C.comp v q1) l := by
      rw [← C.assoc r u g, hsq, C.assoc v q2 g, ← hpo_sq, ← C.assoc v q1 l]
    obtain ⟨dl, hdll, hdlr⟩ := hl r hr (C.comp u g) (C.comp v q1) hsql
    obtain ⟨d, ⟨hdq1, hdq2⟩, _⟩ := hpo_up dl u hdll
    have hdr : C.comp r d = v := by
      obtain ⟨k, _, huniqk⟩ := hpo_up (C.comp v q1) (C.comp v q2)
        (by rw [C.assoc v q1 l, hpo_sq, ← C.assoc v q2 g])
      exact (huniqk (C.comp r d)
        (by rw [C.assoc r d q1, hdq1, hdlr])
        (by rw [C.assoc r d q2, hdq2, hsq])).trans (huniqk v rfl rfl).symm
    exact ⟨d, hdq2, hdr⟩

private theorem part1_closure_laws (C : SmallCat) (S : MorClass C) :
    RightClosed (RLP S) ∧ RightClosed (ROrth S) ∧
    LeftClosed (LLP S) ∧ LeftClosed (LOrth S) :=
  ⟨rlp_closed C S, rorth_closed C S, llp_closed C S, lorth_closed C S⟩

/-! ### Part 2: Non-Dual Reflective Arrow-Category Criterion for OFS Right Classes -/

private theorem reflection_leg_lorth {C : SmallCat} {M : MorClass C}
    (hRC : RightClosed M) (hPB : HasMPullbacks M)
    {X Y E : C.Obj} {f : C.Hom X Y} {l : C.Hom X E} {r : C.Hom E Y}
    (hRef : IsCodomainReflection M f l r) : LOrth M l := by
  obtain ⟨hMr, hrl, hUniv⟩ := hRef
  intro A B m hMm u v hsq
  obtain ⟨P, p1, p2, ⟨hpb_sq, hpb_up⟩⟩ := hPB m v hMm
  have hMp2 : M p2 := hRC.2.2.2 p1 p2 m v ⟨hpb_sq, hpb_up⟩ hMm
  have hMrp2 : M (C.comp r p2) := hRC.2.1 r p2 hMr hMp2
  obtain ⟨k, ⟨hkp1, hkp2⟩, huniqk⟩ := hpb_up u l hsq
  have hrp2k : C.comp (C.comp r p2) k = f := by
    rw [C.assoc r p2 k, hkp2, hrl]
  obtain ⟨h, ⟨hhl, hhrp2⟩, huniqh⟩ := hUniv (C.comp r p2) k hMrp2 hrp2k
  -- Show p2 ∘ h = id_E via uniqueness of the reflection of f into r
  have hp2h : C.comp p2 h = C.id E := by
    obtain ⟨w, _, huniqw⟩ := hUniv r l hMr hrl
    have hw1 : C.comp p2 h = w :=
      huniqw (C.comp p2 h) (by rw [C.assoc p2 h l, hhl, hkp2]) (by rw [← C.assoc r p2 h]; exact hhrp2)
    have hw2 : C.id E = w := huniqw (C.id E) (C.id_comp l) (C.comp_id r)
    exact hw1.trans hw2.symm
  refine ⟨C.comp p1 h, ⟨?_, ?_⟩, ?_⟩
  · rw [C.assoc p1 h l, hhl, hkp1]
  · rw [← C.assoc m p1 h, hpb_sq, C.assoc v p2 h, hp2h, C.comp_id]
  · intro d' hd'l hd'm
    obtain ⟨h', ⟨hh'p1, hh'p2⟩, _⟩ := hpb_up d' (C.id E) (by rw [C.comp_id]; exact hd'm)
    have hh'l : C.comp h' l = k :=
      huniqk (C.comp h' l)
        (by rw [← C.assoc p1 h' l, hh'p1, hd'l])
        (by rw [← C.assoc p2 h' l, hh'p2, C.id_comp])
    have hh'rp2 : C.comp (C.comp r p2) h' = r := by
      rw [C.assoc r p2 h', hh'p2, C.comp_id]
    have hh'eq : h' = h := huniqh h' hh'l hh'rp2
    rw [← hh'p1, hh'eq]

private theorem part2_reflective_ofs (C : SmallCat) (M : MorClass C)
    (hRC : RightClosed M) (hPB : HasMPullbacks M)
    (hRefl : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      ∃ (E : C.Obj) (l : C.Hom X E) (r : C.Hom E Y), IsCodomainReflection M f l r) :
    IsOFS (LOrth M) M := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    obtain ⟨E, l, r, hRef⟩ := hRefl f
    exact ⟨E, l, r, reflection_leg_lorth hRC hPB hRef, hRef.1, hRef.2.1⟩
  · intro X Y f
    exact Iff.rfl
  · intro X Y f
    constructor
    · intro hMf A B l hl
      exact hl f hMf
    · intro hRf
      obtain ⟨E, l, r, hRef⟩ := hRefl f
      have hlL : LOrth M l := reflection_leg_lorth hRC hPB hRef
      have hMr : M r := hRef.1
      have hrl : C.comp r l = f := hRef.2.1
      -- Lift square `f ∘ id_X = r ∘ l` using `l ⊥ f`
      obtain ⟨d, ⟨hdl, hfd⟩, _⟩ := hRf l hlL (C.id X) r (by rw [C.comp_id, hrl])
      -- Show `l ∘ d = id_E` using `l ⊥ r`
      obtain ⟨w, _, huniqw⟩ := hlL r hMr l r (by rfl)
      have hw1 : C.comp l d = w :=
        huniqw (C.comp l d) (by rw [C.assoc l d l, hdl, C.comp_id])
          (by rw [← C.assoc r l d, hrl, hfd])
      have hw2 : C.id E = w := huniqw (C.id E) (C.id_comp l) (C.comp_id r)
      have hld : C.comp l d = C.id E := hw1.trans hw2.symm
      have hMl : M l := hRC.1 l ⟨d, hdl, hld⟩
      rw [← hrl]
      exact hRC.2.1 r l hMr hMl

/-! ### Part 3: Concrete Non-Degenerate Positive & Negative Witnesses on the 3-Chain Poset -/

private def poset3 : SmallCat where
  Obj := Fin 3
  Hom i j := PLift (i.val ≤ j.val)
  id _ := ⟨Nat.le_refl _⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def p0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def p1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def p2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private theorem le01 : (0 : Nat) ≤ 1 := Nat.zero_le 1
private theorem le02 : (0 : Nat) ≤ 2 := Nat.zero_le 2
private theorem le12 : (1 : Nat) ≤ 2 := Nat.le_succ 1
private theorem not_le10 : ¬ ((1 : Nat) ≤ 0) := Nat.not_succ_le_zero 0
private theorem not_le20 : ¬ ((2 : Nat) ≤ 0) := Nat.not_succ_le_zero 1
private theorem not_le21 : ¬ ((2 : Nat) ≤ 1) := fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)

private def poset3L : MorClass poset3 :=
  fun {i j} _ => j.val ≤ 1 ∨ i.val = j.val

private def poset3R : MorClass poset3 :=
  fun {i j} _ => 1 ≤ i.val ∨ i.val = j.val

private theorem poset3_orth {A B X Y : Fin 3} (l : poset3.Hom A B) (r : poset3.Hom X Y)
    (hl : poset3L l) (hr : poset3R r) : IsOrth l r := by
  intro u v _
  have hBX : B.val ≤ X.val := by
    rcases hl with hB1 | hAB
    · rcases hr with hX1 | hXY
      · exact Nat.le_trans hB1 hX1
      · rw [hXY]; exact v.down
    · rw [← hAB]; exact u.down
  exact ⟨⟨hBX⟩, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

private theorem poset3_factor {X Y : Fin 3} (f : poset3.Hom X Y) :
    ∃ (E : Fin 3) (l : poset3.Hom X E) (r : poset3.Hom E Y),
      poset3L l ∧ poset3R r ∧ poset3.comp r l = f := by
  rcases X with ⟨xv, hx⟩
  rcases Y with ⟨yv, hy⟩
  match xv, hx, yv, hy, f with
  | 0, _, 0, _, _ => exact ⟨p0, ⟨Nat.le_refl 0⟩, ⟨Nat.le_refl 0⟩, Or.inr rfl, Or.inr rfl, rfl⟩
  | 0, _, 1, _, _ => exact ⟨p1, ⟨le01⟩, ⟨Nat.le_refl 1⟩, Or.inl (Nat.le_refl 1), Or.inr rfl, rfl⟩
  | 0, _, 2, _, _ => exact ⟨p1, ⟨le01⟩, ⟨le12⟩, Or.inl (Nat.le_refl 1), Or.inl (Nat.le_refl 1), rfl⟩
  | 1, _, 1, _, _ => exact ⟨p1, ⟨Nat.le_refl 1⟩, ⟨Nat.le_refl 1⟩, Or.inr rfl, Or.inr rfl, rfl⟩
  | 1, _, 2, _, _ => exact ⟨p1, ⟨Nat.le_refl 1⟩, ⟨le12⟩, Or.inr rfl, Or.inl (Nat.le_refl 1), rfl⟩
  | 2, _, 2, _, _ => exact ⟨p2, ⟨Nat.le_refl 2⟩, ⟨Nat.le_refl 2⟩, Or.inr rfl, Or.inr rfl, rfl⟩
  | 1, _, 0, _, ⟨h⟩ => exact absurd h not_le10
  | 2, _, 0, _, ⟨h⟩ => exact absurd h not_le20
  | 2, _, 1, _, ⟨h⟩ => exact absurd h not_le21

private theorem poset3_isOFS : IsOFS poset3L poset3R := by
  refine ⟨fun f => poset3_factor f, ?_, ?_⟩
  · intro X Y f
    constructor
    · intro hL A B r hR
      exact poset3_orth f r hL hR
    · intro hLO
      rcases X with ⟨xv, hx⟩
      rcases Y with ⟨yv, hy⟩
      match xv, hx, yv, hy, f with
      | 0, _, 0, _, _ => exact Or.inr rfl
      | 0, _, 1, _, _ => exact Or.inl (Nat.le_refl 1)
      | 1, _, 1, _, _ => exact Or.inr rfl
      | 2, _, 2, _, _ => exact Or.inr rfl
      | 0, _, 2, _, _ =>
        obtain ⟨d, _, _⟩ := hLO (X := p1) (Y := p2) ⟨le12⟩
          (Or.inl (Nat.le_refl 1)) ⟨le01⟩ ⟨Nat.le_refl 2⟩ rfl
        exact absurd d.down not_le21
      | 1, _, 2, _, _ =>
        obtain ⟨d, _, _⟩ := hLO (X := p1) (Y := p2) ⟨le12⟩
          (Or.inl (Nat.le_refl 1)) ⟨Nat.le_refl 1⟩ ⟨Nat.le_refl 2⟩ rfl
        exact absurd d.down not_le21
      | 1, _, 0, _, ⟨h⟩ => exact absurd h not_le10
      | 2, _, 0, _, ⟨h⟩ => exact absurd h not_le20
      | 2, _, 1, _, ⟨h⟩ => exact absurd h not_le21
  · intro X Y f
    constructor
    · intro hR A B l hL
      exact poset3_orth l f hL hR
    · intro hRO
      rcases X with ⟨xv, hx⟩
      rcases Y with ⟨yv, hy⟩
      match xv, hx, yv, hy, f with
      | 0, _, 0, _, _ => exact Or.inr rfl
      | 1, _, 1, _, _ => exact Or.inr rfl
      | 1, _, 2, _, _ => exact Or.inl (Nat.le_refl 1)
      | 2, _, 2, _, _ => exact Or.inr rfl
      | 0, _, 1, _, _ =>
        obtain ⟨d, _, _⟩ := hRO (A := p0) (B := p1) ⟨le01⟩
          (Or.inl (Nat.le_refl 1)) ⟨Nat.le_refl 0⟩ ⟨Nat.le_refl 1⟩ rfl
        exact absurd d.down not_le10
      | 0, _, 2, _, _ =>
        obtain ⟨d, _, _⟩ := hRO (A := p0) (B := p1) ⟨le01⟩
          (Or.inl (Nat.le_refl 1)) ⟨Nat.le_refl 0⟩ ⟨le12⟩ rfl
        exact absurd d.down not_le10
      | 1, _, 0, _, ⟨h⟩ => exact absurd h not_le10
      | 2, _, 0, _, ⟨h⟩ => exact absurd h not_le20
      | 2, _, 1, _, ⟨h⟩ => exact absurd h not_le21

private theorem poset3_isWFS : IsWFS poset3L poset3R := by
  obtain ⟨hFac, hL, hR⟩ := poset3_isOFS
  refine ⟨hFac, ?_, ?_⟩
  · intro X Y f
    constructor
    · intro hf A B r hr u v hsq
      obtain ⟨d, hpair, _⟩ := (hL f).mp hf r hr u v hsq
      exact ⟨d, hpair⟩
    · intro hLLP
      apply (hL f).mpr
      intro A B r hr u v hsq
      obtain ⟨d, hpair⟩ := hLLP r hr u v hsq
      exact ⟨d, hpair, fun d' _ _ => by cases d; cases d'; rfl⟩
  · intro X Y f
    constructor
    · intro hf A B l hl u v hsq
      obtain ⟨d, hpair, _⟩ := (hR f).mp hf l hl u v hsq
      exact ⟨d, hpair⟩
    · intro hRLP
      apply (hR f).mpr
      intro A B l hl u v hsq
      obtain ⟨d, hpair⟩ := hRLP l hl u v hsq
      exact ⟨d, hpair, fun d' _ _ => by cases d; cases d'; rfl⟩

private def poset3Bad : MorClass poset3 :=
  fun {i j} _ => ¬ (i.val = 0 ∧ j.val = 2)

private theorem part3_witnesses :
    (∃ (C : SmallCat) (L R : MorClass C)
        (X1 Y1 X2 Y2 X3 Y3 : C.Obj)
        (fL : C.Hom X1 Y1) (fR : C.Hom X2 Y2) (fMid : C.Hom X3 Y3),
      IsOFS L R ∧ IsWFS L R ∧
      (L fL ∧ ¬ R fL) ∧ (R fR ∧ ¬ L fR) ∧ (¬ L fMid ∧ ¬ R fMid)) ∧
    (∃ (C : SmallCat) (M_bad : MorClass C),
      (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → M_bad f) ∧
      (∀ L : MorClass C, ¬ IsWFS L M_bad) ∧
      (∀ L : MorClass C, ¬ IsOFS L M_bad)) := by
  constructor
  · refine ⟨poset3, poset3L, poset3R, p0, p1, p1, p2, p0, p2,
      ⟨le01⟩, ⟨le12⟩, ⟨le02⟩, poset3_isOFS, poset3_isWFS, ?_, ?_, ?_⟩
    · refine ⟨Or.inl (Nat.le_refl 1), ?_⟩
      intro h
      rcases h with h1 | h2
      · exact not_le10 h1
      · exact Nat.noConfusion h2
    · refine ⟨Or.inl (Nat.le_refl 1), ?_⟩
      intro h
      rcases h with h1 | h2
      · exact not_le21 h1
      · exact Nat.noConfusion (Nat.succ.inj h2)
    · refine ⟨?_, ?_⟩
      · intro h
        rcases h with h1 | h2
        · exact not_le21 h1
        · exact Nat.noConfusion h2
      · intro h
        rcases h with h1 | h2
        · exact not_le10 h1
        · exact Nat.noConfusion h2
  · refine ⟨poset3, poset3Bad, ?_, ?_, ?_⟩
    · intro X Y f ⟨g, _, _⟩ ⟨hX0, hY2⟩
      have hle : 2 ≤ 0 := by rw [← hY2, ← hX0]; exact g.down
      exact not_le20 hle
    · intro L ⟨_, _, hR⟩
      let f01 : poset3.Hom p0 p1 := ⟨le01⟩
      let f12 : poset3.Hom p1 p2 := ⟨le12⟩
      have h01 : poset3Bad f01 := fun ⟨_, h12⟩ => Nat.noConfusion (Nat.succ.inj h12)
      have h12 : poset3Bad f12 := fun ⟨h10, _⟩ => Nat.noConfusion h10
      have h02_rlp : RLP L (poset3.comp f12 f01) :=
        (rlp_closed poset3 L).2.1 f12 f01 ((hR f12).mp h12) ((hR f01).mp h01)
      have h02_bad : poset3Bad (poset3.comp f12 f01) := (hR (poset3.comp f12 f01)).mpr h02_rlp
      exact h02_bad ⟨rfl, rfl⟩
    · intro L ⟨_, _, hR⟩
      let f01 : poset3.Hom p0 p1 := ⟨le01⟩
      let f12 : poset3.Hom p1 p2 := ⟨le12⟩
      have h01 : poset3Bad f01 := fun ⟨_, h12⟩ => Nat.noConfusion (Nat.succ.inj h12)
      have h12 : poset3Bad f12 := fun ⟨h10, _⟩ => Nat.noConfusion h10
      have h02_ro : ROrth L (poset3.comp f12 f01) :=
        (rorth_closed poset3 L).2.1 f12 f01 ((hR f12).mp h12) ((hR f01).mp h01)
      have h02_bad : poset3Bad (poset3.comp f12 f01) := (hR (poset3.comp f12 f01)).mpr h02_ro
      exact h02_bad ⟨rfl, rfl⟩

end OMA.P_mo_352830

theorem OMA.solution : type_of% @OMA.S_mo_352830.main :=
  ⟨OMA.P_mo_352830.part1_closure_laws,
   OMA.P_mo_352830.part2_reflective_ofs,
   OMA.P_mo_352830.part3_witnesses⟩
