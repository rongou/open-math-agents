import OMAStatements.S_mo_94657
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_94657

abbrev AbGrp.toACG {A : Type} (g : AbGrp A) : AddCommGroup A :=
  letI : Zero A := ⟨g.zero⟩
  letI : Add A := ⟨g.add⟩
  letI : Neg A := ⟨g.neg⟩
  { add_assoc := g.add_assoc
    zero_add := g.zero_add
    add_zero := fun a => by
      show g.add a g.zero = a
      rw [g.add_comm]; exact g.zero_add a
    add_comm := g.add_comm
    neg_add_cancel := fun a => by
      show g.add (g.neg a) a = g.zero
      rw [g.add_comm]; exact g.add_neg a
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem hom_zero' {A B : Type} (gA : AbGrp A) (gB : AbGrp B) (f : A → B)
    (hf : ∀ a b, f (gA.add a b) = gB.add (f a) (f b)) : f gA.zero = gB.zero := by
  letI := gA.toACG; letI := gB.toACG
  exact (AddMonoidHom.mk' f hf).map_zero

theorem hom_sub' {A B : Type} (gA : AbGrp A) (gB : AbGrp B) (f : A → B)
    (hf : ∀ a b, f (gA.add a b) = gB.add (f a) (f b)) (a b : A) :
    f (sub gA a b) = sub gB (f a) (f b) := by
  letI := gA.toACG; letI := gB.toACG
  exact (AddMonoidHom.mk' f hf).map_sub a b

theorem sub_self' {A : Type} (g : AbGrp A) (a : A) : sub g a a = g.zero := g.add_neg a

theorem add_eq' {A : Type} (g : AbGrp A) (x y : A) : g.add x y = (letI := g.toACG; x + y) := rfl
theorem neg_eq' {A : Type} (g : AbGrp A) (x : A) : g.neg x = (letI := g.toACG; -x) := rfl
theorem zero_eq' {A : Type} (g : AbGrp A) : g.zero = (letI := g.toACG; (0 : A)) := rfl
theorem sub_eq' {A : Type} (g : AbGrp A) (x y : A) : sub g x y = (letI := g.toACG; x - y) := rfl

theorem part1a {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    IsCech2Cocycle gC cov D.c := by
  intro i j k l h4
  obtain ⟨h1, h2, h3, h4'⟩ := cov.ov4_faces i j k l h4
  apply S.constA0_inj
  rw [S.constA0_add, S.constA0_add, D.const_c _ _ _ h1, D.const_c _ _ _ h2,
    D.const_c _ _ _ h3, D.const_c _ _ _ h4']
  letI := gA0.toACG
  simp only [sub_eq', add_eq', neg_eq', zero_eq']
  abel

theorem part1b {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D1 D2 : CechDeRhamDatum S cov K) :
    Cohomologous2 gC cov D1.c D2.c := by
  have hh : ∀ i, ∃ h : A0, S.d0 h = sub gA1 (D1.alpha i) (D2.alpha i) := fun i =>
    S.poincare1 _ (by
      rw [hom_sub' gA1 gA2 S.d1 S.d1_add, D1.d_alpha, D2.d_alpha, sub_self'])
  choose h hh using hh
  have hb : ∀ i j, ∃ b : C, sub gA0 (sub gA0 (D1.f i j) (D2.f i j)) (sub gA0 (h j) (h i))
      = S.constA0 b := fun i j => (S.ker_d0 _).1 (by
    rw [hom_sub' gA0 gA1 S.d0 S.d0_add, hom_sub' gA0 gA1 S.d0 S.d0_add,
      hom_sub' gA0 gA1 S.d0 S.d0_add, D1.d_f, D2.d_f, hh, hh]
    letI := gA1.toACG
    simp only [sub_eq', add_eq', neg_eq', zero_eq']
    abel)
  choose b hb using hb
  refine ⟨b, fun i j k hijk => S.constA0_inj _ _ ?_⟩
  rw [hom_sub' gC gA0 S.constA0 S.constA0_add, hom_sub' gC gA0 S.constA0 S.constA0_add,
    S.constA0_add, ← hb i j, ← hb j k, ← hb i k, D1.const_c _ _ _ hijk, D2.const_c _ _ _ hijk]
  letI := gA0.toACG
  simp only [sub_eq', add_eq', neg_eq', zero_eq']
  abel

theorem part1c {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    ∀ i j k : I, cov.ov3 i j k →
        sub gFS (gFS.add (S.expFunc (D.f i j)) (S.expFunc (D.f j k))) (S.expFunc (D.f i k)) =
          S.constStar (S.seq.exp (D.c i j k)) := by
  intro i j k h
  rw [← S.expFunc_const, D.const_c _ _ _ h, hom_sub' gA0 gFS S.expFunc S.expFunc_add,
    S.expFunc_add]

theorem part2 (Z1 C CStar : Type) (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (seq : ExpExactSeq Z1 C CStar gZ gC gCS)
    (I : Type) (cov : CechCover I) (c : I → I → I → C) (hc : IsCech2Cocycle gC cov c) :
    ((∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k))) ↔
        IsCech2Coboundary gCS cov (fun i j k => seq.exp (c i j k))) := by
  constructor
  · rintro ⟨n, -, b, hb⟩
    refine ⟨fun i j => seq.exp (b i j), fun i j k h => ?_⟩
    have e : c i j k = gC.add (sub gC (gC.add (b i j) (b j k)) (b i k)) (seq.incl (n i j k)) := by
      have := hb i j k h
      simp only at this
      rw [← this]
      letI := gC.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel
    simp only
    rw [e, seq.exp_add, (seq.ker_exact _).2 ⟨_, rfl⟩, hom_sub' gC gCS seq.exp seq.exp_add,
      seq.exp_add]
    letI := gCS.toACG
    simp only [sub_eq', add_eq', neg_eq', zero_eq']
    abel
  · rintro ⟨β, hβ⟩
    choose b hb using fun i j => seq.exp_surj (β i j)
    have hn : ∀ i j k, ∃ m : Z1, cov.ov3 i j k →
        sub gC (c i j k) (sub gC (gC.add (b i j) (b j k)) (b i k)) = seq.incl m := by
      intro i j k
      by_cases h : cov.ov3 i j k
      · obtain ⟨m, hm⟩ := (seq.ker_exact
            (sub gC (c i j k) (sub gC (gC.add (b i j) (b j k)) (b i k)))).1 (by
          rw [hom_sub' gC gCS seq.exp seq.exp_add, hom_sub' gC gCS seq.exp seq.exp_add,
            seq.exp_add, hb i j, hb j k, hb i k]
          have := hβ i j k h
          simp only at this
          rw [this, sub_self'])
        exact ⟨m, fun _ => hm⟩
      · exact ⟨gZ.zero, fun h' => absurd h' h⟩
    choose n hn using hn
    refine ⟨n, ?_, b, fun i j k h => ?_⟩
    · intro i j k l h4
      obtain ⟨h1, h2, h3, h4'⟩ := cov.ov4_faces i j k l h4
      apply seq.incl_inj
      rw [seq.incl_add, seq.incl_add, ← hn _ _ _ h1, ← hn _ _ _ h2, ← hn _ _ _ h3,
        ← hn _ _ _ h4']
      have hc' := hc i j k l h4
      letI := gC.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq'] at hc' ⊢
      have e : c j k l = c i k l + c i j k - c i j l := eq_sub_of_add_eq hc'
      rw [e]
      abel
    · simp only
      rw [← hn _ _ _ h]
      letI := gC.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel

theorem dlog_const {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    (u : CStar) : S.dlog (S.constStar u) = gA1.zero :=
  (S.ker_dlog _).2 ⟨u, rfl⟩

theorem part3a {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    Nonempty (LineBundleWithConnection S cov K) ↔
        IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k)) := by
  constructor
  · rintro ⟨L⟩
    have hh : ∀ i, ∃ h : A0, S.d0 h = sub gA1 (L.alpha i) (D.alpha i) := fun i =>
      S.poincare1 _ (by
        rw [hom_sub' gA1 gA2 S.d1 S.d1_add, L.curv_eq, D.d_alpha, sub_self'])
    choose h hh using hh
    have hu : ∀ i j, ∃ u : CStar,
        sub gFS (L.g i j) (S.expFunc (gA0.add (D.f i j) (sub gA0 (h j) (h i)))) = S.constStar u :=
      fun i j => (S.ker_dlog _).1 (by
        rw [hom_sub' gFS gA1 S.dlog S.dlog_add, S.dlog_expFunc, S.d0_add,
          hom_sub' gA0 gA1 S.d0 S.d0_add, hh, hh, D.d_f, L.conn_compat]
        letI := gA1.toACG
        simp only [sub_eq', add_eq', neg_eq', zero_eq']
        abel)
    choose u hu using hu
    refine ⟨fun i j => S.seq.exp (gC.neg ?_), fun i j k h => ?_⟩
    · exact S.seq.exp_surj (u i j) |>.choose
    · simp only
      have hx : ∀ i j, S.seq.exp (S.seq.exp_surj (u i j)).choose = u i j :=
        fun i j => (S.seq.exp_surj (u i j)).choose_spec
      apply S.constStar_inj
      have key := L.cocycle i j k h
      have hc := part1c S cov K D i j k h
      have neg_hom : ∀ x : C, S.seq.exp (gC.neg x) = gCS.neg (S.seq.exp x) := by
        intro x
        have := hom_sub' gC gCS S.seq.exp S.seq.exp_add gC.zero x
        unfold sub at this
        rw [gC.zero_add, S.seq.exp_zero, gCS.zero_add] at this
        exact this
      rw [hom_sub' gCS gFS S.constStar S.constStar_add, S.constStar_add, neg_hom, neg_hom,
        neg_hom, hx, hx, hx, ← hc]
      have cneg : ∀ v : CStar, S.constStar (gCS.neg v) = gFS.neg (S.constStar v) := by
        intro v
        have := hom_sub' gCS gFS S.constStar S.constStar_add gCS.zero v
        unfold sub at this
        rw [gCS.zero_add, hom_zero' gCS gFS S.constStar S.constStar_add, gFS.zero_add] at this
        exact this
      rw [cneg, cneg, cneg, ← hu, ← hu, ← hu, S.expFunc_add, S.expFunc_add, S.expFunc_add,
        hom_sub' gA0 gFS S.expFunc S.expFunc_add, hom_sub' gA0 gFS S.expFunc S.expFunc_add,
        hom_sub' gA0 gFS S.expFunc S.expFunc_add, ← key]
      letI := gFS.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel
  · rintro ⟨β, hβ⟩
    refine ⟨{ g := fun i j => sub gFS (S.expFunc (D.f i j)) (S.constStar (β i j))
              alpha := D.alpha
              cocycle := ?_
              conn_compat := ?_
              curv_eq := D.d_alpha }⟩
    · intro i j k h
      have hc := part1c S cov K D i j k h
      have hb := hβ i j k h
      simp only at hb
      rw [hb, hom_sub' gCS gFS S.constStar S.constStar_add, S.constStar_add] at hc
      letI := gFS.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq'] at hc ⊢
      have e : S.expFunc (D.f i k) = S.expFunc (D.f i j) + S.expFunc (D.f j k)
          - (S.constStar (β i j) + S.constStar (β j k) - S.constStar (β i k)) := by
        rw [← hc]; abel
      rw [e]; abel
    · intro i j
      rw [hom_sub' gFS gA1 S.dlog S.dlog_add, S.dlog_expFunc, dlog_const, D.d_f]
      letI := gA1.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel

theorem part4 {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (L1 L2 : LineBundleWithConnection S cov K) :
      ∃ (h : I → A0) (z : I → I → CStar),
        IsCech1Cocycle gCS cov z ∧
        (∀ i : I, L2.alpha i = gA1.add (L1.alpha i) (S.d0 (h i))) ∧
        (∀ i j : I, L2.g i j =
          gFS.add (L1.g i j) (gFS.add (S.expFunc (sub gA0 (h j) (h i))) (S.constStar (z i j)))) := by
  have hh : ∀ i, ∃ h : A0, S.d0 h = sub gA1 (L2.alpha i) (L1.alpha i) := fun i =>
    S.poincare1 _ (by
      rw [hom_sub' gA1 gA2 S.d1 S.d1_add, L1.curv_eq, L2.curv_eq, sub_self'])
  choose h hh using hh
  have hz : ∀ i j, ∃ u : CStar,
      sub gFS (sub gFS (L2.g i j) (L1.g i j)) (S.expFunc (sub gA0 (h j) (h i))) = S.constStar u :=
    fun i j => (S.ker_dlog _).1 (by
      rw [hom_sub' gFS gA1 S.dlog S.dlog_add, hom_sub' gFS gA1 S.dlog S.dlog_add,
        S.dlog_expFunc, hom_sub' gA0 gA1 S.d0 S.d0_add, hh, hh, L1.conn_compat, L2.conn_compat]
      letI := gA1.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel)
  choose z hz using hz
  refine ⟨h, z, ?_, ?_, ?_⟩
  · intro i j k hijk
    apply S.constStar_inj
    rw [S.constStar_add, ← hz, ← hz, ← hz]
    have k1 := L1.cocycle i j k hijk
    have k2 := L2.cocycle i j k hijk
    have e0 : S.expFunc (sub gA0 (h k) (h i)) =
        gFS.add (S.expFunc (sub gA0 (h j) (h i))) (S.expFunc (sub gA0 (h k) (h j))) := by
      rw [← S.expFunc_add]
      congr 1
      letI := gA0.toACG
      simp only [sub_eq', add_eq', neg_eq', zero_eq']
      abel
    rw [e0, ← k1, ← k2]
    letI := gFS.toACG
    simp only [sub_eq', add_eq', neg_eq', zero_eq']
    abel
  · intro i
    rw [hh]
    letI := gA1.toACG
    simp only [sub_eq', add_eq', neg_eq', zero_eq']
    abel
  · intro i j
    rw [← hz]
    letI := gFS.toACG
    simp only [sub_eq', add_eq', neg_eq', zero_eq']
    abel

theorem part5 :
    ((∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
        IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) ∧
      IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) ∧
      ¬ IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) ∧
      ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
        IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k)))) := by
  refine ⟨⟨fun i j k => if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 1 else 0,
      fun _ _ _ _ h => False.elim h, fun _ _ => 0, ?_⟩, ⟨fun _ _ => false, ?_⟩, ?_, ?_⟩
  · intro i j k _
    simp only [sub, intAbGrp, s2IntegralCocycle, mod2ExpSeq]
    split_ifs <;> omega
  · intro i j k _
    simp only [sub, boolAbGrp, s2IntegralCocycle, mod2ExpSeq]
    split_ifs <;> decide
  · rintro ⟨b, hb⟩
    have h1 := hb 0 1 2 rfl
    have h2 := hb 0 1 3 rfl
    have h3 := hb 0 2 3 rfl
    have h4 := hb 1 2 3 rfl
    simp [sub, boolAbGrp, s2NonIntegralCocycle, mod2ExpSeq] at h1 h2 h3 h4
    revert h1 h2 h3 h4
    cases b 0 1 <;> cases b 0 2 <;> cases b 0 3 <;> cases b 1 2 <;> cases b 1 3 <;>
      cases b 2 3 <;> decide
  · rintro ⟨n, -, b, hb⟩
    have h1 := hb 0 1 2 rfl
    have h2 := hb 0 1 3 rfl
    have h3 := hb 0 2 3 rfl
    have h4 := hb 1 2 3 rfl
    simp [sub, intAbGrp, s2NonIntegralCocycle, mod2ExpSeq] at h1 h2 h3 h4
    omega

end OMA.S_mo_94657

theorem OMA.solution : type_of% @OMA.S_mo_94657.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ cov K D1 D2 =>
      ⟨OMA.S_mo_94657.part1a S cov K D1, OMA.S_mo_94657.part1b S cov K D1 D2,
        OMA.S_mo_94657.part1c S cov K D1⟩,
    OMA.S_mo_94657.part2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ cov K D =>
      ⟨(OMA.S_mo_94657.part3a S cov K D).trans
          (OMA.S_mo_94657.part2 _ _ _ _ _ _ _ _ cov D.c (OMA.S_mo_94657.part1a S cov K D)).symm,
        OMA.S_mo_94657.part3a S cov K D⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ cov K L1 L2 => OMA.S_mo_94657.part4 S cov K L1 L2,
    OMA.S_mo_94657.part5⟩
