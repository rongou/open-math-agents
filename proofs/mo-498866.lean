import OMAStatements.S_mo_498866

namespace OMA.P_mo_498866

open OMA.S_mo_498866

/-! ## Basic Abelian Group Lemmas -/

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_zero] at h
  exact h

private theorem ab_sub_self (G : AbGroup) (x : G.Carrier) :
    G.add x (G.neg x) = G.zero := by
  rw [G.add_comm]
  exact G.add_left_neg x

private theorem ab_neg_neg (G : AbGroup) (x : G.Carrier) :
    G.neg (G.neg x) = x := by
  have h1 := G.add_left_neg (G.neg x)
  have h2 := congrArg (fun t => G.add t x) h1
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h2
  exact h2

private theorem ab_neg_add (G : AbGroup) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h : G.add (G.add x y) (G.add (G.neg x) (G.neg y)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc y (G.neg x), G.add_comm y (G.neg x),
        G.add_assoc (G.neg x), ab_sub_self, G.add_zero, ab_sub_self]
  have h1 := congrArg (G.add (G.neg (G.add x y))) h
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
  exact h1.symm

private theorem ab_sub_eq_zero_iff (G : AbGroup) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => G.add t y) h
    rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
    exact h1
  · rintro rfl
    exact ab_sub_self G x

private theorem ab_sub_add_sub (G : AbGroup) (x y z : G.Carrier) :
    G.add (G.add x (G.neg y)) (G.add y (G.neg z)) = G.add x (G.neg z) := by
  rw [G.add_assoc, ← G.add_assoc (G.neg y) y (G.neg z), G.add_left_neg, G.zero_add]

private theorem ab_neg_sub (G : AbGroup) (x y : G.Carrier) :
    G.neg (G.add x (G.neg y)) = G.add y (G.neg x) := by
  rw [ab_neg_add, ab_neg_neg, G.add_comm]

private theorem ab_add_eq_zero_iff (G : AbGroup) (x y : G.Carrier) :
    G.add x y = G.zero ↔ x = G.neg y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => G.add t (G.neg y)) h
    rw [G.add_assoc, ab_sub_self, G.add_zero, G.zero_add] at h1
    exact h1
  · rintro rfl
    exact G.add_left_neg y

/-! ## Cast Helpers for `dPrev` and Cohomology Quotient -/

private theorem cast_zero {F : Int → AbGroup} {k m : Int} (h : k = m) :
    h ▸ (F k).zero = (F m).zero := by
  subst h; rfl

private theorem cast_add {F : Int → AbGroup} {k m : Int} (h : k = m)
    (x y : (F k).Carrier) :
    h ▸ (F k).add x y = (F m).add (h ▸ x) (h ▸ y) := by
  subst h; rfl

private theorem cast_neg {F : Int → AbGroup} {k m : Int} (h : k = m)
    (x : (F k).Carrier) :
    h ▸ (F k).neg x = (F m).neg (h ▸ x) := by
  subst h; rfl

private theorem cast_hom {F G : Int → AbGroup} (φ : ∀ n, AbHom (F n) (G n))
    {k m : Int} (h : k = m) (x : (F k).Carrier) :
    (φ m).toFun (h ▸ x) = h ▸ (φ k).toFun x := by
  subst h; rfl

private theorem cast_d_sq (A : CochainComplex) {k m : Int} (h : k + 1 = m)
    (x : (A.obj k).Carrier) :
    (A.d m).toFun (h ▸ (A.d k).toFun x) = (A.obj (m + 1)).zero := by
  subst h
  exact A.d_sq k x

private theorem dPrev_zero (A : CochainComplex) (n : Int) :
    (Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun (A.obj (n - 1)).zero = (A.obj n).zero := by
  rw [(A.d (n - 1)).map_zero]
  exact cast_zero (F := A.obj) (Int.sub_add_cancel n 1)

private theorem dPrev_add (A : CochainComplex) (n : Int) (w1 w2 : (A.obj (n - 1)).Carrier) :
    (Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun ((A.obj (n - 1)).add w1 w2) =
      (A.obj n).add ((Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w1)
                    ((Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w2) := by
  rw [(A.d (n - 1)).map_add]
  exact cast_add (F := A.obj) (Int.sub_add_cancel n 1) _ _

private theorem dPrev_neg (A : CochainComplex) (n : Int) (w : (A.obj (n - 1)).Carrier) :
    (Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun ((A.obj (n - 1)).neg w) =
      (A.obj n).neg ((Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w) := by
  rw [(A.d (n - 1)).map_neg]
  exact cast_neg (F := A.obj) (Int.sub_add_cancel n 1) _

private theorem dPrev_comm {A B : CochainComplex} (φ : CochainMap A B) (n : Int)
    (w : (A.obj (n - 1)).Carrier) :
    (φ.f n).toFun ((Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w) =
      (Int.sub_add_cancel n 1) ▸ (B.d (n - 1)).toFun ((φ.f (n - 1)).toFun w) := by
  rw [cast_hom φ.f (Int.sub_add_cancel n 1), φ.comm (n - 1) w]

private theorem d_dPrev (A : CochainComplex) (n : Int) (w : (A.obj (n - 1)).Carrier) :
    (A.d n).toFun ((Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w) = (A.obj (n + 1)).zero :=
  cast_d_sq A (Int.sub_add_cancel n 1) w

private theorem cohomRel_refl {A : CochainComplex} {n : Int} (x : Cocycle A n) :
    CohomRel A n x x :=
  ⟨(A.obj (n - 1)).zero, by rw [dPrev_zero, ab_sub_self]⟩

private theorem cohomRel_symm {A : CochainComplex} {n : Int} {x y : Cocycle A n}
    (h : CohomRel A n x y) : CohomRel A n y x := by
  rcases h with ⟨w, hw⟩
  refine ⟨(A.obj (n - 1)).neg w, ?_⟩
  rw [dPrev_neg, hw, ab_neg_sub]

private theorem cohomRel_trans {A : CochainComplex} {n : Int} {x y z : Cocycle A n}
    (hxy : CohomRel A n x y) (hyz : CohomRel A n y z) : CohomRel A n x z := by
  rcases hxy with ⟨w1, hw1⟩
  rcases hyz with ⟨w2, hw2⟩
  refine ⟨(A.obj (n - 1)).add w1 w2, ?_⟩
  rw [dPrev_add, hw1, hw2, ab_sub_add_sub]

/-- Constructive equivalence-class characterization for `Cohom A n = Quot (CohomRel A n)`. -/
private theorem cohomRel_of_mk_eq {A : CochainComplex} {n : Int} {x y : Cocycle A n}
    (h : Quot.mk (CohomRel A n) x = Quot.mk (CohomRel A n) y) :
    CohomRel A n x y := by
  let P : Cohom A n → Prop :=
    Quot.lift (fun z => CohomRel A n x z) (fun a b hab =>
      propext ⟨fun hxa => cohomRel_trans hxa hab,
               fun hxb => cohomRel_trans hxb (cohomRel_symm hab)⟩)
  have hx : P (Quot.mk (CohomRel A n) x) := cohomRel_refl x
  rw [h] at hx
  exact hx

/-- Induced map on cohomology `H^n(φ) : H^n(A) → H^n(B)`. -/
private def cohomMap {A B : CochainComplex} (φ : CochainMap A B) (n : Int) :
    Cohom A n → Cohom B n :=
  Quot.lift (fun x => Quot.mk (CohomRel B n) (cocycleMap φ n x)) (fun x y hxy => by
    apply Quot.sound
    rcases hxy with ⟨w, hw⟩
    refine ⟨(φ.f (n - 1)).toFun w, ?_⟩
    rw [← dPrev_comm φ n w, hw, (φ.f n).map_add, (φ.f n).map_neg]; rfl)

/-! ## Total Complex Cast & Differential Unpacking -/

private theorem cast_prod_fst {F G : Int → AbGroup} {k m : Int} (h : k = m)
    (p : (prodAbGroup (F (k + 1)) (G k)).Carrier) :
    ((show prodAbGroup (F (k + 1)) (G k) = prodAbGroup (F (m + 1)) (G m) by subst h; rfl) ▸ p).1 =
      (show k + 1 = m + 1 by subst h; rfl) ▸ p.1 := by
  subst h; rfl

private theorem cast_prod_snd {F G : Int → AbGroup} {k m : Int} (h : k = m)
    (p : (prodAbGroup (F (k + 1)) (G k)).Carrier) :
    ((show prodAbGroup (F (k + 1)) (G k) = prodAbGroup (F (m + 1)) (G m) by subst h; rfl) ▸ p).2 =
      h ▸ p.2 := by
  subst h; rfl

private theorem tot_dPrev_fst {A B C : CochainComplex} (ses : ShortExactComplex A B C)
    (n : Int) (w : ((totComplex ses).obj (n - 1)).Carrier) :
    ((Int.sub_add_cancel n 1) ▸ ((totComplex ses).d (n - 1)).toFun w).1 =
      (A.obj (n + 1)).neg ((A.d n).toFun ((Int.sub_add_cancel n 1) ▸ w.1)) := by
  have hcast : ∀ {k m : Int} (h : k + 1 = m)
      (w : (prodAbGroup (A.obj (k + 1)) (B.obj k)).Carrier),
      (h ▸ ((totComplex ses).d k).toFun w).1 =
        (A.obj (m + 1)).neg ((A.d m).toFun (h ▸ w.1)) := by
    intro k m h w
    subst h
    rfl
  exact hcast (Int.sub_add_cancel n 1) w

private theorem tot_dPrev_snd {A B C : CochainComplex} (ses : ShortExactComplex A B C)
    (n : Int) (w : ((totComplex ses).obj (n - 1)).Carrier) :
    ((Int.sub_add_cancel n 1) ▸ ((totComplex ses).d (n - 1)).toFun w).2 =
      (B.obj n).add ((ses.f.f n).toFun ((Int.sub_add_cancel n 1) ▸ w.1))
                    ((Int.sub_add_cancel n 1) ▸ (B.d (n - 1)).toFun w.2) := by
  have hcast : ∀ {k m : Int} (h : k + 1 = m)
      (w : (prodAbGroup (A.obj (k + 1)) (B.obj k)).Carrier),
      (h ▸ ((totComplex ses).d k).toFun w).2 =
        (B.obj m).add ((ses.f.f m).toFun (h ▸ w.1)) (h ▸ (B.d k).toFun w.2) := by
    intro k m h w
    subst h
    rfl
  exact hcast (Int.sub_add_cancel n 1) w

/-! ## Part 1: Horizontal-First Collapse `H^n(Tot•) ≃ H^n(C•)` -/

private theorem totToC_bijective {A B C : CochainComplex}
    (ses : ShortExactComplex A B C) (n : Int) :
    Function.Bijective (cohomMap (totToC ses) n) := by
  constructor
  · -- Injectivity
    intro t1 t2
    refine Quot.inductionOn t1 (fun x => Quot.inductionOn t2 (fun y hxy => ?_))
    have hrel := cohomRel_of_mk_eq hxy
    rcases hrel with ⟨c', hc'⟩
    dsimp [cocycleMap, totToC] at hc'
    rcases ses.g_surj (n - 1) c' with ⟨b', hb'⟩
    have hgb : (ses.g.f n).toFun
        ((B.obj n).add ((B.obj n).add x.1.2 ((B.obj n).neg y.1.2))
                       ((B.obj n).neg ((Int.sub_add_cancel n 1) ▸ (B.d (n - 1)).toFun b'))) =
        (C.obj n).zero := by
      rw [(ses.g.f n).map_add, (ses.g.f n).map_add, (ses.g.f n).map_neg, (ses.g.f n).map_neg,
          dPrev_comm ses.g n b', hb', hc', ab_sub_self]
    rcases (ses.exact_B n _).mp hgb with ⟨a', ha'⟩
    -- Build w = (cast⁻¹ a', b') ∈ Tot^{n-1}
    let a'prev : (A.obj (n - 1 + 1)).Carrier := (Int.sub_add_cancel n 1).symm ▸ a'
    have ha'cast : (Int.sub_add_cancel n 1) ▸ a'prev = a' := by
      dsimp [a'prev]
      have hcc : ∀ {k m : Int} (h : k = m) (u : (A.obj m).Carrier),
          h ▸ (h.symm ▸ u) = u := by
        intro k m h u; subst h; rfl
      exact hcc (Int.sub_add_cancel n 1) a'
    apply Quot.sound
    refine ⟨(a'prev, b'), ?_⟩
    apply Prod.ext
    · -- First component: -d_A(a') = x.1 - y.1
      rw [tot_dPrev_fst ses n (a'prev, b'), ha'cast]
      have hx2 : (B.obj (n + 1)).add ((ses.f.f (n + 1)).toFun x.1.1) ((B.d n).toFun x.1.2) =
          (B.obj (n + 1)).zero := congrArg Prod.snd x.2
      have hy2 : (B.obj (n + 1)).add ((ses.f.f (n + 1)).toFun y.1.1) ((B.d n).toFun y.1.2) =
          (B.obj (n + 1)).zero := congrArg Prod.snd y.2
      have hfx : (ses.f.f (n + 1)).toFun x.1.1 = (B.obj (n + 1)).neg ((B.d n).toFun x.1.2) :=
        (ab_add_eq_zero_iff _ _ _).mp hx2
      have hfy : (ses.f.f (n + 1)).toFun y.1.1 = (B.obj (n + 1)).neg ((B.d n).toFun y.1.2) :=
        (ab_add_eq_zero_iff _ _ _).mp hy2
      have hfa' : (B.d n).toFun ((ses.f.f n).toFun a') =
          (B.d n).toFun ((B.obj n).add x.1.2 ((B.obj n).neg y.1.2)) := by
        rw [ha', (B.d n).map_add, (B.d n).map_neg, d_dPrev B n b', ab_neg_zero, (B.obj (n + 1)).add_zero]
      have hfeq : (ses.f.f (n + 1)).toFun ((A.obj (n + 1)).neg ((A.d n).toFun a')) =
          (ses.f.f (n + 1)).toFun ((A.obj (n + 1)).add x.1.1 ((A.obj (n + 1)).neg y.1.1)) := by
        rw [(ses.f.f (n + 1)).map_neg, ← ses.f.comm n a', hfa',
            (B.d n).map_add, (B.d n).map_neg, ab_neg_add,
            (ses.f.f (n + 1)).map_add, (ses.f.f (n + 1)).map_neg, hfx, hfy]
      exact ses.f_inj (n + 1) hfeq
    · -- Second component: f(a') + dPrev B n b' = x.2 - y.2
      rw [tot_dPrev_snd ses n (a'prev, b'), ha'cast, ha',
          (B.obj n).add_assoc, (B.obj n).add_left_neg, (B.obj n).add_zero]
      rfl
  · -- Surjectivity
    intro c
    refine Quot.inductionOn c ?_
    intro cz
    rcases ses.g_surj n cz.1 with ⟨b, hb⟩
    have hgdb : (ses.g.f (n + 1)).toFun ((B.d n).toFun b) = (C.obj (n + 1)).zero := by
      rw [← ses.g.comm n b, hb, cz.2]
    rcases (ses.exact_B (n + 1) _).mp hgdb with ⟨a, ha⟩
    have hda : (A.d (n + 1)).toFun a = (A.obj (n + 1 + 1)).zero := by
      apply ses.f_inj (n + 1 + 1)
      rw [← ses.f.comm (n + 1) a, ha, B.d_sq n b, (ses.f.f (n + 1 + 1)).map_zero]
    let z : Cocycle (totComplex ses) n :=
      ⟨((A.obj (n + 1)).neg a, b), by
        apply Prod.ext
        · dsimp [totComplex, prodAbGroup]
          rw [(A.d (n + 1)).map_neg, hda, ab_neg_zero, ab_neg_zero]
        · dsimp [totComplex, prodAbGroup]
          rw [(ses.f.f (n + 1)).map_neg, ha, (B.obj (n + 1)).add_left_neg]⟩
    refine ⟨Quot.mk _ z, ?_⟩
    dsimp [cohomMap, cocycleMap, totToC]
    have hcz : (⟨(ses.g.f n).toFun b, by rw [hb, cz.2]⟩ : Cocycle C n) = cz :=
      Subtype.ext hb
    rw [hcz]

/-! ## Part 2: Vertical-First Filtration & Mayer–Vietoris Long Exact Sequence -/

/-- Canonical inclusion cochain map `B• → Tot•`, `b ↦ (0, b)`. -/
private def bToTot {A B C : CochainComplex} (ses : ShortExactComplex A B C) :
    CochainMap B (totComplex ses) where
  f n :=
    { toFun := fun b => ((A.obj (n + 1)).zero, b)
      map_zero := rfl
      map_add := fun x y => by
        apply Prod.ext
        · dsimp [totComplex, prodAbGroup]; exact ((A.obj (n + 1)).zero_add _).symm
        · rfl
      map_neg := fun x => by
        apply Prod.ext
        · dsimp [totComplex, prodAbGroup]; exact (ab_neg_zero (A.obj (n + 1))).symm
        · rfl }
  comm n b := by
    apply Prod.ext
    · dsimp [totComplex, prodAbGroup]
      rw [(A.d (n + 1)).map_zero, ab_neg_zero]
    · dsimp [totComplex, prodAbGroup]
      rw [(ses.f.f (n + 1)).map_zero, (B.obj (n + 1)).zero_add]

/-- Projection from `H^n(Tot•)` to `H^{n+1}(A•)`, sending `[(a, b)] ↦ [a]`. -/
private def totToAShift {A B C : CochainComplex} (ses : ShortExactComplex A B C) (n : Int) :
    Cohom (totComplex ses) n → Cohom A (n + 1) :=
  Quot.lift
    (fun t => Quot.mk (CohomRel A (n + 1)) ⟨t.1.1, by
      have h1 : (A.obj (n + 1 + 1)).neg ((A.d (n + 1)).toFun t.1.1) =
          (A.obj (n + 1 + 1)).zero := congrArg Prod.fst t.2
      have h2 := congrArg (A.obj (n + 1 + 1)).neg h1
      rw [ab_neg_neg, ab_neg_zero] at h2
      exact h2⟩)
    (fun t1 t2 hrel => by
      apply Quot.sound
      rcases hrel with ⟨w, hw⟩
      have hfst := congrArg Prod.fst hw
      rw [tot_dPrev_fst ses n w] at hfst
      -- w1 := (Int.sub_add_cancel n 1) ▸ w.1 : A.obj n = A.obj (n + 1 - 1)
      let wA : (A.obj (n + 1 - 1)).Carrier :=
        (show n = n + 1 - 1 by omega) ▸ (A.obj n).neg ((Int.sub_add_cancel n 1) ▸ w.1)
      refine ⟨wA, ?_⟩
      have hcastA : ∀ {k m : Int} (h1 : k = m) (h2 : m + 1 = k + 1) (u : (A.obj k).Carrier),
          h2 ▸ (A.d m).toFun (h1 ▸ u) = (A.d k).toFun u := by
        intro k m h1 h2 u
        subst h1
        rfl
      have hstep := hcastA (show n = n + 1 - 1 by omega) (Int.sub_add_cancel (n + 1) 1)
        ((A.obj n).neg ((Int.sub_add_cancel n 1) ▸ w.1))
      dsimp [wA]
      rw [hstep, (A.d n).map_neg]
      exact hfst)

private theorem part2_exact_seq {A B C : CochainComplex}
    (ses : ShortExactComplex A B C) :
    ∃ (Hf : ∀ n, Cohom A n → Cohom B n)
      (Hg : ∀ n, Cohom B n → Cohom C n)
      (j : ∀ n, Cohom B n → Cohom (totComplex ses) n)
      (q : ∀ n, Cohom (totComplex ses) n → Cohom A (n + 1))
      (p : ∀ n, Cohom (totComplex ses) n → Cohom C n),
      (∀ n, Function.Bijective (p n)) ∧
      (∀ n (x : Cocycle A n), Hf n (Quot.mk _ x) = Quot.mk _ (cocycleMap ses.f n x)) ∧
      (∀ n (y : Cocycle B n), Hg n (Quot.mk _ y) = Quot.mk _ (cocycleMap ses.g n y)) ∧
      (∀ n b, p n (j n b) = Hg n b) ∧
      (∀ n b, j n b = cohomZero (totComplex ses) n ↔ ∃ a, Hf n a = b) ∧
      (∀ n t, q n t = cohomZero A (n + 1) ↔ ∃ b, j n b = t) ∧
      (∀ n a, Hf (n + 1) a = cohomZero B (n + 1) ↔ ∃ t, q n t = a) := by
  refine ⟨fun n => cohomMap ses.f n,
          fun n => cohomMap ses.g n,
          fun n => cohomMap (bToTot ses) n,
          fun n => totToAShift ses n,
          fun n => cohomMap (totToC ses) n,
          fun n => totToC_bijective ses n,
          fun _ _ => rfl,
          fun _ _ => rfl,
          ?_, ?_, ?_, ?_⟩
  · -- p n (j n b) = Hg n b
    intro n b
    refine Quot.inductionOn b ?_
    intro bz
    rfl
  · -- Exactness at H^n(B): j n b = 0 ↔ ∃ a, Hf n a = b
    intro n b
    refine Quot.inductionOn b ?_
    intro bz
    constructor
    · intro hj
      have hrel := cohomRel_of_mk_eq hj
      rcases hrel with ⟨w, hw⟩
      have hfst := congrArg Prod.fst hw
      have hsnd := congrArg Prod.snd hw
      rw [tot_dPrev_fst ses n w] at hfst
      rw [tot_dPrev_snd ses n w] at hsnd
      dsimp [cocycleMap, bToTot, totComplex, prodAbGroup] at hfst hsnd
      rw [ab_neg_zero, (A.obj (n + 1)).zero_add] at hfst
      rw [ab_neg_zero, (B.obj n).add_zero] at hsnd
      let a0 : (A.obj n).Carrier := (Int.sub_add_cancel n 1) ▸ w.1
      have hda0 : (A.d n).toFun a0 = (A.obj (n + 1)).zero := by
        have h := congrArg (A.obj (n + 1)).neg hfst
        rw [ab_neg_neg, ab_neg_zero] at h
        exact h
      refine ⟨Quot.mk _ ⟨a0, hda0⟩, ?_⟩
      apply Quot.sound
      refine ⟨(B.obj (n - 1)).neg w.2, ?_⟩
      dsimp [cocycleMap]
      rw [dPrev_neg]
      have h1 := congrArg (fun t => (B.obj n).add t ((B.obj n).neg bz.1)) hsnd
      rw [(B.obj n).add_assoc, (B.obj n).add_comm ((Int.sub_add_cancel n 1) ▸ (B.d (n - 1)).toFun w.2),
          ← (B.obj n).add_assoc, ab_sub_self] at h1
      exact ((ab_add_eq_zero_iff _ _ _).mp h1).symm
    · rintro ⟨a, ha⟩
      refine Quot.inductionOn a (fun az haz => ?_) ha
      have hrel := cohomRel_of_mk_eq haz
      rcases hrel with ⟨b', hb'⟩
      dsimp [cocycleMap] at hb'
      apply Quot.sound
      let aprev : (A.obj (n - 1 + 1)).Carrier := (Int.sub_add_cancel n 1).symm ▸ az.1
      have haprev : (Int.sub_add_cancel n 1) ▸ aprev = az.1 := by
        dsimp [aprev]
        have hcc : ∀ {k m : Int} (h : k = m) (u : (A.obj m).Carrier),
            h ▸ (h.symm ▸ u) = u := by
          intro k m h u; subst h; rfl
        exact hcc (Int.sub_add_cancel n 1) az.1
      let w0 : ((totComplex ses).obj (n - 1)).Carrier := (aprev, (B.obj (n - 1)).neg b')
      refine ⟨w0, ?_⟩
      apply Prod.ext
      · rw [tot_dPrev_fst ses n w0]
        dsimp [w0]
        rw [haprev, az.2, ab_neg_zero]
        dsimp [cocycleMap, bToTot, totComplex, prodAbGroup]
        rw [ab_neg_zero, (A.obj (n + 1)).zero_add]
      · rw [tot_dPrev_snd ses n w0]
        dsimp [w0]
        rw [haprev, dPrev_neg, hb']
        dsimp [cocycleMap, bToTot, totComplex, prodAbGroup]
        rw [ab_neg_sub, (B.obj n).add_comm ((ses.f.f n).toFun az.1),
            (B.obj n).add_assoc, (B.obj n).add_left_neg, (B.obj n).add_zero,
            ab_neg_zero, (B.obj n).add_zero]
  · -- Exactness at H^n(Tot): q n t = 0 ↔ ∃ b, j n b = t
    intro n t
    refine Quot.inductionOn t ?_
    intro tz
    constructor
    · intro hq
      have hrel := cohomRel_of_mk_eq hq
      rcases hrel with ⟨wA, hwA⟩
      dsimp [totToAShift] at hwA
      rw [ab_neg_zero, (A.obj (n + 1)).add_zero] at hwA
      let a' : (A.obj n).Carrier := (show n + 1 - 1 = n by omega) ▸ wA
      have hda' : (A.d n).toFun a' = tz.1.1 := by
        have hcastA : ∀ {k m : Int} (h1 : k = m) (h2 : k + 1 = m + 1) (u : (A.obj k).Carrier),
            h2 ▸ (A.d k).toFun u = (A.d m).toFun (h1 ▸ u) := by
          intro k m h1 h2 u; subst h1; rfl
        have hstep := hcastA (show n + 1 - 1 = n by omega) (Int.sub_add_cancel (n + 1) 1) wA
        rw [← hstep]
        exact hwA
      let b1 : (B.obj n).Carrier := (B.obj n).add tz.1.2 ((ses.f.f n).toFun a')
      have hdb1 : (B.d n).toFun b1 = (B.obj (n + 1)).zero := by
        dsimp [b1]
        rw [(B.d n).map_add, ses.f.comm n a', hda', (B.obj (n + 1)).add_comm]
        exact congrArg Prod.snd tz.2
      refine ⟨Quot.mk _ ⟨b1, hdb1⟩, ?_⟩
      apply Quot.sound
      let a'prev : (A.obj (n - 1 + 1)).Carrier := (Int.sub_add_cancel n 1).symm ▸ a'
      have ha'prev : (Int.sub_add_cancel n 1) ▸ a'prev = a' := by
        dsimp [a'prev]
        have hcc : ∀ {k m : Int} (h : k = m) (u : (A.obj m).Carrier),
            h ▸ (h.symm ▸ u) = u := by
          intro k m h u; subst h; rfl
        exact hcc (Int.sub_add_cancel n 1) a'
      let w0 : ((totComplex ses).obj (n - 1)).Carrier := (a'prev, (B.obj (n - 1)).zero)
      refine ⟨w0, ?_⟩
      apply Prod.ext
      · rw [tot_dPrev_fst ses n w0]
        dsimp [w0]
        rw [ha'prev, hda']
        dsimp [cocycleMap, bToTot, totComplex, prodAbGroup]
        rw [(A.obj (n + 1)).zero_add]
      · rw [tot_dPrev_snd ses n w0]
        dsimp [w0]
        rw [ha'prev, dPrev_zero, (B.obj n).add_zero]
        dsimp [cocycleMap, bToTot, totComplex, prodAbGroup, b1]
        rw [(B.obj n).add_comm tz.1.2, (B.obj n).add_assoc, ab_sub_self, (B.obj n).add_zero]
    · rintro ⟨b, hb⟩
      refine Quot.inductionOn b (fun bz hbz => ?_) hb
      rw [← hbz]
      rfl
  · -- Exactness at H^{n+1}(A): Hf (n+1) a = 0 ↔ ∃ t, q n t = a
    intro n a
    refine Quot.inductionOn a ?_
    intro az
    constructor
    · intro hf0
      have hrel := cohomRel_of_mk_eq hf0
      rcases hrel with ⟨wB, hwB⟩
      dsimp [cocycleMap] at hwB
      rw [ab_neg_zero, (B.obj (n + 1)).add_zero] at hwB
      let b0 : (B.obj n).Carrier := (show n + 1 - 1 = n by omega) ▸ wB
      have hdb0 : (B.d n).toFun b0 = (ses.f.f (n + 1)).toFun az.1 := by
        have hcastB : ∀ {k m : Int} (h1 : k = m) (h2 : k + 1 = m + 1) (u : (B.obj k).Carrier),
            h2 ▸ (B.d k).toFun u = (B.d m).toFun (h1 ▸ u) := by
          intro k m h1 h2 u; subst h1; rfl
        have hstep := hcastB (show n + 1 - 1 = n by omega) (Int.sub_add_cancel (n + 1) 1) wB
        rw [← hstep]
        exact hwB
      let tz : Cocycle (totComplex ses) n :=
        ⟨(az.1, (B.obj n).neg b0), by
          apply Prod.ext
          · dsimp [totComplex, prodAbGroup]; rw [az.2, ab_neg_zero]
          · dsimp [totComplex, prodAbGroup]
            rw [(B.d n).map_neg, hdb0, ab_sub_self]⟩
      refine ⟨Quot.mk _ tz, ?_⟩
      rfl
    · rintro ⟨t, ht⟩
      refine Quot.inductionOn t (fun tz htz => ?_) ht
      have hrel := cohomRel_of_mk_eq htz
      rcases hrel with ⟨wA, hwA⟩
      dsimp [totToAShift] at hwA
      let bprev : (B.obj (n + 1 - 1)).Carrier :=
        (show n = n + 1 - 1 by omega) ▸ (B.obj n).neg tz.1.2
      apply Quot.sound
      refine ⟨(B.obj (n + 1 - 1)).add bprev ((B.obj (n + 1 - 1)).neg ((ses.f.f (n + 1 - 1)).toFun wA)), ?_⟩
      rw [dPrev_add, dPrev_neg, ← dPrev_comm ses.f (n + 1) wA, hwA,
          (ses.f.f (n + 1)).map_add, (ses.f.f (n + 1)).map_neg]
      have hdbprev : (Int.sub_add_cancel (n + 1) 1) ▸ (B.d (n + 1 - 1)).toFun bprev =
          (ses.f.f (n + 1)).toFun tz.1.1 := by
        have hcastB : ∀ {k m : Int} (h1 : k = m) (h2 : m + 1 = k + 1) (u : (B.obj k).Carrier),
            h2 ▸ (B.d m).toFun (h1 ▸ u) = (B.d k).toFun u := by
          intro k m h1 h2 u; subst h1; rfl
        dsimp [bprev]
        rw [hcastB (show n = n + 1 - 1 by omega) (Int.sub_add_cancel (n + 1) 1), (B.d n).map_neg]
        have ht2 : (B.obj (n + 1)).add ((ses.f.f (n + 1)).toFun tz.1.1) ((B.d n).toFun tz.1.2) =
            (B.obj (n + 1)).zero := congrArg Prod.snd tz.2
        exact ((ab_add_eq_zero_iff _ _ _).mp ht2).symm
      rw [hdbprev]
      dsimp [cocycleMap]
      rw [ab_neg_sub, (B.obj (n + 1)).add_comm ((ses.f.f (n + 1)).toFun az.1),
          ← (B.obj (n + 1)).add_assoc, ab_sub_self, (B.obj (n + 1)).zero_add,
          ab_neg_zero, (B.obj (n + 1)).add_zero]

/-! ## Part 3: Torsion Functor Absorption & Intersection Identities -/

private theorem smul_zero_mod {R : CommRingStruct} (E : RModule R) (r : R.Carrier) :
    E.smul r E.zero = E.zero := by
  have h := E.smul_add r E.zero E.zero
  rw [E.zero_add] at h
  have h' := congrArg (fun t => E.add (E.neg (E.smul r E.zero)) t) h
  rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
  exact h'.symm

private theorem inGamma_sum_helper {R : CommRingStruct} (I₁ I₂ : Ideal R) (E : RModule R) :
    ∀ (s k₁ k₂ : Nat) (x : E.Carrier),
      k₁ + k₂ = s →
      (∀ (f : Fin k₁ → R.Carrier), (∀ j, I₁.mem (f j)) → E.smul (ringFinProd R k₁ f) x = E.zero) →
      (∀ (g : Fin k₂ → R.Carrier), (∀ j, I₂.mem (g j)) → E.smul (ringFinProd R k₂ g) x = E.zero) →
      ∀ (h : Fin s → R.Carrier), (∀ j, (idealSum I₁ I₂).mem (h j)) →
        E.smul (ringFinProd R s h) x = E.zero := by
  intro s
  induction s with
  | zero =>
    intro k₁ k₂ x hsum hk1 _ h _
    have hk1z : k₁ = 0 := by omega
    subst hk1z
    exact hk1 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ s ih =>
    intro k₁ k₂ x hsum hk1 hk2 h hh
    cases k₁ with
    | zero =>
      have hx0 : x = E.zero := by
        have h0 := hk1 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
        dsimp [ringFinProd] at h0
        rw [E.one_smul] at h0
        exact h0
      rw [hx0, smul_zero_mod]
    | succ k₁' =>
      cases k₂ with
      | zero =>
        have hx0 : x = E.zero := by
          have h0 := hk2 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          dsimp [ringFinProd] at h0
          rw [E.one_smul] at h0
          exact h0
        rw [hx0, smul_zero_mod]
      | succ k₂' =>
        rcases hh 0 with ⟨a, b, ha, hb, hab⟩
        dsimp [ringFinProd]
        rw [hab, R.mul_comm (R.add a b), R.left_distrib, R.mul_comm _ a, R.mul_comm _ b, E.add_smul]
        let tail : Fin s → R.Carrier := fun i => h i.succ
        have htail : ∀ j, (idealSum I₁ I₂).mem (tail j) := fun j => hh j.succ
        have term1 : E.smul (R.mul (ringFinProd R s tail) a) x = E.zero := by
          rw [E.mul_smul]
          apply ih k₁' (k₂' + 1) (E.smul a x) (by omega)
          · intro f hf
            rw [← E.mul_smul, R.mul_comm]
            let f' : Fin (k₁' + 1) → R.Carrier := fun i =>
              if h0 : i.1 = 0 then a else f ⟨i.1 - 1, by omega⟩
            have hf' : ∀ j, I₁.mem (f' j) := by
              intro j; dsimp [f']
              split
              · exact ha
              · exact hf _
            have hprod : ringFinProd R (k₁' + 1) f' = R.mul a (ringFinProd R k₁' f) := by
              dsimp [ringFinProd, f']
            rw [← hprod]
            exact hk1 f' hf'
          · intro g hg
            rw [← E.mul_smul, R.mul_comm, E.mul_smul, hk2 g hg, smul_zero_mod]
          · exact htail
        have term2 : E.smul (R.mul (ringFinProd R s tail) b) x = E.zero := by
          rw [E.mul_smul]
          apply ih (k₁' + 1) k₂' (E.smul b x) (by omega)
          · intro f hf
            rw [← E.mul_smul, R.mul_comm, E.mul_smul, hk1 f hf, smul_zero_mod]
          · intro g hg
            rw [← E.mul_smul, R.mul_comm]
            let g' : Fin (k₂' + 1) → R.Carrier := fun i =>
              if h0 : i.1 = 0 then b else g ⟨i.1 - 1, by omega⟩
            have hg' : ∀ j, I₂.mem (g' j) := by
              intro j; dsimp [g']
              split
              · exact hb
              · exact hg _
            have hprod : ringFinProd R (k₂' + 1) g' = R.mul b (ringFinProd R k₂' g) := by
              dsimp [ringFinProd, g']
            rw [← hprod]
            exact hk2 g' hg'
          · exact htail
        rw [R.mul_comm a, R.mul_comm b, term1, term2, E.zero_add]

private theorem part3_torsion (R : CommRingStruct) (I₁ I₂ : Ideal R) (E : RModule R) :
    (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
      InGamma I₁ (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma I₁ E x.1) ∧
    (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
      InGamma (idealSum I₁ I₂) (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma (idealSum I₁ I₂) E x.1) ∧
    (∀ x : E.Carrier, InGamma (idealSum I₁ I₂) E x ↔ InGamma I₁ E x ∧ InGamma I₂ E x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, fun f hf => congrArg Subtype.val (hk f hf)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, fun f hf => Subtype.ext (hk f hf)⟩
  · intro x
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, fun f hf => congrArg Subtype.val (hk f hf)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, fun f hf => Subtype.ext (hk f hf)⟩
  · intro x
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨k, fun f hf => hk f (fun j => ⟨f j, R.zero, hf j, I₂.zero_mem, (R.add_zero _).symm⟩)⟩,
              ⟨k, fun f hf => hk f (fun j => ⟨R.zero, f j, I₁.zero_mem, hf j, (R.zero_add _).symm⟩)⟩⟩
    · rintro ⟨⟨k₁, hk1⟩, ⟨k₂, hk2⟩⟩
      exact ⟨k₁ + k₂, inGamma_sum_helper I₁ I₂ E (k₁ + k₂) k₁ k₂ x rfl hk1 hk2⟩

/-! ## Part 4: Non-Degenerate Counterexample Witness (`witA`, `witB`, `witC`) -/

private def witF : CochainMap witA witB where
  f n :=
    if h : n = 1 then
      { toFun := fun x =>
          have hA : witA.obj n = intAbGroup := if_pos h
          have hB : witB.obj n = intAbGroup := if_pos (Or.inr h)
          cast (congrArg AbGroup.Carrier hB.symm) (cast (congrArg AbGroup.Carrier hA) x)
        map_zero := by subst h; rfl
        map_add := fun _ _ => by subst h; rfl
        map_neg := fun _ => by subst h; rfl }
    else abZeroHom _ _
  comm n x := by
    by_cases h0 : n = 0
    · subst h0; rfl
    · by_cases h1 : n = 1
      · subst h1; rfl
      · dsimp [witA, witB]
        rw [dif_neg h0, dif_neg h1]
        by_cases h2 : n + 1 = 1
        · have hn : n = 0 := by omega
          exact absurd hn h0
        · rw [dif_neg h2]; rfl

private def witG : CochainMap witB witC where
  f n :=
    if h : n = 0 then
      { toFun := fun x =>
          have hB : witB.obj n = intAbGroup := if_pos (Or.inl h)
          have hC : witC.obj n = intAbGroup := if_pos h
          cast (congrArg AbGroup.Carrier hC.symm) (cast (congrArg AbGroup.Carrier hB) x)
        map_zero := by subst h; rfl
        map_add := fun _ _ => by subst h; rfl
        map_neg := fun _ => by subst h; rfl }
    else abZeroHom _ _
  comm n x := by
    by_cases h0 : n = 0
    · subst h0; rfl
    · dsimp [witB, witC]
      rw [dif_neg h0]
      by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn; rfl
      · rw [dif_neg h1]; rfl

private theorem zeroAbGroup_eq {G : AbGroup} (h : G = zeroAbGroup) (x y : G.Carrier) : x = y := by
  subst h
  cases x; cases y; rfl

private def witSES : ShortExactComplex witA witB witC where
  f := witF
  g := witG
  f_inj n x y hxy := by
    by_cases h1 : n = 1
    · subst h1; exact hxy
    · exact zeroAbGroup_eq (if_neg h1) x y
  g_surj n c := by
    by_cases h0 : n = 0
    · subst h0; exact ⟨c, rfl⟩
    · exact ⟨(witB.obj n).zero, zeroAbGroup_eq (if_neg h0) _ c⟩
  exact_B n b := by
    by_cases h0 : n = 0
    · subst h0
      constructor
      · intro hb
        exact ⟨PUnit.unit, hb.symm⟩
      · rintro ⟨_, rfl⟩; rfl
    · by_cases h1 : n = 1
      · subst h1
        constructor
        · intro _; exact ⟨b, rfl⟩
        · intro _; rfl
      · constructor
        · intro _
          have hne : ¬ (n = 0 ∨ n = 1) := fun hc => hc.elim h0 h1
          exact ⟨(witA.obj n).zero, zeroAbGroup_eq (if_neg hne) _ b⟩
        · intro _
          exact zeroAbGroup_eq (if_neg h0) _ _

private theorem part4_witness :
    ∃ (_ses : ShortExactComplex witA witB witC) (a : Cohom witA 1) (c : Cohom witC 0),
      a ≠ cohomZero witA 1 ∧
      c ≠ cohomZero witC 0 ∧
      (∀ b : Cohom witB 1, b = cohomZero witB 1) := by
  let a1 : Cocycle witA 1 := ⟨(1 : Int), rfl⟩
  let c0 : Cocycle witC 0 := ⟨(1 : Int), rfl⟩
  refine ⟨witSES, Quot.mk _ a1, Quot.mk _ c0, ?_, ?_, ?_⟩
  · intro h
    have hrel := cohomRel_of_mk_eq h
    rcases hrel with ⟨w, hw⟩
    change (0 : Int) = (1 : Int) + -(0 : Int) at hw
    omega
  · intro h
    have hrel := cohomRel_of_mk_eq h
    rcases hrel with ⟨w, hw⟩
    change (0 : Int) = (1 : Int) + -(0 : Int) at hw
    omega
  · intro b
    refine Quot.inductionOn b ?_
    intro bz
    apply Quot.sound
    let v : Int := bz.1
    refine ⟨v, ?_⟩
    change v = v + -(0 : Int)
    omega

/-! ## Part 5: Non-Degenerate Torsion Witness on `ℤ/6ℤ` -/

private theorem ringFinProd_one_int (k : Nat) :
    ringFinProd intRing k (fun _ => (1 : Int)) = (1 : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Int.mul (1 : Int) (ringFinProd intRing k (fun _ => (1 : Int))) = (1 : Int)
    rw [ih]
    rfl

private theorem part5_torsion_witness :
    InGamma (multIdeal 2) zMod6 ⟨3, by omega⟩ ∧
    InGamma (multIdeal 3) zMod6 ⟨2, by omega⟩ ∧
    (∀ x : zMod6.Carrier,
      InGamma (idealSum (multIdeal 2) (multIdeal 3)) zMod6 x ↔ x = zMod6.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, fun f hf => ?_⟩
    rcases hf 0 with ⟨k, hk⟩
    apply Fin.ext
    let v : Int := f 0
    have hk' : v = 2 * k := hk
    change Int.toNat (((v * 1) * 3) % 6) = 0
    rw [hk', Int.mul_one]
    have hmod : (2 * k * 3) % 6 = 0 := by
      have h6 : 2 * k * 3 = 6 * k := by omega
      rw [h6, Int.mul_emod_right]
    rw [hmod]
    rfl
  · refine ⟨1, fun f hf => ?_⟩
    rcases hf 0 with ⟨k, hk⟩
    apply Fin.ext
    let v : Int := f 0
    have hk' : v = 3 * k := hk
    change Int.toNat (((v * 1) * 2) % 6) = 0
    rw [hk', Int.mul_one]
    have hmod : (3 * k * 2) % 6 = 0 := by
      have h6 : 3 * k * 2 = 6 * k := by omega
      rw [h6, Int.mul_emod_right]
    rw [hmod]
    rfl
  · intro x
    constructor
    · rintro ⟨k, hk⟩
      have h1mem : (idealSum (multIdeal 2) (multIdeal 3)).mem (1 : Int) :=
        ⟨(-2 : Int), (3 : Int), ⟨-1, rfl⟩, ⟨1, rfl⟩, rfl⟩
      have hkill := hk (fun _ => (1 : Int)) (fun _ => h1mem)
      rw [ringFinProd_one_int k] at hkill
      change zMod6.smul intRing.one x = zMod6.zero at hkill
      rw [zMod6.one_smul] at hkill
      exact hkill
    · rintro rfl
      exact ⟨0, fun _ _ => zMod6.one_smul zMod6.zero⟩

/-! ## Assembly -/

private theorem main_proof :
    (∀ {A B C : CochainComplex} (ses : ShortExactComplex A B C) (n : Int),
      ∃ (p : Cohom (totComplex ses) n → Cohom C n),
        (∀ x : Cocycle (totComplex ses) n, p (Quot.mk _ x) = Quot.mk _ (cocycleMap (totToC ses) n x)) ∧
        Function.Bijective p) ∧
    (∀ {A B C : CochainComplex} (ses : ShortExactComplex A B C),
      ∃ (Hf : ∀ n, Cohom A n → Cohom B n)
        (Hg : ∀ n, Cohom B n → Cohom C n)
        (j : ∀ n, Cohom B n → Cohom (totComplex ses) n)
        (q : ∀ n, Cohom (totComplex ses) n → Cohom A (n + 1))
        (p : ∀ n, Cohom (totComplex ses) n → Cohom C n),
        (∀ n, Function.Bijective (p n)) ∧
        (∀ n (x : Cocycle A n), Hf n (Quot.mk _ x) = Quot.mk _ (cocycleMap ses.f n x)) ∧
        (∀ n (y : Cocycle B n), Hg n (Quot.mk _ y) = Quot.mk _ (cocycleMap ses.g n y)) ∧
        (∀ n b, p n (j n b) = Hg n b) ∧
        (∀ n b, j n b = cohomZero (totComplex ses) n ↔ ∃ a, Hf n a = b) ∧
        (∀ n t, q n t = cohomZero A (n + 1) ↔ ∃ b, j n b = t) ∧
        (∀ n a, Hf (n + 1) a = cohomZero B (n + 1) ↔ ∃ t, q n t = a)) ∧
    (∀ (R : CommRingStruct) (I₁ I₂ : Ideal R) (E : RModule R),
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma I₁ (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma I₁ E x.1) ∧
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma (idealSum I₁ I₂) (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma (idealSum I₁ I₂) E x.1) ∧
      (∀ x : E.Carrier, InGamma (idealSum I₁ I₂) E x ↔ InGamma I₁ E x ∧ InGamma I₂ E x)) ∧
    (∃ (_ses : ShortExactComplex witA witB witC) (a : Cohom witA 1) (c : Cohom witC 0),
      a ≠ cohomZero witA 1 ∧
      c ≠ cohomZero witC 0 ∧
      (∀ b : Cohom witB 1, b = cohomZero witB 1)) ∧
    (InGamma (multIdeal 2) zMod6 ⟨3, by omega⟩ ∧
      InGamma (multIdeal 3) zMod6 ⟨2, by omega⟩ ∧
      (∀ x : zMod6.Carrier,
        InGamma (idealSum (multIdeal 2) (multIdeal 3)) zMod6 x ↔ x = zMod6.zero)) :=
  ⟨fun ses n => ⟨cohomMap (totToC ses) n, fun _ => rfl, totToC_bijective ses n⟩,
   fun ses => part2_exact_seq ses,
   fun R I₁ I₂ E => part3_torsion R I₁ I₂ E,
   part4_witness,
   part5_torsion_witness⟩

end OMA.P_mo_498866

theorem OMA.solution : type_of% @OMA.S_mo_498866.main :=
  OMA.P_mo_498866.main_proof
