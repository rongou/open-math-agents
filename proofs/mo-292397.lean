import OMAStatements.S_mo_292397

open OMA.S_mo_292397

private lemma ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private lemma ab_eq_of_add_neg_eq_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  calc
    a = G.add a G.zero := (ab_add_zero G a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [ab_neg_add]
    _ = G.add (G.add a (G.neg b)) b := (G.add_assoc a (G.neg b) b).symm
    _ = G.add G.zero b := by rw [h]
    _ = b := G.zero_add b

private lemma abHom_map_neg {G H : AbGroup} (φ : AbHom G H) (a : G.Carrier) :
    φ.toFun (G.neg a) = H.neg (φ.toFun a) := by
  calc
    φ.toFun (G.neg a) = H.add (φ.toFun (G.neg a)) H.zero := (ab_add_zero H _).symm
    _ = H.add (φ.toFun (G.neg a)) (H.add (φ.toFun a) (H.neg (φ.toFun a))) := by rw [H.add_neg]
    _ = H.add (H.add (φ.toFun (G.neg a)) (φ.toFun a)) (H.neg (φ.toFun a)) := (H.add_assoc _ _ _).symm
    _ = H.add (φ.toFun (G.add (G.neg a) a)) (H.neg (φ.toFun a)) := by rw [← φ.map_add]
    _ = H.add (φ.toFun G.zero) (H.neg (φ.toFun a)) := by rw [ab_neg_add]
    _ = H.add H.zero (H.neg (φ.toFun a)) := by rw [φ.map_zero]
    _ = H.neg (φ.toFun a) := H.zero_add _

private lemma cofiber_gives_full_LES
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
    (hcof : A.IsCofiberSeq f g) : HasFullLES B (F.map f) (F.map g) := by
  have ht := F.map_cofiber hcof
  exact ⟨fun n => B.exact_at_Y n ht,
         fun n => ⟨B.bdry n ht, B.exact_at_Z n ht, B.exact_at_X n ht⟩,
         B.pi0_epi ht⟩

private lemma piMap_comp_eq
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {Y Z Q : A.Obj} (g : A.Hom Y Z) (p : A.Hom Y Q) (q : A.Hom Q Z)
    (hqp : A.comp q p = g) (n : Nat) (y : (B.pi n (F.obj Y)).Carrier) :
    (B.piMap n (F.map g)).toFun y =
      (B.piMap n (F.map q)).toFun ((B.piMap n (F.map p)).toFun y) := by
  rw [← hqp, F.map_comp, B.piMap_comp]

private lemma exact_at_Y_from_iso
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z) (p : A.Hom Y Q) (q : A.Hom Q Z)
    (hp : A.IsCofiberSeq f p) (hqp : A.comp q p = g) (n : Nat)
    (hiso : IsAbIso (B.piMap n (F.map q))) :
    IsExactAt (B.piMap n (F.map f)) (B.piMap n (F.map g)) := by
  have htp := F.map_cofiber hp
  rcases hiso with ⟨qInv, hleft, _⟩
  constructor
  · intro x
    rw [piMap_comp_eq A B F g p q hqp n ((B.piMap n (F.map f)).toFun x)]
    rw [(B.exact_at_Y n htp).1 x, (B.piMap n (F.map q)).map_zero]
  · intro y hy
    rw [piMap_comp_eq A B F g p q hqp n y] at hy
    have hpy : (B.piMap n (F.map p)).toFun y = (B.pi n (F.obj Q)).zero := by
      calc
        (B.piMap n (F.map p)).toFun y
            = qInv.toFun ((B.piMap n (F.map q)).toFun ((B.piMap n (F.map p)).toFun y)) :=
              (hleft _).symm
        _ = qInv.toFun (B.pi n (F.obj Z)).zero := by rw [hy]
        _ = (B.pi n (F.obj Q)).zero := qInv.map_zero
    exact (B.exact_at_Y n htp).2 y hpy

private lemma bdry_from_iso
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z) (p : A.Hom Y Q) (q : A.Hom Q Z)
    (hp : A.IsCofiberSeq f p) (hqp : A.comp q p = g) (n : Nat)
    (hiso : IsAbIso (B.piMap (n + 1) (F.map q))) :
    ∃ δ : AbHom (B.pi (n + 1) (F.obj Z)) (B.pi n (F.obj X)),
      IsExactAt (B.piMap (n + 1) (F.map g)) δ ∧
      IsExactAt δ (B.piMap n (F.map f)) := by
  have htp := F.map_cofiber hp
  rcases hiso with ⟨qInv, hleft, hright⟩
  refine ⟨AbHom.comp (B.bdry n htp) qInv, ?_, ?_⟩
  · constructor
    · intro y
      dsimp only [AbHom.comp]
      rw [piMap_comp_eq A B F g p q hqp (n + 1) y, hleft]
      exact (B.exact_at_Z n htp).1 y
    · intro z hz
      dsimp only [AbHom.comp] at hz
      rcases (B.exact_at_Z n htp).2 (qInv.toFun z) hz with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [piMap_comp_eq A B F g p q hqp (n + 1) y, hy, hright]
  · constructor
    · intro z
      dsimp only [AbHom.comp]
      exact (B.exact_at_X n htp).1 (qInv.toFun z)
    · intro x hx
      rcases (B.exact_at_X n htp).2 x hx with ⟨w, hw⟩
      refine ⟨(B.piMap (n + 1) (F.map q)).toFun w, ?_⟩
      dsimp only [AbHom.comp]
      rw [hleft, hw]

private lemma unstable_comparison_LES
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
    (p : A.Hom Y Q) (q : A.Hom Q Z) (k : Nat)
    (hp : A.IsCofiberSeq f p) (hqp : A.comp q p = g) :
    ((∀ n, n < k → IsAbIso (B.piMap n (F.map q))) →
      HasTruncatedLES B (F.map f) (F.map g) k) ∧
    ((∀ n, IsAbIso (B.piMap n (F.map q))) →
      HasFullLES B (F.map f) (F.map g)) := by
  constructor
  · intro hk
    exact ⟨fun n hn => exact_at_Y_from_iso A B F f g p q hp hqp n (hk n hn),
           fun n hn => bdry_from_iso A B F f g p q hp hqp n (hk (n + 1) hn)⟩
  · intro hall
    refine ⟨fun n => exact_at_Y_from_iso A B F f g p q hp hqp n (hall n),
            fun n => bdry_from_iso A B F f g p q hp hqp n (hall (n + 1)), ?_⟩
    intro z
    rcases hall 0 with ⟨qInv, _, hright⟩
    rcases B.pi0_epi (F.map_cofiber hp) (qInv.toFun z) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [piMap_comp_eq A B F g p q hqp 0 y, hy, hright]

private lemma five_lemma_converse
    (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
    {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
    (p : A.Hom Y Q) (q : A.Hom Q Z) (hp : A.IsCofiberSeq f p)
    (hqp : A.comp q p = g)
    (δ : ∀ n : Nat, AbHom (B.pi (n + 1) (F.obj Z)) (B.pi n (F.obj X)))
    (hcompat : ∀ n x, (δ n).toFun ((B.piMap (n + 1) (F.map q)).toFun x) =
                      (B.bdry n (F.map_cofiber hp)).toFun x)
    (hexY : ∀ n, IsExactAt (B.piMap n (F.map f)) (B.piMap n (F.map g)))
    (hexZ : ∀ n, IsExactAt (B.piMap (n + 1) (F.map g)) (δ n))
    (hexX : ∀ n, IsExactAt (δ n) (B.piMap n (F.map f)))
    (n : Nat) : IsBijectiveAbHom (B.piMap (n + 1) (F.map q)) := by
  have htp := F.map_cofiber hp
  let Gq := B.pi (n + 1) (F.obj Q)
  let Gz := B.pi (n + 1) (F.obj Z)
  let Gx := B.pi n (F.obj X)
  let qMap := B.piMap (n + 1) (F.map q)
  let pMap := B.piMap (n + 1) (F.map p)
  let gMap := B.piMap (n + 1) (F.map g)
  constructor
  · intro x₁ x₂ hx
    let d := Gq.add x₁ (Gq.neg x₂)
    have hqd : qMap.toFun d = Gz.zero := by
      dsimp only [d]
      rw [qMap.map_add, abHom_map_neg, hx, Gz.add_neg]
    have hbd : (B.bdry n htp).toFun d = Gx.zero := by
      rw [← hcompat n d, hqd, (δ n).map_zero]
    rcases (B.exact_at_Z n htp).2 d hbd with ⟨y, hy⟩
    have hgy : gMap.toFun y = Gz.zero := by
      dsimp only [gMap]
      rw [piMap_comp_eq A B F g p q hqp (n + 1) y]
      change qMap.toFun (pMap.toFun y) = Gz.zero
      rw [hy, hqd]
    rcases (hexY (n + 1)).2 y hgy with ⟨a, ha⟩
    have hd0 : d = Gq.zero := by
      rw [← hy, ← ha]
      exact (B.exact_at_Y (n + 1) htp).1 a
    exact ab_eq_of_add_neg_eq_zero Gq hd0
  · intro z
    have hfδ : (B.piMap n (F.map f)).toFun ((δ n).toFun z) = (B.pi n (F.obj Y)).zero :=
      (hexX n).1 z
    rcases (B.exact_at_X n htp).2 ((δ n).toFun z) hfδ with ⟨w, hw⟩
    let z' := Gz.add z (Gz.neg (qMap.toFun w))
    have hδz' : (δ n).toFun z' = Gx.zero := by
      dsimp only [z']
      rw [(δ n).map_add, abHom_map_neg, hcompat n w, hw, Gx.add_neg]
    rcases (hexZ n).2 z' hδz' with ⟨y, hy⟩
    refine ⟨Gq.add w (pMap.toFun y), ?_⟩
    rw [qMap.map_add]
    have hqpy : qMap.toFun (pMap.toFun y) = z' := by
      have hcomp := piMap_comp_eq A B F g p q hqp (n + 1) y
      exact hcomp.symm.trans hy
    rw [hqpy]
    dsimp only [z']
    calc
      Gz.add (qMap.toFun w) (Gz.add z (Gz.neg (qMap.toFun w)))
          = Gz.add (qMap.toFun w) (Gz.add (Gz.neg (qMap.toFun w)) z) := by
            rw [Gz.add_comm z (Gz.neg (qMap.toFun w))]
      _ = Gz.add (Gz.add (qMap.toFun w) (Gz.neg (qMap.toFun w))) z := (Gz.add_assoc _ _ _).symm
      _ = Gz.add Gz.zero z := by rw [Gz.add_neg]
      _ = z := Gz.zero_add z

private lemma mapSuspToS2_iso_lt3 :
    ∀ n, n < 3 → IsAbIso (GradedF2Stable.piMap n (homologyLeftDerived.map mapSuspToS2)) := by
  intro n hn
  match n with
  | 0 =>
    refine ⟨AbHom.zero (gradedPi 0 s2Obj) (gradedPi 0 suspOmegaS2Obj), ?_, ?_⟩
    · intro x
      apply Subtype.ext
      dsimp only [AbHom.zero, gradedPi]
      cases hx : x.1 with
      | false => rfl
      | true => exact absurd (x.2 hx) (by decide)
    · intro y
      apply Subtype.ext
      dsimp only [AbHom.zero, gradedPi, GradedF2Stable, gradedPiMap]
      cases hy : y.1 with
      | false => rfl
      | true => exact absurd (y.2 hy) (by decide)
  | 1 =>
    refine ⟨AbHom.zero (gradedPi 1 s2Obj) (gradedPi 1 suspOmegaS2Obj), ?_, ?_⟩
    · intro x
      apply Subtype.ext
      dsimp only [AbHom.zero, gradedPi]
      cases hx : x.1 with
      | false => rfl
      | true => exact absurd (x.2 hx) (by decide)
    · intro y
      apply Subtype.ext
      dsimp only [AbHom.zero, gradedPi, GradedF2Stable, gradedPiMap]
      cases hy : y.1 with
      | false => rfl
      | true => exact absurd (y.2 hy) (by decide)
  | 2 =>
    let qInv2 : AbHom (gradedPi 2 s2Obj) (gradedPi 2 suspOmegaS2Obj) :=
      { toFun := fun y => ⟨y.1, fun _ => rfl⟩
        map_zero := Subtype.ext rfl
        map_add := fun a b => Subtype.ext rfl }
    refine ⟨qInv2, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      dsimp only [qInv2, GradedF2Stable, homologyLeftDerived, gradedPiMap, mapSuspToS2]
      cases x.1 <;> rfl
    · intro y
      apply Subtype.ext
      dsimp only [qInv2, GradedF2Stable, homologyLeftDerived, gradedPiMap, mapSuspToS2]
      cases y.1 <;> rfl
  | n + 3 =>
    exact absurd hn (by omega)

private lemma loop_cofib_seq :
    UnstableLoopModel.IsCofiberSeq mapOmegaToPt mapPtToSusp := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro _ hpt; cases hpt
  · intro n hz _
    have hge : n + 1 ≥ 2 := of_decide_eq_true hz
    have hge1 : n ≥ 1 := Nat.le_of_succ_le_succ hge
    exact ⟨decide_eq_true hge1, rfl⟩
  · intro n hx _
    have hge1 : n ≥ 1 := of_decide_eq_true hx
    have hge2 : n + 1 ≥ 2 := Nat.succ_le_succ hge1
    exact ⟨decide_eq_true hge2, rfl⟩
  · intro hz; cases hz

private lemma loop_comp_eq :
    UnstableLoopModel.comp mapSuspToS2 mapPtToSusp = mapPtToS2 := by
  simp only [UnstableLoopModel, GradedF2Stable, mapPtToSusp, mapPtToS2, GradedF2Hom.mk.injEq]
  funext _
  rfl

private lemma mapSuspToS2_not_iso_deg3 :
    ¬ IsAbIso (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2)) := by
  rintro ⟨qInv, hleft, _⟩
  let x1 : (gradedPi 3 suspOmegaS2Obj).Carrier := ⟨true, fun _ => rfl⟩
  let x0 : (gradedPi 3 suspOmegaS2Obj).Carrier := ⟨false, fun h => by cases h⟩
  have heq :
      (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2)).toFun x1 =
      (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2)).toFun x0 :=
    Subtype.ext rfl
  have h1 := hleft x1
  have h0 := hleft x0
  rw [heq] at h1
  have hx : x1 = x0 := h1.symm.trans h0
  have htf : true = false := congrArg Subtype.val hx
  cases htf

private lemma no_exact_connecting_map_deg3
    (δ : AbHom (GradedF2Stable.pi 3 s2Obj) (GradedF2Stable.pi 2 omegaS2Obj)) :
    ¬ IsExactAt δ (GradedF2Stable.piMap 2 (homologyLeftDerived.map mapOmegaToPt)) := by
  intro hex
  let y : (gradedPi 2 omegaS2Obj).Carrier := ⟨true, fun _ => rfl⟩
  have hy0 :
      (GradedF2Stable.piMap 2 (homologyLeftDerived.map mapOmegaToPt)).toFun y =
      (gradedPi 2 ptObj).zero :=
    Subtype.ext rfl
  rcases hex.2 y hy0 with ⟨z, hz⟩
  have hz0 : z = (GradedF2Stable.pi 3 s2Obj).zero := by
    apply Subtype.ext
    dsimp only [GradedF2Stable, gradedPi]
    cases hzv : z.1 with
    | false => rfl
    | true => exact absurd (z.2 hzv) (by decide)
  rw [hz0] at hz
  have hyz : (GradedF2Stable.pi 2 omegaS2Obj).zero = y := δ.map_zero.symm.trans hz
  have hft : false = true := congrArg Subtype.val hyz
  cases hft

theorem OMA.solution : type_of% @OMA.S_mo_292397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B F X Y Z f g hcof
    exact cofiber_gives_full_LES A B F f g hcof
  · intro A B F hstab X Y Z f g hfib
    exact cofiber_gives_full_LES A B F f g (hstab hfib)
  · intro A B F X Y Z Q f g p q k hp hqp
    exact unstable_comparison_LES A B F f g p q k hp hqp
  · intro A B F X Y Z Q f g p q hp hqp δ hcompat hexY hexZ hexX n
    exact five_lemma_converse A B F f g p q hp hqp δ hcompat hexY hexZ hexX n
  · refine ⟨fun h => h,
            Or.inr ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
            mapSuspToS2_iso_lt3, ?_, mapSuspToS2_not_iso_deg3, no_exact_connecting_map_deg3⟩
    exact (unstable_comparison_LES UnstableLoopModel GradedF2Stable homologyLeftDerived
      mapOmegaToPt mapPtToS2 mapPtToSusp mapSuspToS2 3 loop_cofib_seq loop_comp_eq).1
      mapSuspToS2_iso_lt3
