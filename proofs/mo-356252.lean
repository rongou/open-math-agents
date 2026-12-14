import OMAStatements.S_mo_356252

open CategoryTheory Topology
open OMA.S_mo_356252

namespace OMA.ConeProof

private abbrev Alg := CategoryTheory.Monad.Algebra coneMonad
private abbrev Act := PointedIntervalActionSpace
private abbrev Line := StraightLineSpace

private def apex (X : TopCat) : coneFunctor.obj X :=
  Quotient.mk (joinSetoid PUnit X) (Sum.inl PUnit.unit)

private def ray {X : TopCat} (t : unitInterval) (x : X) : coneFunctor.obj X :=
  Quotient.mk (joinSetoid PUnit X) (Sum.inr (Sum.inl (PUnit.unit, t, x)))

private theorem ray_zero {X : TopCat} (x : X) : ray 0 x = apex X :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.left PUnit.unit x))).symm

private theorem ray_one {X : TopCat} (x : X) : ray 1 x = coneEta.app X x :=
  Quotient.sound (Relation.EqvGen.rel _ _ (JoinRel.right PUnit.unit x))

private theorem continuous_ray (X : TopCat) :
    Continuous (fun p : unitInterval × X => ray p.1 p.2) :=
  continuous_quotient_mk'.comp
    (continuous_inr.comp (continuous_inl.comp (continuous_const.prodMk continuous_id)))

private def algAction (A : Alg) : PointedIntervalAction A.A where
  x₀ := A.a (apex A.A)
  act := ⟨fun p => A.a (ray p.1 p.2), A.a.hom.continuous.comp (continuous_ray A.A)⟩
  act_one x := by
    change A.a (ray 1 x) = x
    rw [ray_one]
    exact ConcreteCategory.congr_hom A.unit x
  act_zero x := by
    change A.a (ray 0 x) = A.a (apex A.A)
    rw [ray_zero]
  act_mul s t x := by
    exact (ConcreteCategory.congr_hom A.assoc (ray s (ray t x))).symm

private theorem act_base {X : TopCat} (P : PointedIntervalAction X) (s : unitInterval) :
    P.act (s, P.x₀) = P.x₀ := by
  rw [← P.act_zero P.x₀, P.act_mul, mul_zero]

private def actionMap {X : TopCat} (P : PointedIntervalAction X) : coneFunctor.obj X ⟶ X :=
  TopCat.ofHom
    { toFun := Quotient.lift (Sum.elim (fun _ => P.x₀)
        (Sum.elim (fun p => P.act p.2) id)) (by
          intro a b h
          induction h with
          | rel a b h =>
            cases h with
            | left _ x => exact (P.act_zero x).symm
            | right _ x => exact P.act_one x
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
      continuous_toFun := by
        apply Continuous.quotient_lift
        exact continuous_const.sumElim ((P.act.continuous.comp continuous_snd).sumElim continuous_id) }

private def actionAlg (P : Act) : Alg where
  A := P.carrier
  a := actionMap P.str
  unit := by ext x; rfl
  assoc := by
    ext z
    refine Quotient.inductionOn z fun a => ?_
    rcases a with x | ⟨x, s, w⟩ | w
    · rfl
    · refine Quotient.inductionOn w fun b => ?_
      rcases b with y | ⟨y, t, v⟩ | v
      · exact (act_base P.str s).symm
      · exact (P.str.act_mul s t v).symm
      · rfl
    · rfl

private def toAct : Alg ⥤ Act where
  obj A := ⟨A.A, algAction A⟩
  map f :=
    ⟨f.f, (ConcreteCategory.congr_hom f.h (apex _)).symm,
      fun t x => (ConcreteCategory.congr_hom f.h (ray t x)).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def fromAct : Act ⥤ Alg where
  obj := actionAlg
  map {P Q} f :=
    { f := f.toHom
      h := by
        ext z
        refine Quotient.inductionOn z fun a => ?_
        rcases a with x | ⟨x, t, y⟩ | y
        · exact f.map_base.symm
        · exact (f.map_act t y).symm
        · rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def algEquiv : Alg ≌ Act :=
  CategoryTheory.Equivalence.mk toAct fromAct
    (NatIso.ofComponents (fun A => Monad.Algebra.isoMk (Iso.refl _) (by
      ext z
      refine Quotient.inductionOn z fun a => ?_
      rcases a with x | ⟨x, t, y⟩ | y
      · cases x; rfl
      · cases x; rfl
      · exact (ConcreteCategory.congr_hom A.unit y).symm))
      (by intros; ext; rfl))
    (NatIso.ofComponents (fun P => Iso.refl P) (by intros; rfl))

private theorem flip_add (s t : unitInterval) :
    unitInterval.symm (⟨s.1 + (1 - s.1) * t.1, by
      constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩ : unitInterval) =
      unitInterval.symm s * unitInterval.symm t := by
  apply Subtype.ext
  change 1 - (s.1 + (1 - s.1) * t.1) = (1 - s.1) * (1 - t.1)
  ring

private theorem flip_mul (s t : unitInterval) :
    unitInterval.symm (s * t) =
      ⟨(unitInterval.symm s).1 + (1 - (unitInterval.symm s).1) * (unitInterval.symm t).1,
        by
          have a := (unitInterval.symm s).2
          have b := (unitInterval.symm t).2
          constructor <;> nlinarith [a.1, a.2, b.1, b.2]⟩ := by
  apply Subtype.ext
  change 1 - s.1 * t.1 = (1 - s.1) + (1 - (1 - s.1)) * (1 - t.1)
  ring

private def flip {X : TopCat} (f : C(unitInterval × X, X)) : C(unitInterval × X, X) :=
  ⟨fun p => f (unitInterval.symm p.1, p.2),
    f.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩

private def actLine {X : TopCat} (P : PointedIntervalAction X) : StraightLineHomotopy X where
  x₀ := P.x₀
  h := flip P.act
  h_zero x := by change P.act (unitInterval.symm 0, x) = x; rw [unitInterval.symm_zero, P.act_one]
  h_one x := by change P.act (unitInterval.symm 1, x) = P.x₀; rw [unitInterval.symm_one, P.act_zero]
  h_assoc s t x := by
    simpa only [flip, ContinuousMap.coe_mk, flip_add] using
      P.act_mul (unitInterval.symm s) (unitInterval.symm t) x

private def lineAct {X : TopCat} (P : StraightLineHomotopy X) : PointedIntervalAction X where
  x₀ := P.x₀
  act := flip P.h
  act_zero x := by change P.h (unitInterval.symm 0, x) = P.x₀; rw [unitInterval.symm_zero, P.h_one]
  act_one x := by change P.h (unitInterval.symm 1, x) = x; rw [unitInterval.symm_one, P.h_zero]
  act_mul s t x := by
    simpa only [flip, ContinuousMap.coe_mk, flip_mul] using
      P.h_assoc (unitInterval.symm s) (unitInterval.symm t) x

private def toLine : Act ⥤ Line where
  obj P := ⟨P.carrier, actLine P.str⟩
  map f := ⟨f.toHom, f.map_base, fun s x => f.map_act (unitInterval.symm s) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def fromLine : Line ⥤ Act where
  obj P := ⟨P.carrier, lineAct P.str⟩
  map f := ⟨f.toHom, f.map_base, fun s x => f.map_h (unitInterval.symm s) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl


private theorem actHomExt {P Q : Act} (f g : P ⟶ Q) (h : f.toHom = g.toHom) :
    f = g := by
  change PointedIntervalActionHom P Q at f g
  cases f
  cases g
  cases h
  rfl

private theorem lineHomExt {P Q : Line} (f g : P ⟶ Q) (h : f.toHom = g.toHom) :
    f = g := by
  change StraightLineHom P Q at f g
  cases f
  cases g
  cases h
  rfl

private def lineEquiv : Act ≌ Line :=
  CategoryTheory.Equivalence.mk toLine fromLine
    (NatIso.ofComponents (fun P => {
      hom := ⟨𝟙 _, rfl, fun s x => by
        change P.str.act (s, x) = P.str.act (unitInterval.symm (unitInterval.symm s), x)
        rw [unitInterval.symm_symm]⟩
      inv := ⟨𝟙 _, rfl, fun s x => by
        change P.str.act (unitInterval.symm (unitInterval.symm s), x) = P.str.act (s, x)
        rw [unitInterval.symm_symm]⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by
      intro P Q f
      apply actHomExt
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun P => {
      hom := ⟨𝟙 _, rfl, fun s x => by
        change P.str.h (unitInterval.symm (unitInterval.symm s), x) = P.str.h (s, x)
        rw [unitInterval.symm_symm]⟩
      inv := ⟨𝟙 _, rfl, fun s x => by
        change P.str.h (s, x) = P.str.h (unitInterval.symm (unitInterval.symm s), x)
        rw [unitInterval.symm_symm]⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by
      intro P Q f
      apply lineHomExt
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

private theorem contracts {X : Type*} [TopologicalSpace X] (b : X)
    (H : C(unitInterval × X, X)) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, H (1, x) = b) : ContractibleSpace X :=
  (contractible_iff_id_nullhomotopic X).mpr ⟨b, ⟨⟨H, h₀, h₁⟩⟩⟩

private theorem localAct {X : TopCat} (P : PointedIntervalAction X)
    (U : Set X) (hU : IsOpen U) (hb : P.x₀ ∈ U) :
    ∃ W : Set X, IsOpen W ∧ P.x₀ ∈ W ∧ W ⊆ U ∧ IsPathConnected W ∧
      Nonempty (ContractibleSpace W) := by
  let W : Set X := {x | ∀ t : unitInterval, P.act (t, x) ∈ U}
  have hw : P.x₀ ∈ W := fun t => (act_base P t).symm ▸ hb
  have hwU : W ⊆ U := fun x hx => P.act_one x ▸ hx 1
  have hwOpen : IsOpen W := by
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    have hsub : (Set.univ : Set unitInterval) ×ˢ ({x} : Set X) ⊆ P.act ⁻¹' U := by
      rintro ⟨s, y⟩ ⟨_, hy⟩
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hx s
    obtain ⟨V, Z, _, hZ, hV, hxZ, hVZ⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton
        (hU.preimage P.act.continuous) hsub
    exact ⟨Z, fun y hy s => hVZ ⟨hV (Set.mem_univ s), hy⟩, hZ,
      hxZ (Set.mem_singleton x)⟩
  let b : W := ⟨P.x₀, hw⟩
  let H : C(unitInterval × W, W) :=
    ⟨fun p => ⟨P.act (unitInterval.symm p.1, p.2.1), fun t => by
        rw [P.act_mul]
        exact p.2.2 (t * unitInterval.symm p.1)⟩,
      (P.act.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have : ContractibleSpace W := contracts b H
    (fun x => Subtype.ext (by
      change P.act (unitInterval.symm 0, x.1) = x.1
      rw [unitInterval.symm_zero, P.act_one]))
    (fun x => Subtype.ext (by
      change P.act (unitInterval.symm 1, x.1) = P.x₀
      rw [unitInterval.symm_one, P.act_zero]))
  refine ⟨W, hwOpen, hw, hwU, ?_, ⟨inferInstance⟩⟩
  rw [← Subtype.range_coe (s := W), ← Set.image_univ]
  exact isPathConnected_univ.image continuous_subtype_val

private def RatPoints : Set ℝ := Set.range ((↑) : ℚ → ℝ)

private abbrev Comb := {p : ℝ × ℝ // p.2 = 0 ∨ p.1 ∈ RatPoints}

private abbrev Bad := {x : ℕ → Comb // ∀ n : ℕ, ∃ m ≥ n, (x m).1.2 ≠ 0}

private def tooth : Comb := ⟨(0, 1), Or.inr ⟨0, Rat.cast_zero⟩⟩

private def badPoint : Bad :=
  ⟨fun _ => tooth, fun n => ⟨n, le_rfl, one_ne_zero⟩⟩

private def combH (p : unitInterval × Comb) : Comb :=
  ⟨(min 1 (max 0 (2 - 3 * p.1.1)) * p.2.1.1,
      max 0 (1 - 3 * p.1.1) * p.2.1.2 + max 0 (3 * p.1.1 - 2)), by
    rcases le_or_gt p.1.1 (1 / 3) with h | h
    · have h₁ : min 1 (max 0 (2 - 3 * p.1.1)) = 1 :=
        min_eq_left (le_trans (by linarith) (le_max_right _ _))
      have h₂ : max 0 (3 * p.1.1 - 2) = 0 := max_eq_left (by linarith)
      rcases p.2.2 with hy | hx
      · exact Or.inl (by simp [hy, h₂])
      · exact Or.inr (by simpa [h₁] using hx)
    · have h₁ : max 0 (1 - 3 * p.1.1) = 0 := max_eq_left (by linarith)
      rcases le_or_gt p.1.1 (2 / 3) with h' | h'
      · exact Or.inl (by rw [h₁, max_eq_left (by linarith : 3 * p.1.1 - 2 ≤ 0)]; simp)
      · have h₂ : max 0 (2 - 3 * p.1.1) = 0 := max_eq_left (by linarith)
        exact Or.inr ⟨0, by simp [h₂]⟩⟩

private theorem combH_cont : Continuous combH := by
  apply Continuous.subtype_mk
  fun_prop

private theorem combH_zero (x : Comb) : combH (0, x) = x := by
  apply Subtype.ext
  change (min 1 (max 0 (2 - 3 * 0)) * x.1.1,
    max 0 (1 - 3 * 0) * x.1.2 + max 0 (3 * 0 - 2)) = x.1
  norm_num

private theorem combH_one (x : Comb) : combH (1, x) = tooth := by
  apply Subtype.ext
  change (min 1 (max 0 (2 - 3 * 1)) * x.1.1,
    max 0 (1 - 3 * 1) * x.1.2 + max 0 (3 * 1 - 2)) = (0, 1)
  norm_num

private def clock (n : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max 0 (1 - ((n : ℝ) + 1) * (1 - t.1)), le_max_left _ _,
    max_le (by norm_num) (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr t.2.2)))⟩

private theorem clock_cont (n : ℕ) : Continuous (clock n) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem clock_zero (n : ℕ) : clock n 0 = 0 := by
  apply Subtype.ext
  change max 0 (1 - ((n : ℝ) + 1) * (1 - 0)) = 0
  apply max_eq_left
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem clock_one (n : ℕ) : clock n 1 = 1 := by
  apply Subtype.ext
  change max 0 (1 - ((n : ℝ) + 1) * (1 - 1)) = 1
  norm_num

private theorem clock_eventually_zero (t : unitInterval) (h : t ≠ 1) :
    ∃ k : ℕ, ∀ m ≥ k, clock m t = 0 := by
  have ht : 0 < 1 - t.1 := by
    apply sub_pos.mpr
    exact lt_of_le_of_ne t.2.2 (fun he => h (Subtype.ext he))
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - t.1))
  refine ⟨k, fun m hm => Subtype.ext ?_⟩
  change max 0 (1 - ((m : ℝ) + 1) * (1 - t.1)) = 0
  apply max_eq_left
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hm
  have hmul := (div_lt_iff₀ ht).mp hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hkm) ht.le]

private def badH (p : unitInterval × Bad) : Bad :=
  ⟨fun m => combH (clock m p.1, p.2.1 m), by
    by_cases h : p.1 = 1
    · intro n
      refine ⟨n, le_rfl, ?_⟩
      change (combH (clock n p.1, p.2.1 n)).1.2 ≠ 0
      rw [h, clock_one, combH_one]
      exact one_ne_zero
    · obtain ⟨k, hk⟩ := clock_eventually_zero p.1 h
      intro n
      obtain ⟨m, hm, hy⟩ := p.2.2 (max k n)
      exact ⟨m, (le_max_right k n).trans hm, by
        change (combH (clock m p.1, p.2.1 m)).1.2 ≠ 0
        rwa [hk m ((le_max_left k n).trans hm), combH_zero]⟩⟩

private theorem badContractible : ContractibleSpace Bad := by
  refine contracts badPoint ⟨badH, ?_⟩ ?_ ?_
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro m
    exact combH_cont.comp (((clock_cont m).comp continuous_fst).prodMk
      ((continuous_apply m).comp (continuous_subtype_val.comp continuous_snd)))
  · intro x
    apply Subtype.ext
    funext m
    change combH (clock m 0, x.1 m) = x.1 m
    rw [clock_zero, combH_zero]
  · intro x
    apply Subtype.ext
    funext m
    change combH (clock m 1, x.1 m) = tooth
    rw [clock_one, combH_one]

private def moveTooth (x : Bad) (n : ℕ) (q : RatPoints) : Bad :=
  ⟨Function.update x.1 n ⟨(q.1, (x.1 n).1.2), Or.inr q.2⟩, by
    intro k
    obtain ⟨m, hm, hy⟩ := x.2 (max k (n + 1))
    have hne : m ≠ n := by omega
    exact ⟨m, by omega, by simpa [Function.update_of_ne hne] using hy⟩⟩

private theorem moveTooth_cont (x : Bad) (n : ℕ) : Continuous (moveTooth x n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro m
  by_cases h : m = n
  · subst m
    simpa only [Function.update_self] using
      (continuous_subtype_val.prodMk continuous_const).subtype_mk
        (fun q : RatPoints => Or.inr q.2 :
          ∀ q : RatPoints, ((q.1, (x.1 n).1.2) : ℝ × ℝ).2 = 0 ∨ q.1 ∈ RatPoints)
  · simpa only [Function.update_of_ne h] using
      (continuous_const : Continuous (fun _ : RatPoints => x.1 m))

private theorem noBadAction : IsEmpty (PointedIntervalAction (TopCat.of Bad)) := by
  refine ⟨fun P => ?_⟩
  let x : Bad := P.x₀
  obtain ⟨n, -, hn⟩ := x.2 0
  let U : Set Bad := {y | (y.1 n).1.2 ≠ 0}
  have cₙ : Continuous (fun y : Bad => (y.1 n).1) :=
    continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp cₙ)
  obtain ⟨W, hW, hx, hWU, hconn, -⟩ := localAct P U hU hn
  have hql : (x.1 n).1.1 ∈ RatPoints := (x.1 n).2.resolve_left hn
  let q : RatPoints := ⟨(x.1 n).1.1, hql⟩
  have hq : moveTooth x n q = x := by
    apply Subtype.ext
    have he : (⟨(q.1, (x.1 n).1.2), Or.inr q.2⟩ : Comb) = x.1 n :=
      Subtype.ext rfl
    change Function.update x.1 n _ = x.1
    rw [he, Function.update_eq_self]
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hW.preimage (moveTooth_cont x n)) q (show moveTooth x n q ∈ W by rwa [hq])
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show q.1 < q.1 + ε by linarith)
  let r' : RatPoints := ⟨(r : ℝ), ⟨r, rfl⟩⟩
  have hyr : moveTooth x n r' ∈ W := hball (show r' ∈ Metric.ball q ε from by
    change dist (r : ℝ) q.1 < ε
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.le)]
    linarith)
  let proj : Bad → ℝ := fun y => (y.1 n).1.1
  have hc : _root_.IsPreconnected (proj '' W) :=
    hconn.isConnected.isPreconnected.image proj (continuous_fst.comp cₙ).continuousOn
  have hqx : q.1 ∈ proj '' W := ⟨x, hx, rfl⟩
  have hrx : (r : ℝ) ∈ proj '' W := ⟨moveTooth x n r', hyr, by
    change (Function.update x.1 n _ n).1.1 = _
    rw [Function.update_self]⟩
  obtain ⟨z, hz, hzq, hzr⟩ := exists_irrational_btwn hr
  have hord := hc.ordConnected
  obtain ⟨y, hy, hyz⟩ := hord.out hqx hrx (show z ∈ Set.Icc q.1 (r : ℝ) from ⟨hzq.le, hzr.le⟩)
  apply hz
  change z ∈ RatPoints
  rw [← hyz]
  exact (y.1 n).2.resolve_left (hWU hy)

private def transportAction {X Y : TopCat} (e : X ≃ₜ Y)
    (P : PointedIntervalAction X) : PointedIntervalAction Y where
  x₀ := e P.x₀
  act := ⟨fun p => e (P.act (p.1, e.symm p.2)),
    e.continuous.comp (P.act.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  act_one x := by
    change e (P.act (1, e.symm x)) = x
    rw [P.act_one, e.apply_symm_apply]
  act_zero x := by
    change e (P.act (0, e.symm x)) = e P.x₀
    rw [P.act_zero]
  act_mul s t x := by
    change e (P.act (s, e.symm (e (P.act (t, e.symm x))))) = e (P.act (s * t, e.symm x))
    rw [e.symm_apply_apply, P.act_mul]

end OMA.ConeProof

open OMA.ConeProof in
theorem OMA.solution : type_of% @OMA.S_mo_356252.main := by
  refine ⟨⟨algEquiv.trans lineEquiv⟩, ⟨algEquiv⟩, ?_, ?_⟩
  · intro A
    let P := algAction A
    let H := actLine P
    exact ⟨⟨P.x₀⟩, contracts H.x₀ H.h H.h_zero H.h_one, P.x₀, localAct P⟩
  · refine ⟨TopCat.of Bad, ⟨badPoint⟩, inferInstance, badContractible, ?_, noBadAction, ?_⟩
    · exact ⟨fun h => noBadAction.false (lineAct h)⟩
    · rintro ⟨A, ⟨e⟩⟩
      exact noBadAction.false (transportAction (TopCat.homeoOfIso e) (algAction A))
