import OMAStatements.S_mo_278462
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Euclidean.Volume.Measure

/-
Crux. ∃ a b : HomotopyGroup.Pi 4 SphereThree sphereBase, a ≠ b.

The classes are represented by twistedCircleLoop and the constant loop.
A nullhomotopy would give a regular filling. Counting tangencies by secants
gives even parity, while the framing along the boundary gives odd parity.

This separates the fundamental groups of the two proposed spaces. We also
construct a CW model and a fundamental class map to witness the failure of
the universal assertion.
-/

open scoped unitInterval Topology
open Topology OMA.S_mo_278462

universe u

private noncomputable def mapLoop {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) :
    C(↥(GenLoop N X x), ↥(GenLoop N Y y)) :=
  ⟨fun a => ⟨f.comp a.val, fun t ht => (congrArg f (a.property t ht)).trans hf⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

@[simp] private theorem mapLoop_const {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) :
    mapLoop (N := N) f hf GenLoop.const = GenLoop.const := by
  ext t
  exact hf

private def fiberProj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y : Y} : C(HomotopyFiber f y, X) :=
  ⟨fun a => a.val.1, continuous_fst.comp continuous_subtype_val⟩

private def fiberEval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : Y) :
    (f.comp (fiberProj (f := f) (y := y))).Homotopy (ContinuousMap.const _ y) where
  toFun p := p.2.val.2 p.1
  continuous_toFun := by
    have h : Continuous (fun p : I × HomotopyFiber f y => p.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact continuous_eval.comp (h.prodMk continuous_fst)
  map_zero_left a := a.property.1
  map_one_left a := a.property.2

private def insertFiberLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y) : C(Path y y, HomotopyFiber f y) :=
  ⟨fun p => ⟨(x, p.toContinuousMap), p.source.trans hf.symm, p.target⟩,
    (continuous_const.prodMk continuous_induced_dom).subtype_mk _⟩

@[simp] private theorem insertFiberLoop_refl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y) :
    insertFiberLoop hf (Path.refl y) = fiberBase hf := rfl

private theorem fiberLoop_detect {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y)
    [Subsingleton (FundamentalGroup X x)] (p : Path y y)
    (hp : Joined (insertFiberLoop hf p) (fiberBase hf)) : p.Homotopic (Path.refl y) := by
  subst y
  obtain ⟨γ⟩ := hp
  have h := Path.Homotopic.map_trans_evalAt (fiberEval f (f x)) γ
  have h₁ : (fiberEval f (f x)).evalAt (fiberBase rfl) = Path.refl (f x) := by
    ext t
    rfl
  have h₂ : (fiberEval f (f x)).evalAt (insertFiberLoop rfl p) = p := by
    ext t
    rfl
  have h₃ : γ.map (ContinuousMap.continuous (ContinuousMap.const (HomotopyFiber f (f x)) (f x))) =
      Path.refl (f x) := by
    ext t
    rfl
  have h₄ : (γ.map (fiberProj (f := f) (y := f x)).continuous).Homotopic (Path.refl x) :=
    Path.Homotopic.Quotient.eq.mp (Subsingleton.elim
      (α := FundamentalGroup X x) (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _))
  have h₅ : (γ.map (f.comp (fiberProj (f := f) (y := f x))).continuous).Homotopic
      (Path.refl (f x)) := by
    obtain ⟨H⟩ := h₄
    exact ⟨H.map f⟩
  rw [h₁, h₂, h₃] at h
  have h₆ : ((γ.map (f.comp (fiberProj (f := f) (y := f x))).continuous).trans
      (Path.refl (f x))).Homotopic (γ.map (f.comp (fiberProj (f := f) (y := f x))).continuous) :=
    ⟨Path.Homotopy.transRefl _⟩
  exact (show (p.trans (Path.refl _)).Homotopic p from ⟨Path.Homotopy.transRefl p⟩).symm.trans (h.symm.trans
    (h₆.trans h₅))

private theorem fiberJoinInsert {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y)
    (z : HomotopyFiber f y) (hz : Joined (fiberProj z) x) :
    ∃ p : Path y y, Joined z (insertFiberLoop hf p) := by
  subst y
  obtain ⟨γ⟩ := hz
  let p : Path (f (fiberProj z)) (f x) := ⟨z.val.2, z.property.1, z.property.2⟩
  let backtrack : ∀ s : I, Path (f (γ s)) (f (fiberProj z)) := fun s =>
    (((γ.truncateOfLE s.property.1).symm).cast (γ.extend_extends' s).symm γ.extend_zero.symm).map
      f.continuous
  have hp : Continuous (fun st : I × I => backtrack st.1 st.2) := by
    change Continuous (fun st : I × I => f (γ.truncate 0 st.1 (unitInterval.symm st.2)))
    exact f.continuous.comp ((γ.truncate_const_continuous_family 0).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd)))
  let q : ∀ s : I, Path (f (γ s)) (f x) := fun s => (backtrack s).trans p
  have hq : Continuous (fun st : I × I => q st.1 st.2) :=
    Path.trans_continuous_family backtrack hp (fun _ => p) (p.continuous.comp continuous_snd)
  let Q : C(I, C(I, Y)) := (⟨_, hq⟩ : C(I × I, Y)).curry
  have hQ : ∀ s, Q s = (q s).toContinuousMap := fun s => ContinuousMap.ext fun _ => rfl
  have hQend (s : I) : Q s 0 = f (γ s) ∧ Q s 1 = f x := by
    rw [hQ]
    exact ⟨(q s).source, (q s).target⟩
  let F : C(I, HomotopyFiber f (f x)) :=
    ⟨fun s => ⟨(γ s, Q s), hQend s⟩, (γ.continuous.prodMk Q.continuous).subtype_mk hQend⟩
  have hbacktrack : backtrack 0 = (Path.refl (f (fiberProj z))).cast (by rw [γ.source]) rfl := by
    ext t
    change f (γ.truncate 0 0 (unitInterval.symm t)) = _
    rw [γ.truncate_zero_zero]
    rfl
  let loop : Path (f x) (f x) := (q 1).cast (by rw [γ.target]) rfl
  have hend : F 1 = insertFiberLoop rfl loop := by
    apply Subtype.ext
    exact Prod.ext γ.target (hQ 1)
  have hstart : Joined z (F 0) := by
    let H := (Path.Homotopy.reflTrans p).symm
    let P : C(I, HomotopyFiber f (f x)) :=
      ⟨fun s => ⟨(fiberProj z, (H.eval s).toContinuousMap), (H.eval s).source, (H.eval s).target⟩,
        (continuous_const.prodMk (show Continuous (fun s => (H.eval s).toContinuousMap) from
          H.toHomotopy.curry.continuous)).subtype_mk _⟩
    refine ⟨⟨P, ?_, ?_⟩⟩
    · apply Subtype.ext
      exact Prod.ext rfl (congrArg Path.toContinuousMap (H.eval_zero))
    · apply Subtype.ext
      refine Prod.ext γ.source.symm ?_
      change (H.eval 1).toContinuousMap = Q 0
      rw [hQ, show q 0 = ((Path.refl (f (fiberProj z))).trans p).cast
        (by rw [γ.source]) rfl by
          ext t
          simp only [q, hbacktrack, Path.trans_apply, Path.cast_coe]]
      exact congrArg Path.toContinuousMap H.eval_one
  exact ⟨loop, hstart.trans ⟨⟨F, rfl, hend⟩⟩⟩

private theorem insertFiberLoop_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y) {p q : Path y y}
    (h : p.Homotopic q) : Joined (insertFiberLoop hf p) (insertFiberLoop hf q) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨fun s => insertFiberLoop hf (H.eval s), (insertFiberLoop hf).continuous.comp
    (Path.continuous_uncurry_iff.mp (map_continuous H))⟩, by simp, by simp⟩⟩

private theorem fiberJoinBase {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y)
    [Subsingleton (FundamentalGroup Y y)] (z : HomotopyFiber f y)
    (hz : Joined (fiberProj z) x) : Joined z (fiberBase hf) := by
  obtain ⟨p, hp⟩ := fiberJoinInsert f hf z hz
  have h : p.Homotopic (Path.refl y) := Path.Homotopic.Quotient.eq.mp (Subsingleton.elim
    (α := FundamentalGroup Y y) (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _))
  exact hp.trans (insertFiberLoop_joined hf h)

private theorem fiberJoinMappedLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) (q : Path x x) :
    Joined (insertFiberLoop hf ((q.map f.continuous).cast hf.symm hf.symm)) (fiberBase hf) := by
  subst y
  let H : C(I × I, Y) := ⟨fun p => f (q (max p.1 p.2)), by fun_prop⟩
  have h0 (t : I) : (0 : I) ≤ t := t.property.1
  have h1 (t : I) : t ≤ (1 : I) := t.property.2
  have hH (t : I) : H.curry t 0 = f (q t) ∧ H.curry t 1 = f x := by
    constructor
    · change f (q (max t 0)) = f (q t)
      rw [max_eq_left (h0 t)]
    · change f (q (max t 1)) = f x
      rw [max_eq_right (h1 t), q.target]
  let F : C(I, HomotopyFiber f (f x)) :=
    ⟨fun t => ⟨(q t, H.curry t), hH t⟩,
      (q.continuous.prodMk H.curry.continuous).subtype_mk hH⟩
  refine ⟨⟨F, ?_, ?_⟩⟩
  · apply Subtype.ext
    refine Prod.ext q.source (ContinuousMap.ext fun t => ?_)
    change f (q (max 0 t)) = f (q t)
    rw [max_eq_right (h0 t)]
  · apply Subtype.ext
    refine Prod.ext q.target (ContinuousMap.ext fun t => ?_)
    change f (q (max 1 t)) = f x
    rw [max_eq_left (h1 t), q.target]

private noncomputable def loopFiberHomeo {N X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)} (hf : f x = y) :
    ↥(GenLoop N (HomotopyFiber f y) (fiberBase hf)) ≃ₜ
      HomotopyFiber (mapLoop (N := N) f hf) GenLoop.const := by
  let A := ↥(GenLoop N (HomotopyFiber f y) (fiberBase hf))
  let B := HomotopyFiber (mapLoop (N := N) f hf) GenLoop.const
  let P : C(A × I, C(I^N, Y)) :=
    (⟨fun p : (A × I) × (I^N) => (p.1.1 p.2).val.2 p.1.2, by
      have h₁ : Continuous (fun p : (A × I) × (I^N) => p.1.1 p.2) := by fun_prop
      exact continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp h₁)).prodMk
          (continuous_snd.comp continuous_fst))⟩ : C((A × I) × (I^N), Y)).curry
  let P' : C(A × I, ↥(GenLoop N Y y)) := ⟨fun p => ⟨P p, fun t ht => by
    change (p.1 t).val.2 p.2 = y
    rw [GenLoop.boundary p.1 t ht]
    rfl⟩, P.continuous.subtype_mk _⟩
  let proj : C(A, ↥(GenLoop N X x)) := mapLoop fiberProj rfl
  have hP (a : A) : P'.curry a 0 = mapLoop f hf (proj a) ∧ P'.curry a 1 = GenLoop.const := by
    constructor
    · exact GenLoop.ext _ _ fun t => (a t).property.1
    · exact GenLoop.ext _ _ fun t => (a t).property.2
  let forward : C(A, B) := ⟨fun a => ⟨(proj a, P'.curry a), hP a⟩,
    (proj.continuous.prodMk P'.curry.continuous).subtype_mk hP⟩
  let Q : C(B × (I^N), C(I, Y)) :=
    (⟨fun p : (B × (I^N)) × I => p.1.1.val.2 p.2 p.1.2, by
      have h₁ : Continuous (fun p : (B × (I^N)) × I => p.1.1.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      have h₂ : Continuous (fun p : (B × (I^N)) × I => p.1.1.val.2 p.2) :=
        continuous_eval.comp (h₁.prodMk continuous_snd)
      exact continuous_eval.comp (h₂.prodMk (continuous_snd.comp continuous_fst))⟩ :
      C((B × (I^N)) × I, Y)).curry
  have hQ (p : B × (I^N)) : Q p 0 = f (p.1.val.1 p.2) ∧ Q p 1 = y := by
    exact ⟨congrArg (fun a : ↥(GenLoop N Y y) => a p.2) p.1.property.1,
      congrArg (fun a : ↥(GenLoop N Y y) => a p.2) p.1.property.2⟩
  let Q' : C(B × (I^N), HomotopyFiber f y) :=
    ⟨fun p => ⟨(p.1.val.1 p.2, Q p), hQ p⟩, by
        have h : Continuous (fun p : B × (I^N) => p.1.val.1 p.2) :=
          continuous_eval.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
        exact (h.prodMk Q.continuous).subtype_mk hQ⟩
  have hQ' (b : B) (t : I^N) (ht : t ∈ Cube.boundary N) : Q'.curry b t = fiberBase hf := by
    apply Subtype.ext
    refine Prod.ext (GenLoop.boundary b.val.1 t ht) ?_
    exact ContinuousMap.ext fun s => GenLoop.boundary (b.val.2 s) t ht
  let backward : C(B, A) := ⟨fun b => ⟨Q'.curry b, hQ' b⟩,
    Q'.curry.continuous.subtype_mk hQ'⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := by intro a; rfl
      right_inv := by intro b; rfl
      continuous_toFun := forward.continuous
      continuous_invFun := backward.continuous }

@[simp] private theorem loopFiberHomeo_const {N X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)} (hf : f x = y) :
    loopFiberHomeo (N := N) hf GenLoop.const = fiberBase (mapLoop_const (N := N) f hf) := rfl

private theorem genLoop_joined_iff {N X : Type*} [TopologicalSpace X] {x : X}
    {a b : ↥(GenLoop N X x)} : Joined a b ↔ GenLoop.Homotopic a b := by
  constructor
  · rintro ⟨p⟩
    refine ⟨{ toFun := fun tq => p tq.1 tq.2
              continuous_toFun := continuous_eval.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
              map_zero_left := fun t => congrArg (fun g : ↥(GenLoop N X x) => g t) p.source
              map_one_left := fun t => congrArg (fun g : ↥(GenLoop N X x) => g t) p.target
              prop' := fun s t ht => (GenLoop.boundary (p s) t ht).trans (GenLoop.boundary a t ht).symm }⟩
  · rintro ⟨H⟩
    let P : C(I, ↥(GenLoop N X x)) :=
      ⟨fun s => ⟨H.toHomotopy.curry s, fun t ht => (H.eq_fst s ht).trans (GenLoop.boundary a t ht)⟩,
        H.toHomotopy.curry.continuous.subtype_mk _⟩
    refine ⟨⟨P, ?_, ?_⟩⟩
    · exact GenLoop.ext _ _ H.apply_zero
    · exact GenLoop.ext _ _ H.apply_one

private noncomputable def homotopyPiComponents (n : ℕ) {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyGroup.Pi n X x ≃ ZerothHomotopy (↥(GenLoop (Fin n) X x)) :=
  Quotient.congr (Equiv.refl _) (fun _ _ => genLoop_joined_iff.symm)

private noncomputable def homotopyPiMap (n : ℕ) [NeZero n] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup.Pi n X x →* HomotopyGroup.Pi n Y y where
  toFun := Quotient.map (mapLoop f hf) fun _ _ h =>
    genLoop_joined_iff.mp ((genLoop_joined_iff.mpr h).map (mapLoop f hf).continuous)
  map_one' := by
    simp only [HomotopyGroup.one_def]
    exact congrArg (Quotient.mk _) (mapLoop_const f hf)
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
        have hm := HomotopyGroup.mul_spec (i := i) (p := a) (q := b)
        simp only [hm]
        change (Quotient.mk _ (mapLoop f hf (GenLoop.transAt i b a)) : HomotopyGroup.Pi n Y y) =
          ((· * ·) : HomotopyGroup.Pi n Y y → HomotopyGroup.Pi n Y y → HomotopyGroup.Pi n Y y)
            (Quotient.mk _ (mapLoop f hf a)) (Quotient.mk _ (mapLoop f hf b))
        have hm' := HomotopyGroup.mul_spec (i := i) (p := mapLoop f hf a) (q := mapLoop f hf b)
        simp only [hm']
        apply congrArg (Quotient.mk _)
        ext t
        change f (GenLoop.transAt i b a t) = GenLoop.transAt i (mapLoop f hf b) (mapLoop f hf a) t
        simp only [GenLoop.transAt, GenLoop.coe_copy]
        split_ifs <;> rfl

private noncomputable def fgHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {x : X} {y : Y} (hy : h x = y) :
    FundamentalGroup X x ≃ FundamentalGroup Y y := by
  subst y
  exact Quotient.congr
    (show Path x x ≃ Path (h x) (h x) from
      { toFun := fun p => p.map h.continuous
        invFun := fun p => (p.map h.symm.continuous).cast (h.symm_apply_apply x).symm
          (h.symm_apply_apply x).symm
        left_inv := by intro p; ext t; exact h.symm_apply_apply (p t)
        right_inv := by intro p; ext t; exact h.apply_symm_apply (p t) })
    (fun p q => ⟨fun ⟨H⟩ => ⟨H.map (⟨h, h.continuous⟩ : C(X, Y))⟩, fun ⟨H⟩ => by
      refine ⟨((H.map (⟨h.symm, h.symm.continuous⟩ : C(Y, X))).pathCast (h.symm_apply_apply x).symm
        (h.symm_apply_apply x).symm).cast ?_ ?_⟩
      all_goals ext t; exact h.symm_apply_apply _⟩)

private noncomputable def loopPi (n : ℕ) {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyGroup.Pi (n+1) X x ≃ FundamentalGroup (↥(GenLoop (Fin n) X x)) GenLoop.const :=
  (homotopyGroupEquivFundamentalGroup (0 : Fin (n+1))).trans
    (fgHomeo (GenLoop.congr x (finSuccAboveEquiv (0 : Fin (n+1))).symm) rfl)

private theorem loopPi_natural (n : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (g : HomotopyGroup.Pi (n+1) X x) :
    loopPi n y (homotopyPiMap (n+1) f hf g) =
      FundamentalGroup.mapOfEq (mapLoop (N := Fin n) f hf) (mapLoop_const f hf) (loopPi n x g) := by
  induction g using Quotient.inductionOn with
  | _ p =>
    rw [FundamentalGroup.mapOfEq_apply]
    rfl

private def circleBase : OMA.S_mo_278462.Circle := Quot.mk _ (0 : I)

private theorem doubleSuspension_base : doubleSuspension circleBase = GenLoop.const :=
  suspensionFamily_endpoint (Or.inl rfl)

private noncomputable def circleHomeo : OMA.S_mo_278462.Circle ≃ₜ AddCircle (1 : ℝ) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a : I ≃ₜ Set.Icc (0 : ℝ) (0+1) := Homeomorph.setCongr (by rw [zero_add])
  let R := AddCircle.EndpointIdent (1 : ℝ) 0
  have h01 : Quot.mk R (a 0) = Quot.mk R (a 1) := by
    have h := Quot.sound (AddCircle.EndpointIdent.mk (p := (1 : ℝ)) (a := 0))
    convert h using 2 <;> apply Subtype.ext
    · rfl
    · change (1 : ℝ) = 0 + 1
      simp
  have hforward : ∀ s t : I, (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) →
      Quot.mk R (a s) = Quot.mk R (a t) := by
    rintro s t ⟨rfl | rfl, rfl | rfl⟩
    exacts [rfl, h01, h01.symm, rfl]
  have hback : ∀ s t, R s t → (Quot.mk _ (a.symm s) : OMA.S_mo_278462.Circle) = Quot.mk _ (a.symm t) := by
    rintro _ _ ⟨⟩
    apply Quot.sound
    exact ⟨Or.inl (Subtype.ext rfl), Or.inr (Subtype.ext (zero_add _))⟩
  let e : OMA.S_mo_278462.Circle ≃ₜ Quot R :=
    { toFun := Quot.lift (fun t => Quot.mk R (a t)) hforward
      invFun := Quot.lift (fun t => Quot.mk _ (a.symm t)) hback
      left_inv := Quot.ind fun t => congrArg (Quot.mk _) (a.symm_apply_apply t)
      right_inv := Quot.ind fun t => congrArg (Quot.mk _) (a.apply_symm_apply t)
      continuous_toFun := continuous_quot_lift hforward (continuous_quot_mk.comp a.continuous)
      continuous_invFun := continuous_quot_lift hback (continuous_quot_mk.comp a.symm.continuous) }
  exact e.trans (AddCircle.homeoIccQuot (1 : ℝ) 0).symm

private theorem circleHomeo_base : circleHomeo circleBase = 0 := by
  change ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
  simp

private theorem circlePiTwo : Subsingleton (HomotopyGroup.Pi 2 OMA.S_mo_278462.Circle circleBase) := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h0 (t : I) : (0 : I) ≤ t := t.property.1
  have h1 (t : I) : t ≤ (1 : I) := t.property.2
  have hzero : (0 : I^Fin 2) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  have hn (g : ↥(GenLoop (Fin 2) OMA.S_mo_278462.Circle circleBase)) : GenLoop.Homotopic g GenLoop.const := by
    let P : C(I × (I^Fin 2), AddCircle (1 : ℝ)) :=
      ⟨fun (s, u) => circleHomeo (g (fun i => min (u i) s)), by fun_prop⟩
    have hP0 (u : I^Fin 2) : P (0, u) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      change circleHomeo (g (fun i => min (u i) 0)) = _
      rw [show (fun i => min (u i) (0 : I)) = 0 from funext fun i => min_eq_right (h0 (u i)),
        GenLoop.boundary g _ hzero, circleHomeo_base]
      simp
    let F := cov.liftHomotopy P (ContinuousMap.const _ (0 : ℝ)) hP0
    let L : C(I^Fin 2, ℝ) := F.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
    have hL (u : I^Fin 2) : (L u : AddCircle (1 : ℝ)) = circleHomeo (g u) := by
      have h := congr_fun (cov.liftHomotopy_lifts P (ContinuousMap.const _ (0 : ℝ)) hP0) (1, u)
      change (L u : AddCircle (1 : ℝ)) = P (1, u) at h
      change (L u : AddCircle (1 : ℝ)) = circleHomeo (g (fun i => min (u i) 1)) at h
      rw [show (fun i => min (u i) (1 : I)) = u from funext fun i =>
        min_eq_left (show u i ≤ (1 : I) from (u i).property.2)] at h
      exact h
    have hL0 : L 0 = 0 := by
      have h := cov.const_of_comp (g := fun s : I => F (s, 0))
        (F.continuous.comp (continuous_id.prodMk continuous_const)) (fun s t => by
          change ((F (s, 0) : ℝ) : AddCircle (1 : ℝ)) = (F (t, 0) : ℝ)
          have hs := congr_fun (cov.liftHomotopy_lifts P (ContinuousMap.const _ (0 : ℝ)) hP0) (s, 0)
          have ht := congr_fun (cov.liftHomotopy_lifts P (ContinuousMap.const _ (0 : ℝ)) hP0) (t, 0)
          rw [show ((F (s, 0) : ℝ) : AddCircle (1 : ℝ)) = P (s, 0) from hs,
            show ((F (t, 0) : ℝ) : AddCircle (1 : ℝ)) = P (t, 0) from ht]
          change circleHomeo (g (fun _ => min 0 s)) = circleHomeo (g (fun _ => min 0 t))
          rw [min_eq_left (h0 s), min_eq_left (h0 t)]) (1 : I) 0
      exact h.trans (cov.liftHomotopy_zero P (ContinuousMap.const _ (0 : ℝ)) hP0 0)
    have hLboundary (u : I^Fin 2) (hu : u ∈ Cube.boundary (Fin 2)) : L u = 0 := by
      obtain ⟨j, hj⟩ := hu
      let V (s : I) (i : Fin 2) : I := if i = j then u i else min (u i) s
      have hV : Continuous V := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp only [V, hij, if_true, if_false] <;> fun_prop
      have hVb (s : I) : V s ∈ Cube.boundary (Fin 2) := ⟨j, by simpa only [V, if_true] using hj⟩
      have hV1 : V 1 = u := by
        funext i
        simp only [V, min_eq_left (h1 (u i)), ite_self]
      have hV0 (i : Fin 2) (hi : i ≠ j) : V 0 i = 0 := by
        simp only [V, if_neg hi, min_eq_right (h0 (u i))]
      obtain ⟨i, hi⟩ := exists_ne j
      let W (s : I) (m : Fin 2) : I := min (V 0 m) s
      have hW : Continuous W := by fun_prop
      have hWb (s : I) : W s ∈ Cube.boundary (Fin 2) := by
        exact ⟨i, Or.inl (by change min (V 0 i) s = 0; rw [hV0 i hi, min_eq_left (h0 s)])⟩
      have hW1 : W 1 = V 0 := funext fun m => min_eq_left (h1 (V 0 m))
      have hW0 : W 0 = 0 := funext fun m => min_eq_right (h0 (V 0 m))
      have hconst (A : I → I^Fin 2) (hA : Continuous A)
          (hAb : ∀ s, A s ∈ Cube.boundary (Fin 2)) : L (A 1) = L (A 0) :=
        cov.const_of_comp (L.continuous.comp hA) (fun s t => by
          change (L (A s) : AddCircle (1 : ℝ)) = (L (A t) : AddCircle (1 : ℝ))
          rw [hL, hL, GenLoop.boundary g _ (hAb s), GenLoop.boundary g _ (hAb t)]) 1 0
      rw [← hV1, hconst V hV hVb, ← hW1, hconst W hW hWb, hW0, hL0]
    refine ⟨{ toFun := fun (s, u) => circleHomeo.symm (((1 - (s : ℝ)) * L u : ℝ) : AddCircle (1 : ℝ))
              continuous_toFun := circleHomeo.symm.continuous.comp ((AddCircle.continuous_mk' _).comp (by fun_prop))
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro u
      change circleHomeo.symm (((1 - (0 : ℝ)) * L u : ℝ) : AddCircle (1 : ℝ)) = g u
      rw [sub_zero, one_mul, hL, circleHomeo.symm_apply_apply]
    · intro u
      change circleHomeo.symm (((1 - (1 : ℝ)) * L u : ℝ) : AddCircle (1 : ℝ)) = circleBase
      rw [sub_self, zero_mul, ← show circleHomeo circleBase = ((0 : ℝ) : AddCircle (1 : ℝ)) from circleHomeo_base,
        circleHomeo.symm_apply_apply]
    · intro s u hu
      change circleHomeo.symm (((1 - (s : ℝ)) * L u : ℝ) : AddCircle (1 : ℝ)) = g u
      rw [hLboundary u hu, mul_zero, GenLoop.boundary g _ hu,
        ← show circleHomeo circleBase = ((0 : ℝ) : AddCircle (1 : ℝ)) from circleHomeo_base,
        circleHomeo.symm_apply_apply]
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((hn a).trans (hn b).symm)

private noncomputable def loopPiShift (m n : ℕ) {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyGroup.Pi m (↥(GenLoop (Fin n) X x)) GenLoop.const ≃ HomotopyGroup.Pi (m+n) X x :=
  let h := (GenLoop.genLoopGenLoopEquiv (M := Fin m) (N := Fin n) x).trans
    (GenLoop.congr x finSumFinEquiv)
  Quotient.congr h.toEquiv fun a b => ⟨fun H => genLoop_joined_iff.mp
    ((genLoop_joined_iff.mpr H).map h.continuous), fun H => genLoop_joined_iff.mp
    (by
      change GenLoop.Homotopic (h a) (h b) at H
      simpa only [h.symm_apply_apply] using (genLoop_joined_iff.mpr H).map h.symm.continuous)⟩

private theorem piOne_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (g : HomotopyGroup.Pi 1 X x) :
    HomotopyGroup.pi1EquivFundamentalGroup (homotopyPiMap 1 f hf g) =
      FundamentalGroup.mapOfEq f hf (HomotopyGroup.pi1EquivFundamentalGroup g) := by
  induction g using Quotient.inductionOn with
  | _ p =>
    rw [FundamentalGroup.mapOfEq_apply]
    rfl

private theorem fiberFGNontrivial {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    [Subsingleton (HomotopyGroup.Pi 2 X x)] [Nontrivial (HomotopyGroup.Pi 2 Y y)] :
    Nontrivial (FundamentalGroup (HomotopyFiber f y) (fiberBase hf)) := by
  haveI : Subsingleton (FundamentalGroup (↥(GenLoop (Fin 1) X x)) GenLoop.const) :=
    (loopPi 1 x).symm.injective.subsingleton
  haveI : Nontrivial (FundamentalGroup (↥(GenLoop (Fin 1) Y y)) GenLoop.const) :=
    (loopPi 1 y).injective.nontrivial
  obtain ⟨pclass, hpclass⟩ := exists_ne (1 : FundamentalGroup (↥(GenLoop (Fin 1) Y y)) GenLoop.const)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective pclass
  let h := loopFiberHomeo (N := Fin 1) hf
  let z := insertFiberLoop (mapLoop_const (N := Fin 1) f hf) p
  have hn : ¬ Joined z (fiberBase (mapLoop_const (N := Fin 1) f hf)) := fun H =>
    hpclass (Path.Homotopic.Quotient.eq.mpr (fiberLoop_detect (mapLoop_const f hf) p H))
  suffices Nontrivial (HomotopyGroup.Pi 1 (HomotopyFiber f y) (fiberBase hf)) from
    (HomotopyGroup.pi1EquivFundamentalGroup (x := fiberBase hf)).injective.nontrivial
  refine ⟨⟨Quotient.mk _ (h.symm z), Quotient.mk _ GenLoop.const, ?_⟩⟩
  intro heq
  apply hn
  have hj := (genLoop_joined_iff.mpr (Quotient.exact heq)).map h.continuous
  simpa only [h.apply_symm_apply, h, loopFiberHomeo_const] using hj

private theorem fiberFGSubsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (hinj : Function.Injective (FundamentalGroup.mapOfEq f hf))
    [Subsingleton (HomotopyGroup.Pi 2 Y y)] :
    Subsingleton (FundamentalGroup (HomotopyFiber f y) (fiberBase hf)) := by
  haveI : Subsingleton (FundamentalGroup (↥(GenLoop (Fin 1) Y y)) GenLoop.const) :=
    (loopPi 1 y).symm.injective.subsingleton
  let h := loopFiberHomeo (N := Fin 1) hf
  have hj (a : ↥(GenLoop (Fin 1) (HomotopyFiber f y) (fiberBase hf))) :
      Joined (h a) (fiberBase (mapLoop_const (N := Fin 1) f hf)) := by
    apply fiberJoinBase (mapLoop f hf) (mapLoop_const f hf)
    let z := h a
    have hz : Joined (mapLoop f hf (fiberProj z)) GenLoop.const :=
      ⟨⟨z.val.2, z.property.1, z.property.2⟩⟩
    have hmap : homotopyPiMap 1 f hf (Quotient.mk _ (fiberProj z)) =
        homotopyPiMap 1 f hf (Quotient.mk _ GenLoop.const) := by
      change Quotient.mk _ (mapLoop f hf (fiberProj z)) = Quotient.mk _ (mapLoop f hf GenLoop.const)
      rw [mapLoop_const]
      exact Quotient.sound (genLoop_joined_iff.mp hz)
    let pa : HomotopyGroup.Pi 1 X x := Quotient.mk _ (fiberProj z)
    let pb : HomotopyGroup.Pi 1 X x := Quotient.mk _ GenLoop.const
    have hq : HomotopyGroup.pi1EquivFundamentalGroup pa = HomotopyGroup.pi1EquivFundamentalGroup pb := by
      apply hinj
      rw [← piOne_natural f hf pa, ← piOne_natural f hf pb]
      exact congrArg HomotopyGroup.pi1EquivFundamentalGroup hmap
    exact genLoop_joined_iff.mpr (Quotient.exact (HomotopyGroup.pi1EquivFundamentalGroup.injective hq))
  have hnull (a : ↥(GenLoop (Fin 1) (HomotopyFiber f y) (fiberBase hf))) :
      GenLoop.Homotopic a GenLoop.const := by
    have hbase : h GenLoop.const = fiberBase (mapLoop_const (N := Fin 1) f hf) := loopFiberHomeo_const hf
    have ha := hj a
    rw [← hbase] at ha
    exact genLoop_joined_iff.mp (by simpa only [h.symm_apply_apply] using ha.map h.symm.continuous)
  haveI : Subsingleton (HomotopyGroup.Pi 1 (HomotopyFiber f y) (fiberBase hf)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ((hnull p).trans (hnull q).symm)⟩
  exact HomotopyGroup.pi1EquivFundamentalGroup.symm.injective.subsingleton

private theorem fiberJoinedBaseOfSurjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (hsurj : Function.Surjective (FundamentalGroup.mapOfEq f hf))
    (z : HomotopyFiber f y) (hz : Joined (fiberProj z) x) : Joined z (fiberBase hf) := by
  obtain ⟨p, hp⟩ := fiberJoinInsert f hf z hz
  obtain ⟨qclass, hqclass⟩ := hsurj (Path.Homotopic.Quotient.mk p)
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective qclass
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq] at hqclass
  exact hp.trans ((insertFiberLoop_joined hf hqclass.symm).trans (fiberJoinMappedLoop f hf q))

private theorem loopMapBijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (h : Function.Bijective (homotopyPiMap 3 f hf)) :
    Function.Bijective (FundamentalGroup.mapOfEq (mapLoop (N := Fin 2) f hf) (mapLoop_const f hf)) := by
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := (loopPi 2 x).surjective a
    obtain ⟨b', rfl⟩ := (loopPi 2 x).surjective b
    simp only [← loopPi_natural] at hab
    exact congrArg (loopPi 2 x) (h.1 ((loopPi 2 y).injective hab))
  · intro b
    obtain ⟨b', rfl⟩ := (loopPi 2 y).surjective b
    obtain ⟨a', rfl⟩ := h.2 b'
    exact ⟨loopPi 2 x a', (loopPi_natural 2 f hf a').symm⟩

private theorem noEquivOfFG {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) [Nontrivial (FundamentalGroup X x)] [Subsingleton (FundamentalGroup Y y)]
    (hj : ∀ z : X, Joined z x) : ¬ Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  rintro ⟨e⟩
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have hp : Joined (e.toFun x) y :=
    ((hj (e.invFun y)).symm.map e.toFun.continuous).trans ⟨e.right_inv.some.evalAt y⟩
  obtain ⟨p⟩ := hp
  haveI : Subsingleton (FundamentalGroup Y (e.toFun x)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective.subsingleton
  obtain ⟨a, b, hab⟩ := exists_pair_ne (FundamentalGroup X x)
  apply hab
  apply E.functor.map_injective
  exact Subsingleton.elim (α := FundamentalGroup Y (e.toFun x)) _ _

private def sphereGenerator : ↥(GenLoop (Fin 3) SphereThree sphereBase) :=
  ⟨cubeToSphere, fun _ hx => cubeToSphere_boundary hx⟩

private def sphereGeneratorClass : HomotopyGroup.Pi 3 SphereThree sphereBase :=
  Quotient.mk _ sphereGenerator

noncomputable section

open scoped OnePoint
open Set Metric MeasureTheory

/- Realize the cube quotient as a sphere in the quaternions. -/

private abbrev CubeInterior (N : Type*) := ↥(Cube.boundary N)ᶜ

private theorem isClosed_cubeBoundary (N : Type*) [Finite N] : IsClosed (Cube.boundary N) := by
  classical
  have h : Cube.boundary N = ⋃ i : N, (fun v : I^N => v i) ⁻¹' ({0, 1} : Set I) := by
    ext v
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite (fun i =>
    ((Set.finite_singleton (1 : I)).insert 0).isClosed.preimage (continuous_apply i))

private noncomputable def cubeCollapse (N : Type*) (v : I^N) : OnePoint (CubeInterior N) := by
  classical
  exact if h : v ∈ (Cube.boundary N)ᶜ then ((⟨v, h⟩ : CubeInterior N) : OnePoint (CubeInterior N))
    else ∞

private theorem cubeCollapse_continuous (N : Type*) [Finite N] : Continuous (cubeCollapse N) := by
  classical
  rw [continuous_def]
  intro s hs
  let T := (((↑) : CubeInterior N → OnePoint (CubeInterior N)) ⁻¹' s)
  have hcoe := (OnePoint.isOpen_def.mp hs).2
  by_cases hinf : (∞ : OnePoint (CubeInterior N)) ∈ s
  · have hcompact := ((OnePoint.isOpen_def.mp hs).1 hinf).image continuous_subtype_val
    have heq : cubeCollapse N ⁻¹' s = (Subtype.val '' Tᶜ)ᶜ := by
      ext v
      by_cases hv : v ∈ (Cube.boundary N)ᶜ
      · simp [cubeCollapse, hv, T]
        exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
      · simp [cubeCollapse, hv, T, hinf]
    rw [heq]
    exact hcompact.isClosed.isOpen_compl
  · have heq : cubeCollapse N ⁻¹' s = Subtype.val '' T := by
      ext v
      by_cases hv : v ∈ (Cube.boundary N)ᶜ
      · simp [cubeCollapse, hv, T]
        exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
      · simp [cubeCollapse, hv, T, hinf]
        exact fun x => (hv x).elim
    rw [heq]
    exact (isClosed_cubeBoundary N).isOpen_compl.isOpenMap_subtype_val T hcoe

private noncomputable def sphereThreeOnePoint : SphereThree ≃ₜ OnePoint (CubeInterior (Fin 3)) := by
  classical
  have h : ∀ s t : I^Fin 3, s ∈ Cube.boundary (Fin 3) ∧ t ∈ Cube.boundary (Fin 3) →
      cubeCollapse (Fin 3) s = cubeCollapse (Fin 3) t := by
    intro s t hst
    simp [cubeCollapse, hst.1, hst.2]
  let f : C(SphereThree, OnePoint (CubeInterior (Fin 3))) :=
    ⟨Quot.lift _ h, continuous_quot_lift h (cubeCollapse_continuous _)⟩
  have hfst : f sphereBase = ∞ := by
    change cubeCollapse _ 0 = _
    have hb : (0 : I^Fin 3) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
    simp [cubeCollapse, hb]
  have hbij : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quot.ind with
      | _ s =>
        induction b using Quot.ind with
        | _ t =>
          change cubeCollapse _ s = cubeCollapse _ t → _
          by_cases hs : s ∈ Cube.boundary (Fin 3) <;> by_cases ht : t ∈ Cube.boundary (Fin 3)
          · exact fun _ => Quot.sound ⟨hs, ht⟩
          · simp [cubeCollapse, hs, ht]
          · simp [cubeCollapse, hs, ht]
          · intro hst
            simp only [cubeCollapse, Set.mem_compl_iff, hs, ht, not_false_eq_true, dif_pos,
              OnePoint.coe_eq_coe] at hst
            exact congrArg (Quot.mk _) (congrArg Subtype.val hst)
    · intro a
      induction a using OnePoint.rec with
      | infty => exact ⟨sphereBase, hfst⟩
      | coe v =>
        refine ⟨cubeToSphere v, ?_⟩
        change cubeCollapse (Fin 3) v.val = _
        rw [cubeCollapse, dif_pos v.property]
  letI : CompactSpace SphereThree :=
    (show IsQuotientMap cubeToSphere from isQuotientMap_quot_mk).surjective.compactSpace
      cubeToSphere.continuous
  letI : LocallyCompactSpace (CubeInterior (Fin 3)) :=
    (isClosed_cubeBoundary (Fin 3)).isOpen_compl.locallyCompactSpace
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) f.continuous

private noncomputable def openIntervalReal : Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ := by
  let a : ℝ ≃o ℝ := (OrderIso.addRight (-(1 / 2 : ℝ))).trans (OrderIso.mulLeft₀ Real.pi Real.pi_pos)
  have h : a '' Set.Ioo 0 1 = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [a.image_Ioo]
    have h₀ : a 0 = -(Real.pi / 2) := by
      change Real.pi * (0 + -(1 / 2)) = _
      ring
    have h₁ : a 1 = Real.pi / 2 := by
      change Real.pi * (1 + -(1 / 2)) = _
      ring
    rw [h₀, h₁]
  exact (a.toHomeomorph.isEmbedding.homeomorphImage _).trans
    ((Homeomorph.setCongr h).trans Real.tanOrderIso.toHomeomorph)

private noncomputable def cubeInteriorReal (N : Type*) : CubeInterior N ≃ₜ (N → ℝ) := by
  have h (v : CubeInterior N) (i : N) : (v.val i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨h₀, h₁⟩ := (v.val i).property
    refine ⟨lt_of_le_of_ne h₀ (fun h => v.property ⟨i, Or.inl (Subtype.ext h.symm)⟩),
      lt_of_le_of_ne h₁ (fun h => v.property ⟨i, Or.inr (Subtype.ext h)⟩)⟩
  let f (v : CubeInterior N) (i : N) : Set.Ioo (0 : ℝ) 1 := ⟨(v.val i : ℝ), h v i⟩
  let g (v : N → Set.Ioo (0 : ℝ) 1) : CubeInterior N :=
    ⟨fun i => ⟨v i, (v i).property.1.le, (v i).property.2.le⟩, by
      rintro ⟨i, h₀ | h₁⟩
      · exact (v i).property.1.ne' (congrArg Subtype.val h₀)
      · exact (v i).property.2.ne (congrArg Subtype.val h₁)⟩
  let e : CubeInterior N ≃ₜ (N → Set.Ioo (0 : ℝ) 1) :=
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply continuous_pi
        intro i
        exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  exact e.trans (Homeomorph.piCongrRight fun _ => openIntervalReal)

private noncomputable def sphereThreeStandard :
    SphereThree ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereThreeOnePoint.trans ((cubeInteriorReal (Fin 3)).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (V := Fin 3 → ℝ) (by simp)))

open Set Metric

private abbrev CenteredCube := Fin 3 → ℝ

private noncomputable def normalizeCube (x : CenteredCube) : I^Fin 3 :=
  fun i => ⟨max 0 (min 1 ((x i + 1) / 2)), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

private theorem normalizeCube_continuous : Continuous normalizeCube := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min (((continuous_apply i).add continuous_const).div_const _))

private def centerCube (x : I^Fin 3) : CenteredCube := fun i => 2 * (x i : ℝ) - 1

private theorem centerCube_continuous : Continuous centerCube := by
  apply continuous_pi
  intro i
  exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

private theorem normalizeCube_centerCube (x : I^Fin 3) : normalizeCube (centerCube x) = x := by
  ext i
  change max 0 (min 1 ((2 * (x i : ℝ) - 1 + 1) / 2)) = (x i : ℝ)
  rw [show (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ) by ring,
    min_eq_right (x i).property.2, max_eq_right (x i).property.1]

private theorem centerCube_closedBall (x : I^Fin 3) : centerCube x ∈ closedBall 0 1 := by
  rw [closedBall_pi _ zero_le_one]
  intro i _
  change dist (2 * (x i : ℝ) - 1) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_le]
  exact ⟨by linarith [(x i).property.1], by linarith [(x i).property.2]⟩

private theorem normalizeCube_val {x : CenteredCube} (hx : x ∈ closedBall 0 1) (i : Fin 3) :
    (normalizeCube x i : ℝ) = (x i + 1) / 2 := by
  rw [closedBall_pi _ zero_le_one] at hx
  have hi := hx i (mem_univ i)
  change dist (x i) 0 ≤ 1 at hi
  rw [Real.dist_eq, sub_zero, abs_le] at hi
  change max 0 (min 1 ((x i + 1) / 2)) = (x i + 1) / 2
  rw [min_eq_right (by linarith [hi.2] : (x i + 1) / 2 ≤ 1),
    max_eq_right (by linarith [hi.1] : 0 ≤ (x i + 1) / 2)]

private theorem centerCube_mem_ball (x : CubeInterior (Fin 3)) : centerCube x.val ∈ ball 0 1 := by
  rw [ball_pi _ zero_lt_one]
  intro i _
  change dist (2 * (x.val i : ℝ) - 1) 0 < 1
  rw [Real.dist_eq, sub_zero, abs_lt]
  have h₀ : (0 : ℝ) < (x.val i : ℝ) :=
    lt_of_le_of_ne (x.val i).property.1 (fun h => x.property ⟨i, Or.inl (Subtype.ext h.symm)⟩)
  have h₁ : (x.val i : ℝ) < 1 :=
    lt_of_le_of_ne (x.val i).property.2 (fun h => x.property ⟨i, Or.inr (Subtype.ext h)⟩)
  constructor <;> linarith

/- Use a regular value of a smooth approximation to the cubical coordinates. -/

private theorem regularValues_dense (f : CenteredCube → CenteredCube) (hf : Differentiable ℝ f) :
    Dense (f '' {x | LinearMap.det (fderiv ℝ f x).toLinearMap = 0})ᶜ := by
  let S := {x | LinearMap.det (fderiv ℝ f x).toLinearMap = 0}
  have hz : volume (f '' S) = 0 := by
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx)
  rw [dense_iff_inter_open]
  intro U hU hUn
  by_contra he
  have hsub : U ⊆ f '' S := by
    intro x hx
    by_contra h
    exact he ⟨x, hx, h⟩
  exact (hU.measure_ne_zero volume hUn) (measure_mono_null hsub hz)

private noncomputable def cubeChart : C(CenteredCube, SphereThree) :=
  cubeToSphere.comp ⟨normalizeCube, normalizeCube_continuous⟩

private theorem centerCube_norm_le (x : I^Fin 3) : ‖centerCube x‖ ≤ 1 := by
  simpa [mem_closedBall, dist_zero_right] using centerCube_closedBall x

private theorem centerCube_norm_eq {x : I^Fin 3} (hx : x ∈ Cube.boundary (Fin 3)) :
    ‖centerCube x‖ = 1 := by
  obtain ⟨i, hi | hi⟩ := hx
  all_goals
    apply le_antisymm (centerCube_norm_le x)
    have h := norm_le_pi_norm (centerCube x) i
    norm_num [centerCube, hi] at h
    exact h

private theorem cubeChart_of_norm_ge {x : CenteredCube} (hx : 1 ≤ ‖x‖) :
    cubeChart x = sphereBase := by
  apply cubeToSphere_boundary
  by_contra h
  have hh (i : Fin 3) : (0 : I) < normalizeCube x i ∧ normalizeCube x i < 1 := by
    exact ⟨lt_of_le_of_ne (normalizeCube x i).property.1
      (fun he => h ⟨i, Or.inl he.symm⟩),
      lt_of_le_of_ne (normalizeCube x i).property.2 (fun he => h ⟨i, Or.inr he⟩)⟩
  have hxcoord (i : Fin 3) : dist (x i) 0 < 1 := by
    have h₀ : (0 : ℝ) < max 0 (min 1 ((x i + 1) / 2)) := (hh i).1
    have h₁ : max 0 (min 1 ((x i + 1) / 2)) < (1 : ℝ) := (hh i).2
    have hmin : (0 : ℝ) < min 1 ((x i + 1) / 2) := by
      rcases (lt_max_iff.mp h₀) with h | h
      · exact (lt_irrefl _ h).elim
      · exact h
    have h₂ : (0 : ℝ) < (x i + 1) / 2 := hmin.trans_le (min_le_right _ _)
    have h₃ : (x i + 1) / 2 < (1 : ℝ) := by
      rcases min_lt_iff.mp (lt_of_le_of_lt (le_max_right _ _) h₁ :
          min 1 ((x i + 1) / 2) < 1) with h | h
      · exact (lt_irrefl _ h).elim
      · exact h
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have hb : x ∈ ball (0 : CenteredCube) 1 := by
    rw [ball_pi _ zero_lt_one]
    exact fun i _ => hxcoord i
  exact (not_lt_of_ge hx) (by simpa [mem_ball, dist_zero_right] using hb)

private theorem cubeChart_centerCube (x : I^Fin 3) : cubeChart (centerCube x) = cubeToSphere x := by
  change cubeToSphere (normalizeCube (centerCube x)) = cubeToSphere x
  rw [normalizeCube_centerCube]

private theorem centerCube_normalizeCube {x : CenteredCube} (hx : ‖x‖ ≤ 1) :
    centerCube (normalizeCube x) = x := by
  funext i
  change 2 * (normalizeCube x i : ℝ) - 1 = x i
  rw [normalizeCube_val (by simpa [mem_closedBall, dist_zero_right] using hx)]
  ring

private def quotientCoordinate {X : Type*} [TopologicalSpace X]
    (f : C(I^Fin 3, X)) (c : X) (hf : ∀ x ∈ Cube.boundary (Fin 3), f x = c) :
    C(SphereThree, X) :=
  ⟨Quot.lift f (fun s t h => (hf s h.1).trans (hf t h.2).symm),
    continuous_quot_lift _ f.continuous⟩

private noncomputable def cubeDepth : C(SphereThree, ℝ) :=
  quotientCoordinate ⟨fun x => 1 - ‖centerCube x‖, continuous_const.sub
    centerCube_continuous.norm⟩ 0 (fun _ h => sub_eq_zero.mpr (centerCube_norm_eq h).symm)

private noncomputable def cubeCoordinates : C(SphereThree, CenteredCube) :=
  quotientCoordinate ⟨fun x => min 1 (4 * (1 - ‖centerCube x‖)) • centerCube x,
    (continuous_const.min (continuous_const.mul
      (continuous_const.sub centerCube_continuous.norm))).smul centerCube_continuous⟩ 0 (by
    intro x hx
    change min 1 (4 * (1 - ‖centerCube x‖)) • centerCube x = 0
    rw [centerCube_norm_eq hx]
    simp)

private theorem cubeCoordinates_apply {x : I^Fin 3} (h : 1/4 ≤ cubeDepth (cubeToSphere x)) :
    cubeCoordinates (cubeToSphere x) = centerCube x := by
  change 1/4 ≤ 1 - ‖centerCube x‖ at h
  change min 1 (4 * (1 - ‖centerCube x‖)) • centerCube x = centerCube x
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 4 * (1 - ‖centerCube x‖)), one_smul]

/- Collapse the complement of a small target ball by a based homotopy. -/

private noncomputable def pinchRepresentative (a : CenteredCube) (r : ℝ) (s : I) (x : I^Fin 3) :
    SphereThree := cubeChart ((1 - s.val + s.val * r)⁻¹ • (centerCube x - s.val • a))

private theorem pinch_scale_pos {r : ℝ} (hr : 0 < r) (s : I) : 0 < 1 - s.val + s.val * r := by
  by_cases hs : s.val = 0
  · simp [hs]
  · have h₁ : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
    have h₂ : 0 < s.val * r := mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) hr
    linarith

private theorem cubeChart_smul_of_le {r : ℝ} (hr : 0 < r) {x : CenteredCube} (hx : r ≤ ‖x‖) :
    cubeChart (r⁻¹ • x) = sphereBase := by
  apply cubeChart_of_norm_ge
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  simpa only [div_eq_inv_mul] using (one_le_div hr).mpr hx

private theorem pinchRepresentative_boundary {a : CenteredCube} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) (s : I) (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) :
    pinchRepresentative a r s x = sphereBase := by
  apply cubeChart_smul_of_le (pinch_scale_pos hr s)
  have h := norm_sub_norm_le (centerCube x) (s.val • a)
  rw [centerCube_norm_eq hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1] at h
  have hs := mul_le_mul_of_nonneg_left ha s.property.1
  linarith

private noncomputable def spherePinch {a : CenteredCube} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) : C(I × SphereThree, SphereThree) :=
  ⟨fun p => quotientCoordinate
      ⟨pinchRepresentative a r p.1, cubeChart.continuous.comp (by
        exact (continuous_const (y := (1 - p.1.val + p.1.val * r)⁻¹)).smul
          (centerCube_continuous.sub continuous_const))⟩
      sphereBase (pinchRepresentative_boundary hr ha p.1) p.2,
    (show IsQuotientMap cubeToSphere from isQuotientMap_quot_mk).continuous_lift_prod_right (by
      change Continuous (fun p : I × (I^Fin 3) => pinchRepresentative a r p.1 p.2)
      refine cubeChart.continuous.comp ?_
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul_const r)).inv₀
        (fun p => (pinch_scale_pos hr p.1).ne') |>.smul
        ((centerCube_continuous.comp continuous_snd).sub
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)))⟩

private theorem spherePinch_boundary {a : CenteredCube} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) (s : I) : spherePinch hr ha (s, sphereBase) = sphereBase :=
  pinchRepresentative_boundary hr ha s 0 ⟨0, Or.inl rfl⟩

private theorem spherePinch_zero {a : CenteredCube} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) (y : SphereThree) : spherePinch hr ha (0, y) = y := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep y
  change cubeChart ((1 - (0 : ℝ) + 0 * r)⁻¹ • (centerCube x - (0 : ℝ) • a)) = cubeToSphere x
  simp [cubeChart_centerCube]

private theorem spherePinch_one {a : CenteredCube} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) (x : I^Fin 3) :
    spherePinch hr ha (1, cubeToSphere x) = cubeChart (r⁻¹ • (centerCube x - a)) := by
  change cubeChart ((1 - (1 : ℝ) + 1 * r)⁻¹ • (centerCube x - (1 : ℝ) • a)) = _
  simp

private theorem smoothLocalChart {g : CenteredCube → CenteredCube} {x : CenteredCube}
    (hg : ContDiff ℝ 1 g) (hx : LinearMap.det (fderiv ℝ g x).toLinearMap ≠ 0) :
    ∃ e : OpenPartialHomeomorph CenteredCube CenteredCube, x ∈ e.source ∧ (e : _ → _) = g := by
  let e := ((fderiv ℝ g x).toLinearMap.equivOfDetNeZero hx).toContinuousLinearEquiv
  have h : HasStrictFDerivAt g (e : CenteredCube →L[ℝ] CenteredCube) x :=
    hg.hasStrictFDerivAt (by norm_num)
  exact ⟨h.toOpenPartialHomeomorph g, h.mem_toOpenPartialHomeomorph_source, rfl⟩

private theorem finiteRegularFiber {g : CenteredCube → CenteredCube} {a : CenteredCube}
    {s : Set CenteredCube} (hs : IsCompact s) (hg : ContDiff ℝ 1 g)
    (ha : ∀ x ∈ s, g x = a → LinearMap.det (fderiv ℝ g x).toLinearMap ≠ 0) :
    (s ∩ g ⁻¹' {a}).Finite := by
  let S := s ∩ g ⁻¹' {a}
  have hS : IsCompact S := hs.inter_right (isClosed_singleton.preimage hg.continuous)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : DiscreteTopology S := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    have hx : g x.val = a := x.property.2
    obtain ⟨e, he, heq⟩ := smoothLocalChart hg (ha x.val x.property.1 hx)
    change IsOpen[TopologicalSpace.induced Subtype.val _] {x}
    refine isOpen_induced_iff.mpr ⟨e.source, e.open_source, ?_⟩
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      apply e.injOn hy he
      rw [heq, show g y.val = a from y.property.2, hx]
    · rintro rfl
      exact he
  have h : (univ : Set S).Finite := isCompact_univ.finite_of_discrete
  simpa only [image_univ, Subtype.range_coe] using h.image ((↑) : S → CenteredCube)

private noncomputable def cubeSmoothPatch (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    (g : CenteredCube → CenteredCube) (a : CenteredCube) (r : ℝ) (p : I × (I^Fin 3)) : SphereThree :=
  if 1/4 ≤ cubeDepth (f p.2) then
    cubeChart (r⁻¹ • ((1 - p.1.val) • cubeCoordinates (f p.2) + p.1.val • g (centerCube p.2) - a))
  else sphereBase

private theorem cubeSmoothPatch_continuous (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    {g : CenteredCube → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f (normalizeCube x))) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    Continuous (cubeSmoothPatch f g a r) := by
  let depth : I × (I^Fin 3) → ℝ := fun p => cubeDepth (f p.2)
  have hdepth : Continuous depth := cubeDepth.continuous.comp (f.val.continuous.comp continuous_snd)
  letI (p : I × (I^Fin 3)) : Decidable (p ∈ {p : I × (I^Fin 3) | 1/4 ≤ cubeDepth (f p.2)}) :=
    inferInstanceAs (Decidable (1/4 ≤ cubeDepth (f p.2)))
  change Continuous ({p : I × (I^Fin 3) | 1/4 ≤ cubeDepth (f p.2)}.piecewise _ _)
  refine Continuous.piecewise ?_ ?_ continuous_const
  · intro p hp
    have hd : depth p = 1/4 := by
      have h := hdepth.frontier_preimage_subset (Ici (1/4)) hp
      simpa [frontier_Ici] using h
    obtain ⟨u, hu⟩ := Quot.exists_rep (f p.2)
    change cubeToSphere u = f p.2 at hu
    have hc : cubeCoordinates (f p.2) = centerCube u := by
      rw [← hu]
      apply cubeCoordinates_apply
      rw [hu]
      exact le_of_eq hd.symm
    have hnorm : ‖centerCube u‖ = 3/4 := by
      change cubeDepth (f p.2) = 1/4 at hd
      rw [← hu] at hd
      change 1 - ‖centerCube u‖ = 1/4 at hd
      linarith
    have happrox' := happrox (centerCube p.2)
    rw [normalizeCube_centerCube, hc, dist_eq_norm] at happrox'
    change cubeChart (r⁻¹ • ((1 - p.1.val) • cubeCoordinates (f p.2) +
      p.1.val • g (centerCube p.2) - a)) = sphereBase
    rw [hc]
    apply cubeChart_smul_of_le hr
    let δ := p.1.val • (g (centerCube p.2) - centerCube u)
    have hδ : ‖δ‖ < 1/8 := by
      rw [show δ = p.1.val • (g (centerCube p.2) - centerCube u) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans_lt happrox'
    have hw : (1 - p.1.val) • centerCube u + p.1.val • g (centerCube p.2) = centerCube u + δ := by
      dsimp [δ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hw, add_sub_assoc]
    have h₁ := norm_sub_le δ a
    have h₂ := norm_add_le (centerCube u + (δ - a)) (-(δ - a))
    rw [add_neg_cancel_right, norm_neg, hnorm] at h₂
    linarith
  · have hc : Continuous (fun p : I × (I^Fin 3) => cubeCoordinates (f p.2)) :=
      cubeCoordinates.continuous.comp (f.val.continuous.comp continuous_snd)
    have ht : Continuous (fun p : I × (I^Fin 3) => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact cubeChart.continuous.comp ((continuous_const (y := r⁻¹)).smul
      ((((continuous_const.sub ht).smul hc).add
        (ht.smul (hg.comp (centerCube_continuous.comp continuous_snd)))).sub continuous_const))

private theorem cubeDepth_base : cubeDepth sphereBase = 0 := by
  change 1 - ‖centerCube 0‖ = 0
  rw [centerCube_norm_eq ⟨0, Or.inl rfl⟩, sub_self]

private theorem cubeSmoothPatch_boundary (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    (g : CenteredCube → CenteredCube) (a : CenteredCube) (r : ℝ) (t : I)
    (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) :
    cubeSmoothPatch f g a r (t, x) = sphereBase := by
  unfold cubeSmoothPatch
  rw [GenLoop.boundary f x hx, cubeDepth_base]
  norm_num

private noncomputable def smoothPinchedLoop (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    {g : CenteredCube → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f (normalizeCube x))) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    ↥(GenLoop (Fin 3) SphereThree sphereBase) :=
  ⟨⟨fun x => cubeSmoothPatch f g a r (1, x), (cubeSmoothPatch_continuous f hg happrox ha hr hr').comp
    (continuous_const.prodMk continuous_id)⟩, cubeSmoothPatch_boundary f g a r 1⟩

private theorem smoothPinchedLoop_apply (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    {g : CenteredCube → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f (normalizeCube x))) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (x : I^Fin 3) : smoothPinchedLoop f hg happrox ha hr hr' x =
      if 1/4 ≤ cubeDepth (f x) then cubeChart (r⁻¹ • (g (centerCube x) - a)) else sphereBase := by
  change cubeSmoothPatch f g a r (1, x) = _
  unfold cubeSmoothPatch
  simp

private theorem smoothPinchedLoop_homotopic (f : ↥(GenLoop (Fin 3) SphereThree sphereBase))
    {g : CenteredCube → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f (normalizeCube x))) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    GenLoop.Homotopic f (smoothPinchedLoop f hg happrox ha hr hr') := by
  have har : ‖a‖ + r ≤ 1 := by linarith
  let P := spherePinch hr har
  let f' : ↥(GenLoop (Fin 3) SphereThree sphereBase) :=
    ⟨⟨fun x => P (1, f x), P.continuous.comp (continuous_const.prodMk f.val.continuous)⟩,
      fun x hx => by
        change P (1, f x) = sphereBase
        rw [GenLoop.boundary f x hx]
        exact spherePinch_boundary hr har 1⟩
  have h : GenLoop.Homotopic f f' := ⟨{
    toFun := fun p => P (p.1, f p.2)
    continuous_toFun := P.continuous.comp (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))
    map_zero_left := fun x => spherePinch_zero hr har (f x)
    map_one_left := fun _ => rfl
    prop' := fun t x hx => by
      change P (t, f x) = f x
      rw [GenLoop.boundary f x hx]
      exact spherePinch_boundary hr har t }⟩
  refine h.trans ⟨{
    toFun := cubeSmoothPatch f g a r
    continuous_toFun := cubeSmoothPatch_continuous f hg happrox ha hr hr'
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := fun t x hx => by
      change cubeSmoothPatch f g a r (t, x) = f' x
      rw [cubeSmoothPatch_boundary f g a r t x hx, GenLoop.boundary f' x hx] }⟩
  intro x
  change cubeSmoothPatch f g a r (0, x) = P (1, f x)
  obtain ⟨u, hu⟩ := Quot.exists_rep (f x)
  change cubeToSphere u = f x at hu
  rw [← hu]
  rw [show P (1, cubeToSphere u) = _ from spherePinch_one hr har u]
  unfold cubeSmoothPatch
  rw [← hu]
  split_ifs with h₁
  · rw [cubeCoordinates_apply h₁]
    simp
  · symm
    apply cubeChart_smul_of_le hr
    change ¬ 1/4 ≤ 1 - ‖centerCube u‖ at h₁
    linarith [norm_sub_norm_le (centerCube u) a]

private noncomputable def quaternionSphere : SphereThree ≃ₜ sphere (0 : Quaternion ℝ) 1 :=
  sphereThreeStandard.trans
    (Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.subtype (fun x => by
      change dist x 0 = 1 ↔ dist (Quaternion.linearIsometryEquivTuple.symm x) 0 = 1
      rw [dist_zero_right, dist_zero_right, Quaternion.linearIsometryEquivTuple.symm.norm_map]))

private noncomputable def baseQuaternion : Quaternion ℝ := (quaternionSphere sphereBase).val

private theorem baseQuaternion_norm : ‖baseQuaternion‖ = 1 := by
  have h : dist baseQuaternion 0 = 1 := (quaternionSphere sphereBase).property
  rwa [dist_zero_right] at h

private theorem baseQuaternion_ne_zero : baseQuaternion ≠ 0 := by
  intro h
  have := baseQuaternion_norm
  rw [h, norm_zero] at this
  exact zero_ne_one this

private noncomputable def sphereMul (a b : SphereThree) : SphereThree :=
  quaternionSphere.symm ⟨(quaternionSphere a).val * (baseQuaternion⁻¹ * (quaternionSphere b).val), by
    have h (x : SphereThree) : ‖(quaternionSphere x).val‖ = 1 := by
      have hx := mem_sphere_iff_norm.mp (quaternionSphere x).property
      rwa [sub_zero] at hx
    change dist ((quaternionSphere a).val * (baseQuaternion⁻¹ * (quaternionSphere b).val)) 0 = 1
    simp only [dist_zero_right, norm_mul, norm_inv, baseQuaternion_norm, h, inv_one, mul_one]⟩

private theorem sphereMul_continuous : Continuous (fun p : SphereThree × SphereThree => sphereMul p.1 p.2) :=
  quaternionSphere.symm.continuous.comp
    ((((continuous_subtype_val.comp quaternionSphere.continuous).comp continuous_fst).mul
      (continuous_const.mul ((continuous_subtype_val.comp quaternionSphere.continuous).comp continuous_snd))).subtype_mk _)

private theorem sphereMul_base_left (x : SphereThree) : sphereMul sphereBase x = x := by
  apply quaternionSphere.injective
  rw [sphereMul, quaternionSphere.apply_symm_apply]
  apply Subtype.ext
  change baseQuaternion * (baseQuaternion⁻¹ * (quaternionSphere x).val) = _
  rw [← mul_assoc, mul_inv_cancel₀ baseQuaternion_ne_zero, one_mul]

private theorem sphereMul_base_right (x : SphereThree) : sphereMul x sphereBase = x := by
  apply quaternionSphere.injective
  rw [sphereMul, quaternionSphere.apply_symm_apply]
  apply Subtype.ext
  change (quaternionSphere x).val * (baseQuaternion⁻¹ * baseQuaternion) = _
  rw [inv_mul_cancel₀ baseQuaternion_ne_zero, mul_one]

/- Pointwise quaternion multiplication realizes multiplication of cubical homotopy classes. -/

private abbrev CubeLoop := ↥(GenLoop (Fin 3) SphereThree sphereBase)

private noncomputable def cubeLoopMul (a b : CubeLoop) : CubeLoop :=
  ⟨(⟨fun p => sphereMul p.1 p.2, sphereMul_continuous⟩ : C(SphereThree × SphereThree, SphereThree)).comp
    (a.val.prodMk b.val),
    fun x hx => by
      change sphereMul (a x) (b x) = _
      rw [GenLoop.boundary a x hx, sphereMul_base_left, GenLoop.boundary b x hx]⟩

set_option maxHeartbeats 1200000 in
private theorem cubeLoopMul_homotopic {a b c d : CubeLoop}
    (ha : GenLoop.Homotopic a b) (hc : GenLoop.Homotopic c d) :
    GenLoop.Homotopic (cubeLoopMul a c) (cubeLoopMul b d) := by
  obtain ⟨A⟩ := ha
  obtain ⟨B⟩ := hc
  let H : C(I × (I^Fin 3), SphereThree) :=
    (⟨fun p => sphereMul p.1 p.2, sphereMul_continuous⟩ : C(SphereThree × SphereThree, SphereThree)).comp
      (A.toHomotopy.toContinuousMap.prodMk B.toHomotopy.toContinuousMap)
  refine ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro x
    change sphereMul (A (0, x)) (B (0, x)) = sphereMul (a x) (c x)
    rw [show A (0, x) = a x from A.toHomotopy.map_zero_left x,
      show B (0, x) = c x from B.toHomotopy.map_zero_left x]
  · intro x
    change sphereMul (A (1, x)) (B (1, x)) = sphereMul (b x) (d x)
    rw [show A (1, x) = b x from A.toHomotopy.map_one_left x,
      show B (1, x) = d x from B.toHomotopy.map_one_left x]
  · intro t x hx
    change sphereMul (A (t, x)) (B (t, x)) = sphereMul (a x) (c x)
    rw [show A (t, x) = a x from A.prop' t x hx,
      show B (t, x) = c x from B.prop' t x hx]

private def cubeLoopClass (a : CubeLoop) : HomotopyGroup.Pi 3 SphereThree sphereBase := Quotient.mk _ a

private theorem cubeLoopClass_const : cubeLoopClass GenLoop.const = 1 := rfl

private theorem cubeLoopClass_mul (a b : CubeLoop) :
    cubeLoopClass (cubeLoopMul a b) = cubeLoopClass a * cubeLoopClass b := by
  let i : Fin 3 := 0
  have ha : cubeLoopClass (GenLoop.transAt i GenLoop.const a) = cubeLoopClass a := by
    have h : cubeLoopClass a * cubeLoopClass GenLoop.const =
        cubeLoopClass (GenLoop.transAt i GenLoop.const a) := HomotopyGroup.mul_spec
    simpa only [cubeLoopClass_const, mul_one] using h.symm
  have hb : cubeLoopClass (GenLoop.transAt i b GenLoop.const) = cubeLoopClass b := by
    have h : cubeLoopClass GenLoop.const * cubeLoopClass b =
        cubeLoopClass (GenLoop.transAt i b GenLoop.const) := HomotopyGroup.mul_spec
    simpa only [cubeLoopClass_const, one_mul] using h.symm
  have h : GenLoop.transAt i b a = cubeLoopMul (GenLoop.transAt i GenLoop.const a)
      (GenLoop.transAt i b GenLoop.const) := by
    apply GenLoop.ext
    intro x
    change GenLoop.transAt i b a x = sphereMul (GenLoop.transAt i GenLoop.const a x)
      (GenLoop.transAt i b GenLoop.const x)
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs
    · exact (sphereMul_base_left _).symm
    · exact (sphereMul_base_right _).symm
  have hm : cubeLoopClass a * cubeLoopClass b = cubeLoopClass (GenLoop.transAt i b a) :=
    HomotopyGroup.mul_spec
  rw [hm, h]
  exact (Quotient.sound (cubeLoopMul_homotopic (Quotient.exact ha) (Quotient.exact hb))).symm

private def cubeLoopFold (s : List CubeLoop) : CubeLoop := s.foldr cubeLoopMul GenLoop.const

private theorem cubeLoopFold_eq (s : List CubeLoop) (x : I^Fin 3) (y : SphereThree)
    (h : ∀ p ∈ s, p x = sphereBase ∨ p x = y)
    (hu : ∀ p ∈ s, ∀ q ∈ s, p x ≠ sphereBase → q x ≠ sphereBase → p = q)
    (hd : s.Nodup) (hy : y ≠ sphereBase → ∃ p ∈ s, p x = y) :
    cubeLoopFold s x = y := by
  induction s with
  | nil =>
    by_contra hne
    obtain ⟨p, hp, _⟩ := hy (Ne.symm hne)
    simp at hp
  | cons a l ih =>
    change sphereMul (a x) (cubeLoopFold l x) = y
    rcases eq_or_ne (a x) sphereBase with he | he
    · rw [he, sphereMul_base_left]
      apply ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
        (fun p hp q hq => hu p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        (List.nodup_cons.mp hd).2
      intro hne
      obtain ⟨p, hp, hp'⟩ := hy hne
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hne (hp'.symm.trans he)).elim
      · exact ⟨p, hp, hp'⟩
    · have hya := (h a (by simp)).resolve_left he
      have htail : ∀ p ∈ l, p x = sphereBase := by
        intro p hp
        by_contra hne
        have heq := hu a (by simp) p (List.mem_cons_of_mem _ hp) he hne
        exact (List.nodup_cons.mp hd).1 (heq ▸ hp)
      have heq : cubeLoopFold l x = sphereBase := by
        have aux (m : List CubeLoop) (hm : ∀ p ∈ m, p x = sphereBase) :
            cubeLoopFold m x = sphereBase := by
          induction m with
          | nil => rfl
          | cons a m ih =>
            change sphereMul (a x) (cubeLoopFold m x) = sphereBase
            rw [hm a (by simp), sphereMul_base_left]
            exact ih (fun p hp => hm p (List.mem_cons_of_mem _ hp))
        exact aux l htail
      rw [heq, sphereMul_base_right, hya]

private theorem cubeLoopFold_generated (s : List CubeLoop)
    (h : ∀ p ∈ s, ∃ z : ℤ, sphereGeneratorClass ^ z = cubeLoopClass p) :
    ∃ z : ℤ, sphereGeneratorClass ^ z = cubeLoopClass (cubeLoopFold s) := by
  induction s with
  | nil => exact ⟨0, by rw [zpow_zero]; exact cubeLoopClass_const.symm⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := h a (by simp)
    obtain ⟨w, hw⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨z + w, ?_⟩
    change _ = cubeLoopClass (cubeLoopMul a (cubeLoopFold l))
    rw [zpow_add, hz, hw, cubeLoopClass_mul]

private theorem exists_smoothCubeCoordinates (f : CubeLoop) :
    ∃ (g : CenteredCube → CenteredCube) (a : CenteredCube),
      ContDiff ℝ 1 g ∧
      (∀ x, dist (g x) (cubeCoordinates (f (normalizeCube x))) < 1/8) ∧
      ‖a‖ < 1/8 ∧ ∀ x, g x = a → LinearMap.det (fderiv ℝ g x).toLinearMap ≠ 0 := by
  let F : C(CenteredCube, CenteredCube) := cubeCoordinates.comp
    (f.val.comp ⟨normalizeCube, normalizeCube_continuous⟩)
  obtain ⟨g, hg, hdist, _⟩ := F.continuous.exists_contDiff_approx 1 (ε := fun _ => 1/8) continuous_const
    (fun _ => by norm_num)
  have hd := regularValues_dense g (hg.differentiable (by norm_num))
  obtain ⟨a, ha_ball, ha_reg⟩ := (dense_iff_inter_open.mp hd) (ball 0 (1/8)) isOpen_ball
    ⟨0, mem_ball_self (by norm_num)⟩
  refine ⟨g, a, hg, hdist, ?_, fun x hx hcrit => ha_reg ⟨x, hcrit, hx⟩⟩
  simpa [mem_ball, dist_zero_right] using ha_ball

private theorem compact_avoidance {g : CenteredCube → CenteredCube} (hg : Continuous g)
    {D O : Set CenteredCube} (hD : IsCompact D) (hO : IsOpen O) {a : CenteredCube}
    (h : D ∩ g ⁻¹' {a} ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ D \ O, r ≤ ‖g x - a‖ := by
  by_cases hne : (D \ O).Nonempty
  · obtain ⟨x, hx, hx_min⟩ := (hD.diff hO).exists_isMinOn hne
      (hg.sub continuous_const).norm.continuousOn
    have hneq : g x ≠ a := fun he => hx.2 (h ⟨hx.1, he⟩)
    exact ⟨‖g x - a‖, norm_pos_iff.mpr (sub_ne_zero.mpr hneq), fun y hy => hx_min hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/- An invertible linear map is joined to a diagonal matrix with entries ±1. -/

private abbrev CubeMatrix := Matrix (Fin 3) (Fin 3) ℝ

private theorem matrixPathDiagonal (A : CubeMatrix) (hA : A.det ≠ 0) :
    ∃ (d : Fin 3 → ℝ) (F : C(I, CubeMatrix)),
      (∀ i, d i = 1 ∨ d i = -1) ∧ F 0 = A ∧ F 1 = Matrix.diagonal d ∧ ∀ s, (F s).det ≠ 0 := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ A hA
  · intro D hD
    let d (i : Fin 3) : ℝ := if 0 < D i then 1 else -1
    let F : C(I, CubeMatrix) := ⟨fun s => Matrix.diagonal fun i => (1 - s.val) * D i + s.val * d i, by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        fun_prop
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const⟩
    refine ⟨d, F, fun i => by unfold d; split_ifs <;> simp, ?_, ?_, ?_⟩
    · change (Matrix.diagonal fun i => (1 - (0 : ℝ)) * D i + (0 : ℝ) * d i) = _
      simp
    · change (Matrix.diagonal fun i => (1 - (1 : ℝ)) * D i + (1 : ℝ) * d i) = _
      simp
    · intro s
      change (Matrix.diagonal fun i => (1 - s.val) * D i + s.val * d i).det ≠ 0
      rw [Matrix.det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have hi : D i ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        exact hD i (Finset.mem_univ i)
      have hs : 0 ≤ s.val := s.property.1
      have hs' : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
      rcases lt_or_gt_of_ne hi with h | h
      · simp only [d, if_neg (not_lt_of_ge h.le)]
        apply ne_of_lt
        by_cases he : s.val = 0
        · simpa [he] using h
        · have h' := mul_nonpos_of_nonneg_of_nonpos hs' h.le
          linarith [lt_of_le_of_ne hs (Ne.symm he)]
      · simp only [d, if_pos h]
        apply ne_of_gt
        by_cases he : s.val = 0
        · simpa [he] using h
        · have h' := mul_nonneg hs' h.le
          linarith [lt_of_le_of_ne hs (Ne.symm he)]
  · intro t
    let T (s : I) : Matrix.TransvectionStruct (Fin 3) ℝ := { t with c := (1 - s.val) * t.c }
    let F : C(I, CubeMatrix) := ⟨fun s => (T s).toMatrix, by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [T, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
        Matrix.single_apply]
      split_ifs <;> fun_prop⟩
    refine ⟨fun _ => 1, F, fun _ => Or.inl rfl, ?_, ?_, fun s => ?_⟩
    · change (T 0).toMatrix = t.toMatrix
      congr 1
      rcases t with ⟨i, j, hij, c⟩
      simp [T]
    · change (T 1).toMatrix = _
      simp [T, Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.diagonal_one]
    · change (T s).toMatrix.det ≠ 0
      rw [Matrix.TransvectionStruct.det]
      exact one_ne_zero
  · intro A B _ _ hA hB
    obtain ⟨d, F, hd, hF₀, hF₁, hF⟩ := hA
    obtain ⟨e, G, he, hG₀, hG₁, hG⟩ := hB
    let H : C(I, CubeMatrix) := ⟨fun s => F s * G s, by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ (fun k _ =>
        (((continuous_apply k).comp (continuous_apply i)).comp F.continuous).mul
          (((continuous_apply j).comp (continuous_apply k)).comp G.continuous))⟩
    refine ⟨fun i => d i * e i, H, fun i => ?_, ?_, ?_, fun s => ?_⟩
    · rcases hd i with hd | hd <;> rcases he i with he | he <;> simp [hd, he]
    · change F 0 * G 0 = _
      rw [hF₀, hG₀]
    · change F 1 * G 1 = _
      rw [hF₁, hG₁, Matrix.diagonal_mul_diagonal]
    · change (F s * G s).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (hF s) (hG s)

private theorem matrixMulVec_continuous : Continuous (fun p : CubeMatrix × CenteredCube => p.1.mulVec p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : CubeMatrix × CenteredCube => ∑ j, p.1 i j * p.2 j)
  apply continuous_finset_sum
  intro j _
  have h₁ : Continuous (fun p : CubeMatrix × CenteredCube => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have h₂ : Continuous (fun p : CubeMatrix × CenteredCube => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact h₁.mul h₂

private theorem matrixMulVec_ne_zero {A : CubeMatrix} (hA : A.det ≠ 0)
    {x : CenteredCube} (hx : x ≠ 0) : A.mulVec x ≠ 0 := by
  intro he
  apply hx
  have h := congrArg (Matrix.mulVec A⁻¹) he
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h

private theorem continuousFamily_lowerBound (F : C(I, CubeMatrix)) (hF : ∀ s, (F s).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s x, c * ‖x‖ ≤ ‖(F s).mulVec x‖ := by
  let U := (univ : Set I) ×ˢ sphere (0 : CenteredCube) 1
  let φ (p : I × CenteredCube) := ‖(F p.1).mulVec p.2‖
  have hU : IsCompact U := isCompact_univ.prod (isCompact_sphere _ _)
  have hU' : U.Nonempty := ⟨(0, fun _ => 1), trivial, by
    change ‖(fun _ : Fin 3 => (1 : ℝ)) - 0‖ = 1
    rw [sub_zero]
    exact le_antisymm (by
      have h : (fun _ : Fin 3 => (1 : ℝ)) ∈ closedBall (0 : CenteredCube) 1 := by
        rw [closedBall_pi _ zero_le_one]
        intro _ _
        norm_num [mem_closedBall, Real.dist_eq]
      simpa [mem_closedBall, dist_zero_right] using h)
      (by simpa using norm_le_pi_norm (fun _ : Fin 3 => (1 : ℝ)) 0)⟩
  have hφ : Continuous φ := (matrixMulVec_continuous.comp
    ((F.continuous.comp continuous_fst).prodMk continuous_snd)).norm
  obtain ⟨u, hu, hmin⟩ := hU.exists_isMinOn hU' hφ.continuousOn
  have hu' : ‖u.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu.2
  refine ⟨φ u, norm_pos_iff.mpr (matrixMulVec_ne_zero (hF u.1) (fun h => by
    rw [h, norm_zero] at hu'
    exact zero_ne_one hu')), ?_⟩
  intro s x
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hm : (s, ‖x‖⁻¹ • x) ∈ U := by
    refine ⟨trivial, ?_⟩
    change dist (‖x‖⁻¹ • x) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have h : φ u ≤ φ (s, ‖x‖⁻¹ • x) := hmin hm
  change φ u ≤ ‖(F s).mulVec (‖x‖⁻¹ • x)‖ at h
  rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hpos).mp h

private noncomputable def affineCubeLoop (A : CubeMatrix) (p : CenteredCube) (r : ℝ)
    (hr : 0 < r) (hb : ∀ x ∈ Cube.boundary (Fin 3), r ≤ ‖A.mulVec (centerCube x - p)‖) : CubeLoop :=
  ⟨⟨fun x => cubeChart (r⁻¹ • A.mulVec (centerCube x - p)), cubeChart.continuous.comp
    ((continuous_const (y := r⁻¹)).smul (matrixMulVec_continuous.comp
      (continuous_const.prodMk (centerCube_continuous.sub continuous_const))))⟩,
    fun x hx => cubeChart_smul_of_le hr (hb x hx)⟩

private theorem affineCubeLoop_homotopic (F : C(I, CubeMatrix)) (p : C(I, CenteredCube)) (r : C(I, ℝ))
    (hr : ∀ t, 0 < r t)
    (hb : ∀ t x, x ∈ Cube.boundary (Fin 3) → r t ≤ ‖(F t).mulVec (centerCube x - p t)‖) :
    GenLoop.Homotopic (affineCubeLoop (F 0) (p 0) (r 0) (hr 0) (hb 0))
      (affineCubeLoop (F 1) (p 1) (r 1) (hr 1) (hb 1)) := by
  refine ⟨{
    toFun := fun q => cubeChart ((r q.1)⁻¹ • (F q.1).mulVec (centerCube q.2 - p q.1))
    continuous_toFun := cubeChart.continuous.comp
      (((r.continuous.comp continuous_fst).inv₀ (fun q => (hr q.1).ne')).smul
        (matrixMulVec_continuous.comp ((F.continuous.comp continuous_fst).prodMk
          ((centerCube_continuous.comp continuous_snd).sub (p.continuous.comp continuous_fst)))))
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun t x hx => (cubeChart_smul_of_le (hr t) (hb t x hx)).trans
      (cubeChart_smul_of_le (hr 0) (hb 0 x hx)).symm }⟩

private theorem affineCubeLoop_change_radius (A : CubeMatrix) (p : CenteredCube)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hbr : ∀ x ∈ Cube.boundary (Fin 3), r ≤ ‖A.mulVec (centerCube x - p)‖)
    (hbs : ∀ x ∈ Cube.boundary (Fin 3), s ≤ ‖A.mulVec (centerCube x - p)‖) :
    GenLoop.Homotopic (affineCubeLoop A p r hr hbr) (affineCubeLoop A p s hs hbs) := by
  let R : C(I, ℝ) := ⟨fun t => (1 - t.val) * r + t.val * s, by fun_prop⟩
  have h₀ : R 0 = r := by change (1 - (0 : ℝ)) * r + 0 * s = r; ring
  have h₁ : R 1 = s := by change (1 - (1 : ℝ)) * r + 1 * s = s; ring
  have hp (t : I) : 0 < R t := by
    change 0 < (1 - t.val) * r + t.val * s
    have h := t.property.1
    have h' := t.property.2
    by_cases he : t.val = 0
    · simpa [he] using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h') hr.le)
        (mul_pos (lt_of_le_of_ne h (Ne.symm he)) hs)
  have hb (t : I) (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) :
      R t ≤ ‖A.mulVec (centerCube x - p)‖ := by
    change (1 - t.val) * r + t.val * s ≤ _
    have h₁ := mul_le_mul_of_nonneg_left (hbr x hx) (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left (hbs x hx) t.property.1
    linarith
  have H := affineCubeLoop_homotopic (ContinuousMap.const _ A) (ContinuousMap.const _ p) R hp hb
  change GenLoop.Homotopic (affineCubeLoop A p (R 0) _ _) (affineCubeLoop A p (R 1) _ _) at H
  convert H using 1 <;> apply GenLoop.ext <;> intro x
  · change cubeChart (r⁻¹ • A.mulVec (centerCube x - p)) =
      cubeChart ((R 0)⁻¹ • A.mulVec (centerCube x - p))
    rw [h₀]
  · change cubeChart (s⁻¹ • A.mulVec (centerCube x - p)) =
      cubeChart ((R 1)⁻¹ • A.mulVec (centerCube x - p))
    rw [h₁]

private theorem signedDiagonal_norm {d : Fin 3 → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (x : CenteredCube) : ‖(Matrix.diagonal d).mulVec x‖ = ‖x‖ := by
  have h (i : Fin 3) : ‖((Matrix.diagonal d).mulVec x) i‖₊ = ‖x i‖₊ := by
    rw [Matrix.mulVec_diagonal]
    change ‖d i * x i‖₊ = ‖x i‖₊
    rcases hd i with hi | hi <;> simp [hi]
  simp only [Pi.norm_def, h]

private theorem reflectCubeLoop_generated (S : Finset (Fin 3)) :
    ∃ (f : CubeLoop) (z : ℤ), sphereGeneratorClass ^ z = cubeLoopClass f ∧
      ∀ x : I^Fin 3, f x = cubeToSphere (fun i => if i ∈ S then unitInterval.symm (x i) else x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨sphereGenerator, 1, zpow_one _, fun _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨f, z, hz, hf⟩ := ih
    refine ⟨GenLoop.symmAt i f, -z, ?_, ?_⟩
    · rw [zpow_neg, hz]
      exact HomotopyGroup.inv_spec
    · intro x
      simp only [GenLoop.symmAt, GenLoop.coe_copy, hf]
      apply congrArg cubeToSphere
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj, Finset.mem_insert]

private theorem signedDiagonal_generated {d : Fin 3 → ℝ} (hd : ∀ i, d i = 1 ∨ d i = -1) :
    ∃ z : ℤ, sphereGeneratorClass ^ z = cubeLoopClass
      (affineCubeLoop (Matrix.diagonal d) 0 1 zero_lt_one (fun x hx => by
        rw [sub_zero, signedDiagonal_norm hd, centerCube_norm_eq hx])) := by
  classical
  let S := Finset.univ.filter fun i => d i = -1
  obtain ⟨f, z, hz, hf⟩ := reflectCubeLoop_generated S
  refine ⟨z, hz.trans (congrArg cubeLoopClass ?_)⟩
  apply GenLoop.ext
  intro x
  rw [hf]
  change cubeToSphere (fun i => if i ∈ S then unitInterval.symm (x i) else x i) =
    cubeChart ((1 : ℝ)⁻¹ • (Matrix.diagonal d).mulVec (centerCube x - 0))
  rw [inv_one, one_smul, sub_zero, ← cubeChart_centerCube]
  apply congrArg cubeChart
  funext i
  rw [Matrix.mulVec_diagonal]
  rcases hd i with hi | hi
  · have hn : i ∉ S := by norm_num [S, hi]
    simp [centerCube, hn, hi]
  · have hm : i ∈ S := by simp [S, hi]
    change 2 * ((if i ∈ S then unitInterval.symm (x i) else x i) : I).val - 1 =
      d i * (2 * (x i : ℝ) - 1)
    rw [if_pos hm, hi]
    change 2 * (1 - (x i : ℝ)) - 1 = _
    ring

private theorem affineCubeLoop_generated {A : CubeMatrix} (hA : A.det ≠ 0)
    {p : CenteredCube} (hp : ‖p‖ < 1) {r : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ Cube.boundary (Fin 3), r ≤ ‖A.mulVec (centerCube x - p)‖) :
    ∃ z : ℤ, sphereGeneratorClass ^ z = cubeLoopClass (affineCubeLoop A p r hr hb) := by
  obtain ⟨d, F, hd, hF₀, hF₁, hF⟩ := matrixPathDiagonal A hA
  obtain ⟨c, hc, hcl⟩ := continuousFamily_lowerBound F hF
  let R := min 1 (c * (1 - ‖p‖))
  have hR : 0 < R := lt_min zero_lt_one (mul_pos hc (sub_pos.mpr hp))
  let P : C(I, CenteredCube) := ⟨fun t => (1 - t.val) • p,
    (continuous_const.sub continuous_subtype_val).smul continuous_const⟩
  have hP₀ : P 0 = p := by change (1 - (0 : ℝ)) • p = p; simp
  have hP₁ : P 1 = 0 := by change (1 - (1 : ℝ)) • p = 0; simp
  have hbr (t : I) (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) :
      R ≤ ‖(F t).mulVec (centerCube x - P t)‖ := by
    apply (min_le_right _ _).trans
    apply le_trans _ (hcl t _)
    apply mul_le_mul_of_nonneg_left _ hc.le
    have ht : ‖P t‖ ≤ ‖p‖ := by
      change ‖(1 - t.val) • p‖ ≤ ‖p‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg p) (by linarith [t.property.1])
    have hl := norm_sub_norm_le (centerCube x) (P t)
    rw [centerCube_norm_eq hx] at hl
    linarith
  have Hb₀ : ∀ x ∈ Cube.boundary (Fin 3), R ≤ ‖A.mulVec (centerCube x - p)‖ := by
    simpa only [hF₀, hP₀] using hbr 0
  have Hb₁ (s : ℝ) (hs : s ≤ 1) (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) :
      s ≤ ‖(Matrix.diagonal d).mulVec (centerCube x - 0)‖ := by
    rwa [sub_zero, signedDiagonal_norm hd, centerCube_norm_eq hx]
  have H := affineCubeLoop_homotopic F P (ContinuousMap.const _ R) (fun _ => hR) hbr
  have hmid : GenLoop.Homotopic (affineCubeLoop A p R hR Hb₀)
      (affineCubeLoop (Matrix.diagonal d) 0 R hR (Hb₁ R (min_le_left _ _))) := by
    convert H using 1 <;> apply GenLoop.ext <;> intro x
    · change cubeChart (R⁻¹ • A.mulVec (centerCube x - p)) =
        cubeChart (R⁻¹ • (F 0).mulVec (centerCube x - P 0))
      rw [hF₀, hP₀]
    · change cubeChart (R⁻¹ • (Matrix.diagonal d).mulVec (centerCube x - 0)) =
        cubeChart (R⁻¹ • (F 1).mulVec (centerCube x - P 1))
      rw [hF₁, hP₁]
  have h := (affineCubeLoop_change_radius A p hr hR hb Hb₀).trans <| hmid.trans <|
    affineCubeLoop_change_radius (Matrix.diagonal d) 0 hR zero_lt_one
      (Hb₁ R (min_le_left _ _)) (Hb₁ 1 le_rfl)
  obtain ⟨z, hz⟩ := signedDiagonal_generated hd
  exact ⟨z, hz.trans (Quotient.sound h).symm⟩

private theorem regularLinearization {g : CenteredCube → CenteredCube} {p : CenteredCube}
    (hg : ContDiff ℝ 1 g) (hreg : LinearMap.det (fderiv ℝ g p).toLinearMap ≠ 0) :
    ∃ (A : CubeMatrix) (c δ : ℝ), A.det ≠ 0 ∧ 0 < c ∧ 0 < δ ∧
      (∀ x, 2 * c * ‖x‖ ≤ ‖A.mulVec x‖) ∧
      ∀ x ∈ ball p δ, ‖g x - g p - A.mulVec (x - p)‖ ≤ c * ‖x - p‖ := by
  let A := LinearMap.toMatrix' (fderiv ℝ g p).toLinearMap
  have hA : A.det ≠ 0 := by rwa [show A.det = _ from LinearMap.det_toMatrix' _]
  obtain ⟨c, hc, hbound⟩ := continuousFamily_lowerBound (ContinuousMap.const _ A) (fun _ => hA)
  have hc' : 0 < c/2 := by linarith
  have hdiff := (hg.differentiable (by norm_num) p).hasFDerivAt.isLittleO.bound hc'
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hdiff
  have hAe (x : CenteredCube) : A.mulVec x = fderiv ℝ g p x := by
    rw [← Matrix.toLin'_apply]
    change LinearMap.toMatrix'.symm (LinearMap.toMatrix' (fderiv ℝ g p).toLinearMap) x = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨A, c/2, δ, hA, hc', hδ, fun x => ?_, fun x hx => ?_⟩
  · rw [show 2 * (c / 2) = c by ring]
    exact hbound 0 x
  · rw [hAe]
    exact hδ' hx

local instance (x p : CenteredCube) (r : ℝ) : Decidable (x ∈ ball p r) :=
  inferInstanceAs (Decidable (dist x p < r))

/- Linearize the map near one preimage of the regular value. -/

private theorem regularBubble {g : CenteredCube → CenteredCube} (hg : Continuous g)
    {a p : CenteredCube} (hp : g p = a) {A : CubeMatrix} (hA : A.det ≠ 0)
    {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hr : 0 < r)
    (hpi : ‖p‖ < 1) (hrδ : r ≤ c * (δ / 2)) (hrp : r ≤ c * (1 - ‖p‖))
    (hbound : ∀ x, 2 * c * ‖x‖ ≤ ‖A.mulVec x‖)
    (happrox : ∀ x ∈ ball p δ, ‖g x - g p - A.mulVec (x - p)‖ ≤ c * ‖x - p‖) :
    ∃ b : CubeLoop, (∃ z : ℤ, sphereGeneratorClass ^ z = cubeLoopClass b) ∧
      ∀ x : I^Fin 3, b x = if centerCube x ∈ ball p (δ / 2) then
        cubeChart (r⁻¹ • (g (centerCube x) - a)) else sphereBase := by
  let L (x : CenteredCube) := A.mulVec (x - p)
  let χ (x : CenteredCube) := max 0 (min 1 (2 - 2 * ‖x - p‖ / δ))
  let V (s : I) (x : CenteredCube) := ((1 - s.val) * χ x) • (g x - a - L x)
  let W (s : I) (x : CenteredCube) := L x + V s x
  have hL : Continuous L := matrixMulVec_continuous.comp
    (continuous_const.prodMk (continuous_id.sub continuous_const))
  have hχ : Continuous χ := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _)))
  have hV : Continuous (fun q : I × CenteredCube => V q.1 q.2) :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hχ.comp continuous_snd)).smul (((hg.sub continuous_const).sub hL).comp continuous_snd))
  have hχlo (x : CenteredCube) : 0 ≤ χ x := le_max_left _ _
  have hχhi (x : CenteredCube) : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hχzero (x : CenteredCube) (hx : δ ≤ ‖x - p‖) : χ x = 0 := by
    change max 0 (min 1 (2 - 2 * ‖x - p‖ / δ)) = 0
    apply max_eq_left
    apply (min_le_right _ _).trans
    have h : (2 : ℝ) ≤ 2 * ‖x - p‖ / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  have hχone (x : CenteredCube) (hx : ‖x - p‖ < δ/2) : χ x = 1 := by
    change max 0 (min 1 (2 - 2 * ‖x - p‖ / δ)) = 1
    have h : 2 * ‖x - p‖ / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
    rw [min_eq_left (by linarith), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  have hlow (s : I) (x : CenteredCube) : c * ‖x - p‖ ≤ ‖W s x‖ := by
    have hlo : 0 ≤ (1 - s.val) * χ x := mul_nonneg (sub_nonneg.mpr s.property.2) (hχlo x)
    have hhi : (1 - s.val) * χ x ≤ 1 :=
      mul_le_one₀ (by linarith [s.property.1]) (hχlo x) (hχhi x)
    have hv : ‖V s x‖ ≤ c * ‖x - p‖ := by
      change ‖((1 - s.val) * χ x) • (g x - a - L x)‖ ≤ _
      rcases lt_or_ge ‖x - p‖ δ with hx | hx
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlo, ← hp]
        exact (mul_le_of_le_one_left (norm_nonneg _) hhi).trans
          (happrox x (by simpa [mem_ball, dist_eq_norm] using hx))
      · rw [hχzero x hx, mul_zero, zero_smul, norm_zero]
        exact mul_nonneg hc.le (norm_nonneg _)
    have H := norm_add_le (W s x) (-(V s x))
    change ‖L x + V s x + -(V s x)‖ ≤ ‖W s x‖ + ‖-(V s x)‖ at H
    rw [add_neg_cancel_right, norm_neg] at H
    have h := hbound (x - p)
    change 2 * c * ‖x - p‖ ≤ ‖L x‖ at h
    linarith
  have bnd (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) : 1 - ‖p‖ ≤ ‖centerCube x - p‖ := by
    simpa only [centerCube_norm_eq hx] using norm_sub_norm_le (centerCube x) p
  let T : C(I × (I^Fin 3), SphereThree) := ⟨fun q => cubeChart (r⁻¹ • W q.1 (centerCube q.2)),
    cubeChart.continuous.comp ((continuous_const (y := r⁻¹)).smul
      ((hL.comp continuous_snd).add hV |>.comp (continuous_fst.prodMk
        (centerCube_continuous.comp continuous_snd))))⟩
  have hTb (s : I) (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) : T (s, x) = sphereBase :=
    cubeChart_smul_of_le hr (hrp.trans ((mul_le_mul_of_nonneg_left (bnd x hx) hc.le).trans (hlow s _)))
  let b : CubeLoop := ⟨T.curry 0, hTb 0⟩
  have hb₁ (x : I^Fin 3) (hx : x ∈ Cube.boundary (Fin 3)) : r ≤ ‖L (centerCube x)‖ := by
    have h := hbound (centerCube x - p)
    have h' := mul_le_mul_of_nonneg_left (bnd x hx) hc.le
    have h'' := mul_nonneg hc.le (norm_nonneg (centerCube x - p))
    change 2 * c * ‖centerCube x - p‖ ≤ ‖L (centerCube x)‖ at h
    linarith
  have H : GenLoop.Homotopic b (affineCubeLoop A p r hr hb₁) := ⟨{
    toFun := T
    continuous_toFun := T.continuous
    map_zero_left := fun _ => rfl
    map_one_left := fun x => by
      change cubeChart (r⁻¹ • (L (centerCube x) + ((1 - (1 : ℝ)) * χ (centerCube x)) • _)) =
        cubeChart (r⁻¹ • L (centerCube x))
      simp
    prop' := fun t x hx => (hTb t x hx).trans (hTb 0 x hx).symm }⟩
  obtain ⟨z, hz⟩ := affineCubeLoop_generated hA hpi hr hb₁
  refine ⟨b, ⟨z, hz.trans (Quotient.sound H).symm⟩, fun x => ?_⟩
  change cubeChart (r⁻¹ • W 0 (centerCube x)) = _
  split_ifs with h
  · have hh := hχone (centerCube x) (by simpa [mem_ball, dist_eq_norm] using h)
    change cubeChart (r⁻¹ • (L (centerCube x) + ((1 - (0 : ℝ)) * χ (centerCube x)) • _)) = _
    rw [hh]
    simp only [sub_zero, mul_one, one_smul]
    rw [show L (centerCube x) + (g (centerCube x) - a - L (centerCube x)) =
      g (centerCube x) - a by abel]
  · apply cubeChart_smul_of_le hr
    apply hrδ.trans
    apply le_trans _ (hlow 0 _)
    exact mul_le_mul_of_nonneg_left (by simpa [mem_ball, dist_eq_norm, not_lt] using h) hc.le

/- Choose one radius for the finite collection of disjoint local contributions. -/

private theorem positive_common_bound {T : Type*} [Finite T] (f : T → ℝ)
    (hf : ∀ t, 0 < f t) : ∃ r : ℝ, 0 < r ∧ ∀ t, r ≤ f t := by
  classical
  letI := Fintype.ofFinite T
  let s := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, fun t => Finset.min'_le s _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem f (Finset.mem_univ t)))⟩
  have hm := Finset.min'_mem s hs
  rcases Finset.mem_insert.mp hm with he | he
  · rw [he]
    exact zero_lt_one
  · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
    rw [← ht]
    exact hf t

set_option maxHeartbeats 1200000 in
private theorem cubeSpherePiThree : ∀ g : HomotopyGroup.Pi 3 SphereThree sphereBase,
    ∃ z : ℤ, sphereGeneratorClass ^ z = g := by
  classical
  intro h
  obtain ⟨f, rfl⟩ := Quotient.exists_rep h
  obtain ⟨g, a, hg, happrox, ha, hreg⟩ := exists_smoothCubeCoordinates f
  let d (x : CenteredCube) := cubeDepth (f (normalizeCube x))
  have hd : Continuous d := cubeDepth.continuous.comp
    (f.val.continuous.comp normalizeCube_continuous)
  let D : Set CenteredCube := closedBall 0 1 ∩ d ⁻¹' Ici (1/4)
  let P : Set CenteredCube := D ∩ g ⁻¹' {a}
  let O : Set CenteredCube := ball 0 1 ∩ d ⁻¹' Ioi (1/4)
  have hD : IsCompact D := (isCompact_closedBall (0 : CenteredCube) 1).inter_right
    (isClosed_Ici.preimage hd)
  have hO : IsOpen O := isOpen_ball.inter (isOpen_Ioi.preimage hd)
  have hP : P.Finite := finiteRegularFiber hD hg (fun x _ hx => hreg x hx)
  letI : Finite P := hP
  have hpa (p : P) : g p = a := p.property.2
  have hpO (p : P) : (p : CenteredCube) ∈ O := by
    have hp := p.property.1
    have hpD : 1/4 ≤ d p := hp.2
    have hpn : ‖(p : CenteredCube)‖ ≤ 1 := by
      have hpb : (p : CenteredCube) ∈ closedBall 0 1 := hp.1
      simpa [mem_closedBall, dist_zero_right] using hpb
    have hnb : normalizeCube p ∉ Cube.boundary (Fin 3) := by
      intro hb
      change 1/4 ≤ cubeDepth (f (normalizeCube p)) at hpD
      rw [GenLoop.boundary f _ hb, cubeDepth_base] at hpD
      norm_num at hpD
    have hinner := centerCube_mem_ball ⟨normalizeCube p, hnb⟩
    change centerCube (normalizeCube p) ∈ ball 0 1 at hinner
    rw [centerCube_normalizeCube hpn] at hinner
    refine ⟨hinner, lt_of_le_of_ne hpD ?_⟩
    intro he
    obtain ⟨u, hu⟩ := Quot.exists_rep (f (normalizeCube p))
    change cubeToSphere u = f (normalizeCube p) at hu
    have hcoord : cubeCoordinates (f (normalizeCube p)) = centerCube u := by
      rw [← hu]
      apply cubeCoordinates_apply
      simpa only [hu] using hpD
    have hn : ‖centerCube u‖ = 3/4 := by
      change 1/4 = cubeDepth (f (normalizeCube p)) at he
      rw [← hu] at he
      change 1/4 = 1 - ‖centerCube u‖ at he
      linarith
    have H := happrox p
    rw [hpa p, hcoord, dist_eq_norm] at H
    have H' := norm_sub_norm_le (centerCube u) a
    rw [norm_sub_rev, hn] at H'
    linarith
  let sep (pq : P × P) := if pq.1 = pq.2 then (1 : ℝ)
    else dist (pq.1 : CenteredCube) (pq.2 : CenteredCube)
  obtain ⟨ε, hε, hsep⟩ := positive_common_bound sep (by
    intro pq
    dsimp [sep]
    split_ifs with he
    · exact zero_lt_one
    · exact dist_pos.mpr (fun h => he (Subtype.ext h)))
  choose A c δ hA hc hδ hbound hlin using (fun p : P => regularLinearization hg (hreg p (hpa p)))
  choose e he hball using (fun p : P => Metric.isOpen_iff.mp hO p (hpO p))
  let ρ (p : P) := min (δ p) (min (e p) ε)
  have hρ (p : P) : 0 < ρ p := lt_min (hδ p) (lt_min (he p) hε)
  have hsub (p : P) : ball (p : CenteredCube) (ρ p / 2) ⊆ O :=
    (ball_subset_ball (show ρ p / 2 ≤ e p by
      have hh : ρ p ≤ e p := (min_le_right _ _).trans (min_le_left _ _)
      linarith [he p])).trans (hball p)
  have hnorm (p : P) : ‖(p : CenteredCube)‖ < 1 := by
    have hp : (p : CenteredCube) ∈ ball 0 1 := (hpO p).1
    simpa [mem_ball, dist_zero_right] using hp
  let U := ⋃ p : P, ball (p : CenteredCube) (ρ p / 2)
  have hcover : P ⊆ U := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (by linarith [hρ ⟨x,hx⟩])⟩
  obtain ⟨η, hη, havoid⟩ := compact_avoidance hg.continuous hD (isOpen_iUnion fun _ => isOpen_ball) hcover
  obtain ⟨θ, hθ, hθ'⟩ := positive_common_bound
    (fun p : P => min (c p * (ρ p / 2)) (c p * (1 - ‖(p : CenteredCube)‖)))
    (fun p => lt_min (mul_pos (hc p) (by linarith [hρ p])) (mul_pos (hc p) (by linarith [hnorm p])))
  let r := min (1/4) (min η θ)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hη hθ)
  have hr' : r ≤ 1/4 := min_le_left _ _
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hrθ : r ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  choose b hb hb' using (fun p : P => regularBubble hg.continuous (hpa p) (hA p)
    (hc p) (hρ p) hr (hnorm p)
    ((hrθ.trans (hθ' p)).trans (min_le_left _ _))
    ((hrθ.trans (hθ' p)).trans (min_le_right _ _)) (hbound p)
    (fun x hx => hlin p x (ball_subset_ball (min_le_left _ _) hx)))
  letI := Fintype.ofFinite P
  let l := (Finset.univ.image b).toList
  have hmem (q : CubeLoop) : q ∈ l ↔ ∃ p : P, b p = q := by simp [l]
  have hs (x : I^Fin 3) (p : P) (hbp : b p x ≠ sphereBase) :
      centerCube x ∈ ball (p : CenteredCube) (ρ p / 2) := by
    by_contra hn
    exact hbp (by rw [hb' p x, if_neg hn])
  let F := smoothPinchedLoop f hg.continuous happrox ha hr hr'
  have hFx (x : I^Fin 3) : F x = if 1/4 ≤ cubeDepth (f x) then
      cubeChart (r⁻¹ • (g (centerCube x) - a)) else sphereBase :=
    smoothPinchedLoop_apply f hg.continuous happrox ha hr hr' x
  have hlocal (x : I^Fin 3) (p : P) (hx : centerCube x ∈ ball (p : CenteredCube) (ρ p / 2)) :
      b p x = F x := by
    have hdi : 1/4 < d (centerCube x) := (hsub p hx).2
    change 1/4 < cubeDepth (f (normalizeCube (centerCube x))) at hdi
    rw [normalizeCube_centerCube] at hdi
    rw [hb' p x, if_pos hx, hFx, if_pos hdi.le]
  have huniq (x : CenteredCube) (p q : P) (hp : x ∈ ball (p : CenteredCube) (ρ p / 2))
      (hq : x ∈ ball (q : CenteredCube) (ρ q / 2)) : p = q := by
    by_contra hn
    have h := hsep (p,q)
    change ε ≤ (if p = q then 1 else dist (p : CenteredCube) q) at h
    rw [if_neg hn] at h
    have htriangle := dist_triangle (p : CenteredCube) x q
    rw [dist_comm (p : CenteredCube) x] at htriangle
    have h₁ : ρ p ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    have h₂ : ρ q ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    rw [mem_ball] at hp hq
    linarith
  have hfold : cubeLoopFold l = F := by
    apply GenLoop.ext
    intro x
    apply cubeLoopFold_eq l x (F x)
    · intro q hq
      obtain ⟨p, rfl⟩ := (hmem q).1 hq
      exact or_iff_not_imp_left.mpr (fun hne => hlocal x p (hs x p hne))
    · intro q hq s hsl hq' hs'
      obtain ⟨p, rfl⟩ := (hmem q).1 hq
      obtain ⟨t, rfl⟩ := (hmem s).1 hsl
      exact congrArg b (huniq _ _ _ (hs x p hq') (hs x t hs'))
    · exact Finset.nodup_toList _
    · intro hx
      have hdepth : 1/4 ≤ cubeDepth (f x) := by
        by_contra hn
        exact hx (by rw [hFx, if_neg hn])
      have hDx : centerCube x ∈ D := ⟨centerCube_closedBall x, by
        change 1/4 ≤ cubeDepth (f (normalizeCube (centerCube x)))
        rwa [normalizeCube_centerCube]⟩
      have hUx : centerCube x ∈ U := by
        by_contra hn
        apply hx
        rw [hFx, if_pos hdepth]
        exact cubeChart_smul_of_le hr (hrη.trans (havoid _ ⟨hDx,hn⟩))
      obtain ⟨p, hp⟩ := mem_iUnion.mp hUx
      exact ⟨b p, (hmem _).2 ⟨p,rfl⟩, hlocal x p hp⟩
  obtain ⟨z, hz⟩ := cubeLoopFold_generated l (fun q hq => by
    obtain ⟨p, rfl⟩ := (hmem q).1 hq
    exact hb p)
  rw [hfold] at hz
  exact ⟨z, hz.trans (Quotient.sound
    (smoothPinchedLoop_homotopic f hg.continuous happrox ha hr hr')).symm⟩

end

private theorem loopPi_mul (n : ℕ) {X : Type*} [TopologicalSpace X] (x : X)
    (a b : HomotopyGroup.Pi (n+1) X x) : loopPi n x (a * b) = loopPi n x a * loopPi n x b := by
  let i : Fin (n+1) := 0
  let E := homotopyGroupEquivFundamentalGroup (X := X) (x := x) i
  let h := GenLoop.congr x (finSuccAboveEquiv i).symm
  have hEq (p : FundamentalGroup (↥(GenLoop {j // j ≠ i} X x)) GenLoop.const) :
      fgHomeo h rfl p = FundamentalGroup.map (⟨h, h.continuous⟩ : C(_, _)) GenLoop.const p := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have hmul : E (a * b) = E a * E b := by
    have he := HomotopyGroup.auxGroup_indep (X := X) (x := x) (Classical.arbitrary (Fin (n+1))) i
    have hm : a * b = (HomotopyGroup.auxGroup (X := X) (x := x) i).mul a b :=
      congrArg (fun (G : Group (HomotopyGroup.Pi (n+1) X x)) => G.mul a b) he
    rw [hm]
    exact E.apply_symm_apply _
  change fgHomeo h rfl (E (a * b)) = fgHomeo h rfl (E a) * fgHomeo h rfl (E b)
  simp only [hmul, hEq, map_mul]

private noncomputable def loopPiMulEquiv (n : ℕ) {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyGroup.Pi (n+1) X x ≃* FundamentalGroup (↥(GenLoop (Fin n) X x)) GenLoop.const :=
  { toEquiv := loopPi n x, map_mul' := loopPi_mul n x }

private def circleLoop : Path circleBase circleBase :=
  ⟨⟨Quot.mk _, continuous_quot_mk⟩, rfl, Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩⟩

private def circleLoopClass : FundamentalGroup OMA.S_mo_278462.Circle circleBase :=
  Path.Homotopic.Quotient.mk circleLoop

private theorem suspension_map_generator :
    FundamentalGroup.mapOfEq doubleSuspension doubleSuspension_base
      (Path.Homotopic.Quotient.mk circleLoop) = loopPi 2 sphereBase sphereGeneratorClass := by
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  apply GenLoop.ext
  intro v
  change cubeToSphere (Fin.cons t v) = cubeToSphere
    (Cube.insertAt (0 : Fin 3) (t, fun i => v ((finSuccAboveEquiv (0 : Fin 3)).symm i)))
  apply congrArg cubeToSphere
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [Cube.insertAt, Homeomorph.funSplitAt_symm_apply]
  · simp only [Fin.cons_succ, Cube.insertAt, Homeomorph.funSplitAt_symm_apply, dif_neg (Fin.succ_ne_zero i)]
    have hi : finSuccAboveEquiv (0 : Fin 3) i = ⟨i.succ, Fin.succ_ne_zero i⟩ :=
      Subtype.ext rfl
    rw [← hi, Equiv.symm_apply_apply]

private theorem suspensionFGSurjective :
    Function.Surjective (FundamentalGroup.mapOfEq doubleSuspension doubleSuspension_base) := by
  intro b
  obtain ⟨a, rfl⟩ := (loopPiMulEquiv 2 sphereBase).surjective b
  obtain ⟨z, rfl⟩ := cubeSpherePiThree a
  refine ⟨circleLoopClass ^ z, ?_⟩
  rw [map_zpow, show FundamentalGroup.mapOfEq doubleSuspension doubleSuspension_base circleLoopClass =
    loopPi 2 sphereBase sphereGeneratorClass from suspension_map_generator]
  exact (map_zpow (loopPiMulEquiv 2 sphereBase) sphereGeneratorClass z).symm

private theorem suspensionFiberConnected (z : HomotopyFiber doubleSuspension GenLoop.const) :
    Joined z (fiberBase doubleSuspension_base) := by
  apply fiberJoinedBaseOfSurjective doubleSuspension doubleSuspension_base suspensionFGSurjective
  let q : C(I, OMA.S_mo_278462.Circle) := ⟨Quot.mk _, continuous_quot_mk⟩
  obtain ⟨t, ht⟩ := Quot.exists_rep (fiberProj z)
  change q t = fiberProj z at ht
  rw [← ht]
  have h (s : I) : (0 : I) ≤ s := s.property.1
  have h' (s : I) : s ≤ (1 : I) := s.property.2
  refine ⟨⟨⟨fun s => q (min t (unitInterval.symm s)), by fun_prop⟩, ?_, ?_⟩⟩
  · change q (min t (unitInterval.symm 0)) = q t
    rw [unitInterval.symm_zero, min_eq_left (h' t)]
  · change q (min t (unitInterval.symm 1)) = q 0
    rw [unitInterval.symm_one, min_eq_right (h t)]

noncomputable section

open Set Metric
open scoped OnePoint

private abbrev CubeCompactification := OnePoint (CubeInterior (Fin 3))

private theorem normalizeCube_mem_interior {x : CenteredCube} (hx : x ∈ ball 0 1) :
    normalizeCube x ∈ (Cube.boundary (Fin 3))ᶜ := by
  have hc := ball_subset_closedBall hx
  rw [ball_pi _ zero_lt_one] at hx
  rintro ⟨i, h₀ | h₁⟩
  all_goals
    have hi := hx i (mem_univ i)
    change dist (x i) 0 < 1 at hi
    rw [Real.dist_eq, sub_zero, abs_lt] at hi
  · have h := congrArg Subtype.val h₀
    change (normalizeCube x i : ℝ) = 0 at h
    rw [normalizeCube_val hc] at h
    linarith [hi.1]
  · have h := congrArg Subtype.val h₁
    change (normalizeCube x i : ℝ) = 1 at h
    rw [normalizeCube_val hc] at h
    linarith [hi.2]

private noncomputable def cubeClosedCell : PartialEquiv CenteredCube CubeCompactification where
  toFun x := cubeCollapse (Fin 3) (normalizeCube x)
  invFun := OnePoint.rec 0 (fun x => centerCube x.val)
  source := ball 0 1
  target := range ((↑) : CubeInterior (Fin 3) → CubeCompactification)
  map_source' x hx := by
    rw [cubeCollapse, dif_pos (normalizeCube_mem_interior hx)]
    exact mem_range_self _
  map_target' y hy := by
    rcases hy with ⟨v, rfl⟩
    exact centerCube_mem_ball v
  left_inv' x hx := by
    rw [cubeCollapse, dif_pos (normalizeCube_mem_interior hx)]
    ext i
    change 2 * (normalizeCube x i : ℝ) - 1 = _
    rw [normalizeCube_val (ball_subset_closedBall hx)]
    ring
  right_inv' y hy := by
    rcases hy with ⟨v, rfl⟩
    change cubeCollapse (Fin 3) (normalizeCube (centerCube v.val)) = _
    rw [normalizeCube_centerCube, cubeCollapse, dif_pos v.property]

private theorem cubeClosedCell_image : cubeClosedCell '' closedBall 0 1 = univ := by
  have hs : Function.Surjective (cubeCollapse (Fin 3)) := by
    intro y
    obtain ⟨x, rfl⟩ := sphereThreeOnePoint.surjective y
    refine Quot.inductionOn x ?_
    exact fun v => ⟨v, rfl⟩
  rw [eq_univ_iff_forall]
  intro y
  obtain ⟨x, rfl⟩ := hs y
  refine ⟨centerCube x, centerCube_closedBall x, ?_⟩
  change cubeCollapse (Fin 3) (normalizeCube (centerCube x)) = _
  rw [normalizeCube_centerCube]

private theorem cubeClosedCell_boundary (x : CenteredCube) (hx : x ∈ sphere 0 1) :
    cubeClosedCell x = ∞ := by
  rw [sphere_pi _ (Or.inl zero_lt_one)] at hx
  obtain ⟨h, hc⟩ := hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  change dist (x i) 0 = 1 at hi
  rw [Real.dist_eq, sub_zero, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hi
  have h : normalizeCube x ∈ Cube.boundary (Fin 3) := by
    refine ⟨i, ?_⟩
    rcases hi with hi | hi
    · refine Or.inr (Subtype.ext ?_)
      rw [normalizeCube_val hc, hi]
      norm_num
    · refine Or.inl (Subtype.ext ?_)
      rw [normalizeCube_val hc, hi]
      norm_num
  change cubeCollapse (Fin 3) (normalizeCube x) = ∞
  simp [cubeCollapse, h]

private def cubePointCell : PartialEquiv (Fin 0 → ℝ) CubeCompactification where
  toFun _ := ∞
  invFun _ := 0
  source := ball 0 1
  target := {∞}
  map_source' _ _ := mem_singleton _
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ h := (mem_singleton_iff.mp h).symm

private abbrev SphereCell (n : ℕ) := Sum (PLift (n = 0)) (PLift (n = 3))

private noncomputable def sphereCellMap (n : ℕ) :
    SphereCell n → PartialEquiv (Fin n → ℝ) CubeCompactification
  | .inl ⟨h⟩ => h.symm ▸ cubePointCell
  | .inr ⟨h⟩ => h.symm ▸ cubeClosedCell

private theorem sphereCellMap_open (n : ℕ) (j : SphereCell n) :
    sphereCellMap n j '' ball 0 1 =
      j.elim (fun _ => {∞}) (fun _ => range ((↑) : CubeInterior (Fin 3) → CubeCompactification)) := by
  rcases j with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩
  · exact cubePointCell.image_source_eq_target
  · exact cubeClosedCell.image_source_eq_target

noncomputable def cubeCompactificationCW : CWComplex (univ : Set CubeCompactification) := by
  classical
  refine {
    cell := SphereCell
    map := sphereCellMap
    source_eq := ?_
    continuousOn := ?_
    continuousOn_symm := ?_
    pairwiseDisjoint' := ?_
    mapsTo' := ?_
    closed' := ?_
    union' := ?_ }
  · rintro n (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩) <;> rfl
  · rintro n (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩)
    · exact continuous_const.continuousOn
    · exact ((cubeCollapse_continuous _).comp normalizeCube_continuous).continuousOn
  · rintro n (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩)
    · exact continuous_const.continuousOn
    · let coe : CubeInterior (Fin 3) → CubeCompactification := (↑)
      let hi : IsEmbedding coe := OnePoint.isOpenEmbedding_coe.isEmbedding
      let e := hi.homeomorphOfSubsetRange (show range coe ⊆ range coe from Subset.rfl)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ((centerCube_continuous.comp continuous_subtype_val).comp
        (continuous_subtype_val.comp e.symm.continuous)) ?_
      rintro ⟨_, ⟨v, rfl⟩⟩
      have he : e ⟨v, mem_range_self v⟩ = ⟨coe v, mem_range_self v⟩ := rfl
      change centerCube (e.symm ⟨coe v, mem_range_self v⟩).val.val = centerCube v.val
      rw [← he, e.symm_apply_apply]
  · rintro ⟨n, j⟩ _ ⟨m, k⟩ _ hne
    change Disjoint (sphereCellMap n j '' ball 0 1) (sphereCellMap m k '' ball 0 1)
    rcases j with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩ <;> rcases k with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩
    · exact (hne rfl).elim
    · rw [sphereCellMap_open, sphereCellMap_open]
      exact disjoint_singleton_left.mpr OnePoint.infty_notMem_range_coe
    · rw [sphereCellMap_open, sphereCellMap_open]
      exact disjoint_singleton_right.mpr OnePoint.infty_notMem_range_coe
    · exact (hne rfl).elim
  · rintro n (⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩)
    · refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      rw [sphere_pi _ (Or.inl zero_lt_one)] at hx
      obtain ⟨i, _⟩ := mem_iUnion.mp hx.1
      exact Fin.elim0 i
    · letI (m : ℕ) : Fintype (SphereCell m) := Fintype.ofFinite _
      refine ⟨fun _ => Finset.univ, ?_⟩
      intro x hx
      change cubeClosedCell x ∈ _
      rw [cubeClosedCell_boundary x hx]
      simp only [mem_iUnion, exists_prop]
      refine ⟨0, by decide, Sum.inl ⟨rfl⟩, Finset.mem_univ _, ?_⟩
      exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  · intro A _ h
    simpa only [sphereCellMap, cubeClosedCell_image, inter_univ] using h 3 (Sum.inr ⟨rfl⟩)
  · apply eq_univ_iff_forall.mpr
    intro x
    refine mem_iUnion.mpr ⟨3, mem_iUnion.mpr ⟨Sum.inr ⟨rfl⟩, ?_⟩⟩
    change x ∈ cubeClosedCell '' closedBall 0 1
    rw [cubeClosedCell_image]
    exact mem_univ x

theorem cubeCompactificationT2 : T2Space CubeCompactification := by
  letI : LocallyCompactSpace (CubeInterior (Fin 3)) :=
    (isClosed_cubeBoundary (Fin 3)).isOpen_compl.locallyCompactSpace
  infer_instance

theorem cubeCompactificationPathConnected : PathConnectedSpace CubeCompactification := by
  letI : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have hq : IsQuotientMap cubeToSphere := isQuotientMap_quot_mk
  exact (sphereThreeOnePoint.surjective.comp hq.surjective).pathConnectedSpace
    (sphereThreeOnePoint.continuous.comp cubeToSphere.continuous)

theorem smoothCubeImage_denseCompl {m n : ℕ} (hmn : m < n) {f : (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) : Dense (range f)ᶜ :=
  hf.dense_compl_range_of_finrank_lt_finrank (by simpa using hmn)

private theorem cubeMap_approx_denseCompl {m n : ℕ} (hmn : m < n)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin m → ℝ) → (Fin n → ℝ), Continuous g ∧
      (∀ x, dist (g x) (f x) < ε) ∧ Dense (range g)ᶜ := by
  obtain ⟨g, hg, hdist, _⟩ :=
    hf.exists_contDiff_approx 1 (ε := fun _ => ε) continuous_const (fun _ => hε)
  exact ⟨g, hg.continuous, hdist, smoothCubeImage_denseCompl hmn hg⟩

private noncomputable def cubeSmoothPatchGeneral {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    (g : (I^N) → CenteredCube) (a : CenteredCube) (r : ℝ) (p : I × (I^N)) : SphereThree :=
  if 1/4 ≤ cubeDepth (f p.2) then
    cubeChart (r⁻¹ • ((1 - p.1.val) • cubeCoordinates (f p.2) + p.1.val • g p.2 - a))
  else sphereBase

private theorem cubeSmoothPatchGeneral_continuous {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    {g : (I^N) → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f x)) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    Continuous (cubeSmoothPatchGeneral f g a r) := by
  let depth : I × (I^N) → ℝ := fun p => cubeDepth (f p.2)
  have hdepth : Continuous depth := cubeDepth.continuous.comp (f.val.continuous.comp continuous_snd)
  letI (p : I × (I^N)) : Decidable (p ∈ {p : I × (I^N) | 1/4 ≤ cubeDepth (f p.2)}) :=
    inferInstanceAs (Decidable (1/4 ≤ cubeDepth (f p.2)))
  change Continuous ({p : I × (I^N) | 1/4 ≤ cubeDepth (f p.2)}.piecewise _ _)
  refine Continuous.piecewise ?_ ?_ continuous_const
  · intro p hp
    have hd : depth p = 1/4 := by
      have h := hdepth.frontier_preimage_subset (Ici (1/4)) hp
      simpa [frontier_Ici] using h
    obtain ⟨u, hu⟩ := Quot.exists_rep (f p.2)
    change cubeToSphere u = f p.2 at hu
    have hc : cubeCoordinates (f p.2) = centerCube u := by
      rw [← hu]
      apply cubeCoordinates_apply
      rw [hu]
      exact le_of_eq hd.symm
    have hnorm : ‖centerCube u‖ = 3/4 := by
      change cubeDepth (f p.2) = 1/4 at hd
      rw [← hu] at hd
      change 1 - ‖centerCube u‖ = 1/4 at hd
      linarith
    have happrox' := happrox p.2
    rw [hc, dist_eq_norm] at happrox'
    change cubeChart (r⁻¹ • ((1 - p.1.val) • cubeCoordinates (f p.2) +
      p.1.val • g p.2 - a)) = sphereBase
    rw [hc]
    apply cubeChart_smul_of_le hr
    let δ := p.1.val • (g p.2 - centerCube u)
    have hδ : ‖δ‖ < 1/8 := by
      rw [show δ = p.1.val • (g p.2 - centerCube u) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans_lt happrox'
    have hw : (1 - p.1.val) • centerCube u + p.1.val • g p.2 = centerCube u + δ := by
      dsimp [δ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hw, add_sub_assoc]
    have h₁ := norm_sub_le δ a
    have h₂ := norm_add_le (centerCube u + (δ - a)) (-(δ - a))
    rw [add_neg_cancel_right, norm_neg, hnorm] at h₂
    linarith
  · have hc : Continuous (fun p : I × (I^N) => cubeCoordinates (f p.2)) :=
      cubeCoordinates.continuous.comp (f.val.continuous.comp continuous_snd)
    have ht : Continuous (fun p : I × (I^N) => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact cubeChart.continuous.comp ((continuous_const (y := r⁻¹)).smul
      ((((continuous_const.sub ht).smul hc).add
        (ht.smul (hg.comp continuous_snd))).sub continuous_const))

private theorem cubeSmoothPatchGeneral_boundary {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    (g : (I^N) → CenteredCube) (a : CenteredCube) (r : ℝ) (t : I)
    (x : I^N) (hx : x ∈ Cube.boundary N) :
    cubeSmoothPatchGeneral f g a r (t, x) = sphereBase := by
  unfold cubeSmoothPatchGeneral
  rw [GenLoop.boundary f x hx, cubeDepth_base]
  norm_num

private noncomputable def smoothPinchedLoopGeneral {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    {g : (I^N) → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f x)) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    ↥(GenLoop N SphereThree sphereBase) :=
  ⟨⟨fun x => cubeSmoothPatchGeneral f g a r (1, x), (cubeSmoothPatchGeneral_continuous f hg happrox ha hr hr').comp
    (continuous_const.prodMk continuous_id)⟩, cubeSmoothPatchGeneral_boundary f g a r 1⟩

private theorem smoothPinchedLoopGeneral_apply {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    {g : (I^N) → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f x)) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (x : I^N) : smoothPinchedLoopGeneral f hg happrox ha hr hr' x =
      if 1/4 ≤ cubeDepth (f x) then cubeChart (r⁻¹ • (g x - a)) else sphereBase := by
  change cubeSmoothPatchGeneral f g a r (1, x) = _
  unfold cubeSmoothPatchGeneral
  simp

private theorem smoothPinchedLoopGeneral_homotopic {N : Type*} (f : ↥(GenLoop N SphereThree sphereBase))
    {g : (I^N) → CenteredCube} (hg : Continuous g)
    (happrox : ∀ x, dist (g x) (cubeCoordinates (f x)) < 1/8)
    {a : CenteredCube} (ha : ‖a‖ < 1/8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    GenLoop.Homotopic f (smoothPinchedLoopGeneral f hg happrox ha hr hr') := by
  have har : ‖a‖ + r ≤ 1 := by linarith
  let P := spherePinch hr har
  let f' : ↥(GenLoop N SphereThree sphereBase) :=
    ⟨⟨fun x => P (1, f x), P.continuous.comp (continuous_const.prodMk f.val.continuous)⟩,
      fun x hx => by
        change P (1, f x) = sphereBase
        rw [GenLoop.boundary f x hx]
        exact spherePinch_boundary hr har 1⟩
  have h : GenLoop.Homotopic f f' := ⟨{
    toFun := fun p => P (p.1, f p.2)
    continuous_toFun := P.continuous.comp (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))
    map_zero_left := fun x => spherePinch_zero hr har (f x)
    map_one_left := fun _ => rfl
    prop' := fun t x hx => by
      change P (t, f x) = f x
      rw [GenLoop.boundary f x hx]
      exact spherePinch_boundary hr har t }⟩
  refine h.trans ⟨{
    toFun := cubeSmoothPatchGeneral f g a r
    continuous_toFun := cubeSmoothPatchGeneral_continuous f hg happrox ha hr hr'
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := fun t x hx => by
      change cubeSmoothPatchGeneral f g a r (t, x) = f' x
      rw [cubeSmoothPatchGeneral_boundary f g a r t x hx, GenLoop.boundary f' x hx] }⟩
  intro x
  change cubeSmoothPatchGeneral f g a r (0, x) = P (1, f x)
  obtain ⟨u, hu⟩ := Quot.exists_rep (f x)
  change cubeToSphere u = f x at hu
  rw [← hu]
  rw [show P (1, cubeToSphere u) = _ from spherePinch_one hr har u]
  unfold cubeSmoothPatchGeneral
  rw [← hu]
  split_ifs with h₁
  · rw [cubeCoordinates_apply h₁]
    simp
  · symm
    apply cubeChart_smul_of_le hr
    change ¬ 1/4 ≤ 1 - ‖centerCube u‖ at h₁
    linarith [norm_sub_norm_le (centerCube u) a]

private theorem sphereCubePiBelowThree (n : ℕ) (hn : n < 3) :
    Subsingleton (HomotopyGroup.Pi n SphereThree sphereBase) := by
  classical
  have null (f : ↥(GenLoop (Fin n) SphereThree sphereBase)) :
      GenLoop.Homotopic f GenLoop.const := by
    let toCube (x : Fin n → ℝ) : I^Fin n := fun i =>
      ⟨max 0 (min 1 (x i)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let fromCube (x : I^Fin n) : Fin n → ℝ := fun i => (x i : ℝ)
    have htoCube : Continuous toCube := by
      apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact continuous_const.max (continuous_const.min (continuous_apply i))
    have hfromCube : Continuous fromCube :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    have hcancel (x : I^Fin n) : toCube (fromCube x) = x := by
      funext i
      apply Subtype.ext
      change max 0 (min 1 (x i : ℝ)) = (x i : ℝ)
      rw [min_eq_right (x i).property.2, max_eq_right (x i).property.1]
    let G := cubeCoordinates.continuous.comp (f.val.continuous.comp htoCube)
    obtain ⟨g, hg, hdist, hcompl⟩ := cubeMap_approx_denseCompl hn G
      (show (0 : ℝ) < 1/8 by norm_num)
    obtain ⟨a, ha, ha'⟩ := (dense_iff_inter_open.mp hcompl) (ball 0 (1/8)) isOpen_ball
      ⟨0, mem_ball_self (by norm_num)⟩
    let gc := g ∘ fromCube
    have hgc : Continuous gc := hg.comp hfromCube
    have happ (x : I^Fin n) : dist (gc x) (cubeCoordinates (f x)) < 1/8 := by
      change dist (g (fromCube x)) (cubeCoordinates (f.val x)) < 1/8
      simpa only [Function.comp_apply, hcancel, gc] using hdist (fromCube x)
    have haNorm : ‖a‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using ha
    obtain ⟨x, _, hx⟩ := (isCompact_univ : IsCompact (univ : Set (I^Fin n))).exists_isMinOn
      ⟨0, mem_univ _⟩ (hgc.sub continuous_const).norm.continuousOn
    have hpos : 0 < ‖gc x - a‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => ha' ⟨fromCube x, he⟩))
    let r := min (1/4) ‖gc x - a‖
    have hr : 0 < r := lt_min (by norm_num) hpos
    have hr' : r ≤ 1/4 := min_le_left _ _
    have heq : smoothPinchedLoopGeneral f hgc happ haNorm hr hr' = GenLoop.const := by
      apply GenLoop.ext
      intro y
      rw [smoothPinchedLoopGeneral_apply]
      split_ifs
      · apply cubeChart_smul_of_le hr
        exact (min_le_right _ _).trans (hx (mem_univ y))
      · rfl
    rw [← heq]
    exact smoothPinchedLoopGeneral_homotopic f hgc happ haNorm hr hr'
  refine ⟨fun g h => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep g
  obtain ⟨g, rfl⟩ := Quotient.exists_rep h
  exact (Quotient.sound (null f)).trans (Quotient.sound (null g)).symm

section

private theorem cubeDepth_chart {v : CenteredCube} (hv : ‖v‖ ≤ 1) :
    cubeDepth (cubeChart v) = 1 - ‖v‖ := by
  change 1 - ‖centerCube (normalizeCube v)‖ = _
  rw [centerCube_normalizeCube hv]

private theorem cubeCoordinates_chart {v : CenteredCube} (hv : ‖v‖ ≤ 3/4) :
    cubeCoordinates (cubeChart v) = v := by
  have hv' : ‖v‖ ≤ 1 := hv.trans (by norm_num)
  change cubeCoordinates (cubeToSphere (normalizeCube v)) = v
  rw [cubeCoordinates_apply, centerCube_normalizeCube hv']
  change (1/4 : ℝ) ≤ cubeDepth (cubeChart v)
  rw [cubeDepth_chart hv']
  linarith

private abbrev FrameAmbient := Fin 4 → ℝ

private def frameRho (x : FrameAmbient) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

private def frameDenom (x : FrameAmbient) : ℝ := max (1/4) (frameRho x)

/- The first coordinate measures distance from the circle along the radius.
The remaining two rotate the last two coordinates once along the circle. -/
private def frameRaw (x : FrameAmbient) : CenteredCube :=
  ![frameRho x - 1/2, (x 0 * x 2 - x 1 * x 3) / frameDenom x,
    (x 1 * x 2 + x 0 * x 3) / frameDenom x]

private theorem frameRho_sq (x : FrameAmbient) : frameRho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem frameRaw_continuous : Continuous frameRaw := by
  have hρ : Continuous frameRho := by unfold frameRho; fun_prop
  have hD : Continuous frameDenom := continuous_const.max hρ
  have hpos (x : FrameAmbient) : frameDenom x ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1/4).trans_le (le_max_left _ _))
  apply continuous_pi
  intro i
  fin_cases i
  · exact hρ.sub continuous_const
  · apply Continuous.div _ hD hpos
    fun_prop
  · apply Continuous.div _ hD hpos
    fun_prop

private theorem frameRaw_sq (x : FrameAmbient) (h : 1/4 ≤ frameRho x) :
    frameRaw x 1 ^ 2 + frameRaw x 2 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  change ((x 0 * x 2 - x 1 * x 3) / frameDenom x)^2 +
    ((x 1 * x 2 + x 0 * x 3) / frameDenom x)^2 = _
  have hpos : 0 < frameRho x := (by norm_num : (0 : ℝ) < 1/4).trans_le h
  rw [frameDenom, max_eq_right h]
  field_simp
  rw [frameRho_sq]
  ring

private theorem frameRaw_zero_iff (x : FrameAmbient) :
    frameRaw x = 0 ↔ x 0 ^ 2 + x 1 ^ 2 = 1/4 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro hz
    have hz0 : frameRho x - 1/2 = 0 := congrFun hz 0
    have hρ : frameRho x = 1/2 := by linarith
    have hsum := frameRho_sq x
    rw [hρ] at hsum
    norm_num at hsum
    have h := frameRaw_sq x (by rw [hρ]; norm_num)
    rw [hz] at h
    simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
    refine ⟨hsum.symm, ?_, ?_⟩
    · nlinarith [sq_nonneg (x 3)]
    · nlinarith [sq_nonneg (x 2)]
  · rintro ⟨h, h2, h3⟩
    have hρ : frameRho x = 1/2 := by
      have h0 : 0 ≤ frameRho x := Real.sqrt_nonneg _
      have hs := (frameRho_sq x).trans h
      nlinarith
    funext i
    fin_cases i
    · change frameRho x - 1/2 = 0
      rw [hρ, sub_self]
    · change (x 0 * x 2 - x 1 * x 3) / frameDenom x = 0
      simp [h2, h3]
    · change (x 1 * x 2 + x 0 * x 3) / frameDenom x = 0
      simp [h2, h3]

private theorem frameRaw_boundary (x : FrameAmbient) (i : Fin 4) (hi : |x i| = 1) :
    1/8 ≤ ‖frameRaw x‖ := by
  by_contra h
  push_neg at h
  have hsmall (i : Fin 3) : |frameRaw x i| < 1/8 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (frameRaw x) i).trans_lt h
  have h₀ : |frameRho x - 1/2| < 1/8 := hsmall 0
  rw [abs_lt] at h₀
  have hρ : 3/8 < frameRho x := by linarith [h₀.1]
  have hρ' : frameRho x < 5/8 := by linarith [h₀.2]
  have hρ0 : 0 ≤ frameRho x := hρ.le.trans' (by norm_num)
  have hs := frameRho_sq x
  have hpow {a : ℝ} (ha : |a| = 1) : a ^ 2 = 1 := by
    rw [← sq_abs, ha, one_pow]
  fin_cases i
  · have h0 : x 0 ^ 2 = 1 := hpow hi
    nlinarith [sq_nonneg (x 1), mul_nonneg hρ0 (sub_nonneg.mpr hρ'.le)]
  · have h1 : x 1 ^ 2 = 1 := hpow hi
    nlinarith [sq_nonneg (x 0), mul_nonneg hρ0 (sub_nonneg.mpr hρ'.le)]
  · have h2 : x 2 ^ 2 = 1 := hpow hi
    have hrot := frameRaw_sq x (by linarith)
    have hA := abs_lt.mp (hsmall 1)
    have hB := abs_lt.mp (hsmall 2)
    have hb {a : ℝ} (ha : -(1/8 : ℝ) < a ∧ a < 1/8) : a ^ 2 < (1/8)^2 := by
      nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1/8 + a by linarith [ha.1])]
    linarith [hb hA, hb hB, sq_nonneg (x 3)]
  · have h3 : x 3 ^ 2 = 1 := hpow hi
    have hrot := frameRaw_sq x (by linarith)
    have hA := abs_lt.mp (hsmall 1)
    have hB := abs_lt.mp (hsmall 2)
    have hb {a : ℝ} (ha : -(1/8 : ℝ) < a ∧ a < 1/8) : a ^ 2 < (1/8)^2 := by
      nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1/8 + a by linarith [ha.1])]
    linarith [hb hA, hb hB, sq_nonneg (x 2)]

private def twistedCircleLoop : ↥(GenLoop (Fin 4) SphereThree sphereBase) :=
  let e : (I^Fin 4) → FrameAmbient := fun x i => 2 * (x i : ℝ) - 1
  have he : Continuous e := by
    apply continuous_pi
    intro i
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  ⟨⟨fun x => cubeChart ((1/8 : ℝ)⁻¹ • frameRaw (e x)),
    cubeChart.continuous.comp ((frameRaw_continuous.comp he).const_smul ((1/8 : ℝ)⁻¹))⟩,
    fun x hx => by
      apply cubeChart_smul_of_le (by norm_num)
      obtain ⟨i, hi | hi⟩ := hx
      all_goals
        apply frameRaw_boundary (e x) i
        norm_num [e, hi]⟩

open Filter

private theorem frameDeriv_formula (x v : FrameAmbient) (hx : frameRaw x = 0) :
    fderiv ℝ frameRaw x v =
      ![2 * (x 0 * v 0 + x 1 * v 1), 2 * (x 0 * v 2 - x 1 * v 3),
        2 * (x 1 * v 2 + x 0 * v 3)] := by
  obtain ⟨h01, h2, h3⟩ := (frameRaw_zero_iff x).mp hx
  have hρ : frameRho x = 1/2 := by
    have h : frameRho x - 1/2 = 0 := congrFun hx 0
    linarith
  have hρpos : frameRho x ≠ 0 := by rw [hρ]; norm_num
  have hD : frameDenom =ᶠ[𝓝 x] frameRho := by
    have hc : Continuous frameRho := by unfold frameRho; fun_prop
    have ht : x ∈ {w | (1/4 : ℝ) < frameRho w} := by
      change 1/4 < frameRho x
      rw [hρ]; norm_num
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds ht] with w hw
    exact max_eq_right (show 1/4 ≤ frameRho w from le_of_lt hw)
  let p (i : Fin 4) : FrameAmbient →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hp (i : Fin 4) : HasFDerivAt (fun z : FrameAmbient => z i) (p i) x :=
    (p i).hasFDerivAt
  have hs := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hr := hs.sqrt (by change x 0 ^ 2 + x 1 ^ 2 ≠ 0; rw [h01]; norm_num)
  have hr' : HasFDerivAt frameRho _ x := hr
  have hd := hr'.congr_of_eventuallyEq hD
  have ht0 : HasFDerivAt (fun z => frameRaw z 0) _ x := hr'.sub_const (1/2)
  have hden : frameDenom x = 1/2 := hD.eq_of_nhds.trans hρ
  have hden0 : frameDenom x ≠ 0 := by rw [hden]; norm_num
  have hinv : HasFDerivAt (fun z : FrameAmbient => (frameDenom z)⁻¹) _ x :=
    (hasFDerivAt_inv (𝕜 := ℝ) hden0).comp x hd
  have he1 : (fun z => frameRaw z 1) =ᶠ[𝓝 x]
      (fun z => (z 0 * z 2 - z 1 * z 3) * (frameDenom z)⁻¹) :=
    Filter.Eventually.of_forall (fun _ => div_eq_mul_inv _ _)
  have he2 : (fun z => frameRaw z 2) =ᶠ[𝓝 x]
      (fun z => (z 1 * z 2 + z 0 * z 3) * (frameDenom z)⁻¹) :=
    Filter.Eventually.of_forall (fun _ => div_eq_mul_inv _ _)
  have ht1 := ((((hp 0).mul (hp 2)).sub ((hp 1).mul (hp 3))).mul hinv).congr_of_eventuallyEq he1
  have ht2 := ((((hp 1).mul (hp 2)).add ((hp 0).mul (hp 3))).mul hinv).congr_of_eventuallyEq he2
  have ha (i : Fin 3) : DifferentiableAt ℝ (fun z => frameRaw z i) x := by
    fin_cases i
    · exact ht0.differentiableAt
    · exact ht1.differentiableAt
    · exact ht2.differentiableAt
  rw [show fderiv ℝ frameRaw x = ContinuousLinearMap.pi
    (fun i => fderiv ℝ (fun z => frameRaw z i) x) from fderiv_pi ha]
  funext i
  rw [ContinuousLinearMap.pi_apply]
  fin_cases i
  · change fderiv ℝ (fun z => frameRaw z 0) x v = 2 * (x 0 * v 0 + x 1 * v 1)
    rw [ht0.fderiv]
    change ((1 / (2 * frameRho x)) • ((2 • x 0 ^ (2 - 1)) • p 0 +
      (2 • x 1 ^ (2 - 1)) • p 1)) v = _
    simp [hρ, p, two_nsmul] <;> ring
  · change fderiv ℝ (fun z => frameRaw z 1) x v = 2 * (x 0 * v 2 - x 1 * v 3)
    rw [ht1.fderiv]
    norm_num [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, h2, h3, hden, p] <;> ring
  · change fderiv ℝ (fun z => frameRaw z 2) x v = 2 * (x 1 * v 2 + x 0 * v 3)
    rw [ht2.fderiv]
    norm_num [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, h2, h3, hden, p] <;> ring

private theorem frameDeriv_surjective (x : FrameAmbient) (hx : frameRaw x = 0) :
    Function.Surjective (fderiv ℝ frameRaw x) := by
  obtain ⟨h01, _, _⟩ := (frameRaw_zero_iff x).mp hx
  intro z
  refine ⟨![2 * x 0 * z 0, 2 * x 1 * z 0, 2 * (x 0 * z 1 + x 1 * z 2),
    2 * (-x 1 * z 1 + x 0 * z 2)], ?_⟩
  rw [frameDeriv_formula _ _ hx]
  funext i
  fin_cases i
  · change 2 * (x 0 * (2 * x 0 * z 0) + x 1 * (2 * x 1 * z 0)) = z 0
    linear_combination 4 * z 0 * h01
  · change 2 * (x 0 * (2 * (x 0 * z 1 + x 1 * z 2)) - x 1 * (2 * (-x 1 * z 1 + x 0 * z 2))) = z 1
    linear_combination 4 * z 1 * h01
  · change 2 * (x 1 * (2 * (x 0 * z 1 + x 1 * z 2)) + x 0 * (2 * (-x 1 * z 1 + x 0 * z 2))) = z 2
    linear_combination 4 * z 2 * h01

private theorem frameRaw_smooth_nearCore {x : FrameAmbient} (hx : 1/4 < frameRho x) :
    ContDiffAt ℝ ↑(⊤ : ℕ∞) frameRaw x := by
  have hρ : ContDiffAt ℝ ↑(⊤ : ℕ∞) frameRho x := by
    unfold frameRho
    apply ContDiffAt.sqrt
    · fun_prop
    · have hs := frameRho_sq x
      rw [← hs]
      exact pow_ne_zero 2 (ne_of_gt ((by norm_num : (0 : ℝ) < 1/4).trans hx))
  have hD : ContDiffAt ℝ ↑(⊤ : ℕ∞) frameDenom x := by
    apply hρ.congr_of_eventuallyEq
    have hc : Continuous frameRho := by unfold frameRho; fun_prop
    have ht : x ∈ {w | (1/4 : ℝ) < frameRho w} := hx
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds ht] with w hw
    exact max_eq_right (show 1/4 ≤ frameRho w from le_of_lt hw)
  have hz : frameDenom x ≠ 0 := by
    unfold frameDenom
    rw [max_eq_right hx.le]
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1/4).trans hx)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hρ.sub contDiffAt_const
  · refine ContDiffAt.div ?_ hD hz
    fun_prop
  · refine ContDiffAt.div ?_ hD hz
    fun_prop

private def frameCirclePoint (θ : ℝ) : FrameAmbient :=
  ![Real.cos θ / 2, Real.sin θ / 2, 0, 0]

private theorem frameCirclePoint_zero (θ : ℝ) : frameRaw (frameCirclePoint θ) = 0 := by
  apply (frameRaw_zero_iff _).mpr
  refine ⟨?_, rfl, rfl⟩
  change (Real.cos θ / 2)^2 + (Real.sin θ / 2)^2 = 1/4
  nlinarith [Real.sin_sq_add_cos_sq θ]

open Set Metric Filter
open scoped NNReal ENNReal Topology

namespace RegularAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Rows (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  Fin n → E →L[ℝ] ℝ

abbrev Parameters (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  Rows E n × (Fin n → ℝ)

abbrev ChartDomain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E × ((Fin n → ℝ) × Rows E n)

private def row {n : ℕ} (i : Fin n) (L : E →L[ℝ] (Fin n → ℝ)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp L

private noncomputable def chartRows {n : ℕ} (F : E → Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (z : ChartDomain E n) : Rows E (n + 1) :=
  i.insertNth
    (-row i (fderiv ℝ F z.1) -
      ∑ j, z.2.1 j • (row (i.succAbove j) (fderiv ℝ F z.1) + z.2.2 j)) z.2.2

private noncomputable def chart {n : ℕ} (F : E → Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (z : ChartDomain E n) : Parameters E (n + 1) :=
  (chartRows F i z, fun j => -F z.1 j - chartRows F i z j z.1)

private theorem dual_coordinates {n : ℕ} (l : Module.Dual ℝ (Fin n → ℝ)) (z : Fin n → ℝ) :
    l z = ∑ j, l (Pi.single j 1) * z j := by
  classical
  have hz : (∑ j, z j • Pi.single j (1 : ℝ)) = z := by
    ext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply, mul_ite]
  conv_lhs => rw [← hz]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem mem_chart {n : ℕ} {F : E → Fin (n + 1) → ℝ} {x : E}
    {p : Parameters E (n + 1)}
    (hz : F x + (ContinuousLinearMap.pi p.1) x + p.2 = 0)
    (hsing : ¬ Function.Surjective (fderiv ℝ F x + ContinuousLinearMap.pi p.1)) :
    ∃ i : Fin (n + 1), ∃ c : Fin n → ℝ,
      chart F i (x, c, fun j => p.1 (i.succAbove j)) = p := by
  classical
  let L : E →L[ℝ] (Fin (n + 1) → ℝ) := fderiv ℝ F x + ContinuousLinearMap.pi p.1
  have hR : LinearMap.range L.toLinearMap ≠ ⊤ :=
    fun h => hsing (LinearMap.range_eq_top.mp h)
  have hD : (LinearMap.range L.toLinearMap).dualAnnihilator ≠ ⊥ :=
    fun h => hR (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨l, hl, hl'⟩ := SetLike.not_le_iff_exists.mp (show
      ¬ (LinearMap.range L.toLinearMap).dualAnnihilator ≤ ⊥ from
        fun h => hD (le_antisymm h bot_le))
  have hl0 : l ≠ 0 := by simpa using hl'
  have hlL (v : E) : l (L v) = 0 :=
    (Submodule.mem_dualAnnihilator (φ := l)).mp hl _ (LinearMap.mem_range_self _ v)
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), l (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply hl0
    ext z
    simp [dual_coordinates l z, h]
  let c (j : Fin n) : ℝ := l (Pi.single (i.succAbove j) 1) / l (Pi.single i 1)
  let z : ChartDomain E n := (x, c, fun j => p.1 (i.succAbove j))
  have hrows : chartRows F i z = p.1 := by
    apply funext
    refine (Fin.forall_iff_succAbove (P := fun k => chartRows F i z k = p.1 k) i).mpr ⟨?_, ?_⟩
    · rw [chartRows, Fin.insertNth_apply_same]
      ext v
      have h := hlL v
      rw [dual_coordinates, Fin.sum_univ_succAbove _ i] at h
      change l (Pi.single i 1) * ((fderiv ℝ F x) v i + p.1 i v) +
        (∑ j : Fin n, l (Pi.single (i.succAbove j) 1) *
          ((fderiv ℝ F x) v (i.succAbove j) + p.1 (i.succAbove j) v)) = 0 at h
      change (-row i (fderiv ℝ F x) -
        ∑ j, c j • (row (i.succAbove j) (fderiv ℝ F x) + p.1 (i.succAbove j))) v = p.1 i v
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, row, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, c]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp
      linear_combination -h
    · intro j
      rw [chartRows, Fin.insertNth_apply_succAbove]
  refine ⟨i, c, Prod.ext hrows ?_⟩
  change (fun j => -F x j - chartRows F i z j x) = p.2
  rw [hrows]
  funext j
  have h := congrFun hz j
  change F x j + p.1 j x + p.2 j = 0 at h
  linarith

private theorem chart_smooth {n : ℕ} {F : E → Fin (n + 1) → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (i : Fin (n + 1)) :
    ContDiffOn ℝ 1 (chart F i) (Prod.fst ⁻¹' U) := by
  let S : Set (ChartDomain E n) := Prod.fst ⁻¹' U
  have hf : ContDiffOn ℝ 1 (fun z : ChartDomain E n => F z.1) S :=
    (hF.of_le (by norm_num)).comp (by fun_prop) (fun _ hz => hz)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    (hF.fderivWithin hU.uniqueDiffOn (by norm_num)).congr
      (fun _ hx => (fderivWithin_of_isOpen hU hx).symm)
  have hrow (j : Fin (n + 1)) :
      ContDiffOn ℝ 1 (fun z : ChartDomain E n => row j (fderiv ℝ F z.1)) S := by
    have hcomp := (ContinuousLinearMap.compL ℝ E (Fin (n + 1) → ℝ) ℝ
        (ContinuousLinearMap.proj j)).contDiff (n := 1)
    exact hcomp.comp_contDiffOn (hD.comp (by fun_prop) (fun _ hz => hz))
  have hrows : ContDiffOn ℝ 1 (chartRows F i) S := by
    apply contDiffOn_pi.mpr
    refine (Fin.forall_iff_succAbove
      (P := fun j => ContDiffOn ℝ 1 (fun z : ChartDomain E n => chartRows F i z j) S) i).mpr
      ⟨?_, ?_⟩
    · simp only [chartRows, Fin.insertNth_apply_same]
      refine (hrow i).neg.sub (ContDiffOn.sum fun j _ => ?_)
      exact (by fun_prop : ContDiffOn ℝ 1 (fun z : ChartDomain E n => z.2.1 j) S).smul
        ((hrow (i.succAbove j)).add (by fun_prop))
    · intro j
      simp only [chartRows, Fin.insertNth_apply_succAbove]
      fun_prop
  apply hrows.prodMk
  apply contDiffOn_pi.mpr
  intro j
  exact ((contDiffOn_pi.mp hf j).neg).sub
    ((contDiffOn_pi.mp hrows j).clm_apply (by fun_prop))

private theorem parameter_finranks (n : ℕ) :
    Module.finrank ℝ (ChartDomain E n) < Module.finrank ℝ (Parameters E (n + 1)) := by
  have hdual : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
      (Module.finrank_linearMap_self ℝ ℝ E)
  simp only [ChartDomain, Parameters, Rows, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdual]
  change Module.finrank ℝ E + (n + n * Module.finrank ℝ E) <
    (n + 1) * Module.finrank ℝ E + (n + 1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem dense_regular {n : ℕ} {F : E → Fin (n + 1) → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    Dense {p : Parameters E (n + 1) | ∀ x ∈ U,
      F x + (ContinuousLinearMap.pi p.1) x + p.2 = 0 →
      Function.Surjective (fderiv ℝ F x + ContinuousLinearMap.pi p.1)} := by
  let S : Set (ChartDomain E n) := Prod.fst ⁻¹' U
  let B : Set (Parameters E (n + 1)) := ⋃ i, chart F i '' S
  have hS : IsOpen S := hU.preimage continuous_fst
  have hdim (i : Fin (n + 1)) :
      dimH (chart F i '' S) ≤ Module.finrank ℝ (ChartDomain E n) := by
    calc
      _ ≤ dimH S := by
        have h := dimH_image_le_of_locally_holder_on (r := 1) (f := chart F i)
          (s := S) zero_lt_one
        rw [ENNReal.coe_one, div_one] at h
        apply h
        intro z hz
        obtain ⟨C, t, ht, hLip⟩ :=
          ((chart_smooth hU hF i).contDiffAt (hS.mem_nhds hz)).exists_lipschitzOnWith
        exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hLip.holderOnWith⟩
      _ ≤ _ := Real.dimH_univ_eq_finrank (ChartDomain E n) ▸ dimH_mono (subset_univ S)
  have hB : dimH B < Module.finrank ℝ (Parameters E (n + 1)) := by
    rw [show dimH B = ⨆ i, dimH (chart F i '' S) from dimH_iUnion _]
    exact (iSup_le hdim).trans_lt (by exact_mod_cast parameter_finranks (E := E) n)
  apply (dense_compl_of_dimH_lt_finrank hB).mono
  intro p hp x hx hz
  by_contra hs
  obtain ⟨i, c, hc⟩ := mem_chart hz hs
  exact hp (mem_iUnion.mpr ⟨i, (x, c, fun j => p.1 (i.succAbove j)), hx, hc⟩)

theorem exists_regular_cutoff {n : ℕ} {G : E → Fin (n + 1) → ℝ} {χ : E → ℝ}
    (hG : ContDiff ℝ 2 G) (hχ : ContDiff ℝ 2 χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Parameters E (n + 1), ‖p‖ < ε ∧ ∀ x, χ x ≠ 0 →
      G x + χ x • ((ContinuousLinearMap.pi p.1) x + p.2) = 0 →
      Function.Surjective (fderiv ℝ
        (fun y => G y + χ y • ((ContinuousLinearMap.pi p.1) y + p.2)) x) := by
  let U := {x | χ x ≠ 0}
  let F := fun x => (χ x)⁻¹ • G x
  have hU : IsOpen U := isOpen_ne_fun hχ.continuous continuous_const
  have hF : ContDiffOn ℝ 2 F U :=
    (hχ.contDiffOn.inv fun _ hx => hx).smul hG.contDiffOn
  obtain ⟨p, hp, hpU⟩ := (dense_iff_inter_open.mp (dense_regular hU hF))
    (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  refine ⟨p, by simpa using hp, ?_⟩
  intro x hx hzero
  let A := ContinuousLinearMap.pi p.1
  let Fp := fun y => F y + A y + p.2
  let Gp := fun y => G y + χ y • (A y + p.2)
  have heq (y : E) (hy : y ∈ U) : Gp y = χ y • Fp y := by
    change χ y ≠ 0 at hy
    simp [Gp, Fp, F, smul_add, smul_smul, hy, add_assoc]
  have hzero' : Fp x = 0 := by
    change Gp x = 0 at hzero
    rw [heq x hx, smul_eq_zero] at hzero
    exact hzero.resolve_left hx
  have hsurj : Function.Surjective (fderiv ℝ F x + A) := hpU x hx hzero'
  have hderivF : HasFDerivAt Fp (fderiv ℝ F x + A) x :=
    ((((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt).add
      A.hasFDerivAt).add_const p.2
  have hderivG : HasFDerivAt Gp (χ x • (fderiv ℝ F x + A)) x := by
    have hp := ((hχ.differentiable (by norm_num) x).hasFDerivAt).smul hderivF
    have he : Gp =ᶠ[𝓝 x] (fun y => χ y • Fp y) :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => heq y hy
    have hp' : HasFDerivAt (fun y => χ y • Fp y) (χ x • (fderiv ℝ F x + A)) x := by
      simpa only [hzero', ContinuousLinearMap.smulRight_zero, add_zero, zero_add] using! hp
    exact hp'.congr_of_eventuallyEq he
  change Function.Surjective (fderiv ℝ Gp x)
  rw [hderivG.fderiv]
  intro z
  obtain ⟨v, hv⟩ := hsurj ((χ x)⁻¹ • z)
  refine ⟨v, ?_⟩
  change χ x • ((fderiv ℝ F x + A) v) = z
  rw [hv, smul_smul, mul_inv_cancel₀ hx, one_smul]

end RegularAffine

private abbrev FillingAmbient := ℝ × FrameAmbient

private def fillingTime (t : ℝ) : I :=
  ⟨max 0 (min 1 (2 * t - 1/2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem fillingTime_continuous : Continuous fillingTime := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min (by fun_prop))

private theorem fillingTime_zero {t : ℝ} (h : t ≤ 1/4) : fillingTime t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (2 * t - 1/2)) = 0
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem fillingTime_one : fillingTime 1 = 1 := by
  apply Subtype.ext
  norm_num [fillingTime]

private def fillingCube (x : FrameAmbient) : I^Fin 4 :=
  fun i => ⟨max 0 (min 1 ((x i + 1) / 2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem fillingCube_continuous : Continuous fillingCube := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min (by fun_prop))

private theorem fillingCube_center {x : FrameAmbient} (hx : ‖x‖ ≤ 1) :
    (fun i => 2 * (fillingCube x i : ℝ) - 1) = x := by
  funext i
  have h := abs_le.mp (show |x i| ≤ 1 from (norm_le_pi_norm x i).trans hx)
  change 2 * max 0 (min 1 ((x i + 1) / 2)) - 1 = x i
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private theorem fillingCube_boundary {x : FrameAmbient} (hx : ‖x‖ = 1) :
    fillingCube x ∈ Cube.boundary (Fin 4) := by
  have hbound (i : Fin 4) : |x i| ≤ 1 := (norm_le_pi_norm x i).trans_eq hx
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, |x i| = 1 := by
    by_contra! h
    have hlt : ‖x‖ < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (fun j => lt_of_le_of_ne (hbound j) (h j))
    linarith
  refine ⟨i, ?_⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi with h | h
  · right
    apply Subtype.ext
    change max 0 (min 1 ((x i + 1) / 2)) = 1
    norm_num [h]
  · left
    apply Subtype.ext
    change max 0 (min 1 ((x i + 1) / 2)) = 0
    norm_num [h]

private theorem frameRaw_small {x : FrameAmbient} (hx : ‖frameRaw x‖ ≤ 1/8) :
    1/4 < frameRho x ∧ ‖x‖ ≤ 3/4 := by
  have hval (j : Fin 3) : |frameRaw x j| ≤ 1/8 := (norm_le_pi_norm _ j).trans hx
  have hrange := abs_le.mp (show |frameRho x - 1/2| ≤ 1/8 from hval 0)
  have hlo : 1/4 < frameRho x := by linarith [hrange.1]
  have hhi : frameRho x ≤ 5/8 := by linarith [hrange.2]
  have hρ2 : frameRho x ^ 2 ≤ (5/8 : ℝ)^2 := by
    gcongr
  have hsq (j : Fin 3) : frameRaw x j ^ 2 ≤ (1/8 : ℝ)^2 := by
    rw [← sq_abs]
    gcongr
    exact hval j
  have hp := frameRho_sq x
  have hq := frameRaw_sq x hlo.le
  refine ⟨hlo, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_⟩
  change |x i| ≤ 3/4
  apply (abs_le_of_sq_le_sq' _ (by norm_num : (0 : ℝ) ≤ 3/4)).2
  rw [sq_abs]
  fin_cases i
  · change x 0 ^ 2 ≤ _
    nlinarith [sq_nonneg (x 1)]
  · change x 1 ^ 2 ≤ _
    nlinarith [sq_nonneg (x 0)]
  · change x 2 ^ 2 ≤ _
    nlinarith [hsq 1, hsq 2, sq_nonneg (x 3)]
  · change x 3 ^ 2 ≤ _
    nlinarith [hsq 1, hsq 2, sq_nonneg (x 2)]

private def frameValue (x : FrameAmbient) : CenteredCube := (8 : ℝ) • frameRaw x

private theorem frameValue_norm (x : FrameAmbient) : ‖frameValue x‖ = 8 * ‖frameRaw x‖ := by
  rw [frameValue, norm_smul]
  norm_num

private theorem frameValue_continuous : Continuous frameValue := frameRaw_continuous.const_smul (8 : ℝ)

private theorem frameValue_smooth {x : FrameAmbient} (hx : ‖frameValue x‖ ≤ 1) :
    ContDiffAt ℝ ↑(⊤ : ℕ∞) frameValue x := by
  have h := frameValue_norm x
  exact (frameRaw_smooth_nearCore (frameRaw_small (by linarith : ‖frameRaw x‖ ≤ 1/8)).1).const_smul 8

private theorem frameValue_fderiv {x : FrameAmbient} (hx : frameValue x = 0) :
    fderiv ℝ frameValue x = (8 : ℝ) • fderiv ℝ frameRaw x := by
  have h : frameRaw x = 0 := by simpa [frameValue] using hx
  have hρ : 1/4 < frameRho x := (frameRaw_small (by rw [h, norm_zero]; norm_num)).1
  exact (((frameRaw_smooth_nearCore hρ).differentiableAt (by simp)).hasFDerivAt.const_smul (8 : ℝ)).fderiv

private theorem frameValue_regular {x : FrameAmbient} (hx : frameValue x = 0) :
    Function.Surjective (fderiv ℝ frameValue x) := by
  have h : frameRaw x = 0 := by simpa [frameValue] using hx
  rw [frameValue_fderiv hx]
  intro z
  obtain ⟨v, hv⟩ := frameDeriv_surjective x h ((8 : ℝ)⁻¹ • z)
  refine ⟨v, ?_⟩
  change (8 : ℝ) • fderiv ℝ frameRaw x v = z
  rw [hv, smul_smul]
  norm_num

private theorem frameDepth_coord {s : SphereThree} (hs : 1/2 ≤ cubeDepth s) :
    ‖cubeCoordinates s‖ = 1 - cubeDepth s := by
  obtain ⟨x, rfl⟩ := (Quot.mk_surjective : Function.Surjective cubeToSphere) s
  change 1/2 ≤ cubeDepth (cubeToSphere x) at hs
  change ‖cubeCoordinates (cubeToSphere x)‖ = 1 - cubeDepth (cubeToSphere x)
  rw [cubeCoordinates_apply ((by norm_num : (1/4 : ℝ) ≤ 1/2).trans hs)]
  change ‖centerCube x‖ = 1 - (1 - ‖centerCube x‖)
  ring

private def fillingCutoff (x : FillingAmbient) : ℝ := expNegInvGlue (x.1 - 1/8)

private theorem fillingCutoff_smooth : ContDiff ℝ ↑(⊤ : ℕ∞) fillingCutoff :=
  expNegInvGlue.contDiff.comp (by fun_prop)

private theorem fillingCutoff_bound (x : FillingAmbient) : ‖fillingCutoff x‖ ≤ 1 := by
  unfold fillingCutoff
  rw [Real.norm_eq_abs, abs_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split_ifs with h
  · norm_num
  · have hp : 0 < x.1 - 1/8 := lt_of_not_ge h
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hp.le))

private def frameHeight (α β : ℝ) : FillingAmbient →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ FrameAmbient +
    α • (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ ℝ FrameAmbient) +
    β • (ContinuousLinearMap.proj 3).comp (ContinuousLinearMap.snd ℝ ℝ FrameAmbient)

private theorem frameHeight_apply (α β : ℝ) (x : FillingAmbient) :
    frameHeight α β x = x.1 + α * x.2 2 + β * x.2 3 := rfl

private structure FramedLevel where
  F : FillingAmbient → CenteredCube
  smooth : ContDiff ℝ ↑(⊤ : ℕ∞) F
  U : Set FillingAmbient
  open_U : IsOpen U
  compact : IsCompact {x ∈ U | 0 ≤ x.1 ∧ F x = 0}
  regular : ∀ x ∈ U, 0 ≤ x.1 → F x = 0 → Function.Surjective (fderiv ℝ F x)
  boundary : ∀ w : FrameAmbient, (0, w) ∈ U ∧ F (0, w) = 0 ↔ frameValue w = 0
  extendedRegular : ∀ x ∈ U, -1/2 < x.1 → F x = 0 → Function.Surjective (fderiv ℝ F x)
  tiltedCompact : ∀ α β : ℝ, |α| + |β| < 1/16 →
    IsCompact {x ∈ U ∩ {y | -1/2 < y.1} | 0 ≤ frameHeight α β x ∧ F x = 0}
  tiltedBoundary : ∀ α β : ℝ, |α| + |β| < 1/16 →
    ∀ x ∈ U, frameHeight α β x = 0 → F x = 0 → x.1 = 0 ∧ frameValue x.2 = 0
  collar : ∀ w : FrameAmbient, frameValue w = 0 →
    F =ᶠ[𝓝 ((0 : ℝ), w)] frameValue ∘ Prod.snd

/- Smooth a hypothetical contraction while preserving the prescribed collar.
The regular zero set is compact above each sufficiently small tilt. -/
private theorem frameNull_regularFilling (h : GenLoop.Homotopic twistedCircleLoop GenLoop.const) :
    Nonempty FramedLevel := by
  obtain ⟨H⟩ := h
  let F : FillingAmbient → SphereThree := fun x => H (fillingTime x.1, fillingCube x.2)
  have hF : Continuous F := H.continuous_toFun.comp
    ((fillingTime_continuous.comp continuous_fst).prodMk (fillingCube_continuous.comp continuous_snd))
  let d := cubeDepth ∘ F
  let G₀ := cubeCoordinates ∘ F
  have hd : Continuous d := cubeDepth.continuous.comp hF
  have hG₀ : Continuous G₀ := cubeCoordinates.continuous.comp hF
  have hbottom (x : FillingAmbient) (ht : x.1 ≤ 1/4) (hx : ‖x.2‖ ≤ 1) :
      F x = cubeChart (frameValue x.2) := by
    change H.toFun (fillingTime x.1, fillingCube x.2) = _
    rw [fillingTime_zero ht, H.map_zero_left]
    change cubeChart ((1/8 : ℝ)⁻¹ • frameRaw (fun i => 2 * (fillingCube x.2 i : ℝ) - 1)) = _
    rw [fillingCube_center hx]
    norm_num [frameValue]
  have htop (x : FillingAmbient) (ht : x.1 = 1) : d x = 0 := by
    change cubeDepth (H.toFun (fillingTime x.1, fillingCube x.2)) = 0
    rw [ht, fillingTime_one, H.map_one_left]
    exact cubeDepth_base
  have hside (x : FillingAmbient) (hx : ‖x.2‖ = 1) : d x = 0 := by
    change cubeDepth (H.toFun (fillingTime x.1, fillingCube x.2)) = 0
    have hb := fillingCube_boundary hx
    have he : H.toFun (fillingTime x.1, fillingCube x.2) = sphereBase :=
      (H.prop' _ _ hb).trans (GenLoop.boundary _ _ hb)
    rw [he, cubeDepth_base]
  let L : Set FillingAmbient :=
    {x | x.1 ≤ 3/16} ∩ {x | ‖frameValue x.2‖ ≤ 1/8}
  let V : Set FillingAmbient :=
    {x | x.1 < 1/4} ∩ {x | ‖frameValue x.2‖ < 1/2}
  have hvalCont : Continuous (fun x : FillingAmbient => ‖frameValue x.2‖) :=
    (frameValue_continuous.comp continuous_snd).norm
  have hL : IsClosed L :=
    (isClosed_le continuous_fst continuous_const).inter (isClosed_le hvalCont continuous_const)
  have hV : IsOpen V :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt hvalCont continuous_const)
  have hLV : L ⊆ V := by
    intro x hx
    have ht : x.1 ≤ 3/16 := hx.1
    have hw : ‖frameValue x.2‖ ≤ 1/8 := hx.2
    exact ⟨ht.trans_lt (by norm_num), hw.trans_lt (by norm_num)⟩
  have hlocal : EqOn G₀ (frameValue ∘ Prod.snd) V := by
    intro x hx
    have ht : x.1 < 1/4 := hx.1
    have hv : ‖frameValue x.2‖ < 1/2 := hx.2
    have hraw : ‖frameRaw x.2‖ ≤ 1/8 := by linarith [frameValue_norm x.2]
    have hs := (frameRaw_small hraw).2.trans (by norm_num : (3/4 : ℝ) ≤ 1)
    change cubeCoordinates (F x) = frameValue x.2
    rw [hbottom x ht.le hs, cubeCoordinates_chart (hv.le.trans (by norm_num))]
  have hGs : ContDiffOn ℝ ↑(⊤ : ℕ∞) G₀ V := by
    intro x hx
    have hv : ‖frameValue x.2‖ < 1/2 := hx.2
    have hs := (frameValue_smooth (hv.le.trans (by norm_num))).comp x
      (contDiff_snd.contDiffAt (x := x))
    have he : G₀ =ᶠ[𝓝 x] frameValue ∘ Prod.snd :=
      Filter.Eventually.mono (hV.mem_nhds hx) fun y hy => hlocal hy
    exact (hs.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨g, hg, hdist, heq, -⟩ := hG₀.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => 1/32) continuous_const (fun _ => by norm_num) hL
    (mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds (hLV hx))) hGs
  have h2 : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by
    simpa only [WithTop.coe_ofNat] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨p, hp, hreg⟩ := RegularAffine.exists_regular_cutoff (n := 2)
    (hg.of_le h2) (fillingCutoff_smooth.of_le h2) (ε := 1/64) (by norm_num)
  let A := ContinuousLinearMap.pi p.1
  let G : FillingAmbient → CenteredCube := fun x => g x + fillingCutoff x • (A x + p.2)
  have hG : ContDiff ℝ ↑(⊤ : ℕ∞) G :=
    hg.add (fillingCutoff_smooth.smul (A.contDiff.add contDiff_const))
  have hnear (x : FillingAmbient) (hx : ‖x‖ ≤ 1) : ‖G x - G₀ x‖ < 1/16 := by
    have hA : ‖A x‖ ≤ ‖p‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr
      intro j
      calc
        ‖A x j‖ = ‖p.1 j x‖ := rfl
        _ ≤ ‖p.1 j‖ * ‖x‖ := (p.1 j).le_opNorm x
        _ ≤ ‖p.1 j‖ := mul_le_of_le_one_right (norm_nonneg _) hx
        _ ≤ ‖p‖ := (norm_le_pi_norm p.1 j).trans (norm_fst_le p)
    have hb : ‖A x + p.2‖ ≤ 2 * ‖p‖ := by
      linarith [norm_add_le (A x) p.2, norm_snd_le p]
    have hcut : ‖fillingCutoff x • (A x + p.2)‖ ≤ 2 * ‖p‖ := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (fillingCutoff_bound x)).trans hb
    have he : G x - G₀ x = (g x - G₀ x) + fillingCutoff x • (A x + p.2) := by
      dsimp [G]
      abel
    rw [he]
    have hn : ‖g x - G₀ x‖ < 1/32 := by simpa only [dist_eq_norm] using hdist x
    linarith [norm_add_le (g x - G₀ x) (fillingCutoff x • (A x + p.2))]
  let Q : Set FillingAmbient := Icc (-1/2 : ℝ) 1 ×ˢ closedBall (0 : FrameAmbient) 1
  let U : Set FillingAmbient :=
    {x | x.1 < 1} ∩ ({x | ‖x.2‖ < 1} ∩ {x | 1/2 < d x})
  have hU : IsOpen U := (isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter (isOpen_lt continuous_const hd))
  have hQnorm (x : FillingAmbient) (hx : x ∈ Q) : ‖x‖ ≤ 1 := by
    have ht : x.1 ∈ Icc (-1/2 : ℝ) 1 := hx.1
    have hw : ‖x.2‖ ≤ 1 := by simpa using hx.2
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith [ht.1], ht.2⟩, hw⟩
  have hinside (x : FillingAmbient) (hx : x ∈ Q) (hD : 1/2 ≤ d x) (hzero : G x = 0) :
      x ∈ U := by
    have ht : x.1 ≤ 1 := hx.1.2
    have hw : ‖x.2‖ ≤ 1 := by simpa using hx.2
    have ht' : x.1 < 1 := ht.lt_of_ne (fun he => by linarith [htop x he])
    have hw' : ‖x.2‖ < 1 := hw.lt_of_ne (fun he => by linarith [hside x he])
    have hD' : 1/2 < d x := by
      apply lt_of_le_of_ne hD
      intro he
      have hn := hnear x (hQnorm x hx)
      rw [hzero, zero_sub, norm_neg] at hn
      change ‖cubeCoordinates (F x)‖ < 1/16 at hn
      rw [frameDepth_coord hD] at hn
      change 1 - d x < 1/16 at hn
      linarith
    exact ⟨ht', hw', hD'⟩
  have hUQ (x : FillingAmbient) (hx : x ∈ U) (ht : -1/2 ≤ x.1) : x ∈ Q := by
    refine ⟨⟨ht, le_of_lt hx.1⟩, ?_⟩
    simpa only [mem_closedBall, dist_zero_right] using le_of_lt hx.2.1
  have hpert (α β : ℝ) (x : FillingAmbient) (hx : ‖x.2‖ ≤ 1) :
      |α * x.2 2 + β * x.2 3| ≤ |α| + |β| := by
    have hn (i : Fin 4) : |x.2 i| ≤ 1 := (norm_le_pi_norm x.2 i).trans hx
    calc
      _ ≤ |α * x.2 2| + |β * x.2 3| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hn _))
          (mul_le_of_le_one_right (abs_nonneg _) (hn _))
  have htcompact (α β : ℝ) (hab : |α| + |β| < 1/16) :
      IsCompact {x ∈ U ∩ {y | -1/2 < y.1} | 0 ≤ frameHeight α β x ∧ G x = 0} := by
    have he : {x ∈ U ∩ {y | -1/2 < y.1} | 0 ≤ frameHeight α β x ∧ G x = 0} =
        Q ∩ ({x | 1/2 ≤ d x} ∩ ({x | 0 ≤ frameHeight α β x} ∩ {x | G x = 0})) := by
      ext x
      constructor
      · rintro ⟨⟨hxu, ht⟩, hheight, hz⟩
        have hd' : 1/2 < d x := hxu.2.2
        exact ⟨hUQ x hxu ht.le, hd'.le, hheight, hz⟩
      · rintro ⟨hxq, hD, hheight, hz⟩
        have hw : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hxq.2
        have ht := le_abs_self (α*x.2 2 + β*x.2 3)
        have hb := hpert α β x hw
        change 0 ≤ frameHeight α β x at hheight
        rw [frameHeight_apply] at hheight
        have hl : -1/2 < x.1 := by linarith
        exact ⟨⟨hinside x hxq hD hz, hl⟩, hheight, hz⟩
    rw [he]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le continuous_const hd).inter
        ((isClosed_le continuous_const (frameHeight α β).continuous).inter
          (isClosed_eq hG.continuous continuous_const)))
  have hc0 : {x ∈ U ∩ {y | -1/2 < y.1} | 0 ≤ frameHeight 0 0 x ∧ G x = 0} =
      {x ∈ U | 0 ≤ x.1 ∧ G x = 0} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, frameHeight_apply, zero_mul, add_zero]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1]⟩, h.2⟩⟩
  have hcompact := hc0 ▸ htcompact 0 0 (by norm_num)
  have hleft_eq (x : FillingAmbient) (ht : x.1 ≤ 1/8) (hx : ‖frameValue x.2‖ ≤ 1/8) :
      G x = frameValue x.2 := by
    have hxL : x ∈ L := ⟨ht.trans (by norm_num), hx⟩
    have hχ : fillingCutoff x = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)
    change g x + fillingCutoff x • (A x + p.2) = frameValue x.2
    rw [hχ, zero_smul, add_zero]
    exact (heq hxL).trans (hlocal (hLV hxL))
  have hleft_small (x : FillingAmbient) (hx : x ∈ U) (h0 : -1/2 ≤ x.1)
      (ht : x.1 ≤ 1/8) (hz : G x = 0) : ‖frameValue x.2‖ < 1/8 := by
    have hD : 1/2 ≤ d x := le_of_lt hx.2.2
    have hFx := hbottom x (ht.trans (by norm_num)) (le_of_lt hx.2.1)
    have hv : ‖frameValue x.2‖ < 1 := by
      by_contra! h
      change 1/2 ≤ cubeDepth (F x) at hD
      rw [hFx, cubeChart_of_norm_ge h, cubeDepth_base] at hD
      norm_num at hD
    have hD' : ‖frameValue x.2‖ ≤ 1/2 := by
      change 1/2 ≤ cubeDepth (F x) at hD
      rw [hFx, cubeDepth_chart hv.le] at hD
      linarith
    have hcoord : G₀ x = frameValue x.2 := by
      change cubeCoordinates (F x) = _
      rw [hFx, cubeCoordinates_chart (hD'.trans (by norm_num))]
    have hn := hnear x (hQnorm x (hUQ x hx h0))
    rw [hz, hcoord, zero_sub, norm_neg] at hn
    exact hn.trans (by norm_num)
  have hleft_regular (x : FillingAmbient) (hx : x ∈ U) (h0 : -1/2 ≤ x.1)
      (ht : x.1 ≤ 1/8) (hz : G x = 0) : Function.Surjective (fderiv ℝ G x) := by
    have hv := hleft_small x hx h0 ht hz
    have hvzero : frameValue x.2 = 0 := (hleft_eq x ht hv.le).symm.trans hz
    let S := {w | ‖frameValue w‖ < 1/8}
    have hS : IsOpen S := isOpen_lt frameValue_continuous.norm continuous_const
    have he : (fun w : FrameAmbient => G (x.1, w)) =ᶠ[𝓝 x.2] frameValue :=
      Filter.Eventually.mono (hS.mem_nhds hv) fun w hw =>
        hleft_eq (x.1, w) ht (le_of_lt hw)
    let L := ContinuousLinearMap.inr ℝ ℝ FrameAmbient
    have hslice : HasFDerivAt (fun w : FrameAmbient => (x.1, w)) L x.2 := by
      have heq' : (fun w : FrameAmbient => L w + (x.1, 0)) = (fun w => (x.1, w)) := by
        funext w
        change (0 + x.1, w + 0) = (x.1, w)
        simp
      have hd' := (L.hasFDerivAt (x := x.2)).add_const (x.1, (0 : FrameAmbient))
      rwa [heq'] at hd'
    have hds := ((hG.differentiable (by simp) x).hasFDerivAt).comp x.2 hslice
    have hzD := (hds.congr_of_eventuallyEq he.symm).fderiv
    intro z
    obtain ⟨v, hv⟩ := frameValue_regular hvzero z
    refine ⟨L v, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, ← hzD, hv]
  have hregAll (x : FillingAmbient) (hx : x ∈ U) (h0 : -1/2 < x.1) (hz : G x = 0) :
      Function.Surjective (fderiv ℝ G x) := by
    rcases le_or_gt x.1 (1/8 : ℝ) with ht | ht
    · exact hleft_regular x hx h0.le ht hz
    · exact hreg x (ne_of_gt (expNegInvGlue.pos_of_pos (sub_pos.mpr ht))) hz
  refine ⟨⟨G, hG, U, hU, hcompact, ?_, ?_, hregAll, htcompact, ?_, ?_⟩⟩
  · intro x hx h0 hz
    exact hregAll x hx (by linarith) hz
  · intro w
    constructor
    · rintro ⟨hx, hz⟩
      have hs := hleft_small (0, w) hx (by norm_num) (by norm_num) hz
      exact (hleft_eq (0, w) (by norm_num) hs.le).symm.trans hz
    · intro hw
      have hraw : frameRaw w = 0 := by simpa [frameValue] using hw
      have hnorm : ‖w‖ ≤ 3/4 := (frameRaw_small (by rw [hraw, norm_zero]; norm_num)).2
      have hFx := hbottom (0, w) (by norm_num) (hnorm.trans (by norm_num))
      refine ⟨⟨by norm_num, hnorm.trans_lt (by norm_num), ?_⟩, ?_⟩
      · change 1/2 < cubeDepth (F (0, w))
        rw [hFx, hw, cubeDepth_chart (by norm_num), norm_zero]
        norm_num
      · rw [hleft_eq (0, w) (by norm_num) (by simpa only [hw, norm_zero] using
          (show (0 : ℝ) ≤ 1/8 by norm_num)), hw]
  · intro α β hab x hx ht hz
    have hhw : ‖x.2‖ ≤ 1 := hx.2.1.le
    have hb := hpert α β x hhw
    have hle := le_abs_self (α*x.2 2 + β*x.2 3)
    have hge := le_abs_self (-(α*x.2 2 + β*x.2 3))
    rw [abs_neg] at hge
    rw [frameHeight_apply] at ht
    have hsmall := hleft_small x hx (by linarith) (by linarith) hz
    have hw : frameValue x.2 = 0 := (hleft_eq x (by linarith) hsmall.le).symm.trans hz
    have hraw : frameRaw x.2 = 0 := by simpa [frameValue] using hw
    obtain ⟨-, hz2, hz3⟩ := (frameRaw_zero_iff _).mp hraw
    simpa [hz2, hz3, hw] using ht
  · intro w hw
    have hO : IsOpen ({x : FillingAmbient | x.1 < 1/8} ∩
        {x | ‖frameValue x.2‖ < 1/8}) :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt hvalCont continuous_const)
    have hwO : ((0 : ℝ), w) ∈ {x : FillingAmbient | x.1 < 1/8} ∩
        {x | ‖frameValue x.2‖ < 1/8} := ⟨by norm_num, by simpa [hw]⟩
    filter_upwards [hO.mem_nhds hwO] with x hx
    exact hleft_eq x (le_of_lt hx.1) (le_of_lt hx.2)

private theorem regularLevel_chart_rightInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (hg : ContDiff ℝ 1 g)
    (S : F →L[ℝ] E) (hS : (fderiv ℝ g x).comp S = ContinuousLinearMap.id ℝ F) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      ∀ y, e y = y + S (g y - fderiv ℝ g x y) := by
  let L := fderiv ℝ g x
  let G := fun y => y + S (g y - L y)
  have Hd : HasFDerivAt (fun y => g y - L y) (0 : E →L[ℝ] F) x := by
    have h := ((hg.differentiable (by norm_num) x).hasFDerivAt).sub L.hasFDerivAt
    simpa only [show fderiv ℝ g x = L from rfl, sub_self] using! h
  have hG : HasFDerivAt G (ContinuousLinearMap.id ℝ E) x := by
    have h := (hasFDerivAt_id x).add (S.hasFDerivAt.comp x Hd)
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using! h
  have hc : ContDiff ℝ 1 G :=
    contDiff_id.add (S.contDiff.comp (hg.sub L.contDiff))
  have hs : HasStrictFDerivAt G
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := hc.hasStrictFDerivAt (x := x) (by norm_num)
    rwa [hG.fderiv] at h
  exact ⟨hs.toOpenPartialHomeomorph G, hs.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

private theorem regularLevel_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {x : E} (hg : ContDiff ℝ 1 g)
    (hs : Function.Surjective (fderiv ℝ g x)) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ ∀ y, fderiv ℝ g x (e y) = g y := by
  let L := fderiv ℝ g x
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hSL (v : F) : L (S v) = v := by
    change (L.comp S) v = v
    rw [hS]
    rfl
  obtain ⟨e, hx, he⟩ := regularLevel_chart_rightInverse hg S hS
  refine ⟨e, hx, fun y => ?_⟩
  change L (e y) = g y
  rw [he, map_add, hSL]
  abel

section

open Set Filter Topology
open scoped unitInterval

/- Subdivide a finite covering by arcs into edges. Counting incidences
modulo two leaves precisely the boundary points. -/
namespace CurveParity

variable {X : Type*} [TopologicalSpace X] [T2Space X]

structure Arc (X : Type*) [TopologicalSpace X] where
  f : I → X
  embedding : IsEmbedding f
  open_middle : IsOpen (f '' Ioo 0 1)

noncomputable def affineIcc {a b : ℝ} (hab : a < b) : I ≃ₜ (Icc a b : Set ℝ) where
  toFun t := ⟨a + (b-a) * t.val, by
    have h := mul_nonneg (sub_pos.mpr hab).le t.property.1
    have h' := mul_le_mul_of_nonneg_left t.property.2 (sub_pos.mpr hab).le
    exact ⟨by linarith, by linarith⟩⟩
  invFun t := ⟨(t.val-a)/(b-a),
    div_nonneg (sub_nonneg.mpr t.property.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.property.2 a)⟩
  left_inv t := by
    apply Subtype.ext
    change (a + (b-a) * t.val - a)/(b-a) = t.val
    field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  right_inv t := by
    apply Subtype.ext
    change a + (b-a) * ((t.val-a)/(b-a)) = t.val
    field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

theorem affineIcc_mem_middle {a b : ℝ} (hab : a < b) (t : I) :
    t ∈ Ioo (0 : I) 1 ↔ (affineIcc hab t).val ∈ Ioo a b := by
  change (0 : ℝ) < t.val ∧ t.val < 1 ↔
    a < a + (b-a) * t.val ∧ a + (b-a) * t.val < b
  have h := sub_pos.mpr hab
  constructor
  · rintro ⟨h₀,h₁⟩
    have h₂ := mul_pos h h₀
    have h₃ := mul_lt_mul_of_pos_left h₁ h
    constructor <;> linarith
  · rintro ⟨h₀,h₁⟩
    refine ⟨?_, ?_⟩
    · by_contra! h₂
      have := mul_nonpos_of_nonneg_of_nonpos h.le h₂
      linarith
    · by_contra! h₂
      have := mul_le_mul_of_nonneg_left h₂ h.le
      linarith

theorem affineIcc_image_middle {a b : ℝ} (hab : a < b) :
    affineIcc hab '' Ioo (0 : I) 1 = (Subtype.val ⁻¹' Ioo a b : Set (Icc a b : Set ℝ)) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (affineIcc_mem_middle hab s).mp hs
  · intro ht
    refine ⟨(affineIcc hab).symm t, (affineIcc_mem_middle hab _).mpr ?_,
      (affineIcc hab).apply_symm_apply t⟩
    rwa [(affineIcc hab).apply_symm_apply t]

noncomputable def Arc.ofIcc {a b : ℝ} (hab : a < b) (f : ↥(Icc a b) → X)
    (hf : IsEmbedding f) (ho : IsOpen (f '' (Subtype.val ⁻¹' Ioo a b))) : Arc X where
  f := f ∘ affineIcc hab
  embedding := hf.comp (affineIcc hab).isEmbedding
  open_middle := by rwa [image_comp, affineIcc_image_middle]

theorem arc_of_chart_interval {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {a b : ℝ} (hab : a < b)
    (j : ↥(Icc a b : Set ℝ) → Y) (hj : IsEmbedding j) (hjt : range j ⊆ e.target)
    (ho : IsOpen (j '' (Subtype.val ⁻¹' Ioo a b))) {x : X} (hx : x ∈ e.source)
    (hinterior : e x ∈ interior (range j)) (B : Set X)
    (hB : ∀ t : I, j (affineIcc hab t) ∈ interior (range j) →
      (e.symm (j (affineIcc hab t)) ∈ B ↔ t = 0 ∨ t = 1)) :
    ∃ A : Arc X, x ∈ interior (range A.f) ∧
      ∀ y ∈ interior (range A.f), y ∈ B ↔ y = A.f 0 ∨ y = A.f 1 := by
  let f := e.symm ∘ j
  have hf : IsEmbedding f := by
    let j' : ↥(Icc a b : Set ℝ) → e.target := fun t => ⟨j t, hjt ⟨t,rfl⟩⟩
    have he' : IsEmbedding j' := (IsEmbedding.of_comp_iff .subtypeVal).mp hj
    exact IsEmbedding.subtypeVal.comp (e.toHomeomorphSourceTarget.symm.isEmbedding.comp he')
  have hfO : IsOpen (f '' (Subtype.val ⁻¹' Ioo a b)) := by
    rw [show f = e.symm ∘ j from rfl, image_comp]
    exact e.symm.isOpen_image_of_subset_source ho ((image_subset_range _ _).trans hjt)
  let A := Arc.ofIcc hab f hf hfO
  have hrange : range A.f = e.symm '' range j := by
    change range (f ∘ affineIcc hab) = _
    rw [Function.Surjective.range_comp (affineIcc hab).surjective]
    exact range_comp _ _
  refine ⟨A, ?_, ?_⟩
  · have hO := e.symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hjt)
    apply mem_interior.mpr
    refine ⟨e.symm '' interior (range j), ?_, hO, e x, hinterior, e.left_inv hx⟩
    rw [hrange]
    exact image_mono interior_subset
  · intro y hy
    obtain ⟨t, rfl⟩ := interior_subset hy
    have hyt : j (affineIcc hab t) ∈ interior (range j) := by
      let U := interior (range A.f)
      have hUs : U ⊆ e.source := by
        intro z hz
        obtain ⟨v,hv,rfl⟩ := hrange ▸ interior_subset hz
        exact e.map_target (hjt hv)
      apply mem_interior.mpr
      refine ⟨e '' U, ?_, e.isOpen_image_of_subset_source isOpen_interior hUs, ?_⟩
      · rintro z ⟨v,hv,rfl⟩
        obtain ⟨w,hw,rfl⟩ := hrange ▸ interior_subset hv
        rwa [e.right_inv (hjt hw)]
      · refine ⟨A.f t, hy, ?_⟩
        exact e.right_inv (hjt ⟨affineIcc hab t, rfl⟩)
    change e.symm (j (affineIcc hab t)) ∈ B ↔ A.f t = A.f 0 ∨ A.f t = A.f 1
    exact (hB t hyt).trans (or_congr A.embedding.injective.eq_iff.symm
      A.embedding.injective.eq_iff.symm)

private theorem Arc.open_image (a : Arc X) {U : Set I} (hU : IsOpen U)
    (hsub : U ⊆ Ioo 0 1) : IsOpen (a.f '' U) := by
  obtain ⟨V, hV, hVU⟩ := a.embedding.isInducing.isOpen_iff.mp hU
  convert a.open_middle.inter hV using 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, hsub ht, rfl⟩, by rwa [← hVU] at ht⟩
  · rintro ⟨⟨t, ht, rfl⟩, hxt⟩
    exact ⟨t, by rw [← hVU]; exact hxt, rfl⟩

private theorem Arc.closure_segment (a : Arc X) {s t : I} (hst : s < t) :
    closure (a.f '' Ioo s t) = a.f '' Icc s t := by
  apply le_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image a.embedding.continuous).isClosed
  · rw [← closure_Ioo hst.ne]
    exact image_closure_subset_closure_image a.embedding.continuous

private theorem Arc.closure_segment_diff (a : Arc X) {s t : I} (hst : s < t) :
    closure (a.f '' Ioo s t) \ (a.f '' Ioo s t) = {a.f s, a.f t} := by
  rw [a.closure_segment hst, ← image_diff a.embedding.injective]
  rw [Icc_diff_Ioo_same hst.le]
  exact image_pair _ _ _

private theorem Arc.segment_open (a : Arc X) (s t : I) : IsOpen (a.f '' Ioo s t) :=
  a.open_image isOpen_Ioo (fun x hx =>
    ⟨(show (0 : I) ≤ s from s.2.1).trans_lt hx.1, hx.2.trans_le (show t ≤ 1 from t.2.2)⟩)

private theorem Arc.segment_connected (a : Arc X) {s t : I} (hst : s < t) :
    IsConnected (a.f '' Ioo s t) :=
  (isConnected_Ioo hst).image a.f a.embedding.continuous.continuousOn

omit [T2Space X] in
private theorem prev_cut {T : Set I} (hT : T.Finite) (h0 : 0 ∈ T) (t : I)
    (ht : 0 < t) : ∃ s ∈ T, s < t ∧ Ioo s t ⊆ Tᶜ := by
  classical
  let F := hT.toFinset.filter (· < t)
  have hF : F.Nonempty := ⟨0, by simpa [F] using And.intro h0 ht⟩
  let s := F.max' hF
  have hs : s ∈ F := F.max'_mem hF
  have hs' : s ∈ T ∧ s < t := by simpa [F] using hs
  refine ⟨s, hs'.1, hs'.2, fun u hu huT => ?_⟩
  have huF : u ∈ F := by simpa [F] using And.intro huT hu.2
  exact (not_le_of_gt hu.1) (F.le_max' u huF)

omit [T2Space X] in
private theorem next_cut {T : Set I} (hT : T.Finite) (h1 : 1 ∈ T) (t : I)
    (ht : t < 1) : ∃ u ∈ T, t < u ∧ Ioo t u ⊆ Tᶜ := by
  classical
  let F := hT.toFinset.filter (t < ·)
  have hF : F.Nonempty := ⟨1, by simpa [F] using And.intro h1 ht⟩
  let u := F.min' hF
  have hu : u ∈ F := F.min'_mem hF
  have hu' : u ∈ T ∧ t < u := by simpa [F] using hu
  refine ⟨u, hu'.1, hu'.2, fun s hs hsT => ?_⟩
  have hsF : s ∈ F := by simpa [F] using And.intro hsT hs.1
  exact (not_le_of_gt hs.2) (F.min'_le s hsF)

private theorem Arc.component_eq (a : Arc X) {V : Set X} {s t : I} (hst : s < t)
    (hs : a.f s ∈ V) (ht : a.f t ∈ V) (hgap : Ioo s t ⊆ (a.f ⁻¹' V)ᶜ)
    {x : X} (hx : x ∈ a.f '' Ioo s t) :
    connectedComponentIn Vᶜ x = a.f '' Ioo s t := by
  let J := a.f '' Ioo s t
  let C := connectedComponentIn Vᶜ x
  have hJV : J ⊆ Vᶜ := by
    rintro y ⟨u, hu, rfl⟩
    exact hgap hu
  have hCV : C ⊆ Vᶜ := connectedComponentIn_subset _ _
  have hC : C ⊆ J ∪ (closure J)ᶜ := by
    intro y hy
    by_cases hyJ : y ∈ J
    · exact Or.inl hyJ
    right
    intro hc
    have hy' : y ∈ closure J \ J := ⟨hc, hyJ⟩
    rw [a.closure_segment_diff hst] at hy'
    have hp : y = a.f s ∨ y = a.f t := by simpa only [mem_insert_iff, mem_singleton_iff] using hy'
    rcases hp with rfl | rfl
    · exact hCV hy hs
    · exact hCV hy ht
  apply le_antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (a.segment_open s t) isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hj hc => hc (subset_closure hj)) hC
      ⟨x, mem_connectedComponentIn (hJV hx), hx⟩
  · exact (a.segment_connected hst).isPreconnected.subset_connectedComponentIn hx hJV

private def cuts (A : Set (Arc X)) : Set X :=
  ⋃ a ∈ A, {a.f 0, a.f 1}

private theorem cuts_finite {A : Set (Arc X)} (hA : A.Finite) : (cuts A).Finite :=
  hA.biUnion fun a _ => (finite_singleton (a.f 1)).insert _

private theorem mem_cuts_zero {A : Set (Arc X)} {a : Arc X} (ha : a ∈ A) :
    a.f 0 ∈ cuts A :=
  mem_iUnion₂.mpr ⟨a, ha, by simp⟩

private theorem mem_cuts_one {A : Set (Arc X)} {a : Arc X} (ha : a ∈ A) :
    a.f 1 ∈ cuts A :=
  mem_iUnion₂.mpr ⟨a, ha, by simp⟩

private def edges (V : Set X) : Set (Set X) :=
  (fun x => connectedComponentIn Vᶜ x) '' Vᶜ

private theorem edge_representation {A : Set (Arc X)} (hA : A.Finite)
    (hcover : ∀ x : X, ∃ a ∈ A, x ∈ range a.f) {J : Set X} (hJ : J ∈ edges (cuts A)) :
    ∃ a ∈ A, ∃ s t : I, a.f s ∈ cuts A ∧ a.f t ∈ cuts A ∧
      s < t ∧ J = a.f '' Ioo s t := by
  obtain ⟨x, hx, rfl⟩ := hJ
  obtain ⟨a, ha, t, rfl⟩ := hcover x
  let V := cuts A
  let T := a.f ⁻¹' V
  have hT : T.Finite := (cuts_finite hA).preimage a.embedding.injective.injOn
  have ht₀ : 0 < t := lt_of_le_of_ne t.2.1 fun he => hx (he ▸ mem_cuts_zero ha)
  have ht₁ : t < 1 := lt_of_le_of_ne t.2.2 fun he => hx (he.symm ▸ mem_cuts_one ha)
  obtain ⟨s, hs, hst, hls⟩ := prev_cut hT (mem_cuts_zero ha) t ht₀
  obtain ⟨u, hu, htu, hlu⟩ := next_cut hT (mem_cuts_one ha) t ht₁
  have hgap : Ioo s u ⊆ Tᶜ := by
    intro r hr
    rcases lt_trichotomy r t with h | rfl | h
    · exact hls ⟨hr.1, h⟩
    · exact hx
    · exact hlu ⟨h, hr.2⟩
  exact ⟨a, ha, s, u, hs, hu, hst.trans htu,
    a.component_eq (hst.trans htu) hs hu hgap ⟨t, ⟨hst, htu⟩, rfl⟩⟩

private theorem edges_finite {A : Set (Arc X)} (hA : A.Finite)
    (hcover : ∀ x : X, ∃ a ∈ A, x ∈ range a.f) : (edges (cuts A)).Finite := by
  let V := cuts A
  let T (a : Arc X) := a.f ⁻¹' V
  let p (a : Arc X) (q : I × I) := a.f '' Ioo q.1 q.2
  have hp (a : Arc X) : (T a).Finite :=
    (cuts_finite hA).preimage a.embedding.injective.injOn
  have hFin : (⋃ a ∈ A, p a '' (T a ×ˢ T a)).Finite :=
    hA.biUnion fun a _ => ((hp a).prod (hp a)).image (p a)
  apply hFin.subset
  intro J hJ
  obtain ⟨a, ha, s, t, hs, ht, _, rfl⟩ := edge_representation hA hcover hJ
  exact mem_iUnion₂.mpr ⟨a, ha, (s,t), ⟨hs, ht⟩, rfl⟩

private def adjacent (V : Set X) (x : X) : Set (Set X) :=
  {J ∈ edges V | x ∈ closure J}

private theorem Arc.edge_mem (a : Arc X) {V : Set X} {s t : I} (hst : s < t)
    (hs : a.f s ∈ V) (ht : a.f t ∈ V) (hgap : Ioo s t ⊆ (a.f ⁻¹' V)ᶜ) :
    a.f '' Ioo s t ∈ edges V := by
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hst
  exact ⟨a.f r, hgap hr, a.component_eq hst hs ht hgap ⟨r, hr, rfl⟩⟩

private theorem Arc.adjacent_eq (a : Arc X) {V : Set X} (hV : V.Finite)
    (h₀ : a.f 0 ∈ V) (h₁ : a.f 1 ∈ V) {t : I} (ht : a.f t ∈ V)
    (hN : a.f t ∈ interior (range a.f)) :
    ∃ s u : I, (s < t ↔ 0 < t) ∧ (t < u ↔ t < 1) ∧
      adjacent V (a.f t) =
        (if s < t then {a.f '' Ioo s t} else ∅) ∪
        (if t < u then {a.f '' Ioo t u} else ∅) := by
  let T := a.f ⁻¹' V
  have hT : T.Finite := hV.preimage a.embedding.injective.injOn
  have hleft : ∃ s ∈ T, (s < t ↔ 0 < t) ∧ Ioo s t ⊆ Tᶜ := by
    by_cases h : 0 < t
    · obtain ⟨s, hs, hst, hg⟩ := prev_cut hT h₀ t h
      exact ⟨s, hs, iff_of_true hst h, hg⟩
    · exact ⟨t, ht, iff_of_false (lt_irrefl _) h, by simp⟩
  have hright : ∃ u ∈ T, (t < u ↔ t < 1) ∧ Ioo t u ⊆ Tᶜ := by
    by_cases h : t < 1
    · obtain ⟨u, hu, htu, hg⟩ := next_cut hT h₁ t h
      exact ⟨u, hu, iff_of_true htu h, hg⟩
    · exact ⟨t, ht, iff_of_false (lt_irrefl _) h, by simp⟩
  obtain ⟨s, hs, hst, hLs⟩ := hleft
  obtain ⟨u, hu, htu, hRu⟩ := hright
  let NL := if s < t then (a.f '' Icc 0 s)ᶜ else (univ : Set X)
  let NR := if t < u then (a.f '' Icc u 1)ᶜ else (univ : Set X)
  let N := interior (range a.f) ∩ NL ∩ NR
  have hopenL : IsOpen NL := by
    unfold NL
    split_ifs
    · exact (isCompact_Icc.image a.embedding.continuous).isClosed.isOpen_compl
    · exact isOpen_univ
  have hopenR : IsOpen NR := by
    unfold NR
    split_ifs
    · exact (isCompact_Icc.image a.embedding.continuous).isClosed.isOpen_compl
    · exact isOpen_univ
  have hNt : a.f t ∈ N := by
    refine ⟨⟨hN, ?_⟩, ?_⟩
    · by_cases h : s < t
      · dsimp only [NL]
        rw [if_pos h]
        rintro ⟨r, hr, he⟩
        exact h.not_ge (a.embedding.injective he ▸ hr.2)
      · simp [NL, h]
    · by_cases h : t < u
      · dsimp only [NR]
        rw [if_pos h]
        rintro ⟨r, hr, he⟩
        exact h.not_ge (a.embedding.injective he ▸ hr.1)
      · simp [NR, h]
  refine ⟨s, u, hst, htu, ?_⟩
  ext J
  constructor
  · rintro ⟨hJ, hxJ⟩
    have hNo : IsOpen N := (isOpen_interior.inter hopenL).inter hopenR
    obtain ⟨y, hyN, hyJ⟩ := (mem_closure_iff.mp hxJ) N hNo hNt
    obtain ⟨r, rfl⟩ := interior_subset hyN.1.1
    obtain ⟨z, hz, rfl⟩ := hJ
    have hrV : a.f r ∉ V := connectedComponentIn_subset _ _ hyJ
    have heq := connectedComponentIn_eq hyJ
    change connectedComponentIn Vᶜ z ∈ _
    rcases lt_trichotomy r t with hrt | hr | htr
    · have h0t : (0 : I) < t := (show (0 : I) ≤ r from r.2.1).trans_lt hrt
      have h : s < t := hst.mpr h0t
      have hrs : s < r := by
        by_contra! hr
        have hNL := hyN.1.2
        dsimp only [NL] at hNL
        rw [if_pos h] at hNL
        exact hNL ⟨r, ⟨r.2.1, hr⟩, rfl⟩
      rw [heq, a.component_eq h hs ht hLs ⟨r, ⟨hrs, hrt⟩, rfl⟩]
      exact Or.inl (by simp [h])
    · exact (hrV (hr ▸ ht)).elim
    · have ht1 : t < (1 : I) := htr.trans_le (show r ≤ (1 : I) from r.2.2)
      have h : t < u := htu.mpr ht1
      have hru : r < u := by
        by_contra! hr
        have hNR := hyN.2
        dsimp only [NR] at hNR
        rw [if_pos h] at hNR
        exact hNR ⟨r, ⟨hr, r.2.2⟩, rfl⟩
      rw [heq, a.component_eq h ht hu hRu ⟨r, ⟨htr, hru⟩, rfl⟩]
      exact Or.inr (by simp [h])
  · rintro (hJ | hJ)
    · by_cases h : s < t
      · simp only [if_pos h, mem_singleton_iff] at hJ
        subst J
        exact ⟨a.edge_mem h hs ht hLs, by rw [a.closure_segment h]; exact ⟨t, ⟨h.le, le_rfl⟩, rfl⟩⟩
      · simp [h] at hJ
    · by_cases h : t < u
      · simp only [if_pos h, mem_singleton_iff] at hJ
        subst J
        exact ⟨a.edge_mem h ht hu hRu, by rw [a.closure_segment h]; exact ⟨t, ⟨le_rfl, h.le⟩, rfl⟩⟩
      · simp [h] at hJ

private theorem Arc.adjacent_card (a : Arc X) {V : Set X} (hV : V.Finite)
    (h₀ : a.f 0 ∈ V) (h₁ : a.f 1 ∈ V) {t : I} (ht : a.f t ∈ V)
    (hN : a.f t ∈ interior (range a.f)) (hf : (adjacent V (a.f t)).Finite) :
    hf.toFinset.card = if t = 0 ∨ t = 1 then 1 else 2 := by
  classical
  obtain ⟨s, u, hst, htu, he⟩ := a.adjacent_eq hV h₀ h₁ ht hN
  by_cases hL : s < t <;> by_cases hR : t < u
  · have hneq : a.f '' Ioo s t ≠ a.f '' Ioo t u := by
      intro heq
      obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hL
      obtain ⟨q, hq, hqr⟩ := show a.f r ∈ a.f '' Ioo t u from heq ▸ ⟨r, hr, rfl⟩
      exact hr.2.not_ge ((a.embedding.injective hqr) ▸ hq.1.le)
    have hcard : hf.toFinset = {a.f '' Ioo s t, a.f '' Ioo t u} := by
      ext J
      simp [he, hL, hR, or_comm]
    have hne₀ : t ≠ 0 := ne_of_gt (hst.mp hL)
    have hne₁ : t ≠ 1 := ne_of_lt (htu.mp hR)
    simp [hcard, Finset.card_pair hneq, hne₀, hne₁]
  · have hcard : hf.toFinset = {a.f '' Ioo s t} := by
      ext J
      rw [Finite.mem_toFinset, he, if_pos hL, if_neg hR, union_empty]
      simp
    have ht₁ : t = 1 := le_antisymm t.2.2 (le_of_not_gt (fun h => hR (htu.mpr h)))
    rw [hcard]
    simp [ht₁]
  · have hcard : hf.toFinset = {a.f '' Ioo t u} := by
      ext J
      rw [Finite.mem_toFinset, he, if_neg hL, if_pos hR, empty_union]
      simp
    have ht₀ : t = 0 := le_antisymm (le_of_not_gt (fun h => hL (hst.mpr h))) t.2.1
    rw [hcard]
    simp [ht₀]
  · have ht₀ : t = 0 := le_antisymm (le_of_not_gt (fun h => hL (hst.mpr h))) t.2.1
    have ht₁ : t = 1 := le_antisymm t.2.2 (le_of_not_gt (fun h => hR (htu.mpr h)))
    exact ((zero_ne_one : (0 : I) ≠ 1) (ht₀.symm.trans ht₁)).elim

theorem even_boundary_of_charts [CompactSpace X] (B : Set X)
    (hcharts : ∀ x : X, ∃ a : Arc X, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ range a.f ∧
      ∀ y ∈ V, y ∈ B ↔ y = a.f 0 ∨ y = a.f 1) :
    ∃ hB : B.Finite, Even hB.toFinset.card := by
  classical
  let Good := {p : Arc X × Set X // IsOpen p.2 ∧ p.2 ⊆ range p.1.f ∧
    ∀ y ∈ p.2, y ∈ B ↔ y = p.1.f 0 ∨ y = p.1.f 1}
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun a : Good => a.val.2) (fun a => a.property.1) (by
      intro x _
      obtain ⟨a, V, hVo, hxV, hVr, hVb⟩ := hcharts x
      exact mem_iUnion.mpr ⟨⟨(a, V), hVo, hVr, hVb⟩, hxV⟩)
  let A : Set (Arc X) := (fun a : Good => a.val.1) '' (↑S : Set Good)
  have hA : A.Finite := S.finite_toSet.image _
  have hcover (x : X) : ∃ a ∈ A, x ∈ interior (range a.f) ∧
      (x ∈ B ↔ x = a.f 0 ∨ x = a.f 1) := by
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact ⟨a.val.1, ⟨a, ha, rfl⟩,
      mem_interior.mpr ⟨a.val.2, a.property.2.1, a.property.1, hx⟩, a.property.2.2 x hx⟩
  let V := cuts A
  let E := edges V
  have hV : V.Finite := cuts_finite hA
  have hcover' (x : X) : ∃ a ∈ A, x ∈ range a.f := by
    obtain ⟨a, ha, hx, _⟩ := hcover x
    exact ⟨a, ha, interior_subset hx⟩
  have hE : E.Finite := edges_finite hA hcover'
  have hBV : B ⊆ V := by
    intro x hx
    obtain ⟨a, ha, hy, hgood⟩ := hcover x
    rcases hgood.mp hx with rfl | rfl
    · exact mem_cuts_zero ha
    · exact mem_cuts_one ha
  let hB := hV.subset hBV
  refine ⟨hB, ?_⟩
  have hcountE (J : Set X) (hJ : J ∈ hE.toFinset) :
      (∑ x ∈ hV.toFinset, if x ∈ closure J then (1 : ℕ) else 0) = 2 := by
    rw [Finset.sum_boole]
    obtain ⟨a, _, s, t, hs, ht, hst, rfl⟩ :=
      edge_representation hA hcover' (hE.mem_toFinset.mp hJ)
    have hpair : hV.toFinset.filter (· ∈ closure (a.f '' Ioo s t)) = {a.f s, a.f t} := by
      have hgap : Disjoint (a.f '' Ioo s t) V := by
        apply disjoint_left.mpr
        intro y hy hv
        obtain ⟨x, hx, he⟩ := hE.mem_toFinset.mp hJ
        rw [← he] at hy
        exact connectedComponentIn_subset _ _ hy hv
      ext x
      simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxV, hx⟩
        have hxd : x ∈ closure (a.f '' Ioo s t) \ (a.f '' Ioo s t) :=
          ⟨hx, fun h => disjoint_left.mp hgap h hxV⟩
        rw [a.closure_segment_diff hst] at hxd
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxd
      · rintro (rfl | rfl)
        · exact ⟨hs, by rw [a.closure_segment hst]; exact ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩⟩
        · exact ⟨ht, by rw [a.closure_segment hst]; exact ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩⟩
    rw [hpair, Finset.card_pair (a.embedding.injective.ne hst.ne)]
    rfl
  have hcountV (x : X) (hx : x ∈ hV.toFinset) :
      (∑ J ∈ hE.toFinset, if x ∈ closure J then (1 : ℕ) else 0) =
        if x ∈ B then 1 else 2 := by
    rw [Finset.sum_boole]
    obtain ⟨a, ha, hy, hgood⟩ := hcover x
    obtain ⟨t, rfl⟩ := interior_subset hy
    have hf : (adjacent V (a.f t)).Finite := hE.subset fun _ h => h.1
    have hfilter : hE.toFinset.filter (fun J => a.f t ∈ closure J) = hf.toFinset := by
      ext J
      simp only [Finset.mem_filter, Finite.mem_toFinset]
      rfl
    rw [hfilter, a.adjacent_card hV (mem_cuts_zero ha) (mem_cuts_one ha)
      (hV.mem_toFinset.mp hx) hy hf]
    have hh := hgood
    simp only [a.embedding.injective.eq_iff] at hh
    simp [hh]
  have hsum : (∑ x ∈ hV.toFinset, if x ∈ B then (1 : ℕ) else 2) = 2 * hE.toFinset.card := by
    calc
      _ = ∑ x ∈ hV.toFinset, ∑ J ∈ hE.toFinset, if x ∈ closure J then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun x hx => (hcountV x hx).symm
      _ = ∑ J ∈ hE.toFinset, ∑ x ∈ hV.toFinset, if x ∈ closure J then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_congr rfl hcountE]
        simp [mul_comm]
  have hfilter : hV.toFinset.filter (· ∈ B) = hB.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finite.mem_toFinset]
    exact and_iff_right_of_imp fun h => hBV h
  rw [Finset.sum_ite, hfilter] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  exact ⟨hE.toFinset.card - (hV.toFinset.filter (· ∉ B)).card, by omega⟩

end CurveParity

open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal

namespace RegularProjection

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem regular_chart {g : E → F} {x : E} (hg : ContDiffAt ℝ 1 g x)
    (hregular : Function.Surjective (fderiv ℝ g x)) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      (∀ y, fderiv ℝ g x (e y) = g y) ∧ ContDiffAt ℝ 1 e.symm (e x) := by
  let L := fderiv ℝ g x
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hregular)
  have hSL (v : F) : L (S v) = v := by
    change (L.comp S) v = v
    rw [hS]
    rfl
  let G := fun y => y + S (g y - L y)
  have Hd : HasFDerivAt (fun y => g y - L y) (0 : E →L[ℝ] F) x := by
    have h := ((hg.differentiableAt (by norm_num)).hasFDerivAt).sub L.hasFDerivAt
    simpa only [show fderiv ℝ g x = L from rfl, sub_self] using! h
  have hG : HasFDerivAt G (ContinuousLinearMap.id ℝ E) x := by
    have h := (hasFDerivAt_id x).add (S.hasFDerivAt.comp x Hd)
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using! h
  have hc : ContDiffAt ℝ 1 G x :=
    contDiffAt_id.add (S.contDiff.contDiffAt.comp x (hg.sub L.contDiff.contDiffAt))
  have hs : HasStrictFDerivAt G
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := hc.hasStrictFDerivAt (x := x) (by norm_num)
    rwa [hG.fderiv] at h
  let e := hs.toOpenPartialHomeomorph G
  have hx : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e, hx, ?_, ?_⟩
  · intro y
    change L (y + S (g y - L y)) = g y
    rw [map_add, hSL]
    abel
  · apply e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ E) (e.map_source hx)
    · rw [e.left_inv hx]
      exact hG
    · rw [e.left_inv hx]
      exact hc

theorem dimH_image_regular_level (p : E →L[ℝ] P) {g : E → F} {S : Set E}
    (hg : ContDiff ℝ 1 g) (hS : IsLindelof S) (hzero : ∀ x ∈ S, g x = 0)
    (hregular : ∀ x ∈ S, Function.Surjective (fderiv ℝ g x)) :
    dimH (p '' S) ≤ (Module.finrank ℝ E - Module.finrank ℝ F : ℕ) := by
  classical
  let d := Module.finrank ℝ E - Module.finrank ℝ F
  have hlocal (x : S) : ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧
      dimH (p '' (S ∩ U)) ≤ d := by
    let L := fderiv ℝ g x
    let K := L.toLinearMap.ker
    have hdim : Module.finrank ℝ K = d := by
      have h := L.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (hregular x x.property), finrank_top] at h
      dsimp [K, d]
      omega
    obtain ⟨e, he, heq, hs⟩ := regular_chart hg.contDiffAt (hregular x x.property)
    obtain ⟨C, T₀, hT₀, hLip⟩ := hs.exists_lipschitzOnWith
    obtain ⟨T, hT, hTo, hxT⟩ :=
      _root_.mem_nhds_iff.mp (inter_mem hT₀ (e.open_target.mem_nhds (e.map_source he)))
    let U := e.source ∩ e ⁻¹' T
    refine ⟨U, e.isOpen_inter_preimage hTo, ⟨he, hxT⟩, ?_⟩
    let q : K → P := fun z => p (e.symm z.val)
    let R : Set K := Subtype.val ⁻¹' T
    have hq : p '' (S ∩ U) ⊆ q '' R := by
      rintro _ ⟨y, ⟨hyS, hyU⟩, rfl⟩
      have hker : e y ∈ K := by
        change L (e y) = 0
        rw [heq y, hzero y hyS]
      exact ⟨⟨e y, hker⟩, hyU.2, by simp [q, e.left_inv hyU.1]⟩
    have hval : LipschitzWith 1 (Subtype.val : K → E) :=
      (show Isometry (Subtype.val : K → E) from fun _ _ => rfl).lipschitz
    have hLip' : LipschitzOnWith ((‖p‖₊ * C) * 1) q R :=
      (p.lipschitz.comp_lipschitzOnWith hLip).comp hval.lipschitzOnWith
        (fun _ hz => (hT hz).1)
    calc
      dimH (p '' (S ∩ U)) ≤ dimH (q '' R) := dimH_mono hq
      _ ≤ dimH R := by
        simpa using (holderOnWith_one.mpr hLip').dimH_image_le zero_lt_one
      _ ≤ dimH (univ : Set K) := dimH_mono (subset_univ _)
      _ = d := by rw [Real.dimH_univ_eq_finrank, hdim]
  choose U hU hxU hbound using hlocal
  obtain ⟨J, hJ, hcover⟩ := hS.elim_countable_subcover U hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x,hx⟩⟩)
  have hsub : p '' S ⊆ ⋃ i ∈ J, p '' (S ∩ U i) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxU⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨i, hi, x, ⟨hx, hxU⟩, rfl⟩
  exact (dimH_mono hsub).trans (by
    rw [dimH_bUnion hJ]
    exact iSup_le fun i => iSup_le fun _ => hbound i)

theorem surjective_fderiv_prod_family {f : E → F} {G : E × P → F} {x : E} {p : P}
    (hf : DifferentiableAt ℝ f x) (hG : DifferentiableAt ℝ G (x,p))
    (sf : Function.Surjective (fderiv ℝ f x)) (L : P →L[ℝ] F)
    (hLin : ∀ z : P, G (x,z) = L z + (G (x,0))) (sL : Function.Surjective L) :
    Function.Surjective (fderiv ℝ (fun z : E × P => (f z.1, G z)) (x,p)) := by
  let J := fderiv ℝ G (x,p)
  let ι := ContinuousLinearMap.inr ℝ E P
  let π := ContinuousLinearMap.fst ℝ E P
  have hslice : HasFDerivAt (fun z : P => (x,z)) ι p := by
    have h := (ι.hasFDerivAt (x := p)).add_const (x, (0 : P))
    have heq : (fun z : P => ι z + (x, (0 : P))) = fun z => (x,z) := by
      funext z
      simp [ι]
    simpa only [heq] using h
  have hJ : J.comp ι = L := by
    have h := (hG.hasFDerivAt.comp p hslice).fderiv
    have heq : G ∘ (fun z : P => (x,z)) = fun z : P => L z + G (x,0) := funext hLin
    rw [heq, (L.hasFDerivAt.add_const (G (x,0))).fderiv] at h
    exact h.symm
  have hDf : HasFDerivAt (fun z : E × P => (f z.1, G z))
      (((fderiv ℝ f x).comp π).prod J) (x,p) :=
    (hf.hasFDerivAt.comp (x,p) π.hasFDerivAt).prodMk hG.hasFDerivAt
  intro y
  rw [hDf.fderiv]
  obtain ⟨u, hu⟩ := sf y.1
  obtain ⟨v, hv⟩ := sL (y.2 - J (u,0))
  refine ⟨(u,v), Prod.ext hu ?_⟩
  change J (u,v) = y.2
  have he : (u,v) = (u,0) + ι v := by simp [ι]
  rw [he, map_add, ← ContinuousLinearMap.comp_apply, hJ, hv]
  abel

theorem dimH_bad_direction {f : E → F} {S : Set E}
    (hf : ContDiff ℝ 2 f) (hzero : ∀ x ∈ S, f x = 0)
    (hregular : ∀ x ∈ S, Function.Surjective (fderiv ℝ f x)) :
    dimH {a : E | ∃ x ∈ S, fderiv ℝ f x a = 0} ≤
      (Module.finrank ℝ (E × E) - Module.finrank ℝ (F × F) : ℕ) := by
  let G : E × E → F := fun z => fderiv ℝ f z.1 z.2
  let W : Set (E × E) := {z | z.1 ∈ S ∧ G z = 0}
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hG : ContDiff ℝ 1 G := (hD.comp contDiff_fst).clm_apply contDiff_snd
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have heq : {a : E | ∃ x ∈ S, fderiv ℝ f x a = 0} =
      (ContinuousLinearMap.snd ℝ E E) '' W := by
    ext a
    constructor
    · rintro ⟨x, hx, ha⟩
      exact ⟨(x,a), ⟨hx,ha⟩, rfl⟩
    · rintro ⟨⟨x,a⟩, ⟨hx,ha⟩, rfl⟩
      exact ⟨x,hx,ha⟩
  rw [heq]
  apply dimH_image_regular_level _ ((hf₁.comp contDiff_fst).prodMk hG)
  · exact isLindelof_iff_lindelofSpace.mpr inferInstance
  · intro z hz
    exact Prod.ext (hzero z.1 hz.1) hz.2
  · rintro ⟨x,a⟩ hz
    apply surjective_fderiv_prod_family (hf₁.differentiable (by norm_num) x)
      (hG.differentiable (by norm_num) (x,a)) (hregular x hz.1) (fderiv ℝ f x)
    · intro v
      simp [G]
    · exact hregular x hz.1

theorem addHaar_image_critical_regular_level [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (p : E →L[ℝ] P) {g : E → F} {S : Set E}
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x) (hS : IsLindelof S)
    (hzero : ∀ x ∈ S, g x = 0)
    (hregular : ∀ x ∈ S, Function.Surjective (fderiv ℝ g x))
    (hdim : Module.finrank ℝ E - Module.finrank ℝ F = Module.finrank ℝ P)
    (hcritical : ∀ x ∈ S, ¬ Function.Surjective
      (fun v : (fderiv ℝ g x).toLinearMap.ker => p v.val)) : μ (p '' S) = 0 := by
  classical
  have hlocal (x : S) : ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧ μ (p '' (S ∩ U)) = 0 := by
    let L := fderiv ℝ g x
    let K := L.toLinearMap.ker
    have hK : Module.finrank ℝ P = Module.finrank ℝ K := by
      have h := L.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (hregular x x.property), finrank_top] at h
      dsimp [K]
      omega
    let i := (LinearEquiv.ofFinrankEq P K hK).toContinuousLinearEquiv
    let Q : P →L[ℝ] E := K.subtypeL.comp i.toContinuousLinearMap
    obtain ⟨e, he, heq, hs⟩ := regular_chart (hg x x.property) (hregular x x.property)
    obtain ⟨T₀, hT₀, hSmooth⟩ := hs.contDiffOn (m := 1) le_rfl (by norm_num)
    obtain ⟨T, hT, hTo, hxT⟩ :=
      _root_.mem_nhds_iff.mp (inter_mem hT₀ (e.open_target.mem_nhds (e.map_source he)))
    let U := e.source ∩ e ⁻¹' T
    let V := Q ⁻¹' T
    let q : P → P := fun z => p (e.symm (Q z))
    have hV : IsOpen V := hTo.preimage Q.continuous
    have hQ (z : P) : L (Q z) = 0 := (i z).property
    have hderiv (z : P) (hz : z ∈ V) :
        HasFDerivAt (e.symm ∘ Q) ((fderiv ℝ e.symm (Q z)).comp Q) z :=
      ((hSmooth.mono (fun _ hy => (hT hy).1)).differentiableOn (by norm_num)
        |>.differentiableAt (hTo.mem_nhds hz)).hasFDerivAt.comp z Q.hasFDerivAt
    let R := {z ∈ V | e.symm (Q z) ∈ S}
    have hsing (z : P) (hz : z ∈ R) : ¬ Function.Surjective (fderiv ℝ q z) := by
      let J := (fderiv ℝ e.symm (Q z)).comp Q
      have hD : HasFDerivAt (e.symm ∘ Q) J z := hderiv z hz.1
      have hDq : HasFDerivAt q (p.comp J) z := p.hasFDerivAt.comp z hD
      have hDg := ((hg _ hz.2).differentiableAt (by norm_num)).hasFDerivAt.comp z hD
      have hEq : (g ∘ (e.symm ∘ Q)) =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hV.mem_nhds hz.1] with y hy
        change g (e.symm (Q y)) = 0
        rw [← heq, e.right_inv (hT hy).2, hQ]
      have hJ0 : (fderiv ℝ g (e.symm (Q z))).comp J = 0 :=
        (hDg.congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_const _ _)
      rw [hDq.fderiv]
      intro hsurj
      apply hcritical _ hz.2
      intro b
      obtain ⟨a, ha⟩ := hsurj b
      refine ⟨⟨J a, ?_⟩, ha⟩
      exact DFunLike.congr_fun hJ0 a
    have hq : p '' (S ∩ U) ⊆ q '' R := by
      rintro _ ⟨y, ⟨hyS, hyU⟩, rfl⟩
      have hker : e y ∈ K := by
        change L (e y) = 0
        rw [heq y, hzero y hyS]
      let z := i.symm ⟨e y, hker⟩
      have hz : Q z = e y := by simp [Q, z]
      exact ⟨z, ⟨by simpa only [V, mem_preimage, hz] using hyU.2,
        by simpa only [hz, e.left_inv hyU.1] using hyS⟩, by simp [q, hz, e.left_inv hyU.1]⟩
    refine ⟨U, e.isOpen_inter_preimage hTo, ⟨he, hxT⟩,
      measure_mono_null hq ?_⟩
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun z => fderiv ℝ q z)
    · intro z hz
      have hD : HasFDerivAt q _ z := p.hasFDerivAt.comp z (hderiv z hz.1)
      exact hD.differentiableAt.hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro h
      exact hsing z hz (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp h))
  choose U hU hxU hnull using hlocal
  obtain ⟨J, hJ, hcover⟩ := hS.elim_countable_subcover U hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x,hx⟩⟩)
  have hsub : p '' S ⊆ ⋃ i : J, p '' (S ∩ U i.val) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxU⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, x, ⟨hx, hxU⟩, rfl⟩
  letI : Countable J := hJ.to_subtype
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr fun i => hnull i)

private theorem slice_surjective_of_kernel_projection
    {g : E × P → F} {z : E × P} (hg : DifferentiableAt ℝ g z)
    (hg' : Function.Surjective (fderiv ℝ g z))
    (hker : Function.Surjective (fun v : (fderiv ℝ g z).toLinearMap.ker => v.val.2)) :
    Function.Surjective (fderiv ℝ (fun x => g (x,z.2)) z.1) := by
  let L := fderiv ℝ g z
  let i := ContinuousLinearMap.inl ℝ E P
  have hi : HasFDerivAt (fun x : E => (x,z.2)) i z.1 := by
    have h := (i.hasFDerivAt (x := z.1)).add_const ((0 : E), z.2)
    have heq : (fun x : E => i x + (0, z.2)) = fun x => (x,z.2) := by
      funext x
      simp [i]
    simpa only [heq] using h
  have hD : HasFDerivAt (fun x => g (x,z.2)) (L.comp i) z.1 := hg.hasFDerivAt.comp z.1 hi
  rw [hD.fderiv]
  intro y
  obtain ⟨v, hv⟩ := hg' y
  obtain ⟨w, hw⟩ := hker v.2
  refine ⟨v.1 - w.val.1, ?_⟩
  have he : i (v.1 - w.val.1) = v - w.val := by
    refine Prod.ext ?_ ?_
    · rfl
    · change (0 : P) = v.2 - w.val.2
      change w.val.2 = v.2 at hw
      rw [hw, sub_self]
  rw [ContinuousLinearMap.comp_apply, he, map_sub, hv, show L w.val = 0 from w.property, sub_zero]

theorem addHaar_bad_slice [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {g : E × P → F} {S : Set (E × P)}
    (hg : ∀ z ∈ S, ContDiffAt ℝ 1 g z) (hzero : ∀ z ∈ S, g z = 0)
    (hregular : ∀ z ∈ S, Function.Surjective (fderiv ℝ g z))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    μ {p : P | ∃ x, (x,p) ∈ S ∧
      ¬ Function.Surjective (fderiv ℝ (fun v => g (v,p)) x)} = 0 := by
  let W := {z ∈ S | ¬ Function.Surjective (fderiv ℝ (fun v => g (v,z.2)) z.1)}
  let π := ContinuousLinearMap.snd ℝ E P
  have heq : {p : P | ∃ x, (x,p) ∈ S ∧
      ¬ Function.Surjective (fderiv ℝ (fun v => g (v,p)) x)} = π '' W := by
    ext p
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(x,p), hx, rfl⟩
    · rintro ⟨⟨x,p⟩, hx, rfl⟩
      exact ⟨x, hx⟩
  rw [heq]
  apply addHaar_image_critical_regular_level μ π (fun z hz => hg z hz.1)
    (isLindelof_iff_lindelofSpace.mpr inferInstance)
    (fun z hz => hzero z hz.1) (fun z hz => hregular z hz.1)
  · simp [Module.finrank_prod, hdim]
  · intro z hz hsurj
    exact hz.2 (slice_surjective_of_kernel_projection ((hg z hz.1).differentiableAt (by norm_num))
      (hregular z hz.1) hsurj)

private def secantMap (f : E → F) (z : (E × ℝ) × E) : F × F :=
  (f (z.1.1 + z.1.2 • z.2), f (z.1.1 - z.1.2 • z.2))

theorem addHaar_bad_secant [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → F} {S : Set E}
    (hf : ContDiff ℝ 1 f) (hzero : ∀ x ∈ S, f x = 0)
    (hregular : ∀ x ∈ S, Function.Surjective (fderiv ℝ f x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F + Module.finrank ℝ F) :
    μ {a : E | ∃ x : E, ∃ r : ℝ, 0 < r ∧ x + r • a ∈ S ∧ x - r • a ∈ S ∧
      ¬ Function.Surjective (fderiv ℝ (fun v : E × ℝ => secantMap f (v,a)) (x,r))} = 0 := by
  let W : Set ((E × ℝ) × E) :=
    {z | 0 < z.1.2 ∧ z.1.1 + z.1.2 • z.2 ∈ S ∧ z.1.1 - z.1.2 • z.2 ∈ S}
  have hG : ContDiff ℝ 1 (secantMap f) := by
    unfold secantMap
    exact (hf.comp (by fun_prop)).prodMk (hf.comp (by fun_prop))
  have htotal (z : (E × ℝ) × E) (hz : z ∈ W) :
      Function.Surjective (fderiv ℝ (secantMap f) z) := by
    rcases z with ⟨⟨x,r⟩,a⟩
    rcases hz with ⟨hr, hplus, hminus⟩
    let i : E × E → (E × ℝ) × E := fun y => ((y.1,r),y.2)
    have hi : DifferentiableAt ℝ i (x,a) := by unfold i; fun_prop
    have hGi := (hG.differentiable (by norm_num) ((x,r),a)).hasFDerivAt.comp (x,a) hi.hasFDerivAt
    let J : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E
    let K : E × E →L[ℝ] E := r • ContinuousLinearMap.snd ℝ E E
    let L₁ := fderiv ℝ f (x + r • a)
    let L₂ := fderiv ℝ f (x - r • a)
    have h₁ : HasFDerivAt (f ∘ (J + K)) (L₁.comp (J + K)) (x,a) :=
      ((hf.differentiable (by norm_num) (x + r • a)).hasFDerivAt).comp (x,a) (J + K).hasFDerivAt
    have h₂ : HasFDerivAt (f ∘ (J - K)) (L₂.comp (J - K)) (x,a) :=
      ((hf.differentiable (by norm_num) (x - r • a)).hasFDerivAt).comp (x,a) (J - K).hasFDerivAt
    have hBoth : HasFDerivAt (secantMap f ∘ i) ((L₁.comp (J + K)).prod (L₂.comp (J - K))) (x,a) :=
      h₁.prodMk h₂
    have heq := hGi.unique hBoth
    intro y
    obtain ⟨u, hu⟩ := hregular _ hplus y.1
    obtain ⟨v, hv⟩ := hregular _ hminus y.2
    let w : E × E := ((1/2 : ℝ) • (u+v), (2*r)⁻¹ • (u-v))
    refine ⟨fderiv ℝ i (x,a) w, ?_⟩
    change ((fderiv ℝ (secantMap f) ((x,r),a)).comp (fderiv ℝ i (x,a))) w = y
    rw [heq]
    have hrw : r • w.2 = (1/2 : ℝ) • (u-v) := by
      change r • ((2*r)⁻¹ • (u-v)) = (1/2 : ℝ) • (u-v)
      rw [smul_smul]
      congr 1
      field_simp
    have hJ₁ : (J + K) w = u := by
      change w.1 + r • w.2 = u
      rw [hrw]
      dsimp [w]
      module
    have hJ₂ : (J - K) w = v := by
      change w.1 - r • w.2 = v
      rw [hrw]
      dsimp [w]
      module
    exact Prod.ext ((congrArg L₁ hJ₁).trans hu) ((congrArg L₂ hJ₂).trans hv)
  have hd : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ (F × F) := by
    simpa only [Module.finrank_prod, Module.finrank_self] using hdim
  have h := addHaar_bad_slice μ (S := W) (fun _ _ => hG.contDiffAt)
    (fun _ hz => Prod.ext (hzero _ hz.2.1) (hzero _ hz.2.2)) htotal hd
  convert h using 2
  ext a
  constructor
  · rintro ⟨x, r, hr, h₁, h₂, hbad⟩
    exact ⟨(x,r), ⟨hr,h₁,h₂⟩, hbad⟩
  · rintro ⟨⟨x,r⟩, ⟨hr,h₁,h₂⟩, hbad⟩
    exact ⟨x,r,hr,h₁,h₂,hbad⟩

theorem addHaar_bad_product_affine [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] {f : E → F} {G : E × P → F} {S : Set (E × P)}
    (hf : ContDiff ℝ 1 f) (hG : ContDiff ℝ 1 G)
    (hzero : ∀ z ∈ S, f z.1 = 0 ∧ G z = 0)
    (hregular : ∀ z ∈ S, Function.Surjective (fderiv ℝ f z.1))
    (haffine : ∀ z ∈ S, ∃ L : P →L[ℝ] F, Function.Surjective L ∧
      ∀ p, G (z.1,p) = L p + G (z.1,0))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ (F × F)) :
    μ {p : P | ∃ x, (x,p) ∈ S ∧
      ¬ Function.Surjective (fderiv ℝ (fun v => (f v, G (v,p))) x)} = 0 := by
  have hpair : ContDiff ℝ 1 (fun z : E × P => (f z.1, G z)) :=
    (hf.comp contDiff_fst).prodMk hG
  apply addHaar_bad_slice μ (fun _ _ => hpair.contDiffAt)
    (fun z hz => Prod.ext (hzero z hz).1 (hzero z hz).2) _ hdim
  rintro ⟨x,p⟩ hz
  obtain ⟨L, hL, ha⟩ := haffine (x,p) hz
  exact surjective_fderiv_prod_family (hf.differentiable (by norm_num) x)
    (hG.differentiable (by norm_num) (x,p)) (hregular (x,p) hz) L ha hL

theorem dense_good_direction [MeasurableSpace E] [BorelSpace E] {f : E → F} {S : Set E}
    (hf : ContDiff ℝ 2 f) (hzero : ∀ x ∈ S, f x = 0)
    (hregular : ∀ x ∈ S, Function.Surjective (fderiv ℝ f x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F + Module.finrank ℝ F)
    (hpos : 1 < Module.finrank ℝ E) :
    Dense {a : E | (∀ x ∈ S, fderiv ℝ f x a ≠ 0) ∧
      ∀ (x : E) (r : ℝ), 0 < r → x + r • a ∈ S → x - r • a ∈ S →
        Function.Surjective (fderiv ℝ (fun v : E × ℝ => secantMap f (v,a)) (x,r))} := by
  let μ : Measure E := μH[Module.finrank ℝ E]
  let A : Set E := {a | ∃ x ∈ S, fderiv ℝ f x a = 0}
  let B : Set E := {a | ∃ x : E, ∃ r : ℝ, 0 < r ∧ x + r • a ∈ S ∧ x - r • a ∈ S ∧
      ¬ Function.Surjective (fderiv ℝ (fun v : E × ℝ => secantMap f (v,a)) (x,r))}
  have hA : μ A = 0 := by
    have hdA : dimH A < (Module.finrank ℝ E : ℝ≥0∞) := by
      apply (dimH_bad_direction hf hzero hregular).trans_lt
      rw [Module.finrank_prod, Module.finrank_prod, ← hdim]
      exact_mod_cast (show Module.finrank ℝ E + Module.finrank ℝ E - (Module.finrank ℝ E + 1)
        < Module.finrank ℝ E by omega)
    exact hausdorffMeasure_of_dimH_lt (s := A) (d := (Module.finrank ℝ E : ℝ≥0))
      (by simpa only [ENNReal.coe_natCast] using hdA)
  have hB : μ B = 0 := addHaar_bad_secant μ (hf.of_le (by norm_num)) hzero hregular hdim
  have hd : Dense (A ∪ B)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro U hU hn
    by_contra! h
    have hsub : U ⊆ A ∪ B := by
      intro x hx
      by_contra hxAB
      have hx' : x ∈ U ∩ (A ∪ B)ᶜ := ⟨hx, hxAB⟩
      rwa [h] at hx'
    exact (hU.measure_pos μ hn).ne' (measure_mono_null hsub (measure_union_null hA hB))
  apply hd.mono
  intro a ha
  refine ⟨fun x hx he => ha (Or.inl ⟨x,hx,he⟩), fun x r hr h₁ h₂ => ?_⟩
  by_contra hs
  exact ha (Or.inr ⟨x,r,hr,h₁,h₂,hs⟩)

end RegularProjection

open Set Filter Metric Topology
open scoped unitInterval

namespace RegularCurve

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem prod_surjective {D : E →L[ℝ] F} {c : E →L[ℝ] ℝ}
    (hD : Function.Surjective D) {v : E} (hv : D v = 0) (hc : c v ≠ 0) :
    Function.Surjective (c.prod D) := by
  intro y
  obtain ⟨w, hw⟩ := hD y.2
  refine ⟨w + ((y.1 - c w) / c v) • v, Prod.ext ?_ ?_⟩
  · change c (w + ((y.1 - c w) / c v) • v) = y.1
    rw [map_add, map_smul]
    change c w + (y.1 - c w) / c v * c v = y.1
    rw [div_mul_cancel₀ _ hc]
    ring
  · change D (w + ((y.1 - c w) / c v) • v) = y.2
    rw [map_add, map_smul, hv, smul_zero, add_zero, hw]

theorem exists_product_surjective {D : E →L[ℝ] F}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hD : Function.Surjective D) :
    ∃ c : E →L[ℝ] ℝ, Function.Surjective (c.prod D) := by
  have hker := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, hdim] at hker
  have hpos : 0 < Module.finrank ℝ D.toLinearMap.ker := by omega
  letI := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : D.toLinearMap.ker)
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨c, -, hc⟩ := exists_dual_vector (𝕜 := ℝ) v.val (norm_ne_zero_iff.mpr hv')
  exact ⟨c, prod_surjective hD v.property (hc.symm ▸ norm_ne_zero_iff.mpr hv')⟩

private theorem local_chart {G : E → F} (hG : ContDiff ℝ 1 G)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (x : E) (c : E →L[ℝ] ℝ) (hs : Function.Surjective (c.prod (fderiv ℝ G x))) :
    ∃ e : OpenPartialHomeomorph E (ℝ × F), x ∈ e.source ∧
      ∀ y, e y = (c (y - x), G y) := by
  let g := fun y => (c (y - x), G y)
  let D := c.prod (fderiv ℝ G x)
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (ℝ × F) := by
    simp [Module.finrank_prod, hdim, Nat.add_comm]
  have hb : Function.Bijective D :=
    ⟨(D.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').2 hs, hs⟩
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt g D x :=
    (c.hasFDerivAt.sub_const (c x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => map_sub c y x) |>.prodMk
        (hG.differentiable (by norm_num) x).hasFDerivAt
  have hg : ContDiff ℝ 1 g := (c.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk hG
  have hstrict : HasStrictFDerivAt g L.toContinuousLinearMap x := by
    have h := hg.hasStrictFDerivAt (x := x) (by norm_num)
    rwa [hd.fderiv] at h
  exact ⟨hstrict.toOpenPartialHomeomorph g, hstrict.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

private theorem chart_arc (S : Set E) (B : Set S) {G : E → F}
    (hG : ContDiff ℝ 1 G) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (x : S) (hxG : G x = 0) (c : E →L[ℝ] ℝ)
    (hs : Function.Surjective (c.prod (fderiv ℝ G x)))
    (bd : Prop) [Decidable bd]
    (hS : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ G y = 0 ∧ (bd → 0 ≤ c (y - x.val)))
    (hB : ∀ᶠ y in 𝓝 x, y ∈ B ↔ bd ∧ c (y.val - x.val) = 0) :
    ∃ a : CurveParity.Arc S, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ range a.f ∧
      ∀ y ∈ V, y ∈ B ↔ y = a.f 0 ∨ y = a.f 1 := by
  obtain ⟨e, he, heq⟩ := local_chart hG hdim x.val c hs
  rw [_root_.eventually_nhds_iff] at hS
  obtain ⟨W, hW, hWo, hxW⟩ := hS
  have hB' : ∀ᶠ y : E in 𝓝 x.val, ∀ hy : y ∈ S, (⟨y, hy⟩ : S) ∈ B ↔
      bd ∧ c (y - x.val) = 0 := by
    rw [nhds_subtype_eq_comap, eventually_comap] at hB
    filter_upwards [hB] with y hy hyS
    exact hy ⟨y, hyS⟩ rfl
  rw [_root_.eventually_nhds_iff] at hB'
  obtain ⟨W', hW', hW'o, hxW'⟩ := hB'
  let e' := e.restrOpen (W ∩ W') (hWo.inter hW'o)
  have he'x : x.val ∈ e'.source := ⟨he, hxW, hxW'⟩
  have he'q (y : E) : e' y = (c (y - x.val), G y) := heq y
  have he'0 : (0, (0 : F)) ∈ e'.target := by
    simpa only [he'q, sub_self, map_zero, hxG] using e'.map_source he'x
  let j : ℝ → ℝ × F := fun t => (t, 0)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((e'.open_target.preimage hj).mem_nhds (show j 0 ∈ e'.target from he'0))
  let l := if bd then (0 : ℝ) else -r/2
  let u := r/2
  have hlu : l < u := by
    dsimp [l, u]
    split <;> linarith
  have hjt (t : ℝ) (ht : t ∈ Icc l u) : j t ∈ e'.target := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hlt : -r/2 ≤ l := by dsimp [l]; split <;> linarith
    exact ⟨by linarith [ht.1], by dsimp [u] at ht; linarith [ht.2]⟩
  have hjS (t : ℝ) (ht : t ∈ Icc l u) : e'.symm (j t) ∈ S := by
    have hsource := e'.map_target (hjt t ht)
    have hright := e'.right_inv (hjt t ht)
    rw [he'q] at hright
    refine (hW _ hsource.2.1).mpr ⟨(Prod.mk.inj hright).2, ?_⟩
    intro hb
    rw [(Prod.mk.inj hright).1]
    simpa [l, hb] using ht.1
  let p : Icc l u → S := fun t => ⟨e'.symm (j t), hjS t t.property⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    apply e'.symm.continuousOn.comp_continuous (hj.comp continuous_subtype_val)
    intro t
    change j t.val ∈ e'.target
    exact hjt t.val t.property
  have hcoord (t : Icc l u) : e' (p t).val = j t := e'.right_inv (hjt t t.property)
  have hpInj : Function.Injective p := fun s t h => Subtype.ext
    (congrArg Prod.fst ((hcoord s).symm.trans ((congrArg (fun z : S => e' z.val) h).trans (hcoord t))))
  have hpE : IsEmbedding p := (hp.isClosedEmbedding hpInj).isEmbedding
  let M : Set S := {y | y.val ∈ e'.source ∧ c (y.val - x.val) ∈ Ioo l u}
  have hMo : IsOpen M := (e'.open_source.preimage continuous_subtype_val).inter
    (isOpen_Ioo.preimage (c.continuous.comp (continuous_subtype_val.sub continuous_const)))
  have hback (y : S) (hy : y.val ∈ e'.source)
      (ht : c (y.val - x.val) ∈ Icc l u) : p ⟨_, ht⟩ = y := by
    have hyG := (hW _ hy.2.1).mp y.property
    apply Subtype.ext
    change e'.symm (j (c (y.val - x.val))) = y.val
    rw [show j (c (y.val - x.val)) = e' y.val by rw [he'q, hyG.1]]
    exact e'.left_inv hy
  have hM : p '' (Subtype.val ⁻¹' Ioo l u) = M := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e'.map_target (hjt t t.property), by
        have hc := congrArg Prod.fst (hcoord t)
        rw [he'q] at hc
        change c ((p t).val - x.val) = (t : ℝ) at hc
        rw [hc]
        exact ht⟩
    · intro hy
      exact ⟨⟨_, Ioo_subset_Icc_self hy.2⟩, hy.2, hback y hy.1 (Ioo_subset_Icc_self hy.2)⟩
  let a := CurveParity.Arc.ofIcc hlu p hpE (hM ▸ hMo)
  have har : range a.f = range p := by
    change range (p ∘ CurveParity.affineIcc hlu) = range p
    exact (CurveParity.affineIcc hlu).surjective.range_comp _
  let V : Set S := {y | y.val ∈ e'.source ∧ c (y.val - x.val) ∈ Ioo (-r/4) (r/4)}
  have hVo : IsOpen V := (e'.open_source.preimage continuous_subtype_val).inter
    (isOpen_Ioo.preimage (c.continuous.comp (continuous_subtype_val.sub continuous_const)))
  have hVle (y : S) (hy : y ∈ V) : c (y.val - x.val) ∈ Icc l u := by
    have hl : -r/4 < c (y.val - x.val) := hy.2.1
    have hu : c (y.val - x.val) < r/4 := hy.2.2
    refine ⟨?_, by dsimp [u]; linarith⟩
    by_cases hb : bd
    · simpa [l, hb] using ((hW _ hy.1.2.1).mp y.property).2 hb
    · change l ≤ c (y.val - x.val)
      rw [show l = -r/2 from if_neg hb]
      linarith
  refine ⟨a, V, hVo, ⟨he'x, by simp; constructor <;> linarith⟩, ?_, ?_⟩
  · intro y hy
    rw [har]
    exact ⟨⟨_, hVle y hy⟩, hback y hy.1 (hVle y hy)⟩
  · intro y hy
    have h0 : c ((a.f 0).val - x.val) = l := by
      change c ((p (CurveParity.affineIcc hlu 0)).val - x.val) = l
      have hh := congrArg Prod.fst (hcoord (CurveParity.affineIcc hlu 0))
      rw [he'q] at hh
      simpa [CurveParity.affineIcc, j] using hh
    have h1 : c ((a.f 1).val - x.val) = u := by
      change c ((p (CurveParity.affineIcc hlu 1)).val - x.val) = u
      have hh := congrArg Prod.fst (hcoord (CurveParity.affineIcc hlu 1))
      rw [he'q] at hh
      simpa [CurveParity.affineIcc, j] using hh
    rw [hW' _ hy.1.2.2 y.property]
    constructor
    · rintro ⟨hb, hz⟩
      left
      rw [← hback y hy.1 (hVle y hy)]
      change p _ = p _
      congr 1
      apply Subtype.ext
      simpa [CurveParity.affineIcc, l, hb] using hz
    · rintro (heq0 | heq1)
      · by_cases hb : bd
        · exact ⟨hb, by rw [heq0, h0]; simp [l, hb]⟩
        · have hh : -r/4 < c (y.val - x.val) := hy.2.1
          rw [heq0, h0, show l = -r/2 from if_neg hb] at hh
          exfalso
          linarith
      · have hh : c (y.val - x.val) < r/4 := hy.2.2
        rw [heq1, h1] at hh
        exfalso
        dsimp [u] at hh
        linarith

end RegularCurve

open Set Filter Metric Topology

namespace RegularCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem nonneg_derivative_zero {χ : E → ℝ}
    (hn : ∀ x, 0 ≤ χ x) {x : E} (hx : χ x = 0) : fderiv ℝ χ x = 0 := by
  have hm : IsMinOn χ univ x := fun y _ => by rw [hx]; exact hn y
  exact (hm.isLocalMin (by simp)).fderiv_eq_zero

theorem even_boundary_of_faces {n : ℕ} {G : E → Fin (n+1) → ℝ}
    (hG : ContDiff ℝ 2 G) (hdim : Module.finrank ℝ E = (n+1)+1)
    {U D : Set E} (hU : IsOpen U) (hD : IsClosed D)
    (hS : IsCompact {x ∈ U ∩ D | G x = 0})
    (hface : ∀ x ∈ U ∩ D, G x = 0 → x ∉ interior D →
      ∃ c : E →L[ℝ] ℝ, Function.Surjective (c.prod (fderiv ℝ G x)) ∧
        (∀ᶠ y in 𝓝 x, y ∈ D ↔ 0 ≤ c (y-x)) ∧
        (∀ᶠ y in 𝓝 x, y ∈ interior D ↔ 0 < c (y-x))) :
    ∃ hB : {x ∈ U ∩ (D \ interior D) | G x = 0}.Finite, Even hB.toFinset.card := by
  classical
  let S := {x ∈ U ∩ D | G x = 0}
  obtain ⟨V, hVo, hSV, hVU, hV⟩ :=
    exists_open_between_and_isCompact_closure hS hU (fun _ hx => hx.1.1)
  let W := V ∩ interior D
  obtain ⟨χ, hχs, hχ, hχr⟩ := (hVo.inter isOpen_interior).exists_contDiff_support_eq (n := 2)
  have hχiff (x : E) : χ x ≠ 0 ↔ x ∈ W :=
    show x ∈ Function.support χ ↔ x ∈ W by rw [hχs]
  obtain ⟨p, -, hp⟩ := RegularAffine.exists_regular_cutoff hG hχ (by norm_num : 0 < (1:ℝ))
  let A := ContinuousLinearMap.pi p.1
  let Gp := fun x => G x + χ x • (A x + p.2)
  have hGp : ContDiff ℝ 2 Gp := hG.add (hχ.smul (A.contDiff.add contDiff_const))
  have hzero (x : E) (hx : x ∉ W) : Gp x = G x := by
    have hz : χ x = 0 := not_not.mp (mt (hχiff x).mp hx)
    simp [Gp, hz]
  have hderiv (x : E) (hx : x ∉ W) : fderiv ℝ Gp x = fderiv ℝ G x := by
    have hz : χ x = 0 := not_not.mp (mt (hχiff x).mp hx)
    have hn (y : E) : 0 ≤ χ y := (hχr (mem_range_self y)).1
    have hDz := nonneg_derivative_zero hn hz
    have h := ((hG.differentiable (by norm_num) x).hasFDerivAt).add
      (((hχ.differentiable (by norm_num) x).hasFDerivAt).smul
        (A.hasFDerivAt.add_const p.2))
    have hh := h.fderiv
    change fderiv ℝ Gp x = _ at hh
    simpa only [hz, hDz, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, zero_add] using hh
  let T := {x ∈ closure V ∩ D | Gp x = 0}
  have hT : IsCompact T := by
    change IsCompact ((closure V ∩ D) ∩ Gp ⁻¹' {0})
    exact (hV.inter_right hD).inter_right (isClosed_singleton.preimage hGp.continuous)
  have hTV (x : T) : x.val ∈ V := by
    by_contra hx
    have hw : x.val ∉ W := fun h => hx h.1
    have hs : x.val ∈ S := ⟨⟨hVU x.property.1.1, x.property.1.2⟩,
      (hzero _ hw).symm.trans x.property.2⟩
    exact hx (hSV hs)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let B : Set T := {x | x.val ∉ interior D}
  have heven : ∃ hB : B.Finite, Even hB.toFinset.card := by
    apply CurveParity.even_boundary_of_charts
    intro x
    have hxG : Gp x = 0 := x.property.2
    have hxD : x.val ∈ D := x.property.1.2
    have hxV : x.val ∈ V := hTV x
    have hv : ∀ᶠ y in 𝓝 x.val, y ∈ V := hVo.mem_nhds hxV
    have hTloc : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ D ∧ Gp y = 0 := by
      filter_upwards [hv] with y hy
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨subset_closure hy, h.1⟩, h.2⟩⟩
    have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin (n+1) → ℝ) + 1 := by
      simpa only [Module.finrank_fin_fun] using hdim
    by_cases hi : x.val ∈ interior D
    · have hc := hp x ((hχiff x).mpr ⟨hxV, hi⟩) hxG
      obtain ⟨c, hcs⟩ := exists_product_surjective hd hc
      apply chart_arc T B (hGp.of_le (by norm_num)) hd x hxG c hcs False
      · filter_upwards [hTloc, isOpen_interior.mem_nhds hi] with y hy hyi
        simp [hy, interior_subset hyi]
      · filter_upwards [(isOpen_interior.preimage continuous_subtype_val).mem_nhds hi] with y hy
        simp [B, show y.val ∈ interior D from hy]
    · have hw : x.val ∉ W := fun h => hi h.2
      obtain ⟨c, hcs, hcD, hcI⟩ :=
        hface x ⟨hVU (subset_closure hxV), hxD⟩ ((hzero x hw).symm.trans hxG) hi
      rw [← hderiv x hw] at hcs
      apply chart_arc T B (hGp.of_le (by norm_num)) hd x hxG c hcs True
      · filter_upwards [hTloc, hcD] with y hy hyD
        simpa only [hy, hyD, true_implies] using
          (and_comm (a := 0 ≤ c (y - x.val)) (b := Gp y = 0))
      · have hI : ∀ᶠ y : T in 𝓝 x, y.val ∈ interior D ↔ 0 < c (y.val-x.val) :=
          (continuous_subtype_val.continuousAt (x := x)).eventually hcI
        have hC : ∀ᶠ y : T in 𝓝 x, y.val ∈ D ↔ 0 ≤ c (y.val-x.val) :=
          (continuous_subtype_val.continuousAt (x := x)).eventually hcD
        filter_upwards [hI, hC] with y hyI hyC
        have h := hyC.mp y.property.1.2
        simp only [B, mem_setOf_eq, true_and, hyI, not_lt]
        exact ⟨fun h' => le_antisymm h' h, fun h' => h'.le⟩
  obtain ⟨hB, he⟩ := heven
  have hbimage : Subtype.val '' B = {x ∈ U ∩ (D \ interior D) | G x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨hVU y.property.1.1, y.property.1.2, hy⟩,
        (hzero y (fun h => hy h.2)).symm.trans y.property.2⟩
    · rintro ⟨⟨hxU, hxD, hi⟩, hxG⟩
      have hxV : x ∈ V := hSV ⟨⟨hxU, hxD⟩, hxG⟩
      exact ⟨⟨x, ⟨subset_closure hxV, hxD⟩, (hzero x (fun h => hi h.2)).trans hxG⟩, hi, rfl⟩
  have hf : {x ∈ U ∩ (D \ interior D) | G x = 0}.Finite := hbimage ▸ hB.image _
  refine ⟨hf, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hf, ← hbimage, Set.ncard_image_of_injective B Subtype.val_injective,
    Set.ncard_eq_toFinset_card B hB]
  exact he

end RegularCurve

open Set Filter Metric Topology

namespace RegularCurve

variable {E F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι]

def halfspaces (c : ι → E →L[ℝ] ℝ) (k : ι → ℝ) : Set E :=
  {x | ∀ i, 0 ≤ c i x + k i}

theorem mem_interior_halfspaces (c : ι → E →L[ℝ] ℝ) (k : ι → ℝ)
    (hs : ∀ i, Function.Surjective (c i)) (x : E) :
    x ∈ interior (halfspaces c k) ↔ ∀ i, 0 < c i x + k i := by
  have he : halfspaces c k = ⋂ i, (fun x => c i x + k i) ⁻¹' Ici (0:ℝ) := by
    ext y
    simp [halfspaces]
  have hio (i : ι) : IsOpenMap (fun y => c i y + k i) :=
    (Homeomorph.addRight (k i)).isOpenMap.comp
      ((c i).toLinearMap.isOpenMap_of_finiteDimensional (hs i))
  have hc (i : ι) : Continuous (fun y => c i y + k i) := (c i).continuous.add_const _
  rw [he, interior_iInter_of_finite]
  simp_rw [← (hio _).preimage_interior_eq_interior_preimage (hc _) _, interior_Ici]
  simp only [mem_iInter, mem_preimage, mem_Ioi]

theorem even_boundary_halfspaces (c : ι → E →L[ℝ] ℝ) (k : ι → ℝ)
    (hs : ∀ i, Function.Surjective (c i))
    {G : E → F} (hG : ContDiff ℝ 2 G)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hpos : 0 < Module.finrank ℝ F)
    {U : Set E} (hU : IsOpen U) (hS : IsCompact {x ∈ U ∩ halfspaces c k | G x = 0})
    (hface : ∀ x ∈ U ∩ halfspaces c k, G x = 0 → ∀ i, c i x + k i = 0 →
      (∀ j, j ≠ i → 0 < c j x + k j) ∧
        Function.Surjective ((c i).prod (fderiv ℝ G x))) :
    ∃ hB : {x ∈ U ∩ halfspaces c k | G x = 0 ∧ ∃ i, c i x + k i = 0}.Finite,
      Even hB.toFinset.card := by
  classical
  let n := Module.finrank ℝ F - 1
  have hn : Module.finrank ℝ F = n + 1 := by dsimp [n]; omega
  let L : F ≃L[ℝ] (Fin (n+1) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simpa)
  let G' := L ∘ G
  have hG' : ContDiff ℝ 2 G' := L.contDiff.comp hG
  have hz (x : E) : G' x = 0 ↔ G x = 0 := by
    change L (G x) = 0 ↔ _
    rw [← L.map_zero, L.injective.eq_iff]
  have hS' : IsCompact {x ∈ U ∩ halfspaces c k | G' x = 0} := by
    simpa only [hz] using hS
  have hD : IsClosed (halfspaces c k) := by
    have he : halfspaces c k = ⋂ i, {x | 0 ≤ c i x + k i} := by
      ext y
      simp [halfspaces]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((c i).continuous.add_const _)
  have hboundary (x : E) (hx : x ∈ halfspaces c k) :
      x ∉ interior (halfspaces c k) ↔ ∃ i, c i x + k i = 0 := by
    rw [mem_interior_halfspaces c k hs]
    push_neg
    exact ⟨fun ⟨i, hi⟩ => ⟨i, le_antisymm hi (hx i)⟩,
      fun ⟨i, hi⟩ => ⟨i, hi.le⟩⟩
  have hfaced : ∀ x ∈ U ∩ halfspaces c k, G' x = 0 → x ∉ interior (halfspaces c k) →
      ∃ a : E →L[ℝ] ℝ, Function.Surjective (a.prod (fderiv ℝ G' x)) ∧
        (∀ᶠ y in 𝓝 x, y ∈ halfspaces c k ↔ 0 ≤ a (y-x)) ∧
        (∀ᶠ y in 𝓝 x, y ∈ interior (halfspaces c k) ↔ 0 < a (y-x)) := by
    intro x hx hxG hxI
    obtain ⟨i, hi⟩ := (hboundary x hx.2).mp hxI
    obtain ⟨ho, hsurj⟩ := hface x hx ((hz x).mp hxG) i hi
    have hderiv : fderiv ℝ G' x = L.toContinuousLinearMap.comp (fderiv ℝ G x) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp x
        (hG.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have hrel (y : E) : c i (y-x) = c i y + k i := by rw [map_sub]; linarith
    have hothers : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → 0 < c j y + k j := by
      rw [eventually_all]
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall (fun _ h => (h hj).elim)
      · have hj' : ∀ᶠ y in 𝓝 x, 0 < c j y + k j :=
          (isOpen_lt continuous_const ((c j).continuous.add_const _)).mem_nhds (ho j hj)
        exact hj'.mono (fun _ hy _ => hy)
    refine ⟨c i, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨v, hv⟩ := hsurj (y.1, L.symm y.2)
      have hfst : c i v = y.1 := congrArg Prod.fst hv
      refine ⟨v, Prod.ext hfst ?_⟩
      change fderiv ℝ G' x v = y.2
      rw [hderiv, ContinuousLinearMap.comp_apply]
      change L (fderiv ℝ G x v) = y.2
      rw [show fderiv ℝ G x v = L.symm y.2 from congrArg Prod.snd hv, L.apply_symm_apply]
    · filter_upwards [hothers] with y hy
      rw [hrel]
      exact ⟨fun h => h i, fun h j => by
        by_cases hj : j = i
        · simpa [hj] using h
        · exact (hy j hj).le⟩
    · filter_upwards [hothers] with y hy
      rw [mem_interior_halfspaces _ _ hs, hrel]
      exact ⟨fun h => h i, fun h j => by
        by_cases hj : j = i
        · simpa [hj] using h
        · exact hy j hj⟩
  have he := even_boundary_of_faces hG' (hdim.trans (by rw [hn])) hU hD hS' hfaced
  have hset : {x ∈ U ∩ (halfspaces c k \ interior (halfspaces c k)) | G' x = 0} =
      {x ∈ U ∩ halfspaces c k | G x = 0 ∧ ∃ i, c i x + k i = 0} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, (hz x).mp h.2, (hboundary x h.1.2.1).mp h.1.2.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2, (hboundary x h.1.2).mpr h.2.2⟩, (hz x).mpr h.2.1⟩⟩
  rwa [hset] at he

end RegularCurve

open Set Filter Metric Topology MeasureTheory

/- Extend the divided difference through radius zero by integration.
Its value at zero detects a tangent direction. -/
namespace SmoothSecant

noncomputable section

variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private def derivParameter (g : P × ℝ → E) (z : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ P ℝ)

private theorem derivParameter_smooth {g : P × ℝ → E} {m n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) (hm : m+1 ≤ n) :
    ContDiff ℝ m (derivParameter g) := by
  unfold derivParameter
  exact ((ContinuousLinearMap.compL ℝ P (P × ℝ) E).contDiff.comp
    (hg.fderiv_right hm)).clm_apply contDiff_const

private theorem derivParameter_deriv {g : P × ℝ → E} (hg : Differentiable ℝ g)
    (p : P) (t : ℝ) :
    HasFDerivAt (fun x => g (x,t)) (derivParameter g (p,t)) p := by
  let L := ContinuousLinearMap.inl ℝ P ℝ
  have hL : HasFDerivAt (fun x : P => (x,t)) L p := by
    have he : (fun x : P => L x + (0,t)) = fun x => (x,t) := by
      funext x
      change (x+0,0+t) = (x,t)
      simp
    rw [← he]
    exact L.hasFDerivAt.add_const (0,t)
  exact (hg (p,t)).hasFDerivAt.comp p hL

private theorem integral_deriv {g : P × ℝ → E} (hg : ContDiff ℝ 1 g) (p : P) :
    HasFDerivAt (fun x => ∫ t in (0:ℝ)..1, g (x,t))
      (∫ t in (0:ℝ)..1, derivParameter g (p,t)) p := by
  have hD := (derivParameter_smooth (m := 0) hg (by norm_num)).continuous
  have hc (x : P) : Continuous (fun t => g (x,t)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hdc : Continuous (fun t => derivParameter g (p,t)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  let S : Set (P × ℝ) := closedBall p 1 ×ˢ Icc 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hn : S.Nonempty := ⟨(p,0), mem_closedBall_self (by norm_num), by simp⟩
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hn hD.norm.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => ‖derivParameter g b‖) (closedBall_mem_nhds p (by norm_num : (0:ℝ) < 1))
  · exact Eventually.of_forall fun x => (hc x).aestronglyMeasurable
  · exact (hc p).intervalIntegrable 0 1
  · exact hdc.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t ht x hx
    rw [uIoc_of_le zero_le_one] at ht
    exact hmax ⟨hx, ht.1.le, ht.2⟩
  · exact continuous_const.intervalIntegrable 0 1
  · exact Eventually.of_forall fun t _ x _ => derivParameter_deriv (hg.differentiable (by norm_num)) x t

private theorem integral_smooth_two {g : P × ℝ → E} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 2 (fun x => ∫ t in (0:ℝ)..1, g (x,t)) := by
  let g₁ := derivParameter g
  let g₂ := derivParameter g₁
  have hg₁ : ContDiff ℝ 2 g₁ := derivParameter_smooth hg (by norm_num)
  have hg₂ : ContDiff ℝ 1 g₂ := derivParameter_smooth hg₁ (by norm_num)
  have hd₀ := integral_deriv (hg.of_le (by norm_num))
  have hd₁ := integral_deriv (hg₁.of_le (by norm_num))
  have hd₂ := integral_deriv hg₂
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun p => (hd₀ p).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, g (x,t)) =
    (fun x => ∫ t in (0:ℝ)..1, g₁ (x,t)) from funext fun p => (hd₀ p).fderiv]
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun p => (hd₁ p).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, g₁ (x,t)) =
    (fun x => ∫ t in (0:ℝ)..1, g₂ (x,t)) from funext fun p => (hd₁ p).fderiv]
  exact contDiff_zero.mpr (Differentiable.continuous fun p => (hd₂ p).differentiableAt)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def difference (f : P → F) (x : P) (r : ℝ) (v : P) : F :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f (x + ((2*t-1)*r) • v) v

theorem difference_smooth {f : P → F} (hf : ContDiff ℝ 4 f) {x v : E → P} {r : E → ℝ}
    [FiniteDimensional ℝ E] (hx : ContDiff ℝ 3 x) (hr : ContDiff ℝ 3 r) (hv : ContDiff ℝ 3 v) :
    ContDiff ℝ 2 (fun z => difference f (x z) (r z) (v z)) := by
  let g : E × ℝ → F := fun z => fderiv ℝ f (x z.1 + ((2*z.2-1)*r z.1) • v z.1) (v z.1)
  change ContDiff ℝ 2 (fun z => ∫ t in (0:ℝ)..1, g (z,t))
  apply integral_smooth_two
  have hbase : ContDiff ℝ 3 (fun z : E × ℝ => x z.1 + ((2*z.2-1)*r z.1) • v z.1) := by fun_prop
  exact ((hf.fderiv_right (m := 3) (by norm_num)).comp hbase).clm_apply (hv.comp contDiff_fst)

theorem difference_zero (f : P → F) (x v : P) :
    difference f x 0 v = fderiv ℝ f x v := by
  simp [difference, intervalIntegral.integral_const]

theorem difference_smul {f : P → F} (hf : ContDiff ℝ 1 f) (x : P) (r : ℝ) (v : P) :
    (2*r) • difference f x r v = f (x + r • v) - f (x - r • v) := by
  let g := fun t : ℝ => f (x + ((2*t-1)*r) • v)
  let g' := fun t : ℝ => (2*r) • fderiv ℝ f (x + ((2*t-1)*r) • v) v
  have hG (t : ℝ) : HasDerivAt g (g' t) t := by
    have hd := (((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const r
    have h := (hd.smul (hasDerivAt_const t v)).const_add x
    have he : HasDerivAt (fun t : ℝ => x + ((2*t-1)*r) • v) ((2*r) • v) t := by
      simpa using h
    have hc := ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t he
    simpa only [g, g', Function.comp_def, map_smul] using hc
  have hc : Continuous g' := continuous_const.smul
    ((hf.continuous_fderiv (by norm_num)).comp (by fun_prop : Continuous
      (fun t : ℝ => x + ((2*t-1)*r) • v)) |>.clm_apply continuous_const)
  rw [difference, ← intervalIntegral.integral_smul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hc.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1, g' t) = _
  have hg0 : g 0 = f (x - r • v) := by simp [g, sub_eq_add_neg, ← neg_smul]
  have hg1 : g 1 = f (x + r • v) := by norm_num [g]
  rwa [hg0, hg1] at h

end

end SmoothSecant

open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

private def FramedLevel.extDomain (M : FramedLevel) : Set FillingAmbient :=
  M.U ∩ {x | -1/2 < x.1}

private theorem FramedLevel.extDomain_open (M : FramedLevel) : IsOpen M.extDomain :=
  M.open_U.inter (isOpen_lt continuous_const continuous_fst)

private def FramedLevel.extLevel (M : FramedLevel) : Set FillingAmbient :=
  {x ∈ M.extDomain | M.F x = 0}

private theorem FramedLevel.extLevel_regular (M : FramedLevel) {x : FillingAmbient}
    (hx : x ∈ M.extLevel) : Function.Surjective (fderiv ℝ M.F x) :=
  M.extendedRegular x hx.1.1 hx.1.2 hx.2

private theorem dense_of_hausdorff_null {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {B : Set E} (hB : μH[Module.finrank ℝ E] B = 0) :
    Dense Bᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU hn
  by_contra! h
  have hs : U ⊆ B := by
    intro x hx
    by_contra hb
    have hm : x ∈ U ∩ Bᶜ := ⟨hx,hb⟩
    rw [h] at hm
    exact hm
  exact (hU.measure_pos μH[Module.finrank ℝ E] hn).ne' (measure_mono_null hs hB)

private def framedTangentMap (M : FramedLevel) (a b : FillingAmbient) (z : FillingAmbient × ℝ) :
    CenteredCube × CenteredCube :=
  (M.F z.1, fderiv ℝ M.F z.1 (b + z.2 • a))

private theorem filling_finrank : Module.finrank ℝ FillingAmbient = 5 := by
  simp [FillingAmbient, FrameAmbient, Module.finrank_prod]

private theorem centered_finrank : Module.finrank ℝ CenteredCube = 3 := by
  simp [CenteredCube]

private theorem tangent_good_dense (M : FramedLevel) (a : FillingAmbient) :
    Dense {b : FillingAmbient | ∀ z : FillingAmbient × ℝ, z.1 ∈ M.extLevel →
      framedTangentMap M a b z = 0 → Function.Surjective (fderiv ℝ (framedTangentMap M a b) z)} := by
  let S : Set ((FillingAmbient × ℝ) × FillingAmbient) :=
    {z | z.1.1 ∈ M.extLevel ∧ framedTangentMap M a z.2 z.1 = 0}
  let F := M.F ∘ (Prod.fst : FillingAmbient × ℝ → FillingAmbient)
  let G := fun z : (FillingAmbient × ℝ) × FillingAmbient =>
    fderiv ℝ M.F z.1.1 (z.2 + z.1.2 • a)
  have hF : ContDiff ℝ 1 F := (M.smooth.of_le (by simp)).comp contDiff_fst
  have hG : ContDiff ℝ 1 G :=
    ContDiff.clm_apply ((M.smooth.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).comp
      (contDiff_fst.comp contDiff_fst)) (by fun_prop)
  have hnull := RegularProjection.addHaar_bad_product_affine
    (μH[Module.finrank ℝ FillingAmbient]) (S := S) hF hG
    (fun z hz => ⟨hz.1.2, congrArg Prod.snd hz.2⟩) (by
      intro z hz
      have h := (M.smooth.differentiable (by simp) z.1.1).hasFDerivAt.comp z.1
        (ContinuousLinearMap.fst ℝ FillingAmbient ℝ).hasFDerivAt
      rw [show fderiv ℝ F z.1 = _ from h.fderiv]
      exact (M.extLevel_regular hz.1).comp (fun x => ⟨(x,0), rfl⟩)) (by
      intro z hz
      exact ⟨fderiv ℝ M.F z.1.1, M.extLevel_regular hz.1, fun b => by
        simp [G, map_add]⟩) (by simp [Module.finrank_prod, filling_finrank, centered_finrank])
  apply (dense_of_hausdorff_null hnull).mono
  intro b hb z hz hzero
  by_contra hn
  exact hb ⟨z, ⟨hz, hzero⟩, hn⟩

private def planeDet (a b : FillingAmbient) : ℝ := a.2 2 * b.2 3 - a.2 3 * b.2 2

private def planeAlpha (a b : FillingAmbient) : ℝ :=
  (a.2 3 * b.1 - b.2 3 * a.1) / planeDet a b

private def planeBeta (a b : FillingAmbient) : ℝ :=
  (b.2 2 * a.1 - a.2 2 * b.1) / planeDet a b

private theorem planeHeight_zero (a b : FillingAmbient) (h : planeDet a b ≠ 0) :
    frameHeight (planeAlpha a b) (planeBeta a b) a = 0 ∧
    frameHeight (planeAlpha a b) (planeBeta a b) b = 0 := by
  simp only [frameHeight_apply, planeAlpha, planeBeta]
  constructor <;> field_simp <;> unfold planeDet <;> ring

private structure FramedDirections (M : FramedLevel) where
  a : FillingAmbient
  b : FillingAmbient
  det_ne : planeDet a b ≠ 0
  small : |planeAlpha a b| + |planeBeta a b| < 1/16
  nonvanishing : ∀ x ∈ M.extLevel, fderiv ℝ M.F x a ≠ 0
  secant : ∀ x : FillingAmbient, ∀ r : ℝ, 0 < r →
    x + r • a ∈ M.extLevel → x - r • a ∈ M.extLevel →
    Function.Surjective (fderiv ℝ
      (fun v : FillingAmbient × ℝ => RegularProjection.secantMap M.F (v,a)) (x,r))
  tangent : ∀ z : FillingAmbient × ℝ, z.1 ∈ M.extLevel → framedTangentMap M a b z = 0 →
    Function.Surjective (fderiv ℝ (framedTangentMap M a b) z)

private theorem framedDirections_exists (M : FramedLevel) : Nonempty (FramedDirections M) := by
  let a₀ : FillingAmbient := (0, ![0,0,1,0])
  let b₀ : FillingAmbient := (0, ![0,0,0,1])
  have hd0 : planeDet a₀ b₀ = 1 := by
    norm_num [planeDet, a₀, b₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hd : Continuous (fun p : FillingAmbient × FillingAmbient => planeDet p.1 p.2) := by
    unfold planeDet; fun_prop
  have ha0 : planeAlpha a₀ b₀ = 0 := by simp [planeAlpha, a₀, b₀]
  have hb0 : planeBeta a₀ b₀ = 0 := by simp [planeBeta, a₀, b₀]
  have ha : ContinuousAt (fun p : FillingAmbient × FillingAmbient => planeAlpha p.1 p.2) (a₀,b₀) := by
    unfold planeAlpha
    exact ContinuousAt.div (by fun_prop) hd.continuousAt (by change planeDet a₀ b₀ ≠ 0; simp [hd0])
  have hb : ContinuousAt (fun p : FillingAmbient × FillingAmbient => planeBeta p.1 p.2) (a₀,b₀) := by
    unfold planeBeta
    exact ContinuousAt.div (by fun_prop) hd.continuousAt (by change planeDet a₀ b₀ ≠ 0; simp [hd0])
  have hnear : ∀ᶠ p : FillingAmbient × FillingAmbient in 𝓝 (a₀,b₀),
      planeDet p.1 p.2 ≠ 0 ∧ |planeAlpha p.1 p.2| + |planeBeta p.1 p.2| < 1/16 := by
    have h₁ : ∀ᶠ p : FillingAmbient × FillingAmbient in 𝓝 (a₀,b₀), planeDet p.1 p.2 ≠ 0 :=
      hd.continuousAt.eventually_ne (by change planeDet a₀ b₀ ≠ 0; simp [hd0])
    have h₂ : ∀ᶠ p : FillingAmbient × FillingAmbient in 𝓝 (a₀,b₀),
        |planeAlpha p.1 p.2| + |planeBeta p.1 p.2| < 1/16 :=
      (ha.abs.add hb.abs).eventually_lt continuousAt_const (by change |planeAlpha a₀ b₀| + |planeBeta a₀ b₀| < _; norm_num [ha0,hb0])
    exact h₁.and h₂
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp hnear
  have hA := RegularProjection.dense_good_direction
    (M.smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) : ContDiff ℝ 2 M.F) (S := M.extLevel)
    (fun _ hx => hx.2) (fun _ hx => M.extLevel_regular hx) (by
      norm_num [filling_finrank, centered_finrank]) (by norm_num [filling_finrank])
  obtain ⟨a, ha, haR⟩ := (dense_iff_inter_open.mp hA) (ball a₀ ε) isOpen_ball
    ⟨a₀, mem_ball_self hε⟩
  obtain ⟨b, hb, hbR⟩ := (dense_iff_inter_open.mp (tangent_good_dense M a))
    (ball b₀ ε) isOpen_ball ⟨b₀, mem_ball_self hε⟩
  have hab : dist (a,b) (a₀,b₀) < ε := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨ha,hb⟩
  obtain ⟨hdet, hsmall⟩ := hp hab
  exact ⟨⟨a,b,hdet,hsmall,haR.1,haR.2,hbR⟩⟩

end

private def FramedDirections.height {M : FramedLevel} (D : FramedDirections M) :
    FillingAmbient →L[ℝ] ℝ :=
  frameHeight (planeAlpha D.a D.b) (planeBeta D.a D.b)

private theorem FramedDirections.height_a {M : FramedLevel} (D : FramedDirections M) :
    D.height D.a = 0 := (planeHeight_zero _ _ D.det_ne).1

private theorem FramedDirections.height_b {M : FramedLevel} (D : FramedDirections M) :
    D.height D.b = 0 := (planeHeight_zero _ _ D.det_ne).2

private def FramedDirections.cut {M : FramedLevel} (D : FramedDirections M) :
    Set FillingAmbient :=
  {x ∈ M.extLevel | 0 ≤ D.height x}

private theorem FramedDirections.cut_compact {M : FramedLevel} (D : FramedDirections M) :
    IsCompact D.cut := by
  simpa only [FramedDirections.cut, FramedLevel.extLevel, FramedLevel.extDomain,
    FramedDirections.height, mem_setOf_eq, and_assoc, and_left_comm, and_comm] using
    M.tiltedCompact _ _ D.small

private theorem FramedDirections.cut_boundary {M : FramedLevel} (D : FramedDirections M)
    {x : FillingAmbient} (hx : x ∈ D.cut) (hh : D.height x = 0) :
    x.1 = 0 ∧ frameValue x.2 = 0 := M.tiltedBoundary _ _ D.small x hx.1.1.1 hh hx.1.2

private theorem frameValue_raw_zero {w : FrameAmbient} (hw : frameValue w = 0) :
    frameRaw w = 0 := by
  simpa [frameValue] using hw

private theorem plane_coeff_zero {a b : FillingAmbient} (hd : planeDet a b ≠ 0)
    {s t : ℝ} (h₂ : (s • a + t • b).2 2 = 0) (h₃ : (s • a + t • b).2 3 = 0) :
    s = 0 ∧ t = 0 := by
  change s * a.2 2 + t * b.2 2 = 0 at h₂
  change s * a.2 3 + t * b.2 3 = 0 at h₃
  have hₛ : s * planeDet a b = 0 := by
    unfold planeDet
    linear_combination b.2 3 * h₂ - b.2 2 * h₃
  have hₜ : t * planeDet a b = 0 := by
    unfold planeDet
    linear_combination a.2 2 * h₃ - a.2 3 * h₂
  exact ⟨(mul_eq_zero.mp hₛ).resolve_right hd, (mul_eq_zero.mp hₜ).resolve_right hd⟩

private theorem FramedLevel.collarDerivative (M : FramedLevel) {w : FrameAmbient}
    (hw : frameValue w = 0) (v : FillingAmbient) :
    fderiv ℝ M.F (0,w) v = (8 : ℝ) • fderiv ℝ frameRaw w v.2 := by
  have h₀ := frameValue_raw_zero hw
  have hρ : frameRho w = 1/2 := by
    have h := congrFun h₀ 0
    change frameRho w - 1/2 = 0 at h
    linarith
  have hs := frameRaw_smooth_nearCore (x := w) (by rw [hρ]; norm_num)
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt.const_smul (8 : ℝ)
  let pr : FillingAmbient →L[ℝ] FrameAmbient := ContinuousLinearMap.snd ℝ _ _
  have hc : HasFDerivAt (frameValue ∘ Prod.snd)
      (((8 : ℝ) • fderiv ℝ frameRaw w).comp pr) (0,w) :=
    hd.comp (0,w) pr.hasFDerivAt
  rw [(hc.congr_of_eventuallyEq (M.collar w hw)).fderiv]
  rfl

private theorem FramedLevel.collar_normal_zero (M : FramedLevel) {w : FrameAmbient}
    (hw : frameValue w = 0) {v : FillingAmbient}
    (h : fderiv ℝ M.F (0,w) v = 0) : v.2 2 = 0 ∧ v.2 3 = 0 := by
  have h₀ := frameValue_raw_zero hw
  obtain ⟨hc, -, -⟩ := (frameRaw_zero_iff w).mp h₀
  rw [M.collarDerivative hw, frameDeriv_formula _ _ h₀] at h
  have h₂ := congrFun h (1 : Fin 3)
  have h₃ := congrFun h (2 : Fin 3)
  change 8 * (2 * (w 0 * v.2 2 - w 1 * v.2 3)) = 0 at h₂
  change 8 * (2 * (w 1 * v.2 2 + w 0 * v.2 3)) = 0 at h₃
  constructor
  · linear_combination (w 0 / 4) * h₂ + (w 1 / 4) * h₃ - 4 * v.2 2 * hc
  · linear_combination (w 0 / 4) * h₃ - (w 1 / 4) * h₂ - 4 * v.2 3 * hc

private def FramedDirections.secantDirection {M : FramedLevel} (D : FramedDirections M)
    (s : ℝ) : FillingAmbient := Real.sin s • D.a + Real.cos s • D.b

private theorem FramedDirections.secantDirection_smooth {M : FramedLevel} (D : FramedDirections M) :
    ContDiff ℝ 3 D.secantDirection := by
  unfold FramedDirections.secantDirection
  fun_prop

private theorem FramedDirections.secantDirection_height {M : FramedLevel} (D : FramedDirections M)
    (s : ℝ) : D.height (D.secantDirection s) = 0 := by
  simp [FramedDirections.secantDirection, D.height_a, D.height_b]

private theorem FramedDirections.secantDirection_normal_ne {M : FramedLevel} (D : FramedDirections M)
    (s : ℝ) : ¬ ((D.secantDirection s).2 2 = 0 ∧ (D.secantDirection s).2 3 = 0) := by
  rintro ⟨h₂, h₃⟩
  obtain ⟨hs, hc⟩ := plane_coeff_zero D.det_ne h₂ h₃
  have h := Real.sin_sq_add_cos_sq s
  rw [hs, hc] at h
  norm_num at h

private abbrev SecantAmbient := (FillingAmbient × ℝ) × ℝ

private def FramedDirections.secantEnds {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) : FillingAmbient × FillingAmbient :=
  (z.1.1 + z.1.2 • D.secantDirection z.2, z.1.1 - z.1.2 • D.secantDirection z.2)

private theorem FramedDirections.secantEnds_continuous {M : FramedLevel} (D : FramedDirections M) :
    Continuous D.secantEnds := by
  unfold FramedDirections.secantEnds
  have h := D.secantDirection_smooth.continuous
  fun_prop

private def FramedDirections.secantDomain {M : FramedLevel} (D : FramedDirections M) :
    Set SecantAmbient :=
  D.secantEnds ⁻¹' (M.extDomain ×ˢ M.extDomain)

private theorem FramedDirections.secantDomain_open {M : FramedLevel} (D : FramedDirections M) :
    IsOpen D.secantDomain := (M.extDomain_open.prod M.extDomain_open).preimage D.secantEnds_continuous

private def FramedDirections.secantEquation {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) : CenteredCube × CenteredCube :=
  ((1/2 : ℝ) • (M.F (D.secantEnds z).1 + M.F (D.secantEnds z).2),
    SmoothSecant.difference M.F z.1.1 z.1.2 (D.secantDirection z.2))

private theorem FramedLevel.smooth_of_nat (M : FramedLevel) (n : ℕ) : ContDiff ℝ n M.F :=
  M.smooth.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))

private theorem FramedDirections.secantEquation_smooth {M : FramedLevel} (D : FramedDirections M) :
    ContDiff ℝ 2 D.secantEquation := by
  have hdir : ContDiff ℝ 2 D.secantDirection := D.secantDirection_smooth.of_le (by norm_num)
  have he : ContDiff ℝ 2 D.secantEnds := by unfold FramedDirections.secantEnds; fun_prop
  exact ((M.smooth_of_nat 2).comp (contDiff_fst.comp he) |>.add
      ((M.smooth_of_nat 2).comp (contDiff_snd.comp he)) |>.const_smul (1/2 : ℝ)).prodMk
    (SmoothSecant.difference_smooth (M.smooth_of_nat 4) (by fun_prop) (by fun_prop)
      (D.secantDirection_smooth.comp contDiff_snd))

private theorem FramedDirections.secant_equations_nonzero {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) (hr : z.1.2 ≠ 0) :
    D.secantEquation z = 0 ↔ M.F (D.secantEnds z).1 = 0 ∧ M.F (D.secantEnds z).2 = 0 := by
  have hd := SmoothSecant.difference_smul (M.smooth_of_nat 1) z.1.1 z.1.2 (D.secantDirection z.2)
  change (2 * z.1.2) • _ = M.F (D.secantEnds z).1 - M.F (D.secantEnds z).2 at hd
  constructor
  · intro h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change (1/2 : ℝ) • (M.F (D.secantEnds z).1 + M.F (D.secantEnds z).2) = 0 at ha
    change SmoothSecant.difference _ _ _ _ = 0 at hb
    rw [hb, smul_zero, eq_comm, sub_eq_zero] at hd
    rcases smul_eq_zero.mp ha with h | h
    · norm_num at h
    rw [hd, ← two_smul ℝ] at h
    have he := (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact ⟨hd.trans he, he⟩
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext
    · simp [FramedDirections.secantEquation, h₁, h₂]
    · change SmoothSecant.difference _ _ _ _ = 0
      rw [h₁, h₂, sub_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hr)

private theorem FramedDirections.secant_equation_zeroRadius {M : FramedLevel} (D : FramedDirections M)
    (x : FillingAmbient) (s : ℝ) :
    D.secantEquation ((x,0),s) = (M.F x, fderiv ℝ M.F x (D.secantDirection s)) := by
  simp only [FramedDirections.secantEquation, FramedDirections.secantEnds, zero_smul, add_zero,
    sub_zero, SmoothSecant.difference_zero, ← two_smul ℝ, smul_smul]
  norm_num

private theorem FramedDirections.secant_roots_cut {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) (hz : z ∈ D.secantDomain) (hr : 0 ≤ z.1.2)
    (hh : 0 ≤ D.height z.1.1) (he : D.secantEquation z = 0) :
    (D.secantEnds z).1 ∈ D.cut ∧ (D.secantEnds z).2 ∈ D.cut := by
  have hzero : M.F (D.secantEnds z).1 = 0 ∧ M.F (D.secantEnds z).2 = 0 := by
    obtain ⟨⟨x,r⟩,s⟩ := z
    by_cases h : r = 0
    · subst r
      rw [D.secant_equation_zeroRadius] at he
      have hF : M.F x = 0 := congrArg Prod.fst he
      simp [FramedDirections.secantEnds, hF]
    · exact (D.secant_equations_nonzero _ h).mp he
  exact ⟨⟨⟨hz.1, hzero.1⟩, by simpa [FramedDirections.secantEnds, D.secantDirection_height]⟩,
    ⟨⟨hz.2, hzero.2⟩, by simpa [FramedDirections.secantEnds, D.secantDirection_height]⟩⟩

private theorem FramedDirections.secant_roots_above {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) (hz : z ∈ D.secantDomain) (hr : 0 ≤ z.1.2)
    (hh : 0 ≤ D.height z.1.1) (he : D.secantEquation z = 0) : 0 < D.height z.1.1 := by
  by_contra! h
  have hb := le_antisymm h hh
  obtain ⟨hp, hm⟩ := D.secant_roots_cut z hz hr hh he
  obtain ⟨⟨x,r⟩,s⟩ := z
  by_cases h : r = 0
  · subst r
    have hc : x ∈ D.cut := by simpa [FramedDirections.secantEnds] using hp
    obtain ⟨h₁, h₂⟩ := D.cut_boundary hc hb
    rw [D.secant_equation_zeroRadius] at he
    have hD : fderiv ℝ M.F (0,x.2) (D.secantDirection s) = 0 := by
      have hxe : (0,x.2) = x := Prod.ext h₁.symm rfl
      rw [hxe]
      exact congrArg Prod.snd he
    exact D.secantDirection_normal_ne s (M.collar_normal_zero h₂ hD)
  · have hp₀ : D.height (D.secantEnds ((x,r),s)).1 = 0 := by
      simpa [FramedDirections.secantEnds, D.secantDirection_height] using hb
    have hm₀ : D.height (D.secantEnds ((x,r),s)).2 = 0 := by
      simpa [FramedDirections.secantEnds, D.secantDirection_height] using hb
    obtain ⟨-, hpF⟩ := D.cut_boundary hp hp₀
    obtain ⟨-, hmF⟩ := D.cut_boundary hm hm₀
    obtain ⟨-, hp₂, hp₃⟩ := (frameRaw_zero_iff _).mp (frameValue_raw_zero hpF)
    obtain ⟨-, hm₂, hm₃⟩ := (frameRaw_zero_iff _).mp (frameValue_raw_zero hmF)
    change x.2 2 + r * (D.secantDirection s).2 2 = 0 at hp₂
    change x.2 3 + r * (D.secantDirection s).2 3 = 0 at hp₃
    change x.2 2 - r * (D.secantDirection s).2 2 = 0 at hm₂
    change x.2 3 - r * (D.secantDirection s).2 3 = 0 at hm₃
    have h₂ : r * (D.secantDirection s).2 2 = 0 := by linarith
    have h₃ : r * (D.secantDirection s).2 3 = 0 := by linarith
    exact D.secantDirection_normal_ne s
      ⟨(mul_eq_zero.mp h₂).resolve_left h, (mul_eq_zero.mp h₃).resolve_left h⟩

private def secantFaces {M : FramedLevel} (D : FramedDirections M) : Fin 4 → SecantAmbient →L[ℝ] ℝ :=
  ![D.height.comp ((ContinuousLinearMap.fst ℝ FillingAmbient ℝ).comp
      (ContinuousLinearMap.fst ℝ (FillingAmbient × ℝ) ℝ)),
    (ContinuousLinearMap.snd ℝ FillingAmbient ℝ).comp
      (ContinuousLinearMap.fst ℝ (FillingAmbient × ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (FillingAmbient × ℝ) ℝ,
    -(ContinuousLinearMap.snd ℝ (FillingAmbient × ℝ) ℝ)]

private def secantOffsets : Fin 4 → ℝ := ![0,0,Real.pi/2,Real.pi/2]

private theorem mem_secant_halfspaces {M : FramedLevel} (D : FramedDirections M) (z : SecantAmbient) :
    z ∈ RegularCurve.halfspaces (secantFaces D) secantOffsets ↔
      0 ≤ D.height z.1.1 ∧ 0 ≤ z.1.2 ∧ z.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    change 0 ≤ D.height z.1.1 + 0 at h₀
    change 0 ≤ z.1.2 + 0 at h₁
    rw [add_zero] at h₀ h₁
    have h₂ : 0 ≤ z.2 + Real.pi / 2 := h 2
    have h₃ : 0 ≤ -z.2 + Real.pi / 2 := h 3
    exact ⟨h₀,h₁,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i
    fin_cases i
    · change 0 ≤ D.height z.1.1 + 0
      linarith
    · change 0 ≤ z.1.2 + 0
      linarith
    · change 0 ≤ z.2 + Real.pi / 2
      linarith
    · change 0 ≤ -z.2 + Real.pi / 2
      linarith

private theorem FramedDirections.secant_roots_compact {M : FramedLevel} (D : FramedDirections M) :
    IsCompact {z ∈ D.secantDomain ∩ RegularCurve.halfspaces (secantFaces D) secantOffsets |
      D.secantEquation z = 0} := by
  let S := {z : SecantAmbient | D.secantEnds z ∈ D.cut ×ˢ D.cut ∧
    0 ≤ z.1.2 ∧ z.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) ∧ D.secantEquation z = 0}
  have hS : S = {z ∈ D.secantDomain ∩ RegularCurve.halfspaces (secantFaces D) secantOffsets |
      D.secantEquation z = 0} := by
    ext z
    constructor
    · rintro ⟨hends, hr, hs, hzero⟩
      have hh := hends.1.2
      change 0 ≤ D.height (z.1.1 + z.1.2 • D.secantDirection z.2) at hh
      rw [map_add, map_smul, D.secantDirection_height, smul_zero, add_zero] at hh
      exact ⟨⟨⟨hends.1.1.1, hends.2.1.1⟩, (mem_secant_halfspaces _ _).mpr ⟨hh,hr,hs⟩⟩, hzero⟩
    · rintro ⟨⟨hz, hhalf⟩, hzero⟩
      obtain ⟨hh, hr, hs⟩ := (mem_secant_halfspaces _ _).mp hhalf
      exact ⟨D.secant_roots_cut z hz hr hh hzero, hr, hs, hzero⟩
  rw [← hS]
  have hclosed : IsClosed S :=
    ((D.cut_compact.prod D.cut_compact).isClosed.preimage D.secantEnds_continuous).inter
      ((isClosed_le continuous_const (continuous_snd.comp continuous_fst)).inter
        ((isClosed_Icc.preimage continuous_snd).inter
          (isClosed_eq D.secantEquation_smooth.continuous continuous_const)))
  obtain ⟨B, hB⟩ := D.cut_compact.isBounded.exists_norm_le
  let J := Icc (-(Real.pi/2)) (Real.pi/2)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := J)
    ⟨0, by unfold J; constructor <;> linarith [Real.pi_pos]⟩ D.secantDirection_smooth.continuous.norm.continuousOn
  let δ := ‖D.secantDirection s₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (fun h => D.secantDirection_normal_ne s₀ (by simp [h]))
  have hball : S ⊆ closedBall (0 : SecantAmbient) (max (max B (B / δ)) (Real.pi / 2)) := by
    rintro ⟨⟨x,r⟩,s⟩ ⟨hends, hr, hs, -⟩
    have hp : ‖x + r • D.secantDirection s‖ ≤ B := hB _ hends.1
    have hm : ‖x - r • D.secantDirection s‖ ≤ B := hB _ hends.2
    have hx : ‖x‖ ≤ B := by
      have h := norm_add_le (x + r • D.secantDirection s) (x - r • D.secantDirection s)
      rw [show (x + r • D.secantDirection s) + (x - r • D.secantDirection s) = (2 : ℝ) • x by
        rw [two_smul]; abel, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
      linarith
    have hrad : r ≤ B / δ := by
      have h := norm_sub_le (x + r • D.secantDirection s) (x - r • D.secantDirection s)
      rw [show (x + r • D.secantDirection s) - (x - r • D.secantDirection s) =
        (2*r) • D.secantDirection s by rw [mul_smul, two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity)] at h
      have hlow : r * δ ≤ r * ‖D.secantDirection s‖ := mul_le_mul_of_nonneg_left (hmin hs) hr
      exact (le_div_iff₀ hδ).mpr (by linarith)
    have hsabs : |s| ≤ Real.pi / 2 := abs_le.mpr ⟨hs.1, hs.2⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact max_le (max_le (hx.trans (le_max_of_le_left (le_max_left _ _)))
      (hrad.trans (le_max_of_le_left (le_max_right _ _)))) (hsabs.trans (le_max_right _ _))
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hball

namespace RegularCurve

theorem surjective_with_face {E P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E →L[ℝ] ℝ) (i : P →L[ℝ] E) (L : E →L[ℝ] F)
    (ha : Function.Surjective a) (hi : ∀ v, a (i v) = 0)
    (hL : Function.Surjective (L.comp i)) : Function.Surjective (a.prod L) := by
  intro y
  obtain ⟨v,hv⟩ := ha y.1
  obtain ⟨w,hw⟩ := hL (y.2 - L v)
  change L (i w) = y.2 - L v at hw
  refine ⟨v+i w, Prod.ext ?_ ?_⟩
  · change a (v+i w) = y.1
    rw [map_add, hv, hi, add_zero]
  · change L (v+i w) = y.2
    rw [map_add, hw]
    abel

end RegularCurve

private theorem FramedDirections.secant_ends_identity {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) :
    (M.F (D.secantEnds z).1, M.F (D.secantEnds z).2) =
      ((D.secantEquation z).1 + z.1.2 • (D.secantEquation z).2,
       (D.secantEquation z).1 - z.1.2 • (D.secantEquation z).2) := by
  have hd := SmoothSecant.difference_smul (M.smooth_of_nat 1) z.1.1 z.1.2 (D.secantDirection z.2)
  change (2 * z.1.2) • (D.secantEquation z).2 =
    M.F (D.secantEnds z).1 - M.F (D.secantEnds z).2 at hd
  have he : z.1.2 • (D.secantEquation z).2 =
      (1/2 : ℝ) • (M.F (D.secantEnds z).1 - M.F (D.secantEnds z).2) := by
    rw [← hd, smul_smul]
    ring_nf
  have hhalf (v : CenteredCube) : (1/2 : ℝ) • v + (1/2 : ℝ) • v = v := by
    rw [← add_smul]
    norm_num
  apply Prod.ext <;> dsimp only
  · rw [he]
    change _ = (1/2 : ℝ) • (_ + _) + _
    rw [smul_add, smul_sub]
    linear_combination - hhalf (M.F (D.secantEnds z).1)
  · rw [he]
    change _ = (1/2 : ℝ) • (_ + _) - _
    rw [smul_add, smul_sub]
    linear_combination - hhalf (M.F (D.secantEnds z).2)

private theorem FramedDirections.secant_angle_regular {M : FramedLevel} (D : FramedDirections M)
    (u : FillingAmbient × ℝ) (s : ℝ) (hr : 0 < u.2)
    (hs : s = -(Real.pi/2) ∨ s = Real.pi/2)
    (hz : (u,s) ∈ D.secantDomain) (he : D.secantEquation (u,s) = 0) :
    Function.Surjective (fderiv ℝ (fun v : FillingAmbient × ℝ => D.secantEquation (v,s)) u) := by
  let H := fun v : FillingAmbient × ℝ => D.secantEquation (v,s)
  let J := fun v : FillingAmbient × ℝ => (M.F (D.secantEnds (v,s)).1, M.F (D.secantEnds (v,s)).2)
  have hp : (D.secantEnds (u,s)).1 ∈ M.extLevel :=
    ⟨hz.1, ((D.secant_equations_nonzero _ hr.ne').mp he).1⟩
  have hm : (D.secantEnds (u,s)).2 ∈ M.extLevel :=
    ⟨hz.2, ((D.secant_equations_nonzero _ hr.ne').mp he).2⟩
  have hsur : Function.Surjective (fderiv ℝ J u) := by
    rcases hs with rfl | rfl
    · have hdir : D.secantDirection (-(Real.pi/2)) = -D.a := by
        simp [FramedDirections.secantDirection, Real.sin_neg, Real.cos_neg, neg_one_smul]
      have hp' : u.1 + u.2 • D.a ∈ M.extLevel := by
        simpa [FramedDirections.secantEnds, hdir] using hm
      have hm' : u.1 - u.2 • D.a ∈ M.extLevel := by
        simpa [FramedDirections.secantEnds, hdir, sub_eq_add_neg] using hp
      let Q := fun v : FillingAmbient × ℝ => RegularProjection.secantMap M.F (v,D.a)
      have hQ : Differentiable ℝ Q := by
        unfold Q RegularProjection.secantMap
        have hF := (M.smooth_of_nat 1).differentiable (by norm_num)
        fun_prop
      let e := ContinuousLinearEquiv.prodComm ℝ CenteredCube CenteredCube
      have hj : J = e ∘ Q := by
        funext v
        simp [J, Q, RegularProjection.secantMap, FramedDirections.secantEnds, hdir, e, sub_eq_add_neg]
      have hh := e.toContinuousLinearMap.hasFDerivAt.comp u (hQ u).hasFDerivAt
      change HasFDerivAt (e ∘ Q) _ u at hh
      rw [← hj] at hh
      rw [hh.fderiv]
      exact e.surjective.comp (D.secant u.1 u.2 hr hp' hm')
    · have hdir : D.secantDirection (Real.pi/2) = D.a := by
        simp [FramedDirections.secantDirection]
      have hJ : J = fun v : FillingAmbient × ℝ => RegularProjection.secantMap M.F (v,D.a) := by
        funext v
        simp [J, RegularProjection.secantMap, FramedDirections.secantEnds, hdir]
      exact hJ ▸ D.secant u.1 u.2 hr
        (by simpa [FramedDirections.secantEnds, hdir] using hp)
        (by simpa [FramedDirections.secantEnds, hdir] using hm)
  have hH : Differentiable ℝ H :=
    (D.secantEquation_smooth.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const s))
  let L := fderiv ℝ H u
  have h1 := (hH u).hasFDerivAt.fst
  have h2 := (hH u).hasFDerivAt.snd
  have hrD := (ContinuousLinearMap.snd ℝ FillingAmbient ℝ).hasFDerivAt (x := u)
  have hrd := hrD.smul h2
  have hv : H u = 0 := he
  have hEq : J = fun v => ((H v).1 + v.2 • (H v).2, (H v).1 - v.2 • (H v).2) :=
    funext fun v => D.secant_ends_identity (v,s)
  have hrd' : HasFDerivAt (fun v => v.2 • (H v).2)
      (u.2 • ((ContinuousLinearMap.snd ℝ CenteredCube CenteredCube).comp L)) u := by
    simpa [hv, L] using hrd
  have hJ := (h1.add hrd').prodMk (h1.sub hrd')
  change HasFDerivAt (fun v => ((H v).1 + v.2 • (H v).2, (H v).1 - v.2 • (H v).2)) _ u at hJ
  rw [← hEq] at hJ
  rw [hJ.fderiv] at hsur
  intro y
  obtain ⟨v,hv'⟩ := hsur (y.1 + u.2 • y.2, y.1 - u.2 • y.2)
  have ha := congrArg Prod.fst hv'
  have hb := congrArg Prod.snd hv'
  change (L v).1 + u.2 • (L v).2 = y.1 + u.2 • y.2 at ha
  change (L v).1 - u.2 • (L v).2 = y.1 - u.2 • y.2 at hb
  have hsum : (2 : ℝ) • ((L v).1 - y.1) = 0 := by rw [two_smul]; linear_combination ha + hb
  have hdiff : (2 * u.2) • ((L v).2 - y.2) = 0 := by
    rw [mul_smul, two_smul, smul_sub]
    linear_combination ha - hb
  exact ⟨v, Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left (by norm_num)))
    (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hr.ne')))⟩

private theorem FramedDirections.secant_radius_eq {M : FramedLevel} (D : FramedDirections M)
    (x : FillingAmbient) (s : ℝ) (hc : Real.cos s ≠ 0) :
    D.secantEquation ((x,0),s) =
      ((framedTangentMap M D.a D.b (x,Real.tan s)).1,
        Real.cos s • (framedTangentMap M D.a D.b (x,Real.tan s)).2) := by
  rw [D.secant_equation_zeroRadius]
  refine Prod.ext rfl ?_
  dsimp only [Prod.snd, framedTangentMap]
  have ht : Real.cos s * Real.tan s = Real.sin s := by rw [Real.tan_eq_sin_div_cos]; field_simp
  simp only [FramedDirections.secantDirection, smul_add, smul_smul, ht]
  rw [← map_smul, smul_add, smul_smul, ht, add_comm]

private theorem FramedDirections.secant_radius_regular {M : FramedLevel} (D : FramedDirections M)
    (x : FillingAmbient) (s : ℝ) (hx : x ∈ M.extLevel)
    (hs : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (he : D.secantEquation ((x,0),s) = 0) :
    Function.Surjective (fderiv ℝ (fun v : FillingAmbient × ℝ =>
      D.secantEquation ((v.1,0),v.2)) (x,s)) := by
  let p : FillingAmbient × ℝ := (x,s)
  let T := framedTangentMap M D.a D.b
  let ρ := fun v : FillingAmbient × ℝ => (v.1,Real.tan v.2)
  let J := T ∘ ρ
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo hs
  have hT : T (ρ p) = 0 := by
    rw [D.secant_radius_eq x s hc.ne'] at he
    have h₁ : (T (ρ p)).1 = 0 := congrArg Prod.fst he
    have h₂ : Real.cos s • (T (ρ p)).2 = 0 := congrArg Prod.snd he
    exact Prod.ext h₁ ((smul_eq_zero.mp h₂).resolve_left hc.ne')
  have hTd : Differentiable ℝ T := by
    have hF := (M.smooth_of_nat 1).differentiable (by norm_num)
    have hDF := ((M.smooth_of_nat 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    unfold T framedTangentMap
    fun_prop
  let l : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.cos s ^ 2)
  have ht : HasFDerivAt Real.tan l p.2 := (Real.hasDerivAt_tan hc.ne').hasFDerivAt
  have hρ : HasFDerivAt ρ ((ContinuousLinearMap.fst ℝ FillingAmbient ℝ).prod
      (l.comp (ContinuousLinearMap.snd ℝ FillingAmbient ℝ))) p :=
    (ContinuousLinearMap.fst ℝ FillingAmbient ℝ).hasFDerivAt.prodMk
      (ht.comp p (ContinuousLinearMap.snd ℝ FillingAmbient ℝ).hasFDerivAt)
  have hl : Function.Surjective l := by
    intro y
    have h₁ : 1 / Real.cos s ^ 2 ≠ 0 := by positivity
    refine ⟨y / (1 / Real.cos s ^ 2), ?_⟩
    change (y / (1 / Real.cos s ^ 2)) * (1 / Real.cos s ^ 2) = y
    exact div_mul_cancel₀ _ h₁
  have hL : Function.Surjective ((ContinuousLinearMap.fst ℝ FillingAmbient ℝ).prod
      (l.comp (ContinuousLinearMap.snd ℝ FillingAmbient ℝ))) := by
    intro y
    obtain ⟨t,ht⟩ := hl y.2
    exact ⟨(y.1,t), Prod.ext rfl ht⟩
  have hJ := (hTd (ρ p)).hasFDerivAt.comp p hρ
  have hJsur : Function.Surjective (fderiv ℝ J p) := by
    rw [hJ.fderiv]
    exact (D.tangent (x,Real.tan s) hx hT).comp hL
  let H := fun v : FillingAmbient × ℝ => ((J v).1, Real.cos v.2 • (J v).2)
  have hm : HasFDerivAt H
      (((ContinuousLinearMap.fst ℝ CenteredCube CenteredCube).prod
        (Real.cos s • ContinuousLinearMap.snd ℝ CenteredCube CenteredCube)).comp (fderiv ℝ J p)) p := by
    have hD : HasFDerivAt J (fderiv ℝ J p) p := by rw [hJ.fderiv]; exact hJ
    have hcos : DifferentiableAt ℝ (fun v : FillingAmbient × ℝ => Real.cos v.2) p :=
      Real.differentiable_cos.differentiableAt.comp p
        (ContinuousLinearMap.snd ℝ FillingAmbient ℝ).differentiableAt
    have heq := hcos.hasFDerivAt.smul hD.snd
    have heq' : HasFDerivAt (fun v : FillingAmbient × ℝ => Real.cos v.2 • (J v).2)
        (Real.cos s • ((ContinuousLinearMap.snd ℝ CenteredCube CenteredCube).comp
          (fderiv ℝ J p))) p := by
      simp only [show J p = 0 from hT, Prod.snd_zero, ContinuousLinearMap.smulRight_zero, add_zero] at heq
      exact heq
    have hL' : ((ContinuousLinearMap.fst ℝ CenteredCube CenteredCube).prod
        (Real.cos s • ContinuousLinearMap.snd ℝ CenteredCube CenteredCube)).comp (fderiv ℝ J p) =
        (((ContinuousLinearMap.fst ℝ CenteredCube CenteredCube).comp (fderiv ℝ J p)).prod
          (Real.cos s • ((ContinuousLinearMap.snd ℝ CenteredCube CenteredCube).comp (fderiv ℝ J p)))) := by
      ext v <;> rfl
    rw [hL']
    exact hD.fst.prodMk heq' 
  have hf : H =ᶠ[𝓝 p] fun v => D.secantEquation ((v.1,0),v.2) := by
    filter_upwards [(Real.continuous_cos.comp continuous_snd).continuousAt.eventually_ne hc.ne']
      with v hv
    exact (D.secant_radius_eq v.1 v.2 hv).symm
  rw [(hm.congr_of_eventuallyEq hf.symm).fderiv]
  change Function.Surjective
    (((ContinuousLinearMap.fst ℝ CenteredCube CenteredCube).prod
      (Real.cos s • ContinuousLinearMap.snd ℝ CenteredCube CenteredCube)) ∘ fderiv ℝ J p)
  apply Function.Surjective.comp _ hJsur
  intro y
  refine ⟨(y.1,(Real.cos s)⁻¹ • y.2), Prod.ext rfl ?_⟩
  change Real.cos s • ((Real.cos s)⁻¹ • y.2) = y.2
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private theorem FramedDirections.secant_no_corner {M : FramedLevel} (D : FramedDirections M)
    (x : FillingAmbient) (s : ℝ) (hz : ((x,0),s) ∈ D.secantDomain)
    (hs : s = -(Real.pi/2) ∨ s = Real.pi/2) :
    D.secantEquation ((x,0),s) ≠ 0 := by
  intro h
  rw [D.secant_equation_zeroRadius] at h
  have hF : M.F x = 0 := congrArg Prod.fst h
  have hD : fderiv ℝ M.F x (D.secantDirection s) = 0 := congrArg Prod.snd h
  have hx : x ∈ M.extDomain := by
    have h := hz.1
    simpa [FramedDirections.secantEnds] using h
  apply D.nonvanishing x ⟨hx,hF⟩
  rcases hs with rfl | rfl <;>
    simpa [FramedDirections.secantDirection, Real.sin_neg, Real.cos_neg, neg_one_smul] using hD

namespace RegularCurve

theorem fderiv_affine_slice {E P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {x : E} {p : P} (i : P →L[ℝ] E) (b : E)
    (hx : i p + b = x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun w => G (i w + b)) p = (fderiv ℝ G x).comp i := by
  have h := (i.hasFDerivAt (x := p)).add_const b
  have h₁ : HasFDerivAt G (fderiv ℝ G x) (i p + b) := by simpa only [hx] using hG.hasFDerivAt
  exact (h₁.comp p h).fderiv

end RegularCurve

private theorem secantFaces_surjective {M : FramedLevel} (D : FramedDirections M) (i : Fin 4) :
    Function.Surjective (secantFaces D i) := by
  intro y
  fin_cases i
  · exact ⟨(((y,0),0),0), by change D.height (y,0) = y; simp [FramedDirections.height, frameHeight_apply]⟩
  · exact ⟨((0,y),0), rfl⟩
  · exact ⟨((0,0),y), rfl⟩
  · exact ⟨((0,0),-y), by change - -y = y; simp⟩

private theorem FramedDirections.secant_face_regular {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) (hz : z ∈ D.secantDomain ∩ RegularCurve.halfspaces (secantFaces D) secantOffsets)
    (he : D.secantEquation z = 0) (i : Fin 4) (hi : secantFaces D i z + secantOffsets i = 0) :
    (∀ j, j ≠ i → 0 < secantFaces D j z + secantOffsets j) ∧
      Function.Surjective ((secantFaces D i).prod (fderiv ℝ D.secantEquation z)) := by
  obtain ⟨⟨x,r⟩,s⟩ := z
  have hG := D.secantEquation_smooth.differentiable (by norm_num) ((x,r),s)
  obtain ⟨hh,hr,hs⟩ := (mem_secant_halfspaces D ((x,r),s)).mp hz.2
  have hh' := D.secant_roots_above _ hz.1 hr hh he
  have hboundary (hs' : s = -(Real.pi/2) ∨ s = Real.pi/2) : 0 < r := by
    by_contra! h
    have e := le_antisymm h hr
    subst r
    exact D.secant_no_corner x s hz.1 hs' he
  let j₁ : FillingAmbient × ℝ →L[ℝ] SecantAmbient :=
    (((ContinuousLinearMap.fst ℝ FillingAmbient ℝ).prod 0).prod
      (ContinuousLinearMap.snd ℝ FillingAmbient ℝ))
  let j₂ : FillingAmbient × ℝ →L[ℝ] SecantAmbient := ContinuousLinearMap.inl ℝ _ _
  fin_cases i
  · change D.height x + 0 = 0 at hi
    linarith
  · change r + 0 = 0 at hi
    have hzr : r = 0 := by linarith
    subst r
    have hinner : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      have h₁ : s ≠ -(Real.pi/2) := fun h => (lt_irrefl 0) (hboundary (Or.inl h))
      have h₂ : s ≠ Real.pi/2 := fun h => (lt_irrefl 0) (hboundary (Or.inr h))
      exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h₁), lt_of_le_of_ne hs.2 h₂⟩
    have hx : x ∈ M.extLevel := by
      have hc := (D.secant_roots_cut _ hz.1 hr hh he).1
      simpa [FramedDirections.cut, FramedDirections.secantEnds] using hc.1
    refine ⟨?_, RegularCurve.surjective_with_face _ j₁ _ (secantFaces_surjective D _) (fun _ => rfl) ?_⟩
    · intro j hj
      fin_cases j
      · change 0 < D.height x + 0; linarith
      · exact (hj rfl).elim
      · change 0 < s + Real.pi/2; linarith [hinner.1]
      · change 0 < -s + Real.pi/2; linarith [hinner.2]
    · have heq := RegularCurve.fderiv_affine_slice j₁ (0 : SecantAmbient)
        (p := (x,s)) (by simp [j₁]) hG
      have hf : (fun w : FillingAmbient × ℝ => D.secantEquation (j₁ w + 0)) =
          fun w => D.secantEquation ((w.1,0),w.2) := by
        funext w
        rw [add_zero]
        rfl
      rw [← heq, hf]
      exact D.secant_radius_regular x s hx hinner he
  · have hs' : s = -(Real.pi/2) := by
      change s + Real.pi/2 = 0 at hi
      linarith
    have hr' := hboundary (Or.inl hs')
    refine ⟨?_, RegularCurve.surjective_with_face _ j₂ _ (secantFaces_surjective D _) (fun _ => rfl) ?_⟩
    · intro j hj
      fin_cases j
      · change 0 < D.height x + 0; linarith
      · change 0 < r + 0; linarith
      · exact (hj rfl).elim
      · change 0 < -s + Real.pi/2; linarith [Real.pi_pos]
    · have heq := RegularCurve.fderiv_affine_slice j₂ ((0,s) : SecantAmbient)
        (p := (x,r)) (by simp [j₂]) hG
      have hf : (fun w : FillingAmbient × ℝ => D.secantEquation (j₂ w + (0,s))) =
          fun w => D.secantEquation (w,s) := by funext w; simp [j₂]
      rw [← heq, hf]
      exact D.secant_angle_regular (x,r) s hr' (Or.inl hs') hz.1 he
  · have hs' : s = Real.pi/2 := by
      change -s + Real.pi/2 = 0 at hi
      linarith
    have hr' := hboundary (Or.inr hs')
    refine ⟨?_, RegularCurve.surjective_with_face _ j₂ _ (secantFaces_surjective D _) (fun _ => neg_zero) ?_⟩
    · intro j hj
      fin_cases j
      · change 0 < D.height x + 0; linarith
      · change 0 < r + 0; linarith
      · change 0 < s + Real.pi/2; linarith [Real.pi_pos]
      · exact (hj rfl).elim
    · have heq := RegularCurve.fderiv_affine_slice j₂ ((0,s) : SecantAmbient)
        (p := (x,r)) (by simp [j₂]) hG
      have hf : (fun w : FillingAmbient × ℝ => D.secantEquation (j₂ w + (0,s))) =
          fun w => D.secantEquation (w,s) := by funext w; simp [j₂]
      rw [← heq, hf]
      exact D.secant_angle_regular (x,r) s hr' (Or.inr hs') hz.1 he

private theorem FramedDirections.secant_boundary_even {M : FramedLevel} (D : FramedDirections M) :
    ∃ hB : {z ∈ D.secantDomain ∩ RegularCurve.halfspaces (secantFaces D) secantOffsets |
      D.secantEquation z = 0 ∧ ∃ i, secantFaces D i z + secantOffsets i = 0}.Finite,
      Even hB.toFinset.card := by
  apply RegularCurve.even_boundary_halfspaces _ _ (secantFaces_surjective D)
    D.secantEquation_smooth _ _ D.secantDomain_open D.secant_roots_compact D.secant_face_regular
  · simp [SecantAmbient, Module.finrank_prod, filling_finrank, centered_finrank]
  · simp [Module.finrank_prod, centered_finrank]

private def FramedDirections.secantBoundary {M : FramedLevel} (D : FramedDirections M) :
    Set SecantAmbient :=
  {z ∈ D.secantDomain ∩ RegularCurve.halfspaces (secantFaces D) secantOffsets |
    D.secantEquation z = 0 ∧ ∃ i, secantFaces D i z + secantOffsets i = 0}

private def FramedDirections.tangentRoots {M : FramedLevel} (D : FramedDirections M) :
    Set (FillingAmbient × ℝ) :=
  {z | z.1 ∈ D.cut ∧ framedTangentMap M D.a D.b z = 0}

private def FramedDirections.angleRoots {M : FramedLevel} (D : FramedDirections M) :
    Set (FillingAmbient × ℝ) :=
  {z | 0 < z.2 ∧ z.1 + z.2 • D.a ∈ D.cut ∧ z.1 - z.2 • D.a ∈ D.cut}

private theorem FramedDirections.secantBoundary_partition {M : FramedLevel} (D : FramedDirections M)
    (z : SecantAmbient) :
    z ∈ D.secantBoundary ↔
      (z.1.2 = 0 ∧ z.2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) ∧ (z.1.1,Real.tan z.2) ∈ D.tangentRoots) ∨
      ((z.2 = -(Real.pi/2) ∨ z.2 = Real.pi/2) ∧ z.1 ∈ D.angleRoots) := by
  obtain ⟨⟨x,r⟩,s⟩ := z
  have hspos : -(Real.pi/2) < Real.pi/2 := by linarith [Real.pi_pos]
  have hneg : D.secantDirection (-(Real.pi/2)) = -D.a := by
    simp [FramedDirections.secantDirection, Real.sin_neg, Real.cos_neg, neg_one_smul]
  have hpos : D.secantDirection (Real.pi/2) = D.a := by simp [FramedDirections.secantDirection]
  constructor
  · rintro ⟨⟨hz,hd⟩,he,i,hi⟩
    obtain ⟨hh,hr,hs⟩ := (mem_secant_halfspaces D ((x,r),s)).mp hd
    have hh' := D.secant_roots_above _ hz hr hh he
    obtain ⟨hp,hm⟩ := D.secant_roots_cut _ hz hr hh he
    have hangle (hs' : s = -(Real.pi/2) ∨ s = Real.pi/2) :
        (x,r) ∈ D.angleRoots := by
      have hr' : 0 < r := by
        by_contra! h
        have e := le_antisymm h hr
        subst r
        exact D.secant_no_corner x s hz hs' he
      refine ⟨hr',?_⟩
      rcases hs' with rfl | rfl
      · exact ⟨by simpa [FramedDirections.secantEnds, hneg] using hm,
          by simpa [FramedDirections.secantEnds, hneg, sub_eq_add_neg] using hp⟩
      · exact ⟨by simpa [FramedDirections.secantEnds, hpos] using hp,
          by simpa [FramedDirections.secantEnds, hpos] using hm⟩
    fin_cases i
    · change D.height x + 0 = 0 at hi
      linarith
    · change r + 0 = 0 at hi
      have h₀ : r = 0 := by linarith
      subst r
      have h₁ : s ≠ -(Real.pi/2) := fun h => (lt_irrefl 0) (hangle (Or.inl h)).1
      have h₂ : s ≠ Real.pi/2 := fun h => (lt_irrefl 0) (hangle (Or.inr h)).1
      have hs' : s ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
        ⟨lt_of_le_of_ne hs.1 (Ne.symm h₁), lt_of_le_of_ne hs.2 h₂⟩
      have hc := (Real.cos_pos_of_mem_Ioo hs').ne'
      rw [D.secant_radius_eq x s hc] at he
      have hF : (framedTangentMap M D.a D.b (x,Real.tan s)).1 = 0 := congrArg Prod.fst he
      have hD : Real.cos s • (framedTangentMap M D.a D.b (x,Real.tan s)).2 = 0 := congrArg Prod.snd he
      exact Or.inl ⟨rfl,hs',by simpa [FramedDirections.secantEnds] using hp,
        Prod.ext hF ((smul_eq_zero.mp hD).resolve_left hc)⟩
    · change s + Real.pi/2 = 0 at hi
      have e : s = -(Real.pi/2) := by linarith
      exact Or.inr ⟨Or.inl e,hangle (Or.inl e)⟩
    · change -s + Real.pi/2 = 0 at hi
      have e : s = Real.pi/2 := by linarith
      exact Or.inr ⟨Or.inr e,hangle (Or.inr e)⟩
  · rintro (⟨hr,hs',hx,hT⟩ | ⟨hs,hr,hp,hm⟩)
    · change r = 0 at hr
      subst r
      have hz : ((x,0),s) ∈ D.secantDomain := by
        change _ ∈ M.extDomain ×ˢ M.extDomain
        simpa [FramedDirections.secantEnds] using
          (show (x,x) ∈ M.extDomain ×ˢ M.extDomain from ⟨hx.1.1,hx.1.1⟩)
      have hd := (mem_secant_halfspaces D ((x,0),s)).mpr ⟨hx.2,le_rfl,hs'.1.le,hs'.2.le⟩
      refine ⟨⟨hz,hd⟩,?_,1,by change (0 : ℝ) + 0 = 0; simp⟩
      rw [D.secant_radius_eq x s (Real.cos_pos_of_mem_Ioo hs').ne', hT]
      simp
    · have hh : 0 ≤ D.height x := by
        have h := hp.2
        change 0 ≤ D.height (x + r • D.a) at h
        simpa [D.height_a] using h
      have h' : (D.secantEnds ((x,r),s)).1 ∈ D.cut ∧ (D.secantEnds ((x,r),s)).2 ∈ D.cut := by
        rcases hs with rfl | rfl
        · exact ⟨by simpa [FramedDirections.secantEnds, hneg, sub_eq_add_neg] using hm,
            by simpa [FramedDirections.secantEnds, hneg] using hp⟩
        · exact ⟨by simpa [FramedDirections.secantEnds,hpos] using hp,
            by simpa [FramedDirections.secantEnds,hpos] using hm⟩
      have hd := (mem_secant_halfspaces D ((x,r),s)).mpr ⟨hh,hr.le,by
        rcases hs with rfl | rfl
        · exact ⟨le_rfl,hspos.le⟩
        · exact ⟨hspos.le,le_rfl⟩⟩
      refine ⟨⟨⟨h'.1.1.1,h'.2.1.1⟩,hd⟩,(D.secant_equations_nonzero _ hr.ne').mpr ⟨h'.1.1.2,h'.2.1.2⟩,?_⟩
      rcases hs with rfl | rfl
      · refine ⟨2,?_⟩
        change -(Real.pi/2) + Real.pi/2 = 0
        ring

      · refine ⟨3,?_⟩
        change -(Real.pi/2) + Real.pi/2 = 0
        ring

/- The two angular endpoints give identical sets of chords. Removing both
from the boundary count leaves the radius-zero tangencies. -/
private theorem FramedDirections.tangent_count_even {M : FramedLevel} (D : FramedDirections M) :
    ∃ hT : D.tangentRoots.Finite, Even hT.toFinset.card := by
  classical
  obtain ⟨hB, hEven⟩ := D.secant_boundary_even
  change ∃ hT : D.tangentRoots.Finite, Even hT.toFinset.card
  have hB' : D.secantBoundary.Finite := hB
  let f : D.tangentRoots ⊕ (D.angleRoots ⊕ D.angleRoots) → D.secantBoundary := fun v =>
    match v with
    | .inl z => ⟨((z.1.1,0),Real.arctan z.1.2),
        (D.secantBoundary_partition _).mpr (Or.inl ⟨rfl,
          ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩,
          by simpa only [Real.tan_arctan] using z.2⟩)⟩
    | .inr (.inl z) => ⟨(z.1,-(Real.pi/2)), (D.secantBoundary_partition _).mpr
        (Or.inr ⟨Or.inl rfl,z.2⟩)⟩
    | .inr (.inr z) => ⟨(z.1,Real.pi/2), (D.secantBoundary_partition _).mpr
        (Or.inr ⟨Or.inr rfl,z.2⟩)⟩
  let g : D.secantBoundary → D.tangentRoots ⊕ (D.angleRoots ⊕ D.angleRoots) := fun z =>
    if hr : z.1.1.2 = 0 then
      .inl ⟨(z.1.1.1,Real.tan z.1.2), by
        rcases (D.secantBoundary_partition _).mp z.2 with h | h
        · exact h.2.2
        · exact (h.2.1.ne' hr).elim⟩
    else if hs : z.1.2 = -(Real.pi/2) then
      .inr (.inl ⟨z.1.1, by
        rcases (D.secantBoundary_partition _).mp z.2 with h | h
        · exact (hr h.1).elim
        · exact h.2⟩)
    else
      .inr (.inr ⟨z.1.1, by
        rcases (D.secantBoundary_partition _).mp z.2 with h | h
        · exact (hr h.1).elim
        · exact h.2⟩)
  have hgf : Function.LeftInverse g f := by
    have hpi : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
    rintro (z | z | z)
    · simp [f, g, Real.tan_arctan, Subtype.ext_iff]
    · have hz : z.1.2 ≠ 0 := z.2.1.ne'
      simp [f, g, hz, Subtype.ext_iff]
    · have hz : z.1.2 ≠ 0 := z.2.1.ne'
      simp [f, g, hz, hpi, Subtype.ext_iff]
  have hfg : Function.RightInverse g f := by
    intro z
    rcases (D.secantBoundary_partition _).mp z.2 with ⟨hr,hs,hT⟩ | ⟨hs,hA⟩
    · have ha := Real.arctan_tan hs.1 hs.2
      apply Subtype.ext
      simp [f,g,hr,ha,Prod.ext_iff]
    · have hr := hA.1.ne'
      rcases hs with hs | hs
      · have hr' : z.1.1.2 ≠ 0 := hr
        apply Subtype.ext
        simp [f,g,hr',hs,Prod.ext_iff]
      · have hpi : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
        have hr' : z.1.1.2 ≠ 0 := hr
        apply Subtype.ext
        simp [f,g,hr',hs,hpi,Prod.ext_iff]
  let e : D.tangentRoots ⊕ (D.angleRoots ⊕ D.angleRoots) ≃ D.secantBoundary :=
    ⟨f,g,hgf,hfg⟩
  letI : Finite D.secantBoundary := hB'.to_subtype
  letI : Finite D.tangentRoots := Finite.of_injective (f ∘ Sum.inl)
    (hgf.injective.comp Sum.inl_injective)
  letI : Finite D.angleRoots := Finite.of_injective (f ∘ Sum.inr ∘ Sum.inl)
    (hgf.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
  let hT : D.tangentRoots.Finite := Set.toFinite _
  letI : Fintype D.tangentRoots := hT.fintype
  letI : Fintype D.angleRoots := Fintype.ofFinite _
  letI : Fintype D.secantBoundary := hB'.fintype
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum] at hc
  have hbc : Fintype.card D.secantBoundary = hB.toFinset.card := by
    change Fintype.card D.secantBoundary = hB'.toFinset.card
    exact (Set.toFinset_card D.secantBoundary).symm
  have htc : Fintype.card D.tangentRoots = hT.toFinset.card :=
    (Set.toFinset_card D.tangentRoots).symm
  rw [hbc,htc] at hc
  exact ⟨hT, by obtain ⟨k,hk⟩ := hEven; exact ⟨k-Fintype.card D.angleRoots, by omega⟩⟩

private def framedTargetMap (M : FramedLevel) (a : FillingAmbient) (p : CenteredCube)
    (z : FillingAmbient × ℝ) : CenteredCube × CenteredCube :=
  (M.F z.1, p + z.2 • fderiv ℝ M.F z.1 a)

private theorem target_good_dense (M : FramedLevel) (a : FillingAmbient) :
    Dense {p : CenteredCube | ∀ z : FillingAmbient × ℝ, z.1 ∈ M.extLevel →
      framedTargetMap M a p z = 0 → Function.Surjective (fderiv ℝ (framedTargetMap M a p) z)} := by
  let S : Set ((FillingAmbient × ℝ) × CenteredCube) :=
    {z | z.1.1 ∈ M.extLevel ∧ framedTargetMap M a z.2 z.1 = 0}
  let F := M.F ∘ (Prod.fst : FillingAmbient × ℝ → FillingAmbient)
  let G := fun z : (FillingAmbient × ℝ) × CenteredCube =>
    z.2 + z.1.2 • fderiv ℝ M.F z.1.1 a
  have hF : ContDiff ℝ 1 F := (M.smooth_of_nat 1).comp contDiff_fst
  have hDF : ContDiff ℝ 1 (fderiv ℝ M.F) := (M.smooth_of_nat 2).fderiv_right (m := 1) (by norm_num)
  have hG : ContDiff ℝ 1 G := by unfold G; fun_prop
  have hnull := RegularProjection.addHaar_bad_product_affine
    (μH[Module.finrank ℝ CenteredCube]) (S := S) hF hG
    (fun z hz => ⟨hz.1.2, congrArg Prod.snd hz.2⟩) (by
      intro z hz
      have h := ((M.smooth_of_nat 1).differentiable (by norm_num) z.1.1).hasFDerivAt.comp z.1
        (ContinuousLinearMap.fst ℝ FillingAmbient ℝ).hasFDerivAt
      rw [show fderiv ℝ F z.1 = _ from h.fderiv]
      exact (M.extLevel_regular hz.1).comp (fun x => ⟨(x,0), rfl⟩)) (by
      intro z hz
      exact ⟨ContinuousLinearMap.id ℝ CenteredCube, Function.surjective_id, fun p => by simp [G]⟩)
    (by simp [Module.finrank_prod, filling_finrank, centered_finrank])
  apply (dense_of_hausdorff_null hnull).mono
  intro p hp z hz hzero
  by_contra hn
  exact hp ⟨z, ⟨hz,hzero⟩, hn⟩

/- Choose a generic target direction p transverse both to the plane of the
boundary ellipse and to every pair of boundary field values. -/
private def triVol (a b p : CenteredCube) : ℝ :=
  (a 1*b 2 - a 2*b 1)*p 0 + (a 2*b 0 - a 0*b 2)*p 1 + (a 0*b 1 - a 1*b 0)*p 2

private theorem tri_indep {a b p : CenteredCube} (h : triVol a b p ≠ 0) {u v w : ℝ}
    (he : u • a + v • b + w • p = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2
  refine ⟨(mul_eq_zero.mp (show u * triVol a b p = 0 from ?_)).resolve_right h,
    (mul_eq_zero.mp (show v * triVol a b p = 0 from ?_)).resolve_right h,
    (mul_eq_zero.mp (show w * triVol a b p = 0 from ?_)).resolve_right h⟩
  · unfold triVol
    linear_combination (b 1*p 2-b 2*p 1)*h0 + (b 2*p 0-b 0*p 2)*h1 + (b 0*p 1-b 1*p 0)*h2
  · unfold triVol
    linear_combination (p 1*a 2-p 2*a 1)*h0 + (p 2*a 0-p 0*a 2)*h1 + (p 0*a 1-p 1*a 0)*h2
  · unfold triVol
    linear_combination (a 1*b 2-a 2*b 1)*h0 + (a 2*b 0-a 0*b 2)*h1 + (a 0*b 1-a 1*b 0)*h2

private theorem tri_span {a b p : CenteredCube} (h : triVol a b p ≠ 0) (y : CenteredCube) :
    ∃ u v w : ℝ, u • a + v • b + w • p = y := by
  refine ⟨triVol b p y / triVol a b p, triVol p a y / triVol a b p,
    triVol a b y / triVol a b p, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> unfold triVol <;> simp <;> ring

private def axisU (a : FillingAmbient) : CenteredCube :=
  ![8 * a.2 0, 8 * a.2 2, 8 * a.2 3]

private def axisV (a : FillingAmbient) : CenteredCube :=
  ![8 * a.2 1, -8 * a.2 3, 8 * a.2 2]

private def fieldAt (M : FramedLevel) (a : FillingAmbient) (x : FillingAmbient) : CenteredCube :=
  fderiv ℝ M.F x a

private theorem field_smooth (M : FramedLevel) (a : FillingAmbient) :
    ContDiff ℝ 2 (fieldAt M a) := by
  have h : ContDiff ℝ 2 (fderiv ℝ M.F) := (M.smooth_of_nat 3).fderiv_right (m := 2) (by norm_num)
  exact h.clm_apply contDiff_const

private theorem field_collar (M : FramedLevel) (a : FillingAmbient) {w : FrameAmbient}
    (hw : frameValue w = 0) :
    fieldAt M a (0,w) = (2*w 0) • axisU a + (2*w 1) • axisV a := by
  rw [fieldAt, M.collarDerivative hw, frameDeriv_formula _ _ (frameValue_raw_zero hw)]
  funext i
  fin_cases i <;> simp [axisU, axisV] <;> ring

private def circleX (t : ℝ) : FillingAmbient := (0, frameCirclePoint t)

private theorem circle_zero (t : ℝ) : frameValue (frameCirclePoint t) = 0 := by
  simp [frameValue, frameCirclePoint_zero]

private theorem field_circle (M : FramedLevel) (a : FillingAmbient) (t : ℝ) :
    fieldAt M a (circleX t) = Real.cos t • axisU a + Real.sin t • axisV a := by
  rw [circleX, field_collar M a (circle_zero t)]
  simp [frameCirclePoint, show ∀ x : ℝ, 2 * (x/2) = x from fun x => by ring]

namespace FramedDirections

variable {M : FramedLevel} (D : FramedDirections M)

private theorem circle_height (t : ℝ) : D.height (circleX t) = 0 := by
  simp [height, circleX, frameHeight_apply, frameCirclePoint]

private theorem circle_cut (t : ℝ) : circleX t ∈ D.cut := by
  obtain ⟨hu,hf⟩ := (M.boundary _).mpr (circle_zero t)
  exact ⟨⟨⟨hu,by change (-1:ℝ)/2 < 0; norm_num⟩,hf⟩,(D.circle_height t).ge⟩

private def good (p : CenteredCube) : Prop :=
  triVol (axisU D.a) (axisV D.a) p ≠ 0 ∧
  (∀ x ∈ D.cut, D.height x = 0 → triVol (fieldAt M D.a x) (fieldAt M D.b x) p ≠ 0) ∧
  ∀ z : FillingAmbient × ℝ, z.1 ∈ M.extLevel → framedTargetMap M D.a p z = 0 →
    Function.Surjective (fderiv ℝ (framedTargetMap M D.a p) z)

private theorem exists_good : ∃ p, D.good p := by
  let e : CenteredCube := ![1,0,0]
  let K := D.cut ∩ {x | D.height x = 0}
  have hk : IsCompact K := D.cut_compact.inter_right (isClosed_eq D.height.continuous continuous_const)
  let N := {z : FillingAmbient × CenteredCube |
    triVol (fieldAt M D.a z.1) (fieldAt M D.b z.1) z.2 ≠ 0}
  have hn : IsOpen N := by
    have ha := (field_smooth M D.a).continuous
    have hb := (field_smooth M D.b).continuous
    apply isOpen_ne_fun _ continuous_const
    unfold triVol
    fun_prop
  have hs : K ×ˢ ({e} : Set CenteredCube) ⊆ N := by
    rintro ⟨⟨t,w⟩,p⟩ ⟨⟨hx,hh⟩,hp⟩
    obtain ⟨ht,hw⟩ := D.cut_boundary hx hh
    change t = 0 at ht
    change p = e at hp
    subst t p
    have hc := ((frameRaw_zero_iff w).mp (frameValue_raw_zero hw)).1
    change triVol (fieldAt M D.a (0,w)) (fieldAt M D.b (0,w)) e ≠ 0
    have he : triVol (fieldAt M D.a (0,w)) (fieldAt M D.b (0,w)) e =
        64 * planeDet D.a D.b := by
      rw [field_collar _ _ hw, field_collar _ _ hw]
      simp [triVol, axisU, axisV, e, planeDet]
      linear_combination 256 * (D.a.2 2 * D.b.2 3 - D.a.2 3 * D.b.2 2) * hc
    rw [he]
    exact mul_ne_zero (by norm_num) D.det_ne
  obtain ⟨U,V,_,hv,hku,hev,huv⟩ := generalized_tube_lemma hk isCompact_singleton hn hs
  have he : triVol (axisU D.a) (axisV D.a) e ≠ 0 := by
    simp [triVol,axisU,axisV,e]
    intro h
    have hz : D.a.2 2 ^ 2 + D.a.2 3 ^ 2 = 0 := by linarith
    have h2 : D.a.2 2 = 0 := by nlinarith [sq_nonneg (D.a.2 3)]
    have h3 : D.a.2 3 = 0 := by nlinarith [sq_nonneg (D.a.2 2)]
    exact D.det_ne (by simp [planeDet,h2,h3])
  have ho : IsOpen {p | triVol (axisU D.a) (axisV D.a) p ≠ 0} := by
    apply isOpen_ne_fun _ continuous_const
    unfold triVol
    fun_prop
  obtain ⟨p,⟨hp,h⟩,hr⟩ := dense_iff_inter_open.mp (target_good_dense M D.a) _
    (hv.inter ho) ⟨e,hev (mem_singleton _),he⟩
  exact ⟨p,h,fun x hx hh => huv (show (x,p) ∈ U ×ˢ V from ⟨hku ⟨hx,hh⟩,hp⟩),hr⟩

private abbrev FieldPath := FillingAmbient × ℝ → CenteredCube
private abbrev RootSpace := FillingAmbient × ℝ
private abbrev TargetPair := CenteredCube × CenteredCube

private def eqn (P : FieldPath) (z : SecantAmbient) : TargetPair :=
  (M.F z.1.1, P (z.1.1,z.2) + z.1.2 • fieldAt M D.a z.1.1)

private def slice (P : FieldPath) (s : ℝ) (v : RootSpace) : TargetPair :=
  D.eqn P (v,s)

private def side (P : FieldPath) (J : Set ℝ) (s : ℝ) : Set RootSpace :=
  {v | v.1 ∈ D.cut ∧ v.2 ∈ J ∧ D.slice P s v = 0}

private def bottom (P : FieldPath) (J : Set ℝ) : Set SecantAmbient :=
  {z | z.1 ∈ D.side P J z.2 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧ D.height z.1.1 = 0}

private def faces : Fin 3 → SecantAmbient →L[ℝ] ℝ :=
  ![D.height.comp ((ContinuousLinearMap.fst ℝ FillingAmbient ℝ).comp
        (ContinuousLinearMap.fst ℝ RootSpace ℝ)),
    ContinuousLinearMap.snd ℝ RootSpace ℝ, -(ContinuousLinearMap.snd ℝ RootSpace ℝ)]

private def shifts : Fin 3 → ℝ := ![0,0,1]

private theorem faces_onto (i : Fin 3) : Function.Surjective (D.faces i) := by
  intro y
  fin_cases i
  · exact ⟨(((y,0),0),0), by change D.height (y,0) = y; simp [height, frameHeight_apply]⟩
  · exact ⟨((0,0),y), rfl⟩
  · exact ⟨((0,0),-y), by change - -y = y; simp⟩

private theorem in_faces (z : SecantAmbient) :
    z ∈ RegularCurve.halfspaces D.faces shifts ↔
      0 ≤ D.height z.1.1 ∧ z.2 ∈ Icc (0:ℝ) 1 := by
  constructor
  · intro h
    have h0 : 0 ≤ D.height z.1.1 + 0 := h 0
    have h1 : 0 ≤ z.2 + 0 := h 1
    have h2 : 0 ≤ -z.2 + 1 := h 2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hh,hl,hu⟩ i
    fin_cases i
    · change 0 ≤ D.height z.1.1 + 0
      linarith
    · change 0 ≤ z.2 + 0
      linarith
    · change 0 ≤ -z.2 + 1
      linarith

private def region (M : FramedLevel) (J : Set ℝ) : Set SecantAmbient :=
  {z | z.1.1 ∈ M.extDomain ∧ z.1.2 ∈ J}

private theorem eqn_smooth {P : FieldPath} (h : ContDiff ℝ 2 P) : ContDiff ℝ 2 (D.eqn P) := by
  have hf : ContDiff ℝ 2 M.F := M.smooth_of_nat 2
  have ha := field_smooth M D.a
  exact (hf.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).add
      ((contDiff_snd.comp contDiff_fst).smul (ha.comp (contDiff_fst.comp contDiff_fst))))

private theorem in_region (P : FieldPath) (J : Set ℝ) (z : SecantAmbient) :
    (z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts ∧ D.eqn P z = 0) ↔
      z.1 ∈ D.side P J z.2 ∧ z.2 ∈ Icc (0:ℝ) 1 := by
  constructor
  · rintro ⟨⟨⟨hx,hj⟩,hd⟩,he⟩
    obtain ⟨hh,hs⟩ := (D.in_faces _).mp hd
    exact ⟨⟨⟨⟨hx,congrArg Prod.fst he⟩,hh⟩,hj,he⟩,hs⟩
  · rintro ⟨⟨hx,hj,he⟩,hs⟩
    exact ⟨⟨⟨hx.1.1,hj⟩,(D.in_faces _).mpr ⟨hx.2,hs⟩⟩,he⟩

private theorem roots_compact {P : FieldPath} (hp : ContDiff ℝ 2 P)
    {J K : Set ℝ} (hk : IsClosed K) (hjk : J ⊆ K)
    (hkj : ∀ z : SecantAmbient, z.1 ∈ D.side P K z.2 → z.2 ∈ Icc (0:ℝ) 1 → z.1.2 ∈ J) :
    IsCompact {z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts | D.eqn P z = 0} := by
  let S := {z : SecantAmbient | z.1.1 ∈ D.cut ∧ z.1.2 ∈ K ∧
    D.eqn P z = 0 ∧ z.2 ∈ Icc (0:ℝ) 1}
  have hs : {z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts | D.eqn P z = 0} = S := by
    ext z
    rw [mem_setOf_eq, D.in_region]
    exact ⟨fun ⟨⟨hx,hj,he⟩,ht⟩ => ⟨hx,hjk hj,he,ht⟩,
      fun ⟨hx,hk',he,ht⟩ => ⟨⟨hx,hkj z ⟨hx,hk',he⟩ ht,he⟩,ht⟩⟩
  rw [hs]
  have hclosed : IsClosed S :=
    (D.cut_compact.isClosed.preimage (continuous_fst.comp continuous_fst)).inter
      ((hk.preimage (continuous_snd.comp continuous_fst)).inter
        ((isClosed_eq (D.eqn_smooth hp).continuous continuous_const).inter
          (isClosed_Icc.preimage continuous_snd)))
  obtain ⟨x₀,hx₀,hmin⟩ := D.cut_compact.exists_isMinOn ⟨circleX 0,D.circle_cut 0⟩
    (field_smooth M D.a).continuous.norm.continuousOn
  let δ := ‖fieldAt M D.a x₀‖
  have hd : 0 < δ := norm_pos_iff.mpr (D.nonvanishing _ hx₀.1)
  obtain ⟨C,hC⟩ := (D.cut_compact.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  apply ((D.cut_compact.prod (isCompact_Icc (a := -(C/δ)) (b := C/δ))).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset hclosed
  rintro ⟨⟨x,r⟩,s⟩ ⟨hx,_,he,ht⟩
  refine ⟨⟨hx,abs_le.mp ?_⟩,ht⟩
  have he' : P (x,s) + r • fieldAt M D.a x = 0 := congrArg Prod.snd he
  have hr : r • fieldAt M D.a x = - P (x,s) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he')
  have hnr := congrArg norm hr
  rw [norm_smul, Real.norm_eq_abs, norm_neg] at hnr
  exact (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left (hmin hx) (abs_nonneg r)).trans
    (hnr.le.trans (hC (x,s) ⟨hx,ht⟩)))

private theorem edge_surjective (P : FieldPath) (hp : ContDiff ℝ 2 P)
    (s : ℝ) (v : RootSpace) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    (hr : Function.Surjective (fderiv ℝ (D.slice P s) v)) :
    Function.Surjective ((D.faces i).prod (fderiv ℝ (D.eqn P) (v,s))) := by
  let j := ContinuousLinearMap.inl ℝ RootSpace ℝ
  apply RegularCurve.surjective_with_face _ j _ (D.faces_onto i)
  · intro w
    rcases hi with rfl | rfl
    · rfl
    · change -(0:ℝ) = 0
      simp
  · have e (w : RootSpace) : j w + (0,s) = (w,s) := by
      change (w + 0, 0+s) = (w,s)
      simp
    rw [← RegularCurve.fderiv_affine_slice j (0,s) (e v)
      ((D.eqn_smooth hp).differentiable (by norm_num) _)]
    simp only [e]
    exact hr

private def endRegular (P : FieldPath) (J : Set ℝ) (s : ℝ) : Prop :=
  ∀ v ∈ D.side P J s, Function.Surjective (fderiv ℝ (D.slice P s) v)

private def floorRegular (P : FieldPath) (J : Set ℝ) : Prop :=
  ∀ z ∈ D.bottom P J, z.2 ∈ Ioo (0:ℝ) 1 ∧
    Function.Surjective ((D.faces 0).prod (fderiv ℝ (D.eqn P) z))

private theorem face_regular {P : FieldPath} (hp : ContDiff ℝ 2 P)
    {J : Set ℝ} (h0 : D.endRegular P J 0) (h1 : D.endRegular P J 1)
    (hb : D.floorRegular P J)
    (z : SecantAmbient) (hz : z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts)
    (he : D.eqn P z = 0) (i : Fin 3) (hi : D.faces i z + shifts i = 0) :
    (∀ j, j ≠ i → 0 < D.faces j z + shifts j) ∧
      Function.Surjective ((D.faces i).prod (fderiv ℝ (D.eqn P) z)) := by
  rcases z with ⟨v,s⟩
  obtain ⟨hv,hs⟩ := (D.in_region P J (v,s)).mp ⟨hz,he⟩
  change v ∈ D.side P J s at hv
  change s ∈ Icc (0:ℝ) 1 at hs
  have hheight : 0 ≤ D.height v.1 := hv.1.2
  have hstrict (hh : D.height v.1 = 0) : s ∈ Ioo (0:ℝ) 1 :=
    (hb (v,s) ⟨hv,hs,hh⟩).1
  fin_cases i
  · change D.height v.1 + 0 = 0 at hi
    have h := hb (v,s) ⟨hv,hs,by simpa using hi⟩
    have hu : s < 1 := h.1.2
    refine ⟨?_,h.2⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change 0 < s + 0
      exact add_pos_of_pos_of_nonneg h.1.1 le_rfl
    · change 0 < -s + 1
      linarith
  · change s + 0 = 0 at hi
    have h : s = 0 := by linarith
    subst s
    refine ⟨?_,D.edge_surjective P hp _ _ 1 (Or.inl rfl) (h0 v hv)⟩
    intro j hj
    fin_cases j
    · change 0 < D.height v.1 + 0
      rw [add_zero]
      exact lt_of_le_of_ne hheight (fun e => lt_irrefl _ (hstrict e.symm).1)
    · exact (hj rfl).elim
    · change (0:ℝ) < -0 + 1
      norm_num
  · change -s + 1 = 0 at hi
    have h : s = 1 := by linarith
    subst s
    refine ⟨?_,D.edge_surjective P hp _ _ 2 (Or.inr rfl) (h1 v hv)⟩
    intro j hj
    fin_cases j
    · change 0 < D.height v.1 + 0
      rw [add_zero]
      exact lt_of_le_of_ne hheight (fun e => lt_irrefl _ (hstrict e.symm).2)
    · change (0:ℝ) < 1 + 0
      norm_num
    · exact (hj rfl).elim

private def endpoint (s : ℝ) (v : RootSpace) : SecantAmbient := (v,s)

/- For a varying field P, count the zeros of F and P + r A. The boundary
consists of the two parameter endpoints and the zeros on the tilted cut. -/
private theorem compare_parity {P : FieldPath} (hp : ContDiff ℝ 2 P)
    {J K : Set ℝ} (hj : IsOpen J) (hk : IsClosed K) (hjk : J ⊆ K)
    (hkj : ∀ z : SecantAmbient, z.1 ∈ D.side P K z.2 → z.2 ∈ Icc (0:ℝ) 1 → z.1.2 ∈ J)
    (h0 : D.endRegular P J 0) (h1 : D.endRegular P J 1)
    (hb : D.floorRegular P J) :
    (D.side P J 0).Finite ∧ (D.side P J 1).Finite ∧
      Even ((D.side P J 0).ncard + (D.side P J 1).ncard + (D.bottom P J).ncard) := by
  have hopen : IsOpen (region M J) :=
    (M.extDomain_open.preimage (continuous_fst.comp continuous_fst)).inter
      (hj.preimage (continuous_snd.comp continuous_fst))
  obtain ⟨hfin,hev⟩ := RegularCurve.even_boundary_halfspaces D.faces shifts D.faces_onto
    (D.eqn_smooth hp) (by simp [SecantAmbient,TargetPair,Module.finrank_prod,filling_finrank,centered_finrank])
    (by simp [TargetPair,Module.finrank_prod,centered_finrank]) hopen
    (D.roots_compact hp hk hjk hkj) (D.face_regular hp h0 h1 hb)
  let A := endpoint 0 '' D.side P J 0
  let B := endpoint 1 '' D.side P J 1
  have hset : {z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts |
      D.eqn P z = 0 ∧ ∃ i, D.faces i z + shifts i = 0} = A ∪ B ∪ D.bottom P J := by
    ext z
    rcases z with ⟨v,s⟩
    constructor
    · rintro ⟨hd,he,i,hi⟩
      obtain ⟨hv,hs⟩ := (D.in_region P J (v,s)).mp ⟨hd,he⟩
      fin_cases i
      · change D.height v.1 + 0 = 0 at hi
        exact Or.inr ⟨hv,hs,by simpa using hi⟩
      · change s + 0 = 0 at hi
        have h : s = 0 := by linarith
        subst s
        exact Or.inl (Or.inl ⟨v,hv,rfl⟩)
      · change -s + 1 = 0 at hi
        have h : s = 1 := by linarith
        subst s
        exact Or.inl (Or.inr ⟨v,hv,rfl⟩)
    · have aux (z : SecantAmbient) (hz : z.1 ∈ D.side P J z.2) (hs : z.2 ∈ Icc (0:ℝ) 1)
          (i : Fin 3) (hi : D.faces i z + shifts i = 0) :
          z ∈ {z ∈ region M J ∩ RegularCurve.halfspaces D.faces shifts |
            D.eqn P z = 0 ∧ ∃ i, D.faces i z + shifts i = 0} := by
        obtain ⟨hd,he⟩ := (D.in_region P J z).mpr ⟨hz,hs⟩
        exact ⟨hd,he,i,hi⟩
      rintro ((⟨w,hw,he⟩ | ⟨w,hw,he⟩) | ⟨hv,hs,hh⟩)
      · rw [← he]
        exact aux _ hw ⟨le_rfl,zero_le_one⟩ 1 (by change (0:ℝ)+0=0; simp)
      · rw [← he]
        exact aux _ hw ⟨zero_le_one,le_rfl⟩ 2 (by change -(1:ℝ)+1=0; simp)
      · exact aux _ hv hs 0 (by change D.height v.1 + 0 = 0; simpa using hh)
  have hf : (A ∪ B ∪ D.bottom P J).Finite := hset ▸ hfin
  have hfA := (hf.subset subset_union_left)
  have ha : A.Finite := hfA.subset subset_union_left
  have hb' : B.Finite := hfA.subset subset_union_right
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨v,_,rfl⟩ ⟨w,_,he⟩
    exact one_ne_zero (congrArg Prod.snd he)
  have hd' : Disjoint (A ∪ B) (D.bottom P J) := by
    rw [disjoint_left]
    rintro _ (⟨v,_,rfl⟩ | ⟨w,_,rfl⟩) hx
    · exact lt_irrefl _ (hb _ hx).1.1
    · exact lt_irrefl _ (hb _ hx).1.2
  have hinj (s : ℝ) : Function.Injective (endpoint s) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨Finite.of_finite_image ha (hinj 0).injOn, Finite.of_finite_image hb' (hinj 1).injOn,?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin,hset,
    Set.ncard_union_eq hd' hfA (hf.subset subset_union_right),
    Set.ncard_union_eq hd ha hb'] at hev
  unfold A B at hev
  rwa [Set.ncard_image_of_injective _ (hinj 0),Set.ncard_image_of_injective _ (hinj 1)] at hev

private def targets (p : CenteredCube) (J : Set ℝ) : Set RootSpace :=
  {v | v.1 ∈ D.cut ∧ v.2 ∈ J ∧ framedTargetMap M D.a p v = 0}

/- Deform B to the constant p. The independent triple A, B, p prevents
any zero on the cut, preserving the parity of the tangencies. -/
private def startPath (p : CenteredCube) : FieldPath :=
  fun z => (1-z.2) • fieldAt M D.b z.1 + z.2 • p

private theorem start_smooth (p : CenteredCube) : ContDiff ℝ 2 (D.startPath p) := by
  have hb := field_smooth M D.b
  unfold startPath
  fun_prop

private theorem start_zero (p : CenteredCube) :
    D.slice (D.startPath p) 0 = framedTangentMap M D.a D.b := by
  funext v
  simp [slice,eqn,startPath,fieldAt,framedTangentMap,map_add,map_smul]

private theorem start_one (p : CenteredCube) :
    D.slice (D.startPath p) 1 = framedTargetMap M D.a p := by
  funext v
  simp [slice,eqn,startPath,fieldAt,framedTargetMap]

private theorem start_bottom {p : CenteredCube} (hp : D.good p) :
    D.bottom (D.startPath p) univ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨⟨x,r⟩,s⟩ ⟨⟨hx,_,he⟩,_,hh⟩
  have h : (1-s) • fieldAt M D.b x + s • p + r • fieldAt M D.a x = 0 := congrArg Prod.snd he
  have h' : r • fieldAt M D.a x + (1-s) • fieldAt M D.b x + s • p = 0 := by
    rw [add_assoc,add_comm]
    exact h
  obtain ⟨_,h1,h2⟩ := tri_indep (hp.2.1 x hx hh) h'
  linarith

private theorem targets_even {p : CenteredCube} (hp : D.good p) :
    (D.targets p univ).Finite ∧ Even (D.targets p univ).ncard := by
  have h0 : D.endRegular (D.startPath p) univ 0 := by
    unfold endRegular side
    rw [D.start_zero]
    exact fun v hv => D.tangent v hv.1.1 hv.2.2
  have h1 : D.endRegular (D.startPath p) univ 1 := by
    unfold endRegular side
    rw [D.start_one]
    exact fun v hv => hp.2.2 v hv.1.1 hv.2.2
  have hb : D.floorRegular (D.startPath p) univ := by
    unfold floorRegular
    rw [D.start_bottom hp]
    exact fun _ h => h.elim
  obtain ⟨_,ht,he⟩ := D.compare_parity (D.start_smooth p) isOpen_univ isClosed_univ
    (Subset.refl _) (fun _ _ _ => mem_univ _) h0 h1 hb
  have hs : D.side (D.startPath p) univ 0 = D.tangentRoots := by
    simp [side,tangentRoots,D.start_zero]
  have ht' : D.side (D.startPath p) univ 1 = D.targets p univ := by
    unfold side targets
    rw [D.start_one]
  rw [ht'] at ht
  rw [hs,ht',D.start_bottom hp,Set.ncard_empty,add_zero] at he
  obtain ⟨hT, hE⟩ := D.tangent_count_even
  rw [Set.ncard_eq_toFinset_card _ hT] at he
  obtain ⟨n,hn⟩ := he
  obtain ⟨m,hm⟩ := hE
  exact ⟨ht,n-m,by omega⟩

/- Deform p to its negative using only positive r. The boundary ellipse
meets the resulting ray once, at parameter one half and r equal to one. -/
private def rayPath (p : CenteredCube) : FieldPath :=
  fun z => (1 - 2*z.2) • p - (4*z.2*(1-z.2)) • axisU D.a

private theorem ray_smooth (p : CenteredCube) : ContDiff ℝ 2 (D.rayPath p) := by
  unfold rayPath
  fun_prop

private theorem ray_zero (p : CenteredCube) :
    D.slice (D.rayPath p) 0 = framedTargetMap M D.a p := by
  funext v
  simp [slice,eqn,rayPath,fieldAt,framedTargetMap]

private theorem ray_one (p : CenteredCube) :
    D.slice (D.rayPath p) 1 = framedTargetMap M D.a (-p) := by
  funext v
  norm_num [slice,eqn,rayPath,fieldAt,framedTargetMap]

private theorem ray_ne {p : CenteredCube} (hp : D.good p) (x : FillingAmbient) (s : ℝ) :
    D.rayPath p (x,s) ≠ 0 := by
  intro h
  have he : (-(4*s*(1-s))) • axisU D.a + (0:ℝ) • axisV D.a + (1-2*s) • p = 0 := by
    rw [zero_smul,add_zero,neg_smul,add_comm]
    exact (sub_eq_add_neg _ _).symm.trans h
  obtain ⟨hu,_,hs⟩ := tri_indep hp.1 he
  rw [show s = 1/2 by linarith] at hu
  norm_num at hu

private def crossing : SecantAmbient := ((circleX 0,1),1/2)

private theorem ray_bottom {p : CenteredCube} (hp : D.good p) :
    D.bottom (D.rayPath p) (Ioi 0) = {crossing} := by
  ext z
  constructor
  · rcases z with ⟨⟨⟨t,w⟩,r⟩,s⟩
    rintro ⟨⟨hx,hr,he⟩,_,hh⟩
    obtain ⟨ht,hw⟩ := D.cut_boundary hx hh
    change t = 0 at ht
    change 0 < r at hr
    subst t
    obtain ⟨hc,h2,h3⟩ := (frameRaw_zero_iff w).mp (frameValue_raw_zero hw)
    have h : (1-2*s) • p - (4*s*(1-s)) • axisU D.a + r • fieldAt M D.a (0,w) = 0 :=
      congrArg Prod.snd he
    rw [field_collar M D.a hw] at h
    have h' : (r*(2*w 0) - 4*s*(1-s)) • axisU D.a +
        (r*(2*w 1)) • axisV D.a + (1-2*s) • p = 0 := by
      rw [← h]
      module
    obtain ⟨hu,hv,hp'⟩ := tri_indep hp.1 h'
    have hs : s = 1/2 := by linarith
    subst s
    have h1 : w 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hr.ne')).resolve_left (by norm_num)
    rw [h1] at hc
    have hpos : 0 < w 0 := by
      by_contra! hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hneg]
    have h0 : w 0 = 1/2 := by nlinarith
    rw [h0] at hu
    have hr1 : r = 1 := by linarith
    have hw' : w = frameCirclePoint 0 := by
      funext i
      fin_cases i <;> simp [frameCirclePoint,h0,h1,h2,h3]
    subst w r
    rfl
  · rintro rfl
    have hx := D.circle_cut 0
    refine ⟨⟨hx,by change (0:ℝ)<1; norm_num,Prod.ext hx.1.2 ?_⟩,
      by change (1/2:ℝ) ∈ Icc 0 1; constructor <;> norm_num,D.circle_height 0⟩
    change D.rayPath p (circleX 0,1/2) + (1:ℝ) • fieldAt M D.a (circleX 0) = 0
    norm_num [rayPath,field_circle]

private def fullRay (p : CenteredCube) (z : SecantAmbient) : ℝ × TargetPair :=
  (D.faces 0 z, D.eqn (D.rayPath p) z)

private def linearRay (p : CenteredCube) : SecantAmbient →L[ℝ] (ℝ × TargetPair) :=
  (D.faces 0).prod (fderiv ℝ (D.eqn (D.rayPath p)) crossing)

private theorem ray_derivative (p : CenteredCube) :
    HasFDerivAt (D.fullRay p) (D.linearRay p) crossing := by
  exact (D.faces 0).hasFDerivAt.prodMk
    (((D.eqn_smooth (D.ray_smooth p)).differentiable (by norm_num) crossing).hasFDerivAt)

private theorem linearRay_left (p : CenteredCube) (v : SecantAmbient) :
    (D.linearRay p v).2.1 = fderiv ℝ M.F (circleX 0) v.1.1 := by
  let π₁ : SecantAmbient →L[ℝ] FillingAmbient :=
    (ContinuousLinearMap.fst ℝ FillingAmbient ℝ).comp (ContinuousLinearMap.fst ℝ RootSpace ℝ)
  let π₂ : (ℝ × TargetPair) →L[ℝ] CenteredCube :=
    (ContinuousLinearMap.fst ℝ CenteredCube CenteredCube).comp (ContinuousLinearMap.snd ℝ ℝ TargetPair)
  have h := π₂.hasFDerivAt.comp crossing (D.ray_derivative p)
  have h' : HasFDerivAt (π₂ ∘ D.fullRay p) ((fderiv ℝ M.F (circleX 0)).comp π₁) crossing :=
    (((M.smooth_of_nat 1).differentiable (by norm_num) (π₁ crossing)).hasFDerivAt.comp
      crossing π₁.hasFDerivAt)
  exact DFunLike.congr_fun (h.unique h') v

/- Varying the radius, circle angle and path parameter realizes arbitrary
linear combinations of the two ellipse axes and p in the derivative. -/
private def floorCurve (u v w t : ℝ) : SecantAmbient :=
  ((circleX (v*t),1+u*t), 1/2 - (w/2)*t)

private theorem floorCurve_diff (u v w : ℝ) :
    DifferentiableAt ℝ (floorCurve u v w) 0 := by
  have h : Differentiable ℝ frameCirclePoint := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · change Differentiable ℝ (fun x => Real.cos x / 2)
      fun_prop
    · change Differentiable ℝ (fun x => Real.sin x / 2)
      fun_prop
    · exact differentiable_const _
    · exact differentiable_const _
  unfold floorCurve circleX
  fun_prop

private theorem fullRay_formula (p : CenteredCube) (u v w t : ℝ) :
    D.fullRay p (floorCurve u v w t) =
      (0,0, ((1 - 2*(1/2 - (w/2)*t)) • p -
        (4*(1/2 - (w/2)*t)*(1-(1/2 - (w/2)*t))) • axisU D.a) +
        (1+u*t) • (Real.cos (v*t) • axisU D.a + Real.sin (v*t) • axisV D.a)) := by
  refine Prod.ext (D.circle_height _) (Prod.ext (D.circle_cut _).1.2 ?_)
  change D.rayPath p (circleX (v*t),1/2 - (w/2)*t) +
      (1+u*t) • fieldAt M D.a (circleX (v*t)) = _
  rw [field_circle]
  rfl

private theorem ray_variation (p : CenteredCube) (u v w : ℝ) :
    HasDerivAt (D.fullRay p ∘ floorCurve u v w)
      (0,0,u • axisU D.a + v • axisV D.a + w • p) 0 := by
  let s := fun t : ℝ => 1/2 - (w/2)*t
  have hs : HasDerivAt s (-(w/2)) 0 := by
    simpa only [mul_one,zero_sub] using!
      (hasDerivAt_const (0:ℝ) (1/2:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).const_mul (w/2))
  have hθ : HasDerivAt (fun t => v*t) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul v
  have hr : HasDerivAt (fun t => 1+u*t) u 0 := by
    simpa only [mul_one,zero_add] using! (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id' (0:ℝ)).const_mul u)
  have hpath := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (hs.const_mul 2)).smul_const p).sub
      (((hs.const_mul 4).mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hs)).smul_const (axisU D.a))
  have ha := (hθ.cos.smul_const (axisU D.a)).add (hθ.sin.smul_const (axisV D.a))
  have hsum := hpath.add (hr.smul ha)
  have h := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    ((hasDerivAt_const (0:ℝ) (0:CenteredCube)).prodMk hsum)
  rw [show D.fullRay p ∘ floorCurve u v w = _ from funext (D.fullRay_formula p u v w)]
  convert h using 1 <;> try rfl
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [s]
  module

private theorem ray_right {p : CenteredCube} (hp : D.good p) (y : CenteredCube) :
    ∃ v, D.linearRay p v = (0,0,y) := by
  obtain ⟨u,v,w,rfl⟩ := tri_span hp.1 y
  have h0 : floorCurve u v w 0 = crossing := by simp [floorCurve,crossing]
  have h : HasFDerivAt (D.fullRay p) (D.linearRay p) (floorCurve u v w 0) :=
    h0.symm ▸ D.ray_derivative p
  have hh := h.comp_hasDerivAt 0 (floorCurve_diff u v w).hasDerivAt
  exact ⟨_,hh.unique (D.ray_variation p u v w)⟩

private theorem ray_onto {p : CenteredCube} (hp : D.good p) :
    Function.Surjective (D.linearRay p) := by
  rintro ⟨t,y,z⟩
  obtain ⟨x,hx⟩ := M.extLevel_regular (D.circle_cut 0).1 y
  let v : FillingAmbient := x + (t - D.height x,0)
  have hv : D.height v = t := by
    unfold v
    rw [map_add]
    change D.height x + frameHeight _ _ (t - D.height x,0) = _
    simp [frameHeight_apply]
  have hf : fderiv ℝ M.F (circleX 0) v = y := by
    change fderiv ℝ M.F (circleX 0) (x + (t - D.height x,0)) = y
    rw [map_add,hx]
    change y + fderiv ℝ M.F (0,frameCirclePoint 0) (t - D.height x,0) = y
    rw [M.collarDerivative (circle_zero 0)]
    simp
  let a : SecantAmbient := ((v,0),0)
  obtain ⟨b,hb⟩ := D.ray_right hp (z - (D.linearRay p a).2.2)
  refine ⟨a+b,?_⟩
  rw [map_add,hb]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change D.height v + 0 = t
    rw [hv,add_zero]
  · change (D.linearRay p a).2.1 + 0 = y
    rw [add_zero,D.linearRay_left]
    exact hf
  · change (D.linearRay p a).2.2 + (z - (D.linearRay p a).2.2) = z
    abel

private def reflectLast (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : E × F →L[ℝ] E × F :=
  (ContinuousLinearMap.fst ℝ E F).prod (-(ContinuousLinearMap.snd ℝ E F))

private def negIn : RootSpace →L[ℝ] RootSpace := reflectLast FillingAmbient ℝ

private def negOut : TargetPair →L[ℝ] TargetPair := reflectLast CenteredCube CenteredCube

private theorem negIn_twice (x : RootSpace) : negIn (negIn x) = x := by
  change (x.1,- -x.2) = x
  simp

private theorem negOut_twice (x : TargetPair) : negOut (negOut x) = x := by
  change (x.1,- -x.2) = x
  simp

private theorem target_reflect (a : FillingAmbient) (p : CenteredCube) (v : RootSpace) :
    framedTargetMap M a (-p) v = negOut (framedTargetMap M a p (negIn v)) := by
  refine Prod.ext rfl ?_
  change -p + v.2 • fderiv ℝ M.F v.1 a = -(p + (-v.2) • fderiv ℝ M.F v.1 a)
  rw [neg_smul]
  abel

private theorem reflected_regular {p : CenteredCube} (hp : D.good p) (v : RootSpace)
    (hv : v.1 ∈ M.extLevel) (he : framedTargetMap M D.a (-p) v = 0) :
    Function.Surjective (fderiv ℝ (framedTargetMap M D.a (-p)) v) := by
  have hm : framedTargetMap M D.a p (negIn v) = 0 := by
    rw [target_reflect] at he
    rw [← negOut_twice (framedTargetMap M D.a p (negIn v)),he,map_zero]
  have hr := hp.2.2 (negIn v) hv hm
  have hd : Differentiable ℝ (framedTargetMap M D.a p) := by
    have h : ContDiff ℝ 2 (framedTargetMap M D.a p) :=
      ((M.smooth_of_nat 2).comp contDiff_fst).prodMk
        (contDiff_const.add (contDiff_snd.smul ((field_smooth M D.a).comp contDiff_fst)))
    exact h.differentiable (by norm_num)
  have ha := (hd (negIn v)).hasFDerivAt.comp v negIn.hasFDerivAt
  have hb := negOut.hasFDerivAt.comp v ha
  have hc : framedTargetMap M D.a (-p) = negOut ∘ (framedTargetMap M D.a p ∘ negIn) :=
    funext (target_reflect _ _)
  rw [hc,hb.fderiv]
  intro y
  obtain ⟨u,hu⟩ := hr (negOut y)
  refine ⟨negIn u,?_⟩
  simp only [ContinuousLinearMap.comp_apply,negIn_twice,hu,negOut_twice]

private theorem target_split {p : CenteredCube} (hp : D.good p)
    (hf : (D.targets p univ).Finite) :
    (D.targets p univ).ncard =
      (D.targets p (Ioi 0)).ncard + (D.targets (-p) (Ioi 0)).ncard := by
  have hp0 : p ≠ 0 := by
    intro he
    exact hp.1 (by simp [he,triVol])
  have hs : D.targets p univ = D.targets p (Ioi 0) ∪ D.targets p (Iio 0) := by
    ext v
    constructor
    · rintro ⟨hx,_,he⟩
      rcases lt_trichotomy 0 v.2 with h|h|h
      · exact Or.inl ⟨hx,h,he⟩
      · have hz : p + v.2 • fderiv ℝ M.F v.1 D.a = 0 := congrArg Prod.snd he
        exact (hp0 (by simpa [← h] using hz)).elim
      · exact Or.inr ⟨hx,h,he⟩
    · rintro (⟨hx,_,he⟩ | ⟨hx,_,he⟩) <;> exact ⟨hx,mem_univ _,he⟩
  have hd : Disjoint (D.targets p (Ioi 0)) (D.targets p (Iio 0)) := by
    rw [disjoint_left]
    intro v hv hw
    exact lt_asymm (show 0 < v.2 from hv.2.1) (show v.2 < 0 from hw.2.1)
  rw [hs] at hf ⊢
  rw [Set.ncard_union_eq hd (hf.subset subset_union_left) (hf.subset subset_union_right)]
  congr 1
  apply Set.ncard_congr (fun v _ => negIn v)
  · intro v hv
    refine ⟨hv.1,show 0 < -v.2 from neg_pos.mpr (show v.2 < 0 from hv.2.1),?_⟩
    rw [target_reflect,negIn_twice,hv.2.2,map_zero]
  · intro x y _ _ he
    exact (Function.LeftInverse.injective negIn_twice) he
  · intro v hv
    refine ⟨negIn v,⟨hv.1,show -v.2 < 0 from neg_neg_of_pos (show 0 < v.2 from hv.2.1),?_⟩,negIn_twice _⟩
    have he := hv.2.2
    rw [target_reflect] at he
    rw [← negOut_twice (framedTargetMap M D.a p (negIn v)),he,map_zero]

include D in
private theorem impossible : False := by
  obtain ⟨p,hp⟩ := D.exists_good
  obtain ⟨hf,he⟩ := D.targets_even hp
  have h0 : D.endRegular (D.rayPath p) (Ioi 0) 0 := by
    unfold endRegular side
    rw [D.ray_zero]
    exact fun v hv => hp.2.2 v hv.1.1 hv.2.2
  have h1 : D.endRegular (D.rayPath p) (Ioi 0) 1 := by
    unfold endRegular side
    rw [D.ray_one]
    exact fun v hv => D.reflected_regular hp v hv.1.1 hv.2.2
  have hb : D.floorRegular (D.rayPath p) (Ioi 0) := by
    unfold floorRegular
    rw [D.ray_bottom hp]
    rintro z hz
    rw [mem_singleton_iff.mp hz]
    exact ⟨by change (1/2:ℝ) ∈ Ioo 0 1; constructor <;> norm_num,D.ray_onto hp⟩
  have hkj (z : SecantAmbient) (hz : z.1 ∈ D.side (D.rayPath p) (Ici 0) z.2)
      (_ : z.2 ∈ Icc (0:ℝ) 1) : z.1.2 ∈ Ioi (0:ℝ) := by
    change 0 < z.1.2
    apply lt_of_le_of_ne (show 0 ≤ z.1.2 from hz.2.1)
    intro h
    have hv : D.rayPath p (z.1.1,z.2) + z.1.2 • fieldAt M D.a z.1.1 = 0 :=
      congrArg Prod.snd hz.2.2
    exact D.ray_ne hp _ _ (by simpa [← h] using hv)
  obtain ⟨_,_,ho⟩ := D.compare_parity (D.ray_smooth p) isOpen_Ioi isClosed_Ici
    Ioi_subset_Ici_self hkj h0 h1 hb
  have hs : D.side (D.rayPath p) (Ioi 0) 0 = D.targets p (Ioi 0) := by
    unfold side targets
    rw [D.ray_zero]
  have ht : D.side (D.rayPath p) (Ioi 0) 1 = D.targets (-p) (Ioi 0) := by
    unfold side targets
    rw [D.ray_one]
  rw [hs, ht, ← D.target_split hp hf, D.ray_bottom hp, Set.ncard_singleton] at ho
  obtain ⟨n,hn⟩ := he
  obtain ⟨m,hm⟩ := ho
  omega

end FramedDirections

private theorem cubeSpherePiFour : Nontrivial (HomotopyGroup.Pi 4 SphereThree sphereBase) := by
  refine ⟨⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) sphereBase) twistedCircleLoop,
    Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) sphereBase) GenLoop.const, ?_⟩⟩
  intro h
  obtain ⟨M⟩ := frameNull_regularFilling (Quotient.exact h)
  obtain ⟨D⟩ := framedDirections_exists M
  exact D.impossible

end
end

/- To detect infinite order, place disjoint positive copies of the degree
generator inside the cube and integrate a closed form over a contraction. -/
private def degreeBubble {p : CenteredCube} {r : ℝ}
    (hr : 0 < r) (hp : ‖p‖ + r ≤ 1) : CubeLoop :=
  ⟨⟨fun x => spherePinch hr hp (1, cubeToSphere x),
    (spherePinch hr hp).continuous.comp (continuous_const.prodMk cubeToSphere.continuous)⟩,
    fun x hx => by
      change spherePinch hr hp (1, cubeToSphere x) = _
      rw [cubeToSphere_boundary hx, spherePinch_boundary]⟩

private theorem degreeBubble_apply {p : CenteredCube} {r : ℝ}
    (hr : 0 < r) (hp : ‖p‖ + r ≤ 1) (x : I^Fin 3) :
    degreeBubble hr hp x = cubeChart (r⁻¹ • (centerCube x - p)) :=
  spherePinch_one hr hp x

private theorem degreeBubble_class {p : CenteredCube} {r : ℝ}
    (hr : 0 < r) (hp : ‖p‖ + r ≤ 1) : cubeLoopClass (degreeBubble hr hp) = sphereGeneratorClass := by
  symm
  apply Quotient.sound
  exact ⟨{
    toFun := fun q => spherePinch hr hp (q.1, cubeToSphere q.2)
    continuous_toFun := (spherePinch hr hp).continuous.comp
      (continuous_fst.prodMk (cubeToSphere.continuous.comp continuous_snd))
    map_zero_left := fun x => spherePinch_zero hr hp (cubeToSphere x)
    map_one_left := fun _ => rfl
    prop' := fun t x hx => by
      change spherePinch hr hp (t, cubeToSphere x) = cubeToSphere x
      rw [cubeToSphere_boundary hx, spherePinch_boundary] }⟩

private def degreeRadius (n : ℕ) : ℝ := (4 * ((n : ℝ) + 1))⁻¹

private theorem degreeRadius_pos (n : ℕ) : 0 < degreeRadius n := by
  unfold degreeRadius
  positivity

private theorem degreeRadius_le (n : ℕ) : degreeRadius n ≤ 1/4 := by
  unfold degreeRadius
  rw [inv_eq_one_div]
  apply (div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by norm_num)).2
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

private def degreeCenter {n : ℕ} (j : Fin n) : CenteredCube :=
  fun _ => (j.val : ℝ) / ((n : ℝ) + 1) - 1/2

private theorem degreeCenter_le {n : ℕ} (j : Fin n) : ‖degreeCenter j‖ ≤ 1/2 := by
  suffices h : degreeCenter j ∈ closedBall (0 : CenteredCube) (1/2) by
    simpa only [mem_closedBall, dist_zero_right] using h
  rw [closedBall_pi _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  intro i _
  change dist ((j.val : ℝ) / ((n : ℝ) + 1) - 1/2) 0 ≤ _
  rw [Real.dist_eq, sub_zero, abs_le]
  have hj : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
  have hl : 0 ≤ (j.val : ℝ) / ((n : ℝ) + 1) := by positivity
  have hu : (j.val : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  constructor <;> linarith

private theorem degreeCenters_separate {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    4 * degreeRadius n ≤ ‖degreeCenter i - degreeCenter j‖ := by
  refine le_trans ?_ (norm_le_pi_norm _ (0 : Fin 3))
  change 4 * degreeRadius n ≤ ‖((i.val : ℝ) / ((n : ℝ) + 1) - 1/2) -
    ((j.val : ℝ) / ((n : ℝ) + 1) - 1/2)‖
  rw [Real.norm_eq_abs, sub_sub_sub_cancel_right, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  have hd : 0 < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hd]
  have he : 4 * degreeRadius n * ((n : ℝ) + 1) = 1 := by
    unfold degreeRadius
    field_simp
  rw [he]
  rcases lt_or_gt_of_ne h with hl | hl
  · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hl)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt hl)
    rw [abs_of_nonneg (by linarith)]
    linarith

private def indexedBubble {n : ℕ} (j : Fin n) : CubeLoop :=
  degreeBubble (degreeRadius_pos n)
    (by linarith [degreeCenter_le j, degreeRadius_le n] : ‖degreeCenter j‖ + degreeRadius n ≤ 1)

private theorem indexedBubble_apply {n : ℕ} (j : Fin n) (x : I^Fin 3) :
    indexedBubble j x = cubeChart ((degreeRadius n)⁻¹ • (centerCube x - degreeCenter j)) :=
  degreeBubble_apply _ _ _

private theorem indexedBubble_zero {n : ℕ} {j : Fin n} {x : I^Fin 3}
    (h : degreeRadius n ≤ ‖centerCube x - degreeCenter j‖) : indexedBubble j x = sphereBase := by
  rw [indexedBubble_apply]
  exact cubeChart_smul_of_le (degreeRadius_pos n) h

private def degreeLoop (n : ℕ) : CubeLoop :=
  cubeLoopFold ((List.finRange n).map indexedBubble)

private theorem degreeLoop_class (n : ℕ) : cubeLoopClass (degreeLoop n) = sphereGeneratorClass ^ n := by
  have h (l : List (Fin n)) : cubeLoopClass (cubeLoopFold (l.map indexedBubble)) =
      sphereGeneratorClass ^ l.length := by
    induction l with
    | nil => exact cubeLoopClass_const
    | cons j l ih =>
      change cubeLoopClass (cubeLoopMul (indexedBubble j) (cubeLoopFold (l.map indexedBubble))) =
        sphereGeneratorClass ^ (l.length + 1)
      rw [cubeLoopClass_mul, ih, pow_succ', indexedBubble, degreeBubble_class]
  simpa [degreeLoop] using h (List.finRange n)

private theorem indexedBubble_other {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x : I^Fin 3}
    (hx : ‖centerCube x - degreeCenter j‖ < degreeRadius n) :
    indexedBubble i x = sphereBase := by
  apply indexedBubble_zero
  have h := norm_sub_le (degreeCenter i - centerCube x) (degreeCenter j - centerCube x)
  rw [sub_sub_sub_cancel_right] at h
  rw [show ‖degreeCenter i - centerCube x‖ = ‖centerCube x - degreeCenter i‖ from norm_sub_rev _ _,
    show ‖degreeCenter j - centerCube x‖ = ‖centerCube x - degreeCenter j‖ from norm_sub_rev _ _] at h
  linarith [degreeCenters_separate hij, degreeRadius_pos n]

private theorem indexedBubble_injective (n : ℕ) : Function.Injective (@indexedBubble n) := by
  intro i j he
  by_contra hij
  let x := normalizeCube (degreeCenter j)
  have hx : centerCube x = degreeCenter j :=
    centerCube_normalizeCube ((degreeCenter_le j).trans (by norm_num))
  have hh : ‖centerCube x - degreeCenter j‖ < degreeRadius n := by
    rw [hx, sub_self, norm_zero]
    exact degreeRadius_pos n
  have h := indexedBubble_other hij hh
  rw [he, indexedBubble_apply, hx, sub_self, smul_zero] at h
  have hD := congrArg cubeDepth h
  rw [cubeDepth_chart (by simp), norm_zero, cubeDepth_base] at hD
  norm_num at hD

private theorem degreeLoop_inside {n : ℕ} {j : Fin n} {x : I^Fin 3}
    (hx : ‖centerCube x - degreeCenter j‖ < degreeRadius n) :
    degreeLoop n x = indexedBubble j x := by
  apply cubeLoopFold_eq
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    rcases eq_or_ne i j with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (indexedBubble_other h hx)
  · intro b hb c hc hb' hc'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    have hi : i = j := by by_contra h; exact hb' (indexedBubble_other h hx)
    have hk : k = j := by by_contra h; exact hc' (indexedBubble_other h hx)
    rw [hi, hk]
  · exact (List.nodup_finRange n).map (indexedBubble_injective n)
  · intro _
    exact ⟨indexedBubble j, List.mem_map.mpr ⟨j, by simp, rfl⟩, rfl⟩

private theorem degreeLoop_outside {n : ℕ} {x : I^Fin 3}
    (hx : ∀ j : Fin n, degreeRadius n ≤ ‖centerCube x - degreeCenter j‖) :
    degreeLoop n x = sphereBase := by
  apply cubeLoopFold_eq
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact Or.inl (indexedBubble_zero (hx i))
  · intro b hb c hc hb' hc'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact (hb' (indexedBubble_zero (hx i))).elim
  · exact (List.nodup_finRange n).map (indexedBubble_injective n)
  · simp

open Set Metric MeasureTheory Filter

noncomputable section

private abbrev Coord (n : ℕ) := Fin n → ℝ
private abbrev Form (n : ℕ) := Coord n [⋀^Fin 3]→L[ℝ] ℝ

private def basisVector (n : ℕ) (i : Fin n) : Coord n := Pi.single i 1

private def flux (ω : Coord 4 → Form 4) (i : Fin 4) (x : Coord 4) : ℝ :=
  (-1 : ℝ) ^ i.val * ω x (i.removeNth (basisVector 4))

private theorem fluxDifferentiable (ω : Coord 4 → Form 4) (x : Coord 4)
    (h : DifferentiableAt ℝ ω x) (i : Fin 4) :
    DifferentiableAt ℝ (flux ω i) x := by
  exact ((ContinuousAlternatingMap.apply ℝ _ _ (i.removeNth (basisVector 4))).differentiableAt.comp x h).const_mul _

private theorem fluxContinuousOn (ω : Coord 4 → Form 4) (S : Set (Coord 4))
    (h : ContinuousOn ω S) (i : Fin 4) : ContinuousOn (flux ω i) S := by
  exact ((ContinuousAlternatingMap.apply ℝ _ _ (i.removeNth (basisVector 4))).continuous.comp_continuousOn h).const_mul _

private theorem fluxDerivative (ω : Coord 4 → Form 4) (x : Coord 4)
    (h : DifferentiableAt ℝ ω x) :
    (∑ i : Fin 4, fderiv ℝ (flux ω i) x (basisVector 4 i)) =
      extDeriv ω x (basisVector 4) := by
  rw [extDeriv_apply h]
  apply Finset.sum_congr rfl
  intro i _
  have hd := (ContinuousAlternatingMap.apply ℝ _ _ (i.removeNth (basisVector 4))).differentiableAt.comp x h
  have hh := (hd.hasFDerivAt.const_mul ((-1 : ℝ) ^ i.val)).fderiv
  change fderiv ℝ (flux ω i) x (basisVector 4 i) = _
  rw [show fderiv ℝ (flux ω i) x =
    ((-1 : ℝ) ^ i.val) • fderiv ℝ (fun y => ω y (i.removeNth (basisVector 4))) x from hh]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private def faceIntegral (ω : Coord 4 → Form 4) (i : Fin 4) (t : ℝ) : ℝ :=
  ∫ x : Coord 3 in Icc (-1 : Coord 3) 1, flux ω i (i.insertNth t x)

private theorem closedForm_boxSlice (ω : Coord 4 → Form 4)
    (hc : ContinuousOn ω (Icc (-1 : Coord 4) 1))
    (hd : ∀ x ∈ Icc (-1 : Coord 4) 1, DifferentiableAt ℝ ω x)
    (hclosed : ∀ x ∈ Icc (-1 : Coord 4) 1, extDeriv ω x = 0)
    (hside : ∀ (i : Fin 4), i ≠ 0 → ∀ t ∈ ({-1,1} : Set ℝ), ∀ x ∈ Icc (-1 : Coord 3) 1,
      ω (i.insertNth t x) = 0) :
    faceIntegral ω 0 (-1) = faceIntegral ω 0 1 := by
  let Q := Icc (-1 : Coord 4) 1
  have hz (x : Coord 4) (hx : x ∈ Q) :
      (∑ i : Fin 4, fderiv ℝ (flux ω i) x (basisVector 4 i)) = 0 := by
    rw [fluxDerivative ω x (hd x hx), hclosed x hx]
    rfl
  have hle : (-1 : Coord 4) ≤ 1 := fun i => by norm_num
  have hEq : ∫ x : Coord 4 in Q, (∑ i : Fin 4, fderiv ℝ (flux ω i) x (basisVector 4 i)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero]
  have hInt : IntegrableOn (fun x => ∑ i : Fin 4, fderiv ℝ (flux ω i) x (basisVector 4 i)) Q := by
    have hzero : IntegrableOn (fun _ : Coord 4 => (0 : ℝ)) Q := integrableOn_zero
    exact Integrable.congr hzero (ae_restrict_of_forall_mem measurableSet_Icc
      (fun x hx => (hz x hx).symm))
  have hs := integral_divergence_of_hasFDerivAt_off_countable' (-1 : Coord 4) 1 hle (flux ω)
    (fun i x => fderiv ℝ (flux ω i) x) ∅ countable_empty (fluxContinuousOn ω _ hc)
    (fun x hx i => (fluxDifferentiable ω x (hd x ⟨fun j => (hx.1 j (mem_univ j)).1.le,
      fun j => (hx.1 j (mem_univ j)).2.le⟩) i).hasFDerivAt) hInt
  change (∫ x : Coord 4 in Q, ∑ i : Fin 4, fderiv ℝ (flux ω i) x (basisVector 4 i)) =
    ∑ i : Fin 4, (faceIntegral ω i 1 - faceIntegral ω i (-1)) at hs
  have hf (i : Fin 4) (hi : i ≠ 0) (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) :
      faceIntegral ω i t = 0 := by
    unfold faceIntegral
    rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => show flux ω i (i.insertNth t x) = 0 by
      simp [flux, hside i hi t ht x hx]), integral_zero]
  rw [hEq, Finset.sum_eq_single (0 : Fin 4)] at hs
  · exact sub_eq_zero.mp hs.symm |>.symm
  · intro i _ hi
    simp only [hf i hi 1 (mem_insert_of_mem _ (mem_singleton _)),
      hf i hi (-1) (mem_insert _ _), sub_zero]
  · simp

private def chartBump : ContDiffBump (0 : Coord 3) :=
  ⟨1/16, 1/8, by norm_num, by norm_num⟩

private def volumeForm : Form 3 :=
  Matrix.detRowAlternating.mkContinuous 6 (by
    intro m
    classical
    change ‖Matrix.det (Matrix.of fun i j : Fin 3 => m i j)‖ ≤ _
    rw [Matrix.det_apply']
    calc
      ‖∑ perm : Equiv.Perm (Fin 3), (Equiv.Perm.sign perm : ℝ) *
        ∏ i, m (perm i) i‖ ≤
          ∑ perm : Equiv.Perm (Fin 3), ‖(Equiv.Perm.sign perm : ℝ) * ∏ i, m (perm i) i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _perm : Equiv.Perm (Fin 3), ∏ i, ‖m i‖ := by
        apply Finset.sum_le_sum
        intro perm _
        rw [norm_mul, norm_prod]
        have hsign : ‖(Equiv.Perm.sign perm : ℝ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
        rw [hsign, one_mul, ← Equiv.prod_comp perm (fun i => ‖m i‖)]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _)
      _ = 6 * ∏ i, ‖m i‖ := by
        simp [Fintype.card_perm]
        norm_num)

private def chartForm (v : Coord 3) : Form 3 :=
  chartBump v • volumeForm

private theorem chartFormDifferentiable : Differentiable ℝ chartForm := by
  exact (chartBump.contDiff.differentiable (n := 1) (by norm_num)).smul (differentiable_const volumeForm)

private theorem chartFormClosed (v : Coord 3) : extDeriv chartForm v = 0 := by
  ext w
  exact (extDeriv chartForm v).toAlternatingMap.map_linearDependent w (fun h => by
    have hn := h.fintype_card_le_finrank
    simp at hn)

private def pulledChart {n : ℕ} (g : Coord n → Coord 3) (x : Coord n) : Form n :=
  (chartForm (g x)).compContinuousLinearMap (fderiv ℝ g x)

private theorem smoothnessTwo : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by
  simpa only [WithTop.coe_ofNat] using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

private theorem pulledChartDifferentiable {n : ℕ} {g : Coord n → Coord 3}
    (hg : ContDiff ℝ ↑(⊤ : ℕ∞) g) :
    Differentiable ℝ (pulledChart g) := by
  intro x
  apply DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
  · exact (chartFormDifferentiable (g x)).comp x (hg.differentiable (by simp) x)
  · exact (hg.fderiv_right (m := 1) (by convert smoothnessTwo using 1 <;> norm_num)).differentiable (by norm_num) x

private theorem pulledChartClosed {n : ℕ} {g : Coord n → Coord 3}
    (hg : ContDiff ℝ ↑(⊤ : ℕ∞) g) (x : Coord n) :
    extDeriv (pulledChart g) x = 0 := by
  unfold pulledChart
  rw [extDeriv_pullback (chartFormDifferentiable (g x)) hg.contDiffAt (by simpa using smoothnessTwo), chartFormClosed]
  ext v
  rfl

private theorem pulledChartZero {n : ℕ} {g : Coord n → Coord 3} {x : Coord n}
    (h : 1/8 ≤ ‖g x‖) : pulledChart g x = 0 := by
  have hz : chartBump (g x) = 0 :=
    chartBump.zero_of_le_dist (by simpa [chartBump, dist_zero_right] using h)
  unfold pulledChart chartForm
  rw [hz, zero_smul]
  ext v
  rfl

private def restrictedChart {n : ℕ} (d : Coord n → ℝ) (g : Coord n → Coord 3)
    (x : Coord n) : Form n :=
  if 1/2 ≤ d x then pulledChart g x else 0

private theorem restrictedChart_properties {n : ℕ}
    {d : Coord n → ℝ} {g : Coord n → Coord 3} (hd : Continuous d)
    (hg : ContDiff ℝ ↑(⊤ : ℕ∞) g) (hm : ∀ x, d x = 1/2 → 1/8 < ‖g x‖)
    (x : Coord n) :
    DifferentiableAt ℝ (restrictedChart d g) x ∧ extDeriv (restrictedChart d g) x = 0 := by
  by_cases hi : 1/2 < d x
  · have he : restrictedChart d g =ᶠ[𝓝 x] pulledChart g := by
      filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hi] with y hy
      exact if_pos (le_of_lt hy)
    exact ⟨he.differentiableAt_iff.mpr (pulledChartDifferentiable hg x),
      he.extDeriv_eq.trans (pulledChartClosed hg x)⟩
  · have he : restrictedChart d g =ᶠ[𝓝 x] (fun _ => 0) := by
      rcases (le_of_not_gt hi).lt_or_eq with hl | he
      · filter_upwards [(isOpen_lt hd continuous_const).mem_nhds hl] with y hy
        exact if_neg (not_le.mpr hy)
      · have hz : x ∈ {y | (1/8 : ℝ) < ‖g y‖} := hm x he
        filter_upwards [(isOpen_lt continuous_const hg.continuous.norm).mem_nhds hz] with y hy
        unfold restrictedChart
        split_ifs
        · exact pulledChartZero (le_of_lt hy)
        · rfl
    exact ⟨he.differentiableAt_iff.mpr (differentiableAt_const 0), by
      rw [he.extDeriv_eq]
      ext v
      rw [extDeriv_apply (differentiableAt_const 0)]
      simp [fderiv_const]⟩

private abbrev degreeFace (i : Fin 4) (t : ℝ) (y : Coord 3) : Coord 4 :=
  Fin.insertNth (α := fun _ => ℝ) i t y

private def degreeSpatial : Coord 4 →L[ℝ] CenteredCube :=
  ContinuousLinearMap.pi (fun i : Fin 3 => ContinuousLinearMap.proj (R := ℝ) i.succ)

private def degreeTime (x : Coord 4) : I :=
  ⟨max 0 (min 1 (x 0 + 1/2)), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

private theorem degreeTime_continuous : Continuous degreeTime :=
  (continuous_const.max (continuous_const.min ((continuous_apply 0).add continuous_const))).subtype_mk _

private theorem degreeTime_eq_zero {x : Coord 4} (hx : x 0 ≤ -1/2) : degreeTime x = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (x 0 + 1/2)) = 0
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

private theorem degreeTime_eq_one {x : Coord 4} (hx : x 0 = 1) : degreeTime x = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (x 0 + 1/2)) = 1
  rw [hx]
  norm_num

private theorem degreeSpatial_face (s : ℝ) (x : Coord 3) :
    degreeSpatial (degreeFace 0 s x) = x := by
  funext i
  change (degreeFace 0 s x) i.succ = _
  simp only [degreeFace, Fin.insertNth_zero', Fin.cons_succ]

private theorem degreeTime_face_coord (s : ℝ) (x : Coord 3) :
    (degreeFace 0 s x) 0 = s :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _

private def degreeAffine {n : ℕ} (j : Fin n) (x : Coord 4) : CenteredCube :=
  (degreeRadius n)⁻¹ • (degreeSpatial x - degreeCenter j)

private theorem degreeAffine_smooth {n : ℕ} (j : Fin n) : ContDiff ℝ ↑(⊤ : ℕ∞) (degreeAffine j) :=
  (degreeSpatial.contDiff.sub contDiff_const).const_smul _

private theorem degreeAffine_norm {n : ℕ} (j : Fin n) (x : Coord 4) :
    ‖degreeAffine j x‖ = (degreeRadius n)⁻¹ * ‖degreeSpatial x - degreeCenter j‖ := by
  unfold degreeAffine
  rw [norm_smul, Real.norm_of_nonneg (by positivity [degreeRadius_pos n])]

private theorem degreeAffine_fderiv {n : ℕ} (j : Fin n) (x : Coord 4) :
    fderiv ℝ (degreeAffine j) x = (degreeRadius n)⁻¹ • degreeSpatial :=
  by
  have h := ((degreeSpatial.hasFDerivAt (x := x)).sub_const (degreeCenter j)).const_smul ((degreeRadius n)⁻¹)
  exact h.fderiv

private theorem degreeVolume_eval (c : ℝ) :
    volumeForm (fun i => (c • degreeSpatial) ((0 : Fin 4).removeNth (basisVector 4) i)) = c ^ 3 := by
  change Matrix.det (Matrix.of (fun i j : Fin 3 =>
    ((c • degreeSpatial) ((0 : Fin 4).removeNth (basisVector 4) i)) j)) = _
  have hm : Matrix.of (fun i j : Fin 3 =>
    ((c • degreeSpatial) ((0 : Fin 4).removeNth (basisVector 4) i)) j) =
      c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [degreeSpatial, basisVector, Fin.removeNth, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hm, Matrix.det_smul, Matrix.det_one, mul_one]
  simp

private theorem degreeForm_eval {n : ℕ} {g : Coord 4 → Coord 3} {x : Coord 4}
    (j : Fin n) (h : g =ᶠ[𝓝 x] degreeAffine j) :
    flux (pulledChart g) 0 x = chartBump (g x) * ((degreeRadius n)⁻¹)^3 := by
  unfold flux pulledChart chartForm
  simp only [Fin.val_zero, pow_zero, one_mul, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [h.fderiv_eq, degreeAffine_fderiv]
  exact congrArg (chartBump (g x) * ·) (degreeVolume_eval _)

private theorem flux_zero_at {ω : Coord 4 → Form 4} {x : Coord 4} (h : ω x = 0) :
    flux ω 0 x = 0 := by
  unfold flux
  rw [h]
  simp

set_option maxHeartbeats 1200000 in
private theorem degreeNonzero {n : ℕ} (hn : 0 < n) :
    ¬ GenLoop.Homotopic (degreeLoop n) GenLoop.const := by
  rintro ⟨H⟩
  let F : Coord 4 → SphereThree := fun x => H (degreeTime x, normalizeCube (degreeSpatial x))
  have hF : Continuous F := H.continuous.comp
    (degreeTime_continuous.prodMk (normalizeCube_continuous.comp degreeSpatial.continuous))
  have hbottom (x : Coord 4) (hx : x 0 ≤ -1/2) :
      F x = degreeLoop n (normalizeCube (degreeSpatial x)) := by
    change H (degreeTime x, _) = _
    rw [degreeTime_eq_zero hx]
    exact H.map_zero_left _
  have htop (x : Coord 4) (hx : x 0 = 1) : F x = sphereBase := by
    change H (degreeTime x, _) = _
    rw [degreeTime_eq_one hx]
    exact H.map_one_left _
  have hside (i : Fin 4) (hi : i ≠ 0) (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) (y : Coord 3) :
      F (degreeFace i t y) = sphereBase := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have hh : degreeSpatial (degreeFace j.succ t y) j = t := by
      change degreeFace j.succ t y j.succ = _
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _
    have hb : normalizeCube (degreeSpatial (degreeFace j.succ t y)) ∈ Cube.boundary (Fin 3) := by
      refine ⟨j, ?_⟩
      rcases mem_insert_iff.mp ht with rfl | ht
      · left
        apply Subtype.ext
        change max 0 (min 1 ((degreeSpatial (degreeFace j.succ (-1) y) j + 1) / 2)) = 0
        rw [hh]; norm_num
      · have ht' : t = 1 := ht
        subst t
        right
        apply Subtype.ext
        change max 0 (min 1 ((degreeSpatial (degreeFace j.succ 1 y) j + 1) / 2)) = 1
        rw [hh]; norm_num
    exact (H.prop' _ _ hb).trans (GenLoop.boundary _ _ hb)
  let d : Coord 4 → ℝ := cubeDepth ∘ F
  let g₀ : Coord 4 → Coord 3 := cubeCoordinates ∘ F
  have hd : Continuous d := cubeDepth.continuous.comp hF
  have hg₀ : Continuous g₀ := cubeCoordinates.continuous.comp hF
  let L (j : Fin n) : Set (Coord 4) :=
    {x | x 0 ≤ -3/4} ∩ {x | ‖degreeSpatial x - degreeCenter j‖ ≤ degreeRadius n / 4}
  let U (j : Fin n) : Set (Coord 4) :=
    {x | x 0 < -1/2} ∩ {x | ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 2}
  have hL (j : Fin n) : IsClosed (L j) :=
    (isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le (degreeSpatial.continuous.sub continuous_const).norm continuous_const)
  have hU (j : Fin n) : IsOpen (U j) :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt (degreeSpatial.continuous.sub continuous_const).norm continuous_const)
  have hLU (j : Fin n) : L j ⊆ U j := fun x hx =>
    ⟨by have h := hx.1; change x 0 ≤ -3/4 at h; change x 0 < -1/2; linarith,
     by have h := hx.2
        change ‖degreeSpatial x - degreeCenter j‖ ≤ degreeRadius n / 4 at h
        change ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 2
        linarith [degreeRadius_pos n]⟩
  have hFloc (j : Fin n) (x : Coord 4) (ht : x 0 ≤ -1/2)
      (hs : ‖degreeSpatial x‖ ≤ 1) (hx : ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n) :
      F x = cubeChart (degreeAffine j x) := by
    rw [hbottom x ht, degreeLoop_inside (by simpa only [centerCube_normalizeCube hs] using hx),
      indexedBubble_apply, centerCube_normalizeCube hs]
    rfl
  have hlocal (j : Fin n) : EqOn g₀ (degreeAffine j) (U j) := by
    intro x hx
    have ht : x 0 < -1/2 := hx.1
    have hs : ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 2 := hx.2
    have hx' : ‖degreeSpatial x‖ ≤ 1 := by
      have hh := norm_sub_le (degreeSpatial x - degreeCenter j) (-degreeCenter j)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
      linarith [degreeCenter_le j, degreeRadius_le n]
    have hv : ‖degreeAffine j x‖ ≤ 3/4 := by
      rw [degreeAffine_norm, inv_mul_eq_div, div_le_iff₀ (degreeRadius_pos n)]
      linarith [degreeRadius_pos n]
    change cubeCoordinates (F x) = _
    rw [hFloc j x ht.le hx' (by linarith [degreeRadius_pos n]), cubeCoordinates_chart hv]
  have hsmooth : ContDiffOn ℝ ↑(⊤ : ℕ∞) g₀ (⋃ j, U j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (((degreeAffine_smooth j).contDiffAt).congr_of_eventuallyEq (by
      filter_upwards [(hU j).mem_nhds hj] with y hy
      exact hlocal j hy)).contDiffWithinAt
  obtain ⟨g, hg, hdist, heq, -⟩ := hg₀.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => 1/32) continuous_const (fun _ => by norm_num)
    (isClosed_iUnion_of_finite hL)
    (mem_nhdsSet_iff_forall.mpr (fun x hx => (isOpen_iUnion hU).mem_nhds
      (by obtain ⟨j, hj⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨j, hLU j hj⟩))) hsmooth
  have hnear (x : Coord 4) : ‖g x - g₀ x‖ < 1/32 := by
    simpa only [dist_eq_norm] using hdist x
  have hcoord (x : Coord 4) (hx : 1/2 ≤ d x) : ‖g₀ x‖ = 1 - d x := by
    obtain ⟨y, hy⟩ := (Quot.mk_surjective : Function.Surjective cubeToSphere) (F x)
    change cubeToSphere y = F x at hy
    change ‖cubeCoordinates (F x)‖ = 1 - cubeDepth (F x)
    have h' : 1/4 ≤ cubeDepth (cubeToSphere y) := by
      rw [hy]
      exact (by norm_num : (1/4 : ℝ) ≤ 1/2).trans hx
    rw [← hy, cubeCoordinates_apply h']
    change ‖centerCube y‖ = 1 - (1 - ‖centerCube y‖)
    ring
  have hm (x : Coord 4) (hx : d x = 1/2) : 1/8 < ‖g x‖ := by
    have h := hcoord x (le_of_eq hx.symm)
    rw [hx] at h
    have hh := norm_sub_le (g x) (g₀ x)
    have hk := norm_sub_le (g x - g₀ x) (g x)
    rw [sub_sub_cancel_left, norm_neg] at hk
    linarith [hnear x]
  let ω := restrictedChart d g
  have hω (x : Coord 4) : DifferentiableAt ℝ ω x ∧ extDeriv ω x = 0 :=
    restrictedChart_properties hd hg hm x
  have hcω : Continuous ω := continuous_iff_continuousAt.mpr (fun x => (hω x).1.continuousAt)
  have hzero (x : Coord 4) (hx : F x = sphereBase) : ω x = 0 := by
    unfold ω restrictedChart
    have hz : d x = 0 := by simpa only [d, Function.comp_apply, hx] using cubeDepth_base
    rw [hz, if_neg (by norm_num)]
  have hfaces := closedForm_boxSlice ω hcω.continuousOn (fun x _ => (hω x).1)
    (fun x _ => (hω x).2) (fun i hi t ht y _ => hzero _ (hside i hi t ht y))
  have htopzero : faceIntegral ω 0 1 = 0 := by
    have he (y : Coord 3) : flux ω 0 (degreeFace 0 1 y) = 0 :=
      flux_zero_at (hzero _ (htop _ (degreeTime_face_coord 1 y)))
    change (∫ y : Coord 3 in Icc (-1 : Coord 3) 1, flux ω 0 (degreeFace 0 1 y)) = 0
    rw [setIntegral_congr_fun measurableSet_Icc (fun y _ => he y), integral_zero]
  let P : Coord 3 → ℝ := fun y => flux ω 0 (degreeFace 0 (-1) y)
  let Q : Set (Coord 3) := Icc (-1 : Coord 3) 1
  have hP : Continuous P := by
    have h₁ : Continuous (flux ω 0) := by
      unfold flux
      exact ((ContinuousAlternatingMap.apply ℝ _ _ ((0 : Fin 4).removeNth (basisVector 4))).continuous.comp hcω).const_mul _
    apply h₁.comp
    have hf : degreeFace 0 (-1) = @Fin.cons 3 (fun _ => ℝ) (-1) := by
      funext y
      exact Fin.insertNth_zero' (-1 : ℝ) y
    rw [hf]
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : Coord 3 => (-1 : ℝ)))
    · simpa only [Fin.cons_succ] using (continuous_apply j : Continuous (fun y : Coord 3 => y j))
  have hgnorm (y : Coord 3) (hy : y ∈ Q) : ‖y‖ ≤ 1 := by
    suffices h : y ∈ closedBall (0 : Coord 3) 1 by
      simpa only [mem_closedBall, dist_zero_right] using h
    rw [closedBall_pi _ zero_le_one]
    intro i _
    change dist (y i) 0 ≤ (1 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_le]
    exact ⟨hy.1 i, hy.2 i⟩
  have hderiv (y : Coord 3) (j : Fin n)
      (hj : ‖y - degreeCenter j‖ < degreeRadius n / 4) :
      g =ᶠ[𝓝 (degreeFace 0 (-1) y)] degreeAffine j := by
    have ho : IsOpen ({x : Coord 4 | x 0 < -3/4} ∩
        {x | ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 4}) :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt (degreeSpatial.continuous.sub continuous_const).norm continuous_const)
    have hx : degreeFace 0 (-1) y ∈
        {x : Coord 4 | x 0 < -3/4} ∩ {x | ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 4} := by
      constructor
      · change (degreeFace 0 (-1) y) 0 < -3/4
        rw [degreeTime_face_coord]; norm_num
      · change ‖degreeSpatial (degreeFace 0 (-1) y) - degreeCenter j‖ < _
        rwa [degreeSpatial_face]
    filter_upwards [ho.mem_nhds hx] with x hx
    have hxL : x ∈ L j := by
      have ht : x 0 < -3/4 := hx.1
      have hs : ‖degreeSpatial x - degreeCenter j‖ < degreeRadius n / 4 := hx.2
      exact ⟨ht.le, hs.le⟩
    exact (heq (mem_iUnion.mpr ⟨j, hxL⟩)).trans (hlocal j (hLU j hxL))
  have hnonneg (y : Coord 3) (hy : y ∈ Q) : 0 ≤ P y := by
    let x := degreeFace 0 (-1) y
    have htx : x 0 ≤ -1/2 := by change (degreeFace 0 (-1) y) 0 ≤ _; rw [degreeTime_face_coord]; norm_num
    have hsx : degreeSpatial x = y := degreeSpatial_face _ _
    by_cases hdx : 1/2 ≤ d x
    · by_cases hsup : 1/8 ≤ ‖g x‖
      · change 0 ≤ flux ω 0 x
        have hωx : ω x = 0 := by
          unfold ω restrictedChart
          rw [if_pos hdx, pulledChartZero hsup]
        rw [flux_zero_at hωx]
      · have hfne : F x ≠ sphereBase := fun he => by
          have hh : d x = 0 := (congrArg cubeDepth he).trans cubeDepth_base
          linarith
        obtain ⟨j, hj⟩ : ∃ j : Fin n, ‖y - degreeCenter j‖ < degreeRadius n := by
          by_contra h
          push_neg at h
          apply hfne
          rw [hbottom x htx]
          apply degreeLoop_outside
          rw [hsx, centerCube_normalizeCube (hgnorm y hy)]
          exact h
        have hFx := hFloc j x htx (by rw [hsx]; exact hgnorm y hy) (by rwa [hsx])
        have hnA : ‖degreeAffine j x‖ ≤ 1 := by
          rw [degreeAffine_norm, hsx, inv_mul_eq_div, div_le_iff₀ (degreeRadius_pos n)]
          simpa using hj.le
        have hdx' : d x = 1 - ‖degreeAffine j x‖ := by
          change cubeDepth (F x) = _
          rw [hFx, cubeDepth_chart hnA]
        have hsmall : ‖g₀ x‖ < 1/4 := by
          have hh := norm_sub_le (g x - g₀ x) (g x)
          rw [sub_sub_cancel_left, norm_neg] at hh
          linarith [hnear x, lt_of_not_ge hsup]
        have hj' : ‖y - degreeCenter j‖ < degreeRadius n / 4 := by
          have hh := hcoord x hdx
          rw [hdx', sub_sub_cancel, degreeAffine_norm, hsx, inv_mul_eq_div] at hh
          have hb := (div_lt_iff₀ (degreeRadius_pos n)).mp (hh ▸ hsmall)
          linarith
        change 0 ≤ flux ω 0 x
        rw [show flux ω 0 x = flux (pulledChart g) 0 x by simp only [flux, ω, restrictedChart, if_pos hdx],
          degreeForm_eval j (hderiv y j hj')]
        exact mul_nonneg chartBump.nonneg (by positivity [degreeRadius_pos n])
    · change 0 ≤ flux ω 0 x
      exact le_of_eq (flux_zero_at (show ω x = 0 from if_neg hdx)).symm
  let j : Fin n := ⟨0, hn⟩
  let y := degreeCenter j
  let x := degreeFace 0 (-1) y
  have htx : x 0 ≤ -1/2 := by change (degreeFace 0 (-1) y) 0 ≤ _; rw [degreeTime_face_coord]; norm_num
  have hsx : degreeSpatial x = y := degreeSpatial_face _ _
  have hj : ‖y - degreeCenter j‖ < degreeRadius n / 4 := by simpa [y] using (show 0 < degreeRadius n / 4 by positivity [degreeRadius_pos n])
  have hAff : degreeAffine j x = 0 := by simp [degreeAffine, hsx, y]
  have hFx : F x = cubeChart 0 := by
    rw [← hAff]
    exact hFloc j x htx (by rw [hsx]; exact (degreeCenter_le j).trans (by norm_num))
      (by rw [hsx]; linarith [degreeRadius_pos n])
  have hdx : 1/2 ≤ d x := by
    change 1/2 ≤ cubeDepth (F x)
    rw [hFx, cubeDepth_chart (by simp), norm_zero]
    norm_num
  have hgx : g x = 0 := ((hderiv y j hj).eq_of_nhds).trans hAff
  have hpos : 0 < P y := by
    change 0 < flux ω 0 x
    rw [show flux ω 0 x = flux (pulledChart g) 0 x by simp only [flux, ω, restrictedChart, if_pos hdx],
      degreeForm_eval j (hderiv y j hj), hgx, chartBump.one_of_mem_closedBall (by
        simp [chartBump, mem_closedBall])]
    positivity [degreeRadius_pos n]
  have hyi : y ∈ interior Q := by
    have hb : ball (0 : Coord 3) 1 ⊆ Q := by
      intro v hv
      have hv' : ‖v‖ < 1 := by simpa [mem_ball, dist_zero_right] using hv
      have h (i : Fin 3) : -1 < v i ∧ v i < 1 := by
        have hi := (norm_le_pi_norm v i).trans_lt hv'
        rwa [Real.norm_eq_abs, abs_lt] at hi
      exact ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩
    apply interior_maximal hb isOpen_ball
    simpa [mem_ball, dist_zero_right, y] using (degreeCenter_le j).trans_lt (by norm_num : (1/2 : ℝ) < 1)
  have hint : IntegrableOn P Q := hP.continuousOn.integrableOn_compact isCompact_Icc
  have hpInt : 0 < ∫ v in Q, P v := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg) hint]
    have hopen : IsOpen ({v | 0 < P v} ∩ interior Q) :=
      (isOpen_lt continuous_const hP).inter isOpen_interior
    have hmpos := hopen.measure_pos volume (show ({v | 0 < P v} ∩ interior Q).Nonempty from ⟨y, hpos, hyi⟩)
    exact hmpos.trans_le (measure_mono (fun v hv => ⟨ne_of_gt hv.1, interior_subset hv.2⟩))
  change 0 < faceIntegral ω 0 (-1) at hpInt
  rw [hfaces, htopzero] at hpInt
  exact (lt_irrefl _ hpInt)

private theorem sphereGenerator_injective :
    Function.Injective (fun z : ℤ => sphereGeneratorClass ^ z) := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, he⟩
  apply degreeNonzero hn
  exact Quotient.exact ((degreeLoop_class n).trans (he.trans cubeLoopClass_const.symm))

end

/- Attach a family of cells and push maps of smaller dimension off their
centers. This controls the effect on the lower homotopy groups. -/
namespace DiskAttachment

abbrev E (d : ℕ) := Fin d → ℝ
abbrev Disk (d : ℕ) := ↥(closedBall (0 : E d) 1)
abbrev Edge (d : ℕ) := {v : Disk d // ‖v.val‖ = 1}

variable {d : ℕ} {J X : Type*} [TopologicalSpace X]

abbrev Raw (d : ℕ) (J X : Type*) := X ⊕ (Σ _ : J, Disk d)

inductive Glue (a : J → C(Edge d, X)) : Raw d J X → Raw d J X → Prop
  | edge (j : J) (v : Edge d) : Glue a (.inr ⟨j, v.val⟩) (.inl (a j v))

abbrev Space (a : J → C(Edge d, X)) := Quot (Glue a)

variable (a : J → C(Edge d, X))

def incl : C(X, Space a) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

def cell (j : J) : C(Disk d, Space a) :=
  ⟨fun v => Quot.mk _ (.inr ⟨j, v⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩

theorem cell_edge (j : J) (v : Edge d) :
    cell a j v.val = incl a (a j v) :=
  Quot.sound (Glue.edge j v)

private noncomputable def normal : Raw d J X → Raw d J X := by
  classical
  exact fun x => match x with
    | .inl p => .inl p
    | .inr ⟨j, v⟩ => if h : ‖v.val‖ = 1 then .inl (a j ⟨v, h⟩) else x

private theorem normal_compat {p q : Raw d J X} (h : Glue a p q) :
    normal a p = normal a q := by
  cases h with
  | edge j v => simp [normal, v.property]

private theorem mk_normal (p : Raw d J X) :
    (Quot.mk (Glue a) p) = Quot.mk (Glue a) (normal a p) := by
  rcases p with x | ⟨j, v⟩
  · rfl
  · by_cases h : ‖v.val‖ = 1
    · rw [show normal a (.inr ⟨j, v⟩) = .inl (a j ⟨v, h⟩) from by simp [normal, h]]
      exact Quot.sound (Glue.edge j ⟨v, h⟩)
    · simp only [normal, dif_neg h]

private theorem mk_eq_iff (p q : Raw d J X) :
    (Quot.mk (Glue a) p) = Quot.mk (Glue a) q ↔ normal a p = normal a q :=
  ⟨congrArg (Quot.lift (normal a) (fun _ _ h => normal_compat a h)),
    fun h => (mk_normal a p).trans ((congrArg (Quot.mk _) h).trans (mk_normal a q).symm)⟩

theorem incl_injective : Function.Injective (incl a) :=
  fun x y h => Sum.inl.inj ((mk_eq_iff a (.inl x) (.inl y)).mp h)

theorem norm_le (v : Disk d) : ‖v.val‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using v.property

theorem cases_space (p : Space a) :
    (∃ x, incl a x = p) ∨ ∃ j v, ‖v.val‖ < 1 ∧ cell a j v = p := by
  induction p using Quot.ind with
  | _ p =>
    rcases p with x | ⟨j, v⟩
    · exact Or.inl ⟨x, rfl⟩
    · rcases (norm_le v).lt_or_eq with h | h
      · exact Or.inr ⟨j, v, h, rfl⟩
      · exact Or.inl ⟨a j ⟨v, h⟩, (cell_edge a j ⟨v, h⟩).symm⟩

theorem cell_ne_incl {j : J} {v : Disk d} (hv : ‖v.val‖ < 1) (x : X) :
    cell a j v ≠ incl a x := by
  intro h
  have h' := (mk_eq_iff a (.inr ⟨j, v⟩) (.inl x)).mp h
  simp [normal, hv.ne] at h'

theorem cell_eq_cell_iff {j k : J} {v w : Disk d} (hv : ‖v.val‖ < 1) (hw : ‖w.val‖ < 1) :
    cell a j v = cell a k w ↔ (⟨j, v⟩ : Σ _ : J, Disk d) = ⟨k, w⟩ := by
  change Quot.mk (Glue a) (.inr ⟨j, v⟩) = Quot.mk (Glue a) (.inr ⟨k, w⟩) ↔ _
  rw [mk_eq_iff]
  simp [normal, hv.ne, hw.ne]

theorem isOpen_iff (S : Set (Space a)) :
    IsOpen S ↔ IsOpen (incl a ⁻¹' S) ∧ ∀ j, IsOpen (cell a j ⁻¹' S) := by
  have hq : IsQuotientMap (Quot.mk (Glue a)) := isQuotientMap_quot_mk
  rw [← hq.isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff]
  rfl

theorem isClosed_iff (S : Set (Space a)) :
    IsClosed S ↔ IsClosed (incl a ⁻¹' S) ∧ ∀ j, IsClosed (cell a j ⁻¹' S) := by
  simp only [← isOpen_compl_iff, isOpen_iff a Sᶜ, preimage_compl]

theorem incl_isClosedMap : IsClosedMap (incl a) := by
  intro F hF
  rw [isClosed_iff]
  refine ⟨?_, fun j => ?_⟩
  · rwa [preimage_image_eq _ (incl_injective a)]
  have heq : cell a j ⁻¹' (incl a '' F) =
      Subtype.val '' (a j ⁻¹' F) := by
    ext v
    constructor
    · rintro ⟨x, hx, he⟩
      have hv : ‖v.val‖ = 1 := (norm_le v).lt_or_eq.resolve_left fun h =>
        cell_ne_incl a h x he.symm
      refine ⟨⟨v, hv⟩, ?_, rfl⟩
      change a j ⟨v, hv⟩ ∈ F
      rwa [incl_injective a ((cell_edge a j ⟨v, hv⟩).symm.trans he.symm)]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨a j w, hw, (cell_edge a j w).symm⟩
  have hc : IsClosed {v : Disk d | ‖v.val‖ = 1} :=
    isClosed_eq (continuous_subtype_val.norm) continuous_const
  rw [heq]
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage (a j).continuous)

theorem incl_isClosedEmbedding : IsClosedEmbedding (incl a) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (incl a).continuous (incl_injective a) (incl_isClosedMap a)

def innerDisk (r : ℝ) : Set (Disk d) := {v | ‖v.val‖ < r}
def inner (j : J) (r : ℝ) : Set (Space a) := cell a j '' innerDisk r

theorem incl_notMem_inner {j : J} {r : ℝ} (hr : r ≤ 1) (x : X) :
    incl a x ∉ inner a j r := by
  rintro ⟨v, hv, he⟩
  exact cell_ne_incl a (lt_of_lt_of_le hv hr) x he

theorem cell_mem_inner_iff {j k : J} {r : ℝ} (hr : r ≤ 1) (v : Disk d) :
    cell a k v ∈ inner a j r ↔ k = j ∧ ‖v.val‖ < r := by
  constructor
  · rintro ⟨w, hw, he⟩
    rcases (norm_le v).lt_or_eq with hv | hv
    · have h := (cell_eq_cell_iff a (hw.trans_le hr) hv).mp he
      cases h
      exact ⟨rfl, hw⟩
    · exact (cell_ne_incl a (hw.trans_le hr) _ (he.trans (cell_edge a k ⟨v, hv⟩))).elim
  · rintro ⟨rfl, hv⟩
    exact ⟨v, hv, rfl⟩

theorem isOpen_inner {j : J} {r : ℝ} (hr : r ≤ 1) : IsOpen (inner a j r) := by
  classical
  rw [isOpen_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [show incl a ⁻¹' inner a j r = ∅ from eq_empty_iff_forall_notMem.mpr (incl_notMem_inner a hr)]
    exact isOpen_empty
  · by_cases h : k = j
    · have he : cell a k ⁻¹' inner a j r = innerDisk r := by
        ext v
        exact (cell_mem_inner_iff a hr v).trans (and_iff_right h)
      rw [he]
      exact isOpen_lt continuous_subtype_val.norm continuous_const
    · rw [show cell a k ⁻¹' inner a j r = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun v hv => h ((cell_mem_inner_iff a hr v).mp hv).1)]
      exact isOpen_empty

theorem cellInterior_isOpenEmbedding (j : J) :
    IsOpenEmbedding (fun v : innerDisk (d := d) 1 => cell a j v.val) := by
  classical
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((cell a j).continuous.comp continuous_subtype_val) ?_ ?_
  · intro v w h
    have eq := (cell_eq_cell_iff a v.property w.property).mp h
    exact Subtype.ext (congrArg Sigma.snd eq)
  · intro V hV
    obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
    let T := (fun v : innerDisk (d := d) 1 => cell a j v.val) '' (Subtype.val ⁻¹' U)
    apply (isOpen_iff a T).2
    constructor
    · rw [show incl a ⁻¹' T = ∅ from eq_empty_iff_forall_notMem.mpr (fun x hx => by
        obtain ⟨v,_,hv⟩ := hx
        exact cell_ne_incl a v.property x hv)]
      exact isOpen_empty
    · intro k
      by_cases hk : k = j
      · subst k
        have hpre : cell a j ⁻¹' T = U ∩ innerDisk 1 := by
          ext w
          constructor
          · rintro ⟨v,hv,he⟩
            have hw := ((cell_mem_inner_iff a (j := j) le_rfl w).mp ⟨v.val,v.property,he⟩).2
            have he' := (cell_eq_cell_iff a v.property hw).mp he
            have he'' : v.val = w := congrArg Sigma.snd he'
            exact ⟨he'' ▸ hv,hw⟩
          · intro hw
            exact ⟨⟨w,hw.2⟩,hw.1,rfl⟩
        rw [hpre]
        exact hU.inter (isOpen_lt continuous_subtype_val.norm continuous_const)
      · rw [show cell a k ⁻¹' T = ∅ from eq_empty_iff_forall_notMem.mpr (fun w hw => by
          obtain ⟨v,_,he⟩ := hw
          exact hk ((cell_mem_inner_iff a (j := j) le_rfl w).mp ⟨v.val,v.property,he⟩).1)]
        exact isOpen_empty

theorem compact_meets_finitely_many {S : Set (Space a)} (hS : IsCompact S) :
    {j | (S ∩ inner a j 1).Nonempty}.Finite := by
  classical
  let L := {j | (S ∩ inner a j 1).Nonempty}
  have hL (j : L) : ∃ v : Disk d, ‖v.val‖ < 1 ∧ cell a j.val v ∈ S := by
    obtain ⟨_,hp,⟨v,hv,rfl⟩⟩ := j.property
    exact ⟨v,hv,hp⟩
  choose v hv hS_v using hL
  let p (j : L) := cell a j.val (v j)
  have hp : Function.Injective p := by
    intro j k h
    have h' := (cell_eq_cell_iff a (hv j) (hv k)).mp h
    exact Subtype.ext (congrArg Sigma.fst h')
  let T := range p
  have hclosed (R : Set (Space a)) (hR : R ⊆ T) : IsClosed R := by
    apply (isClosed_iff a R).2
    constructor
    · rw [show incl a ⁻¹' R = ∅ from eq_empty_iff_forall_notMem.mpr (fun x hx => by
        obtain ⟨j, hj⟩ := hR hx
        exact cell_ne_incl a (hv j) x hj)]
      exact isClosed_empty
    · intro j
      by_cases hj : j ∈ L
      · let jj : L := ⟨j,hj⟩
        apply Set.Finite.isClosed
        refine (finite_singleton (v jj)).subset ?_
        intro w hw
        obtain ⟨k,hk⟩ := hR hw
        rcases (norm_le w).lt_or_eq with hw' | hw'
        · have he := (cell_eq_cell_iff a (hv k) hw').mp hk
          have hkj : k = jj := Subtype.ext (congrArg Sigma.fst he)
          subst k
          exact mem_singleton_iff.mpr (congrArg Sigma.snd he).symm
        · exact (cell_ne_incl a (hv k) _ (hk.trans (cell_edge a j ⟨w,hw'⟩))).elim
      · rw [show cell a j ⁻¹' R = ∅ from eq_empty_iff_forall_notMem.mpr (fun w hw => by
          obtain ⟨k,hk⟩ := hR hw
          rcases (norm_le w).lt_or_eq with hw' | hw'
          · have he := (cell_eq_cell_iff a (hv k) hw').mp hk
            have he' : k.val = j := congrArg Sigma.fst he
            exact hj (he' ▸ k.property)
          · exact cell_ne_incl a (hv k) _ (hk.trans (cell_edge a j ⟨w,hw'⟩)))]
        exact isClosed_empty
  have hTD : IsDiscrete T := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_forall_isOpen]
    intro V
    let R := Subtype.val '' Vᶜ
    have hRC := hclosed R (by rintro _ ⟨q,_,rfl⟩; exact q.property)
    have he : V = Subtype.val ⁻¹' Rᶜ := by
      rw [preimage_compl, preimage_image_eq _ Subtype.val_injective, compl_compl]
    rw [he]
    exact hRC.isOpen_compl.preimage continuous_subtype_val
  have hTC : IsCompact T := hS.of_isClosed_subset (hclosed T Subset.rfl)
    (range_subset_iff.mpr hS_v)
  have hfin := (hTC.finite hTD).preimage hp.injOn
  have hpre : p ⁻¹' T = univ := eq_univ_iff_forall.mpr (fun j => mem_range_self j)
  rw [hpre] at hfin
  letI : Finite L := Set.finite_univ_iff.mp hfin
  exact Set.toFinite L

def lift {Y : Type*} [TopologicalSpace Y] (g : C(X,Y))
    (b : J → C(Disk d,Y)) (h : ∀ j (v : Edge d), b j v.val = g (a j v)) :
    C(Space a,Y) := by
  let F : Raw d J X → Y := Sum.elim g (fun p => b p.1 p.2)
  have hF : Continuous F :=
    continuous_sum_dom.mpr ⟨g.continuous, continuous_sigma_iff.mpr fun j => (b j).continuous⟩
  have hc : ∀ p q, Glue a p q → F p = F q := by
    intro p q hpq
    cases hpq with
    | edge j v => exact h j v
  exact ⟨Quot.lift F hc, continuous_quot_lift hc hF⟩

@[simp] theorem lift_incl {Y : Type*} [TopologicalSpace Y] (g : C(X,Y))
    (b : J → C(Disk d,Y)) (h : ∀ j (v : Edge d), b j v.val = g (a j v)) (x : X) :
    lift a g b h (incl a x) = g x := rfl

@[simp] theorem lift_cell {Y : Type*} [TopologicalSpace Y] (g : C(X,Y))
    (b : J → C(Disk d,Y)) (h : ∀ j (v : Edge d), b j v.val = g (a j v))
    (j : J) (v : Disk d) : lift a g b h (cell a j v) = b j v := rfl

def cut (b : ℝ) (v : Disk d) : ℝ := max 0 (min 1 (b - 4 * ‖v.val‖))

theorem continuous_cut (b : ℝ) : Continuous (cut (d := d) b) :=
  continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))

theorem cut_zero {b : ℝ} {v : Disk d} (hv : b ≤ 4 * ‖v.val‖) :
    cut b v = 0 := by
  have h : b - 4 * ‖v.val‖ ≤ 0 := sub_nonpos.mpr hv
  exact max_eq_left ((min_le_right _ _).trans h)

theorem cut_one {b : ℝ} {v : Disk d} (hv : 1 ≤ b - 4 * ‖v.val‖) :
    cut b v = 1 := by rw [cut, min_eq_left hv, max_eq_right zero_le_one]

theorem cut_nonneg (b : ℝ) (v : Disk d) : 0 ≤ cut b v := le_max_left _ _
theorem cut_le_one (b : ℝ) (v : Disk d) : cut b v ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

noncomputable def coords (j : J) : C(Space a,E d) := by
  classical
  let b : J → C(Disk d,E d) := fun k =>
    if k = j then ⟨fun v => cut 4 v • v.val, (continuous_cut 4).smul continuous_subtype_val⟩
    else ContinuousMap.const _ 0
  apply lift a (ContinuousMap.const _ 0) b
  intro k v
  by_cases h : k = j
  · have hz : cut 4 v.val = 0 := cut_zero (by rw [v.property]; norm_num)
    simp [b, h, hz]
  · simp [b, h]

theorem coords_cell {j : J} {v : Disk d} (hv : ‖v.val‖ ≤ 3/4) :
    coords a j (cell a j v) = v.val := by
  have h : cut 4 v = 1 := cut_one (by linarith)
  classical
  simp [coords, h]

variable {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]

noncomputable def nudgeDisk (δ : C(Z,E d)) (hδ : ∀ z, ‖δ z‖ ≤ 1/4) (z : Z) (v : Disk d) :
    Disk d :=
  ⟨v.val + cut 2 v • δ z, by
    rw [mem_closedBall, dist_zero_right]
    by_cases h : 1/2 ≤ ‖v.val‖
    · rw [cut_zero (by linarith : 2 ≤ 4 * ‖v.val‖), zero_smul, add_zero]
      exact norm_le v
    · push_neg at h
      calc
        ‖v.val + cut 2 v • δ z‖ ≤ ‖v.val‖ + ‖cut 2 v • δ z‖ := norm_add_le _ _
        _ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
          have hb := mul_le_mul (cut_le_one 2 v) (hδ z) (norm_nonneg _) zero_le_one
          linarith⟩

theorem nudgeDisk_continuous (δ : C(Z,E d)) (hδ : ∀ z, ‖δ z‖ ≤ 1/4) :
    Continuous (fun p : Disk d × Z => nudgeDisk δ hδ p.2 p.1) :=
  ((continuous_subtype_val.comp continuous_fst).add
    (((continuous_cut 2).comp continuous_fst).smul (δ.continuous.comp continuous_snd))).subtype_mk _

noncomputable def nudge (δ : J → C(Z,E d)) (hδ : ∀ j z, ‖δ j z‖ ≤ 1/4) :
    C(Space a × Z,Space a) := by
  let A : C(X, C(Z,Space a)) :=
    (ContinuousMap.curry ⟨fun p : X × Z => incl a p.1, (incl a).continuous.comp continuous_fst⟩)
  let B : J → C(Disk d,C(Z,Space a)) := fun j =>
    ContinuousMap.curry ⟨fun p : Disk d × Z => cell a j (nudgeDisk (δ j) (hδ j) p.2 p.1),
      (cell a j).continuous.comp (nudgeDisk_continuous (δ j) (hδ j))⟩
  have h : ∀ j (v : Edge d), B j v.val = A (a j v) := by
    intro j v
    ext z
    change cell a j (nudgeDisk (δ j) (hδ j) z v.val) = incl a (a j v)
    have hv : nudgeDisk (δ j) (hδ j) z v.val = v.val := by
      apply Subtype.ext
      change v.val.val + cut 2 v.val • δ j z = v.val.val
      rw [cut_zero (by rw [v.property]; norm_num : 2 ≤ 4 * ‖v.val.val‖), zero_smul, add_zero]
    rw [hv, cell_edge]
  let T := lift a A B h
  exact ⟨fun p => T p.1 p.2, continuous_eval.comp (T.continuous.prodMap continuous_id)⟩

@[simp] theorem nudge_incl (δ : J → C(Z,E d)) (hδ : ∀ j z, ‖δ j z‖ ≤ 1/4) (x : X) (z : Z) :
    nudge a δ hδ (incl a x,z) = incl a x := rfl

@[simp] theorem nudge_cell (δ : J → C(Z,E d)) (hδ : ∀ j z, ‖δ j z‖ ≤ 1/4) (j : J)
    (v : Disk d) (z : Z) :
    nudge a δ hδ (cell a j v,z) = cell a j (nudgeDisk (δ j) (hδ j) z v) := rfl

def origin (d : ℕ) : Disk d := ⟨0, mem_closedBall_self zero_le_one⟩

def punctured : Set (Space a) := (range fun j => cell a j (origin d))ᶜ

theorem incl_mem_punctured (x : X) : incl a x ∈ punctured a := by
  rintro ⟨j, hj⟩
  exact cell_ne_incl a (by simp [origin] : ‖(origin d).val‖ < 1) x hj

theorem cell_mem_punctured_iff (j : J) (v : Disk d) :
    cell a j v ∈ punctured a ↔ v.val ≠ 0 := by
  constructor
  · intro h hv
    apply h
    exact ⟨j, congrArg (cell a j) (Subtype.ext hv.symm)⟩
  · intro hv
    rintro ⟨k, hk⟩
    have hzero : ‖(origin d).val‖ < 1 := by simp [origin]
    rcases (norm_le v).lt_or_eq with hl | he
    · have h := (cell_eq_cell_iff a hzero hl).mp hk
      cases h
      exact hv rfl
    · exact cell_ne_incl a hzero _ (hk.trans (cell_edge a j ⟨v, he⟩))

theorem isOpen_punctured : IsOpen (punctured a) := by
  rw [isOpen_iff]
  refine ⟨?_, fun j => ?_⟩
  · rw [show incl a ⁻¹' punctured a = univ from eq_univ_of_forall (incl_mem_punctured a)]
    exact isOpen_univ
  · have he : cell a j ⁻¹' punctured a = {v : Disk d | v.val ≠ 0} :=
      Set.ext (fun v => cell_mem_punctured_iff a j v)
    rw [he]
    exact (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl

theorem approximation {m : ℕ} (hmd : m < d) (F : C(E m,E d)) :
    ∃ g : C(E m,E d), (∀ w, dist (g w) (F w) < 1/16) ∧
      ∃ b : E d, ‖b‖ < 1/16 ∧ ∀ w, g w ≠ b := by
  obtain ⟨g, hg, he, _⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => 1/16) continuous_const (by intro; norm_num)
  have hD := hg.dense_compl_range_of_finrank_lt_finrank
    (by simpa using hmd : Module.finrank ℝ (E m) < Module.finrank ℝ (E d))
  obtain ⟨b,hb,hbg⟩ := dense_iff_inter_open.mp hD (ball 0 (1/16)) isOpen_ball
    ⟨0, mem_ball_self (by norm_num)⟩
  exact ⟨⟨g,hg.continuous⟩,he,b,by simpa only [mem_ball, dist_zero_right] using hb,
    fun w hw => hbg ⟨w,hw⟩⟩

theorem avoid {m : ℕ} (hmd : m < d) (e : C(Z,E m)) (r : C(E m,Z))
    (hre : ∀ z, r (e z) = z) (f : C(Z,Space a)) :
    ∃ H : C(I × Z, Space a),
      (∀ z, H (0,z) = f z) ∧
      (∀ z, H (1,z) ∈ punctured a) ∧
      (∀ t z, f z ∈ range (incl a) → H (t,z) = f z) := by
  classical
  choose g hg b hb hgb using fun j : J => approximation hmd ((coords a j).comp (f.comp r))
  let D : J → C(Z,E d) := fun j =>
    ⟨fun z => g j (e z) - coords a j (f z) - b j,
      (((g j).continuous.comp e.continuous).sub ((coords a j).continuous.comp f.continuous)).sub
        continuous_const⟩
  have hD (j : J) (z : Z) : ‖D j z‖ < 1/8 := by
    have h := hg j (e z)
    change dist (g j (e z)) (coords a j (f (r (e z)))) < 1/16 at h
    rw [hre, dist_eq_norm] at h
    change ‖g j (e z) - coords a j (f z) - b j‖ < 1/8
    have h' := norm_sub_le (g j (e z) - coords a j (f z)) (b j)
    linarith [hb j]
  let δ : J → C(I × Z,E d) := fun j =>
    ⟨fun p => (p.1 : ℝ) • D j p.2,
      (continuous_subtype_val.comp continuous_fst).smul ((D j).continuous.comp continuous_snd)⟩
  have hδ (j : J) (p : I × Z) : ‖δ j p‖ ≤ 1/4 := by
    change ‖(p.1 : ℝ) • D j p.2‖ ≤ 1/4
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
    have h := mul_le_mul p.1.property.2 (hD j p.2).le (norm_nonneg _) zero_le_one
    linarith
  let H : C(I × Z,Space a) :=
    (nudge a δ hδ).comp
      ⟨fun p => (f p.2,p),(f.continuous.comp continuous_snd).prodMk continuous_id⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    rcases cases_space a (f z) with ⟨x,hx⟩ | ⟨j,v,hv,he⟩
    · change nudge a δ hδ (f z,(0,z)) = f z
      rw [← hx, nudge_incl]
    · change nudge a δ hδ (f z,(0,z)) = f z
      rw [← he, nudge_cell]
      congr 1
      apply Subtype.ext
      change v.val + cut 2 v • ((0 : ℝ) • D j z) = v.val
      simp
  · intro z
    change nudge a δ hδ (f z,(1,z)) ∈ punctured a
    rcases cases_space a (f z) with ⟨x,hx⟩ | ⟨j,v,hv,he⟩
    · rw [← hx, nudge_incl]
      exact incl_mem_punctured a x
    · rw [← he, nudge_cell, cell_mem_punctured_iff]
      change v.val + cut 2 v • ((1 : ℝ) • D j z) ≠ 0
      rw [one_smul]
      by_cases hl : ‖v.val‖ ≤ 1/4
      · have h₁ : cut 2 v = 1 := cut_one (by linarith)
        have hc : coords a j (f z) = v.val := by
          rw [← he, coords_cell a (by linarith : ‖v.val‖ ≤ 3/4)]
        rw [h₁, one_smul]
        change v.val + (g j (e z) - coords a j (f z) - b j) ≠ 0
        rw [hc, show v.val + (g j (e z) - v.val - b j) = g j (e z) - b j by abel,
          sub_ne_zero]
        exact hgb j (e z)
      · intro hz
        have hh : ‖cut 2 v • D j z‖ ≤ 1/8 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
          simpa using mul_le_mul (cut_le_one 2 v) (hD j z).le (norm_nonneg _) zero_le_one
        have heq : v.val = -(cut 2 v • D j z) := eq_neg_of_add_eq_zero_left hz
        have hv' : ‖v.val‖ ≤ 1/8 := by
          rwa [← norm_neg, ← heq] at hh
        exact hl (hv'.trans (by norm_num))
  · rintro t z ⟨x,hx⟩
    change nudge a δ hδ (f z,(t,z)) = f z
    rw [← hx, nudge_incl]

abbrev PunctureDisk (d : ℕ) := {v : Disk d // v.val ≠ 0}

def inclP (x : X) : ↥(punctured a) := ⟨incl a x, incl_mem_punctured a x⟩

def cellP (j : J) (v : PunctureDisk d) : ↥(punctured a) :=
  ⟨cell a j v.val, (cell_mem_punctured_iff a j v.val).mpr v.property⟩

theorem punctured_continuous {Y : Type*} [TopologicalSpace Y] (F : ↥(punctured a) → Y)
    (hg : Continuous (fun x => F (inclP a x)))
    (hb : ∀ j, Continuous (fun v => F (cellP a j v))) : Continuous F := by
  rw [continuous_def]
  intro S hS
  let V := Subtype.val '' (F ⁻¹' S)
  suffices hV : IsOpen V by
    have he : Subtype.val ⁻¹' V = F ⁻¹' S := preimage_image_eq _ Subtype.val_injective
    rw [← he]
    exact hV.preimage continuous_subtype_val
  rw [isOpen_iff]
  refine ⟨?_, fun j => ?_⟩
  · have h : incl a ⁻¹' V = (fun x => F (inclP a x)) ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨w, hw, hw'⟩
        have he : w = inclP a x := Subtype.ext hw'
        change F (inclP a x) ∈ S
        rwa [← he]
      · exact fun hx => ⟨inclP a x,hx,rfl⟩
    rw [h]
    exact hS.preimage hg
  · have h : cell a j ⁻¹' V = Subtype.val '' ((fun v => F (cellP a j v)) ⁻¹' S) := by
      ext v
      constructor
      · rintro ⟨w,hw,hw'⟩
        have hp : v.val ≠ 0 := (cell_mem_punctured_iff a j v).mp (hw' ▸ w.property)
        have hEq : w = cellP a j ⟨v,hp⟩ := Subtype.ext hw'
        refine ⟨⟨v,hp⟩,?_,rfl⟩
        change F (cellP a j ⟨v,hp⟩) ∈ S
        rwa [← hEq]
      · rintro ⟨w,hw,rfl⟩
        exact ⟨cellP a j w,hw,rfl⟩
    rw [h]
    exact (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl.isOpenMap_subtype_val
      _ (hS.preimage (hb j))

noncomputable def liftP {Y : Type*} [TopologicalSpace Y] (y : Y) (g : C(X,Y))
    (b : J → C(PunctureDisk d,Y))
    (h : ∀ j (v : Edge d) (hv : v.val.val ≠ 0),
      b j ⟨v.val,hv⟩ = g (a j v)) : C(↥(punctured a),Y) := by
  classical
  let G : Raw d J X → Y := Sum.elim g fun p =>
    if hp : p.2.val ≠ 0 then b p.1 ⟨p.2,hp⟩ else y
  have hglue : ∀ p q, Glue a p q → G p = G q := by
    intro p q hpq
    cases hpq with
    | edge j v =>
      have hv : v.val.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
      change (if hp : v.val.val ≠ 0 then b j ⟨v.val,hp⟩ else y) = g (a j v)
      rw [dif_pos hv]
      exact h j v hv
  exact ⟨fun p => Quot.lift G hglue p.val, punctured_continuous a _ g.continuous
    (fun j => (b j).continuous.congr fun v => by
      change b j v = (if hp : v.val.val ≠ 0 then b j ⟨v.val,hp⟩ else y)
      rw [dif_pos v.property])⟩

@[simp] theorem liftP_incl {Y : Type*} [TopologicalSpace Y] (y : Y) (g : C(X,Y))
    (b : J → C(PunctureDisk d,Y)) (h)
    (x : X) : liftP a y g b h (inclP a x) = g x := rfl

@[simp] theorem liftP_cell {Y : Type*} [TopologicalSpace Y] (y : Y) (g : C(X,Y))
    (b : J → C(PunctureDisk d,Y)) (h) (j : J) (v : PunctureDisk d) :
    liftP a y g b h (cellP a j v) = b j v := by
  classical
  change (if hp : v.val.val ≠ 0 then b j ⟨v.val,hp⟩ else y) = b j v
  rw [dif_pos v.property]

noncomputable def radial (v : PunctureDisk d) : Edge d := by
  have h : ‖‖v.val.val‖⁻¹ • v.val.val‖ = 1 := norm_smul_inv_norm v.property
  exact ⟨⟨_, by rw [mem_closedBall, dist_zero_right, h]⟩, h⟩

theorem radial_continuous : Continuous (radial (d := d)) := by
  let G : PunctureDisk d → E d := fun v => v.val.val
  have hG : Continuous G := continuous_subtype_val.comp continuous_subtype_val
  exact ((hG.norm.inv₀ (fun v => norm_ne_zero_iff.mpr v.property)).smul hG).subtype_mk
    _ |>.subtype_mk _

@[simp] theorem radial_edge (v : Edge d) (hv : v.val.val ≠ 0) :
    radial (⟨v.val,hv⟩ : PunctureDisk d) = v := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖v.val.val‖⁻¹ • v.val.val = v.val.val
  rw [v.property, inv_one, one_smul]

noncomputable def retractP (x : X) : C(↥(punctured a),X) :=
  liftP a x (ContinuousMap.id X)
    (fun j => (a j).comp ⟨radial,radial_continuous⟩)
    (fun j v hv => by change a j (radial ⟨v.val,hv⟩) = a j v; rw [radial_edge])

theorem retractP_incl (x y : X) : retractP a x (inclP a y) = y := rfl

theorem retractP_cell (x : X) (j : J) (v : PunctureDisk d) :
    retractP a x (cellP a j v) = a j (radial v) := by simp [retractP]

noncomputable def radialPath (v : PunctureDisk d) (t : I) : Disk d :=
  ⟨(1 - (t : ℝ)) • v.val.val + (t : ℝ) • (radial v).val.val,
    (convex_closedBall (0 : E d) 1) v.val.property (radial v).val.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

theorem radialPath_continuous :
    Continuous (fun p : PunctureDisk d × I => radialPath p.1 p.2) := by
  let c : PunctureDisk d × I → ℝ := fun p => p.2.val
  have hc : Continuous c := continuous_subtype_val.comp continuous_snd
  have h₀ : Continuous (fun p : PunctureDisk d × I => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have h₁ : Continuous (fun p : PunctureDisk d × I => (radial p.1).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (radial_continuous.comp continuous_fst))
  exact (((continuous_const.sub hc).smul h₀).add (hc.smul h₁)).subtype_mk _

@[simp] theorem radialPath_zero (v : PunctureDisk d) : radialPath v 0 = v.val := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • v.val.val + (0 : ℝ) • (radial v).val.val = v.val.val
  simp

@[simp] theorem radialPath_one (v : PunctureDisk d) : radialPath v 1 = (radial v).val := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • v.val.val + (1 : ℝ) • (radial v).val.val = (radial v).val.val
  simp

@[simp] theorem radialPath_edge (v : Edge d) (hv : v.val.val ≠ 0) (t : I) :
    radialPath ⟨v.val,hv⟩ t = v.val := by
  apply Subtype.ext
  change (1 - (t : ℝ)) • v.val.val + (t : ℝ) • (radial ⟨v.val,hv⟩).val.val = v.val.val
  rw [radial_edge, ← add_smul, sub_add_cancel, one_smul]

noncomputable def retractHomotopy (x : X) : C(I × ↥(punctured a),Space a) := by
  let g : C(X,C(I,Space a)) := ContinuousMap.curry
    ⟨fun p : X × I => incl a p.1, (incl a).continuous.comp continuous_fst⟩
  let b (j : J) : C(PunctureDisk d,C(I,Space a)) := ContinuousMap.curry
    ⟨fun p => cell a j (radialPath p.1 p.2), (cell a j).continuous.comp radialPath_continuous⟩
  have h (j : J) (v : Edge d) (hv : v.val.val ≠ 0) : b j ⟨v.val,hv⟩ = g (a j v) := by
    ext t
    change cell a j (radialPath ⟨v.val,hv⟩ t) = incl a (a j v)
    rw [radialPath_edge, cell_edge]
  let F := liftP a (ContinuousMap.const _ (incl a x)) g b h
  exact ⟨fun p => F p.2 p.1, continuous_eval.comp ((F.continuous.comp continuous_snd).prodMk continuous_fst)⟩

@[simp] theorem retractHomotopy_incl (x y : X) (t : I) :
    retractHomotopy a x (t,inclP a y) = incl a y := rfl

@[simp] theorem retractHomotopy_cell (x : X) (j : J) (v : PunctureDisk d) (t : I) :
    retractHomotopy a x (t,cellP a j v) = cell a j (radialPath v t) := by
  change (liftP a (Y := C(I,Space a)) _ _ _ _ (cellP a j v)) t = _
  rw [liftP_cell]
  rfl

theorem punctured_cases (w : ↥(punctured a)) :
    (∃ x, inclP a x = w) ∨ ∃ j v, cellP a j v = w := by
  rcases cases_space a w.val with ⟨x,hx⟩ | ⟨j,v,_,hv⟩
  · exact Or.inl ⟨x,Subtype.ext hx⟩
  · have h : v.val ≠ 0 := (cell_mem_punctured_iff a j v).mp (hv.symm ▸ w.property)
    exact Or.inr ⟨j,⟨v,h⟩,Subtype.ext hv⟩

theorem retractHomotopy_zero (x : X) (w : ↥(punctured a)) :
    retractHomotopy a x (0,w) = w.val := by
  rcases punctured_cases a w with ⟨y,rfl⟩ | ⟨j,v,rfl⟩
  · rfl
  · change retractHomotopy a x (0,cellP a j v) = cell a j v.val
    rw [retractHomotopy_cell, radialPath_zero]

theorem retractHomotopy_one (x : X) (w : ↥(punctured a)) :
    retractHomotopy a x (1,w) = incl a (retractP a x w) := by
  rcases punctured_cases a w with ⟨y,rfl⟩ | ⟨j,v,rfl⟩
  · rfl
  · rw [retractP_cell, retractHomotopy_cell, radialPath_one, cell_edge]

theorem push {m : ℕ} (hmd : m < d) (e : C(Z,E m)) (r : C(E m,Z))
    (hre : ∀ z, r (e z) = z) (f : C(Z,Space a)) (x : X) :
    ∃ g : C(Z,X), ∃ H : f.Homotopy ((incl a).comp g),
      ∀ t z, f z ∈ range (incl a) → H (t,z) = f z := by
  obtain ⟨A,hA₀,hA₁,hAf⟩ := avoid a hmd e r hre f
  let h : C(Z,↥(punctured a)) :=
    ⟨fun z => ⟨A (1,z),hA₁ z⟩,
      (A.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let F : C(Z,Space a) := ⟨fun z => (h z).val, continuous_subtype_val.comp h.continuous⟩
  let g := (retractP a x).comp h
  have hh (z : Z) (hz : f z ∈ range (incl a)) : ∃ y, f z = incl a y ∧ h z = inclP a y := by
    obtain ⟨y,hy⟩ := hz
    exact ⟨y,hy.symm, Subtype.ext ((hAf 1 z ⟨y,hy⟩).trans hy.symm)⟩
  let H₀ : f.Homotopy F := {
    toFun := A
    continuous_toFun := A.continuous
    map_zero_left := hA₀
    map_one_left := fun _ => rfl }
  let H₁ : F.Homotopy ((incl a).comp g) := {
    toFun := fun p => retractHomotopy a x (p.1, h p.2)
    continuous_toFun := (retractHomotopy a x).continuous.comp
      (continuous_fst.prodMk (h.continuous.comp continuous_snd))
    map_zero_left := fun z => retractHomotopy_zero a x (h z)
    map_one_left := fun z => retractHomotopy_one a x (h z) }
  refine ⟨g,H₀.trans H₁,?_⟩
  intro t z hz
  obtain ⟨y,hy,hy'⟩ := hh z hz
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hAf _ _ hz
  · change retractHomotopy a x (_, h z) = f z
    rw [hy', retractHomotopy_incl, hy]

open scoped unitInterval

def clampI (x : ℝ) : I :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampI_continuous : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp] theorem clampI_coe (x : I) : clampI x.val = x := by
  apply Subtype.ext
  change max 0 (min 1 x.val) = x.val
  rw [min_eq_right x.property.2, max_eq_right x.property.1]

def cubeE (n : ℕ) : C(I^Fin n,E n) :=
  ⟨fun v i => (v i : ℝ), continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩

def clampCube (n : ℕ) : C(E n,I^Fin n) :=
  ⟨fun v i => clampI (v i), continuous_pi fun i => clampI_continuous.comp (continuous_apply i)⟩

theorem clampCube_cubeE (n : ℕ) (v : I^Fin n) : clampCube n (cubeE n v) = v := by
  funext i
  exact clampI_coe (v i)

def cylinderE (n : ℕ) : C(I × (I^Fin n),E (n+1)) :=
  ⟨fun p => Fin.cons p.1.val (cubeE n p.2),
    Continuous.finCons (A := fun _ : Fin (n+1) => ℝ)
      (continuous_subtype_val.comp continuous_fst) ((cubeE n).continuous.comp continuous_snd)⟩

def clampCylinder (n : ℕ) : C(E (n+1), I × (I^Fin n)) :=
  ⟨fun v => (clampI (v 0),fun i => clampI (v i.succ)),
    (clampI_continuous.comp (continuous_apply _)).prodMk
      (continuous_pi fun i => clampI_continuous.comp (continuous_apply _))⟩

theorem clampCylinder_cylinderE (n : ℕ) (p : I × (I^Fin n)) :
    clampCylinder n (cylinderE n p) = p := by
  apply Prod.ext
  · change clampI p.1.val = p.1
    exact clampI_coe _
  · funext i
    change clampI ((p.2 i).val) = p.2 i
    exact clampI_coe _

def inclLoop {n : ℕ} {x : X} (f : ↥(GenLoop (Fin n) X x)) :
    ↥(GenLoop (Fin n) (Space a) (incl a x)) :=
  ⟨(incl a).comp f.val, fun v hv => congrArg (incl a) (GenLoop.boundary f v hv)⟩

theorem inclLoop_homotopic {n : ℕ} {x : X} {f g : ↥(GenLoop (Fin n) X x)}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (inclLoop a f) (inclLoop a g) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun p => incl a (H p)
    continuous_toFun := (incl a).continuous.comp H.continuous
    map_zero_left := fun z => congrArg (incl a) (H.map_zero_left z)
    map_one_left := fun z => congrArg (incl a) (H.map_one_left z)
    prop' := fun t z hz => congrArg (incl a) (H.prop' t z hz) }⟩

def inclPi (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n (Space a) (incl a x) :=
  Quotient.map (inclLoop a) (fun _ _ h => inclLoop_homotopic a h)

theorem inclPi_surjective {n : ℕ} (hnd : n < d) (x : X) :
    Function.Surjective (inclPi a n x) := by
  intro v
  obtain ⟨f,rfl⟩ := Quotient.exists_rep v
  obtain ⟨g,H,hH⟩ := push a hnd (cubeE n) (clampCube n) (clampCube_cubeE n) f.val x
  have hgb (z : I^Fin n) (hz : z ∈ Cube.boundary (Fin n)) : g z = x := by
    apply incl_injective a
    exact (H.map_one_left z).symm.trans
      ((hH 1 z ⟨x,(GenLoop.boundary f z hz).symm⟩).trans (GenLoop.boundary f z hz))
  let q : ↥(GenLoop (Fin n) X x) := ⟨g,hgb⟩
  refine ⟨Quotient.mk _ q, Quotient.sound ?_⟩
  change GenLoop.Homotopic (inclLoop a q) f
  exact ⟨{ H.symm with
    prop' := fun t z hz => (hH (unitInterval.symm t) z
      ⟨x,(GenLoop.boundary f z hz).symm⟩).trans
      ((GenLoop.boundary f z hz).trans (congrArg (incl a) (hgb z hz)).symm) }⟩

theorem inclPi_injective {n : ℕ} (hnd : n+1 < d) (x : X) :
    Function.Injective (inclPi a n x) := by
  intro u v huv
  obtain ⟨f,rfl⟩ := Quotient.exists_rep u
  obtain ⟨g,rfl⟩ := Quotient.exists_rep v
  obtain ⟨H⟩ : GenLoop.Homotopic (inclLoop a f) (inclLoop a g) := Quotient.exact huv
  let F : C(I × (I^Fin n),Space a) := ⟨H,H.continuous⟩
  obtain ⟨q,A,hA⟩ := push a hnd (cylinderE n) (clampCylinder n)
    (clampCylinder_cylinderE n) F x
  have hq (p : I × (I^Fin n)) (y : X) (hy : F p = incl a y) : q p = y := by
    apply incl_injective a
    exact (A.map_one_left p).symm.trans ((hA 1 p ⟨y,hy.symm⟩).trans hy)
  apply Quotient.sound
  exact ⟨{
    toFun := q
    continuous_toFun := q.continuous
    map_zero_left := fun z => hq (0,z) (f z) (H.map_zero_left z)
    map_one_left := fun z => hq (1,z) (g z) (H.map_one_left z)
    prop' := fun t z hz => hq (t,z) (f z) (H.prop' t z hz) }⟩

section KillLoops

variable {n : ℕ} (x : X)

noncomputable def tailCube : C(E (n+1),I^Fin n) :=
  ⟨fun v i => clampI ((v i.succ + 1) / 2), continuous_pi fun i =>
    clampI_continuous.comp (((continuous_apply _).add continuous_const).div_const _)⟩

theorem tailCube_val (v : Disk (n+1)) (i : Fin n) :
    ((tailCube (n := n) v.val i : I) : ℝ) = (v.val i.succ + 1) / 2 := by
  have hv := (closedBall_pi (0 : E (n+1)) (show (0 : ℝ) ≤ 1 by norm_num)).subset v.property
  have h := hv i.succ (mem_univ _)
  change dist (v.val i.succ) 0 ≤ 1 at h
  rw [Real.dist_eq, sub_zero, abs_le] at h
  change max 0 (min 1 ((v.val i.succ + 1) / 2)) = _
  rw [min_eq_right (by linarith [h.2] : (v.val i.succ + 1) / 2 ≤ 1),
    max_eq_right (by linarith [h.1] : 0 ≤ (v.val i.succ + 1) / 2)]

def bottomFace : Set (Edge (n+1)) := {v | v.val.val 0 = -1}
def otherFaces : Set (Edge (n+1)) := {v |
  v.val.val 0 = 1 ∨ tailCube v.val.val ∈ Cube.boundary (Fin n)}

theorem bottomFace_closed : IsClosed (bottomFace (n := n)) :=
  isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
    continuous_const

theorem boundary_closed (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have h : Cube.boundary (Fin n) = ⋃ i : Fin n, (fun v : I^Fin n => v i) ⁻¹' ({0,1} : Set I) := by
    ext v
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite (fun i =>
    ((Set.finite_singleton (1 : I)).insert 0).isClosed.preimage (continuous_apply i))

theorem otherFaces_closed : IsClosed (otherFaces (n := n)) :=
  (isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
    continuous_const).union ((boundary_closed n).preimage
      (tailCube.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem face_cover : bottomFace (n := n) ∪ otherFaces = univ := by
  apply eq_univ_of_forall
  intro v
  have hv : v.val.val ∈ sphere (0 : E (n+1)) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact v.property
  rw [sphere_pi _ (Or.inl zero_lt_one)] at hv
  obtain ⟨i, hi⟩ := mem_iUnion.mp hv.1
  change dist (v.val.val i) 0 = 1 at hi
  rw [Real.dist_eq, sub_zero, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hi
  refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
  · rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · refine Or.inr (Or.inr ⟨j, ?_⟩)
    rcases h with h | h
    · refine Or.inr (Subtype.ext ?_)
      rw [tailCube_val, h]
      norm_num
    · refine Or.inl (Subtype.ext ?_)
      rw [tailCube_val, h]
      norm_num

noncomputable def attachLoop (f : ↥(GenLoop (Fin n) X x)) : C(Edge (n+1),X) := by
  classical
  let F : Edge (n+1) → X := fun v => f (tailCube v.val.val)
  let G : Edge (n+1) → X := bottomFace.piecewise F (fun _ => x)
  have hF : Continuous F :=
    f.val.continuous.comp (tailCube.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hu : Set.EqOn F G bottomFace := fun v hv => (Set.piecewise_eq_of_mem _ _ _ hv).symm
  have hv : Set.EqOn (fun _ => x) G otherFaces := by
    intro v hv
    change x = bottomFace.piecewise F (fun _ => x) v
    by_cases h : v ∈ bottomFace
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      change v.val.val 0 = -1 at h
      rcases hv with hv | hv
      · change v.val.val 0 = 1 at hv
        linarith
      · exact (GenLoop.boundary f _ hv).symm
    · exact (Set.piecewise_eq_of_notMem bottomFace F (fun _ => x) h).symm
  have hg := (hF.continuousOn.congr (fun _ hw => (hu hw).symm)).union_of_isClosed
    (continuous_const.continuousOn.congr (fun _ hw => (hv hw).symm))
    bottomFace_closed otherFaces_closed
  rw [face_cover, continuousOn_univ] at hg
  exact ⟨G,hg⟩

theorem attachLoop_bottom (f : ↥(GenLoop (Fin n) X x)) (v : Edge (n+1))
    (h : v ∈ bottomFace) : attachLoop x f v = f (tailCube v.val.val) := by
  classical
  change bottomFace.piecewise (fun w => f (tailCube w.val.val)) (fun _ => x) v = _
  exact Set.piecewise_eq_of_mem _ _ _ h

theorem attachLoop_other (f : ↥(GenLoop (Fin n) X x)) (v : Edge (n+1))
    (h : v ∈ otherFaces) : attachLoop x f v = x := by
  classical
  by_cases hb : v ∈ bottomFace
  · rw [attachLoop_bottom x f v hb]
    change v.val.val 0 = -1 at hb
    rcases h with h | h
    · change v.val.val 0 = 1 at h
      linarith
    · exact GenLoop.boundary f _ h
  · change bottomFace.piecewise (fun w => f (tailCube w.val.val)) (fun _ => x) v = _
    exact Set.piecewise_eq_of_notMem _ _ _ hb

def cylinderDisk (n : ℕ) : C(I × (I^Fin n),Disk (n+1)) := by
  let V (p : I × (I^Fin n)) : E (n+1) := fun i => 2 * cylinderE n p i - 1
  have hV : Continuous V := continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply i).comp (cylinderE n).continuous)).sub continuous_const
  have hr (p : I × (I^Fin n)) (i : Fin (n+1)) :
      cylinderE n p i ∈ Icc (0 : ℝ) 1 :=
    Fin.cases p.1.property (fun j => (p.2 j).property) i
  have hd (p : I × (I^Fin n)) : V p ∈ closedBall 0 1 := by
    rw [closedBall_pi _ zero_le_one]
    intro i _
    change dist (2 * cylinderE n p i - 1) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_le]
    exact ⟨by linarith [(hr p i).1],by linarith [(hr p i).2]⟩
  exact ⟨fun p => ⟨V p,hd p⟩, hV.subtype_mk hd⟩

theorem cylinderDisk_norm_one (p : I × (I^Fin n)) (i : Fin (n+1))
    (hi : cylinderE n p i = 0 ∨ cylinderE n p i = 1) :
    ‖(cylinderDisk n p).val‖ = 1 := by
  have h : (cylinderDisk n p).val ∈ sphere (0 : E (n+1)) 1 := by
    rw [sphere_pi _ (Or.inl zero_lt_one)]
    refine ⟨mem_iUnion.mpr ⟨i,?_⟩,(cylinderDisk n p).property⟩
    change dist (2 * cylinderE n p i - 1) 0 = 1
    rw [Real.dist_eq,sub_zero]
    rcases hi with hi | hi <;> rw [hi] <;> norm_num
  simpa only [mem_sphere, dist_zero_right] using h

theorem tailCube_cylinderDisk (p : I × (I^Fin n)) :
    tailCube (cylinderDisk n p).val = p.2 := by
  funext i
  apply Subtype.ext
  rw [tailCube_val]
  change (2 * (p.2 i : ℝ) - 1 + 1) / 2 = (p.2 i : ℝ)
  ring

theorem image_null (f : ↥(GenLoop (Fin n) X x)) :
    GenLoop.Homotopic (inclLoop (attachLoop (n := n) x) f) GenLoop.const := by
  let a := attachLoop (n := n) x
  refine ⟨{
    toFun := (cell a f).comp (cylinderDisk n)
    continuous_toFun := ((cell a f).comp (cylinderDisk n)).continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    let v : Edge (n+1) := ⟨cylinderDisk n (0,z),cylinderDisk_norm_one (0,z) 0 (Or.inl rfl)⟩
    change cell a f v.val = incl a (f z)
    rw [cell_edge, attachLoop_bottom x f v (by change 2 * (0 : ℝ) - 1 = -1; norm_num)]
    rw [show tailCube v.val.val = z from tailCube_cylinderDisk (0,z)]
  · intro z
    let v : Edge (n+1) := ⟨cylinderDisk n (1,z),cylinderDisk_norm_one (1,z) 0 (Or.inr rfl)⟩
    change cell a f v.val = incl a x
    rw [cell_edge, attachLoop_other x f v]
    exact Or.inl (by change 2 * (1 : ℝ) - 1 = 1; norm_num)
  · rintro t z ⟨i,hi⟩
    have h : cylinderE n (t,z) i.succ = 0 ∨ cylinderE n (t,z) i.succ = 1 :=
      hi.imp (congrArg Subtype.val) (congrArg Subtype.val)
    let v : Edge (n+1) := ⟨cylinderDisk n (t,z),cylinderDisk_norm_one (t,z) i.succ h⟩
    change cell a f v.val = incl a (f z)
    rw [cell_edge, attachLoop_other x f v]
    · exact congrArg (incl a) (GenLoop.boundary f z ⟨i,hi⟩).symm
    · exact Or.inr ((tailCube_cylinderDisk (t,z)).symm ▸ ⟨i,hi⟩)

theorem killedPi : Subsingleton (HomotopyGroup.Pi n
    (Space (attachLoop (n := n) x)) (incl (attachLoop (n := n) x) x)) := by
  constructor
  intro b c
  obtain ⟨p,rfl⟩ := inclPi_surjective (attachLoop x) (Nat.lt_succ_self n) x b
  obtain ⟨q,rfl⟩ := inclPi_surjective (attachLoop x) (Nat.lt_succ_self n) x c
  obtain ⟨f,rfl⟩ := Quotient.exists_rep p
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound ((image_null x f).trans (image_null x g).symm)

end KillLoops

section Separation

open scoped Classical

theorem real_extend (g : C(X,ℝ)) : ∃ G : C(Space a,ℝ), ∀ x, G (incl a x) = g x := by
  have he : IsClosedEmbedding (Subtype.val : Edge d → Disk d) :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isClosedEmbedding_subtypeVal
  choose b hb using fun j => (g.comp (a j)).exists_extension he
  have h (j : J) (v : Edge d) : b j v.val = g (a j v) :=
    DFunLike.congr_fun (hb j) v
  exact ⟨lift a g b h, fun _ => rfl⟩

noncomputable def weighted {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : J) (g : C(Disk d,Y)) : C(Space a,Y) := by
  classical
  let b (k : J) : C(Disk d,Y) := if k = j then
      ⟨fun v => (1 - ‖v.val‖) • g v,
        (continuous_const.sub continuous_subtype_val.norm).smul g.continuous⟩
    else ContinuousMap.const _ 0
  refine lift a (ContinuousMap.const _ 0) b (fun k v => ?_)
  by_cases h : k = j <;> simp [b,h,v.property]

@[simp] theorem weighted_incl {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : J) (g : C(Disk d,Y)) (x : X) : weighted a j g (incl a x) = 0 := rfl

theorem weighted_cell {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j k : J) (g : C(Disk d,Y)) (v : Disk d) :
    weighted a j g (cell a k v) = if k = j then (1 - ‖v.val‖) • g v else 0 := by
  classical
  by_cases h : k = j <;> simp [weighted,h]

theorem separates (hX : ∀ x y : X, x ≠ y → ∃ g : C(X,ℝ), g x ≠ g y)
    {x y : Space a} (hxy : x ≠ y) : ∃ g : C(Space a,ℝ), g x ≠ g y := by
  classical
  have hNew (j : J) (v : Disk d) (hv : ‖v.val‖ < 1) (x₀ : X) :
      ∃ g : C(Space a,ℝ), g (cell a j v) ≠ g (incl a x₀) := by
    refine ⟨weighted a j (ContinuousMap.const _ 1), ?_⟩
    rw [weighted_incl, weighted_cell, if_pos rfl]
    simpa using (sub_pos.mpr hv).ne'
  rcases cases_space a x with ⟨x₀,rfl⟩ | ⟨j,v,hv,rfl⟩
  · rcases cases_space a y with ⟨y₀,rfl⟩ | ⟨k,w,hw,rfl⟩
    · obtain ⟨g,hg⟩ := hX x₀ y₀ (ne_of_apply_ne (incl a) hxy)
      obtain ⟨G,hG⟩ := real_extend a g
      exact ⟨G,by simpa only [hG] using hg⟩
    · obtain ⟨g,hg⟩ := hNew k w hw x₀
      exact ⟨g,hg.symm⟩
  · rcases cases_space a y with ⟨y₀,rfl⟩ | ⟨k,w,hw,rfl⟩
    · exact hNew j v hv y₀
    · by_cases hjk : k = j
      · subst k
        by_cases he : ‖v.val‖ = ‖w.val‖
        · have hn : v.val ≠ w.val := fun h => hxy (congrArg (cell a j) (Subtype.ext h))
          obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ w.val i := by
            by_contra! h
            exact hn (funext h)
          refine ⟨weighted a j ⟨fun p => p.val i,(continuous_apply i).comp continuous_subtype_val⟩,?_⟩
          rw [weighted_cell,weighted_cell,if_pos rfl,if_pos rfl]
          change (1 - ‖v.val‖) * v.val i ≠ (1 - ‖w.val‖) * w.val i
          rw [← he]
          exact fun h => hi (mul_left_cancel₀ (sub_pos.mpr hv).ne' h)
        · refine ⟨weighted a j (ContinuousMap.const _ 1),?_⟩
          simp only [weighted_cell, if_pos rfl, if_true, ContinuousMap.const_apply, smul_eq_mul, mul_one]
          exact fun h => he (by linarith)
      · refine ⟨weighted a j (ContinuousMap.const _ 1),?_⟩
        rw [weighted_cell,weighted_cell,if_pos rfl,if_neg hjk]
        simpa using (sub_pos.mpr hv).ne'

theorem hausdorff_of_separates {Y : Type*} [TopologicalSpace Y]
    (hY : ∀ x y : Y, x ≠ y → ∃ g : C(Y,ℝ), g x ≠ g y) : T2Space Y := by
  let G (x : Y) (g : C(Y,ℝ)) : ℝ := g x
  have hinj : Function.Injective G := by
    intro x y h
    by_contra hxy
    obtain ⟨g,hg⟩ := hY x y hxy
    exact hg (congrFun h g)
  exact T2Space.of_injective_continuous hinj (continuous_pi (fun g => g.continuous))

theorem pathConnected [PathConnectedSpace X] (z : Edge d) :
    PathConnectedSpace (Space a) := by
  letI : PathConnectedSpace (Disk d) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : E d) 1).isPathConnected ⟨0,mem_closedBall_self zero_le_one⟩)
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  have P (p : Space a) : Joined p (incl a x₀) := by
    rcases cases_space a p with ⟨x,rfl⟩ | ⟨j,v,_,rfl⟩
    · exact (PathConnectedSpace.joined x x₀).map (incl a).continuous
    · have h := (PathConnectedSpace.joined v z.val).map (cell a j).continuous
      rw [cell_edge] at h
      exact h.trans ((PathConnectedSpace.joined (a j z) x₀).map (incl a).continuous)
  exact ⟨⟨incl a x₀⟩,fun p q => (P p).trans (P q).symm⟩

end Separation

end DiskAttachment

open Set Topology
open scoped unitInterval Topology

namespace ClosedTower

section
variable (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)]
variable (f : (i j : ℕ) → i ≤ j → C(X i,X j))
variable (h₀ : ∀ i (x : X i), f i i le_rfl x = x)
variable (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
  f j k hjk (f i j hij x) = f i k (hij.trans hjk) x)

def Rel (s t : Σ i, X i) : Prop :=
  ∃ k, ∃ hs : s.1 ≤ k, ∃ ht : t.1 ≤ k, f s.1 k hs s.2 = f t.1 k ht t.2

-- The quotient identifies two representatives once their images agree at a common stage.
abbrev Limit := Quot (Rel X f)

def inc (i : ℕ) : C(X i,Limit X f) :=
  ⟨fun x => Quot.mk _ ⟨i,x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

include h₀ in
theorem inc_comp {i j : ℕ} (hij : i ≤ j) (x : X i) :
    inc X f j (f i j hij x) = inc X f i x :=
  Quot.sound ⟨j,le_rfl,hij,h₀ j _⟩

include h₀ in
theorem inc_range_mono : Monotone (fun i => range (inc X f i)) := by
  intro i j hij p hp
  obtain ⟨x,rfl⟩ := hp
  exact ⟨f i j hij x,inc_comp X f h₀ hij x⟩

theorem exists_stage (p : Limit X f) : ∃ i, p ∈ range (inc X f i) := by
  induction p using Quot.ind with
  | _ s => exact ⟨s.1,s.2,rfl⟩

theorem isOpen_iff (V : Set (Limit X f)) :
    IsOpen V ↔ ∀ i, IsOpen (inc X f i ⁻¹' V) := by
  have hQ : IsQuotientMap (Quot.mk (Rel X f)) := isQuotientMap_quot_mk
  change @IsOpen (Quot (Rel X f)) _ V ↔ _
  rw [← hQ.isOpen_preimage, isOpen_sigma_iff]
  rfl

theorem isClosed_iff (V : Set (Limit X f)) :
    IsClosed V ↔ ∀ i, IsClosed (inc X f i ⁻¹' V) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

def relSetoid : Setoid (Σ i, X i) where
  r := Rel X f
  iseqv := {
    refl := fun s => ⟨s.1,le_rfl,le_rfl,rfl⟩
    symm := fun ⟨k,hs,ht,h⟩ => ⟨k,ht,hs,h.symm⟩
    trans := by
      intro s t w
      rintro ⟨i,hs,ht,hst⟩ ⟨j,ht',hw,htw⟩
      let k := max i j
      have hik : i ≤ k := le_max_left _ _
      have hjk : j ≤ k := le_max_right _ _
      refine ⟨k,hs.trans hik,hw.trans hjk,?_⟩
      rw [← hcomp s.1 i k hs hik, hst, hcomp t.1 i k ht hik,
        ← hcomp t.1 j k ht' hjk, htw, hcomp] }

include hcomp in
theorem inc_eq_iff (i j : ℕ) (x : X i) (y : X j) :
    inc X f i x = inc X f j y ↔ Rel X f ⟨i,x⟩ ⟨j,y⟩ := by
  change Quotient.mk (relSetoid X f hcomp) ⟨i,x⟩ = Quotient.mk _ ⟨j,y⟩ ↔ _
  exact Quotient.eq

variable (hemb : ∀ i j h, IsClosedEmbedding (f i j h))

include hcomp hemb in
theorem inc_injective (i : ℕ) : Function.Injective (inc X f i) := by
  intro x y h
  obtain ⟨k,hik,_,hk⟩ := (inc_eq_iff X f hcomp i i x y).mp h
  exact (hemb i k hik).injective hk

include h₀ hcomp hemb in
theorem inc_isClosedMap (i : ℕ) : IsClosedMap (inc X f i) := by
  intro V hV
  apply (isClosed_iff X f _).mpr
  intro j
  rcases le_total i j with hij | hji
  · have he : inc X f j ⁻¹' (inc X f i '' V) = f i j hij '' V := by
      ext y
      constructor
      · rintro ⟨x,hx,hxy⟩
        exact ⟨x,hx,inc_injective X f hcomp hemb j
          ((inc_comp X f h₀ hij x).trans hxy)⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(inc_comp X f h₀ hij x).symm⟩
    rw [he]
    exact (hemb i j hij).isClosedMap _ hV
  · have he : inc X f j ⁻¹' (inc X f i '' V) = f j i hji ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨x,hx,hxy⟩
        change f j i hji y ∈ V
        rwa [← inc_injective X f hcomp hemb i (hxy.trans (inc_comp X f h₀ hji y).symm)]
      · exact fun hy => ⟨f j i hji y,hy,inc_comp X f h₀ hji y⟩
    rw [he]
    exact hV.preimage (f j i hji).continuous

include h₀ hcomp hemb in
theorem inc_isClosedEmbedding (i : ℕ) : IsClosedEmbedding (inc X f i) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (inc X f i).continuous
    (inc_injective X f hcomp hemb i) (inc_isClosedMap X f h₀ hcomp hemb i)

def lift {Y : Type*} [TopologicalSpace Y] (g : ∀ i, C(X i,Y))
    (hg : ∀ i j h (x : X i), g j (f i j h x) = g i x) :
    C(Limit X f,Y) := by
  let G (s : Σ i, X i) : Y := g s.1 s.2
  have hG : Continuous G := continuous_sigma_iff.mpr (fun i => (g i).continuous)
  have hq : ∀ s t, Rel X f s t → G s = G t := by
    rintro s t ⟨k,hs,ht,h⟩
    exact (hg _ _ hs _).symm.trans ((congrArg (g k) h).trans (hg _ _ ht _))
  exact ⟨Quot.lift G hq, continuous_quot_lift hq hG⟩

@[simp] theorem lift_apply {Y : Type*} [TopologicalSpace Y] (g : ∀ i, C(X i,Y))
    (hg : ∀ i j h (x : X i), g j (f i j h x) = g i x) (i : ℕ) (x : X i) :
    lift X f g hg (inc X f i x) = g i x := rfl

include h₀ in
theorem finite_bounded {S : Set (Limit X f)} (hS : S.Finite) :
    ∃ n, S ⊆ range (inc X f n) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert p S hp hfin ih =>
    obtain ⟨i,hi⟩ := exists_stage X f p
    obtain ⟨j,hj⟩ := ih
    refine ⟨max i j,?_⟩
    rintro y (rfl | hy)
    · exact inc_range_mono X f h₀ (le_max_left _ _) hi
    · exact inc_range_mono X f h₀ (le_max_right _ _) (hj hy)

include h₀ hcomp hemb in
theorem compact_bounded [∀ i, T1Space (X i)]
    {S : Set (Limit X f)} (hS : IsCompact S) :
    ∃ n, S ⊆ range (inc X f n) := by
  classical
  by_contra hh
  have he (n : ℕ) : ∃ y, y ∈ S ∧ y ∉ range (inc X f n) :=
    not_subset.mp (fun hn => hh ⟨n,hn⟩)
  choose x hx hxn using he
  let T := range x
  have hclosed (R : Set (Limit X f)) (hR : R ⊆ T) : IsClosed R := by
    apply (isClosed_iff X f _).2
    intro n
    have hpre (m : ℕ) : (inc X f n ⁻¹' {x m}).Finite :=
      (finite_singleton _).preimage (inc_injective X f hcomp hemb n).injOn
    apply Set.Finite.isClosed
    refine (Set.Finite.biUnion (Finset.range n).finite_toSet (fun m _ => hpre m)).subset ?_
    intro y hy
    obtain ⟨m,hm⟩ := hR hy
    have hmn : m < n := by
      by_contra! hnm
      exact hxn m (hm ▸ inc_range_mono X f h₀ hnm (mem_range_self y))
    exact mem_iUnion₂.mpr ⟨m,by simpa using hmn,hm.symm⟩
  have hTD : IsDiscrete T := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_forall_isOpen]
    intro V
    let R := Subtype.val '' Vᶜ
    have hRC := hclosed R (by rintro _ ⟨p,_,rfl⟩; exact p.property)
    have he : V = Subtype.val ⁻¹' Rᶜ := by
      rw [preimage_compl, preimage_image_eq _ Subtype.val_injective, compl_compl]
    rw [he]
    exact hRC.isOpen_compl.preimage continuous_subtype_val
  have hTC : IsCompact T := hS.of_isClosed_subset (hclosed T Subset.rfl) (range_subset_iff.mpr hx)
  obtain ⟨n,hn⟩ := finite_bounded X f h₀ (hTC.finite hTD)
  exact hxn n (hn (mem_range_self n))

include h₀ hcomp hemb in
theorem factor [∀ i, T1Space (X i)] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g : C(Z,Limit X f)) (N : ℕ) :
    ∃ n ≥ N, ∃ q : C(Z,X n), (inc X f n).comp q = g := by
  classical
  obtain ⟨n₀,hn₀⟩ := compact_bounded X f h₀ hcomp hemb (isCompact_range g.continuous)
  let n := max N n₀
  have hn : ∀ z, ∃ y, inc X f n y = g z := fun z =>
    inc_range_mono X f h₀ (le_max_right N n₀) (hn₀ (mem_range_self z))
  choose q hq using hn
  have H : IsEmbedding (inc X f n) := (inc_isClosedEmbedding X f h₀ hcomp hemb n).isEmbedding
  have hqc : Continuous q := H.continuous_iff.mpr (g.continuous.congr fun z => (hq z).symm)
  exact ⟨n,le_max_left _ _,⟨q,hqc⟩,ContinuousMap.ext hq⟩

variable (b : ∀ i, X i)
variable (hb : ∀ i j h, f i j h (b i) = b j)

def base : Limit X f := inc X f 0 (b 0)

include h₀ hb in
theorem inc_base (i : ℕ) : inc X f i (b i) = base X f b := by
  rw [← hb 0 i (Nat.zero_le i), inc_comp X f h₀]
  rfl

include h₀ hb in
theorem pathConnected [∀ i, PathConnectedSpace (X i)] : PathConnectedSpace (Limit X f) := by
  have P (x : Limit X f) : Joined x (base X f b) := by
    obtain ⟨i,y,rfl⟩ := exists_stage X f x
    rw [← inc_base X f h₀ b hb i]
    exact (PathConnectedSpace.joined y (b i)).map (inc X f i).continuous
  exact ⟨⟨base X f b⟩,fun x y => (P x).trans (P y).symm⟩

def mapLoop {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y : Y} {z : Z} (c : C(Y,Z)) (hc : c y = z) (m : ℕ)
    (p : ↥(GenLoop (Fin m) Y y)) : ↥(GenLoop (Fin m) Z z) :=
  ⟨c.comp p.val,fun u hu => (congrArg c (GenLoop.boundary p u hu)).trans hc⟩

@[simp] theorem mapLoop_const {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y : Y} {z : Z} (c : C(Y,Z)) (hc : c y = z) (m : ℕ) :
    mapLoop c hc m GenLoop.const = GenLoop.const := by
  apply GenLoop.ext
  intro u
  exact hc

theorem mapLoop_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y : Y} {z : Z} (c : C(Y,Z)) (hc : c y = z) (m : ℕ)
    {p q : ↥(GenLoop (Fin m) Y y)} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (mapLoop c hc m p) (mapLoop c hc m q) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun u => c (H u)
    continuous_toFun := c.continuous.comp H.continuous
    map_zero_left := fun u => congrArg c (H.map_zero_left u)
    map_one_left := fun u => congrArg c (H.map_one_left u)
    prop' := fun t u hu => congrArg c (H.prop' t u hu) }⟩

def mapPi {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y : Y} {z : Z} (c : C(Y,Z)) (hc : c y = z) (m : ℕ) :
    HomotopyGroup.Pi m Y y → HomotopyGroup.Pi m Z z :=
  Quotient.map (mapLoop c hc m) (fun _ _ h => mapLoop_homotopic c hc m h)

include h₀ hcomp hemb hb in
theorem factorLoop [∀ i, T1Space (X i)] (m N : ℕ)
    (p : ↥(GenLoop (Fin m) (Limit X f) (base X f b))) :
    ∃ i ≥ N, ∃ q : ↥(GenLoop (Fin m) (X i) (b i)),
      mapLoop (inc X f i) (inc_base X f h₀ b hb i) m q = p := by
  obtain ⟨i,hi,q,hq⟩ := factor X f h₀ hcomp hemb p.val N
  have hq' (u : I^Fin m) : inc X f i (q u) = p u := DFunLike.congr_fun hq u
  have hbound (u : I^Fin m) (hu : u ∈ Cube.boundary (Fin m)) : q u = b i :=
    inc_injective X f hcomp hemb i
      ((hq' u).trans ((GenLoop.boundary p u hu).trans (inc_base X f h₀ b hb i).symm))
  refine ⟨i,hi,⟨q,hbound⟩,?_⟩
  exact GenLoop.ext _ _ hq'

include h₀ hcomp hemb hb in
theorem subsingletonPi [∀ i, T1Space (X i)] (m N : ℕ)
    (ht : ∀ i ≥ N, Subsingleton (HomotopyGroup.Pi m (X i) (b i))) :
    Subsingleton (HomotopyGroup.Pi m (Limit X f) (base X f b)) := by
  have h (p : ↥(GenLoop (Fin m) (Limit X f) (base X f b))) : GenLoop.Homotopic p GenLoop.const := by
    obtain ⟨i,hi,q,rfl⟩ := factorLoop X f h₀ hcomp hemb b hb m N p
    have hq : GenLoop.Homotopic q GenLoop.const :=
      Quotient.exact ((ht i hi).elim (Quotient.mk _ q) (Quotient.mk _ GenLoop.const))
    simpa only [mapLoop_const] using mapLoop_homotopic (inc X f i) (inc_base X f h₀ b hb i) m hq
  constructor
  intro p q
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  obtain ⟨g',rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound ((h g).trans (h g').symm)

include h₀ hcomp hemb hb in
theorem incPi_surjective [∀ i, T1Space (X i)] (m : ℕ)
    (hs : ∀ i, Function.Surjective (mapPi (f 0 i (Nat.zero_le i)) (hb 0 i (Nat.zero_le i)) m)) :
    Function.Surjective (mapPi (inc X f 0) (inc_base X f h₀ b hb 0) m) := by
  intro q
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  obtain ⟨i,_,p,rfl⟩ := factorLoop X f h₀ hcomp hemb b hb m 0 g
  obtain ⟨s,hs⟩ := hs i (Quotient.mk _ p)
  obtain ⟨r,rfl⟩ := Quotient.exists_rep s
  refine ⟨Quotient.mk _ r, Quotient.sound ?_⟩
  have hh : GenLoop.Homotopic (mapLoop (f 0 i (Nat.zero_le i)) _ m r) p := Quotient.exact hs
  have he : mapLoop (inc X f i) (inc_base X f h₀ b hb i) m
        (mapLoop (f 0 i (Nat.zero_le i)) (hb 0 i (Nat.zero_le i)) m r) =
      mapLoop (inc X f 0) (inc_base X f h₀ b hb 0) m r := by
    apply GenLoop.ext
    intro u
    exact inc_comp X f h₀ (Nat.zero_le i) (r u)
  exact he ▸ mapLoop_homotopic (inc X f i) (inc_base X f h₀ b hb i) m hh

include h₀ hcomp hemb hb in
theorem incPi_injective [∀ i, T1Space (X i)] (m : ℕ)
    (hs : ∀ i, Function.Injective (mapPi (f 0 i (Nat.zero_le i)) (hb 0 i (Nat.zero_le i)) m)) :
    Function.Injective (mapPi (inc X f 0) (inc_base X f h₀ b hb 0) m) := by
  intro p q hpq
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  obtain ⟨g',rfl⟩ := Quotient.exists_rep q
  obtain ⟨H⟩ : GenLoop.Homotopic (mapLoop (inc X f 0) (inc_base X f h₀ b hb 0) m g)
      (mapLoop (inc X f 0) (inc_base X f h₀ b hb 0) m g') := Quotient.exact hpq
  let F : C(I × (I^Fin m),Limit X f) := ⟨H,H.continuous⟩
  obtain ⟨i,_,G,hG⟩ := factor X f h₀ hcomp hemb F 0
  have hg (u : I × (I^Fin m)) (v : X 0) (hv : F u = inc X f 0 v) :
      G u = f 0 i (Nat.zero_le i) v :=
    inc_injective X f hcomp hemb i
      ((DFunLike.congr_fun hG u).trans (hv.trans (inc_comp X f h₀ (Nat.zero_le i) v).symm))
  apply hs i
  exact Quotient.sound ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := fun u => hg (0,u) (g u) (H.map_zero_left u)
    map_one_left := fun u => hg (1,u) (g' u) (H.map_one_left u)
    prop' := fun t u hu => hg (t,u) (g u) (H.prop' t u hu) }⟩

end
end ClosedTower

open Set Topology
open scoped unitInterval Topology

/- Stage i kills the homotopy group in degree i + 4 by attaching cells of
dimension i + 5. Compact maps and homotopies factor through finite stages. -/
namespace KillingTower

open DiskAttachment

structure BasedSpace where
  carrier : Type u
  top : TopologicalSpace carrier
  point : carrier

noncomputable def advance (i : ℕ) (S : BasedSpace.{u}) : BasedSpace.{u} := by
  letI := S.top
  let a := attachLoop (n := i+4) S.point
  exact ⟨Space a,inferInstance,incl a S.point⟩

noncomputable def stage (R : BasedSpace.{u}) : ℕ → BasedSpace.{u}
  | 0 => R
  | i+1 => advance i (stage R i)

abbrev X (R : BasedSpace.{u}) (i : ℕ) := (stage R i).carrier
noncomputable instance (R : BasedSpace.{u}) (i : ℕ) : TopologicalSpace (X R i) := (stage R i).top
noncomputable def base (R : BasedSpace.{u}) (i : ℕ) : X R i := (stage R i).point

noncomputable def step (R : BasedSpace.{u}) (i : ℕ) : C(X R i,X R (i+1)) :=
  incl (attachLoop (n := i+4) (base R i))

theorem step_base (R : BasedSpace.{u}) (i : ℕ) :
    step R i (base R i) = base R (i+1) := rfl

noncomputable def trans (R : BasedSpace.{u}) (i j : ℕ) (h : i ≤ j) :
    C(X R i,X R j) :=
  Nat.leRec (motive := fun k _ => C(X R i,X R k)) (ContinuousMap.id _)
    (fun {k} _ F => (step R k).comp F) h

theorem trans_refl (R : BasedSpace.{u}) (i : ℕ) :
    trans R i i le_rfl = ContinuousMap.id _ :=
  Nat.leRec_self _ _

theorem trans_succ (R : BasedSpace.{u}) {i j : ℕ} (hij : i ≤ j) :
    trans R i (j+1) (hij.trans (Nat.le_succ j)) = (step R j).comp (trans R i j hij) :=
  Nat.leRec_succ _ _ hij

theorem trans_comp (R : BasedSpace.{u}) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
    (v : X R i) : trans R j k hjk (trans R i j hij v) = trans R i k (hij.trans hjk) v := by
  induction hjk using Nat.leRec with
  | refl => rw [trans_refl]; rfl
  | @le_succ_of_le l hjl ih =>
    rw [trans_succ R hjl, trans_succ R (hij.trans hjl)]
    exact congrArg (step R l) ih

theorem trans_base (R : BasedSpace.{u}) (i j : ℕ) (h : i ≤ j) :
    trans R i j h (base R i) = base R j := by
  induction h using Nat.leRec with
  | refl => rw [trans_refl]; rfl
  | @le_succ_of_le l hil ih =>
    rw [trans_succ R hil, ContinuousMap.comp_apply, ih, step_base]

theorem trans_closedEmbedding (R : BasedSpace.{u}) (i j : ℕ) (h : i ≤ j) :
    IsClosedEmbedding (trans R i j h) := by
  induction h using Nat.leRec with
  | refl =>
    rw [trans_refl]
    exact (Homeomorph.refl (X R i)).isClosedEmbedding
  | @le_succ_of_le l hil ih =>
    rw [trans_succ R hil]
    exact (incl_isClosedEmbedding (attachLoop (n := l+4) (base R l))).comp ih

noncomputable def limit (R : BasedSpace.{u}) := ClosedTower.Limit (X R) (trans R)
noncomputable instance (R : BasedSpace.{u}) : TopologicalSpace (limit R) :=
  inferInstanceAs (TopologicalSpace (ClosedTower.Limit (X R) (trans R)))

theorem stage_separates (R : BasedSpace.{u}) (hR : ∀ x y : X R 0, x ≠ y → ∃ g : C(X R 0,ℝ), g x ≠ g y)
    (i : ℕ) : ∀ x y : X R i, x ≠ y → ∃ g : C(X R i,ℝ), g x ≠ g y := by
  induction i with
  | zero => exact hR
  | succ i h => exact fun x y hxy => separates (attachLoop (n := i+4) (base R i)) h hxy

theorem stage_pathConnected (R : BasedSpace.{u}) (hR : PathConnectedSpace (X R 0))
    (i : ℕ) : PathConnectedSpace (X R i) := by
  induction i with
  | zero => exact hR
  | succ i h =>
    letI := h
    have h₁ : ‖(fun _ : Fin (i+4+1) => (1 : ℝ))‖ = 1 := norm_one
    exact DiskAttachment.pathConnected (attachLoop (n := i+4) (base R i))
      ⟨⟨_,by rw [mem_closedBall, dist_zero_right, h₁]⟩,h₁⟩

noncomputable def limitBase (R : BasedSpace.{u}) : limit R :=
  ClosedTower.base (X R) (trans R) (base R)

theorem limit_pathConnected (R : BasedSpace.{u}) (hR : PathConnectedSpace (X R 0)) :
    PathConnectedSpace (limit R) := by
  letI : ∀ i, PathConnectedSpace (X R i) := stage_pathConnected R hR
  exact ClosedTower.pathConnected (X R) (trans R) (fun i _ => DFunLike.congr_fun (trans_refl R i) _)
    (base R) (trans_base R)

theorem step_kills (R : BasedSpace.{u}) (i : ℕ) :
    Subsingleton (HomotopyGroup.Pi (i+4) (X R (i+1)) (base R (i+1))) :=
  killedPi (n := i+4) (base R i)

theorem step_pi_bijective (R : BasedSpace.{u}) {m i : ℕ} (hm : m < i+4) :
    Function.Bijective (ClosedTower.mapPi (step R i) (step_base R i) m) :=
  ⟨inclPi_injective (attachLoop (n := i+4) (base R i)) (by omega) (base R i),
    inclPi_surjective (attachLoop (n := i+4) (base R i)) (by omega) (base R i)⟩

theorem step_pi_subsingleton (R : BasedSpace.{u}) {m i : ℕ} (hm : m < i+5)
    (h : Subsingleton (HomotopyGroup.Pi m (X R i) (base R i))) :
    Subsingleton (HomotopyGroup.Pi m (X R (i+1)) (base R (i+1))) := by
  letI := h
  exact (inclPi_surjective (attachLoop (n := i+4) (base R i)) hm (base R i)).subsingleton

theorem transPi_bijective_three (R : BasedSpace.{u}) (j : ℕ) :
    Function.Bijective (ClosedTower.mapPi (trans R 0 j (Nat.zero_le j))
      (trans_base R 0 j (Nat.zero_le j)) 3) := by
  induction j with
  | zero =>
    have h : ClosedTower.mapPi (trans R 0 0 (Nat.zero_le 0))
        (trans_base R 0 0 (Nat.zero_le 0)) 3 = id := by
      funext p
      obtain ⟨f,rfl⟩ := Quotient.exists_rep p
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      intro u
      change trans R 0 0 le_rfl (f u) = f u
      rw [trans_refl]
      rfl
    rw [h]
    exact Function.bijective_id
  | succ j ih =>
    have he : ClosedTower.mapPi (trans R 0 (j+1) (Nat.zero_le (j+1)))
        (trans_base R 0 (j+1) (Nat.zero_le (j+1))) 3 =
        ClosedTower.mapPi (step R j) (step_base R j) 3 ∘
          ClosedTower.mapPi (trans R 0 j (Nat.zero_le j)) (trans_base R 0 j (Nat.zero_le j)) 3 := by
      funext z
      obtain ⟨f,rfl⟩ := Quotient.exists_rep z
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      intro u
      exact DFunLike.congr_fun (trans_succ R (Nat.zero_le j)) (f u)
    rw [he]
    exact (step_pi_bijective R (i := j) (m := 3) (by omega)).comp ih

theorem eventual_subsingleton (R : BasedSpace.{u})
    (hR : ∀ m < 3, Subsingleton (HomotopyGroup.Pi m (X R 0) (base R 0)))
    (m : ℕ) (hm : m ≠ 3) : ∃ N, ∀ i ≥ N, Subsingleton (HomotopyGroup.Pi m (X R i) (base R i)) := by
  rcases lt_or_gt_of_ne hm with hl | hg
  · refine ⟨0,fun i _ => ?_⟩
    induction i with
    | zero => exact hR m hl
    | succ j h => exact step_pi_subsingleton R (by omega) (h (Nat.zero_le j))
  · obtain ⟨n,rfl⟩ : ∃ n, m = n+4 := ⟨m-4,by omega⟩
    refine ⟨n+1,fun i hi => ?_⟩
    induction hi using Nat.leRec with
    | refl => exact step_kills R n
    | @le_succ_of_le j hj h => exact step_pi_subsingleton R (by omega) h

theorem limit_subsingleton (R : BasedSpace.{u})
    (hR : ∀ x y : X R 0, x ≠ y → ∃ g : C(X R 0,ℝ), g x ≠ g y)
    (hPi : ∀ m < 3, Subsingleton (HomotopyGroup.Pi m (X R 0) (base R 0)))
    (m : ℕ) (hm : m ≠ 3) : Subsingleton (HomotopyGroup.Pi m (limit R) (limitBase R)) := by
  haveI T (i : ℕ) : T2Space (X R i) := hausdorff_of_separates (stage_separates R hR i)
  letI : ∀ i, T1Space (X R i) := fun i => inferInstance
  obtain ⟨N,hN⟩ := eventual_subsingleton R hPi m hm
  exact ClosedTower.subsingletonPi (X R) (trans R)
    (fun i _ => DFunLike.congr_fun (trans_refl R i) _) (trans_comp R)
    (trans_closedEmbedding R) (base R) (trans_base R) m N hN

noncomputable def extendStep (R : BasedSpace.{u}) (i : ℕ) (g : C(X R i,ℝ)) : C(X R (i+1),ℝ) :=
  Classical.choose (real_extend (attachLoop (n := i+4) (base R i)) g)

theorem extendStep_apply (R : BasedSpace.{u}) (i : ℕ) (g : C(X R i,ℝ)) (p : X R i) :
    extendStep R i g (step R i p) = g p :=
  Classical.choose_spec (real_extend (attachLoop (n := i+4) (base R i)) g) p

noncomputable def forwardReal (R : BasedSpace.{u}) {i j : ℕ} (h : i ≤ j)
    (g : C(X R i,ℝ)) : C(X R j,ℝ) :=
  Nat.leRec (motive := fun k _ => C(X R k,ℝ)) g (fun {k} _ G => extendStep R k G) h

theorem forwardReal_refl (R : BasedSpace.{u}) (i : ℕ) (g : C(X R i,ℝ)) :
    forwardReal R (i := i) le_rfl g = g :=
  Nat.leRec_self _ _

theorem forwardReal_succ (R : BasedSpace.{u}) {i j : ℕ} (h : i ≤ j) (g : C(X R i,ℝ)) :
    forwardReal R (h.trans (Nat.le_succ j)) g = extendStep R j (forwardReal R h g) :=
  Nat.leRec_succ _ _ h

noncomputable def extendReal (R : BasedSpace.{u}) {i : ℕ} (g : C(X R i,ℝ))
    (j : ℕ) : C(X R j,ℝ) :=
  if h : i ≤ j then forwardReal R h g else g.comp (trans R j i (by omega))

theorem extendReal_eq (R : BasedSpace.{u}) (i : ℕ) (g : C(X R i,ℝ)) :
    extendReal R g i = g := by
  rw [extendReal, dif_pos (show i ≤ i from le_rfl), forwardReal_refl]

theorem extendReal_past (R : BasedSpace.{u}) {i j : ℕ} (h : j ≤ i) (g : C(X R i,ℝ)) :
    extendReal R g j = g.comp (trans R j i h) := by
  by_cases he : j = i
  · subst j
    rw [extendReal_eq, trans_refl]
    exact (ContinuousMap.comp_id g).symm
  · rw [extendReal, dif_neg (show ¬ i ≤ j by omega)]

theorem extendReal_step (R : BasedSpace.{u}) {i : ℕ} (g : C(X R i,ℝ))
    (j : ℕ) (p : X R j) : extendReal R g (j+1) (step R j p) = extendReal R g j p := by
  by_cases h : i ≤ j
  · rw [extendReal, dif_pos (h.trans (Nat.le_succ j)), forwardReal_succ,
      extendStep_apply, extendReal, dif_pos h]
  · have hj : j+1 ≤ i := by omega
    rw [extendReal_past R hj, extendReal_past R (show j ≤ i by omega)]
    change g (trans R (j+1) i hj (step R j p)) = g (trans R j i (by omega) p)
    have he : trans R j (j+1) (Nat.le_succ j) p = step R j p := by
      rw [trans_succ R (show j ≤ j from le_rfl), trans_refl]
      rfl
    rw [← he, trans_comp]

theorem extendReal_compat (R : BasedSpace.{u}) {i : ℕ} (g : C(X R i,ℝ))
    (j k : ℕ) (h : j ≤ k) (p : X R j) :
    extendReal R g k (trans R j k h p) = extendReal R g j p := by
  induction h using Nat.leRec with
  | refl => rw [trans_refl]; rfl
  | @le_succ_of_le l hjl ih =>
    rw [trans_succ R hjl, ContinuousMap.comp_apply, extendReal_step, ih]

theorem limit_extend_real (R : BasedSpace.{u}) {i : ℕ} (g : C(X R i,ℝ)) :
    ∃ G : C(limit R,ℝ), ∀ p, G (ClosedTower.inc (X R) (trans R) i p) = g p := by
  let G := ClosedTower.lift (X R) (trans R) (extendReal R g) (extendReal_compat R g)
  exact ⟨G,fun p => by change extendReal R g i p = g p; rw [extendReal_eq]⟩

theorem limit_hausdorff (R : BasedSpace.{u})
    (hR : ∀ x y : X R 0, x ≠ y → ∃ g : C(X R 0,ℝ), g x ≠ g y) : T2Space (limit R) := by
  apply hausdorff_of_separates
  intro x y hxy
  let h₀ (i : ℕ) (p : X R i) : trans R i i le_rfl p = p :=
    DFunLike.congr_fun (trans_refl R i) p
  obtain ⟨i,x₀,hx⟩ := ClosedTower.exists_stage (X R) (trans R) x
  obtain ⟨j,y₀,hy⟩ := ClosedTower.exists_stage (X R) (trans R) y
  let k := max i j
  have hxi : ClosedTower.inc (X R) (trans R) k (trans R i k (le_max_left _ _) x₀) = x :=
    (ClosedTower.inc_comp (X R) (trans R) h₀ (le_max_left i j) x₀).trans hx
  have hyj : ClosedTower.inc (X R) (trans R) k (trans R j k (le_max_right _ _) y₀) = y :=
    (ClosedTower.inc_comp (X R) (trans R) h₀ (le_max_right i j) y₀).trans hy
  have hne : trans R i k (le_max_left _ _) x₀ ≠ trans R j k (le_max_right _ _) y₀ := by
    intro h
    apply hxy
    rw [← hxi, ← hyj, h]
  obtain ⟨g,hg⟩ := stage_separates R hR k _ _ hne
  obtain ⟨G,hG⟩ := limit_extend_real R g
  exact ⟨G,by rw [← hxi, ← hyj, hG, hG]; exact hg⟩

theorem limitPi_bijective_three (R : BasedSpace.{u})
    (hR : ∀ x y : X R 0, x ≠ y → ∃ g : C(X R 0,ℝ), g x ≠ g y) :
    Function.Bijective (ClosedTower.mapPi (y := base R 0)
      (ClosedTower.inc (X R) (trans R) 0) rfl 3) := by
  haveI T (i : ℕ) : T2Space (X R i) := hausdorff_of_separates (stage_separates R hR i)
  letI : ∀ i, T1Space (X R i) := fun i => inferInstance
  let h₀ (i : ℕ) (p : X R i) : trans R i i le_rfl p = p :=
    DFunLike.congr_fun (trans_refl R i) p
  exact ⟨ClosedTower.incPi_injective (X R) (trans R) h₀ (trans_comp R)
      (trans_closedEmbedding R) (base R) (trans_base R) 3
      (fun i => (transPi_bijective_three R i).injective),
    ClosedTower.incPi_surjective (X R) (trans R) h₀ (trans_comp R)
      (trans_closedEmbedding R) (base R) (trans_base R) 3
      (fun i => (transPi_bijective_three R i).surjective)⟩

abbrev NewCell (R : BasedSpace.{u}) (i : ℕ) :=
  ↥(GenLoop (Fin (i+4)) (X R i) (base R i))

noncomputable def limitInc (R : BasedSpace.{u}) (i : ℕ) : C(X R i, limit R) :=
  ClosedTower.inc (X R) (trans R) i

noncomputable def newChar (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    C(Disk (i+5), limit R) :=
  (limitInc R (i+1)).comp (cell (attachLoop (n := i+4) (base R i)) j)

theorem limitInc_step (R : BasedSpace.{u}) (i : ℕ) (x : X R i) :
    limitInc R (i+1) (step R i x) = limitInc R i x := by
  have h : trans R i (i+1) (Nat.le_succ i) x = step R i x := by
    rw [trans_succ R (show i ≤ i from le_rfl), trans_refl]
    rfl
  rw [← h]
  exact ClosedTower.inc_comp (X R) (trans R)
    (fun j _ => DFunLike.congr_fun (trans_refl R j) _) (Nat.le_succ i) x

theorem limitInc_closedEmbedding (R : BasedSpace.{u}) (i : ℕ) :
    IsClosedEmbedding (limitInc R i) :=
  ClosedTower.inc_isClosedEmbedding (X R) (trans R)
    (fun j _ => DFunLike.congr_fun (trans_refl R j) _) (trans_comp R)
    (trans_closedEmbedding R) i

theorem limitInc_range_mono (R : BasedSpace.{u}) {i j : ℕ} (h : i ≤ j) :
    range (limitInc R i) ⊆ range (limitInc R j) :=
  ClosedTower.inc_range_mono (X R) (trans R)
    (fun l _ => DFunLike.congr_fun (trans_refl R l) _) h

noncomputable def newFromBall (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i)
    (v : ↥(ball (0 : E (i+5)) 1)) : limit R :=
  newChar R i j ⟨v.val,ball_subset_closedBall v.property⟩

theorem newFromBall_embedding (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    IsEmbedding (newFromBall R i j) := by
  let e : ↥(ball (0 : E (i+5)) 1) ≃ₜ ↥(innerDisk (d := i+5) 1) :=
    { toFun := fun x => ⟨⟨x.val,ball_subset_closedBall x.property⟩,by
        change ‖x.val‖ < 1
        simpa only [mem_ball, dist_zero_right] using x.property⟩
      invFun := fun x => ⟨x.val.val,by
        simpa only [mem_ball, dist_zero_right] using (show ‖x.val.val‖ < 1 from x.property)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr continuous_subtype_val)
      continuous_invFun := by
        apply continuous_induced_rng.mpr
        change Continuous (fun x : ↥(innerDisk (d := i+5) 1) => x.val.val)
        exact continuous_subtype_val.comp continuous_subtype_val }
  exact (limitInc_closedEmbedding R (i+1)).isEmbedding.comp
    ((cellInterior_isOpenEmbedding (attachLoop (n := i+4) (base R i)) j).isEmbedding.comp
      e.isEmbedding)

noncomputable def newOnVector (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i)
    (v : E (i+5)) : limit R := by
  classical
  exact if h : v ∈ closedBall (0 : E (i+5)) 1 then newChar R i j ⟨v,h⟩ else limitBase R

theorem newOnVector_closedBall (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i)
    (v : Disk (i+5)) : newOnVector R i j v.val = newChar R i j v := by
  simp only [newOnVector, dif_pos v.property]

noncomputable def newPartial (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    PartialEquiv (E (i+5)) (limit R) := by
  classical
  let F := newFromBall R i j
  let e := (newFromBall_embedding R i j).toHomeomorph
  have he (x : ↥(ball (0 : E (i+5)) 1)) :
      e x = ⟨F x,mem_range_self x⟩ := rfl
  refine
    { toFun := newOnVector R i j
      invFun := fun y => if h : y ∈ range F then (e.symm ⟨y,h⟩).val else 0
      source := ball 0 1
      target := range F
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_ }
  · intro x hx
    exact ⟨⟨x,hx⟩,(newOnVector_closedBall R i j ⟨x,ball_subset_closedBall hx⟩).symm⟩
  · intro y hy
    simpa only [dif_pos hy] using (e.symm ⟨y,hy⟩).property
  · intro x hx
    rw [newOnVector_closedBall R i j ⟨x,ball_subset_closedBall hx⟩]
    change (if h : F ⟨x,hx⟩ ∈ range F then (e.symm ⟨F ⟨x,hx⟩,h⟩).val else 0) = x
    rw [dif_pos (mem_range_self (⟨x,hx⟩ : ↥(ball (0 : E (i+5)) 1))), ← he,
      e.symm_apply_apply]
  · intro y hy
    rw [dif_pos hy]
    have hx := (e.symm ⟨y,hy⟩).property
    rw [newOnVector_closedBall R i j ⟨_,ball_subset_closedBall hx⟩]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)

theorem newPartial_continuousOn (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    ContinuousOn (newPartial R i j) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (newChar R i j).continuous.congr (fun x => (newOnVector_closedBall R i j x).symm)

theorem newPartial_continuousOn_symm (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    ContinuousOn (newPartial R i j).symm (newPartial R i j).target := by
  classical
  let F := newFromBall R i j
  let e := (newFromBall_embedding R i j).toHomeomorph
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp e.symm.continuous).congr ?_
  rintro ⟨y,hy⟩
  change (e.symm ⟨y,hy⟩).val =
    (if h : y ∈ range F then (e.symm ⟨y,h⟩).val else 0)
  rw [dif_pos hy]

theorem newPartial_closed_image (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    newPartial R i j '' closedBall 0 1 = range (newChar R i j) := by
  ext x
  exact ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,(newOnVector_closedBall R i j ⟨v,hv⟩).symm.trans h⟩,
    fun ⟨v,h⟩ => ⟨v.val,v.property,(newOnVector_closedBall R i j v).trans h⟩⟩

theorem newPartial_boundary (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    MapsTo (newPartial R i j) (sphere 0 1) (range (limitInc R i)) := by
  intro v hv
  let w : Disk (i+5) := ⟨v,sphere_subset_closedBall hv⟩
  let u : Edge (i+5) := ⟨w,by simpa only [mem_sphere, dist_zero_right] using hv⟩
  let a := attachLoop (n := i+4) (base R i)
  refine ⟨a j u,?_⟩
  change limitInc R i (a j u) = newOnVector R i j w.val
  rw [newOnVector_closedBall]
  change limitInc R i (a j u) = limitInc R (i+1) (cell a j w)
  rw [cell_edge a j u]
  exact (limitInc_step R i (a j u)).symm

theorem compact_stage_finite_cells (R : BasedSpace.{u}) (i : ℕ)
    {S : Set (X R i)} (hS : IsCompact S) :
    ∃ T : Set (Σ l, NewCell R l), T.Finite ∧ (∀ q ∈ T, q.1 < i) ∧
      limitInc R i '' S ⊆ range (limitInc R 0) ∪ ⋃ q ∈ T, range (newChar R q.1 q.2) := by
  induction i with
  | zero => exact ⟨∅,finite_empty,by simp,fun _ ⟨x,_,hx⟩ => Or.inl ⟨x,hx⟩⟩
  | succ i ih =>
    let a := attachLoop (n := i+4) (base R i)
    have hP : IsCompact (step R i ⁻¹' S) :=
      (incl_isClosedEmbedding a).isCompact_preimage hS
    obtain ⟨T,hT,hi,hcover⟩ := ih hP
    let U := {j | (S ∩ inner a j 1).Nonempty}
    have hU : U.Finite := compact_meets_finitely_many a hS
    let W : Set (Σ l, NewCell R l) := (fun j => ⟨i,j⟩) '' U
    refine ⟨T ∪ W,hT.union (hU.image _),?_,?_⟩
    · rintro q (hq | ⟨j,_,rfl⟩)
      · exact (hi q hq).trans (Nat.lt_succ_self i)
      · exact Nat.lt_succ_self i
    · rintro _ ⟨z,hz,rfl⟩
      rcases cases_space a z with ⟨x,hx⟩ | ⟨j,v,hv,he⟩
      · change step R i x = z at hx
        subst z
        rw [limitInc_step]
        rcases hcover ⟨x,hz,rfl⟩ with hp | hp
        · exact Or.inl hp
        · obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp hp
          exact Or.inr (mem_iUnion₂.mpr ⟨q,Or.inl hq,hp⟩)
      · exact Or.inr (mem_iUnion₂.mpr
          ⟨⟨i,j⟩,Or.inr ⟨j,⟨z,hz,⟨v,hv,he⟩⟩,rfl⟩,
            ⟨v,congrArg (limitInc R (i+1)) he⟩⟩)

theorem newPartial_ball_subset (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    newPartial R i j '' ball 0 1 ⊆ range (limitInc R (i+1)) := by
  rintro _ ⟨v,hv,rfl⟩
  let w : Disk (i+5) := ⟨v,ball_subset_closedBall hv⟩
  change newOnVector R i j w.val ∈ _
  rw [newOnVector_closedBall]
  exact mem_range_self (cell (attachLoop (n := i+4) (base R i)) j w)

theorem newPartial_disjoint_previous (R : BasedSpace.{u}) (i : ℕ) (j : NewCell R i) :
    Disjoint (newPartial R i j '' ball 0 1) (range (limitInc R i)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨z,hz⟩
  let w : Disk (i+5) := ⟨v,ball_subset_closedBall hv⟩
  let a := attachLoop (n := i+4) (base R i)
  change limitInc R i z = newOnVector R i j w.val at hz
  rw [newOnVector_closedBall, ← limitInc_step R i z] at hz
  have he : incl a z = cell a j w := (limitInc_closedEmbedding R (i+1)).injective hz
  exact cell_ne_incl a (by simpa only [mem_ball, dist_zero_right] using hv) z he.symm

theorem newPartial_disjoint_same_stage (R : BasedSpace.{u}) (i : ℕ)
    {j k : NewCell R i} (h : j ≠ k) :
    Disjoint (newPartial R i j '' ball 0 1) (newPartial R i k '' ball 0 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
  let v' : Disk (i+5) := ⟨v,ball_subset_closedBall hv⟩
  let w' : Disk (i+5) := ⟨w,ball_subset_closedBall hw⟩
  let a := attachLoop (n := i+4) (base R i)
  change newOnVector R i k w'.val = newOnVector R i j v'.val at he
  rw [newOnVector_closedBall, newOnVector_closedBall] at he
  have he' : cell a j v' = cell a k w' := (limitInc_closedEmbedding R (i+1)).injective he.symm
  have hv' : ‖v'.val‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hv
  have hw' : ‖w'.val‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  exact h (congrArg Sigma.fst ((cell_eq_cell_iff a hv' hw').mp he'))

theorem isClosed_of_cells (R : BasedSpace.{u}) {A : Set (limit R)}
    (h₀ : IsClosed (A ∩ range (limitInc R 0)))
    (hcell : ∀ i j, IsClosed (A ∩ range (newChar R i j))) : IsClosed A := by
  apply (ClosedTower.isClosed_iff (X R) (trans R) A).2
  intro i
  show IsClosed (limitInc R i ⁻¹' A)
  induction i with
  | zero =>
    have H := h₀.preimage (limitInc R 0).continuous
    rwa [preimage_inter, preimage_range, inter_univ] at H
  | succ i ih =>
    let a := attachLoop (n := i+4) (base R i)
    apply (DiskAttachment.isClosed_iff a (limitInc R (i+1) ⁻¹' A)).2
    constructor
    · change IsClosed ((fun x => limitInc R (i+1) (step R i x)) ⁻¹' A)
      simpa only [limitInc_step] using ih
    · intro j
      change IsClosed (newChar R i j ⁻¹' A)
      have H := (hcell i j).preimage (newChar R i j).continuous
      rwa [preimage_inter, preimage_range, inter_univ] at H

theorem union_cells (R : BasedSpace.{u}) :
    range (limitInc R 0) ∪ ⋃ i, ⋃ j, range (newChar R i j) = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  obtain ⟨i,z,rfl⟩ := ClosedTower.exists_stage (X R) (trans R) p
  show limitInc R i z ∈ _
  induction i with
  | zero => exact Or.inl (mem_range_self z)
  | succ i ih =>
    let a := attachLoop (n := i+4) (base R i)
    rcases cases_space a z with ⟨x,hx⟩ | ⟨j,v,_,he⟩
    · change step R i x = z at hx
      rw [← hx, limitInc_step]
      exact ih x
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,j,⟨v,congrArg (limitInc R (i+1)) he⟩⟩)

abbrev Cell (R : BasedSpace.{u}) (n : ℕ) :=
  Σ i : {i : ℕ // i+5 = n}, NewCell R i.val

noncomputable def charMap (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    PartialEquiv (E n) (limit R) :=
  j.1.property ▸ newPartial R j.1.val j.2

theorem charMap_source (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    (charMap R n j).source = ball 0 1 := by
  rcases j with ⟨⟨i,rfl⟩,j⟩
  rfl

theorem charMap_continuousOn (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    ContinuousOn (charMap R n j) (closedBall 0 1) := by
  rcases j with ⟨⟨i,rfl⟩,j⟩
  exact newPartial_continuousOn R i j

theorem charMap_continuousOn_symm (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    ContinuousOn (charMap R n j).symm (charMap R n j).target := by
  rcases j with ⟨⟨i,rfl⟩,j⟩
  exact newPartial_continuousOn_symm R i j

theorem charMap_closed_image (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    charMap R n j '' closedBall 0 1 = range (newChar R j.1.val j.2) := by
  rcases j with ⟨⟨i,rfl⟩,j⟩
  exact newPartial_closed_image R i j

theorem charMap_disjointBase (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    Disjoint (charMap R n j '' ball 0 1) (range (limitInc R 0)) := by
  rcases j with ⟨⟨i,rfl⟩,j⟩
  exact (newPartial_disjoint_previous R i j).mono_right (limitInc_range_mono R (Nat.zero_le i))

theorem charMap_pairwiseDisjoint (R : BasedSpace.{u}) :
    (univ : Set (Σ n, Cell R n)).PairwiseDisjoint
      (fun q => charMap R q.1 q.2 '' ball 0 1) := by
  rintro ⟨_,⟨⟨i,rfl⟩,j⟩⟩ _ ⟨_,⟨⟨k,rfl⟩,l⟩⟩ _ hne
  rcases lt_trichotomy i k with hik | hie | hki
  · exact ((newPartial_disjoint_previous R k l).mono_right
      ((newPartial_ball_subset R i j).trans (limitInc_range_mono R hik))).symm
  · subst k
    exact newPartial_disjoint_same_stage R i (fun e => hne (by cases e; rfl))
  · exact (newPartial_disjoint_previous R i j).mono_right
      ((newPartial_ball_subset R k l).trans (limitInc_range_mono R hki))

theorem charMap_mapsTo (R : BasedSpace.{u}) (n : ℕ) (j : Cell R n) :
    ∃ support : ∀ m, Finset (Cell R m), MapsTo (charMap R n j) (sphere 0 1)
      (range (limitInc R 0) ∪ ⋃ (m < n) (q ∈ support m), charMap R m q '' closedBall 0 1) := by
  classical
  rcases j with ⟨⟨i,rfl⟩,j⟩
  let a := attachLoop (n := i+4) (base R i)
  letI : CompactSpace (Disk (i+5)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace (Edge (i+5)) := isCompact_iff_compactSpace.mp
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact)
  obtain ⟨T,hT,hi,hcover⟩ := compact_stage_finite_cells R i (isCompact_range (a j).continuous)
  let P (m : ℕ) (q : Cell R m) : Σ l, NewCell R l := ⟨q.1.val,q.2⟩
  have hP (m : ℕ) : Function.Injective (P m) := by
    rintro ⟨⟨l,hl⟩,v⟩ ⟨⟨k,hk⟩,w⟩ eq
    change (⟨l,v⟩ : Σ t, NewCell R t) = ⟨k,w⟩ at eq
    obtain ⟨rfl,he⟩ := Sigma.mk.inj_iff.mp eq
    obtain rfl := eq_of_heq he
    rfl
  let support (m : ℕ) := (hT.preimage (hP m).injOn).toFinset
  refine ⟨support,?_⟩
  intro v hv
  let w : Disk (i+5) := ⟨v,sphere_subset_closedBall hv⟩
  let u : Edge (i+5) := ⟨w,by simpa only [mem_sphere, dist_zero_right] using hv⟩
  have he : charMap R (i+5) ⟨⟨i,rfl⟩,j⟩ v = limitInc R i (a j u) := by
    change newOnVector R i j w.val = _
    rw [newOnVector_closedBall]
    change limitInc R (i+1) (cell a j w) = _
    rw [cell_edge a j u]
    exact limitInc_step R i (a j u)
  rw [he]
  rcases hcover ⟨_,mem_range_self u,rfl⟩ with hz | hz
  · exact Or.inl hz
  · obtain ⟨⟨l,q⟩,hq,hz⟩ := mem_iUnion₂.mp hz
    have hl : l < i := hi ⟨l,q⟩ hq
    refine Or.inr (mem_iUnion₂.mpr ⟨l+5,by omega,?_⟩)
    refine mem_iUnion₂.mpr ⟨⟨⟨l,rfl⟩,q⟩,?_,?_⟩
    · exact (Set.Finite.mem_toFinset _).mpr hq
    · rwa [charMap_closed_image]

theorem charMap_union (R : BasedSpace.{u}) :
    range (limitInc R 0) ∪ ⋃ n, ⋃ j : Cell R n, charMap R n j '' closedBall 0 1 = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  have hp : p ∈ range (limitInc R 0) ∪ ⋃ i, ⋃ j, range (newChar R i j) := by
    rw [union_cells]
    trivial
  rcases hp with hp | hp
  · exact Or.inl hp
  · obtain ⟨i,j,hj⟩ := mem_iUnion₂.mp hp
    refine Or.inr (mem_iUnion₂.mpr ⟨i+5,⟨⟨i,rfl⟩,j⟩,?_⟩)
    rwa [charMap_closed_image]

noncomputable def relativeCW (R : BasedSpace.{u}) :
    RelCWComplex (univ : Set (limit R)) (range (limitInc R 0)) where
  cell := Cell R
  map := charMap R
  source_eq := charMap_source R
  continuousOn := charMap_continuousOn R
  continuousOn_symm := charMap_continuousOn_symm R
  pairwiseDisjoint' := charMap_pairwiseDisjoint R
  disjointBase' := charMap_disjointBase R
  mapsTo := charMap_mapsTo R
  closed' A _ h := isClosed_of_cells R h.2 (fun i j => by
    rw [← newPartial_closed_image]
    exact h.1 (i+5) ⟨⟨i,rfl⟩,j⟩)
  isClosedBase := (limitInc_closedEmbedding R 0).isClosed_range
  union' := charMap_union R

noncomputable def liftPartial {Z Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    (f : Y → W) (hf : IsEmbedding f) (v₀ : Z) (p : PartialEquiv Z Y) :
    PartialEquiv Z W := by
  classical
  let e := hf.toHomeomorph
  have he (y : Y) : e y = ⟨f y,mem_range_self y⟩ := rfl
  refine
    { toFun := f ∘ p
      invFun := fun w => if h : w ∈ range f then p.symm (e.symm ⟨w,h⟩) else v₀
      source := p.source
      target := f '' p.target
      map_source' := fun x hx => ⟨p x,p.map_source hx,rfl⟩
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_ }
  · rintro _ ⟨y,hy,rfl⟩
    rw [dif_pos (mem_range_self y), ← he, e.symm_apply_apply]
    exact p.map_target hy
  · intro x hx
    change (if h : f (p x) ∈ range f then p.symm (e.symm ⟨f (p x),h⟩) else v₀) = x
    rw [dif_pos (mem_range_self (p x)), ← he, e.symm_apply_apply]
    exact p.left_inv hx
  · rintro _ ⟨y,hy,rfl⟩
    change f (p (if h : f y ∈ range f then p.symm (e.symm ⟨f y,h⟩) else v₀)) = f y
    rw [dif_pos (mem_range_self y), ← he, e.symm_apply_apply, p.right_inv hy]

theorem liftPartial_continuousOn_symm {Z Y W : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace W] (f : Y → W) (hf : IsEmbedding f)
    (v₀ : Z) (p : PartialEquiv Z Y) (hp : ContinuousOn p.symm p.target) :
    ContinuousOn (liftPartial f hf v₀ p).symm (f '' p.target) := by
  classical
  let e := hf.toHomeomorph
  have hsub : f '' p.target ⊆ range f := by rintro _ ⟨y,_,rfl⟩; exact mem_range_self _
  let g (w : ↥(f '' p.target)) : Y := e.symm ⟨w.val,hsub w.property⟩
  have hg : Continuous g := e.symm.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val)
  have htar (w : ↥(f '' p.target)) : g w ∈ p.target := by
    obtain ⟨y,hy,he⟩ := w.property
    have he' : ⟨w.val,hsub w.property⟩ = e y := Subtype.ext he.symm
    change e.symm ⟨w.val,hsub w.property⟩ ∈ p.target
    rwa [he',e.symm_apply_apply]
  rw [continuousOn_iff_continuous_domRestrict] at hp ⊢
  refine (hp.comp (hg.subtype_mk htar)).congr ?_
  intro w
  change p.symm (g w) =
    (if h : w.val ∈ range f then p.symm (e.symm ⟨w.val,h⟩) else v₀)
  rw [dif_pos (hsub w.property)]

section Absolute

variable (R : BasedSpace.{u}) [CWComplex (univ : Set (X R 0))]

abbrev SeedCell := Topology.CWComplex.cell (univ : Set (X R 0))
abbrev seedMap (n : ℕ) (j : SeedCell R n) : PartialEquiv (E n) (X R 0) :=
  Topology.CWComplex.map (C := (univ : Set (X R 0))) n j

abbrev TotalCell (n : ℕ) := SeedCell R n ⊕ Cell R n

noncomputable def totalMap (n : ℕ) : TotalCell R n → PartialEquiv (E n) (limit R)
  | .inl j => liftPartial (limitInc R 0) (limitInc_closedEmbedding R 0).isEmbedding 0 (seedMap R n j)
  | .inr j => charMap R n j

theorem totalMap_seed_image (n : ℕ) (j : SeedCell R n) (A : Set (E n)) :
    totalMap R n (.inl j) '' A = limitInc R 0 '' (seedMap R n j '' A) := by
  change (fun x => limitInc R 0 (seedMap R n j x)) '' A = _
  exact (image_image _ _ _).symm

theorem seed_cell_cover (p : X R 0) :
    ∃ n j, p ∈ seedMap R n j '' closedBall 0 1 := by
  have h : p ∈ ⋃ n, ⋃ j, seedMap R n j '' closedBall 0 1 := by
    change p ∈ ⋃ n, ⋃ j, RelCWComplex.closedCell (C := (univ : Set (X R 0))) n j
    rw [CWComplex.union]
    trivial
  exact mem_iUnion₂.mp h

noncomputable def absoluteCW (hfin : ∀ n, Finite (SeedCell R n))
    (hdim : ∀ n (j : SeedCell R n), n < 5) : CWComplex (univ : Set (limit R)) := by
  classical
  letI (n : ℕ) : Fintype (SeedCell R n) := by
    letI := hfin n
    exact Fintype.ofFinite _
  refine {
    cell := TotalCell R
    map := totalMap R
    source_eq := ?_
    continuousOn := ?_
    continuousOn_symm := ?_
    pairwiseDisjoint' := ?_
    mapsTo' := ?_
    closed' := ?_
    union' := ?_ }
  · rintro n (j | j)
    · exact Topology.CWComplex.source_eq n j
    · exact charMap_source R n j
  · rintro n (j | j)
    · exact (limitInc R 0).continuous.comp_continuousOn (Topology.CWComplex.continuousOn n j)
    · exact charMap_continuousOn R n j
  · rintro n (j | j)
    · exact liftPartial_continuousOn_symm _ _ _ _ (Topology.CWComplex.continuousOn_symm n j)
    · exact charMap_continuousOn_symm R n j
  · rintro ⟨n,j | j⟩ _ ⟨m,k | k⟩ _ hne
    all_goals simp only [Function.onFun]
    · rw [totalMap_seed_image, totalMap_seed_image]
      apply Set.disjoint_image_of_injective (limitInc_closedEmbedding R 0).injective
      exact Topology.CWComplex.pairwiseDisjoint' (C := (univ : Set (X R 0)))
        (show ⟨n,j⟩ ∈ univ from trivial) (show ⟨m,k⟩ ∈ univ from trivial)
        (fun h => hne (congrArg (fun q : Σ t, SeedCell R t =>
          (⟨q.1,Sum.inl q.2⟩ : Σ t, TotalCell R t)) h))
    · rw [totalMap_seed_image]
      exact ((charMap_disjointBase R m k).mono_right (image_subset_range _ _)).symm
    · rw [totalMap_seed_image]
      exact (charMap_disjointBase R n j).mono_right (image_subset_range _ _)
    · exact charMap_pairwiseDisjoint R
        (show ⟨n,j⟩ ∈ univ from trivial) (show ⟨m,k⟩ ∈ univ from trivial)
        (fun h => hne (congrArg (fun q : Σ t, Cell R t =>
          (⟨q.1,Sum.inr q.2⟩ : Σ t, TotalCell R t)) h))
  · rintro n (j | j)
    · obtain ⟨support,h⟩ := Topology.CWComplex.mapsTo' n j
      refine ⟨fun m => (support m).map Function.Embedding.inl, fun x hx => ?_⟩
      obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp (h hx)
      obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp hm'
      exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion₂.mpr
        ⟨Sum.inl y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,by
          rw [totalMap_seed_image]
          exact mem_image_of_mem _ hy'⟩⟩
    · obtain ⟨support,h⟩ := charMap_mapsTo R n j
      refine ⟨fun m => (Finset.univ : Finset (SeedCell R m)).map Function.Embedding.inl ∪
        (support m).map Function.Embedding.inr, fun x hx => ?_⟩
      rcases h hx with ⟨p,hp⟩ | hb
      · obtain ⟨m,y,hy⟩ := seed_cell_cover R p
        have hn : 5 ≤ n := by have he := j.1.property; omega
        refine mem_iUnion₂.mpr ⟨m,(hdim m y).trans_le hn,?_⟩
        refine mem_iUnion₂.mpr ⟨Sum.inl y,Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨y,Finset.mem_univ _,rfl⟩),?_⟩
        change charMap R n j x ∈ _
        rw [totalMap_seed_image, ← hp]
        exact mem_image_of_mem _ hy
      · obtain ⟨m,hm,hb⟩ := mem_iUnion₂.mp hb
        obtain ⟨y,hy,hb⟩ := mem_iUnion₂.mp hb
        exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion₂.mpr ⟨Sum.inr y,
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y,hy,rfl⟩),hb⟩⟩
  · intro A _ h
    apply isClosed_of_cells R
    · let inc := limitInc R 0
      have hpre : IsClosed (inc ⁻¹' A) := by
        apply Topology.CWComplex.closed' _ (subset_univ _)
        intro n j
        have hc := (h n (.inl j)).preimage inc.continuous
        rwa [totalMap_seed_image, preimage_inter, preimage_image_eq _
          (limitInc_closedEmbedding R 0).injective] at hc
      rw [← image_preimage_eq_inter_range]
      exact (limitInc_closedEmbedding R 0).isClosedMap _ hpre
    · intro i j
      rw [← newPartial_closed_image]
      exact h (i+5) (.inr ⟨⟨i,rfl⟩,j⟩)
  · apply eq_univ_iff_forall.mpr
    intro p
    have hp : p ∈ range (limitInc R 0) ∪ ⋃ n, ⋃ j : Cell R n,
        charMap R n j '' closedBall 0 1 := by rw [charMap_union]; trivial
    rcases hp with ⟨q,rfl⟩ | hp
    · obtain ⟨n,j,hj⟩ := seed_cell_cover R q
      exact mem_iUnion₂.mpr ⟨n,Sum.inl j,by rw [totalMap_seed_image]; exact mem_image_of_mem _ hj⟩
    · obtain ⟨n,j,hj⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨n,Sum.inr j,hj⟩

end Absolute

end KillingTower

private structure IntegralDegreeThreeModel where
  K : Type u
  topology : TopologicalSpace K
  hausdorff : @T2Space K topology
  connected : @PathConnectedSpace K topology
  cells : @Topology.CWComplex K topology Set.univ
  k : K
  subsingletonPi : ∀ n : ℕ, 0 < n → n ≠ 3 → Subsingleton (@HomotopyGroup.Pi n K topology k)
  infiniteCyclic : letI := topology; HomotopyGroup.Pi 3 K k ≃* Multiplicative ℤ

private theorem homeoPi_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) (n : ℕ) :
    Function.Bijective (ClosedTower.mapPi (⟨e, e.continuous⟩ : C(X,Y)) h n) := by
  let f : C(X,Y) := ⟨e, e.continuous⟩
  let g : C(Y,X) := ⟨e.symm, e.symm.continuous⟩
  have hg : g y = x := by rw [← h]; exact e.symm_apply_apply x
  have hl : Function.LeftInverse (ClosedTower.mapPi g hg n) (ClosedTower.mapPi f h n) := by
    intro a
    obtain ⟨p,rfl⟩ := Quotient.exists_rep a
    apply congrArg (Quotient.mk _)
    exact GenLoop.ext _ _ (fun t => e.symm_apply_apply (p t))
  have hr : Function.RightInverse (ClosedTower.mapPi g hg n) (ClosedTower.mapPi f h n) := by
    intro a
    obtain ⟨p,rfl⟩ := Quotient.exists_rep a
    apply congrArg (Quotient.mk _)
    exact GenLoop.ext _ _ (fun t => e.apply_symm_apply (p t))
  exact ⟨hl.injective,hr.surjective⟩

private noncomputable def cwHomeo {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (e : X ≃ₜ Y) :
    CWComplex (univ : Set Y) := by
  let C : Set X := univ
  let p (n : ℕ) (j : Topology.CWComplex.cell C n) := Topology.CWComplex.map (C := C) n j
  let q (n : ℕ) (j : ULift.{u} (Topology.CWComplex.cell C n)) :=
    KillingTower.liftPartial e e.isEmbedding 0 (p n j.down)
  have h_image (n : ℕ) (j : ULift.{u} (Topology.CWComplex.cell C n)) (s : Set (Fin n → ℝ)) :
      q n j '' s = e '' (p n j.down '' s) := (image_image e (p n j.down) s).symm
  refine {
    cell := fun n => ULift.{u} (Topology.CWComplex.cell C n)
    map := q
    source_eq := fun n j => Topology.CWComplex.source_eq n j.down
    continuousOn := fun n j => e.continuous.comp_continuousOn (Topology.CWComplex.continuousOn n j.down)
    continuousOn_symm := fun n j => KillingTower.liftPartial_continuousOn_symm _ _ _ _
      (Topology.CWComplex.continuousOn_symm n j.down)
    pairwiseDisjoint' := ?_
    mapsTo' := ?_
    closed' := ?_
    union' := ?_ }
  · rintro ⟨n,j⟩ hj ⟨m,k⟩ hk hne
    change Disjoint (q n j '' ball 0 1) (q m k '' ball 0 1)
    rw [h_image,h_image]
    exact Set.disjoint_image_of_injective e.injective
      (Topology.CWComplex.pairwiseDisjoint' (C := C)
        (show (⟨n,j.down⟩ : Σ n, Topology.CWComplex.cell C n) ∈ univ from trivial)
        (show (⟨m,k.down⟩ : Σ n, Topology.CWComplex.cell C n) ∈ univ from trivial) (fun h => hne (congrArg (fun z : Σ n, Topology.CWComplex.cell C n =>
        (⟨z.1, ULift.up z.2⟩ : Σ n, ULift.{u} (Topology.CWComplex.cell C n))) h)))
  · intro n j
    obtain ⟨support,h⟩ := Topology.CWComplex.mapsTo' (C := C) n j.down
    refine ⟨fun m => (support m).map ⟨ULift.up, ULift.up_injective⟩,fun x hx => ?_⟩
    obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp (h hx)
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hm'
    exact mem_iUnion₂.mpr ⟨m,hm, mem_iUnion₂.mpr ⟨ULift.up k,Finset.mem_map.mpr ⟨k,hk,rfl⟩,by
      rw [h_image]
      exact mem_image_of_mem _ hk'⟩⟩
  · intro A _ h
    have hp : IsClosed (e ⁻¹' A) := by
      apply Topology.CWComplex.closed' _ (subset_univ _)
      intro n j
      have hc := (h n (ULift.up j)).preimage e.continuous
      rwa [h_image, preimage_inter, preimage_image_eq _ e.injective] at hc
    simpa only [e.surjective.image_preimage] using e.isClosedMap _ hp
  · apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x ∈ ⋃ n, ⋃ j, p n j '' closedBall 0 1 := by
      change x ∈ ⋃ n, ⋃ j, RelCWComplex.closedCell (C := C) n j
      rw [CWComplex.union]
      exact mem_univ _
    obtain ⟨n,j,hj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,ULift.up j,by rw [h_image]; exact mem_image_of_mem _ hj⟩

private noncomputable def sphereSeed : KillingTower.BasedSpace.{u} :=
  ⟨ULift.{u} CubeCompactification, inferInstance, ULift.up ∞⟩

private noncomputable def sphereSeedHomeo : SphereThree ≃ₜ KillingTower.X sphereSeed.{u} 0 :=
  sphereThreeOnePoint.trans Homeomorph.ulift.symm

private theorem sphereSeedHomeo_base :
    sphereSeedHomeo.{u} sphereBase = KillingTower.base sphereSeed 0 := by
  change ULift.up (cubeCollapse (Fin 3) 0) = ULift.up _
  have h : (0 : I^Fin 3) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
  simp [cubeCollapse,h,sphereSeed,KillingTower.base,KillingTower.stage]

private theorem sphereSeed_separates :
    ∀ x y : KillingTower.X sphereSeed.{u} 0, x ≠ y → ∃ g : C(KillingTower.X sphereSeed 0,ℝ),
      g x ≠ g y := by
  intro x y hxy
  let e := sphereSeedHomeo.{u}.symm.trans sphereThreeStandard
  refine ⟨⟨fun z => dist (e z) (e x), e.continuous.dist continuous_const⟩,?_⟩
  change dist (e x) (e x) ≠ dist (e y) (e x)
  rw [dist_self, ne_comm, dist_ne_zero]
  exact fun h => hxy (e.injective h).symm

private theorem integralDegreeThreeModel_of_injective
    (hq : Function.Injective (fun z : ℤ => sphereGeneratorClass ^ z)) :
    Nonempty (IntegralDegreeThreeModel.{u}) := by
  let R := sphereSeed.{u}
  let e : CubeCompactification ≃ₜ KillingTower.X R 0 := Homeomorph.ulift.symm
  letI : CWComplex (univ : Set CubeCompactification) := cubeCompactificationCW
  letI : CWComplex (univ : Set (KillingTower.X R 0)) := cwHomeo e
  have hfin (n : ℕ) : Finite (KillingTower.SeedCell R n) := by
    change Finite (ULift.{u} (SphereCell n))
    infer_instance
  have hdim (n : ℕ) (j : KillingTower.SeedCell R n) : n < 5 := by
    change ULift.{u} (SphereCell n) at j
    rcases j.down with ⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩ <;> decide
  letI : PathConnectedSpace CubeCompactification := cubeCompactificationPathConnected
  have hconn : PathConnectedSpace (KillingTower.X R 0) :=
    e.surjective.pathConnectedSpace e.continuous
  let c : C(SphereThree, KillingTower.X R 0) := ⟨sphereSeedHomeo, sphereSeedHomeo.continuous⟩
  have hc : c sphereBase = KillingTower.base R 0 := sphereSeedHomeo_base
  have hPi (n : ℕ) (hn : n < 3) :
      Subsingleton (HomotopyGroup.Pi n (KillingTower.X R 0) (KillingTower.base R 0)) := by
    letI := sphereCubePiBelowThree n hn
    exact (homeoPi_bijective sphereSeedHomeo hc n).surjective.subsingleton
  let m : Multiplicative ℤ →* HomotopyGroup.Pi 3 SphereThree sphereBase :=
    { toFun := fun z => sphereGeneratorClass ^ z.toAdd
      map_one' := zpow_zero _
      map_mul' := fun a b => zpow_add _ a.toAdd b.toAdd }
  let E := MulEquiv.ofBijective m
    ⟨fun a b h => Multiplicative.toAdd.injective (hq h), cubeSpherePiThree⟩
  let a := MulEquiv.ofBijective (homotopyPiMap 3 c hc) (homeoPi_bijective sphereSeedHomeo hc 3)
  let b := MulEquiv.ofBijective (homotopyPiMap 3 (KillingTower.limitInc R 0) rfl)
    (KillingTower.limitPi_bijective_three R sphereSeed_separates)
  exact ⟨⟨KillingTower.limit R, inferInstance, KillingTower.limit_hausdorff R sphereSeed_separates,
    KillingTower.limit_pathConnected R hconn, KillingTower.absoluteCW R hfin hdim,
    KillingTower.limitBase R, fun n _ hn => KillingTower.limit_subsingleton R sphereSeed_separates hPi n hn,
    (E.trans (a.trans b)).symm⟩⟩

private theorem integralDegreeThreeModel_exists : Nonempty (IntegralDegreeThreeModel.{u}) :=
  integralDegreeThreeModel_of_injective sphereGenerator_injective

private theorem fundamentalMap_exists {K : Type*} [TopologicalSpace K] {k : K}
    (e : HomotopyGroup.Pi 3 K k ≃* Multiplicative ℤ) :
    ∃ (f : C(SphereThree, K)) (hf : f sphereBase = k), IsFundamentalClass k f hf := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (e.symm (Multiplicative.ofAdd 1))
  have h (s t : I^Fin 3) (hst : s ∈ Cube.boundary (Fin 3) ∧ t ∈ Cube.boundary (Fin 3)) :
      g s = g t := (GenLoop.boundary g s hst.1).trans (GenLoop.boundary g t hst.2).symm
  let f : C(SphereThree, K) := ⟨Quot.lift g h, continuous_quot_lift h g.val.continuous⟩
  have hf : f sphereBase = k := GenLoop.boundary g _ ⟨0, Or.inl rfl⟩
  refine ⟨f, hf, e, ?_⟩
  have hfg : (⟨f.comp cubeToSphere,
      fun _ hx => (congrArg f (cubeToSphere_boundary hx)).trans hf⟩ :
      ↥(GenLoop (Fin 3) K k)) = g := by
    ext t
    rfl
  rw [hfg, hg, e.apply_symm_apply]

private theorem fundamentalMap_bijective {K : Type*} [TopologicalSpace K] {k : K}
    (f : C(SphereThree, K)) (hf : f sphereBase = k) (h : IsFundamentalClass k f hf) :
    Function.Bijective (homotopyPiMap 3 f hf) := by
  obtain ⟨e, he⟩ := h
  let q := sphereGeneratorClass
  let m := e.toMonoidHom.comp (homotopyPiMap 3 f hf)
  have hq : m q = Multiplicative.ofAdd 1 := he
  have hz (n : ℤ) : m (q^n) = Multiplicative.ofAdd n := by
    rw [map_zpow, hq]
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow, zsmul_eq_mul]
  constructor
  · intro a b hab
    obtain ⟨i, hi⟩ := cubeSpherePiThree a
    obtain ⟨j, hj⟩ := cubeSpherePiThree b
    have h' : m (q^i) = m (q^j) := by
      rw [show q^i = a from hi, show q^j = b from hj]
      exact congrArg e hab
    rw [hz, hz] at h'
    have hij := Multiplicative.ofAdd.injective h'
    exact hi.symm.trans (hij ▸ hj)
  · intro g
    refine ⟨q^(e g).toAdd, e.injective ?_⟩
    exact hz (e g).toAdd

/- The first fiber has a nontrivial fundamental group from degree four
of the sphere. The fundamental class is bijective in degree three and
the target has trivial degree four, so the second group is trivial. -/
private theorem noFiberEquiv {K : Type*} [TopologicalSpace K] (k : K)
    (f : C(SphereThree, K)) (hf : f sphereBase = k)
    (h4k : Subsingleton (HomotopyGroup.Pi 4 K k))
    (h4s : Nontrivial (HomotopyGroup.Pi 4 SphereThree sphereBase))
    (h3f : Function.Bijective (homotopyPiMap 3 f hf)) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv
      (HomotopyFiber doubleSuspension GenLoop.const) (DoubleLoop (fiberBase hf))) := by
  letI := circlePiTwo
  letI : Nontrivial (HomotopyGroup.Pi 2 (DoubleLoop sphereBase) GenLoop.const) :=
    (loopPiShift 2 2 sphereBase).symm.injective.nontrivial
  letI := fiberFGNontrivial doubleSuspension doubleSuspension_base
  let h := loopFiberHomeo (N := Fin 2) hf
  letI : Subsingleton (HomotopyGroup.Pi 2 (DoubleLoop k) GenLoop.const) :=
    (loopPiShift 2 2 k).injective.subsingleton
  have hb := loopMapBijective f hf h3f
  letI := fiberFGSubsingleton (mapLoop (N := Fin 2) f hf) (mapLoop_const f hf) hb.1
  letI : Subsingleton (FundamentalGroup (DoubleLoop (fiberBase hf)) GenLoop.const) :=
    (fgHomeo h (loopFiberHomeo_const hf)).injective.subsingleton
  exact noEquivOfFG (fiberBase doubleSuspension_base) GenLoop.const suspensionFiberConnected

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278462.main) := by
  intro claim
  obtain ⟨M⟩ := integralDegreeThreeModel_exists
  letI := M.topology
  letI := M.hausdorff
  letI := M.connected
  letI := M.cells
  obtain ⟨f, hf, hFund⟩ := fundamentalMap_exists M.infiniteCyclic
  exact noFiberEquiv M.k f hf (M.subsingletonPi 4 (by decide) (by decide))
    cubeSpherePiFour (fundamentalMap_bijective f hf hFund)
    (claim M.k M.subsingletonPi f hf hFund)
