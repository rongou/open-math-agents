import OMAStatements.S_mo_314916
import Mathlib

namespace OMA.W314916

open OMA.S_mo_314916 Polynomial

/-- Data for a cdga living in degrees `0` and `-1` on a commutative `k`-algebra `C`:
`pr` is the projection onto the degree `-1` part and `d` the differential. -/
structure Data (k : Type) [Field k] (C : Type) [CommRing C] [Algebra k C] where
  pr : C →ₗ[k] C
  d : C →ₗ[k] C
  pr_mul : ∀ a b, pr (a * b) = a * pr b + pr a * b
  pr_pr : ∀ a b, pr a * pr b = 0
  pr_idem : ∀ a, pr (pr a) = pr a
  pr_d : ∀ a, pr (d a) = 0
  d_of : ∀ a, pr a = 0 → d a = 0
  leib0 : ∀ a b, pr a = 0 → d (a * b) = a * d b
  leib1 : ∀ a b, pr a = a → d (a * b) = d a * b - a * d b

variable {k : Type} [Field k] {C : Type} [CommRing C] [Algebra k C]

def Data.deg (D : Data k C) (i : ℤ) : Submodule k C where
  carrier := {a | (i ≠ -1 → D.pr a = 0) ∧ (i ≠ 0 → D.pr a = a)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun h => by rw [map_add, ha1 h, hb1 h, add_zero],
      fun h => by rw [map_add, ha2 h, hb2 h]⟩
  zero_mem' := ⟨fun _ => map_zero _, fun _ => map_zero _⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨fun h => by rw [map_smul, ha1 h, smul_zero], fun h => by rw [map_smul, ha2 h]⟩

lemma Data.mem_deg (D : Data k C) (i : ℤ) (a : C) :
    a ∈ D.deg i ↔ (i ≠ -1 → D.pr a = 0) ∧ (i ≠ 0 → D.pr a = a) := Iff.rfl

lemma Data.eq_zero_of_mem (D : Data k C) {i : ℤ} {a : C} (h0 : i ≠ 0) (h1 : i ≠ -1)
    (ha : a ∈ D.deg i) : a = 0 :=
  (ha.2 h0).symm.trans (ha.1 h1)

lemma Data.deg_eq_bot (D : Data k C) {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ -1) : D.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ ha => D.eq_zero_of_mem h0 h1 ha

lemma Data.sub_mem_zero (D : Data k C) (a : C) : a - D.pr a ∈ D.deg 0 :=
  ⟨fun _ => by rw [map_sub, D.pr_idem, sub_self], fun h => absurd rfl h⟩

lemma Data.pr_mem (D : Data k C) (a : C) : D.pr a ∈ D.deg (-1) :=
  ⟨fun h => absurd rfl h, fun _ => D.pr_idem a⟩

noncomputable def Data.dec (D : Data k C) : C →ₗ[k] DirectSum ℤ (fun i => D.deg i) :=
  (DirectSum.lof k ℤ (fun i => D.deg i) 0).comp
      ((LinearMap.id - D.pr).codRestrict (D.deg 0) D.sub_mem_zero) +
    (DirectSum.lof k ℤ (fun i => D.deg i) (-1)).comp
      (D.pr.codRestrict (D.deg (-1)) D.pr_mem)

lemma Data.dec_apply (D : Data k C) (a : C) :
    D.dec a = DirectSum.of (fun i => D.deg i) 0 ⟨a - D.pr a, D.sub_mem_zero a⟩
      + DirectSum.of (fun i => D.deg i) (-1) ⟨D.pr a, D.pr_mem a⟩ := rfl

noncomputable instance Data.decomposition (D : Data k C) : DirectSum.Decomposition D.deg :=
  DirectSum.Decomposition.ofLinearMap D.deg D.dec
    (by
      ext a
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [D.dec_apply, map_add, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
      exact sub_add_cancel a (D.pr a))
    (by
      refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of]
      by_cases hi : i = 0
      · subst hi
        have h : D.pr (x : C) = 0 := x.2.1 (by decide)
        have e1 : (⟨(x : C) - D.pr x, D.sub_mem_zero x⟩ : D.deg 0) = x :=
          Subtype.ext (by simp [h])
        have e2 : (⟨D.pr (x : C), D.pr_mem x⟩ : D.deg (-1)) = 0 := Subtype.ext h
        rw [D.dec_apply, e1, e2, map_zero, add_zero]
      · by_cases hi' : i = -1
        · subst hi'
          have h : D.pr (x : C) = x := x.2.2 (by decide)
          have e1 : (⟨(x : C) - D.pr x, D.sub_mem_zero x⟩ : D.deg 0) = 0 :=
            Subtype.ext (by simp [h])
          have e2 : (⟨D.pr (x : C), D.pr_mem x⟩ : D.deg (-1)) = x := Subtype.ext h
          rw [D.dec_apply, e1, e2, map_zero, zero_add]
        · have hx0 : x = 0 := Subtype.ext (D.eq_zero_of_mem hi hi' x.2)
          rw [hx0]
          simp)

lemma Data.pr_one (D : Data k C) : D.pr 1 = 0 := by
  have h := D.pr_mul 1 1
  rw [mul_one, one_mul, mul_one] at h
  linear_combination (-1 : C) * h

lemma Data.mul_eq_zero (D : Data k C) {a b : C} (ha : D.pr a = a) (hb : D.pr b = b) :
    a * b = 0 := by
  have h := D.pr_pr a b
  rwa [ha, hb] at h

instance Data.gradedMonoid (D : Data k C) : SetLike.GradedMonoid D.deg where
  one_mem := ⟨fun _ => D.pr_one, fun h => absurd rfl h⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [D.pr_mul]
      by_cases hi : i = -1
      · have hj : j ≠ 0 := by omega
        have hi0 : i ≠ 0 := by omega
        rw [hb2 hj, ha2 hi0, D.mul_eq_zero (ha2 hi0) (hb2 hj), add_zero]
      · by_cases hj : j = -1
        · have hi0 : i ≠ 0 := by omega
          have ha0 : a = 0 := (ha2 hi0).symm.trans (ha1 hi)
          rw [ha0, map_zero, zero_mul, zero_mul, add_zero]
        · rw [ha1 hi, hb1 hj, mul_zero, zero_mul, add_zero]
    · rw [D.pr_mul]
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by omega
        rw [hb2 hj, ha1 (by omega), zero_mul, add_zero]
      · by_cases hj : j = 0
        · rw [hb1 (by omega), ha2 hi, mul_zero, zero_add]
        · rw [hb2 hj, ha2 hi, D.mul_eq_zero (ha2 hi) (hb2 hj), add_zero]

noncomputable instance Data.gradedAlgebra (D : Data k C) : GradedAlgebra D.deg :=
  { toGradedMonoid := D.gradedMonoid
    toDecomposition := D.decomposition }

lemma Data.homog (D : Data k C) (I : Ideal C) (h : ∀ r ∈ I, D.pr r ∈ I) :
    Ideal.IsHomogeneous D.deg I := by
  intro i r hr
  change (((D.dec r) i : D.deg i) : C) ∈ I
  rw [D.dec_apply, DirectSum.add_apply, Submodule.coe_add]
  by_cases hi : i = 0
  · subst hi
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide)]
    simpa using I.sub_mem hr (h r hr)
  · by_cases hi' : i = -1
    · subst hi'
      rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide)]
      simpa using h r hr
    · rw [DirectSum.of_eq_of_ne _ _ _ hi, DirectSum.of_eq_of_ne _ _ _ hi']
      simp

/-- The cdga attached to the data. -/
noncomputable abbrev Data.cdga (D : Data k C) : CDGA k where
  carrier := C
  ring := CommRing.toRing
  algebra := inferInstance
  deg := D.deg
  graded := D.gradedAlgebra
  d := D.d
  d_mem := by
    intro i a ha
    refine ⟨fun _ => D.pr_d a, fun h => ?_⟩
    rw [D.d_of a (ha.1 (by omega)), map_zero]
  d_d := fun a => D.d_of _ (D.pr_d a)
  leibniz := by
    intro i a b ha
    by_cases hi : i = 0
    · subst hi
      have h : D.pr a = 0 := ha.1 (by decide)
      rw [D.leib0 a b h, D.d_of a h]
      simp
    · by_cases hi' : i = -1
      · subst hi'
        have h : D.pr a = a := ha.2 (by decide)
        rw [D.leib1 a b h]
        simp [sub_eq_add_neg]
      · have ha0 : a = 0 := D.eq_zero_of_mem hi hi' ha
        rw [ha0]
        simp
  comm := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · subst hi
      simp [mul_comm]
    · by_cases hj : j = 0
      · subst hj
        simp [mul_comm]
      · rw [D.mul_eq_zero (ha.2 hi) (hb.2 hj), D.mul_eq_zero (hb.2 hj) (ha.2 hi)]
        simp
  sq_zero := by
    intro i a ha hodd
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hodd
    exact D.mul_eq_zero (ha.2 hi) (ha.2 hi)

/-- The carrier of `A`: `k[x] ⊕ k[x] y` with `y ^ 2 = 0`. -/
abbrev TA (k : Type) [Field k] : Type := TrivSqZeroExt (Polynomial k) (Polynomial k)

/-- The carrier of `B`: `k[x] / (x ^ 2)`. -/
abbrev TB (k : Type) [Field k] : Type := Polynomial k ⧸ Ideal.span {(X : Polynomial k) ^ 2}

noncomputable def dataA (k : Type) [Field k] : Data k (TA k) where
  pr :=
    { toFun := fun a => TrivSqZeroExt.inr a.snd
      map_add' := by intro a b; ext <;> simp
      map_smul' := by intro c a; ext <;> simp }
  d :=
    { toFun := fun a => TrivSqZeroExt.inl (X ^ 2 * a.snd)
      map_add' := by intro a b; ext <;> simp [mul_add]
      map_smul' := by intro c a; ext <;> simp }
  pr_mul := by
    intro a b
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [mul_comm]
  pr_pr := by intro a b; simp
  pr_idem := by intro a; simp
  pr_d := by intro a; simp
  d_of := by
    intro a h
    have h' : a.snd = 0 := by
      have := congrArg TrivSqZeroExt.snd h
      simpa using this
    simp [h']
  leib0 := by
    intro a b h
    have h' : a.snd = 0 := by
      have := congrArg TrivSqZeroExt.snd h
      simpa using this
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [h']
      ring
    · simp [h']
  leib1 := by
    intro a b h
    have h' : a.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst h
      simpa using this.symm
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [h']
      ring
    · simp [h']
      ring

@[simp] lemma dataA_pr (k : Type) [Field k] (a : TA k) :
    (dataA k).pr a = TrivSqZeroExt.inr a.snd := rfl

@[simp] lemma dataA_d (k : Type) [Field k] (a : TA k) :
    (dataA k).d a = TrivSqZeroExt.inl (X ^ 2 * a.snd) := rfl

noncomputable def dataB (k : Type) [Field k] : Data k (TB k) where
  pr := 0
  d := 0
  pr_mul := by simp
  pr_pr := by simp
  pr_idem := by simp
  pr_d := by simp
  d_of := by simp
  leib0 := by simp
  leib1 := by simp

@[simp] lemma dataB_pr (k : Type) [Field k] (b : TB k) : (dataB k).pr b = 0 := rfl

@[simp] lemma dataB_d (k : Type) [Field k] (b : TB k) : (dataB k).d b = 0 := rfl

noncomputable def evA (k : Type) [Field k] : TA k →+* k :=
  (Polynomial.evalRingHom 0).comp
    (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).toRingHom

lemma evA_apply (k : Type) [Field k] (a : TA k) : evA k a = a.fst.eval 0 := rfl

noncomputable def evB (k : Type) [Field k] : TB k →+* k :=
  Ideal.Quotient.lift (Ideal.span {(X : Polynomial k) ^ 2}) (Polynomial.evalRingHom 0) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp)

lemma evB_mk (k : Type) [Field k] (p : Polynomial k) :
    evB k (Ideal.Quotient.mk (Ideal.span {(X : Polynomial k) ^ 2}) p) = p.eval 0 := rfl

noncomputable def phi (k : Type) [Field k] : TA k →ₐ[k] TB k :=
  (Ideal.Quotient.mkₐ k (Ideal.span {(X : Polynomial k) ^ 2})).comp
    (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k))

lemma phi_apply (k : Type) [Field k] (a : TA k) :
    phi k a = Ideal.Quotient.mk (Ideal.span {(X : Polynomial k) ^ 2}) a.fst := rfl

lemma mk_eq_zero_iff (k : Type) [Field k] (p : Polynomial k) :
    Ideal.Quotient.mk (Ideal.span {(X : Polynomial k) ^ 2}) p = 0 ↔ X ^ 2 ∣ p := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma mA_max (k : Type) [Field k] : (RingHom.ker (evA k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evA k)
    (fun c => ⟨TrivSqZeroExt.inl (C c), by simp [evA_apply]⟩)

lemma mA_two (k : Type) [Field k] : (RingHom.ker (evA k)).IsTwoSided := inferInstance

lemma nB_max (k : Type) [Field k] : (RingHom.ker (evB k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evB k)
    (fun c => ⟨Ideal.Quotient.mk _ (C c), by simp [evB_mk]⟩)

lemma nB_two (k : Type) [Field k] : (RingHom.ker (evB k)).IsTwoSided := inferInstance

lemma mA_homog (k : Type) [Field k] :
    Ideal.IsHomogeneous (dataA k).deg (RingHom.ker (evA k)) :=
  (dataA k).homog _ (fun r _ => by
    rw [RingHom.mem_ker, evA_apply]
    simp)

lemma mA_d (k : Type) [Field k] :
    ∀ a ∈ RingHom.ker (evA k), (dataA k).d a ∈ RingHom.ker (evA k) := by
  intro a _
  rw [RingHom.mem_ker, evA_apply]
  simp

lemma nB_homog (k : Type) [Field k] :
    Ideal.IsHomogeneous (dataB k).deg (RingHom.ker (evB k)) :=
  (dataB k).homog _ (fun r _ => by simp)

lemma nB_d (k : Type) [Field k] :
    ∀ b ∈ RingHom.ker (evB k), (dataB k).d b ∈ RingHom.ker (evB k) := by
  intro b _
  simp

lemma phi_deg (k : Type) [Field k] :
    ∀ (i : ℤ) (a : TA k), a ∈ (dataA k).deg i → phi k a ∈ (dataB k).deg i := by
  intro i a ha
  refine ⟨fun _ => rfl, fun hi => ?_⟩
  have h := ha.2 hi
  have h' : a.fst = 0 := by
    have := congrArg TrivSqZeroExt.fst h
    simpa using this.symm
  rw [phi_apply, h']
  simp

lemma phi_d (k : Type) [Field k] :
    ∀ a : TA k, phi k ((dataA k).d a) = (dataB k).d (phi k a) := by
  intro a
  rw [dataB_d, dataA_d, phi_apply, mk_eq_zero_iff]
  simp

lemma phi_qi (k : Type) [Field k] :
    InducesQuasiIso (dataA k).d (dataB k).d (phi k).toLinearMap ⊥ ⊥ := by
  constructor
  · intro y _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨TrivSqZeroExt.inl p, by simp, 0, ?_⟩
    simp [phi_apply]
  · rintro x hx ⟨z, hz⟩
    rw [Submodule.mem_bot, dataA_d] at hx
    have hs : x.snd = 0 := by
      have := congrArg TrivSqZeroExt.fst hx
      simpa using this
    rw [Submodule.mem_bot, dataB_d, sub_zero, AlgHom.toLinearMap_apply, phi_apply,
      mk_eq_zero_iff] at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨TrivSqZeroExt.inr r, ?_⟩
    rw [Submodule.mem_bot, dataA_d]
    ext
    · simp [hr]
    · simp [hs]

lemma phi_m (k : Type) [Field k] :
    ∀ a ∈ RingHom.ker (evA k), phi k a ∈ RingHom.ker (evB k) := by
  intro a ha
  rw [RingHom.mem_ker, evA_apply] at ha
  rw [RingHom.mem_ker, phi_apply, evB_mk, ha]

lemma y_d_mem (k : Type) [Field k] :
    (dataA k).d (TrivSqZeroExt.inr 1) ∈ sq (k := k) (RingHom.ker (evA k)) := by
  refine Submodule.subset_span ⟨TrivSqZeroExt.inl X, ?_, TrivSqZeroExt.inl X, ?_, ?_⟩
  · simp [RingHom.mem_ker, evA_apply]
  · simp [RingHom.mem_ker, evA_apply]
  · ext <;> simp [pow_two]

lemma y_phi (k : Type) [Field k] :
    (phi k).toLinearMap (TrivSqZeroExt.inr 1) - (dataB k).d 0
      ∈ sq (k := k) (RingHom.ker (evB k)) := by
  have h0 : (phi k).toLinearMap (TrivSqZeroExt.inr 1) - (dataB k).d 0 = 0 := by
    rw [dataB_d, sub_zero, AlgHom.toLinearMap_apply, phi_apply, TrivSqZeroExt.fst_inr, map_zero]
  rw [h0]
  exact zero_mem _

lemma sq_snd (k : Type) [Field k] (x : TA k) (hx : x ∈ sq (k := k) (RingHom.ker (evA k))) :
    x.snd.eval 0 = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [RingHom.mem_ker, evA_apply] at ha hb
    simp [ha, hb]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

lemma y_not (k : Type) [Field k] (w : TA k) :
    TrivSqZeroExt.inr 1 - (dataA k).d w ∉ sq (k := k) (RingHom.ker (evA k)) := by
  intro h
  have := sq_snd k _ h
  simp at this

end OMA.W314916

open OMA.W314916

theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ h
  have H := h (dataA k).cdga (dataB k).cdga (RingHom.ker (evA k)) (RingHom.ker (evB k)) (phi k)
    (fun i hi => (dataA k).deg_eq_bot (by omega) (by omega))
    (fun i hi => (dataB k).deg_eq_bot (by omega) (by omega))
    (mA_max k) (mA_two k) (mA_homog k) (mA_d k)
    (nB_max k) (nB_two k) (nB_homog k) (nB_d k)
    (phi_deg k) (phi_d k) (phi_qi k) (phi_m k)
  obtain ⟨w, hw⟩ := H.2 (TrivSqZeroExt.inr 1) (y_d_mem k) ⟨0, y_phi k⟩
  exact y_not k w hw
