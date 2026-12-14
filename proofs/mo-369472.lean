import OMAStatements.S_mo_369472

/-!
Crux. Let k be any field, let P = k[v] and A = k[v,v⁻¹], and let
R(B) = {p ∈ B[s] | p(0) = p(1)} for a commutative ring B.
For every invertible R(P)-module N, its extension of scalars to R(A)
is not isomorphic to the R(A)-module
{p ∈ A[s] | p(1) = v p(0)}.
The normalization of the node has two sections at 0 and 1. A line
bundle over P[s] is trivial. Its gluing between the two sections is
then a unit of P. Any change of basis over A[s] has identical
evaluations at 0 and 1, whereas v is not the image of a unit of P.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open scoped Pointwise TensorProduct

namespace OMA.Mo369472

noncomputable section

open Polynomial

private abbrev node (A : Type*) [CommRing A] : Subring (Polynomial A) :=
  (evalRingHom (0 : A)).eqLocus (evalRingHom 1)

private abbrev twisted {A : Type*} [CommRing A] (u : Aˣ) :
    Submodule (node A) (Polynomial A) where
  carrier := {p | p.eval 1 = (u : A) * p.eval 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change p.eval 1 = _ at hp
    change q.eval 1 = _ at hq
    change (p + q).eval 1 = _
    simp only [eval_add, hp, hq, mul_add]
  smul_mem' r p hp := by
    change p.eval 1 = _ at hp
    have hr : (r : Polynomial A).eval 0 = (r : Polynomial A).eval 1 := r.property
    change ((r : Polynomial A) * p).eval 1 = _
    rw [show r • p = (r : Polynomial A) * p from rfl, eval_mul, eval_mul, hp, hr]
    ring

private def interpolate {A : Type*} [CommRing A] (a : A) : Polynomial A :=
  1 + C (a - 1) * X

private lemma interpolate_zero {A : Type*} [CommRing A] (a : A) :
    (interpolate a).eval 0 = 1 := by simp [interpolate]

private lemma interpolate_one {A : Type*} [CommRing A] (a : A) :
    (interpolate a).eval 1 = a := by simp [interpolate]

private lemma interpolate_mem {A : Type*} [CommRing A] (u : Aˣ) :
    interpolate (u : A) ∈ twisted u := by
  change (interpolate (u : A)).eval 1 = (u : A) * (interpolate (u : A)).eval 0
  simp [interpolate_zero, interpolate_one]

private lemma mem_node_one {A : Type*} [CommRing A] {p : Polynomial A} :
    p ∈ (1 : Submodule (node A) (Polynomial A)) ↔ p.eval 0 = p.eval 1 := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property
  · exact fun h ↦ ⟨⟨p, h⟩, rfl⟩

private lemma eval_eq_of_mem_mul {A : Type*} [CommRing A] {u : Aˣ}
    {p q : Polynomial A} (hp : p ∈ twisted u) (hq : q ∈ twisted u⁻¹) :
    (p * q).eval 0 = (p * q).eval 1 := by
  change p.eval 1 = (u : A) * p.eval 0 at hp
  change q.eval 1 = (↑u⁻¹ : A) * q.eval 0 at hq
  rw [eval_mul, eval_mul, hp, hq, mul_mul_mul_comm, Units.mul_inv, one_mul]

private lemma twisted_mul {A : Type*} [CommRing A] (u : Aˣ) :
    twisted u * twisted u⁻¹ = 1 := by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ hp _ hq ↦ mem_node_one.mpr (eval_eq_of_mem_mul hp hq)
  rw [Submodule.one_le]
  let a := interpolate (u : A)
  let b := interpolate (↑u⁻¹ : A)
  let p := a * b
  let w := 1 - p
  have ha : a ∈ twisted u := interpolate_mem u
  have hb : b ∈ twisted u⁻¹ := interpolate_mem u⁻¹
  have hp0 : p.eval 0 = 1 := by simp [p, a, b, interpolate_zero]
  have hp1 : p.eval 1 = 1 := (eval_eq_of_mem_mul ha hb).symm.trans hp0
  have hw0 : w.eval 0 = 0 := by simp [w, hp0]
  have hw1 : w.eval 1 = 0 := by simp [w, hp1]
  have hw (v : Aˣ) : w ∈ twisted v := by
    change w.eval 1 = (v : A) * w.eval 0
    simp [hw0, hw1]
  let r : node A := ⟨2 - p, by
    change (2 - p).eval 0 = (2 - p).eval 1
    simp [hp0, hp1]⟩
  have hm := Submodule.mul_mem_mul ha ((twisted u⁻¹).smul_mem r hb)
  have hw' := Submodule.mul_mem_mul (hw u) (hw u⁻¹)
  convert (twisted u * twisted u⁻¹).add_mem hm hw' using 1
  change 1 = a * ((2 - p) * b) + w * w
  unfold p w
  ring

private def twistedUnit {A : Type*} [CommRing A] (u : Aˣ) :
    (Submodule (node A) (Polynomial A))ˣ :=
  Units.mkOfMulEqOne _ _ (twisted_mul u)

private lemma twisted_invertible {A : Type*} [CommRing A] (u : Aˣ) :
    Module.Invertible (node A) (twisted u) :=
  inferInstanceAs (Module.Invertible (node A) (twistedUnit u))

private lemma twisted_not_trivial {A : Type*} [CommRing A] [IsDomain A]
    (u : Aˣ) (hu : u ≠ 1) :
    ¬ Nonempty (twisted u ≃ₗ[node A] node A) := by
  rintro ⟨e⟩
  let m : twisted u := e.symm 1
  have hdiv (p : Polynomial A) (hp : p ∈ twisted u) : (m : Polynomial A) ∣ p := by
    refine ⟨e ⟨p, hp⟩, ?_⟩
    have h := e.symm.map_smul (e ⟨p, hp⟩) (1 : node A)
    rw [smul_eq_mul, mul_one, e.symm_apply_apply] at h
    exact (congrArg Subtype.val h).trans (mul_comm _ _)
  have hm : IsUnit (m : Polynomial A) := by
    apply isUnit_of_dvd_one
    have h : (1 : Polynomial A) ∈ twisted u * twisted u⁻¹ := by
      rw [twisted_mul]
      exact mem_node_one.mpr (by simp)
    exact Submodule.mul_induction_on h
      (fun p hp q _ ↦ (hdiv p hp).mul_right q) (fun _ _ hp hq ↦ dvd_add hp hq)
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp hm
  have h := m.property
  change (m : Polynomial A).eval 1 = (u : A) * (m : Polynomial A).eval 0 at h
  rw [← he, eval_C, eval_C] at h
  exact hu (Units.ext (mul_right_cancel₀ hc.ne_zero (by simpa using h.symm)))


private lemma eval_mem_of_product {A : Type*} [CommRing A]
    (I J : Submodule (node A) (Polynomial A)) (hIJ : I * J = 1) (r : A) :
    ∃ p ∈ I, p.eval r = 1 := by
  have hone : (1 : Polynomial A) ∈ I * J := by
    rw [hIJ]
    exact mem_node_one.mpr (by simp)
  have h (x : Polynomial A) (hx : x ∈ I * J) :
      ∃ p ∈ I, p.eval r = x.eval r := by
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro p hp q _
      let c : node A := ⟨C (q.eval r), by simp⟩
      refine ⟨c • p, I.smul_mem c hp, ?_⟩
      change (C (q.eval r) * p).eval r = (p * q).eval r
      simp [mul_comm]
    · rintro p q ⟨a, ha, heqa⟩ ⟨b, hb, heqb⟩
      exact ⟨a + b, I.add_mem ha hb, by simp [heqa, heqb]⟩
  simpa using h 1 hone

private lemma mem_of_eval_zero {A : Type*} [CommRing A]
    (I J : Submodule (node A) (Polynomial A)) (hIJ : I * J = 1)
    {p : Polynomial A} (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) : p ∈ I := by
  have hone : (1 : Polynomial A) ∈ I * J := by
    rw [hIJ]
    exact mem_node_one.mpr (by simp)
  have h (x : Polynomial A) (hx : x ∈ I * J) : x * p ∈ I := by
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b _
      let c : node A := ⟨b * p, by
        change (b * p).eval 0 = (b * p).eval 1
        simp [h0, h1]⟩
      have hc := I.smul_mem c ha
      change (b * p) * a ∈ I at hc
      rwa [mul_comm (b * p) a, ← mul_assoc] at hc
    · exact fun a b ha hb ↦ by rw [add_mul]; exact I.add_mem ha hb
  simpa using h 1 hone

private lemma twisted_classification {A : Type*} [CommRing A]
    (I : (Submodule (node A) (Polynomial A))ˣ) :
    ∃ u : Aˣ, (I : Submodule (node A) (Polynomial A)) = twisted u := by
  let M : Submodule (node A) (Polynomial A) := I
  let J : Submodule (node A) (Polynomial A) := ↑I⁻¹
  have hMJ : M * J = 1 := I.mul_inv
  have hJM : J * M = 1 := I.inv_mul
  obtain ⟨p, hp, hp0⟩ := eval_mem_of_product M J hMJ 0
  obtain ⟨q, hq, hq1⟩ := eval_mem_of_product J M hJM 1
  have hpair (a b : Polynomial A) (ha : a ∈ M) (hb : b ∈ J) :
      a.eval 0 * b.eval 0 = a.eval 1 * b.eval 1 := by
    have h := Submodule.mul_mem_mul ha hb
    rw [hMJ] at h
    simpa only [eval_mul] using mem_node_one.mp h
  have hq0 : q.eval 0 = p.eval 1 := by simpa [hp0, hq1] using hpair p q hp hq
  have hrel (a : Polynomial A) (ha : a ∈ M) :
      a.eval 1 = p.eval 1 * a.eval 0 := by
    simpa [hq0, hq1, mul_comm] using (hpair a q ha hq).symm
  obtain ⟨a, ha, ha1⟩ := eval_mem_of_product M J hMJ 1
  let u : Aˣ := Units.mkOfMulEqOne (p.eval 1) (a.eval 0) ((hrel a ha).symm.trans ha1)
  refine ⟨u, le_antisymm hrel ?_⟩
  intro b hb
  change b.eval 1 = p.eval 1 * b.eval 0 at hb
  let c : node A := ⟨C (b.eval 0), by simp⟩
  have hc := M.smul_mem c hp
  have hz0 : (b - c • p).eval 0 = 0 := by
    change (b - C (b.eval 0) * p).eval 0 = 0
    simp [hp0]
  have hz1 : (b - c • p).eval 1 = 0 := by
    change (b - C (b.eval 0) * p).eval 1 = 0
    simp [hb, mul_comm]
  have hz := mem_of_eval_zero M J hMJ hz0 hz1
  simpa only [sub_add_cancel] using M.add_mem hz hc

private lemma invertible_twisted {A : Type*} [CommRing A] [IsDomain A]
    [IsGCDMonoid (Polynomial A)] (N : Type*) [AddCommGroup N] [Module (node A) N]
    [Module.Invertible (node A) N] :
    ∃ u : Aˣ, Nonempty (N ≃ₗ[node A] twisted u) := by
  let c := CommRing.Pic.mk (node A) N
  have hc : c ∈ CommRing.relPic (node A) (Polynomial A) := by
    change CommRing.Pic.mapAlgebra (node A) (Polynomial A) c = 1
    exact Subsingleton.elim _ _
  rw [← Submodule.range_unitsToPic] at hc
  obtain ⟨I, hI⟩ := hc
  obtain ⟨u, hu⟩ := twisted_classification I
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_mk_iff.mp hI
  exact ⟨u, ⟨e.symm.trans (LinearEquiv.ofEq _ _ hu)⟩⟩


private lemma twisted_mul_le {A : Type*} [CommRing A] (u v : Aˣ) :
    twisted u * twisted v ≤ twisted (u * v) := by
  apply Submodule.mul_le.mpr
  intro a ha b hb
  change a.eval 1 = (u : A) * a.eval 0 at ha
  change b.eval 1 = (v : A) * b.eval 0 at hb
  change (a * b).eval 1 = ((u * v : Aˣ) : A) * (a * b).eval 0
  rw [eval_mul, eval_mul, ha, hb, Units.val_mul, mul_mul_mul_comm]

private lemma twisted_mul_eq {A : Type*} [CommRing A] (u v : Aˣ) :
    twisted u * twisted v = twisted (u * v) := by
  refine le_antisymm (twisted_mul_le u v) ?_
  have h := twisted_mul_le u⁻¹ (u * v)
  rw [inv_mul_cancel_left] at h
  simpa only [← mul_assoc, twisted_mul, one_mul] using
    (mul_le_mul' (le_refl (twisted u)) h)

private def twistedPic {A : Type*} [CommRing A] : Aˣ →* CommRing.Pic (node A) :=
  (Submodule.unitsToPic (node A) (Polynomial A)).comp
    { toFun := twistedUnit
      map_one' := by
        apply Units.ext
        exact SetLike.ext fun p ↦ by
          change p ∈ twisted (1 : Aˣ) ↔ p ∈ (1 : Submodule (node A) (Polynomial A))
          rw [mem_node_one]
          change p.eval 1 = (↑(1 : Aˣ) : A) * p.eval 0 ↔ _
          rw [Units.val_one, one_mul, eq_comm]
      map_mul' := fun u v ↦ Units.ext (twisted_mul_eq u v).symm }

private lemma twistedPic_injective {A : Type*} [CommRing A] [IsDomain A] :
    Function.Injective (twistedPic (A := A)) := by
  intro u v he
  have h : twistedPic (u * v⁻¹) = 1 := by
    rw [map_mul, map_inv, he, mul_inv_cancel]
  by_contra hne
  letI := twisted_invertible (u * v⁻¹)
  exact twisted_not_trivial _ (by simpa [mul_inv_eq_one] using hne)
    (CommRing.Pic.mk_eq_one_iff.mp h)

private def nodeMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    node A →+* node B where
  toFun r := ⟨(r : Polynomial A).map f, by
    change ((r : Polynomial A).map f).eval 0 = ((r : Polynomial A).map f).eval 1
    rw [eval_zero_map, eval_one_map]
    exact congrArg f r.property⟩
  map_zero' := Subtype.ext (Polynomial.map_zero f)
  map_one' := Subtype.ext (Polynomial.map_one f)
  map_add' a b := Subtype.ext (Polynomial.map_add f)
  map_mul' a b := Subtype.ext (Polynomial.map_mul f)

private def twistedMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (u : Aˣ) :
    letI : Module (node A) (twisted (Units.map f.toMonoidHom u)) :=
      Module.compHom _ (nodeMap f)
    twisted u →ₗ[node A] twisted (Units.map f.toMonoidHom u) := by
  letI : Module (node A) (twisted (Units.map f.toMonoidHom u)) :=
    Module.compHom _ (nodeMap f)
  refine
    { toFun := fun p ↦ ⟨(p : Polynomial A).map f, ?_⟩
      map_add' := fun p q ↦ Subtype.ext (Polynomial.map_add f)
      map_smul' := fun r p ↦ ?_ }
  · change ((p : Polynomial A).map f).eval 1 =
      f (u : A) * ((p : Polynomial A).map f).eval 0
    rw [eval_one_map, eval_zero_map, ← map_mul]
    exact congrArg f p.property
  · apply Subtype.ext
    exact Polynomial.map_mul f


private def twistedBaseChange {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (u : Aˣ) :
    letI : Algebra (node A) (node B) := (nodeMap f).toAlgebra
    (node B ⊗[node A] twisted u) ≃ₗ[node B] twisted (Units.map f.toMonoidHom u) := by
  letI : Algebra (node A) (node B) := (nodeMap f).toAlgebra
  let v := Units.map f.toMonoidHom u
  letI : Module (node A) (twisted v) := Module.compHom _ (nodeMap f)
  letI : IsScalarTower (node A) (node B) (twisted v) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI := twisted_invertible u
  letI := twisted_invertible v
  let l := LinearMap.liftBaseChange (node B) (twistedMap f u)
  refine LinearEquiv.ofBijective l (Module.Invertible.bijective_of_surjective (f := l) ?_)
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro p _
  have hone : (1 : Polynomial A) ∈ twisted u * twisted u⁻¹ := by
    rw [twisted_mul]
    exact mem_node_one.mpr (by simp)
  have h (r : Polynomial A) (hr : r ∈ twisted u * twisted u⁻¹) :
      ∃ q ∈ LinearMap.range l, (q : Polynomial B) = r.map f * (p : Polynomial B) := by
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      have hb' : b.map f ∈ twisted v⁻¹ := by
        have ht : b.map f ∈ twisted (Units.map f.toMonoidHom u⁻¹) :=
          (twistedMap f u⁻¹ ⟨b, hb⟩).property
        simpa only [map_inv] using ht
      let c : node B := ⟨(p : Polynomial B) * b.map f,
        eval_eq_of_mem_mul p.property hb'⟩
      refine ⟨l (c ⊗ₜ ⟨a, ha⟩), ⟨_, rfl⟩, ?_⟩
      rw [show l (c ⊗ₜ ⟨a, ha⟩) = c • twistedMap f u ⟨a, ha⟩ from
        LinearMap.liftBaseChange_tmul _ _ _ _]
      change (p : Polynomial B) * b.map f * a.map f =
        (a * b).map f * (p : Polynomial B)
      rw [Polynomial.map_mul]
      ring
    · rintro a b ⟨x, hx, hex⟩ ⟨y, hy, hey⟩
      refine ⟨x + y, (LinearMap.range l).add_mem hx hy, ?_⟩
      change (x : Polynomial B) + (y : Polynomial B) =
        (a + b).map f * (p : Polynomial B)
      rw [hex, hey, Polynomial.map_add, add_mul]
  obtain ⟨q, hq, hqp⟩ := h 1 hone
  have he : q = p := Subtype.ext (by simpa using hqp)
  simpa only [he] using hq

private lemma twisted_base_change_pic {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (u : Aˣ) :
    CommRing.Pic.mapRingHom (nodeMap f) (twistedPic u) = twistedPic (Units.map f.toMonoidHom u) := by
  letI : Algebra (node A) (node B) := (nodeMap f).toAlgebra
  letI := twisted_invertible u
  letI := twisted_invertible (Units.map f.toMonoidHom u)
  change CommRing.Pic.mapAlgebra (node A) (node B) (twistedPic u) = _
  rw [CommRing.Pic.mapAlgebra_apply]
  change CommRing.Pic.mk (node B) (node B ⊗[node A] (twistedPic u)) =
    CommRing.Pic.mk (node B) (twistedUnit (Units.map f.toMonoidHom u))
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨
    (LinearEquiv.baseChange (node A) (node B) _ _
      (CommRing.Pic.mk.linearEquiv (node A) (twistedUnit u))).trans
      (twistedBaseChange f u)⟩


private abbrev coordinateRing (k : Type*) [Field k] :=
  Localization.Away (X : Polynomial k)

private lemma coordinate_not_from_unit (k : Type*) [Field k] (u : (Polynomial k)ˣ) :
    algebraMap (Polynomial k) (coordinateRing k) (u : Polynomial k) ≠
      algebraMap (Polynomial k) (coordinateRing k) X := by
  intro h
  have hi := IsLocalization.injective (coordinateRing k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := k)))
  exact not_isUnit_X (hi h ▸ u.isUnit)

private lemma node_crux (k : Type*) [Field k] (v : (coordinateRing k)ˣ)
    (hv : (v : coordinateRing k) = algebraMap (Polynomial k) (coordinateRing k) X)
    (N : CommRing.Pic (node (Polynomial k))) :
    CommRing.Pic.mapRingHom (nodeMap (algebraMap (Polynomial k) (coordinateRing k))) N ≠
      twistedPic v := by
  letI : IsDomain (coordinateRing k) := IsLocalization.Away.isDomain (R := Polynomial k) (coordinateRing k) X_ne_zero
  obtain ⟨u, ⟨e⟩⟩ := invertible_twisted (A := Polynomial k) N
  have he : N = twistedPic u := CommRing.Pic.ext_iff.mpr
    ⟨e.trans (CommRing.Pic.mk.linearEquiv (node (Polynomial k)) (twistedUnit u)).symm⟩
  rw [he, twisted_base_change_pic]
  intro h
  have h' := twistedPic_injective h
  exact coordinate_not_from_unit k u ((congrArg Units.val h').trans hv)

private def conductor {A : Type*} [CommRing A] (p : Polynomial A) : node A :=
  ⟨X * (X - 1) * p, by change (X * (X - 1) * p).eval 0 = _; simp⟩

private lemma conductor_dvd_of_eval_zero {A : Type*} [CommRing A]
    (p : Polynomial A) (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    X * (X - 1) ∣ p := by
  have hX : X ∣ p := (X_dvd_iff).mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨q, rfl⟩ := hX
  have hq : q.eval 1 = 0 := by simpa using h1
  obtain ⟨r, hr⟩ := (dvd_iff_isRoot.mpr hq : X - C 1 ∣ q)
  refine ⟨r, ?_⟩
  rw [hr, C_1, mul_assoc]

private lemma node_field_lift {A K : Type*} [CommRing A] [Field K]
    (h : node A →+* K) :
    ∃ g : Polynomial A →+* K, g.comp (node A).subtype = h := by
  let d := conductor (1 : Polynomial A)
  have hmul (p q : Polynomial A) : conductor p * conductor q = d * conductor (p * q) := by
    ext1
    change (X * (X - 1) * p) * (X * (X - 1) * q) =
      (X * (X - 1) * 1) * (X * (X - 1) * (p * q))
    ring
  have hres (p : node A) : conductor (p : Polynomial A) = d * p := by
    ext1
    change X * (X - 1) * (p : Polynomial A) = X * (X - 1) * 1 * (p : Polynomial A)
    rw [mul_one]
  by_cases hd : h d = 0
  · let g := h.comp (C.codRestrict (node A) fun a ↦ by simp)
    refine ⟨g.comp (evalRingHom 0), ?_⟩
    ext p
    let c : node A := ⟨C ((p : Polynomial A).eval 0), by simp⟩
    change h c = h p
    let z := p - c
    have hz0 : (z : Polynomial A).eval 0 = 0 := by
      change ((p : Polynomial A) - C ((p : Polynomial A).eval 0)).eval 0 = 0
      simp
    have hz1 : (z : Polynomial A).eval 1 = 0 := by
      change ((p : Polynomial A) - C ((p : Polynomial A).eval 0)).eval 1 = 0
      have hp : (p : Polynomial A).eval 0 = (p : Polynomial A).eval 1 := p.property
      rw [eval_sub, eval_C, hp, sub_self]
    obtain ⟨w, hw⟩ := conductor_dvd_of_eval_zero (z : Polynomial A) hz0 hz1
    have hz : z = conductor w := Subtype.ext hw
    have hs : h z * h z = 0 := by rw [hz, ← map_mul, hmul, map_mul, hd, zero_mul]
    exact (sub_eq_zero.mp (show h p - h c = 0 from by
      simpa only [z, map_sub] using (mul_self_eq_zero.mp hs))).symm
  · refine ⟨{
      toFun := fun p ↦ h (conductor p) / h d
      map_one' := div_self hd
      map_zero' := ?_
      map_add' := ?_
      map_mul' := ?_ }, ?_⟩
    · intro p q
      have h := congrArg h (hmul p q)
      rw [map_mul, map_mul] at h
      field_simp [hd]
      exact (mul_comm _ _).trans h.symm
    · rw [show conductor (0 : Polynomial A) = 0 from Subtype.ext (by simp [conductor]), map_zero,
        zero_div]
    · intro p q
      rw [← add_div, ← map_add]
      exact congrArg (fun r : node A ↦ h r / h d) (Subtype.ext (by simp [conductor, mul_add]))
    · ext p
      change h (conductor (p : Polynomial A)) / h d = h p
      rw [hres, map_mul, mul_comm, mul_div_cancel_right₀ _ hd]

universe u

private def specPushforwardGamma {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom := by
  refine (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso f) _ ≪≫ ?_
  exact NatIso.ofComponents (fun M ↦ Iso.refl _) (fun η ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

private def specTildePullback {R S : CommRingCat.{u}} (f : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  ((tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := S))).ofNatIsoRight
      (specPushforwardGamma f).symm)

open OMA.S_mo_369472
open Scheme.Modules hiding pullback

private def pullbackUnit {S T : Scheme.{u}} (f : S ⟶ T) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit T.ringCatSheaf) ≅
      SheafOfModules.unit S.ringCatSheaf := by
  let F := TopologicalSpace.Opens.map f.base
  let b := (⊤ : T.Opens)
  letI : (Functor.fromPUnit.{0} b).Final :=
    Functor.final_fromPUnit_of_isTerminal (isTerminalTop)
  have hbot : F.obj b = (⊤ : S.Opens) := rfl
  have hterminal : IsTerminal (F.obj b) := hbot ▸ isTerminalTop
  letI : (Functor.fromPUnit.{0} (F.obj b)).Final :=
    Functor.final_fromPUnit_of_isTerminal hterminal
  letI : (Functor.fromPUnit.{0} b ⋙ F).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit.{0} (F.obj b))
      (Discrete.natIso fun _ ↦ Iso.refl _)
  letI : (TopologicalSpace.Opens.map f.base).Final :=
    Functor.final_of_final_comp (Functor.fromPUnit.{0} b) F
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  have hu : IsIso (SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := F) f.toRingCatSheafHom
  exact @asIso _ _ _ _ _ hu

private lemma unitLineBundle (S : Scheme.{u}) :
    IsLineBundle (SheafOfModules.unit S.ringCatSheaf) :=
  fun _ ↦ ⟨⊤, trivial, ⟨pullbackUnit _⟩⟩

private lemma isoLineBundle {S : Scheme.{u}} {M N : S.Modules}
    (e : M ≅ N) (h : IsLineBundle N) : IsLineBundle M := by
  intro s
  obtain ⟨U, hs, ⟨eU⟩⟩ := h s
  exact ⟨U, hs, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩

private lemma pullbackLineBundle {S T : Scheme.{u}} (f : S ⟶ T) {M : T.Modules}
    (h : IsLineBundle M) : IsLineBundle ((Scheme.Modules.pullback f).obj M) := by
  intro s
  obtain ⟨U, hs, ⟨e⟩⟩ := h (f s)
  refine ⟨f ⁻¹ᵁ U, hs, ⟨?_⟩⟩
  exact (pullbackComp _ f).app M ≪≫
    (pullbackCongr (morphismRestrict_ι f U).symm).app M ≪≫
    ((pullbackComp (morphismRestrict f U) U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback (morphismRestrict f U)).mapIso e ≪≫ pullbackUnit _

private def pullbackAlongSquare {U V S T : Scheme.{u}}
    {a : U ⟶ V} {b : U ⟶ S} {c : V ⟶ T} {d : S ⟶ T}
    (h : a ≫ c = b ≫ d) (M : T.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback c).obj M) ≅ (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback d).obj M) :=
  (pullbackComp a c).app M ≪≫ (pullbackCongr h).app M ≪≫ ((pullbackComp b d).app M).symm

private lemma twistedPic_normalization {A : Type*} [CommRing A] (v : Aˣ) :
    CommRing.Pic.mapRingHom (node A).subtype (twistedPic v) = 1 := by
  change twistedPic v ∈ CommRing.relPic (node A) (Polynomial A)
  rw [← Submodule.range_unitsToPic]
  exact ⟨twistedUnit v, rfl⟩

private def normalizationPullbackTrivial {A : Type u} [CommRing A] (v : Aˣ) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (node A).subtype))).obj
      (tilde (ModuleCat.of (node A) (twistedPic v))) ≅
      SheafOfModules.unit (Spec (CommRingCat.of (Polynomial A))).ringCatSheaf := by
  let f := CommRingCat.ofHom (node A).subtype
  letI := (node A).subtype.toAlgebra
  have h := twistedPic_normalization v
  change CommRing.Pic.mk (Polynomial A) (Polynomial A ⊗[node A] twistedPic v) = 1 at h
  let e := (CommRing.Pic.mk_eq_one_iff.mp h).some
  exact (specTildePullback f).app _ ≪≫
    (tilde.functor _).mapIso e.toModuleIso ≪≫ tildeSelf

private lemma extends_unit_of_factor {S T Y Z W : Scheme.{u}} {f : S ⟶ Y} {g : T ⟶ Y}
    (i : S ⟶ T) (h : i ≫ g = f) (y : Y) {M : Z.Modules}
    (a : S ⟶ Z) (b : W ⟶ Z) (c : f.fiber y ⟶ W) (hc : f.fiberι y ≫ a = c ≫ b)
    (e : (Scheme.Modules.pullback b).obj M ≅ SheafOfModules.unit W.ringCatSheaf) :
    ExtendsAlong (fiberMap i h y)
      ((Scheme.Modules.pullback (f.fiberι y)).obj ((Scheme.Modules.pullback a).obj M)) := by
  refine ⟨_, unitLineBundle _, ⟨pullbackUnit _ ≪≫ ?_⟩⟩
  exact (pullbackAlongSquare hc M ≪≫ (Scheme.Modules.pullback c).mapIso e ≪≫
    pullbackUnit c).symm

private def nodeConstants (A : Type*) [CommRing A] : A →+* node A :=
  C.codRestrict (node A) fun a ↦ by simp

private def nodeAlgebra (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    Algebra k (node A) :=
  ((nodeConstants A).comp (algebraMap k A)).toAlgebra

private def nodeTensorEquiv (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    letI := nodeAlgebra k k
    (A ⊗[k] node k) ≃+* node A := by
  letI := nodeAlgebra k k
  letI := nodeAlgebra k A
  let l : A →ₐ[k] node A := ⟨nodeConstants A, fun _ ↦ rfl⟩
  let r : node k →ₐ[k] node A :=
    ⟨nodeMap (algebraMap k A), fun x ↦ Subtype.ext (by
      change (C (algebraMap k k x)).map (algebraMap k A) = C (algebraMap k A x)
      simp)⟩
  let F : A ⊗[k] node k →ₐ[k] node A := Algebra.TensorProduct.lift l r fun _ _ ↦ .all _ _
  let e := (polyEquivTensor' k A).symm.toLinearEquiv
  let a0 := leval (0 : k)
  let a1 := leval (1 : k)
  let b0 := leval (0 : A)
  let b1 := leval (1 : A)
  let j : node k ≃ₗ[k] a0.eqLocus a1 :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c p ↦ Subtype.ext (by
        change C (algebraMap k k c) * (p : Polynomial k) = c • (p : Polynomial k)
        simp [Algebra.smul_def]) }
  let E := LinearMap.tensorEqLocusEquiv A A a0 a1
  let lid := TensorProduct.AlgebraTensorModule.rid k A A
  have he0 : b0.comp e.toLinearMap = lid.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor A A a0) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a p
    change (a • p.map (algebraMap k A)).eval 0 = (p.eval 0 : k) • a
    rw [eval_smul, eval_zero_map]
    change a * algebraMap k A (p.eval 0) = _
    rw [Algebra.smul_def, mul_comm]
  have he1 : b1.comp e.toLinearMap = lid.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor A A a1) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a p
    change (a • p.map (algebraMap k A)).eval 1 = (p.eval 1 : k) • a
    rw [eval_smul, eval_one_map]
    change a * algebraMap k A (p.eval 1) = _
    rw [Algebra.smul_def, mul_comm]
  let H : (TensorProduct.AlgebraTensorModule.lTensor A A a0).eqLocus
      (TensorProduct.AlgebraTensorModule.lTensor A A a1) ≃ node A :=
    { toFun := fun p ↦ ⟨e p.val, by
        have h := congrArg lid p.property
        change _ = _ at h
        exact (LinearMap.congr_fun he0 p.val).trans (h.trans (LinearMap.congr_fun he1 p.val).symm)⟩
      invFun := fun p ↦ ⟨e.symm p.val, lid.injective (by
        have h0 := LinearMap.congr_fun he0 (e.symm p.val)
        have h1 := LinearMap.congr_fun he1 (e.symm p.val)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h0 h1
        exact h0.symm.trans (p.property.trans h1))⟩
      left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun p ↦ Subtype.ext (e.apply_symm_apply p.val) }
  let G := ((TensorProduct.congr (LinearEquiv.refl k A) j).toEquiv.trans E.toEquiv).trans H
  refine RingEquiv.ofBijective F.toRingHom ?_
  suffices (F : A ⊗[k] node k → node A) = G by
    change Function.Bijective F
    rw [this]
    exact G.bijective
  funext z
  apply Subtype.ext
  change (F z : Polynomial A) = e ((E ((TensorProduct.congr (LinearEquiv.refl k A) j) z)).val)
  induction z using TensorProduct.induction_on with
  | zero => simp [E]
  | tmul a p =>
    rw [Algebra.TensorProduct.lift_tmul]
    change C a * (p : Polynomial k).map (algebraMap k A) = _
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.tensorEqLocusEquiv_apply,
      LinearMap.tensorEqLocus_tmul]
    simp [e, j, Algebra.smul_def]
  | add z w hz hw =>
    simpa only [map_add, Subring.coe_add, hz, hw, Submodule.coe_add]

section NodalProducts

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]
local instance nodeScalar : Algebra k (node k) := nodeAlgebra k k

private abbrev specAlgMap (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

private abbrev nodeProjection :
    Spec (CommRingCat.of (node A)) ⟶ Spec (CommRingCat.of (node k)) :=
  Spec.map (CommRingCat.ofHom (nodeMap (algebraMap k A)))

private lemma nodeTensorEquiv_tmul (a : A) (p : node k) :
    nodeTensorEquiv k A (a ⊗ₜ[k] p) = nodeConstants A a * nodeMap (algebraMap k A) p := by
  letI := nodeAlgebra k A
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) _ _

private def specNodeProduct :
    pullback (specAlgMap k A) (specAlgMap k (node k)) ≅ Spec (CommRingCat.of (node A)) :=
  pullbackSpecIso k A (node k) ≪≫
    Scheme.Spec.mapIso (nodeTensorEquiv k A).toCommRingCatIso.symm.op

private lemma specNodeProduct_inv_fst :
    (specNodeProduct k A).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (nodeConstants A)) := by
  change Spec.map (CommRingCat.ofHom (nodeTensorEquiv k A).toRingHom) ≫
    (pullbackSpecIso k A (node k)).inv ≫ pullback.fst _ _ = _
  rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change nodeTensorEquiv k A (a ⊗ₜ[k] (1 : node k)) = nodeConstants A a
  rw [nodeTensorEquiv_tmul, map_one, mul_one]

private lemma specNodeProduct_inv_snd :
    (specNodeProduct k A).inv ≫ pullback.snd _ _ = nodeProjection k A := by
  change Spec.map (CommRingCat.ofHom (nodeTensorEquiv k A).toRingHom) ≫
    (pullbackSpecIso k A (node k)).inv ≫ pullback.snd _ _ = _
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change nodeTensorEquiv k A ((1 : A) ⊗ₜ[k] p) = nodeMap (algebraMap k A) p
  rw [nodeTensorEquiv_tmul, map_one, one_mul]

private lemma specNodeProduct_hom_snd :
    (specNodeProduct k A).hom ≫ nodeProjection k A = pullback.snd _ _ := by
  rw [← specNodeProduct_inv_snd, Iso.hom_inv_id_assoc]

private def specPolyProduct :
    pullback (specAlgMap k A) (specAlgMap k (Polynomial k)) ≅
      Spec (CommRingCat.of (Polynomial A)) :=
  pullbackSpecIso k A (Polynomial k) ≪≫
    Scheme.Spec.mapIso (polyEquivTensor k A).toRingEquiv.toCommRingCatIso.op

private lemma specPolyProduct_inv_fst :
    (specPolyProduct k A).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (C : A →+* Polynomial A)) := by
  change Spec.map (CommRingCat.ofHom (polyEquivTensor k A).symm.toRingHom) ≫
    (pullbackSpecIso k A (Polynomial k)).inv ≫ pullback.fst _ _ = _
  rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (polyEquivTensor k A).symm (a ⊗ₜ[k] (1 : Polynomial k)) = C a
  simp [Algebra.smul_def]

private lemma specPolyProduct_inv_snd :
    (specPolyProduct k A).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A))) := by
  change Spec.map (CommRingCat.ofHom (polyEquivTensor k A).symm.toRingHom) ≫
    (pullbackSpecIso k A (Polynomial k)).inv ≫ pullback.snd _ _ = _
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change (polyEquivTensor k A).symm ((1 : A) ⊗ₜ[k] p) = p.map (algebraMap k A)
  simp

private abbrev normalizationMap (A : Type u) [CommRing A] :
    Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of (node A)) :=
  Spec.map (CommRingCat.ofHom (node A).subtype)

private lemma normalization_over_base :
    normalizationMap k ≫ specAlgMap k (node k) = specAlgMap k (Polynomial k) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change C (algebraMap k k a) = C a
  simp

private def normalizationProductMap :
    pullback (specAlgMap k A) (specAlgMap k (Polynomial k)) ⟶
      pullback (specAlgMap k A) (specAlgMap k (node k)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ normalizationMap k)
    (by rw [Category.assoc, normalization_over_base, pullback.condition])

private lemma normalizationProductMap_comm :
    (specPolyProduct k A).hom ≫ normalizationMap A =
      normalizationProductMap k A ≫ (specNodeProduct k A).hom := by
  apply (cancel_epi (specPolyProduct k A).inv).mp
  apply (cancel_mono (specNodeProduct k A).inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, specNodeProduct_inv_fst, Category.assoc,
      normalizationProductMap, pullback.lift_fst, specPolyProduct_inv_fst, ← Spec.map_comp]
    rfl
  · rw [Category.assoc, specNodeProduct_inv_snd, Category.assoc, normalizationProductMap,
      pullback.lift_snd, ← Category.assoc, specPolyProduct_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
    rfl

private lemma normalization_lifts_residueField (y : Spec (CommRingCat.of (node k))) :
    ∃ l : Spec ((Spec (CommRingCat.of (node k))).residueField y) ⟶
      Spec (CommRingCat.of (Polynomial k)),
      l ≫ normalizationMap k = (Spec (CommRingCat.of (node k))).fromSpecResidueField y := by
  obtain ⟨h, hh⟩ := Spec.map_surjective
    ((Spec (CommRingCat.of (node k))).fromSpecResidueField y)
  obtain ⟨l, hl⟩ := node_field_lift h.hom
  let φ : CommRingCat.of (Polynomial k) ⟶ (Spec (CommRingCat.of (node k))).residueField y :=
    CommRingCat.ofHom l
  refine ⟨Spec.map φ, ?_⟩
  calc
    Spec.map φ ≫ normalizationMap k =
        Spec.map (CommRingCat.ofHom (node k).subtype ≫ φ) := (Spec.map_comp _ _).symm
    _ = Spec.map h := congrArg Spec.map (CommRingCat.hom_ext hl)
    _ = _ := hh

private lemma nodeProductNaturality (B : Type u) [CommRing B] [Algebra k B] (f : A →ₐ[k] B) :
    pullback.map (specAlgMap k B) (specAlgMap k (node k))
      (specAlgMap k A) (specAlgMap k (node k))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) (𝟙 _) (𝟙 _)
      (by
        rw [Category.comp_id, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ (f.commutes x).symm)))
      (by simp) ≫ (specNodeProduct k A).hom =
      (specNodeProduct k B).hom ≫ Spec.map (CommRingCat.ofHom (nodeMap f.toRingHom)) := by
  apply (cancel_epi (specNodeProduct k B).inv).mp
  apply (cancel_mono (specNodeProduct k A).inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst]
    rw [← Category.assoc ((specNodeProduct k B).inv), specNodeProduct_inv_fst,
      specNodeProduct_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (Polynomial.map_C f.toRingHom).symm
  · simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id]
    rw [specNodeProduct_inv_snd, specNodeProduct_inv_snd, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change (x : Polynomial k).map (algebraMap k B) =
      ((x : Polynomial k).map (algebraMap k A)).map f.toRingHom
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x ↦ (f.commutes x).symm

private lemma normalization_lifts_fiber {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of (node k))}
    (a : S ⟶ pullback (specAlgMap k A) (specAlgMap k (node k)))
    (ha : a ≫ pullback.snd _ _ = f) (y : Spec (CommRingCat.of (node k))) :
    ∃ l : f.fiber y ⟶ Spec (CommRingCat.of (Polynomial A)),
      l ≫ normalizationMap A = f.fiberι y ≫ a ≫ (specNodeProduct k A).hom := by
  obtain ⟨l, hl⟩ := normalization_lifts_residueField k y
  let n : f.fiber y ⟶ pullback (specAlgMap k A) (specAlgMap k (Polynomial k)) := pullback.lift
    (f.fiberι y ≫ a ≫ pullback.fst (specAlgMap k A) (specAlgMap k (node k)))
    (f.fiberToSpecResidueField y ≫ l)
    (by
      simp only [Category.assoc, pullback.condition, ← normalization_over_base]
      rw [← Category.assoc a, ha, ← Category.assoc, f.fiber_fac]
      simp only [Category.assoc, ← hl])
  refine ⟨n ≫ (specPolyProduct k A).hom, ?_⟩
  rw [Category.assoc, normalizationProductMap_comm, ← Category.assoc]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [n, normalizationProductMap, Category.assoc, pullback.lift_fst]
  · simp only [normalizationProductMap, Category.assoc, pullback.lift_snd, ha, f.fiber_fac]
    dsimp only [n]
    rw [pullback.lift_snd_assoc, Category.assoc, hl]

end NodalProducts

private lemma affineNodalObstruction (k : Type u) [Field k]
    (v : (coordinateRing k)ˣ)
    (hv : (v : coordinateRing k) = algebraMap (Polynomial k) (coordinateRing k) X)
    (N : CommRing.Pic (node (Polynomial k))) :
    ¬ Nonempty
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (nodeMap (algebraMap (Polynomial k) (coordinateRing k)))))).obj
        (tilde (ModuleCat.of (node (Polynomial k)) N)) ≅
      tilde (ModuleCat.of (node (coordinateRing k)) (twistedPic v))) := by
  intro ⟨e⟩
  let R := node (Polynomial k)
  let S := node (coordinateRing k)
  let f := nodeMap (algebraMap (Polynomial k) (coordinateRing k))
  letI := f.toAlgebra
  let e' := (tilde.fullyFaithfulFunctor (R := CommRingCat.of S)).preimageIso
    (((specTildePullback (CommRingCat.ofHom f)).app (ModuleCat.of R N)).symm ≪≫ e)
  apply node_crux k v hv N
  change CommRing.Pic.mk S (S ⊗[R] N) = twistedPic v
  rw [← CommRing.Pic.mk_eq_self (M := twistedPic v)]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨e'.toLinearEquiv⟩

private def unitPresentation {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (SheafOfModules.unit R).Presentation := by
  let e : SheafOfModules.free (R := R) PUnit.{u+1} ≅ SheafOfModules.unit R :=
    coproductUniqueIso (fun (_ : PUnit.{u+1}) ↦ SheafOfModules.unit R)
  let z : SheafOfModules.free (R := R) PEmpty.{u+1} ⟶ SheafOfModules.free PUnit.{u+1} := 0
  have hz : z ≫ e.hom = 0 := by simp [z]
  exact SheafOfModules.presentationOfIsCokernelFree z e.hom hz
    (CokernelCofork.IsColimit.ofπ e.hom hz (fun g _ ↦ e.inv ≫ g)
      (fun g _ ↦ by simp) (fun g _ m hm ↦ by rw [← hm, Iso.inv_hom_id_assoc]))

private lemma lineBundleQuasicoherent {S : Scheme.{u}} (M : S.Modules)
    (h : IsLineBundle M) : M.IsQuasicoherent := by
  classical
  choose U hx e using h
  refine (show M.QuasicoherentData.{u} from {
    I := S
    X := U
    coversTop := (Opens.coversTop_iff S U).mpr ?_
    presentation := fun p ↦ ?_ }).isQuasicoherent
  · apply top_unique
    intro p hp
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hx p⟩
  · let e₁ := (overFunctorEquiv (U p)).app M ≪≫
      (restrictFunctorIsoPullback (U p).ι).app M ≪≫ (e p).some
    let e₂ := (overFunctorEquiv (U p)).app (SheafOfModules.unit S.ringCatSheaf) ≪≫
      (restrictUnitIso (U p).ι)
    let e₃ := (overEquiv (U p)).fullyFaithfulFunctor.preimageIso (e₂ ≪≫ e₁.symm)
    exact (unitPresentation _).ofIsIso e₃.hom

private def tensorModuleCat {R : CommRingCat.{u}} (S : CommRingCat.{u}) (M : ModuleCat.{u} R)
    (a : Algebra R S) : ModuleCat.{u} S :=
  letI := a
  ModuleCat.of S (S ⊗[R] M)

private lemma extendScalars_eq_tensor {R S : CommRingCat.{u}} (f : R ⟶ S) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars f.hom).obj M = tensorModuleCat S M f.hom.toAlgebra := by
  rfl

private def extendAwayIso {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (r : R) :
    (ModuleCat.extendScalars (algebraMap R (Localization.Away r))).obj M ≅
      ModuleCat.of (Localization.Away r) (LocalizedModule.Away r M) := by
  let S := Localization.Away r
  let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  have h : f.hom.toAlgebra = (inferInstance : Algebra R S) := toAlgebra_algebraMap
  exact eqToIso ((extendScalars_eq_tensor f M).trans (congrArg (tensorModuleCat (.of S) M) h)) ≪≫
    (IsLocalizedModule.isBaseChange (Submonoid.powers r) S
      (LocalizedModule.mkLinearMap (Submonoid.powers r) M)).equiv.toModuleIso

private lemma tildeLineBundle {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [Module.Invertible R M] : IsLineBundle (tilde M) := by
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization (R := R) (M := M)
  have hcov : (⨆ r : (s : Set R), PrimeSpectrum.basicOpen r.1) = ⊤ := by
    rw [iSup_subtype]
    exact PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr hs
  intro p
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show p ∈ (⨆ r : (s : Set R), PrimeSpectrum.basicOpen r.1) from hcov.symm ▸ trivial)
  let U := PrimeSpectrum.basicOpen r.1
  let S := Localization.Away r.1
  let e := basicOpenIsoSpecAway r.1
  let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  letI := hfree r.1 r.2
  letI : Module.Invertible S (LocalizedModule.Away r.1 M) :=
    Module.Invertible.of_isLocalization (A := S) (Submonoid.powers r.1)
      (LocalizedModule.mkLinearMap (Submonoid.powers r.1) M)
  have htriv : CommRing.Pic.mk S (LocalizedModule.Away r.1 M) = 1 :=
    CommRing.Pic.mk_eq_one _ _
  let j := (CommRing.Pic.mk_eq_one_iff.mp htriv).some
  let eM : (ModuleCat.extendScalars f.hom).obj M ≅ ModuleCat.of S S :=
    extendAwayIso M r.1 ≪≫ j.toModuleIso
  refine ⟨U, hr, ⟨?_⟩⟩
  exact ((pullbackCongr (basicOpenIsoSpecAway_hom_SpecMap r.1)).app (tilde M)).symm ≪≫
    ((pullbackComp e.hom (Spec.map f)).app (tilde M)).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso
      ((specTildePullback f).app M ≪≫ (tilde.functor _).mapIso eM ≪≫ tildeSelf) ≪≫
    pullbackUnit e.hom

private lemma invertible_of_local_rank_one {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (s : Set R) (hs : Ideal.span s = ⊤)
    (e : ∀ r : s, LocalizedModule.Away r.1 M ≃ₗ[Localization.Away r.1]
      Localization.Away r.1) : Module.Invertible R M := by
  letI : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan s hs fun r ↦
      Module.FinitePresentation.of_equiv (e r).symm
  let F := contractLeft R M
  have hsurj : Function.Surjective F := by
    apply surjective_of_isLocalized_span s hs
      (fun r ↦ LocalizedModule.Away r.1 (Module.Dual R M ⊗[R] M))
      (fun r ↦ LocalizedModule.mkLinearMap (Submonoid.powers r.1) _)
      (fun r ↦ Localization.Away r.1)
      (fun r ↦ Algebra.linearMap R (Localization.Away r.1)) F
    intro r
    let a := LocalizedModule.mkLinearMap (Submonoid.powers r.1) M
    let b := Algebra.linearMap R (Localization.Away r.1)
    let c := LocalizedModule.mkLinearMap (Submonoid.powers r.1) (Module.Dual R M ⊗[R] M)
    obtain ⟨φ, _, _, hφ⟩ := Module.exists_localizedMap_surjective_of_surjective
      (Submonoid.powers r.1) a b (ϕ := (e r).restrictScalars R) ((e r).restrictScalars R).surjective
    have heq : F.comp (TensorProduct.mk R (Module.Dual R M) M φ) = φ := by
      ext m
      rfl
    rw [← heq, IsLocalizedModule.map_comp' (Submonoid.powers r.1) a c b] at hφ
    exact Function.Surjective.of_comp
      (f := ⇑(IsLocalizedModule.map (Submonoid.powers r.1) c b F)) hφ
  have hrank (φ : Module.Dual R M) (m n : M) : φ m • n = φ n • m := by
    apply Module.eq_of_isLocalized_span s hs (fun r ↦ LocalizedModule.Away r.1 M)
      (fun r ↦ LocalizedModule.mkLinearMap (Submonoid.powers r.1) M)
    intro r
    let S := Localization.Away r.1
    let a := LocalizedModule.mkLinearMap (Submonoid.powers r.1) M
    let b := Algebra.linearMap R S
    let B := IsLocalizedModule.isBaseChange (Submonoid.powers r.1) S a
    let ψ : LocalizedModule.Away r.1 M →ₗ[S] S :=
      IsBaseChange.linearMapLeftRightHom B b φ
    have hψ (x : M) : ψ (a x) = b (φ x) :=
      IsBaseChange.linearMapLeftRightHom_comp_apply _ _ _ _
    let L : S →ₗ[S] S := ψ.comp (e r).symm.toLinearMap
    have hL (x : LocalizedModule.Away r.1 M) : ψ x = e r x * L 1 := by
      have h := L.map_smul (e r x) 1
      simpa [L, smul_eq_mul] using h
    apply (e r).injective
    change e r (a (φ m • n)) = e r (a (φ n • m))
    simp only [_root_.map_smul]
    rw [← IsScalarTower.algebraMap_smul S (φ m) (a n),
      ← IsScalarTower.algebraMap_smul S (φ n) (a m)]
    simp only [_root_.map_smul, smul_eq_mul]
    change b (φ m) * e r (a n) = b (φ n) * e r (a m)
    rw [← hψ, ← hψ, hL, hL]
    ring
  have hswap (t w : Module.Dual R M ⊗[R] M) : F t • w = F w • t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, add_smul, smul_add, hx, hy]
    | tmul φ m =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, add_smul, smul_add, hx, hy]
      | tmul ψ n =>
        have hdual : φ n • ψ = ψ n • φ := by
          ext z
          change φ n * ψ z = ψ n * φ z
          have h := congrArg ψ (hrank φ n z)
          simpa only [_root_.map_smul, smul_eq_mul, mul_comm (φ z) (ψ n)] using h
        change φ m • (ψ ⊗ₜ n) = ψ n • (φ ⊗ₜ m)
        calc
          _ = ψ ⊗ₜ (φ m • n) := (TensorProduct.tmul_smul ..).symm
          _ = ψ ⊗ₜ (φ n • m) := congrArg (fun z ↦ ψ ⊗ₜ z) (hrank φ m n)
          _ = (φ n • ψ) ⊗ₜ m := by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
          _ = _ := by rw [hdual, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  obtain ⟨t, ht⟩ := hsurj 1
  refine ⟨⟨?_, hsurj⟩⟩
  intro x y h
  have h₁ := hswap t x
  have h₂ := hswap t y
  rw [ht, one_smul] at h₁ h₂
  exact h₁.trans ((congrArg (fun r : R ↦ r • t) h).trans h₂.symm)

private lemma tilde_invertible {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (hM : IsLineBundle (tilde M)) : Module.Invertible R M := by
  let s : Set R := {r | Nonempty (LocalizedModule.Away r M ≃ₗ[Localization.Away r]
    Localization.Away r)}
  have hs : Ideal.span s = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro p hp
    obtain ⟨U, hpU, ⟨e⟩⟩ := hM p
    obtain ⟨W, ⟨W', ⟨r, rfl⟩, rfl⟩, hpW, hWU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU U.isOpen
    let S := Localization.Away r
    let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
    let t := (basicOpenIsoSpecAway r).inv ≫ (Spec R).homOfLE (show PrimeSpectrum.basicOpen r ≤ U from hWU)
    have ht : t ≫ U.ι = Spec.map f := by
      dsimp only [t]
      rw [Category.assoc, (Spec R).homOfLE_ι (show PrimeSpectrum.basicOpen r ≤ U from hWU),
        ← basicOpenIsoSpecAway_hom_SpecMap r,
        Iso.inv_hom_id_assoc]
    have eh : (Scheme.Modules.pullback (Spec.map f)).obj (tilde M) ≅
        SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf :=
      ((pullbackCongr ht).app _).symm ≪≫ ((pullbackComp t U.ι).app _).symm ≪≫
      (Scheme.Modules.pullback t).mapIso e ≪≫ pullbackUnit t
    let j := (tilde.fullyFaithfulFunctor (R := CommRingCat.of S)).preimageIso
      (((specTildePullback f).app M).symm ≪≫ eh ≪≫ tildeSelf.symm)
    have hr : r ∈ s := ⟨((extendAwayIso M r).symm ≪≫ j).toLinearEquiv⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨r, TopologicalSpace.Opens.mem_iSup.mpr ⟨hr, hpW⟩⟩
  exact invertible_of_local_rank_one s hs fun r ↦ r.property.some

private lemma affineLineBundle_is_picard {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (h : IsLineBundle M) :
    ∃ N : CommRing.Pic R, Nonempty (tilde (ModuleCat.of R N) ≅ M) := by
  letI := lineBundleQuasicoherent M h
  let e := asIso M.fromTildeΓ
  letI := tilde_invertible _ (isoLineBundle e h)
  let j := CommRing.Pic.mk.linearEquiv R ((modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤))
  exact ⟨_, ⟨(tilde.functor R).mapIso j.toModuleIso ≪≫ e⟩⟩

section ProjectiveLine

open HomogeneousLocalization

private abbrev pGrade (k : Type u) [Field k] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

variable (k : Type u) [Field k]

local instance pGradedAlgebra : GradedAlgebra (pGrade k) := MvPolynomial.gradedAlgebra

private abbrev pLine := Proj (pGrade k)

private lemma var_grade (j : Fin 2) :
    MvPolynomial.X j ∈ pGrade k 1 := MvPolynomial.isHomogeneous_X k j

private def pDegreeZero : k ≃+* pGrade k 0 := by
  let F : k →+* pGrade k 0 :=
    { toFun := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
      map_one' := Subtype.ext MvPolynomial.C.map_one
      map_mul' := fun a b ↦ Subtype.ext (MvPolynomial.C.map_mul a b)
      map_zero' := Subtype.ext MvPolynomial.C.map_zero
      map_add' := fun a b ↦ Subtype.ext (MvPolynomial.C.map_add a b) }
  refine RingEquiv.ofBijective F ⟨fun x y h ↦ by
    simpa [F] using congrArg (fun p : pGrade k 0 ↦ MvPolynomial.coeff 0 p.1) h, ?_⟩
  intro p
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr p.property)
  exact ⟨MvPolynomial.coeff 0 p.1, Subtype.ext hc.symm⟩

private def chartEval (e : Fin 2 ≃ Fin 2) :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  (MvPolynomial.aeval (![X, 1] ∘ e.symm)).toRingHom

private lemma chartEval_one (e : Fin 2 ≃ Fin 2) :
    chartEval k e (MvPolynomial.X (e 1)) = 1 := by
  simp [chartEval, Function.comp_def]

private def chartHom (e : Fin 2 ≃ Fin 2) :
    Away (pGrade k) (MvPolynomial.X (e 1)) →+* Polynomial k :=
  (Localization.awayLift (chartEval k e) _ (by rw [chartEval_one]; exact isUnit_one)).comp
    (algebraMap _ _)

private lemma chartHom_mk (e : Fin 2 ≃ Fin 2) (n : ℕ)
    (p : MvPolynomial (Fin 2) k) (hp : p ∈ pGrade k (n • 1)) :
    chartHom k e (Away.mk (pGrade k) (var_grade k (e 1)) n p hp) = chartEval k e p := by
  unfold chartHom
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  have h : chartEval k e (MvPolynomial.X (e 1)) * 1 = 1 := by rw [chartEval_one, mul_one]
  rw [Localization.awayLift_mk _ _ p 1 h n, one_pow, mul_one]

private lemma chartEval_inj (e : Fin 2 ≃ Fin 2) {n : ℕ}
    {p q : MvPolynomial (Fin 2) k}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (h : chartEval k e p = chartEval k e q) : p = q := by
  apply (MvPolynomial.renameEquiv k e.symm).injective
  change MvPolynomial.rename e.symm p = MvPolynomial.rename e.symm q
  rw [← homogenize_eq_of_isHomogeneous hp.rename_isHomogeneous (MvPolynomial.aeval_rename ..),
      ← homogenize_eq_of_isHomogeneous hq.rename_isHomogeneous (MvPolynomial.aeval_rename ..)]
  exact congrArg (fun r : Polynomial k ↦ r.homogenize n) h

private def pChartRing (e : Fin 2 ≃ Fin 2) :
    Away (pGrade k) (MvPolynomial.X (e 1)) ≃+* Polynomial k := by
  refine RingEquiv.ofBijective (chartHom k e) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (chartHom k e)).mpr
    intro p hp
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (pGrade k) (var_grade k (e 1)) p
    rw [chartHom_mk] at hp
    have ha' : a.IsHomogeneous n := by simpa using ha
    have : a = 0 := chartEval_inj k e ha' (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa using hp)
    subst a
    apply val_injective
    simp only [Away.val_mk, val_zero, Localization.mk_zero]
  · intro p
    let q := MvPolynomial.rename e (p.homogenize p.natDegree)
    have hq : q ∈ pGrade k (p.natDegree • 1) := by
      simpa using (isHomogeneous_homogenize p (n := p.natDegree)).rename_isHomogeneous (f := e)
    refine ⟨Away.mk (pGrade k) (var_grade k (e 1)) p.natDegree q hq, ?_⟩
    rw [chartHom_mk]
    change MvPolynomial.aeval (![X, 1] ∘ ⇑e.symm) (MvPolynomial.rename e _) = _
    rw [MvPolynomial.aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    exact aeval_homogenize_X_one p le_rfl

set_option maxHeartbeats 1500000 in
private lemma pChartRing_fromZero (e : Fin 2 ≃ Fin 2) (a : k) :
    pChartRing k e (fromZeroRingHom (pGrade k) _ (pDegreeZero k a)) = C a := by
  change chartHom k e (Away.mk (pGrade k) (var_grade k (e 1)) 0
    (MvPolynomial.C a) (by simpa using MvPolynomial.isHomogeneous_C (Fin 2) a)) = _
  rw [chartHom_mk]
  simp [chartEval]

private def pLineMap : pLine k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (pGrade k) ≫ Spec.map (pDegreeZero k).toCommRingCatIso.hom

private lemma pLineFiniteType : Algebra.FiniteType (pGrade k 0) (MvPolynomial (Fin 2) k) := by
  apply RingHom.finiteType_algebraMap.mp
  have h : algebraMap (pGrade k 0) (MvPolynomial (Fin 2) k) =
      MvPolynomial.C.comp (pDegreeZero k).symm.toRingHom := by
    apply RingHom.ext
    intro a
    exact (congrArg Subtype.val ((pDegreeZero k).apply_symm_apply a)).symm
  rw [h]
  exact (RingHom.finiteType_algebraMap.mpr
    (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2) k))).comp
    (RingHom.FiniteType.of_surjective _ (pDegreeZero k).symm.surjective)

private lemma pLineProper : IsProper (pLineMap k) := by
  letI := pLineFiniteType k
  unfold pLineMap
  infer_instance

private lemma pLine_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (pGrade k)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro p hp
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hp
  obtain ⟨n, hn, hp⟩ := hp
  change p ∈ MvPolynomial.idealOfVars (Fin 2) k
  rw [MvPolynomial.idealOfVars_eq_restrictSupportIdeal]
  intro d hd
  have h := (show p.IsHomogeneous n from hp).degree_eq_sum_deg_support hd
  exact Nat.succ_le_of_lt (by simpa [Finsupp.degree_apply, ← h] using hn : 0 < d.degree)

private def pLineCover : (pLine k).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (pGrade k)
    (fun e : Fin 2 ≃ Fin 2 ↦ MvPolynomial.X (e 1))
    (fun e ↦ var_grade k (e 1)) (fun _ ↦ Nat.zero_lt_one)
    ((pLine_irrelevant_le_span k).trans (Ideal.span_mono (by
      rintro _ ⟨j, rfl⟩
      exact ⟨Equiv.swap 1 j, by exact congrArg MvPolynomial.X (Equiv.swap_apply_left 1 j)⟩)))

private def pChartMap (e : Fin 2 ≃ Fin 2) : Spec (CommRingCat.of (Polynomial k)) ⟶ pLine k :=
  Spec.map (pChartRing k e).toCommRingCatIso.hom ≫
    Proj.awayι (pGrade k) _ (var_grade k (e 1)) Nat.zero_lt_one

private lemma pChartOpen (e : Fin 2 ≃ Fin 2) : IsOpenImmersion (pChartMap k e) := by
  change IsOpenImmersion ((Scheme.Spec.mapIso (pChartRing k e).toCommRingCatIso.op).hom ≫
    Proj.awayι (pGrade k) _ (var_grade k (e 1)) Nat.zero_lt_one)
  infer_instance

private lemma pChart_over_base (e : Fin 2 ≃ Fin 2) :
    pChartMap k e ≫ pLineMap k =
      Spec.map (CommRingCat.ofHom (C : k →+* Polynomial k)) := by
  simp only [pChartMap, pLineMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (pChartRing_fromZero k e)

private lemma pLineSmooth : Smooth (pLineMap k) := by
  haveI : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  haveI : IsZariskiLocalAtSource (@Smooth.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) (pLineCover k).openCover]
  intro e
  change Fin 2 ≃ Fin 2 at e
  haveI : MorphismProperty.RespectsIso (@Smooth.{u}) := by
    rw [HasRingHomProperty.eq_affineLocally (P := @Smooth.{u}) (Q := @RingHom.Smooth)]
    exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
  change Smooth (Proj.awayι (pGrade k) _ (var_grade k (e 1)) Nat.zero_lt_one ≫ pLineMap k)
  let j := Scheme.Spec.mapIso (pChartRing k e).toCommRingCatIso.op
  letI : IsIso j.hom := Iso.isIso_hom j
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth.{u}) j.hom, ← Category.assoc]
  change Smooth (pChartMap k e ≫ pLineMap k)
  rw [pChart_over_base, HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
  change (algebraMap k (Polynomial k)).Smooth
  rw [RingHom.smooth_algebraMap]
  letI : Algebra.Smooth k (MvPolynomial PUnit.{1} k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k PUnit.{1})

private def pLineGeneric : ProjectiveSpectrum (pGrade k) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro H
    have h : MvPolynomial.X (1 : Fin 2) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) :=
      H (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (var_grade k 1))
    exact MvPolynomial.X_ne_zero (R := k) 1 (Ideal.mem_bot.mp h)

private lemma pLineIntegral : IsIntegral (pLine k) := by
  haveI : IsReduced (pLine k) := by
    apply (IsReduced.iff_of_openCover _ (pLineCover k).openCover).mpr
    intro e
    change Fin 2 ≃ Fin 2 at e
    change IsReduced (Spec (CommRingCat.of (Away (pGrade k) (MvPolynomial.X (e 1)))))
    let j := Scheme.Spec.mapIso (pChartRing k e).toCommRingCatIso.symm.op
    letI : IsIso j.hom := Iso.isIso_hom j
    letI : IsOpenImmersion j.hom := IsOpenImmersion.of_isIso j.hom
    letI : IsReduced (Scheme.Spec.obj (Opposite.op (CommRingCat.of (Polynomial k)))) :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial k))))
    exact isReduced_of_isOpenImmersion j.hom
  haveI : IrreducibleSpace (pLine k) := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (pGrade k)))
    have h : closure ({pLineGeneric k} : Set (ProjectiveSpectrum (pGrade k))) = Set.univ := by
      rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        ProjectiveSpectrum.vanishingIdeal_singleton]
      exact ProjectiveSpectrum.zeroLocus_bot _
    rw [← h]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end ProjectiveLine

private def productIsoOfChart {B U V Y : Scheme.{u}}
    {p : U ⟶ B} {p' : V ⟶ B} (q : Y ⟶ B) (e : U ≅ V)
    (he : e.hom ≫ p' = p) :
    pullback p q ≅ pullback p' q where
  hom := pullback.map p q p' q e.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp)
  inv := pullback.map p' q p q e.inv (𝟙 _) (𝟙 _) (by simp [← he]) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id,
        Iso.hom_inv_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id,
        Iso.inv_hom_id, Category.id_comp]

private lemma specAlgMap_comp {k P A : Type u} [CommRing k] [CommRing P] [CommRing A]
    [Algebra k P] [Algebra k A] [Algebra P A] [IsScalarTower k P A] :
    specAlgMap P A ≫ specAlgMap k P = specAlgMap k A := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ (IsScalarTower.algebraMap_apply k P A c).symm))

section Counterexample

variable (k : Type u) [Field k]
local instance : Algebra k (node k) := nodeAlgebra k k

private lemma nodalCounterexample {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (j : Spec (CommRingCat.of (Polynomial k)) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ x = specAlgMap k (Polynomial k)) :
    ∃ (V : X.Opens), Nonempty V ∧
      let q := specAlgMap k (node k)
      let f : pullback (V.ι ≫ x) q ⟶ _ := pullback.snd _ _
      let g : pullback x q ⟶ _ := pullback.snd _ _
      let i := productInclusion x q V
      let h : i ≫ g = f := by simp [i, f, g, productInclusion, pullback.map, pullback.lift_snd]
      ∃ L : (pullback (V.ι ≫ x) q).Modules, IsLineBundle L ∧
        (∀ y, ExtendsAlong (fiberMap i h y) ((Scheme.Modules.pullback (f.fiberι y)).obj L)) ∧
        ¬ ExtendsAlong i L := by
  let P := Polynomial k
  let A := coordinateRing k
  let q := specAlgMap k (node k)
  let s := specAlgMap P A
  letI : IsOpenImmersion s := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of P) (Polynomial.X : P)
  let V := (s ≫ j).opensRange
  let e : Spec (CommRingCat.of A) ≅ V.toScheme :=
    IsOpenImmersion.isoOfRangeEq (s ≫ j) V.ι V.range_ι.symm
  have he : e.hom ≫ V.ι = s ≫ j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  letI : IsDomain A := IsLocalization.Away.isDomain A (Polynomial.X_ne_zero (R := k))
  have hV : Nonempty V := ⟨e.hom (Classical.choice (inferInstance : Nonempty (Spec (.of A))))⟩
  refine ⟨V, hV, ?_⟩
  dsimp only
  let p := V.ι ≫ x
  let i := productInclusion x q V
  let f : pullback p q ⟶ _ := pullback.snd _ _
  let g : pullback x q ⟶ _ := pullback.snd _ _
  have hi : i ≫ g = f := by simp [i, f, g, p, productInclusion, pullback.map, pullback.lift_snd]
  have hs : s ≫ specAlgMap k P = specAlgMap k A := specAlgMap_comp
  have hep : e.hom ≫ p = specAlgMap k A := by
    rw [← Category.assoc, he, Category.assoc, hj, hs]
  let E := productIsoOfChart q e hep
  have hE : E.inv ≫ pullback.snd _ _ = f := by
    dsimp only [E, productIsoOfChart, f]
    simp only [pullback.map, pullback.lift_snd, Category.comp_id]
  let a := E.inv ≫ (specNodeProduct k A).hom
  let vu := IsLocalization.Away.algebraMap_isUnit (S := A) (Polynomial.X : P)
  let v := vu.unit
  let M := tilde (R := CommRingCat.of (node A)) (ModuleCat.of (node A) (twistedPic v))
  let L := (Scheme.Modules.pullback a).obj M
  refine ⟨L, pullbackLineBundle a (tildeLineBundle _), ?_, ?_⟩
  · intro y
    obtain ⟨l, hl⟩ := normalization_lifts_fiber k A E.inv hE y
    exact extends_unit_of_factor i hi y a (normalizationMap A) l hl.symm
      (normalizationPullbackTrivial v)
  · rintro ⟨N, hN, ⟨eN⟩⟩
    let m : pullback (specAlgMap k P) q ⟶ pullback x q :=
      pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp [hj]) (by simp)
    let t : pullback (specAlgMap k A) q ⟶ pullback (specAlgMap k P) q :=
      pullback.map _ _ _ _ s (𝟙 _) (𝟙 _) (by simp [hs]) (by simp)
    have htm : t ≫ m = E.hom ≫ i := by
      apply pullback.hom_ext
      · simp only [t, m, E, productIsoOfChart, i, productInclusion, p, Category.assoc,
          pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, ← he]
      · simp only [t, m, E, productIsoOfChart, i, productInclusion, p, Category.assoc,
          pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
    let z := Spec.map (CommRingCat.ofHom (nodeMap (algebraMap P A)))
    let EP := specNodeProduct k P
    let EA := specNodeProduct k A
    have htz : t ≫ EP.hom = EA.hom ≫ z :=
      nodeProductNaturality k P A (IsScalarTower.toAlgHom k P A)
    let b := EP.inv ≫ m
    let c := EA.inv ≫ E.hom
    have hzb : z ≫ b = c ≫ i := by
      have h' : z ≫ EP.inv = EA.inv ≫ t := by
        apply (cancel_mono EP.hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, htz, Iso.inv_hom_id_assoc]
      calc
        z ≫ b = (z ≫ EP.inv) ≫ m := (Category.assoc ..).symm
        _ = (EA.inv ≫ t) ≫ m := congrArg (· ≫ m) h'
        _ = EA.inv ≫ (t ≫ m) := Category.assoc ..
        _ = EA.inv ≫ (E.hom ≫ i) := congrArg (EA.inv ≫ ·) htm
        _ = c ≫ i := (Category.assoc ..).symm
    have hca : c ≫ a = 𝟙 _ := by simp [c, a, EA]
    obtain ⟨N', ⟨eN'⟩⟩ := affineLineBundle_is_picard _ (pullbackLineBundle b hN)
    exact affineNodalObstruction k v vu.unit_spec N' ⟨
      (Scheme.Modules.pullback z).mapIso eN' ≪≫ pullbackAlongSquare hzb N ≪≫
      (Scheme.Modules.pullback c).mapIso eN ≪≫
      (pullbackComp c a).app M ≪≫ (pullbackCongr hca).app M ≪≫
      (Scheme.Modules.pullbackId _).app M⟩

end Counterexample

private lemma chooseRationalField (P : ∀ (k : Type u) [Field k], Prop)
    (H : ∀ (k : Type u) [i : Field k], @P k i)
    (h : ∀ (k : Type u) [i : Field k], ¬ @P k i) : False :=
  h (ULift.{u} ℚ) (H (ULift.{u} ℚ))

end
end OMA.Mo369472

open OMA.Mo369472
open OMA.S_mo_369472

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369472.main) := by
  intro H
  refine chooseRationalField _ H ?_
  intro k inst H
  letI : Algebra k (node k) := nodeAlgebra k k
  let e := Equiv.refl (Fin 2)
  letI := pChartOpen k e
  obtain ⟨V, hV, L, hL, hfib, hno⟩ :=
    nodalCounterexample k (pLineMap k) (pChartMap k e) (pChart_over_base k e)
  letI := pLineIntegral k
  letI := pLineProper k
  letI := pLineSmooth k
  letI : Nonempty V := hV
  exact hno (H (pLine k) (Spec (.of (node k))) (pLineMap k)
    (specAlgMap k (node k)) V L hL (fun y _ ↦ hfib y))
