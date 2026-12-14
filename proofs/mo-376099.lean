import OMAStatements.S_mo_376099
import Mathlib

-- Problem: mo-376099
-- Upstream: https://mathoverflow.net/questions/376099
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_376099

open OMA.S_mo_376099

variable {R : Type} [CommRing R]

theorem mor_ext {A B : Lie2Alg R} {f g : WeakMor A B}
    (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) (h2 : f.f2 = g.f2) : f = g := by
  cases f
  cases g
  cases h0
  cases h1
  cases h2
  rfl

theorem mor_ext_pt {A B : Lie2Alg R} {f g : WeakMor A B}
    (h0 : ∀ x, f.f0 x = g.f0 x) (h1 : ∀ x, f.f1 x = g.f1 x)
    (h2 : ∀ x y, f.f2 x y = g.f2 x y) : f = g := by
  apply mor_ext
  · exact LinearMap.ext h0
  · exact LinearMap.ext h1
  · exact LinearMap.ext (fun x => LinearMap.ext (h2 x))

theorem comp2 {A B C : Lie2Alg R} (g : WeakMor B C) (f : WeakMor A B) (x y : A.V0) :
    (g.comp f).f2 x y = g.f1 (f.f2 x y) + g.f2 (f.f0 x) (f.f0 y) := rfl

theorem comp2_strict {A B C : Lie2Alg R} (g : WeakMor B C) (f : WeakMor A B)
    (hg : g.IsStrict) (x y : A.V0) :
    (g.comp f).f2 x y = g.f1 (f.f2 x y) := by
  rw [comp2, hg]
  simp

variable {A B C X : Lie2Alg R} (a : WeakMor A C) (b : WeakMor B C)
  (ha : a.IsStrict) (hb : b.IsStrict)

theorem cone_eq :
    a.comp (fiberProductFst a b ha hb) = b.comp (fiberProductSnd a b ha hb) := by
  apply mor_ext_pt
  · intro x
    exact sub_eq_zero.mp x.property
  · intro h
    exact sub_eq_zero.mp h.property
  · intro x y
    rw [comp2_strict _ _ ha, comp2_strict _ _ hb]
    change a.f1 0 = b.f1 0
    simp

variable (f : WeakMor X A) (g : WeakMor X B) (hfg : a.comp f = b.comp g)

def lift0 : X.V0 →ₗ[R] (fiberProduct a b ha hb).V0 where
  toFun x := ⟨(f.f0 x, g.f0 x), by
    change a.f0 (f.f0 x) - b.f0 (g.f0 x) = 0
    exact sub_eq_zero.mpr (congrArg (fun m : WeakMor X C => m.f0 x) hfg)⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' r x := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

def lift1 : X.V1 →ₗ[R] (fiberProduct a b ha hb).V1 where
  toFun x := ⟨(f.f1 x, g.f1 x), by
    change a.f1 (f.f1 x) - b.f1 (g.f1 x) = 0
    exact sub_eq_zero.mpr (congrArg (fun m : WeakMor X C => m.f1 x) hfg)⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' r x := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

def lift2 : X.V0 →ₗ[R] X.V0 →ₗ[R] (fiberProduct a b ha hb).V1 where
  toFun x :=
    { toFun := fun y => ⟨(f.f2 x y, g.f2 x y), by
        change a.f1 (f.f2 x y) - b.f1 (g.f2 x y) = 0
        have h := congrArg (fun m : WeakMor X C => m.f2 x y) hfg
        change (a.comp f).f2 x y = (b.comp g).f2 x y at h
        rw [comp2_strict _ _ ha, comp2_strict _ _ hb] at h
        exact sub_eq_zero.mpr h⟩
      map_add' := fun y z => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r y => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.congr_fun (map_add f.f2 x y) z
    · exact LinearMap.congr_fun (map_add g.f2 x y) z
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.congr_fun (map_smul f.f2 r x) y
    · exact LinearMap.congr_fun (map_smul g.f2 r x) y

def liftMor : WeakMor X (fiberProduct a b ha hb) where
  f0 := lift0 a b ha hb f g hfg
  f1 := lift1 a b ha hb f g hfg
  f2 := lift2 a b ha hb f g hfg
  f2_self x := Subtype.ext (Prod.ext (f.f2_self x) (g.f2_self x))
  comm_d h := Subtype.ext (Prod.ext (f.comm_d h) (g.comm_d h))
  map_l20 x y := Subtype.ext (Prod.ext (f.map_l20 x y) (g.map_l20 x y))
  map_l21 x h := Subtype.ext (Prod.ext (f.map_l21 x h) (g.map_l21 x h))
  map_l3 x y z := Subtype.ext (Prod.ext (f.map_l3 x y z) (g.map_l3 x y z))

theorem lift_fst : (fiberProductFst a b ha hb).comp (liftMor a b ha hb f g hfg) = f := by
  apply mor_ext_pt
  · intro x
    rfl
  · intro x
    rfl
  · intro x y
    rw [comp2_strict _ _ (show (fiberProductFst a b ha hb).IsStrict from rfl)]
    rfl

theorem lift_snd : (fiberProductSnd a b ha hb).comp (liftMor a b ha hb f g hfg) = g := by
  apply mor_ext_pt
  · intro x
    rfl
  · intro x
    rfl
  · intro x y
    rw [comp2_strict _ _ (show (fiberProductSnd a b ha hb).IsStrict from rfl)]
    rfl

theorem lift_unique (u : WeakMor X (fiberProduct a b ha hb))
    (hu : (fiberProductFst a b ha hb).comp u = f)
    (hv : (fiberProductSnd a b ha hb).comp u = g) :
    u = liftMor a b ha hb f g hfg := by
  apply mor_ext_pt
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun m : WeakMor X A => m.f0 x) hu
    · exact congrArg (fun m : WeakMor X B => m.f0 x) hv
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun m : WeakMor X A => m.f1 x) hu
    · exact congrArg (fun m : WeakMor X B => m.f1 x) hv
  · intro x y
    have h := congrArg (fun m : WeakMor X A => m.f2 x y) hu
    have k := congrArg (fun m : WeakMor X B => m.f2 x y) hv
    change ((fiberProductFst a b ha hb).comp u).f2 x y = f.f2 x y at h
    change ((fiberProductSnd a b ha hb).comp u).f2 x y = g.f2 x y at k
    rw [comp2_strict _ _ (show (fiberProductFst a b ha hb).IsStrict from rfl)] at h
    rw [comp2_strict _ _ (show (fiberProductSnd a b ha hb).IsStrict from rfl)] at k
    exact Subtype.ext (Prod.ext h k)

theorem lift_strict (hf : f.IsStrict) (hg : g.IsStrict) :
    (liftMor a b ha hb f g hfg).IsStrict := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  apply Prod.ext
  · change f.f2 x y = 0
    rw [hf]
    rfl
  · change g.f2 x y = 0
    rw [hg]
    rfl

def lineA (R : Type) [CommRing R] (v : R × R) :
    WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R (R × R) PUnit) where
  f0 :=
    { toFun := fun (r : R) => r • v
      map_add' := fun (r s : R) => add_smul r s v
      map_smul' := fun r (s : R) => by
        change (r * s) • v = r • (s • v)
        exact mul_smul r s v }
  f1 := 0
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => by
    change (0 : R × R) = (0 : R) • v
    simp
  map_l20 := fun _ _ => by
    change (0 : R) • v - 0 = 0
    simp
  map_l21 := fun _ _ => rfl
  map_l3 := fun _ _ _ => rfl

def lineB (R : Type) [CommRing R] :
    WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R PUnit PUnit) where
  f0 := 0
  f1 := 0
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => rfl
  map_l20 := fun _ _ => rfl
  map_l21 := fun _ _ => rfl
  map_l3 := fun _ _ _ => rfl

theorem line_cone (R : Type) [CommRing R] (v : R × R) :
    (detWeakMor R).comp (lineA R v) = (zeroWeakMor R).comp (lineB R) := by
  apply mor_ext_pt
  · intro x
    rfl
  · intro x
    rfl
  · intro x y
    change (0 : R) + ((show R from x) * v.1 * ((show R from y) * v.2) -
      (show R from x) * v.2 * ((show R from y) * v.1)) = 0 + 0
    ring

theorem no_pullback (R : Type) [CommRing R] [Nontrivial R] :
    ¬ ∃ (P : Lie2Alg R)
        (pA : WeakMor P (abelianLie2Alg R (R × R) PUnit))
        (pB : WeakMor P (abelianLie2Alg R PUnit PUnit)),
        IsPullback (detWeakMor R) (zeroWeakMor R) pA pB := by
  rintro ⟨P, pA, pB, hcomm, huniv⟩
  obtain ⟨u, hu, _⟩ := huniv (abelianLie2Alg R R PUnit) (lineA R (1, 0)) (lineB R) (line_cone R (1, 0))
  obtain ⟨v, hv, _⟩ := huniv (abelianLie2Alg R R PUnit) (lineA R (0, 1)) (lineB R) (line_cone R (0, 1))
  have hU := congrArg (fun m : WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R (R × R) PUnit) => m.f0 (1 : R)) hu.1
  have hV := congrArg (fun m : WeakMor (abelianLie2Alg R R PUnit) (abelianLie2Alg R (R × R) PUnit) => m.f0 (1 : R)) hv.1
  change pA.f0 (u.f0 (1 : R)) = (1 : R) • ((1, 0) : R × R) at hU
  change pA.f0 (v.f0 (1 : R)) = (1 : R) • ((0, 1) : R × R) at hV
  rw [one_smul] at hU hV
  have h := congrArg (fun m : WeakMor P (abelianLie2Alg R PUnit R) => m.f2 (u.f0 (1 : R)) (v.f0 (1 : R))) hcomm
  change ((detWeakMor R).comp pA).f2 _ _ = ((zeroWeakMor R).comp pB).f2 _ _ at h
  rw [comp2, comp2] at h
  change (0 : R) + detBilin R (pA.f0 (u.f0 (1 : R))) (pA.f0 (v.f0 (1 : R))) = 0 + 0 at h
  rw [hU, hV] at h
  change (0 : R) + (1 * 1 - 0 * 0) = 0 + 0 at h
  simp at h

end OMA.Aux_mo_376099

open OMA.S_mo_376099 OMA.Aux_mo_376099 in
theorem OMA.solution : type_of% @OMA.S_mo_376099.main := by
  constructor
  · intro R inst A B C a b ha hb
    constructor
    · refine ⟨cone_eq a b ha hb, ?_⟩
      intro X f g hfg
      refine ⟨liftMor a b ha hb f g hfg, ⟨lift_fst a b ha hb f g hfg, lift_snd a b ha hb f g hfg⟩, ?_⟩
      intro u hu
      exact lift_unique a b ha hb f g hfg u hu.1 hu.2
    · intro X f g hfg hf hg
      refine ⟨liftMor a b ha hb f g hfg, ⟨lift_strict a b ha hb f g hfg hf hg,
        lift_fst a b ha hb f g hfg, lift_snd a b ha hb f g hfg⟩, ?_⟩
      intro u hu
      exact lift_unique a b ha hb f g hfg u hu.2.1 hu.2.2
  · exact no_pullback
