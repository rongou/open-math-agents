import OMAStatements.S_mo_179441

namespace OMA.S_mo_179441.Proof

universe u

/-! ## Section 1: Preadditive & Triangulated Category Foundations -/

private theorem add_zero_left (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add C.zero f = f := by
  rw [C.add_comm, C.add_zero]

private theorem neg_add_self (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem add_cancel_right (C : AddCat.{u}) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f h = C.add g h) : f = g := by
  have h1 := congrArg (fun x => C.add x (C.neg h)) heq
  rw [C.add_assoc, C.add_assoc, C.add_neg, C.add_zero, C.add_zero] at h1
  exact h1

private theorem neg_unique (C : AddCat.{u}) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero) : g = C.neg f := by
  apply add_cancel_right C (h := f)
  rw [C.add_comm g f, h, neg_add_self]

private theorem neg_zero (C : AddCat.{u}) {X Y : C.Obj} :
    C.neg (C.zero : C.Hom X Y) = C.zero :=
  (neg_unique C (C.add_zero C.zero)).symm

private theorem neg_neg (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f :=
  (neg_unique C (neg_add_self C f)).symm

private theorem neg_add (C : AddCat.{u}) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply neg_unique C
  calc C.add (C.add f g) (C.add (C.neg f) (C.neg g))
      = C.add f (C.add g (C.add (C.neg f) (C.neg g))) := C.add_assoc _ _ _
    _ = C.add f (C.add (C.neg f) (C.add g (C.neg g))) := by
        rw [← C.add_assoc g, C.add_comm g (C.neg f), C.add_assoc]
    _ = C.add f (C.add (C.neg f) C.zero) := by rw [C.add_neg]
    _ = C.zero := by rw [C.add_zero, C.add_neg]

private theorem add_neg_eq_zero_iff (C : AddCat.{u}) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.add f (C.neg g) = C.zero ↔ f = g := by
  constructor
  · intro h
    have h1 := congrArg (fun x => C.add x g) h
    rw [C.add_assoc, neg_add_self, C.add_zero, add_zero_left] at h1
    exact h1
  · intro h; rw [h, C.add_neg]

private theorem comp_neg (C : AddCat.{u}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_unique C
  rw [← C.comp_add, C.add_neg, C.comp_zero]

private theorem neg_comp (C : AddCat.{u}) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_unique C
  rw [← C.add_comp, C.add_neg, C.zero_comp]

private theorem shiftMap_zero (T : TriCat.{u}) {X Y : T.Obj} :
    T.shiftMap (T.zero : T.Hom X Y) = T.zero := by
  apply add_cancel_right T.toAddCat (h := T.shiftMap (T.zero : T.Hom X Y))
  rw [← T.shiftMap_add, T.add_zero, add_zero_left]

private theorem shiftMap_neg (T : TriCat.{u}) {X Y : T.Obj} (f : T.Hom X Y) :
    T.shiftMap (T.neg f) = T.neg (T.shiftMap f) := by
  apply neg_unique T.toAddCat
  rw [← T.shiftMap_add, T.add_neg, shiftMap_zero]

private theorem shiftInvMap_zero (T : TriCat.{u}) {X Y : T.Obj} :
    T.shiftInvMap (T.zero : T.Hom X Y) = T.zero := by
  apply add_cancel_right T.toAddCat (h := T.shiftInvMap (T.zero : T.Hom X Y))
  rw [← T.shiftInvMap_add, T.add_zero, add_zero_left]

private theorem shiftInvMap_neg (T : TriCat.{u}) {X Y : T.Obj} (f : T.Hom X Y) :
    T.shiftInvMap (T.neg f) = T.neg (T.shiftInvMap f) := by
  apply neg_unique T.toAddCat
  rw [← T.shiftInvMap_add, T.add_neg, shiftInvMap_zero]

private theorem shiftMap_unitInv_eq_counit (T : TriCat.{u}) (X : T.Obj) :
    T.shiftMap (T.shiftUnitInv X) = T.shiftCounit (T.shift X) := by
  have hb : T.shiftMap (T.shiftUnit X) = T.shiftCounitInv (T.shift X) := by
    calc T.shiftMap (T.shiftUnit X)
        = T.comp (T.id _) (T.shiftMap (T.shiftUnit X)) := (T.id_comp _).symm
      _ = T.comp (T.comp (T.shiftCounitInv (T.shift X)) (T.shiftCounit (T.shift X)))
            (T.shiftMap (T.shiftUnit X)) := by rw [T.shiftCounit_inv']
      _ = T.comp (T.shiftCounitInv (T.shift X))
            (T.comp (T.shiftCounit (T.shift X)) (T.shiftMap (T.shiftUnit X))) :=
          T.comp_assoc _ _ _
      _ = T.shiftCounitInv (T.shift X) := by rw [T.shift_triangle, T.comp_id]
  have hc1 : T.comp (T.shiftMap (T.shiftUnitInv X)) (T.shiftMap (T.shiftUnit X)) =
      T.id (T.shift X) := by
    rw [← T.shiftMap_comp, T.shiftUnit_inv, T.shiftMap_id]
  calc T.shiftMap (T.shiftUnitInv X)
      = T.comp (T.shiftMap (T.shiftUnitInv X))
          (T.comp (T.shiftMap (T.shiftUnit X)) (T.shiftCounit (T.shift X))) := by
        rw [hb, T.shiftCounit_inv', T.comp_id]
    _ = T.comp (T.comp (T.shiftMap (T.shiftUnitInv X)) (T.shiftMap (T.shiftUnit X)))
          (T.shiftCounit (T.shift X)) := (T.comp_assoc _ _ _).symm
    _ = T.shiftCounit (T.shift X) := by rw [hc1, T.id_comp]

private theorem shiftMap_inj (T : TriCat.{u}) {X Y : T.Obj} {f g : T.Hom X Y}
    (h : T.shiftMap f = T.shiftMap g) : f = g := by
  have h1 := congrArg T.shiftInvMap h
  have h2 := congrArg (fun k => T.comp (T.shiftUnitInv Y) (T.comp k (T.shiftUnit X))) h1
  rw [T.shiftUnit_nat, T.shiftUnit_nat, ← T.comp_assoc, ← T.comp_assoc,
      T.shiftUnit_inv, T.id_comp, T.id_comp] at h2
  exact h2

private theorem shiftMap_surj (T : TriCat.{u}) {X Y : T.Obj} (w : T.Hom (T.shift X) (T.shift Y)) :
    ∃ f : T.Hom X Y, T.shiftMap f = w := by
  refine ⟨T.comp (T.shiftUnitInv Y) (T.comp (T.shiftInvMap w) (T.shiftUnit X)), ?_⟩
  rw [T.shiftMap_comp, T.shiftMap_comp, shiftMap_unitInv_eq_counit, ← T.comp_assoc,
      ← T.shiftCounit_nat, T.comp_assoc, T.shift_triangle, T.comp_id]

private theorem isIso_id (C : AddCat.{u}) (X : C.Obj) : IsIso C (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private theorem tri_comp_zero (T : TriCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (hd : T.DistTri f g h) : T.comp g f = T.zero := by
  obtain ⟨w, hw1, _⟩ := T.tri_mor (T.id X) f (T.tri_id X) hd (by rw [T.comp_id])
  rw [T.comp_zero] at hw1
  exact hw1.symm

private theorem tri_zero_id (T : TriCat.{u}) (X : T.Obj) :
    T.DistTri (T.zero : T.Hom T.zeroObj X) (T.id X) (T.zero : T.Hom X (T.shift T.zeroObj)) := by
  apply T.tri_rot_bwd
  have h1 : T.neg (T.shiftMap (T.zero : T.Hom T.zeroObj X)) = T.zero := by
    rw [shiftMap_zero, neg_zero]
  rw [h1]
  have hsh0 : IsIso T.toAddCat (T.zero : T.Hom T.zeroObj (T.shift T.zeroObj)) := by
    refine ⟨T.zero, ?_, ?_⟩
    · rw [T.zero_comp]; exact (T.hom_from_zeroObj _ _).symm
    · rw [T.zero_comp]
      have hz1 : T.shiftMap (T.id T.zeroObj) = T.zero := by
        rw [T.hom_from_zeroObj T.zeroObj (T.id T.zeroObj), shiftMap_zero]
      rw [T.shiftMap_id] at hz1
      exact hz1.symm
  exact T.tri_iso (T.id X) (T.id X) (T.zero : T.Hom T.zeroObj (T.shift T.zeroObj))
    (isIso_id T.toAddCat X) (isIso_id T.toAddCat X) hsh0
    (by rw [T.id_comp])
    (by rw [T.zero_comp, T.zero_comp])
    (by rw [T.comp_zero, T.zero_comp])
    (T.tri_id X)

private theorem hom_cohomological_cov (T : TriCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (hd : T.DistTri f g h) (C : T.Obj) (β : T.Hom C Y) :
    T.comp g β = T.zero ↔ ∃ α : T.Hom C X, T.comp f α = β := by
  constructor
  · intro hgβ
    have htop := T.tri_rot_fwd (T.tri_id C)
    have hbot := T.tri_rot_fwd hd
    obtain ⟨w, _, hw2⟩ := T.tri_mor β (T.zero : T.Hom T.zeroObj Z) htop hbot
      (by rw [T.zero_comp, hgβ])
    have hw3 : T.comp (T.shiftMap f) w = T.shiftMap β := by
      have h1 : T.comp (T.neg (T.shiftMap f)) w = T.neg (T.shiftMap β) := by
        rw [← hw2, T.shiftMap_id, comp_neg, T.comp_id]
      rw [neg_comp] at h1
      have h2 := congrArg T.neg h1
      rw [neg_neg, neg_neg] at h2
      exact h2
    obtain ⟨α, hα⟩ := shiftMap_surj T w
    refine ⟨α, shiftMap_inj T ?_⟩
    rw [T.shiftMap_comp, hα, hw3]
  · rintro ⟨α, rfl⟩
    rw [← T.comp_assoc, tri_comp_zero T hd, T.zero_comp]

private theorem hom_cohomological_contra (T : TriCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (hd : T.DistTri f g h) (W : T.Obj) (β : T.Hom Y W) :
    T.comp β f = T.zero ↔ ∃ γ : T.Hom Z W, T.comp γ g = β := by
  constructor
  · intro hβf
    have hbot := tri_zero_id T W
    obtain ⟨γ, hγ1, _⟩ := T.tri_mor (T.zero : T.Hom X T.zeroObj) β hd hbot
      (by rw [T.zero_comp, hβf])
    rw [T.id_comp] at hγ1
    exact ⟨γ, hγ1⟩
  · rintro ⟨γ, rfl⟩
    rw [T.comp_assoc, tri_comp_zero T hd, T.comp_zero]

private theorem zero_obj_hom_zero (C : AddCat.{u}) {Z : C.Obj} (hz : C.id Z = C.zero) :
    (∀ W (u : C.Hom Z W), u = C.zero) ∧ (∀ W (v : C.Hom W Z), v = C.zero) := by
  constructor
  · intro W u; rw [← C.comp_id u, hz, C.comp_zero]
  · intro W v; rw [← C.id_comp v, hz, C.zero_comp]

private theorem tri_iso_of_zero_cone (T : TriCat.{u}) {X Y Z : T.Obj}
    {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
    (hd : T.DistTri f g h) (hz : T.id Z = T.zero) : IsIso T.toAddCat f := by
  have hg : g = T.zero := (zero_obj_hom_zero T.toAddCat hz).2 Y g
  have hh : h = T.zero := (zero_obj_hom_zero T.toAddCat hz).1 (T.shift X) h
  obtain ⟨s, hs⟩ := (hom_cohomological_cov T hd Y (T.id Y)).mp (by rw [hg, T.zero_comp])
  have hrot := T.tri_rot_fwd hd
  have hret_sh : ∃ r' : T.Hom (T.shift Y) (T.shift X),
      T.comp r' (T.shiftMap f) = T.id (T.shift X) := by
    obtain ⟨γ, hγ⟩ :=
      (hom_cohomological_contra T (T.tri_rot_fwd hrot) (T.shift X) (T.id (T.shift X))).mp
        (by rw [hh, T.comp_zero])
    refine ⟨T.neg γ, ?_⟩
    rw [neg_comp, ← comp_neg, hγ]
  obtain ⟨r', hr'⟩ := hret_sh
  obtain ⟨r, hr⟩ := shiftMap_surj T r'
  have hrf : T.comp r f = T.id X := by
    apply shiftMap_inj T
    rw [T.shiftMap_comp, hr, hr', T.shiftMap_id]
  have hrs : r = s := by
    calc r = T.comp r (T.id Y) := (T.comp_id r).symm
      _ = T.comp r (T.comp f s) := by rw [hs]
      _ = T.comp (T.comp r f) s := (T.comp_assoc r f s).symm
      _ = s := by rw [hrf, T.id_comp]
  rw [← hrs] at hs
  exact ⟨r, hrf, hs⟩

/-! ## Section 2: Part 1 — Restricted Yoneda & Compact Generation -/

private theorem part1 :
    ∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat) (S : T.Obj → Prop),
      (∀ C D, S C → S D →
        Function.Bijective (fun f : T.Hom C D => restYonedaMap T.toAddCat S f)) ∧
      (∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
        T.DistTri f g h →
        ∀ C, S C → ∀ β : T.Hom C Y, T.comp g β = T.zero ↔ ∃ α : T.Hom C X, T.comp f α = β) ∧
      (CompactlyGenerates T hc S →
        (∀ X, (∀ C, S C → ∀ α : T.Hom C X, α = T.zero) → T.id X = T.zero) ∧
        (∀ {X Y} (f : T.Hom X Y),
          (∀ C, S C → Function.Bijective (fun α : T.Hom C X => T.comp f α)) →
          IsIso T.toAddCat f)) := by
  intro T hc S
  refine ⟨?_, ?_, ?_⟩
  · intro C D hC _
    constructor
    · intro f₁ f₂ heq
      have h1 := congrArg (fun η => η.app C hC (T.id C)) heq
      dsimp only [restYonedaMap] at h1
      rw [T.comp_id, T.comp_id] at h1
      exact h1
    · intro η
      refine ⟨η.app C hC (T.id C), ?_⟩
      cases η with
      | mk app nat =>
        simp only [restYonedaMap]
        congr 1
        funext A hA α
        have h1 := nat hA hC α (T.id C)
        rw [T.id_comp] at h1
        exact h1.symm
  · intro X Y Z f g h hd C _ β
    exact hom_cohomological_cov T hd C β
  · intro hgen
    refine ⟨hgen.2.2, ?_⟩
    intro X Y f hbij
    obtain ⟨Z, g, h, hd⟩ := T.tri_cone f
    have hz : T.id Z = T.zero := by
      apply hgen.2.2 Z
      intro C hC γ
      have hrot := T.tri_rot_fwd hd
      have hcomp0 : T.comp (T.neg (T.shiftMap f)) (T.comp h γ) = T.zero := by
        rw [← T.comp_assoc, tri_comp_zero T (T.tri_rot_fwd hrot), T.zero_comp]
      have hsh0 : T.comp (T.shiftMap f) (T.comp h γ) = T.zero := by
        rw [neg_comp] at hcomp0
        have := congrArg T.neg hcomp0
        rw [neg_neg, neg_zero] at this
        exact this
      have hhγ : T.comp h γ = T.zero := by
        have hCinv : S (T.shiftInv C) := (hgen.2.1 C hC).2
        let u : T.Hom (T.shiftInv C) X :=
          T.comp (T.shiftUnitInv X) (T.shiftInvMap (T.comp h γ))
        have hfu : T.comp f u = T.zero := by
          have h1 : T.comp (T.shiftMap f) (T.shiftMap u) = T.zero := by
            rw [T.shiftMap_comp, shiftMap_unitInv_eq_counit,
                ← T.shiftCounit_nat, ← T.comp_assoc, hsh0, T.zero_comp]
          rw [← T.shiftMap_comp] at h1
          exact shiftMap_inj T (by rw [h1, shiftMap_zero])
        have hu0 : u = T.zero := (hbij (T.shiftInv C) hCinv).1 (by dsimp only; rw [hfu, T.comp_zero])
        have h2 : T.shiftInvMap (T.comp h γ) = T.zero := by
          have := congrArg (T.comp (T.shiftUnit X)) hu0
          dsimp only [u] at this
          rw [← T.comp_assoc, T.shiftUnit_inv', T.id_comp, T.comp_zero] at this
          exact this
        have h3 := congrArg T.shiftMap h2
        rw [shiftMap_zero] at h3
        have h4 := congrArg (T.comp (T.shiftCounit (T.shift X))) h3
        rw [← T.shiftCounit_nat, T.comp_zero] at h4
        have h5 := congrArg (fun k => T.comp k (T.shiftCounitInv C)) h4
        rw [T.comp_assoc, T.shiftCounit_inv, T.comp_id, T.zero_comp] at h5
        exact h5
      obtain ⟨β, hβ⟩ := (hom_cohomological_cov T hrot C γ).mp hhγ
      obtain ⟨α, hα⟩ := (hbij C hC).2 β
      rw [← hβ, ← hα, ← T.comp_assoc, tri_comp_zero T hd, T.zero_comp]
    exact tri_iso_of_zero_cone T hd hz

/-! ## Section 3: Countable Coproducts, Shift Preservation & Part 2 (Milnor Hocolim) -/

/-- Canonical universal morphism out of Sigma(coprod X) induced by u : forall n, Hom (Sigma (X n)) Y. -/
private def descShift (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : Nat → T.Obj) (Y : T.Obj) (u : ∀ n, T.Hom (T.shift (X n)) Y) :
    T.Hom (T.shift (hc.coprod X)) Y :=
  T.comp (T.shiftCounit Y)
    (T.shiftMap (hc.desc X (T.shiftInv Y)
      (fun n => T.comp (T.shiftInvMap (u n)) (T.shiftUnit (X n)))))

private theorem descShift_inj (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : Nat → T.Obj) (Y : T.Obj) (u : ∀ n, T.Hom (T.shift (X n)) Y) (n : Nat) :
    T.comp (descShift T hc X Y u) (T.shiftMap (hc.inj X n)) = u n := by
  unfold descShift
  rw [T.comp_assoc, ← T.shiftMap_comp, hc.desc_inj, T.shiftMap_comp, ← T.comp_assoc,
      ← T.shiftCounit_nat, T.comp_assoc, T.shift_triangle, T.comp_id]

private theorem descShift_uniq (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : Nat → T.Obj) (Y : T.Obj) (u : ∀ n, T.Hom (T.shift (X n)) Y)
    (g : T.Hom (T.shift (hc.coprod X)) Y)
    (hg : ∀ n, T.comp g (T.shiftMap (hc.inj X n)) = u n) :
    g = descShift T hc X Y u := by
  have h1 : T.comp (T.shiftInvMap g) (T.shiftUnit (hc.coprod X)) =
      hc.desc X (T.shiftInv Y) (fun n => T.comp (T.shiftInvMap (u n)) (T.shiftUnit (X n))) := by
    apply hc.desc_uniq
    intro n
    rw [T.comp_assoc, ← T.shiftUnit_nat, ← T.comp_assoc, ← T.shiftInvMap_comp, hg n]
  unfold descShift
  rw [← h1, T.shiftMap_comp, ← T.comp_assoc, ← T.shiftCounit_nat, T.comp_assoc,
      T.shift_triangle, T.comp_id]

private theorem descShift_eq_of_inj (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : Nat → T.Obj) (Y : T.Obj) (g₁ g₂ : T.Hom (T.shift (hc.coprod X)) Y)
    (h : ∀ n, T.comp g₁ (T.shiftMap (hc.inj X n)) = T.comp g₂ (T.shiftMap (hc.inj X n))) :
    g₁ = g₂ := by
  have h1 := descShift_uniq T hc X Y (fun n => T.comp g₂ (T.shiftMap (hc.inj X n))) g₁ h
  have h2 := descShift_uniq T hc X Y (fun n => T.comp g₂ (T.shiftMap (hc.inj X n))) g₂
    (fun _ => rfl)
  rw [h1, ← h2]

/-- Projection from coprod X onto coordinate k. -/
private def projCoprod (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) (k : Nat) : C.Hom (hc.coprod X) (X k) :=
  hc.desc X (X k) (fun n => if h : n = k then h ▸ C.id (X n) else C.zero)

private theorem projCoprod_inj_eq (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) (k : Nat) :
    C.comp (projCoprod C hc X k) (hc.inj X k) = C.id (X k) := by
  unfold projCoprod
  rw [hc.desc_inj]
  simp

private theorem projCoprod_inj_ne (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) {n k : Nat} (hne : n ≠ k) :
    C.comp (projCoprod C hc X k) (hc.inj X n) = C.zero := by
  unfold projCoprod
  rw [hc.desc_inj]
  simp [hne]

private theorem projCoprod_finSum (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) (A : C.Obj) (f : ∀ n, C.Hom A (X n)) (k : Nat) :
    ∀ N : Nat, C.comp (projCoprod C hc X k) (finSumCoprod C hc X A f N) =
      if k < N then f k else C.zero := by
  intro N
  induction N with
  | zero => simp [finSumCoprod, C.comp_zero]
  | succ N ih =>
    simp only [finSumCoprod, C.comp_add, ih, ← C.comp_assoc]
    by_cases hk : k = N
    · subst hk
      rw [projCoprod_inj_eq, C.id_comp]
      have h1 : ¬ (k < k) := Nat.lt_irrefl k
      have h2 : k < k + 1 := Nat.lt_succ_self k
      simp [h1, h2, add_zero_left]
    · rw [projCoprod_inj_ne C hc X (Ne.symm hk), C.zero_comp, C.add_zero]
      by_cases hlt : k < N
      · have hlt' : k < N + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (k < N + 1) := by omega
        simp [hlt, hlt']

private theorem finSumCoprod_grow (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) (A : C.Obj) (f : ∀ n, C.Hom A (X n)) (N : Nat)
    (hf : ∀ n, N ≤ n → f n = C.zero) :
    ∀ M : Nat, N ≤ M → finSumCoprod C hc X A f M = finSumCoprod C hc X A f N := by
  intro M hNM
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ M ih =>
    by_cases h : N = M + 1
    · subst h; rfl
    · have hle : N ≤ M := by omega
      simp only [finSumCoprod, ih hle, hf M hle, C.comp_zero, C.add_zero]

private theorem isCompact_shiftInv (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (C : T.Obj) (hC : IsCompactObj T.toAddCat hc C) :
    IsCompactObj T.toAddCat hc (T.shiftInv C) := by
  intro X g
  let Y : Nat → T.Obj := fun n => T.shift (X n)
  let isoFwd : T.Hom (T.shift (hc.coprod X)) (hc.coprod Y) :=
    descShift T hc X (hc.coprod Y) (fun n => hc.inj Y n)
  let isoBwd : T.Hom (hc.coprod Y) (T.shift (hc.coprod X)) :=
    hc.desc Y (T.shift (hc.coprod X)) (fun n => T.shiftMap (hc.inj X n))
  have hiso : T.comp isoBwd isoFwd = T.id (T.shift (hc.coprod X)) := by
    apply descShift_eq_of_inj T hc X (T.shift (hc.coprod X))
    intro n
    rw [T.comp_assoc, descShift_inj, hc.desc_inj, T.id_comp]
  let g' : T.Hom C (hc.coprod Y) :=
    T.comp isoFwd (T.comp (T.shiftMap g) (T.shiftCounitInv C))
  obtain ⟨N, f', hf'0, hg'⟩ := hC Y g'
  let f : ∀ n, T.Hom (T.shiftInv C) (X n) := fun n =>
    T.comp (T.shiftUnitInv (X n)) (T.shiftInvMap (f' n))
  have hf0 : ∀ n, N ≤ n → f n = T.zero := by
    intro n hn
    dsimp only [f]
    rw [hf'0 n hn, shiftInvMap_zero, T.comp_zero]
  refine ⟨N, f, hf0, ?_⟩
  have hsum : ∀ M : Nat,
      T.comp isoBwd (finSumCoprod T.toAddCat hc Y C f' M) =
        T.comp (T.shiftMap (finSumCoprod T.toAddCat hc X (T.shiftInv C) f M))
          (T.shiftCounitInv C) := by
    intro M
    induction M with
    | zero =>
      simp only [finSumCoprod, T.comp_zero, shiftMap_zero, T.zero_comp]
    | succ M ih =>
      simp only [finSumCoprod, T.comp_add, T.shiftMap_add, T.add_comp, ih]
      congr 1
      rw [← T.comp_assoc, hc.desc_inj, T.shiftMap_comp, T.comp_assoc]
      congr 1
      dsimp only [f]
      rw [T.shiftMap_comp, shiftMap_unitInv_eq_counit, ← T.shiftCounit_nat,
          T.comp_assoc, T.shiftCounit_inv, T.comp_id]
  have h1 : T.comp (T.shiftMap g) (T.shiftCounitInv C) =
      T.comp (T.shiftMap (finSumCoprod T.toAddCat hc X (T.shiftInv C) f N))
        (T.shiftCounitInv C) := by
    calc T.comp (T.shiftMap g) (T.shiftCounitInv C)
        = T.comp (T.id _) (T.comp (T.shiftMap g) (T.shiftCounitInv C)) := (T.id_comp _).symm
      _ = T.comp (T.comp isoBwd isoFwd) (T.comp (T.shiftMap g) (T.shiftCounitInv C)) := by rw [hiso]
      _ = T.comp isoBwd g' := T.comp_assoc _ _ _
      _ = T.comp isoBwd (finSumCoprod T.toAddCat hc Y C f' N) := by rw [hg']
      _ = T.comp (T.shiftMap (finSumCoprod T.toAddCat hc X (T.shiftInv C) f N))
            (T.shiftCounitInv C) := hsum N
  apply shiftMap_inj T
  have h2 := congrArg (fun k => T.comp k (T.shiftCounit C)) h1
  rw [T.comp_assoc, T.comp_assoc, T.shiftCounit_inv', T.comp_id, T.comp_id] at h2
  exact h2

private theorem proj_milnorDiff_finSum_zero (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : IndSeqObj C) (A : C.Obj) (f : ∀ n, C.Hom A (X.obj n)) :
    ∀ M : Nat, C.comp (projCoprod C hc X.obj 0)
      (C.comp (milnorDiff C hc X) (finSumCoprod C hc X.obj A f M)) =
      if 0 < M then f 0 else C.zero := by
  intro M
  induction M with
  | zero => simp [finSumCoprod, C.comp_zero]
  | succ M ih =>
    simp only [finSumCoprod, C.comp_add, ih]
    rw [← C.comp_assoc (milnorDiff C hc X), milnorDiff, hc.desc_inj, C.add_comp,
        C.comp_add, neg_comp, comp_neg, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    rw [projCoprod_inj_ne C hc X.obj (n := M + 1) (k := 0) (by omega), C.zero_comp, C.zero_comp, neg_zero, C.add_zero]
    cases M with
    | zero =>
      rw [projCoprod_inj_eq, C.id_comp]
      simp [add_zero_left]
    | succ M =>
      rw [projCoprod_inj_ne C hc X.obj (by omega), C.zero_comp, C.add_zero]
      simp

private theorem proj_milnorDiff_finSum_succ (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : IndSeqObj C) (A : C.Obj) (f : ∀ n, C.Hom A (X.obj n)) (k : Nat) :
    ∀ M : Nat, C.comp (projCoprod C hc X.obj (k + 1))
      (C.comp (milnorDiff C hc X) (finSumCoprod C hc X.obj A f M)) =
      C.add (if k + 1 < M then f (k + 1) else C.zero)
        (if k < M then C.neg (C.comp (X.step k) (f k)) else C.zero) := by
  intro M
  induction M with
  | zero => simp [finSumCoprod, C.comp_zero, C.add_zero]
  | succ M ih =>
    simp only [finSumCoprod, C.comp_add, ih]
    rw [← C.comp_assoc (milnorDiff C hc X), milnorDiff, hc.desc_inj, C.add_comp,
        C.comp_add, neg_comp, comp_neg, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
    by_cases h1 : M = k + 1
    · subst h1
      rw [projCoprod_inj_eq, C.id_comp, projCoprod_inj_ne C hc X.obj (by omega),
          C.zero_comp, C.zero_comp, neg_zero, C.add_zero]
      have ha : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
      have hb : k + 1 < k + 1 + 1 := Nat.lt_succ_self _
      have hc1 : k < k + 1 := Nat.lt_succ_self _
      have hd1 : k < k + 1 + 1 := by omega
      simp [ha, hb, hc1, hd1, add_zero_left, C.add_comm]
    · by_cases h2 : M = k
      · subst h2
        rw [projCoprod_inj_ne C hc X.obj h1, C.zero_comp, projCoprod_inj_eq, C.id_comp, add_zero_left]
        have ha : ¬ (M + 1 < M) := by omega
        have hb : ¬ (M + 1 < M + 1) := Nat.lt_irrefl _
        have hc1 : ¬ (M < M) := Nat.lt_irrefl _
        have hd1 : M < M + 1 := Nat.lt_succ_self _
        simp [ha, hb, hc1, hd1, C.add_zero]
      · rw [projCoprod_inj_ne C hc X.obj h1, projCoprod_inj_ne C hc X.obj (by omega),
            C.zero_comp, C.zero_comp, C.zero_comp, neg_zero, C.add_zero, C.add_zero]
        have ha : (k + 1 < M + 1) ↔ (k + 1 < M) := by omega
        have hb : (k < M + 1) ↔ (k < M) := by omega
        simp [ha, hb]

private theorem milnorDiff_inj_finSum (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : IndSeqObj C) (A : C.Obj) (N : Nat) (f : ∀ n, C.Hom A (X.obj n))
    (hf : ∀ n, N ≤ n → f n = C.zero)
    (h0 : C.comp (milnorDiff C hc X) (finSumCoprod C hc X.obj A f N) = C.zero) :
    ∀ k, f k = C.zero := by
  intro k
  induction k with
  | zero =>
    have h1 := proj_milnorDiff_finSum_zero C hc X A f N
    rw [h0, C.comp_zero] at h1
    by_cases h0N : 0 < N
    · simp [h0N] at h1; exact h1.symm
    · exact hf 0 (by omega)
  | succ k ih =>
    have h1 := proj_milnorDiff_finSum_succ C hc X A f k N
    rw [h0, C.comp_zero] at h1
    by_cases hkN : k + 1 < N
    · have hkN' : k < N := by omega
      simp [hkN, hkN', ih, C.comp_zero, neg_zero, C.add_zero] at h1
      exact h1.symm
    · exact hf (k + 1) (by omega)

private theorem stepIter_cast {C : AddCat.{u}} (X : IndSeqObj C) (n m k₁ k₂ : Nat)
    (hk : k₁ = k₂) (e₁ : n + k₁ = m) (e₂ : n + k₂ = m) :
    e₁ ▸ X.stepIter n k₁ = e₂ ▸ X.stepIter n k₂ := by
  subst hk; rfl

private theorem trans_refl {C : AddCat.{u}} (X : IndSeqObj C) (n : Nat) :
    X.trans (Nat.le_refl n) = C.id (X.obj n) := by
  unfold IndSeqObj.trans
  exact stepIter_cast X n n (n - n) 0 (Nat.sub_self n) (Nat.add_sub_of_le (Nat.le_refl n)) rfl

private theorem trans_succ {C : AddCat.{u}} (X : IndSeqObj C) {n m : Nat} (h : n ≤ m) :
    X.trans (Nat.le_succ_of_le h) = C.comp (X.step m) (X.trans h) := by
  unfold IndSeqObj.trans
  have aux : ∀ k : Nat, ∀ e : n + k = m,
      (show n + (k + 1) = m + 1 by omega) ▸ X.stepIter n (k + 1) =
        C.comp (X.step m) (e ▸ X.stepIter n k) := by
    intro k e; subst e; rfl
  rw [stepIter_cast X n (m + 1) (m + 1 - n) ((m - n) + 1) (by omega)
        (Nat.add_sub_of_le (Nat.le_succ_of_le h)) (by omega)]
  exact aux (m - n) (Nat.add_sub_of_le h)

private theorem trans_comp {C : AddCat.{u}} (X : IndSeqObj C) {n m k : Nat}
    (h1 : n ≤ m) (h2 : m ≤ k) :
    C.comp (X.trans h2) (X.trans h1) = X.trans (Nat.le_trans h1 h2) := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    have hn : n = 0 := by omega
    subst hn
    rw [trans_refl, C.id_comp]
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rw [trans_refl, C.id_comp]
    · have hle : m ≤ k := by omega
      have h2' : X.trans h2 = C.comp (X.step k) (X.trans hle) := trans_succ X hle
      have h12' : X.trans (Nat.le_trans h1 h2) = C.comp (X.step k) (X.trans (Nat.le_trans h1 hle)) :=
        trans_succ X (Nat.le_trans h1 hle)
      rw [h2', h12', C.comp_assoc, ih hle]

private theorem kappa_inj_step (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : IndSeqObj T.toAddCat) (M : T.Obj)
    (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
    (hM : IsMilnorHocolim T hc X M κ bd) (n : Nat) :
    T.comp κ (T.comp (hc.inj X.obj (n + 1)) (X.step n)) = T.comp κ (hc.inj X.obj n) := by
  have h0 : T.comp κ (milnorDiff T.toAddCat hc X) = T.zero := tri_comp_zero T hM
  have h1 := congrArg (fun k => T.comp k (hc.inj X.obj n)) h0
  rw [T.zero_comp, T.comp_assoc, milnorDiff, hc.desc_inj, T.comp_add, comp_neg] at h1
  exact ((add_neg_eq_zero_iff T.toAddCat _ _).mp h1).symm

private theorem kappa_inj_trans (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : IndSeqObj T.toAddCat) (M : T.Obj)
    (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
    (hM : IsMilnorHocolim T hc X M κ bd) {n m : Nat} (h : n ≤ m) :
    T.comp κ (T.comp (hc.inj X.obj m) (X.trans h)) = T.comp κ (hc.inj X.obj n) := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rw [trans_refl, T.comp_id]
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      rw [trans_refl, T.comp_id]
    · have hle : n ≤ m := by omega
      rw [trans_succ X hle, ← T.comp_assoc (hc.inj X.obj (m + 1)), ← T.comp_assoc κ,
          kappa_inj_step T hc X M κ bd hM m, T.comp_assoc, ih hle]

private theorem finSum_to_single (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : IndSeqObj T.toAddCat) (M : T.Obj)
    (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
    (hM : IsMilnorHocolim T hc X M κ bd) (C : T.Obj) (f : ∀ n, T.Hom C (X.obj n)) :
    ∀ N : Nat, ∃ u : T.Hom C (X.obj N),
      T.comp κ (finSumCoprod T.toAddCat hc X.obj C f N) =
        T.comp κ (T.comp (hc.inj X.obj N) u) := by
  intro N
  induction N with
  | zero =>
    refine ⟨T.zero, ?_⟩
    simp [finSumCoprod, T.comp_zero]
  | succ N ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨T.add (T.comp (X.step N) u) (T.comp (X.step N) (f N)), ?_⟩
    simp only [finSumCoprod, T.comp_add, hu]
    congr 1 <;>
      rw [← T.comp_assoc (hc.inj X.obj (N + 1)), ← T.comp_assoc κ, ← T.comp_assoc κ,
          kappa_inj_step T hc X M κ bd hM N]

private theorem milnorDiff_single_coord (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : IndSeqObj C) (A : C.Obj) (k N : Nat) (hkN : k < N)
    (d : C.Hom A (X.obj k)) (f : ∀ n, C.Hom A (X.obj n))
    (hg' : C.comp (milnorDiff C hc X) (finSumCoprod C hc X.obj A f N) = C.comp (hc.inj X.obj k) d) :
    C.comp (X.trans (Nat.le_of_lt hkN)) d = C.zero := by
  have hlt_k : ∀ m, m < k → f m = C.zero := by
    intro m hm
    induction m with
    | zero =>
      have h1 := proj_milnorDiff_finSum_zero C hc X A f N
      rw [hg', ← C.comp_assoc, projCoprod_inj_ne C hc X.obj (by omega), C.zero_comp] at h1
      have h0N : 0 < N := by omega
      simp [h0N] at h1
      exact h1.symm
    | succ m ih =>
      have h1 := proj_milnorDiff_finSum_succ C hc X A f m N
      rw [hg', ← C.comp_assoc, projCoprod_inj_ne C hc X.obj (by omega), C.zero_comp] at h1
      have hmN : m + 1 < N := by omega
      have hmN' : m < N := by omega
      simp [hmN, hmN', ih (by omega), C.comp_zero, neg_zero, C.add_zero] at h1
      exact h1.symm
  have hfk : f k = d := by
    cases k with
    | zero =>
      have h1 := proj_milnorDiff_finSum_zero C hc X A f N
      rw [hg', ← C.comp_assoc, projCoprod_inj_eq, C.id_comp] at h1
      simp [hkN] at h1
      exact h1.symm
    | succ k' =>
      have h1 := proj_milnorDiff_finSum_succ C hc X A f k' N
      rw [hg', ← C.comp_assoc, projCoprod_inj_eq, C.id_comp] at h1
      have hkN' : k' < N := by omega
      simp [hkN, hkN', hlt_k k' (by omega), C.comp_zero, neg_zero, C.add_zero] at h1
      exact h1.symm
  have hge_k : ∀ m, ∀ hkm : k ≤ m, m < N → f m = C.comp (X.trans hkm) d := by
    intro m
    induction m with
    | zero =>
      intro hkm _
      have hk0 : k = 0 := by omega
      subst hk0
      rw [trans_refl, C.id_comp]
      exact hfk
    | succ m ih =>
      intro hkm hmN
      by_cases heq : k = m + 1
      · subst heq
        rw [trans_refl, C.id_comp]
        exact hfk
      · have hle : k ≤ m := by omega
        have h1 := proj_milnorDiff_finSum_succ C hc X A f m N
        rw [hg', ← C.comp_assoc, projCoprod_inj_ne C hc X.obj (by omega), C.zero_comp] at h1
        have hmN' : m < N := by omega
        simp [hmN, hmN'] at h1
        have h2 : f (m + 1) = C.comp (X.step m) (f m) :=
          (add_neg_eq_zero_iff C _ _).mp h1.symm
        rw [h2, ih hle hmN', ← C.comp_assoc, ← trans_succ X hle]
  cases N with
  | zero => exact absurd hkN (Nat.not_lt_zero k)
  | succ M =>
    have h1 := proj_milnorDiff_finSum_succ C hc X A f M (M + 1)
    rw [hg', ← C.comp_assoc, projCoprod_inj_ne C hc X.obj (by omega), C.zero_comp] at h1
    have hN1 : ¬ (M + 1 < M + 1) := Nat.lt_irrefl _
    have hN2 : M < M + 1 := Nat.lt_succ_self _
    simp [hN1, hN2, add_zero_left] at h1
    have h2 := congrArg C.neg h1
    rw [neg_zero, neg_neg] at h2
    have hkM : k ≤ M := by omega
    rw [hge_k M hkM hN2, ← C.comp_assoc, ← trans_succ X hkM] at h2
    exact h2.symm

private theorem part2 :
    ∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
      (X : IndSeqObj T.toAddCat) (M : T.Obj)
      (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj))),
      IsMilnorHocolim T hc X M κ bd →
      ∀ C, IsCompactObj T.toAddCat hc C →
        ∃ Φ : ColimHom T.toAddCat C X → T.Hom C M,
          (∀ n (u : T.Hom C (X.obj n)),
            Φ (Quot.mk _ ⟨n, u⟩) = T.comp κ (T.comp (hc.inj X.obj n) u)) ∧
          Function.Bijective Φ := by
  intro T hc X M κ bd hM C hC
  let Φ : ColimHom T.toAddCat C X → T.Hom C M :=
    Quot.lift (fun p => T.comp κ (T.comp (hc.inj X.obj p.1) p.2)) (by
      intro p q ⟨k, hp, hq, heq⟩
      have h1 := kappa_inj_trans T hc X M κ bd hM hp
      have h2 := kappa_inj_trans T hc X M κ bd hM hq
      calc T.comp κ (T.comp (hc.inj X.obj p.1) p.2)
          = T.comp (T.comp κ (hc.inj X.obj p.1)) p.2 := (T.comp_assoc _ _ _).symm
        _ = T.comp (T.comp κ (T.comp (hc.inj X.obj k) (X.trans hp))) p.2 := by rw [h1]
        _ = T.comp κ (T.comp (hc.inj X.obj k) (T.comp (X.trans hp) p.2)) := by
            rw [T.comp_assoc, T.comp_assoc]
        _ = T.comp κ (T.comp (hc.inj X.obj k) (T.comp (X.trans hq) q.2)) := by rw [heq]
        _ = T.comp (T.comp κ (T.comp (hc.inj X.obj k) (X.trans hq))) q.2 := by
            rw [← T.comp_assoc (hc.inj X.obj k), ← T.comp_assoc κ]
        _ = T.comp (T.comp κ (hc.inj X.obj q.1)) q.2 := by rw [h2]
        _ = T.comp κ (T.comp (hc.inj X.obj q.1) q.2) := T.comp_assoc _ _ _)
  refine ⟨Φ, fun _ _ => rfl, ?_, ?_⟩
  · -- Injectivity of Φ
    intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q hpq => ?_))
    let k := Nat.max p.1 q.1
    have hpk : p.1 ≤ k := Nat.le_max_left _ _
    have hqk : q.1 ≤ k := Nat.le_max_right _ _
    let d : T.Hom C (X.obj k) := T.add (T.comp (X.trans hpk) p.2) (T.neg (T.comp (X.trans hqk) q.2))
    have hd0 : T.comp κ (T.comp (hc.inj X.obj k) d) = T.zero := by
      dsimp only [d]
      rw [T.comp_add, comp_neg, T.comp_add, comp_neg]
      have h1 : T.comp κ (T.comp (hc.inj X.obj k) (T.comp (X.trans hpk) p.2)) =
          T.comp κ (T.comp (hc.inj X.obj p.1) p.2) := by
        rw [← T.comp_assoc (hc.inj X.obj k), ← T.comp_assoc κ,
            kappa_inj_trans T hc X M κ bd hM hpk, T.comp_assoc]
      have h2 : T.comp κ (T.comp (hc.inj X.obj k) (T.comp (X.trans hqk) q.2)) =
          T.comp κ (T.comp (hc.inj X.obj q.1) q.2) := by
        rw [← T.comp_assoc (hc.inj X.obj k), ← T.comp_assoc κ,
            kappa_inj_trans T hc X M κ bd hM hqk, T.comp_assoc]
      rw [h1, h2]
      exact (add_neg_eq_zero_iff T.toAddCat _ _).mpr hpq
    obtain ⟨g, hg⟩ := (hom_cohomological_cov T hM C (T.comp (hc.inj X.obj k) d)).mp hd0
    obtain ⟨N0, f, hf0, hgf⟩ := hC X.obj g
    let N := Nat.max N0 (k + 1)
    have hg' : T.comp (milnorDiff T.toAddCat hc X) (finSumCoprod T.toAddCat hc X.obj C f N) =
        T.comp (hc.inj X.obj k) d := by
      rw [finSumCoprod_grow T.toAddCat hc X.obj C f N0 hf0 N (Nat.le_max_left _ _), ← hgf, hg]
    have hkN : k < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right N0 (k + 1))
    have hN0 : T.comp (X.trans (Nat.le_of_lt hkN)) d = T.zero :=
      milnorDiff_single_coord T.toAddCat hc X C k N hkN d f hg'
    apply Quot.sound
    refine ⟨N, Nat.le_trans hpk (Nat.le_of_lt hkN), Nat.le_trans hqk (Nat.le_of_lt hkN), ?_⟩
    dsimp only [d] at hN0
    rw [T.comp_add, comp_neg, ← T.comp_assoc, ← T.comp_assoc, trans_comp, trans_comp] at hN0
    exact (add_neg_eq_zero_iff T.toAddCat _ _).mp hN0
  · -- Surjectivity of Φ
    intro w
    have hrot := T.tri_rot_fwd hM
    have hbd0 : T.comp bd w = T.zero := by
      have h0 : T.comp (T.neg (T.shiftMap (milnorDiff T.toAddCat hc X))) (T.comp bd w) = T.zero := by
        rw [← T.comp_assoc, tri_comp_zero T (T.tri_rot_fwd hrot), T.zero_comp]
      rw [neg_comp] at h0
      have h1 := congrArg T.neg h0
      rw [neg_neg, neg_zero] at h1
      -- Pull back along shiftInv to Hom(shiftInv C, coprod X)
      let g : T.Hom (T.shiftInv C) (hc.coprod X.obj) :=
        T.comp (T.shiftUnitInv (hc.coprod X.obj)) (T.shiftInvMap (T.comp bd w))
      have hmg : T.comp (milnorDiff T.toAddCat hc X) g = T.zero := by
        apply shiftMap_inj T
        rw [shiftMap_zero, T.shiftMap_comp]
        dsimp only [g]
        rw [T.shiftMap_comp, shiftMap_unitInv_eq_counit,
            ← T.shiftCounit_nat, ← T.comp_assoc, h1, T.zero_comp]
      obtain ⟨N, f, hf0, hgf⟩ := isCompact_shiftInv T hc C hC X.obj g
      rw [hgf] at hmg
      have hfzero := milnorDiff_inj_finSum T.toAddCat hc X (T.shiftInv C) N f hf0 hmg
      have hg0 : g = T.zero := by
        rw [hgf]
        have aux : ∀ M, finSumCoprod T.toAddCat hc X.obj (T.shiftInv C) f M = T.zero := by
          intro M
          induction M with
          | zero => rfl
          | succ M ih => simp [finSumCoprod, ih, hfzero M, T.comp_zero, T.add_zero]
        exact aux N
      have h2 : T.shiftInvMap (T.comp bd w) = T.zero := by
        have := congrArg (T.comp (T.shiftUnit (hc.coprod X.obj))) hg0
        dsimp only [g] at this
        rw [← T.comp_assoc, T.shiftUnit_inv', T.id_comp, T.comp_zero] at this
        exact this
      have h3 := congrArg T.shiftMap h2
      rw [shiftMap_zero] at h3
      have h4 := congrArg (T.comp (T.shiftCounit (T.shift (hc.coprod X.obj)))) h3
      rw [← T.shiftCounit_nat, T.comp_zero] at h4
      have h5 := congrArg (fun k => T.comp k (T.shiftCounitInv C)) h4
      rw [T.comp_assoc, T.shiftCounit_inv, T.comp_id, T.zero_comp] at h5
      exact h5
    obtain ⟨g, hg⟩ := (hom_cohomological_cov T hrot C w).mp hbd0
    obtain ⟨N, f, _, hgf⟩ := hC X.obj g
    obtain ⟨u, hu⟩ := finSum_to_single T hc X M κ bd hM C f N
    refine ⟨Quot.mk _ ⟨N, u⟩, ?_⟩
    dsimp only [Φ]
    rw [← hu, ← hgf, hg]

/-! ## Section 4: Part 3 — Milnor lim^1 Exact Sequence & Phantom Characterization -/

private theorem lim1Rel_equiv_twoAdic {S : InvSys.{u}}
    (hadd_assoc : ∀ {n} (x y z : S.A n), S.add (S.add x y) z = S.add x (S.add y z))
    (hadd_comm : ∀ {n} (x y : S.A n), S.add x y = S.add y x)
    (hadd_zero : ∀ {n} (x : S.A n), S.add x (S.zero n) = x)
    (hadd_neg : ∀ {n} (x : S.A n), S.add x (S.neg x) = S.zero n)
    (hd_zero : ∀ n, S.d n (S.zero (n + 1)) = S.zero n)
    (hd_add : ∀ n (x y : S.A (n + 1)), S.d n (S.add x y) = S.add (S.d n x) (S.d n y))
    (hd_neg : ∀ n (x : S.A (n + 1)), S.d n (S.neg x) = S.neg (S.d n x)) :
    (∀ u, Lim1Rel S u u) ∧
    (∀ u v, Lim1Rel S u v → Lim1Rel S v u) ∧
    (∀ u v w, Lim1Rel S u v → Lim1Rel S v w → Lim1Rel S u w) := by
  have hneg_zero : ∀ n, S.neg (S.zero n) = S.zero n := by
    intro n
    have h1 := hadd_neg (S.zero n)
    rw [hadd_comm, hadd_zero] at h1
    exact h1
  have hneg_unique : ∀ {n} (x y : S.A n), S.add x y = S.zero n → y = S.neg x := by
    intro n x y hxy
    have h1 := congrArg (fun z => S.add z (S.neg x)) hxy
    rw [hadd_comm x y, hadd_assoc, hadd_neg, hadd_zero, hadd_comm, hadd_zero] at h1
    exact h1
  have hneg_neg : ∀ {n} (x : S.A n), S.neg (S.neg x) = x := by
    intro n x
    symm
    apply hneg_unique
    rw [hadd_comm, hadd_neg]
  have hneg_add : ∀ {n} (x y : S.A n), S.neg (S.add x y) = S.add (S.neg x) (S.neg y) := by
    intro n x y
    symm
    apply hneg_unique
    calc S.add (S.add x y) (S.add (S.neg x) (S.neg y))
        = S.add x (S.add y (S.add (S.neg x) (S.neg y))) := hadd_assoc _ _ _
      _ = S.add x (S.add (S.neg x) (S.add y (S.neg y))) := by
          rw [← hadd_assoc y, hadd_comm y (S.neg x), hadd_assoc]
      _ = S.zero n := by rw [hadd_neg, hadd_zero, hadd_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨S.zero, fun n => ?_⟩
    simp only [lim1Delta, hd_zero, hneg_zero, hadd_zero, hadd_neg]
  · intro u v ⟨a, ha⟩
    refine ⟨fun n => S.neg (a n), fun n => ?_⟩
    have h1 := congrArg S.neg (ha n)
    simp only [lim1Delta, hneg_add, hneg_neg, hd_neg] at h1 ⊢
    rw [hadd_comm (S.neg (u n))] at h1
    exact h1
  · intro u v w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨fun n => S.add (a n) (b n), fun n => ?_⟩
    have h1 : S.add (S.add (u n) (S.neg (v n))) (S.add (v n) (S.neg (w n))) =
        S.add (lim1Delta S a n) (lim1Delta S b n) := by rw [ha n, hb n]
    have hL : S.add (S.add (u n) (S.neg (v n))) (S.add (v n) (S.neg (w n))) =
        S.add (u n) (S.neg (w n)) := by
      calc S.add (S.add (u n) (S.neg (v n))) (S.add (v n) (S.neg (w n)))
          = S.add (u n) (S.add (S.neg (v n)) (S.add (v n) (S.neg (w n)))) := hadd_assoc _ _ _
        _ = S.add (u n) (S.add (S.add (S.neg (v n)) (v n)) (S.neg (w n))) := by rw [← hadd_assoc (S.neg (v n))]
        _ = S.add (u n) (S.add (S.zero n) (S.neg (w n))) := by rw [hadd_comm (S.neg (v n)), hadd_neg]
        _ = S.add (u n) (S.neg (w n)) := by rw [hadd_comm (S.zero n), hadd_zero]
    have hR : S.add (lim1Delta S a n) (lim1Delta S b n) =
        lim1Delta S (fun k => S.add (a k) (b k)) n := by
      simp only [lim1Delta, hd_add, hneg_add]
      calc S.add (S.add (a n) (S.neg (S.d n (a (n + 1)))))
                 (S.add (b n) (S.neg (S.d n (b (n + 1)))))
          = S.add (a n) (S.add (S.neg (S.d n (a (n + 1))))
              (S.add (b n) (S.neg (S.d n (b (n + 1)))))) := hadd_assoc _ _ _
        _ = S.add (a n) (S.add (b n)
              (S.add (S.neg (S.d n (a (n + 1)))) (S.neg (S.d n (b (n + 1)))))) := by
            rw [← hadd_assoc (S.neg _), hadd_comm (S.neg _) (b n), hadd_assoc]
        _ = S.add (S.add (a n) (b n))
              (S.add (S.neg (S.d n (a (n + 1)))) (S.neg (S.d n (b (n + 1))))) := (hadd_assoc _ _ _).symm
    rw [← hL, h1, hR]

private theorem quot_eq_rel {α : Type u} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let P : Quot r → Prop := Quot.lift (fun z => r x z) (fun a b hab =>
    propext ⟨fun hxa => htrans x a b hxa hab, fun hxb => htrans x b a hxb (hsym a b hab)⟩)
  have h1 : P (Quot.mk r x) = P (Quot.mk r y) := congrArg P h
  exact h1.mp (hrefl x)

private theorem part3 :
    ∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
      (X : IndSeqObj T.toAddCat) (M : T.Obj)
      (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
      (Y : T.Obj),
      IsMilnorHocolim T hc X M κ bd →
      ∃ (δ : Lim1 (shiftHomInvSys T X Y) → T.Hom M Y)
        (π : T.Hom M Y → InvLim (homInvSys T.toAddCat X Y)),
        (∀ u n, (π u).val n = T.comp u (T.comp κ (hc.inj X.obj n))) ∧
        Function.Injective δ ∧
        Function.Surjective π ∧
        (∀ u, (∀ n, (π u).val n = T.zero) ↔ ∃ ξ, δ ξ = u) ∧
        (∀ S : T.Obj → Prop,
          (∀ C, S C → IsCompactObj T.toAddCat hc C) →
          (∀ n, S (X.obj n)) →
          ∀ u : T.Hom M Y, IsPhantom T.toAddCat S u ↔ (∀ n, (π u).val n = T.zero)) := by
  intro T hc X M κ bd Y hM
  have hdesc_add : ∀ (u v : ∀ n, T.Hom (T.shift (X.obj n)) Y),
      descShift T hc X.obj Y (fun n => T.add (u n) (v n)) =
        T.add (descShift T hc X.obj Y u) (descShift T hc X.obj Y v) := by
    intro u v
    apply descShift_eq_of_inj T hc X.obj Y
    intro n
    rw [descShift_inj, T.add_comp, descShift_inj, descShift_inj]
  have hdesc_neg : ∀ (u : ∀ n, T.Hom (T.shift (X.obj n)) Y),
      descShift T hc X.obj Y (fun n => T.neg (u n)) = T.neg (descShift T hc X.obj Y u) := by
    intro u
    apply descShift_eq_of_inj T hc X.obj Y
    intro n
    rw [descShift_inj, neg_comp, descShift_inj]
  have hdesc_delta : ∀ (a : ∀ n, T.Hom (T.shift (X.obj n)) Y),
      descShift T hc X.obj Y
          (fun n => T.add (a n) (T.neg (T.comp (a (n + 1)) (T.shiftMap (X.step n))))) =
        T.comp (descShift T hc X.obj Y a) (T.shiftMap (milnorDiff T.toAddCat hc X)) := by
    intro a
    apply descShift_eq_of_inj T hc X.obj Y
    intro n
    rw [descShift_inj, T.comp_assoc, ← T.shiftMap_comp, milnorDiff, hc.desc_inj,
        T.shiftMap_add, shiftMap_neg, T.shiftMap_comp, T.comp_add, comp_neg,
        descShift_inj, ← T.comp_assoc, descShift_inj]
  let δ : Lim1 (shiftHomInvSys T X Y) → T.Hom M Y :=
    Quot.lift (fun α => T.comp (descShift T hc X.obj Y α) bd) (by
      intro u v ⟨a, ha⟩
      let u' : ∀ n, T.Hom (T.shift (X.obj n)) Y := u
      let v' : ∀ n, T.Hom (T.shift (X.obj n)) Y := v
      let a' : ∀ n, T.Hom (T.shift (X.obj n)) Y := a
      have h1 : descShift T hc X.obj Y (fun n => T.add (u' n) (T.neg (v' n))) =
          T.comp (descShift T hc X.obj Y a') (T.shiftMap (milnorDiff T.toAddCat hc X)) := by
        rw [← hdesc_delta a']
        congr 1; funext n; exact ha n
      rw [hdesc_add, hdesc_neg] at h1
      have h2 : T.comp (T.add (descShift T hc X.obj Y u') (T.neg (descShift T hc X.obj Y v'))) bd =
          T.comp (T.comp (descShift T hc X.obj Y a') (T.shiftMap (milnorDiff T.toAddCat hc X))) bd :=
        congrArg (fun k => T.comp k bd) h1
      rw [T.add_comp, neg_comp, T.comp_assoc] at h2
      have h3 : T.comp (T.shiftMap (milnorDiff T.toAddCat hc X)) bd = T.zero := by
        have hrot := tri_comp_zero T (T.tri_rot_fwd (T.tri_rot_fwd hM))
        rw [neg_comp] at hrot
        have := congrArg T.neg hrot
        rw [neg_neg, neg_zero] at this
        exact this
      rw [h3, T.comp_zero] at h2
      exact (add_neg_eq_zero_iff T.toAddCat _ _).mp h2)
  let π : T.Hom M Y → InvLim (homInvSys T.toAddCat X Y) := fun u =>
    ⟨fun n => T.comp u (T.comp κ (hc.inj X.obj n)), fun n => by
      dsimp only [homInvSys]
      rw [T.comp_assoc, T.comp_assoc, kappa_inj_step T hc X M κ bd hM n]⟩
  refine ⟨δ, π, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of δ
    intro ξ₁ ξ₂
    refine Quot.inductionOn ξ₁ (fun u => Quot.inductionOn ξ₂ (fun v huv => ?_))
    let u' : ∀ n, T.Hom (T.shift (X.obj n)) Y := u
    let v' : ∀ n, T.Hom (T.shift (X.obj n)) Y := v
    have hdiff : T.comp (T.add (descShift T hc X.obj Y u') (T.neg (descShift T hc X.obj Y v'))) bd =
        T.zero := by
      rw [T.add_comp, neg_comp]
      exact (add_neg_eq_zero_iff T.toAddCat _ _).mpr huv
    have hrot := T.tri_rot_fwd (T.tri_rot_fwd hM)
    obtain ⟨γ, hγ⟩ := (hom_cohomological_contra T hrot Y
      (T.add (descShift T hc X.obj Y u') (T.neg (descShift T hc X.obj Y v')))).mp hdiff
    let a : ∀ n, T.Hom (T.shift (X.obj n)) Y := fun n =>
      T.comp (T.neg γ) (T.shiftMap (hc.inj X.obj n))
    have ha_eq : descShift T hc X.obj Y a = T.neg γ := by
      apply descShift_eq_of_inj T hc X.obj Y
      intro n
      rw [descShift_inj]
    apply Quot.sound
    refine ⟨a, fun n => ?_⟩
    have h1 : descShift T hc X.obj Y (fun k => T.add (u' k) (T.neg (v' k))) =
        descShift T hc X.obj Y
          (fun k => T.add (a k) (T.neg (T.comp (a (k + 1)) (T.shiftMap (X.step k))))) := by
      rw [hdesc_add u' (fun k => T.neg (v' k)), hdesc_neg v', hdesc_delta a, ha_eq,
          neg_comp, ← comp_neg, hγ]
    have h2 : T.comp (descShift T hc X.obj Y (fun k => T.add (u' k) (T.neg (v' k))))
          (T.shiftMap (hc.inj X.obj n)) =
        T.comp (descShift T hc X.obj Y
          (fun k => T.add (a k) (T.neg (T.comp (a (k + 1)) (T.shiftMap (X.step k))))))
          (T.shiftMap (hc.inj X.obj n)) :=
      congrArg (fun k => T.comp k (T.shiftMap (hc.inj X.obj n))) h1
    rw [descShift_inj, descShift_inj] at h2
    exact h2
  · -- Surjectivity of π
    intro ⟨u, hu⟩
    let u' : ∀ n, T.Hom (X.obj n) Y := u
    let g : T.Hom (hc.coprod X.obj) Y := hc.desc X.obj Y u'
    have hg0 : T.comp g (milnorDiff T.toAddCat hc X) = T.zero := by
      have h1 : T.comp g (milnorDiff T.toAddCat hc X) =
          hc.desc X.obj Y (fun _ => T.zero) := by
        apply hc.desc_uniq
        intro n
        dsimp only [g]
        rw [T.comp_assoc, milnorDiff, hc.desc_inj, T.comp_add, comp_neg, hc.desc_inj,
            ← T.comp_assoc, hc.desc_inj]
        have hn : T.comp (u' (n + 1)) (X.step n) = u' n := hu n
        rw [hn, T.add_neg]
      have h2 : (T.zero : T.Hom (hc.coprod X.obj) Y) = hc.desc X.obj Y (fun _ => T.zero) :=
        hc.desc_uniq X.obj Y (fun _ => T.zero) T.zero (fun _ => T.zero_comp _)
      rw [h1, ← h2]
    obtain ⟨w, hw⟩ := (hom_cohomological_contra T hM Y g).mp hg0
    refine ⟨w, ?_⟩
    apply Subtype.ext
    funext n
    change T.comp w (T.comp κ (hc.inj X.obj n)) = u' n
    rw [← T.comp_assoc, hw]
    exact hc.desc_inj X.obj Y u' n
  · -- Exactness: ker(π) = im(δ)
    intro u
    constructor
    · intro hker
      have huκ : T.comp u κ = T.zero := by
        have h1 : T.comp u κ = hc.desc X.obj Y (fun _ => T.zero) := by
          apply hc.desc_uniq
          intro n
          rw [T.comp_assoc]
          exact hker n
        have h2 : (T.zero : T.Hom (hc.coprod X.obj) Y) = hc.desc X.obj Y (fun _ => T.zero) :=
          hc.desc_uniq X.obj Y (fun _ => T.zero) T.zero (fun _ => T.zero_comp _)
        rw [h1, ← h2]
      obtain ⟨γ, hγ⟩ := (hom_cohomological_contra T (T.tri_rot_fwd hM) Y u).mp huκ
      let α : ∀ n, T.Hom (T.shift (X.obj n)) Y := fun n =>
        T.comp γ (T.shiftMap (hc.inj X.obj n))
      have hα : descShift T hc X.obj Y α = γ := by
        apply descShift_eq_of_inj T hc X.obj Y
        intro n
        rw [descShift_inj]
      refine ⟨Quot.mk _ α, ?_⟩
      dsimp only [δ]
      rw [hα, hγ]
    · rintro ⟨ξ, rfl⟩ n
      refine Quot.inductionOn ξ (fun α => ?_)
      dsimp only [π, δ]
      rw [T.comp_assoc, ← T.comp_assoc bd, tri_comp_zero T (T.tri_rot_fwd hM),
          T.zero_comp, T.comp_zero]
  · -- Phantom characterization
    intro S hScomp hSX u
    constructor
    · intro hph n
      exact hph (X.obj n) (hSX n) (T.comp κ (hc.inj X.obj n))
    · intro hker C hC α
      obtain ⟨Φ, hΦ_mk, _, hΦ_surj⟩ := part2 T hc X M κ bd hM C (hScomp C hC)
      obtain ⟨ξ, hξ⟩ := hΦ_surj α
      refine Quot.inductionOn ξ (fun p hp => ?_) hξ
      rw [hΦ_mk p.1 p.2] at hp
      rw [← hp, ← T.comp_assoc, ← T.comp_assoc]
      have h1 : T.comp u (T.comp κ (hc.inj X.obj p.1)) = T.zero := hker p.1
      rw [T.comp_assoc u κ, h1, T.zero_comp]

/-! ## Section 5: Part 4 — Split Mono/Epi Dichotomy & 2-adic lim^1 Obstruction -/

private theorem part4_split :
    ∀ (T : TriCat.{1}) {X Y : T.Obj} (f : T.Hom X Y),
      (IsMono T.toAddCat f → ∃ r : T.Hom Y X, T.comp r f = T.id X) ∧
      (IsEpi T.toAddCat f → ∃ s : T.Hom Y X, T.comp f s = T.id Y) := by
  intro T X Y f
  constructor
  · intro hmono
    obtain ⟨Z, g, h, hd⟩ := T.tri_cone f
    have hrot1 := T.tri_rot_fwd hd
    have hsh_mono : IsMono T.toAddCat (T.shiftMap f) := by
      intro W u v huv
      have h1 : T.comp (T.shiftMap f) (T.add u (T.neg v)) = T.zero := by
        rw [T.comp_add, comp_neg]
        exact (add_neg_eq_zero_iff T.toAddCat _ _).mpr huv
      let u' : T.Hom (T.shiftInv W) X := T.comp (T.shiftUnitInv X) (T.shiftInvMap (T.add u (T.neg v)))
      have hfu' : T.comp f u' = T.zero := by
        apply shiftMap_inj T
        rw [shiftMap_zero, T.shiftMap_comp]
        dsimp only [u']
        rw [T.shiftMap_comp, shiftMap_unitInv_eq_counit, ← T.shiftCounit_nat,
            ← T.comp_assoc, h1, T.zero_comp]
      have hu'0 : u' = T.zero := hmono (T.shiftInv W) u' T.zero (by rw [hfu', T.comp_zero])
      have h2 : T.shiftInvMap (T.add u (T.neg v)) = T.zero := by
        have := congrArg (T.comp (T.shiftUnit X)) hu'0
        dsimp only [u'] at this
        rw [← T.comp_assoc, T.shiftUnit_inv', T.id_comp, T.comp_zero] at this
        exact this
      have h3 := congrArg (fun k => T.comp (T.comp (T.shiftCounit (T.shift X)) (T.shiftMap k))
        (T.shiftCounitInv W)) h2
      rw [shiftMap_zero, T.comp_zero, T.zero_comp, ← T.shiftCounit_nat, T.comp_assoc,
          T.shiftCounit_inv, T.comp_id] at h3
      exact (add_neg_eq_zero_iff T.toAddCat u v).mp h3
    have hh0 : h = T.zero := by
      have h0 : T.comp (T.neg (T.shiftMap f)) h = T.zero := tri_comp_zero T (T.tri_rot_fwd hrot1)
      rw [neg_comp] at h0
      have h1 := congrArg T.neg h0
      rw [neg_neg, neg_zero] at h1
      exact hsh_mono Z h T.zero (by rw [h1, T.comp_zero])
    obtain ⟨γ, hγ⟩ :=
      (hom_cohomological_contra T (T.tri_rot_fwd hrot1) (T.shift X) (T.id (T.shift X))).mp
        (by rw [hh0, T.comp_zero])
    obtain ⟨r, hr⟩ := shiftMap_surj T (T.neg γ)
    refine ⟨r, shiftMap_inj T ?_⟩
    rw [T.shiftMap_comp, hr, neg_comp, ← comp_neg, hγ, T.shiftMap_id]
  · intro hepi
    obtain ⟨Z, g, h, hd⟩ := T.tri_cone f
    have hg0 : g = T.zero := hepi Z g T.zero (by rw [tri_comp_zero T hd, T.zero_comp])
    exact (hom_cohomological_cov T hd Y (T.id Y)).mp (by rw [hg0, T.zero_comp])

private theorem twoAdic_lim1_nontrivial :
    ∃ ξ₁ ξ₂ : Lim1 twoAdicInvSys, ξ₁ ≠ ξ₂ := by
  let u : Nat → Int := fun _ => 0
  let v : Nat → Int := fun n => if n % 2 = 0 then 1 else 0
  refine ⟨Quot.mk _ u, Quot.mk _ v, ?_⟩
  intro heq
  have hequiv := lim1Rel_equiv_twoAdic (S := twoAdicInvSys)
    (fun x y z => Int.add_assoc x y z)
    (fun x y => Int.add_comm x y)
    (fun x => Int.add_zero x)
    (fun x => Int.add_right_neg x)
    (fun _ => rfl)
    (fun _ x y => Int.mul_add 2 x y)
    (fun _ x => Int.mul_neg 2 x)
  obtain ⟨a, ha⟩ := quot_eq_rel hequiv.1 hequiv.2.1 hequiv.2.2 heq
  let aZ : Nat → Int := a
  have hstep : ∀ k : Nat, 3 * aZ (2 * k) - 1 = 4 * (3 * aZ (2 * (k + 1)) - 1) := by
    intro k
    have h1 : 0 + -(if (2 * k) % 2 = 0 then (1 : Int) else 0) = aZ (2 * k) + -(2 * aZ (2 * k + 1)) := ha (2 * k)
    have h2 : 0 + -(if (2 * k + 1) % 2 = 0 then (1 : Int) else 0) = aZ (2 * k + 1) + -(2 * aZ (2 * k + 1 + 1)) := ha (2 * k + 1)
    have hm1 : (2 * k) % 2 = 0 := by omega
    have hm2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
    simp only [hm1, hm2, ↓reduceIte] at h1 h2
    have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hidx]
    omega
  have hpow : ∀ k : Nat, (4 : Int) ^ k * (3 * aZ (2 * k) - 1) = 3 * aZ 0 - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, Int.pow_succ, Int.mul_assoc, ← hstep k]
  have hnz : 3 * aZ 0 - 1 ≠ 0 := by omega
  let M : Nat := (3 * aZ 0 - 1).natAbs
  have hbound : ∀ k : Nat, 4 ^ k ≤ M := by
    intro k
    have h1 := hpow k
    have h2 : (4 : Int) ^ k * (3 * aZ (2 * k) - 1) ≠ 0 := by rw [h1]; exact hnz
    have h3 : 3 * aZ (2 * k) - 1 ≠ 0 := fun hz => h2 (by rw [hz, Int.mul_zero])
    have h4 : 0 < (3 * aZ (2 * k) - 1).natAbs := Int.natAbs_pos.mpr h3
    have h5 : 4 ^ k * (3 * aZ (2 * k) - 1).natAbs = M := by
      have habs := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_pow] at habs
      exact habs
    calc 4 ^ k = 4 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 4 ^ k * (3 * aZ (2 * k) - 1).natAbs := Nat.mul_le_mul_left _ h4
      _ = M := h5
  have hgrow : ∀ k : Nat, k < 4 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
      omega
  have hbad := hbound M
  have hlt := hgrow M
  omega

/-! ## Section 6: Part 5 — Concrete Witness K(Ab) with Nonzero Phantom Map -/

private structure AbGrp where
  A : Type 0
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero

private theorem ab_zero_add (G : AbGrp) (x : G.A) : G.add G.zero x = x := by
  rw [G.add_comm, G.add_zero]

private theorem ab_neg_unique (G : AbGrp) (x y : G.A) (h : G.add x y = G.zero) : y = G.neg x := by
  have h1 := congrArg (fun z => G.add z (G.neg x)) h
  rw [G.add_comm x y, G.add_assoc, G.add_neg, G.add_zero, ab_zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero :=
  (ab_neg_unique G G.zero G.zero (G.add_zero G.zero)).symm

private theorem ab_neg_neg (G : AbGrp) (x : G.A) : G.neg (G.neg x) = x :=
  (ab_neg_unique G (G.neg x) x (by rw [G.add_comm, G.add_neg])).symm

private theorem ab_neg_add (G : AbGrp) (x y : G.A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply ab_neg_unique
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := G.add_assoc _ _ _
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by
        rw [← G.add_assoc y, G.add_comm y (G.neg x), G.add_assoc]
    _ = G.zero := by rw [G.add_neg, G.add_zero, G.add_neg]

private theorem ab_add_neg_add (G : AbGrp) (x y : G.A) :
    G.add (G.neg y) (G.add x y) = x := by
  rw [G.add_comm x y, ← G.add_assoc, G.add_comm (G.neg y) y, G.add_neg, ab_zero_add]

private structure AbHom (G H : AbGrp) where
  fn : G.A → H.A
  map_add : ∀ x y, fn (G.add x y) = H.add (fn x) (fn y)

private theorem abHom_ext {G H : AbGrp} {f g : AbHom G H} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem abHom_map_zero {G H : AbGrp} (f : AbHom G H) : f.fn G.zero = H.zero := by
  have h1 : f.fn G.zero = H.add (f.fn G.zero) (f.fn G.zero) := by
    rw [← f.map_add, G.add_zero]
  have h2 := congrArg (fun z => H.add z (H.neg (f.fn G.zero))) h1
  rw [H.add_neg, H.add_assoc, H.add_neg, H.add_zero] at h2
  exact h2.symm

private theorem abHom_map_neg {G H : AbGrp} (f : AbHom G H) (x : G.A) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  apply ab_neg_unique
  rw [← f.map_add, G.add_neg, abHom_map_zero]

private def abId (G : AbGrp) : AbHom G G :=
  ⟨fun x => x, fun _ _ => rfl⟩

private def abComp {G H K : AbGrp} (g : AbHom H K) (f : AbHom G H) : AbHom G K :=
  ⟨fun x => g.fn (f.fn x), fun x y => by rw [f.map_add, g.map_add]⟩

private def abZeroHom (G H : AbGrp) : AbHom G H :=
  ⟨fun _ => H.zero, fun _ _ => (H.add_zero H.zero).symm⟩

private def abAddHom {G H : AbGrp} (f g : AbHom G H) : AbHom G H :=
  ⟨fun x => H.add (f.fn x) (g.fn x), fun x y => by
    rw [f.map_add, g.map_add]
    calc H.add (H.add (f.fn x) (f.fn y)) (H.add (g.fn x) (g.fn y))
        = H.add (f.fn x) (H.add (f.fn y) (H.add (g.fn x) (g.fn y))) := H.add_assoc _ _ _
      _ = H.add (f.fn x) (H.add (g.fn x) (H.add (f.fn y) (g.fn y))) := by
          rw [← H.add_assoc (f.fn y), H.add_comm (f.fn y) (g.fn x), H.add_assoc]
      _ = H.add (H.add (f.fn x) (g.fn x)) (H.add (f.fn y) (g.fn y)) := (H.add_assoc _ _ _).symm⟩

private def abNegHom {G H : AbGrp} (f : AbHom G H) : AbHom G H :=
  ⟨fun x => H.neg (f.fn x), fun x y => by rw [f.map_add, ab_neg_add]⟩

private def abCast {G H : AbGrp} (h : G = H) : AbHom G H := h ▸ abId G

private theorem abCast_trans {G H K : AbGrp} (h1 : G = H) (h2 : H = K) :
    abComp (abCast h2) (abCast h1) = abCast (h1.trans h2) := by
  subst h1; subst h2; rfl

private theorem abCast_fn_trans {G H K : AbGrp} (h1 : G = H) (h2 : H = K) (x : G.A) :
    (abCast h2).fn ((abCast h1).fn x) = (abCast (h1.trans h2)).fn x := by
  subst h1; subst h2; rfl

private theorem abCast_fn_self {G H : AbGrp} (h1 : G = H) (h2 : H = G) (x : G.A) :
    (abCast h2).fn ((abCast h1).fn x) = x := by
  subst h1; rfl

private def abZero : AbGrp where
  A := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl

private def abInt : AbGrp where
  A := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := fun x y z => Int.add_assoc x y z
  add_comm := fun x y => Int.add_comm x y
  add_zero := fun x => Int.add_zero x
  add_neg := fun x => Int.add_right_neg x

private def abProd (G H : AbGrp) : AbGrp where
  A := G.A × H.A
  zero := (G.zero, H.zero)
  add := fun p q => (G.add p.1 q.1, H.add p.2 q.2)
  neg := fun p => (G.neg p.1, H.neg p.2)
  add_assoc := fun p q r => Prod.ext (G.add_assoc p.1 q.1 r.1) (H.add_assoc p.2 q.2 r.2)
  add_comm := fun p q => Prod.ext (G.add_comm p.1 q.1) (H.add_comm p.2 q.2)
  add_zero := fun p => Prod.ext (G.add_zero p.1) (H.add_zero p.2)
  add_neg := fun p => Prod.ext (G.add_neg p.1) (H.add_neg p.2)

/-! ### Constructive Countable Direct Sum of Abelian Groups -/

private def finSumAb (B : AbGrp) (g : Nat → B.A) : Nat → B.A
  | 0 => B.zero
  | N + 1 => B.add (finSumAb B g N) (g N)

private theorem finSumAb_zero (B : AbGrp) (N : Nat) :
    finSumAb B (fun _ => B.zero) N = B.zero := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSumAb, ih, B.add_zero]

private theorem finSumAb_add (B : AbGrp) (g₁ g₂ : Nat → B.A) (N : Nat) :
    finSumAb B (fun k => B.add (g₁ k) (g₂ k)) N =
      B.add (finSumAb B g₁ N) (finSumAb B g₂ N) := by
  induction N with
  | zero => exact (B.add_zero B.zero).symm
  | succ N ih =>
    simp only [finSumAb, ih]
    calc B.add (B.add (finSumAb B g₁ N) (finSumAb B g₂ N)) (B.add (g₁ N) (g₂ N))
        = B.add (finSumAb B g₁ N) (B.add (finSumAb B g₂ N) (B.add (g₁ N) (g₂ N))) :=
            B.add_assoc _ _ _
      _ = B.add (finSumAb B g₁ N) (B.add (g₁ N) (B.add (finSumAb B g₂ N) (g₂ N))) := by
            rw [← B.add_assoc (finSumAb B g₂ N), B.add_comm (finSumAb B g₂ N) (g₁ N), B.add_assoc]
      _ = B.add (B.add (finSumAb B g₁ N) (g₁ N)) (B.add (finSumAb B g₂ N) (g₂ N)) :=
            (B.add_assoc _ _ _).symm

private theorem finSumAb_grow (B : AbGrp) (g : Nat → B.A) (N : Nat)
    (hg : ∀ k, N ≤ k → g k = B.zero) :
    ∀ M : Nat, N ≤ M → finSumAb B g M = finSumAb B g N := by
  intro M hNM
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ M ih =>
    by_cases h : N = M + 1
    · subst h; rfl
    · have hle : N ≤ M := by omega
      simp only [finSumAb, ih hle, hg M hle, B.add_zero]

private theorem finSumAb_congr (B : AbGrp) (g₁ g₂ : Nat → B.A) (N : Nat)
    (h : ∀ k, k < N → g₁ k = g₂ k) :
    finSumAb B g₁ N = finSumAb B g₂ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [finSumAb, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h N (Nat.lt_succ_self N)]

private theorem finSumAb_single (B : AbGrp) (k N : Nat) (hkN : k < N) (x : B.A) :
    finSumAb B (fun j => if j = k then x else B.zero) N = x := by
  induction N with
  | zero => exact absurd hkN (Nat.not_lt_zero k)
  | succ N ih =>
    simp only [finSumAb]
    by_cases h : N = k
    · subst h
      have h0 : finSumAb B (fun j => if j = N then x else B.zero) N = B.zero := by
        rw [finSumAb_congr B _ (fun _ => B.zero) N (fun j hj => by
          have : j ≠ N := by omega
          simp [this]), finSumAb_zero]
      simp [h0, ab_zero_add]
    · have hk' : k < N := by omega
      simp [h, ih hk', B.add_zero]

private theorem finSumAb_map {B C : AbGrp} (f : AbHom B C) (g : Nat → B.A) (N : Nat) :
    f.fn (finSumAb B g N) = finSumAb C (fun k => f.fn (g k)) N := by
  induction N with
  | zero => exact abHom_map_zero f
  | succ N ih => simp only [finSumAb, f.map_add, ih]

private structure FinSuppPre (A : Nat → AbGrp) where
  bound : Nat
  val : ∀ k, (A k).A
  zero_above : ∀ k, bound ≤ k → val k = (A k).zero

private def FinSuppEq (A : Nat → AbGrp) (x y : FinSuppPre A) : Prop :=
  ∀ k, x.val k = y.val k

private def abCoprod (A : Nat → AbGrp) : AbGrp where
  A := Quot (FinSuppEq A)
  zero := Quot.mk _ ⟨0, fun k => (A k).zero, fun _ _ => rfl⟩
  add := Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk _ ⟨Nat.max x.bound y.bound,
        fun k => (A k).add (x.val k) (y.val k),
        fun k hk => by
          rw [x.zero_above k (Nat.le_trans (Nat.le_max_left _ _) hk),
              y.zero_above k (Nat.le_trans (Nat.le_max_right _ _) hk),
              (A k).add_zero]⟩)
      (fun y₁ y₂ hy => Quot.sound (fun k => by dsimp only; rw [hy k])))
    (fun x₁ x₂ hx => by
      funext q
      refine Quot.inductionOn q (fun y => ?_)
      exact Quot.sound (fun k => by dsimp only; rw [hx k]))
  neg := Quot.lift
    (fun x => Quot.mk _ ⟨x.bound, fun k => (A k).neg (x.val k),
      fun k hk => by rw [x.zero_above k hk, ab_neg_zero]⟩)
    (fun x₁ x₂ hx => Quot.sound (fun k => by dsimp only; rw [hx k]))
  add_assoc := fun x y z =>
    Quot.inductionOn x (fun x => Quot.inductionOn y (fun y => Quot.inductionOn z (fun z =>
      Quot.sound (fun k => (A k).add_assoc (x.val k) (y.val k) (z.val k)))))
  add_comm := fun x y =>
    Quot.inductionOn x (fun x => Quot.inductionOn y (fun y =>
      Quot.sound (fun k => (A k).add_comm (x.val k) (y.val k))))
  add_zero := fun x =>
    Quot.inductionOn x (fun x => Quot.sound (fun k => (A k).add_zero (x.val k)))
  add_neg := fun x =>
    Quot.inductionOn x (fun x => Quot.sound (fun k => (A k).add_neg (x.val k)))

private def abCoprodInj (A : Nat → AbGrp) (k : Nat) : AbHom (A k) (abCoprod A) where
  fn := fun x => Quot.mk _ ⟨k + 1,
    fun j => if h : j = k then h ▸ x else (A j).zero,
    fun j hj => by
      have hne : j ≠ k := by omega
      simp [hne]⟩
  map_add := fun x y => Quot.sound (fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [h, (A j).add_zero])

private def abCoprodDesc (A : Nat → AbGrp) (B : AbGrp) (g : ∀ k, AbHom (A k) B) :
    AbHom (abCoprod A) B where
  fn := Quot.lift (fun x => finSumAb B (fun k => (g k).fn (x.val k)) x.bound) (by
    intro x y hxy
    let M := Nat.max x.bound y.bound
    have hx : finSumAb B (fun k => (g k).fn (x.val k)) M =
        finSumAb B (fun k => (g k).fn (x.val k)) x.bound :=
      finSumAb_grow B _ x.bound (fun k hk => by rw [x.zero_above k hk, abHom_map_zero]) M
        (Nat.le_max_left _ _)
    have hy : finSumAb B (fun k => (g k).fn (y.val k)) M =
        finSumAb B (fun k => (g k).fn (y.val k)) y.bound :=
      finSumAb_grow B _ y.bound (fun k hk => by rw [y.zero_above k hk, abHom_map_zero]) M
        (Nat.le_max_right _ _)
    rw [← hx, ← hy]
    exact finSumAb_congr B _ _ M (fun k _ => by rw [hxy k]))
  map_add := fun x y =>
    Quot.inductionOn x (fun x => Quot.inductionOn y (fun y => by
      let M := Nat.max x.bound y.bound
      have h1 : finSumAb B (fun k => (g k).fn ((A k).add (x.val k) (y.val k))) M =
          B.add (finSumAb B (fun k => (g k).fn (x.val k)) M)
                (finSumAb B (fun k => (g k).fn (y.val k)) M) := by
        rw [← finSumAb_add]
        exact finSumAb_congr B _ _ M (fun k _ => (g k).map_add (x.val k) (y.val k))
      have hx : finSumAb B (fun k => (g k).fn (x.val k)) M =
          finSumAb B (fun k => (g k).fn (x.val k)) x.bound :=
        finSumAb_grow B _ x.bound (fun k hk => by rw [x.zero_above k hk, abHom_map_zero]) M
          (Nat.le_max_left _ _)
      have hy : finSumAb B (fun k => (g k).fn (y.val k)) M =
          finSumAb B (fun k => (g k).fn (y.val k)) y.bound :=
        finSumAb_grow B _ y.bound (fun k hk => by rw [y.zero_above k hk, abHom_map_zero]) M
          (Nat.le_max_right _ _)
      change finSumAb B (fun k => (g k).fn ((A k).add (x.val k) (y.val k))) M =
        B.add (finSumAb B (fun k => (g k).fn (x.val k)) x.bound) (finSumAb B (fun k => (g k).fn (y.val k)) y.bound)
      rw [h1, hx, hy]))

private theorem abCoprodDesc_inj (A : Nat → AbGrp) (B : AbGrp) (g : ∀ k, AbHom (A k) B) (k : Nat) :
    abComp (abCoprodDesc A B g) (abCoprodInj A k) = g k := by
  apply abHom_ext
  intro x
  change finSumAb B (fun j => (g j).fn (if h : j = k then h ▸ x else (A j).zero)) (k + 1) = (g k).fn x
  rw [finSumAb_congr B _ (fun j => if j = k then (g k).fn x else B.zero) (k + 1) (fun j _ => by
    by_cases h : j = k
    · subst h; simp
    · simp [h, abHom_map_zero])]
  exact finSumAb_single B k (k + 1) (Nat.lt_succ_self k) ((g k).fn x)

private theorem abCoprodDesc_uniq (A : Nat → AbGrp) (B : AbGrp) (g : ∀ k, AbHom (A k) B)
    (h : AbHom (abCoprod A) B) (hh : ∀ k, abComp h (abCoprodInj A k) = g k) :
    h = abCoprodDesc A B g := by
  apply abHom_ext
  intro q
  refine Quot.inductionOn q (fun x => ?_)
  have hrecon : ∀ M : Nat,
      (Quot.mk (FinSuppEq A) ⟨M, fun k => if k < M then x.val k else (A k).zero,
        fun k hk => if_neg (Nat.not_lt.mpr hk)⟩ : (abCoprod A).A) =
      finSumAb (abCoprod A) (fun k => (abCoprodInj A k).fn (x.val k)) M := by
    intro M
    induction M with
    | zero =>
      exact Quot.sound (fun k => by simp)
    | succ M ih =>
      simp only [finSumAb, ← ih]
      apply Quot.sound
      intro k
      dsimp only
      by_cases hlt : k < M
      · have hlt' : k < M + 1 := Nat.lt_succ_of_lt hlt
        have hne : k ≠ M := by omega
        simp [hlt, hlt', hne, (A k).add_zero]
      · by_cases heq : k = M
        · subst heq
          have hlt' : k < k + 1 := Nat.lt_succ_self k
          simp [hlt, hlt', ab_zero_add]
        · have hlt' : ¬ (k < M + 1) := by omega
          simp [hlt, hlt', heq, (A k).add_zero]
  have hxeq : Quot.mk (FinSuppEq A) x =
      finSumAb (abCoprod A) (fun k => (abCoprodInj A k).fn (x.val k)) x.bound := by
    rw [← hrecon x.bound]
    apply Quot.sound
    intro k
    dsimp only
    by_cases hlt : k < x.bound
    · simp [hlt]
    · simp [hlt, x.zero_above k (by omega)]
  calc h.fn (Quot.mk (FinSuppEq A) x)
      = h.fn (finSumAb (abCoprod A) (fun k => (abCoprodInj A k).fn (x.val k)) x.bound) := by rw [hxeq]
    _ = finSumAb B (fun k => (abComp h (abCoprodInj A k)).fn (x.val k)) x.bound := finSumAb_map h _ _
    _ = (abCoprodDesc A B g).fn (Quot.mk (FinSuppEq A) x) :=
        finSumAb_congr B _ _ x.bound (fun k _ => by rw [hh k])

private def abCoprodProj (A : Nat → AbGrp) (k : Nat) : AbHom (abCoprod A) (A k) :=
  abCoprodDesc A (A k) (fun j => if h : j = k then abCast (congrArg A h) else abZeroHom (A j) (A k))

private theorem abCoprodProj_mk (A : Nat → AbGrp) (k : Nat) (x : FinSuppPre A) :
    (abCoprodProj A k).fn (Quot.mk _ x) = x.val k := by
  have h := abCoprodDesc_uniq A (A k)
    (fun j => if h : j = k then abCast (congrArg A h) else abZeroHom (A j) (A k))
    ⟨Quot.lift (fun y => y.val k) (fun y₁ y₂ hy => hy k),
      fun q₁ q₂ => Quot.inductionOn q₁ (fun y₁ => Quot.inductionOn q₂ (fun y₂ => rfl))⟩
    (fun j => by
      apply abHom_ext
      intro a
      by_cases hj : j = k
      · subst hj; simp [abComp, abCoprodInj, abCast, abId]
      · simp [abComp, abCoprodInj, abZeroHom, hj, Ne.symm hj])
  have h2 := congrArg (fun f : AbHom (abCoprod A) (A k) => f.fn (Quot.mk _ x)) h
  exact h2.symm

/-! ### Chain Complexes of Abelian Groups and Their Homotopy Category K(Ab) -/

private structure ChCx where
  obj : Int → AbGrp
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).A), (d (n + 1)).fn ((d n).fn x) = (obj (n + 1 + 1)).zero

private structure ChMap (X Y : ChCx) where
  f : ∀ n : Int, AbHom (X.obj n) (Y.obj n)
  comm : ∀ (n : Int) (x : (X.obj n).A), (Y.d n).fn ((f n).fn x) = (f (n + 1)).fn ((X.d n).fn x)

private theorem chMap_ext {X Y : ChCx} {u v : ChMap X Y}
    (h : ∀ n x, (u.f n).fn x = (v.f n).fn x) : u = v := by
  cases u; cases v; congr; funext n; exact abHom_ext (h n)

private def chId (X : ChCx) : ChMap X X :=
  ⟨fun n => abId (X.obj n), fun _ _ => rfl⟩

private def chComp {X Y Z : ChCx} (g : ChMap Y Z) (f : ChMap X Y) : ChMap X Z :=
  ⟨fun n => abComp (g.f n) (f.f n), fun n x => by
    change (Z.d n).fn ((g.f n).fn ((f.f n).fn x)) = (g.f (n + 1)).fn ((f.f (n + 1)).fn ((X.d n).fn x))
    rw [g.comm n, f.comm n]⟩

private def chZeroObj : ChCx :=
  ⟨fun _ => abZero, fun _ => abZeroHom abZero abZero, fun _ _ => rfl⟩

private def chZero (X Y : ChCx) : ChMap X Y :=
  ⟨fun n => abZeroHom (X.obj n) (Y.obj n), fun n _ => abHom_map_zero (Y.d n)⟩

private def chAdd {X Y : ChCx} (u v : ChMap X Y) : ChMap X Y :=
  ⟨fun n => abAddHom (u.f n) (v.f n), fun n x => by
    change (Y.d n).fn ((Y.obj n).add ((u.f n).fn x) ((v.f n).fn x)) =
      (Y.obj (n + 1)).add ((u.f (n + 1)).fn ((X.d n).fn x)) ((v.f (n + 1)).fn ((X.d n).fn x))
    rw [(Y.d n).map_add, u.comm n, v.comm n]⟩

private def chNeg {X Y : ChCx} (u : ChMap X Y) : ChMap X Y :=
  ⟨fun n => abNegHom (u.f n), fun n x => by
    change (Y.d n).fn ((Y.obj n).neg ((u.f n).fn x)) =
      (Y.obj (n + 1)).neg ((u.f (n + 1)).fn ((X.d n).fn x))
    rw [abHom_map_neg, u.comm n]⟩

private def ChHtpy (X Y : ChCx) (u v : ChMap X Y) : Prop :=
  ∃ h : ∀ n : Int, AbHom (X.obj (n + 1)) (Y.obj n),
    ∀ (n : Int) (x : (X.obj (n + 1)).A),
      (Y.obj (n + 1)).add ((u.f (n + 1)).fn x) ((Y.obj (n + 1)).neg ((v.f (n + 1)).fn x)) =
        (Y.obj (n + 1)).add ((Y.d n).fn ((h n).fn x)) ((h (n + 1)).fn ((X.d (n + 1)).fn x))

private theorem chHtpy_refl (X Y : ChCx) (u : ChMap X Y) : ChHtpy X Y u u :=
  ⟨fun n => abZeroHom (X.obj (n + 1)) (Y.obj n), fun n x => by
    rw [(Y.obj (n + 1)).add_neg]
    change (Y.obj (n + 1)).zero = (Y.obj (n + 1)).add ((Y.d n).fn (Y.obj n).zero) (Y.obj (n + 1)).zero
    rw [abHom_map_zero, (Y.obj (n + 1)).add_zero]⟩

private theorem chHtpy_symm {X Y : ChCx} {u v : ChMap X Y} (h : ChHtpy X Y u v) : ChHtpy X Y v u := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => abNegHom (s n), fun n x => ?_⟩
  have h1 := congrArg (Y.obj (n + 1)).neg (hs n x)
  rw [ab_neg_add, ab_neg_neg, (Y.obj (n + 1)).add_comm, ab_neg_add] at h1
  change (Y.obj (n + 1)).add ((v.f (n + 1)).fn x) ((Y.obj (n + 1)).neg ((u.f (n + 1)).fn x)) =
    (Y.obj (n + 1)).add ((Y.d n).fn ((Y.obj n).neg ((s n).fn x)))
      ((Y.obj (n + 1)).neg ((s (n + 1)).fn ((X.d (n + 1)).fn x)))
  rw [abHom_map_neg]
  exact h1

private theorem chHtpy_trans {X Y : ChCx} {u v w : ChMap X Y}
    (h1 : ChHtpy X Y u v) (h2 : ChHtpy X Y v w) : ChHtpy X Y u w := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨fun n => abAddHom (s n) (t n), fun n x => ?_⟩
  let G := Y.obj (n + 1)
  have hL : G.add (G.add ((u.f (n + 1)).fn x) (G.neg ((v.f (n + 1)).fn x)))
                  (G.add ((v.f (n + 1)).fn x) (G.neg ((w.f (n + 1)).fn x))) =
      G.add ((u.f (n + 1)).fn x) (G.neg ((w.f (n + 1)).fn x)) := by
    rw [G.add_assoc, ← G.add_assoc (G.neg _), G.add_comm (G.neg _), G.add_neg, ab_zero_add]
  rw [← hL, hs n x, ht n x]
  change G.add (G.add ((Y.d n).fn ((s n).fn x)) ((s (n + 1)).fn ((X.d (n + 1)).fn x)))
               (G.add ((Y.d n).fn ((t n).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x))) =
    G.add ((Y.d n).fn ((Y.obj n).add ((s n).fn x) ((t n).fn x)))
          (G.add ((s (n + 1)).fn ((X.d (n + 1)).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x)))
  rw [(Y.d n).map_add]
  calc G.add (G.add ((Y.d n).fn ((s n).fn x)) ((s (n + 1)).fn ((X.d (n + 1)).fn x)))
             (G.add ((Y.d n).fn ((t n).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x)))
      = G.add ((Y.d n).fn ((s n).fn x))
          (G.add ((s (n + 1)).fn ((X.d (n + 1)).fn x))
            (G.add ((Y.d n).fn ((t n).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x)))) := G.add_assoc _ _ _
    _ = G.add ((Y.d n).fn ((s n).fn x))
          (G.add ((Y.d n).fn ((t n).fn x))
            (G.add ((s (n + 1)).fn ((X.d (n + 1)).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x)))) := by
        rw [← G.add_assoc ((s (n + 1)).fn _), G.add_comm ((s (n + 1)).fn _), G.add_assoc]
    _ = G.add (G.add ((Y.d n).fn ((s n).fn x)) ((Y.d n).fn ((t n).fn x)))
          (G.add ((s (n + 1)).fn ((X.d (n + 1)).fn x)) ((t (n + 1)).fn ((X.d (n + 1)).fn x))) :=
        (G.add_assoc _ _ _).symm

private theorem chHtpy_comp_left {X Y Z : ChCx} (g : ChMap Y Z) {u v : ChMap X Y}
    (h : ChHtpy X Y u v) : ChHtpy X Z (chComp g u) (chComp g v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => abComp (g.f n) (s n), fun n x => ?_⟩
  have h1 := congrArg (g.f (n + 1)).fn (hs n x)
  rw [(g.f (n + 1)).map_add, abHom_map_neg, (g.f (n + 1)).map_add, ← g.comm n] at h1
  exact h1

private theorem chHtpy_comp_right {X Y Z : ChCx} {g₁ g₂ : ChMap Y Z} (u : ChMap X Y)
    (h : ChHtpy Y Z g₁ g₂) : ChHtpy X Z (chComp g₁ u) (chComp g₂ u) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => abComp (s n) (u.f (n + 1)), fun n x => ?_⟩
  have h1 := hs n ((u.f (n + 1)).fn x)
  rw [u.comm (n + 1)] at h1
  exact h1

private theorem chHtpy_add_left {X Y : ChCx} {u₁ u₂ : ChMap X Y} (v : ChMap X Y)
    (h : ChHtpy X Y u₁ u₂) : ChHtpy X Y (chAdd u₁ v) (chAdd u₂ v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun n x => ?_⟩
  let G := Y.obj (n + 1)
  have hcancel : G.add (G.add ((u₁.f (n + 1)).fn x) ((v.f (n + 1)).fn x))
      (G.neg (G.add ((u₂.f (n + 1)).fn x) ((v.f (n + 1)).fn x))) =
      G.add ((u₁.f (n + 1)).fn x) (G.neg ((u₂.f (n + 1)).fn x)) := by
    rw [ab_neg_add, G.add_assoc, ← G.add_assoc ((v.f (n + 1)).fn x),
        G.add_comm ((v.f (n + 1)).fn x), G.add_assoc, G.add_neg, G.add_zero]
  change G.add (G.add ((u₁.f (n + 1)).fn x) ((v.f (n + 1)).fn x))
      (G.neg (G.add ((u₂.f (n + 1)).fn x) ((v.f (n + 1)).fn x))) = _
  rw [hcancel]
  exact hs n x

private theorem chHtpy_add_right {X Y : ChCx} (u : ChMap X Y) {v₁ v₂ : ChMap X Y}
    (h : ChHtpy X Y v₁ v₂) : ChHtpy X Y (chAdd u v₁) (chAdd u v₂) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun n x => ?_⟩
  let G := Y.obj (n + 1)
  have hcancel : G.add (G.add ((u.f (n + 1)).fn x) ((v₁.f (n + 1)).fn x))
      (G.neg (G.add ((u.f (n + 1)).fn x) ((v₂.f (n + 1)).fn x))) =
      G.add ((v₁.f (n + 1)).fn x) (G.neg ((v₂.f (n + 1)).fn x)) := by
    rw [ab_neg_add, G.add_comm ((u.f (n + 1)).fn x), G.add_assoc,
        ← G.add_assoc ((u.f (n + 1)).fn x), G.add_neg, ab_zero_add]
  change G.add (G.add ((u.f (n + 1)).fn x) ((v₁.f (n + 1)).fn x))
      (G.neg (G.add ((u.f (n + 1)).fn x) ((v₂.f (n + 1)).fn x))) = _
  rw [hcancel]
  exact hs n x

private theorem chHtpy_neg {X Y : ChCx} {u v : ChMap X Y}
    (h : ChHtpy X Y u v) : ChHtpy X Y (chNeg u) (chNeg v) := by
  obtain ⟨s, hs⟩ := chHtpy_symm h
  refine ⟨s, fun n x => ?_⟩
  have h1 := hs n x
  change (Y.obj (n + 1)).add ((Y.obj (n + 1)).neg ((u.f (n + 1)).fn x))
      ((Y.obj (n + 1)).neg ((Y.obj (n + 1)).neg ((v.f (n + 1)).fn x))) = _
  rw [ab_neg_neg, (Y.obj (n + 1)).add_comm]
  exact h1

private def KHom (X Y : ChCx) : Type 1 := ULift.{1} (Quot (ChHtpy X Y))

private def kMk {X Y : ChCx} (f : ChMap X Y) : KHom X Y := ULift.up (Quot.mk _ f)

private theorem kMk_eq_iff {X Y : ChCx} {f g : ChMap X Y} :
    kMk f = kMk g ↔ ChHtpy X Y f g := by
  constructor
  · intro h
    have h1 : Quot.mk (ChHtpy X Y) f = Quot.mk (ChHtpy X Y) g := congrArg ULift.down h
    exact quot_eq_rel (chHtpy_refl X Y) (fun _ _ => chHtpy_symm) (fun _ _ _ => chHtpy_trans) h1
  · intro h
    exact congrArg ULift.up (Quot.sound h)

private def kComp {X Y Z : ChCx} (g : KHom Y Z) (f : KHom X Y) : KHom X Z :=
  ULift.up (Quot.lift
    (fun g' => Quot.lift (fun f' => Quot.mk _ (chComp g' f'))
      (fun _ _ hf => Quot.sound (chHtpy_comp_left g' hf)) f.down)
    (fun _ _ hg => Quot.inductionOn f.down (fun f' => Quot.sound (chHtpy_comp_right f' hg)))
    g.down)

private def kAdd {X Y : ChCx} (u v : KHom X Y) : KHom X Y :=
  ULift.up (Quot.lift
    (fun u' => Quot.lift (fun v' => Quot.mk _ (chAdd u' v'))
      (fun _ _ hv => Quot.sound (chHtpy_add_right u' hv)) v.down)
    (fun _ _ hu => Quot.inductionOn v.down (fun v' => Quot.sound (chHtpy_add_left v' hu)))
    u.down)

private def kNeg {X Y : ChCx} (u : KHom X Y) : KHom X Y :=
  ULift.up (Quot.lift (fun u' => Quot.mk _ (chNeg u'))
    (fun _ _ hu => Quot.sound (chHtpy_neg hu)) u.down)

private def KAbAddCat : AddCat.{1} where
  Obj := ChCx
  Hom := KHom
  id := fun X => kMk (chId X)
  comp := fun g f => kComp g f
  id_comp := fun f => by
    cases f with | up q => refine Quot.inductionOn q (fun f' => rfl)
  comp_id := fun f => by
    cases f with | up q => refine Quot.inductionOn q (fun f' => rfl)
  comp_assoc := fun h g f => by
    cases h with | up qh => cases g with | up qg => cases f with | up qf =>
    refine Quot.inductionOn qh (fun h' => Quot.inductionOn qg (fun g' => Quot.inductionOn qf (fun f' => rfl)))
  zero := fun {X Y} => kMk (chZero X Y)
  add := fun u v => kAdd u v
  neg := fun u => kNeg u
  add_assoc := fun {X Y} f g h => by
    cases f with | up qf => cases g with | up qg => cases h with | up qh =>
    refine Quot.inductionOn qf (fun f' => Quot.inductionOn qg (fun g' => Quot.inductionOn qh (fun h' => ?_)))
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => (Y.obj n).add_assoc _ _ _)
  add_comm := fun {X Y} f g => by
    cases f with | up qf => cases g with | up qg =>
    refine Quot.inductionOn qf (fun f' => Quot.inductionOn qg (fun g' => ?_))
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => (Y.obj n).add_comm _ _)
  add_zero := fun {X Y} f => by
    cases f with | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => (Y.obj n).add_zero _)
  add_neg := fun {X Y} f => by
    cases f with | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => (Y.obj n).add_neg _)
  comp_add := fun {X Y Z} h f g => by
    cases h with | up qh => cases f with | up qf => cases g with | up qg =>
    refine Quot.inductionOn qh (fun h' => Quot.inductionOn qf (fun f' => Quot.inductionOn qg (fun g' => ?_)))
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => (h'.f n).map_add _ _)
  add_comp := fun g h f => by
    cases g with | up qg => cases h with | up qh => cases f with | up qf =>
    refine Quot.inductionOn qg (fun g' => Quot.inductionOn qh (fun h' => Quot.inductionOn qf (fun f' => rfl)))
  comp_zero := fun {X Y Z} g => by
    cases g with | up qg =>
    refine Quot.inductionOn qg (fun g' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n _ => abHom_map_zero (g'.f n))
  zero_comp := fun f => by
    cases f with | up qf => refine Quot.inductionOn qf (fun f' => rfl)
  zeroObj := chZeroObj
  hom_from_zeroObj := fun X f => by
    cases f with | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n _ => abHom_map_zero (f'.f n))
  hom_to_zeroObj := fun X f => by
    cases f with | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun _ _ => rfl)

private def kId (X : ChCx) : KHom X X := kMk (chId X)
private def kZero {X Y : ChCx} : KHom X Y := kMk (chZero X Y)
private theorem kId_comp {X Y : ChCx} (f : KHom X Y) : kComp (kId Y) f = f :=
  KAbAddCat.id_comp f
private theorem kComp_id {X Y : ChCx} (f : KHom X Y) : kComp f (kId X) = f :=
  KAbAddCat.comp_id f
private theorem kComp_assoc {W X Y Z : ChCx} (h : KHom Y Z) (g : KHom X Y) (f : KHom W X) :
    kComp (kComp h g) f = kComp h (kComp g f) :=
  KAbAddCat.comp_assoc h g f
private theorem kZero_comp {X Y Z : ChCx} (f : KHom X Y) :
    kComp (kZero : KHom Y Z) f = kZero :=
  KAbAddCat.zero_comp f
private theorem kComp_neg {X Y Z : ChCx} (g : KHom Y Z) (f : KHom X Y) :
    kComp g (kNeg f) = kNeg (kComp g f) :=
  comp_neg KAbAddCat g f
private theorem kNeg_comp {X Y Z : ChCx} (g : KHom Y Z) (f : KHom X Y) :
    kComp (kNeg g) f = kNeg (kComp g f) :=
  neg_comp KAbAddCat g f
private theorem kNeg_neg {X Y : ChCx} (f : KHom X Y) : kNeg (kNeg f) = f :=
  neg_neg KAbAddCat f
private theorem kIsIso_iff {X Y : ChCx} (f : KHom X Y) :
    IsIso KAbAddCat f ↔ ∃ g : KHom Y X, kComp g f = kId X ∧ kComp f g = kId Y :=
  Iff.rfl

/-! ### Shift, Inverse Shift, Mapping Cone & Verdier Axioms in K(Ab) -/

private def chShift (X : ChCx) : ChCx where
  obj := fun n => X.obj (n + 1)
  d := fun n => abNegHom (X.d (n + 1))
  d_sq := fun n x => by
    change (X.obj (n + 1 + 1 + 1)).neg ((X.d (n + 1 + 1)).fn ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x))) = _
    rw [abHom_map_neg, ab_neg_neg, X.d_sq (n + 1) x]

private def chShiftMap {X Y : ChCx} (u : ChMap X Y) : ChMap (chShift X) (chShift Y) where
  f := fun n => u.f (n + 1)
  comm := fun n x => by
    let x' : (X.obj (n + 1)).A := x
    change (Y.obj (n + 1 + 1)).neg ((Y.d (n + 1)).fn ((u.f (n + 1)).fn x')) =
      (u.f (n + 1 + 1)).fn ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x'))
    rw [abHom_map_neg, u.comm (n + 1) x']

private theorem chHtpy_shift {X Y : ChCx} {u v : ChMap X Y} (h : ChHtpy X Y u v) :
    ChHtpy (chShift X) (chShift Y) (chShiftMap u) (chShiftMap v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => abNegHom (s (n + 1)), fun n x => ?_⟩
  have h1 := hs (n + 1) x
  change (Y.obj (n + 1 + 1)).add ((u.f (n + 1 + 1)).fn x) ((Y.obj (n + 1 + 1)).neg ((v.f (n + 1 + 1)).fn x)) =
    (Y.obj (n + 1 + 1)).add ((Y.obj (n + 1 + 1)).neg ((Y.d (n + 1)).fn ((Y.obj (n + 1)).neg ((s (n + 1)).fn x))))
      ((Y.obj (n + 1 + 1)).neg ((s (n + 1 + 1)).fn ((X.obj (n + 1 + 1 + 1)).neg ((X.d (n + 1 + 1)).fn x))))
  rw [abHom_map_neg, ab_neg_neg, abHom_map_neg, ab_neg_neg]
  exact h1

private def kShiftMap {X Y : ChCx} (u : KHom X Y) : KHom (chShift X) (chShift Y) :=
  ULift.up (Quot.lift (fun u' => Quot.mk _ (chShiftMap u'))
    (fun _ _ h => Quot.sound (chHtpy_shift h)) u.down)

private def chShiftInv (X : ChCx) : ChCx where
  obj := fun n => X.obj (n - 1)
  d := fun n =>
    abComp (abCast (congrArg X.obj (show (n - 1) + 1 = (n + 1) - 1 by omega)))
      (abNegHom (X.d (n - 1)))
  d_sq := fun n x => by
    have h1 : (n - 1) + 1 = (n + 1) - 1 := by omega
    have h2 : ((n + 1) - 1) + 1 = (n + 1 + 1) - 1 := by omega
    have hcast : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
      intro m k hm y; subst hm; rfl
    change (abCast (congrArg X.obj h2)).fn
      ((X.obj ((n + 1) - 1 + 1)).neg
        ((X.d ((n + 1) - 1)).fn
          ((abCast (congrArg X.obj h1)).fn
            ((X.obj ((n - 1) + 1)).neg ((X.d (n - 1)).fn x))))) = _
    rw [hcast _ _ h1, abHom_map_neg, abHom_map_neg, X.d_sq (n - 1) x, ab_neg_zero,
        abHom_map_zero, abHom_map_zero, ab_neg_zero]

private def chShiftInvMap {X Y : ChCx} (u : ChMap X Y) : ChMap (chShiftInv X) (chShiftInv Y) where
  f := fun n => u.f (n - 1)
  comm := fun n x => by
    let x' : (X.obj (n - 1)).A := x
    have h1 : (n - 1) + 1 = (n + 1) - 1 := by omega
    have hnat : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (abCast (congrArg Y.obj hm)).fn ((u.f m).fn y) =
          (u.f k).fn ((abCast (congrArg X.obj hm)).fn y) := by
      intro m k hm y; subst hm; rfl
    change (abCast (congrArg Y.obj h1)).fn ((Y.obj ((n - 1) + 1)).neg ((Y.d (n - 1)).fn ((u.f (n - 1)).fn x'))) =
      (u.f ((n + 1) - 1)).fn ((abCast (congrArg X.obj h1)).fn ((X.obj ((n - 1) + 1)).neg ((X.d (n - 1)).fn x')))
    rw [u.comm (n - 1) x', ← abHom_map_neg (u.f ((n - 1) + 1)), hnat _ _ h1]

private theorem chHtpy_shiftInv {X Y : ChCx} {u v : ChMap X Y} (h : ChHtpy X Y u v) :
    ChHtpy (chShiftInv X) (chShiftInv Y) (chShiftInvMap u) (chShiftInvMap v) := by
  obtain ⟨s, hs⟩ := h
  have hcast : ∀ (m : Int), (m + 1) - 1 = (m - 1) + 1 := fun m => by omega
  refine ⟨fun n => abComp (abNegHom (s (n - 1)))
    (abCast (congrArg X.obj (hcast n))), fun n x => ?_⟩
  let x' : (X.obj ((n + 1) - 1)).A := x
  have h1 := hs (n - 1) ((abCast (congrArg X.obj (hcast n))).fn x')
  have hcast_u : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
      (u.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
        (abCast (congrArg Y.obj hm)).fn ((u.f m).fn y) := by
    intro m k hm y; subst hm; rfl
  have hcast_v : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
      (v.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
        (abCast (congrArg Y.obj hm)).fn ((v.f m).fn y) := by
    intro m k hm y; subst hm; rfl
  have h2 := congrArg (abCast (congrArg Y.obj (hcast n).symm)).fn h1
  rw [hcast_u ((n + 1) - 1) ((n - 1) + 1) (hcast n) x', hcast_v ((n + 1) - 1) ((n - 1) + 1) (hcast n) x'] at h2
  have hinv_Y : ∀ (m k : Int) (hm : m = k) (y : (Y.obj m).A),
      (abCast (congrArg Y.obj hm.symm)).fn ((abCast (congrArg Y.obj hm)).fn y) = y := by
    intro m k hm y; subst hm; rfl
  have hcast_s : ∀ (m k : Int) (hm : m = k) (y : (X.obj (m + 1)).A),
      (s k).fn ((abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn y) =
        (abCast (congrArg Y.obj hm)).fn ((s m).fn y) := by
    intro m k hm y; subst hm; rfl
  have hcast_d : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
      (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
        (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
    intro m k hm y; subst hm; rfl
  rw [(abCast _).map_add, abHom_map_neg, abCast_fn_self, abCast_fn_self, (abCast _).map_add] at h2
  change (Y.obj ((n + 1) - 1)).add ((u.f ((n + 1) - 1)).fn x')
      ((Y.obj ((n + 1) - 1)).neg ((v.f ((n + 1) - 1)).fn x')) =
    (Y.obj ((n + 1) - 1)).add
      ((abCast (congrArg Y.obj (hcast n).symm)).fn
        ((Y.obj ((n - 1) + 1)).neg
          ((Y.d (n - 1)).fn ((Y.obj (n - 1)).neg ((s (n - 1)).fn ((abCast (congrArg X.obj (hcast n))).fn x'))))))
      ((Y.obj ((n + 1) - 1)).neg
        ((s ((n + 1) - 1)).fn
          ((abCast (congrArg X.obj (hcast (n + 1)))).fn
            ((abCast (congrArg X.obj (show (n + 1 - 1) + 1 = n + 1 + 1 - 1 by omega))).fn
              ((X.obj ((n + 1 - 1) + 1)).neg ((X.d ((n + 1) - 1)).fn x'))))))
  rw [abHom_map_neg, abHom_map_neg, abHom_map_neg, ab_neg_neg]
  have hstep2 :
      (Y.obj ((n + 1) - 1)).neg
        ((s ((n + 1) - 1)).fn
          ((abCast (congrArg X.obj (hcast (n + 1)))).fn
            ((abCast (congrArg X.obj (show (n + 1 - 1) + 1 = n + 1 + 1 - 1 by omega))).fn
              ((X.obj ((n + 1 - 1) + 1)).neg ((X.d ((n + 1) - 1)).fn x'))))) =
      (abCast (congrArg Y.obj (hcast n).symm)).fn
        ((s ((n - 1) + 1)).fn ((X.d ((n - 1) + 1)).fn ((abCast (congrArg X.obj (hcast n))).fn x'))) := by
    have hcomp_id : ∀ (y : (X.obj ((n + 1 - 1) + 1)).A),
        (abCast (congrArg X.obj (hcast (n + 1)))).fn
          ((abCast (congrArg X.obj (show (n + 1 - 1) + 1 = n + 1 + 1 - 1 by omega))).fn y) = y := by
      intro y
      exact congrArg (fun f => f.fn y) (abCast_trans
        (congrArg X.obj (show (n + 1 - 1) + 1 = n + 1 + 1 - 1 by omega))
        (congrArg X.obj (hcast (n + 1))))
    rw [hcomp_id, abHom_map_neg, ab_neg_neg, hcast_d _ _ (hcast n),
        ← hcast_s ((n - 1) + 1) ((n + 1) - 1) (hcast n).symm]
    have hcomp_id2 : ∀ (y : (X.obj ((n + 1 - 1) + 1)).A),
        (abCast (congrArg X.obj (show ((n - 1) + 1) + 1 = ((n + 1) - 1) + 1 by omega))).fn
          ((abCast (congrArg X.obj (show ((n + 1) - 1) + 1 = ((n - 1) + 1) + 1 by omega))).fn y) = y := by
      intro y
      exact congrArg (fun f => f.fn y) (abCast_trans
        (congrArg X.obj (show ((n + 1) - 1) + 1 = ((n - 1) + 1) + 1 by omega))
        (congrArg X.obj (show ((n - 1) + 1) + 1 = ((n + 1) - 1) + 1 by omega)))
    rw [hcomp_id2]
  rw [hstep2]
  exact h2

private def kShiftInvMap {X Y : ChCx} (u : KHom X Y) : KHom (chShiftInv X) (chShiftInv Y) :=
  ULift.up (Quot.lift (fun u' => Quot.mk _ (chShiftInvMap u'))
    (fun _ _ h => Quot.sound (chHtpy_shiftInv h)) u.down)

private def chShiftUnit (X : ChCx) : ChMap X (chShiftInv (chShift X)) where
  f := fun n => abCast (congrArg X.obj (show n = (n - 1) + 1 by omega))
  comm := fun n x => by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n + 1 = (n + 1 - 1) + 1 := by omega
    have h3 : (n - 1) + 1 + 1 = (n + 1 - 1) + 1 := by omega
    have hcast_d : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
      intro m k hm y; subst hm; rfl
    change (abCast (congrArg X.obj h3)).fn
        ((X.obj ((n - 1) + 1 + 1)).neg
          ((X.obj ((n - 1) + 1 + 1)).neg
            ((X.d ((n - 1) + 1)).fn ((abCast (congrArg X.obj h1)).fn x)))) =
      (abCast (congrArg X.obj h2)).fn ((X.d n).fn x)
    rw [ab_neg_neg, hcast_d n ((n - 1) + 1) h1 x]
    exact congrArg (fun f => f.fn ((X.d n).fn x))
      (abCast_trans (congrArg X.obj (show n + 1 = (n - 1) + 1 + 1 by omega))
        (congrArg X.obj h3))

private def chShiftUnitInv (X : ChCx) : ChMap (chShiftInv (chShift X)) X where
  f := fun n => abCast (congrArg X.obj (show (n - 1) + 1 = n by omega))
  comm := fun n x => by
    have h1 : (n - 1) + 1 = n := by omega
    have h2 : (n + 1 - 1) + 1 = n + 1 := by omega
    have h3 : (n - 1) + 1 + 1 = (n + 1 - 1) + 1 := by omega
    have hcast_d : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
      intro m k hm y; subst hm; rfl
    change (X.d n).fn ((abCast (congrArg X.obj h1)).fn x) =
      (abCast (congrArg X.obj h2)).fn
        ((abCast (congrArg X.obj h3)).fn
          ((X.obj ((n - 1) + 1 + 1)).neg
            ((X.obj ((n - 1) + 1 + 1)).neg ((X.d ((n - 1) + 1)).fn x))))
    rw [ab_neg_neg, hcast_d ((n - 1) + 1) n h1 x]
    symm
    exact congrArg (fun f => f.fn ((X.d ((n - 1) + 1)).fn x))
      (abCast_trans (congrArg X.obj h3) (congrArg X.obj h2))

private def chShiftCounit (X : ChCx) : ChMap (chShift (chShiftInv X)) X where
  f := fun n => abCast (congrArg X.obj (show (n + 1) - 1 = n by omega))
  comm := fun n x => by
    let x' : (X.obj ((n + 1) - 1)).A := x
    have h1 : (n + 1) - 1 = n := by omega
    have h2 : (n + 1 + 1) - 1 = n + 1 := by omega
    have h3 : (n + 1 - 1) + 1 = (n + 1 + 1) - 1 := by omega
    have hcast_d : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
      intro m k hm y; subst hm; rfl
    change (X.d n).fn ((abCast (congrArg X.obj h1)).fn x') =
      (abCast (congrArg X.obj h2)).fn
        ((X.obj ((n + 1 + 1) - 1)).neg
          ((abCast (congrArg X.obj h3)).fn
            ((X.obj ((n + 1 - 1) + 1)).neg ((X.d ((n + 1) - 1)).fn x'))))
    rw [abHom_map_neg, abHom_map_neg, abHom_map_neg, ab_neg_neg, hcast_d ((n + 1) - 1) n h1 x']
    exact (abCast_fn_trans (congrArg X.obj h3) (congrArg X.obj h2) ((X.d ((n + 1) - 1)).fn x')).symm

private def chShiftCounitInv (X : ChCx) : ChMap X (chShift (chShiftInv X)) where
  f := fun n => abCast (congrArg X.obj (show n = (n + 1) - 1 by omega))
  comm := fun n x => by
    have h1 : n = (n + 1) - 1 := by omega
    have h2 : n + 1 = (n + 1 + 1) - 1 := by omega
    have h3 : (n + 1 - 1) + 1 = (n + 1 + 1) - 1 := by omega
    have hcast_d : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
      intro m k hm y; subst hm; rfl
    change (X.obj ((n + 1 + 1) - 1)).neg
        ((abCast (congrArg X.obj h3)).fn
          ((X.obj ((n + 1 - 1) + 1)).neg ((X.d ((n + 1) - 1)).fn ((abCast (congrArg X.obj h1)).fn x)))) =
      (abCast (congrArg X.obj h2)).fn ((X.d n).fn x)
    rw [abHom_map_neg, ab_neg_neg, hcast_d n ((n + 1) - 1) h1 x]
    exact congrArg (fun f => f.fn ((X.d n).fn x))
      (abCast_trans (congrArg X.obj (show n + 1 = (n + 1 - 1) + 1 by omega))
        (congrArg X.obj h3))

/-! ### Mapping Cone and Distinguished Triangles in K(Ab) -/

private def chCone {X Y : ChCx} (f : ChMap X Y) : ChCx where
  obj := fun n => abProd (X.obj (n + 1)) (Y.obj n)
  d := fun n =>
    ⟨fun p => ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn p.1),
               (Y.obj (n + 1)).add ((f.f (n + 1)).fn p.1) ((Y.d n).fn p.2)),
     fun p q => Prod.ext
       (by dsimp only [abProd]; rw [(X.d (n + 1)).map_add, ab_neg_add])
       (by
         dsimp only [abProd]
         rw [(f.f (n + 1)).map_add, (Y.d n).map_add]
         let G := Y.obj (n + 1)
         calc G.add (G.add ((f.f (n + 1)).fn p.1) ((f.f (n + 1)).fn q.1))
                    (G.add ((Y.d n).fn p.2) ((Y.d n).fn q.2))
             = G.add ((f.f (n + 1)).fn p.1) (G.add ((f.f (n + 1)).fn q.1)
                 (G.add ((Y.d n).fn p.2) ((Y.d n).fn q.2))) := G.add_assoc _ _ _
           _ = G.add ((f.f (n + 1)).fn p.1) (G.add ((Y.d n).fn p.2)
                 (G.add ((f.f (n + 1)).fn q.1) ((Y.d n).fn q.2))) := by
               rw [← G.add_assoc ((f.f (n + 1)).fn q.1), G.add_comm ((f.f (n + 1)).fn q.1), G.add_assoc]
           _ = G.add (G.add ((f.f (n + 1)).fn p.1) ((Y.d n).fn p.2))
                 (G.add ((f.f (n + 1)).fn q.1) ((Y.d n).fn q.2)) := (G.add_assoc _ _ _).symm)⟩
  d_sq := fun n p => Prod.ext
    (by
      let p1 : (X.obj (n + 1)).A := p.1
      change (X.obj (n + 1 + 1 + 1)).neg ((X.d (n + 1 + 1)).fn
        ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn p1))) = (X.obj (n + 1 + 1 + 1)).zero
      rw [abHom_map_neg, ab_neg_neg, X.d_sq (n + 1) p1])
    (by
      let p1 : (X.obj (n + 1)).A := p.1
      let p2 : (Y.obj n).A := p.2
      change (Y.obj (n + 1 + 1)).add ((f.f (n + 1 + 1)).fn ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn p1)))
        ((Y.d (n + 1)).fn ((Y.obj (n + 1)).add ((f.f (n + 1)).fn p1) ((Y.d n).fn p2))) = (Y.obj (n + 1 + 1)).zero
      rw [abHom_map_neg, (Y.d (n + 1)).map_add, Y.d_sq n p2, (Y.obj (n + 1 + 1)).add_zero,
          f.comm (n + 1), (Y.obj (n + 1 + 1)).add_comm, (Y.obj (n + 1 + 1)).add_neg])

private def coneIn {X Y : ChCx} (f : ChMap X Y) : ChMap Y (chCone f) where
  f := fun n => ⟨fun y => ((X.obj (n + 1)).zero, y),
    fun _ _ => Prod.ext ((X.obj (n + 1)).add_zero _).symm rfl⟩
  comm := fun n y => Prod.ext
    (by
      change (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn (X.obj (n + 1)).zero) = (X.obj (n + 1 + 1)).zero
      rw [abHom_map_zero, ab_neg_zero])
    (by
      change (Y.obj (n + 1)).add ((f.f (n + 1)).fn (X.obj (n + 1)).zero) ((Y.d n).fn y) = (Y.d n).fn y
      rw [abHom_map_zero, ab_zero_add])

private def coneOut {X Y : ChCx} (f : ChMap X Y) : ChMap (chCone f) (chShift X) where
  f := fun _ => ⟨fun p => p.1, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

private def KDistTri {X Y Z : ChCx} (u : KHom X Y) (v : KHom Y Z) (w : KHom Z (chShift X)) : Prop :=
  ∃ (X' Y' : ChCx) (f' : ChMap X' Y')
    (α : KHom X X') (β : KHom Y Y') (γ : KHom Z (chCone f')),
    IsIso KAbAddCat α ∧ IsIso KAbAddCat β ∧ IsIso KAbAddCat γ ∧
    kComp β u = kComp (kMk f') α ∧
    kComp γ v = kComp (kMk (coneIn f')) β ∧
    kComp (kShiftMap α) w = kComp (kMk (coneOut f')) γ

private theorem kDistTri_std {X Y : ChCx} (f : ChMap X Y) :
    KDistTri (kMk f) (kMk (coneIn f)) (kMk (coneOut f)) :=
  ⟨X, Y, f, kId X, kId Y, kId (chCone f),
    ⟨kId X, rfl, rfl⟩, ⟨kId Y, rfl, rfl⟩, ⟨kId (chCone f), rfl, rfl⟩,
    rfl, rfl, rfl⟩

private theorem kDistTri_iso {X Y Z X' Y' Z' : ChCx}
    {f : KHom X Y} {g : KHom Y Z} {h : KHom Z (chShift X)}
    {f' : KHom X' Y'} {g' : KHom Y' Z'} {h' : KHom Z' (chShift X')}
    (u : KHom X X') (v : KHom Y Y') (w : KHom Z Z')
    (hu : IsIso KAbAddCat u) (hv : IsIso KAbAddCat v) (hw : IsIso KAbAddCat w)
    (hsq1 : kComp v f = kComp f' u)
    (hsq2 : kComp w g = kComp g' v)
    (hsq3 : kComp (kShiftMap u) h = kComp h' w)
    (hd : KDistTri f g h) : KDistTri f' g' h' := by
  obtain ⟨A, B, φ, α, β, γ, hα, hβ, hγ, hc1, hc2, hc3⟩ := hd
  obtain ⟨uInv, huL, huR⟩ := (kIsIso_iff u).mp hu
  obtain ⟨vInv, hvL, hvR⟩ := (kIsIso_iff v).mp hv
  obtain ⟨wInv, hwL, hwR⟩ := (kIsIso_iff w).mp hw
  obtain ⟨αInv, hαL, hαR⟩ := (kIsIso_iff α).mp hα
  obtain ⟨βInv, hβL, hβR⟩ := (kIsIso_iff β).mp hβ
  obtain ⟨γInv, hγL, hγR⟩ := (kIsIso_iff γ).mp hγ
  have hsh_comp : ∀ {P Q R : ChCx} (q : KHom Q R) (p : KHom P Q),
      kShiftMap (kComp q p) = kComp (kShiftMap q) (kShiftMap p) := by
    intro P Q R q p
    cases q with | up q1 => cases p with | up p1 =>
    refine Quot.inductionOn q1 (fun q' => Quot.inductionOn p1 (fun p' => rfl))
  have hsh_id : ∀ P : ChCx, kShiftMap (kId P) = kId (chShift P) := fun _ => rfl
  refine ⟨A, B, φ, kComp α uInv, kComp β vInv, kComp γ wInv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (kIsIso_iff _).mpr ⟨kComp u αInv, by rw [kComp_assoc, ← kComp_assoc αInv, hαL, kId_comp, huR],
      by rw [kComp_assoc, ← kComp_assoc uInv, huL, kId_comp, hαR]⟩
  · exact (kIsIso_iff _).mpr ⟨kComp v βInv, by rw [kComp_assoc, ← kComp_assoc βInv, hβL, kId_comp, hvR],
      by rw [kComp_assoc, ← kComp_assoc vInv, hvL, kId_comp, hβR]⟩
  · exact (kIsIso_iff _).mpr ⟨kComp w γInv, by rw [kComp_assoc, ← kComp_assoc γInv, hγL, kId_comp, hwR],
      by rw [kComp_assoc, ← kComp_assoc wInv, hwL, kId_comp, hγR]⟩
  · have h1 : kComp vInv (kComp v f) = kComp vInv (kComp f' u) := congrArg (kComp vInv) hsq1
    rw [← kComp_assoc, hvL, kId_comp] at h1
    have h2 : kComp f uInv = kComp vInv f' := by
      have := congrArg (fun k => kComp k uInv) h1
      rw [kComp_assoc, kComp_assoc, huR, kComp_id] at this
      exact this
    calc kComp (kComp β vInv) f' = kComp β (kComp vInv f') := kComp_assoc _ _ _
      _ = kComp β (kComp f uInv) := by rw [← h2]
      _ = kComp (kComp β f) uInv := (kComp_assoc _ _ _).symm
      _ = kComp (kComp (kMk φ) α) uInv := by rw [hc1]
      _ = kComp (kMk φ) (kComp α uInv) := kComp_assoc _ _ _
  · have h1 : kComp wInv (kComp w g) = kComp wInv (kComp g' v) := congrArg (kComp wInv) hsq2
    rw [← kComp_assoc, hwL, kId_comp] at h1
    have h2 : kComp g vInv = kComp wInv g' := by
      have := congrArg (fun k => kComp k vInv) h1
      rw [kComp_assoc, kComp_assoc, hvR, kComp_id] at this
      exact this
    calc kComp (kComp γ wInv) g' = kComp γ (kComp wInv g') := kComp_assoc _ _ _
      _ = kComp γ (kComp g vInv) := by rw [← h2]
      _ = kComp (kComp γ g) vInv := (kComp_assoc _ _ _).symm
      _ = kComp (kComp (kMk (coneIn φ)) β) vInv := by rw [hc2]
      _ = kComp (kMk (coneIn φ)) (kComp β vInv) := kComp_assoc _ _ _
  · have hsh_uL : kComp (kShiftMap uInv) (kShiftMap u) = kId (chShift X) := by
      rw [← hsh_comp, huL, hsh_id]
    have h1 : kComp (kShiftMap uInv) (kComp (kShiftMap u) h) =
        kComp (kShiftMap uInv) (kComp h' w) := congrArg (kComp (kShiftMap uInv)) hsq3
    rw [← kComp_assoc, hsh_uL, kId_comp] at h1
    have h2 : kComp h wInv = kComp (kShiftMap uInv) h' := by
      have := congrArg (fun k => kComp k wInv) h1
      rw [kComp_assoc, kComp_assoc, hwR, kComp_id] at this
      exact this
    calc kComp (kShiftMap (kComp α uInv)) h'
        = kComp (kComp (kShiftMap α) (kShiftMap uInv)) h' := by rw [hsh_comp]
      _ = kComp (kShiftMap α) (kComp (kShiftMap uInv) h') := kComp_assoc _ _ _
      _ = kComp (kShiftMap α) (kComp h wInv) := by rw [← h2]
      _ = kComp (kComp (kShiftMap α) h) wInv := (kComp_assoc _ _ _).symm
      _ = kComp (kComp (kMk (coneOut φ)) γ) wInv := by rw [hc3]
      _ = kComp (kMk (coneOut φ)) (kComp γ wInv) := kComp_assoc _ _ _

private theorem kDistTri_id (X : ChCx) :
    KDistTri (kId X) (kZero : KHom X chZeroObj)
      (kZero : KHom chZeroObj (chShift X)) := by
  have hcone0 : kMk (chId (chCone (chId X))) = kMk (chZero (chCone (chId X)) (chCone (chId X))) := by
    rw [kMk_eq_iff]
    refine ⟨fun n => ⟨fun p => (p.2, (X.obj n).zero), fun _ _ => Prod.ext rfl ((X.obj n).add_zero _).symm⟩,
      fun n p => Prod.ext ?_ ?_⟩
    · change (X.obj (n + 1 + 1)).add p.1 ((X.obj (n + 1 + 1)).neg (X.obj (n + 1 + 1)).zero) =
        (X.obj (n + 1 + 1)).add ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn p.2))
          ((X.obj (n + 1 + 1)).add p.1 ((X.d (n + 1)).fn p.2))
      rw [ab_neg_zero, (X.obj (n + 1 + 1)).add_zero, ab_add_neg_add]
    · let p2 : (X.obj (n + 1)).A := p.2
      change (X.obj (n + 1)).add p2 ((X.obj (n + 1)).neg (X.obj (n + 1)).zero) =
        (X.obj (n + 1)).add ((X.obj (n + 1)).add p2 ((X.d n).fn (X.obj n).zero)) (X.obj (n + 1)).zero
      rw [ab_neg_zero, abHom_map_zero, (X.obj (n + 1)).add_zero, (X.obj (n + 1)).add_zero]
  refine ⟨X, X, chId X, kId X, kId X, kZero,
    ⟨kId X, rfl, rfl⟩, ⟨kId X, rfl, rfl⟩, ?_, rfl, ?_, ?_⟩
  · refine (kIsIso_iff _).mpr ⟨kZero, KAbAddCat.hom_to_zeroObj chZeroObj _, ?_⟩
    rw [kZero_comp]
    exact hcone0.symm
  · have h1 : kComp (kZero : KHom chZeroObj (chCone (chId X))) (kZero : KHom X chZeroObj) =
        kZero := kZero_comp _
    have h2 : kComp (kMk (coneIn (chId X))) (kId X) =
        kComp (kMk (chId (chCone (chId X)))) (kMk (coneIn (chId X))) := by
      rw [kComp_id]; exact (kId_comp _).symm
    rw [h1, h2, hcone0]
    exact (kZero_comp _).symm
  · exact (KAbAddCat.hom_from_zeroObj (chShift X) _).symm

private theorem kDistTri_rot_fwd_std {X Y : ChCx} (f : ChMap X Y) :
    KDistTri (kMk (coneIn f)) (kMk (coneOut f)) (kNeg (kShiftMap (kMk f))) := by
  let θ : ChMap (chShift X) (chCone (coneIn f)) :=
    ⟨fun n => ⟨fun x => ((Y.obj (n + 1)).neg ((f.f (n + 1)).fn x), (x, (Y.obj n).zero)),
      fun x₁ x₂ => by
        let a₁ : (X.obj (n + 1)).A := x₁
        let a₂ : (X.obj (n + 1)).A := x₂
        exact Prod.ext (by dsimp only [chShift, chCone, abProd]; rw [(f.f (n + 1)).map_add a₁ a₂, ab_neg_add])
          (Prod.ext rfl ((Y.obj n).add_zero _).symm)⟩,
     fun n x => by
       let x' : (X.obj (n + 1)).A := x
       apply Prod.ext
       · change (Y.obj (n + 1 + 1)).neg ((Y.d (n + 1)).fn ((Y.obj (n + 1)).neg ((f.f (n + 1)).fn x'))) =
           (Y.obj (n + 1 + 1)).neg ((f.f (n + 1 + 1)).fn ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x')))
         rw [abHom_map_neg, ab_neg_neg, abHom_map_neg, ab_neg_neg, f.comm (n + 1) x']
       · apply Prod.ext
         · change (X.obj (n + 1 + 1)).add (X.obj (n + 1 + 1)).zero
               ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x')) =
             (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x')
           exact ab_zero_add _ _
         · change (Y.obj (n + 1)).add ((Y.obj (n + 1)).neg ((f.f (n + 1)).fn x'))
               ((Y.obj (n + 1)).add ((f.f (n + 1)).fn x') ((Y.d n).fn (Y.obj n).zero)) = (Y.obj (n + 1)).zero
           rw [abHom_map_zero, (Y.obj (n + 1)).add_zero, (Y.obj (n + 1)).add_comm, (Y.obj (n + 1)).add_neg]⟩
  let ψ : ChMap (chCone (coneIn f)) (chShift X) :=
    ⟨fun n => ⟨fun p => p.2.1, fun _ _ => rfl⟩,
     fun n p => by
       let x' : (X.obj (n + 1)).A := p.2.1
       change (X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x') =
         (X.obj (n + 1 + 1)).add (X.obj (n + 1 + 1)).zero
           ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn x'))
       exact (ab_zero_add _ _).symm⟩
  have hψθ : kComp (kMk ψ) (kMk θ) = kId (chShift X) := rfl
  have hθψ : kComp (kMk θ) (kMk ψ) = kId (chCone (coneIn f)) := by
    symm
    change kMk (chId _) = kMk (chComp θ ψ)
    rw [kMk_eq_iff]
    refine ⟨fun n => ⟨fun p => (p.2.2, ((X.obj (n + 1)).zero, (Y.obj n).zero)),
      fun _ _ => Prod.ext rfl (Prod.ext ((X.obj (n + 1)).add_zero _).symm ((Y.obj n).add_zero _).symm)⟩,
      fun n p => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · let p1 : (Y.obj (n + 1 + 1)).A := p.1
      let p21 : (X.obj (n + 1 + 1)).A := p.2.1
      let p22 : (Y.obj (n + 1)).A := p.2.2
      change (Y.obj (n + 1 + 1)).add p1 ((Y.obj (n + 1 + 1)).neg ((Y.obj (n + 1 + 1)).neg ((f.f (n + 1 + 1)).fn p21))) =
        (Y.obj (n + 1 + 1)).add ((Y.obj (n + 1 + 1)).neg ((Y.d (n + 1)).fn p22))
          ((Y.obj (n + 1 + 1)).add p1 ((Y.obj (n + 1 + 1)).add ((f.f (n + 1 + 1)).fn p21) ((Y.d (n + 1)).fn p22)))
      rw [ab_neg_neg, ← (Y.obj (n + 1 + 1)).add_assoc p1, ab_add_neg_add]
    · let p21 : (X.obj (n + 1 + 1)).A := p.2.1
      change (X.obj (n + 1 + 1)).add p21 ((X.obj (n + 1 + 1)).neg p21) =
        (X.obj (n + 1 + 1)).add
          ((X.obj (n + 1 + 1)).add (X.obj (n + 1 + 1)).zero
            ((X.obj (n + 1 + 1)).neg ((X.d (n + 1)).fn (X.obj (n + 1)).zero)))
          (X.obj (n + 1 + 1)).zero
      rw [(X.obj (n + 1 + 1)).add_neg, abHom_map_zero, ab_neg_zero, (X.obj (n + 1 + 1)).add_zero,
          (X.obj (n + 1 + 1)).add_zero]
    · let p22 : (Y.obj (n + 1)).A := p.2.2
      change (Y.obj (n + 1)).add p22 ((Y.obj (n + 1)).neg (Y.obj (n + 1)).zero) =
        (Y.obj (n + 1)).add ((Y.obj (n + 1)).add p22
          ((Y.obj (n + 1)).add ((f.f (n + 1)).fn (X.obj (n + 1)).zero) ((Y.d n).fn (Y.obj n).zero))) (Y.obj (n + 1)).zero
      rw [ab_neg_zero, abHom_map_zero, abHom_map_zero, (Y.obj (n + 1)).add_zero,
          (Y.obj (n + 1)).add_zero, (Y.obj (n + 1)).add_zero, (Y.obj (n + 1)).add_zero]
  have hsq2 : kComp (kMk θ) (kMk (coneOut f)) = kComp (kMk (coneIn (coneIn f))) (kId (chCone f)) := by
    have hψ_in : kComp (kMk ψ) (kMk (coneIn (coneIn f))) = kMk (coneOut f) := rfl
    rw [kComp_id, ← hψ_in, ← kComp_assoc, hθψ, kId_comp]
  have hsq3 : kComp (kShiftMap (kId Y)) (kNeg (kShiftMap (kMk f))) =
      kComp (kMk (coneOut (coneIn f))) (kMk θ) := rfl
  exact ⟨Y, chCone f, coneIn f, kId Y, kId (chCone f), kMk θ,
    ⟨kId Y, rfl, rfl⟩, ⟨kId (chCone f), rfl, rfl⟩, ⟨kMk ψ, hψθ, hθψ⟩,
    rfl, hsq2, hsq3⟩

private theorem kDistTri_rot_fwd {X Y Z : ChCx}
    {f : KHom X Y} {g : KHom Y Z} {h : KHom Z (chShift X)}
    (hd : KDistTri f g h) : KDistTri g h (kNeg (kShiftMap f)) := by
  obtain ⟨X', Y', φ, α, β, γ, hα, hβ, hγ, hc1, hc2, hc3⟩ := hd
  have hsh_comp : ∀ {P Q R : ChCx} (q : KHom Q R) (p : KHom P Q),
      kShiftMap (kComp q p) = kComp (kShiftMap q) (kShiftMap p) := by
    intro P Q R q p
    cases q with | up q1 => cases p with | up p1 =>
    refine Quot.inductionOn q1 (fun q' => Quot.inductionOn p1 (fun p' => rfl))
  obtain ⟨αInv, hαL, hαR⟩ := (kIsIso_iff α).mp hα
  obtain ⟨βInv, hβL, hβR⟩ := (kIsIso_iff β).mp hβ
  obtain ⟨γInv, hγL, hγR⟩ := (kIsIso_iff γ).mp hγ
  have hsh_αInv : IsIso KAbAddCat (kShiftMap αInv) :=
    (kIsIso_iff _).mpr ⟨kShiftMap α, by rw [← hsh_comp, hαR]; rfl, by rw [← hsh_comp, hαL]; rfl⟩
  refine kDistTri_iso βInv γInv (kShiftMap αInv)
    ⟨β, hβR, hβL⟩ ⟨γ, hγR, hγL⟩ hsh_αInv ?_ ?_ ?_ (kDistTri_rot_fwd_std φ)
  · have h1 := congrArg (fun k => kComp γInv (kComp k βInv)) hc2
    rw [kComp_assoc γ, ← kComp_assoc γInv, hγL, kId_comp, kComp_assoc (kMk (coneIn φ)),
        hβR, kComp_id] at h1
    exact h1.symm
  · have h1 := congrArg (fun k => kComp (kShiftMap αInv) (kComp k γInv)) hc3
    rw [kComp_assoc (kShiftMap α), ← kComp_assoc (kShiftMap αInv), ← hsh_comp, hαL,
        kComp_assoc (kMk (coneOut φ)), hγR, kComp_id] at h1
    change kComp (kId (chShift X)) (kComp h γInv) = kComp (kShiftMap αInv) (kMk (coneOut φ)) at h1
    rw [kId_comp] at h1
    exact h1.symm
  · have h1 := congrArg kShiftMap hc1
    rw [hsh_comp, hsh_comp] at h1
    have h2 := congrArg (fun k => kComp (kShiftMap βInv) (kComp k (kShiftMap αInv))) h1
    rw [kComp_assoc (kShiftMap β), ← kComp_assoc (kShiftMap βInv), ← hsh_comp, hβL,
        kComp_assoc (kShiftMap (kMk φ)), ← hsh_comp α αInv, hαR] at h2
    change kComp (kId (chShift Y)) (kComp (kShiftMap f) (kShiftMap αInv)) =
      kComp (kShiftMap βInv) (kComp (kShiftMap (kMk φ)) (kId (chShift X'))) at h2
    rw [kId_comp] at h2
    change kComp (kShiftMap f) (kShiftMap αInv) =
      kComp (kShiftMap βInv) (kComp (kShiftMap (kMk φ)) (kId (chShift X'))) at h2
    rw [kComp_id] at h2
    have h3 := congrArg kNeg h2
    rw [← kNeg_comp (kShiftMap f), ← kComp_neg (kShiftMap βInv)] at h3
    exact h3.symm

private theorem kDistTri_shiftInv_std {X Y : ChCx} (f : ChMap X Y) :
    KDistTri (kShiftInvMap (kMk f)) (kShiftInvMap (kMk (coneIn f)))
      (kNeg (kComp (kMk (chShiftCounitInv X))
        (kComp (kMk (chShiftUnitInv X)) (kShiftInvMap (kMk (coneOut f)))))) := by
  let τ : ChMap (chShiftInv (chCone f)) (chCone (chShiftInvMap f)) :=
    ⟨fun n => ⟨fun p => ((X.obj ((n + 1) - 1)).neg ((abCast (congrArg X.obj (show (n - 1) + 1 = (n + 1) - 1 by omega))).fn p.1), p.2),
      fun _ _ => Prod.ext (by dsimp only [chShiftInv, chCone, abProd]; rw [(abCast _).map_add, ab_neg_add]) rfl⟩,
     fun n p => by
       let p1 : (X.obj ((n - 1) + 1)).A := p.1
       let p2 : (Y.obj (n - 1)).A := p.2
       have h1 : (n - 1) + 1 = (n + 1) - 1 := by omega
       have hcast_dX : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
           (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
             (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
         intro m k hm y; subst hm; rfl
       have hcast_f : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
           (f.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
             (abCast (congrArg Y.obj hm)).fn ((f.f m).fn y) := by
         intro m k hm y; subst hm; rfl
       have hcast_prod1 : ∀ (m k : Int) (hm : m = k) (a : (X.obj (m + 1)).A) (b : (Y.obj m).A),
           ((abCast (congrArg (chCone f).obj hm)).fn (a, b)).1 =
             (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn a := by
         intro m k hm a b; subst hm; rfl
       have hcast_prod2 : ∀ (m k : Int) (hm : m = k) (a : (X.obj (m + 1)).A) (b : (Y.obj m).A),
           ((abCast (congrArg (chCone f).obj hm)).fn (a, b)).2 =
             (abCast (congrArg Y.obj hm)).fn b := by
         intro m k hm a b; subst hm; rfl
       apply Prod.ext
       · change (X.obj ((n + 1 + 1) - 1)).neg
             ((abCast _).fn ((X.obj (((n + 1) - 1) + 1)).neg
               ((X.d ((n + 1) - 1)).fn ((X.obj ((n + 1) - 1)).neg ((abCast (congrArg X.obj h1)).fn p1))))) =
           (X.obj ((n + 1 + 1) - 1)).neg
             ((abCast _).fn (((abCast (congrArg (chCone f).obj h1)).fn
               ((X.obj (((n - 1) + 1) + 1)).neg ((X.obj (((n - 1) + 1) + 1)).neg ((X.d ((n - 1) + 1)).fn p1)),
                (Y.obj ((n - 1) + 1)).neg ((Y.obj ((n - 1) + 1)).add ((f.f ((n - 1) + 1)).fn p1) ((Y.d (n - 1)).fn p2)))).1))
         rw [abHom_map_neg, abHom_map_neg, abHom_map_neg, ab_neg_neg,
             hcast_dX _ _ h1 p1, abCast_fn_trans, hcast_prod1 _ _ h1, abCast_fn_trans,
             ab_neg_neg]
       · change (Y.obj ((n + 1) - 1)).add
             ((f.f ((n + 1) - 1)).fn ((X.obj ((n + 1) - 1)).neg ((abCast (congrArg X.obj h1)).fn p1)))
             ((abCast (congrArg Y.obj h1)).fn ((Y.obj ((n - 1) + 1)).neg ((Y.d (n - 1)).fn p2))) =
           ((abCast (congrArg (chCone f).obj h1)).fn
             ((X.obj (((n - 1) + 1) + 1)).neg ((X.obj (((n - 1) + 1) + 1)).neg ((X.d ((n - 1) + 1)).fn p1)),
              (Y.obj ((n - 1) + 1)).neg ((Y.obj ((n - 1) + 1)).add ((f.f ((n - 1) + 1)).fn p1) ((Y.d (n - 1)).fn p2)))).2
         rw [abHom_map_neg, hcast_f _ _ h1 p1, abHom_map_neg,
             hcast_prod2 _ _ h1, ab_neg_add, (abCast _).map_add, abHom_map_neg, abHom_map_neg]⟩
  let τInv : ChMap (chCone (chShiftInvMap f)) (chShiftInv (chCone f)) :=
    ⟨fun n => ⟨fun p => ((X.obj ((n - 1) + 1)).neg ((abCast (congrArg X.obj (show (n + 1) - 1 = (n - 1) + 1 by omega))).fn p.1), p.2),
      fun _ _ => Prod.ext (by dsimp only [chShiftInv, chCone, abProd]; rw [(abCast _).map_add, ab_neg_add]) rfl⟩,
     fun n p => by
       let p1 : (X.obj ((n + 1) - 1)).A := p.1
       let p2 : (Y.obj (n - 1)).A := p.2
       have h1 : (n + 1) - 1 = (n - 1) + 1 := by omega
       have hcast_dX : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
           (X.d k).fn ((abCast (congrArg X.obj hm)).fn y) =
             (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn ((X.d m).fn y) := by
         intro m k hm y; subst hm; rfl
       have hcast_f : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
           (f.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
             (abCast (congrArg Y.obj hm)).fn ((f.f m).fn y) := by
         intro m k hm y; subst hm; rfl
       have hcast_prod1 : ∀ (m k : Int) (hm : m = k) (a : (X.obj (m + 1)).A) (b : (Y.obj m).A),
           ((abCast (congrArg (chCone f).obj hm)).fn (a, b)).1 =
             (abCast (congrArg X.obj (show m + 1 = k + 1 by omega))).fn a := by
         intro m k hm a b; subst hm; rfl
       have hcast_prod2 : ∀ (m k : Int) (hm : m = k) (a : (X.obj (m + 1)).A) (b : (Y.obj m).A),
           ((abCast (congrArg (chCone f).obj hm)).fn (a, b)).2 =
             (abCast (congrArg Y.obj hm)).fn b := by
         intro m k hm a b; subst hm; rfl
       apply Prod.ext
       · change ((abCast (congrArg (chCone f).obj h1.symm)).fn
             ((X.obj (((n - 1) + 1) + 1)).neg ((X.obj (((n - 1) + 1) + 1)).neg
               ((X.d ((n - 1) + 1)).fn ((X.obj ((n - 1) + 1)).neg ((abCast (congrArg X.obj h1)).fn p1)))),
              (Y.obj ((n - 1) + 1)).neg ((Y.obj ((n - 1) + 1)).add
               ((f.f ((n - 1) + 1)).fn ((X.obj ((n - 1) + 1)).neg ((abCast (congrArg X.obj h1)).fn p1)))
               ((Y.d (n - 1)).fn p2)))).1 =
           (X.obj (((n + 1) - 1) + 1)).neg ((abCast _).fn
             ((X.obj ((n + 1 + 1) - 1)).neg ((abCast _).fn
               ((X.obj (((n + 1) - 1) + 1)).neg ((X.d ((n + 1) - 1)).fn p1)))))
         rw [hcast_prod1 _ _ h1.symm, ab_neg_neg, abHom_map_neg, abHom_map_neg,
             hcast_dX _ _ h1 p1, abCast_fn_self, abHom_map_neg, abHom_map_neg, ab_neg_neg,
             abHom_map_neg, abCast_fn_self]
       · change ((abCast (congrArg (chCone f).obj h1.symm)).fn
             ((X.obj (((n - 1) + 1) + 1)).neg ((X.obj (((n - 1) + 1) + 1)).neg
               ((X.d ((n - 1) + 1)).fn ((X.obj ((n - 1) + 1)).neg ((abCast (congrArg X.obj h1)).fn p1)))),
              (Y.obj ((n - 1) + 1)).neg ((Y.obj ((n - 1) + 1)).add
               ((f.f ((n - 1) + 1)).fn ((X.obj ((n - 1) + 1)).neg ((abCast (congrArg X.obj h1)).fn p1)))
               ((Y.d (n - 1)).fn p2)))).2 =
           (Y.obj ((n + 1) - 1)).add ((f.f ((n + 1) - 1)).fn p1)
             ((abCast (congrArg Y.obj h1.symm)).fn ((Y.obj ((n - 1) + 1)).neg ((Y.d (n - 1)).fn p2)))
         rw [hcast_prod2 _ _ h1.symm, abHom_map_neg, abHom_map_neg (f.f _), hcast_f _ _ h1 p1,
             (abCast _).map_add, abHom_map_neg, abCast_fn_self, ab_neg_add, ab_neg_neg,
             abHom_map_neg]⟩
  have hτL : kComp (kMk τInv) (kMk τ) = kId (chShiftInv (chCone f)) := by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n p
    apply Prod.ext
    · change (X.obj ((n - 1) + 1)).neg ((abCast _).fn ((X.obj ((n + 1) - 1)).neg ((abCast _).fn p.1))) = p.1
      rw [abHom_map_neg, ab_neg_neg]
      exact abCast_fn_self _ _ p.1
    · rfl
  have hτR : kComp (kMk τ) (kMk τInv) = kId (chCone (chShiftInvMap f)) := by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n p
    apply Prod.ext
    · change (X.obj ((n + 1) - 1)).neg ((abCast _).fn ((X.obj ((n - 1) + 1)).neg ((abCast _).fn p.1))) = p.1
      rw [abHom_map_neg, ab_neg_neg]
      exact abCast_fn_self _ _ p.1
    · rfl
  refine ⟨chShiftInv X, chShiftInv Y, chShiftInvMap f,
    kId (chShiftInv X), kId (chShiftInv Y), kMk τ,
    ⟨kId _, rfl, rfl⟩, ⟨kId _, rfl, rfl⟩, ⟨kMk τInv, hτL, hτR⟩,
    rfl, ?_, ?_⟩
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n y
    apply Prod.ext
    · change (X.obj ((n + 1) - 1)).neg ((abCast _).fn (X.obj ((n - 1) + 1)).zero) = (X.obj ((n + 1) - 1)).zero
      rw [abHom_map_zero, ab_neg_zero]
    · rfl
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n p
    change (X.obj ((n + 1) - 1)).neg
        ((abCast (congrArg X.obj (show n = (n + 1) - 1 by omega))).fn
          ((abCast (congrArg X.obj (show (n - 1) + 1 = n by omega))).fn p.1)) =
      (X.obj ((n + 1) - 1)).neg
        ((abCast (congrArg X.obj (show (n - 1) + 1 = (n + 1) - 1 by omega))).fn p.1)
    congr 1
    exact abCast_fn_trans _ _ p.1

private theorem kDistTri_rot_bwd {X Y Z : ChCx}
    {f : KHom X Y} {g : KHom Y Z} {h : KHom Z (chShift X)}
    (hd : KDistTri g h (kNeg (kShiftMap f))) : KDistTri f g h := by
  have hd2 : KDistTri (kNeg (kShiftMap f)) (kNeg (kShiftMap g)) (kNeg (kShiftMap h)) :=
    kDistTri_rot_fwd (kDistTri_rot_fwd hd)
  have hd3 : KDistTri (kShiftMap f) (kShiftMap g) (kNeg (kShiftMap h)) := by
    refine kDistTri_iso (kId (chShift X)) (kNeg (kId (chShift Y)))
      (kId (chShift Z))
      ⟨kId _, rfl, rfl⟩
      ((kIsIso_iff _).mpr ⟨kNeg (kId _), by rw [kNeg_comp, kComp_neg, kNeg_neg, kId_comp],
        by rw [kNeg_comp, kComp_neg, kNeg_neg, kId_comp]⟩)
      ⟨kId _, rfl, rfl⟩ ?_ ?_ ?_ hd2
    · rw [kNeg_comp, kComp_neg, kNeg_neg, kId_comp, kComp_id]
    · rw [kId_comp, kComp_neg, kComp_id]
    · rfl
  obtain ⟨X', Y', φ, α, β, γ, hα, hβ, hγ, hc1, hc2, hc3⟩ := hd3
  have hsh_comp : ∀ {P Q R : ChCx} (q : KHom Q R) (p : KHom P Q),
      kShiftMap (kComp q p) = kComp (kShiftMap q) (kShiftMap p) := by
    intro P Q R q p
    cases q with | up q1 => cases p with | up p1 =>
    refine Quot.inductionOn q1 (fun q' => Quot.inductionOn p1 (fun p' => rfl))
  have hshInv_comp : ∀ {P Q R : ChCx} (q : KHom Q R) (p : KHom P Q),
      kShiftInvMap (kComp q p) = kComp (kShiftInvMap q) (kShiftInvMap p) := by
    intro P Q R q p
    cases q with | up q1 => cases p with | up p1 =>
    refine Quot.inductionOn q1 (fun q' => Quot.inductionOn p1 (fun p' => rfl))
  have hshInv_id : ∀ P : ChCx, kShiftInvMap (kId P) = kId (chShiftInv P) := fun _ => rfl
  have hshInv_neg : ∀ {P Q : ChCx} (p : KHom P Q), kShiftInvMap (kNeg p) = kNeg (kShiftInvMap p) := by
    intro P Q p; cases p with | up p1 => refine Quot.inductionOn p1 (fun p' => rfl)
  have hunit_inv : ∀ P : ChCx, kComp (kMk (chShiftUnitInv P)) (kMk (chShiftUnit P)) = kId P := by
    intro P; apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  have hunit_inv' : ∀ P : ChCx, kComp (kMk (chShiftUnit P)) (kMk (chShiftUnitInv P)) =
      kId (chShiftInv (chShift P)) := by
    intro P; apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  have hcounit_inv : ∀ P : ChCx, kComp (kMk (chShiftCounit P)) (kMk (chShiftCounitInv P)) = kId P := by
    intro P; apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  have hunit_nat : ∀ {P Q : ChCx} (u : KHom P Q),
      kComp (kShiftInvMap (kShiftMap u)) (kMk (chShiftUnit P)) = kComp (kMk (chShiftUnit Q)) u := by
    intro P Q u; cases u with | up q =>
    refine Quot.inductionOn q (fun u' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x
    have h1 : n = (n - 1) + 1 := by omega
    have hnat : ∀ (m k : Int) (hm : m = k) (y : (P.obj m).A),
        (u'.f k).fn ((abCast (congrArg P.obj hm)).fn y) =
          (abCast (congrArg Q.obj hm)).fn ((u'.f m).fn y) := by
      intro m k hm y; subst hm; rfl
    exact hnat n ((n - 1) + 1) h1 x
  have hunitInv_nat : ∀ {P Q : ChCx} (u : KHom P Q),
      kComp (kMk (chShiftUnitInv Q)) (kShiftInvMap (kShiftMap u)) =
        kComp u (kMk (chShiftUnitInv P)) := by
    intro P Q u
    have h1 := congrArg (fun k => kComp (kMk (chShiftUnitInv Q)) (kComp k (kMk (chShiftUnitInv P)))) (hunit_nat u)
    rw [kComp_assoc (kShiftInvMap (kShiftMap u)), hunit_inv', kComp_id,
        kComp_assoc (kMk (chShiftUnit Q)), ← kComp_assoc (kMk (chShiftUnitInv Q)), hunit_inv, kId_comp] at h1
    exact h1
  have hcounit_nat : ∀ {P Q : ChCx} (u : KHom P Q),
      kComp u (kMk (chShiftCounit P)) = kComp (kMk (chShiftCounit Q)) (kShiftMap (kShiftInvMap u)) := by
    intro P Q u; cases u with | up q =>
    refine Quot.inductionOn q (fun u' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x
    have h1 : (n + 1) - 1 = n := by omega
    have hnat : ∀ (m k : Int) (hm : m = k) (y : (P.obj m).A),
        (u'.f k).fn ((abCast (congrArg P.obj hm)).fn y) =
          (abCast (congrArg Q.obj hm)).fn ((u'.f m).fn y) := by
      intro m k hm y; subst hm; rfl
    exact hnat ((n + 1) - 1) n h1 x
  have hsh_tri : ∀ P : ChCx,
      kComp (kMk (chShiftCounit (chShift P))) (kShiftMap (kMk (chShiftUnit P))) =
        kId (chShift P) := by
    intro P; apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  obtain ⟨αInv, hαL, hαR⟩ := (kIsIso_iff α).mp hα
  obtain ⟨βInv, hβL, hβR⟩ := (kIsIso_iff β).mp hβ
  obtain ⟨γInv, hγL, hγR⟩ := (kIsIso_iff γ).mp hγ
  have hα' : IsIso KAbAddCat (kComp (kMk (chShiftUnitInv X)) (kShiftInvMap αInv)) := by
    refine (kIsIso_iff _).mpr ⟨kComp (kShiftInvMap α) (kMk (chShiftUnit X)), ?_, ?_⟩
    · rw [kComp_assoc, ← kComp_assoc (kMk (chShiftUnit X)), hunit_inv',
          kId_comp, ← hshInv_comp, hαR, hshInv_id]
    · rw [kComp_assoc, ← kComp_assoc (kShiftInvMap αInv), ← hshInv_comp,
          hαL, hshInv_id, kId_comp, hunit_inv]
  have hβ' : IsIso KAbAddCat (kComp (kMk (chShiftUnitInv Y)) (kShiftInvMap βInv)) := by
    refine (kIsIso_iff _).mpr ⟨kComp (kShiftInvMap β) (kMk (chShiftUnit Y)), ?_, ?_⟩
    · rw [kComp_assoc, ← kComp_assoc (kMk (chShiftUnit Y)), hunit_inv',
          kId_comp, ← hshInv_comp, hβR, hshInv_id]
    · rw [kComp_assoc, ← kComp_assoc (kShiftInvMap βInv), ← hshInv_comp,
          hβL, hshInv_id, kId_comp, hunit_inv]
  have hγ' : IsIso KAbAddCat (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv)) := by
    refine (kIsIso_iff _).mpr ⟨kComp (kShiftInvMap γ) (kMk (chShiftUnit Z)), ?_, ?_⟩
    · rw [kComp_assoc, ← kComp_assoc (kMk (chShiftUnit Z)), hunit_inv',
          kId_comp, ← hshInv_comp, hγR, hshInv_id]
    · rw [kComp_assoc, ← kComp_assoc (kShiftInvMap γInv), ← hshInv_comp,
          hγL, hshInv_id, kId_comp, hunit_inv]
  refine kDistTri_iso (kComp (kMk (chShiftUnitInv X)) (kShiftInvMap αInv))
    (kComp (kMk (chShiftUnitInv Y)) (kShiftInvMap βInv))
    (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv))
    hα' hβ' hγ' ?_ ?_ ?_ (kDistTri_shiftInv_std φ)
  · have h1 := congrArg kShiftInvMap hc1
    rw [hshInv_comp, hshInv_comp] at h1
    have h2 : kComp (kShiftInvMap (kShiftMap f)) (kShiftInvMap αInv) =
        kComp (kShiftInvMap βInv) (kShiftInvMap (kMk φ)) := by
      have := congrArg (fun k => kComp (kShiftInvMap βInv) (kComp k (kShiftInvMap αInv))) h1
      rw [kComp_assoc (kShiftInvMap β), ← kComp_assoc (kShiftInvMap βInv), ← hshInv_comp, hβL,
          hshInv_id, kId_comp, kComp_assoc (kShiftInvMap (kMk φ)), ← hshInv_comp α αInv, hαR, hshInv_id,
          kComp_id] at this
      exact this
    calc kComp (kComp (kMk (chShiftUnitInv Y)) (kShiftInvMap βInv)) (kShiftInvMap (kMk φ))
        = kComp (kMk (chShiftUnitInv Y)) (kComp (kShiftInvMap βInv) (kShiftInvMap (kMk φ))) :=
            kComp_assoc _ _ _
      _ = kComp (kMk (chShiftUnitInv Y)) (kComp (kShiftInvMap (kShiftMap f)) (kShiftInvMap αInv)) := by rw [h2]
      _ = kComp (kComp (kMk (chShiftUnitInv Y)) (kShiftInvMap (kShiftMap f))) (kShiftInvMap αInv) :=
            (kComp_assoc _ _ _).symm
      _ = kComp (kComp f (kMk (chShiftUnitInv X))) (kShiftInvMap αInv) := by rw [hunitInv_nat f]
      _ = kComp f (kComp (kMk (chShiftUnitInv X)) (kShiftInvMap αInv)) := kComp_assoc _ _ _
  · have h1 := congrArg kShiftInvMap hc2
    rw [hshInv_comp, hshInv_comp] at h1
    have h2 : kComp (kShiftInvMap (kShiftMap g)) (kShiftInvMap βInv) =
        kComp (kShiftInvMap γInv) (kShiftInvMap (kMk (coneIn φ))) := by
      have := congrArg (fun k => kComp (kShiftInvMap γInv) (kComp k (kShiftInvMap βInv))) h1
      rw [kComp_assoc (kShiftInvMap γ), ← kComp_assoc (kShiftInvMap γInv), ← hshInv_comp, hγL,
          hshInv_id, kId_comp, kComp_assoc (kShiftInvMap (kMk (coneIn φ))), ← hshInv_comp β βInv, hβR,
          hshInv_id, kComp_id] at this
      exact this
    calc kComp (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv)) (kShiftInvMap (kMk (coneIn φ)))
        = kComp (kMk (chShiftUnitInv Z)) (kComp (kShiftInvMap γInv) (kShiftInvMap (kMk (coneIn φ)))) :=
            kComp_assoc _ _ _
      _ = kComp (kMk (chShiftUnitInv Z)) (kComp (kShiftInvMap (kShiftMap g)) (kShiftInvMap βInv)) := by rw [h2]
      _ = kComp (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap (kShiftMap g))) (kShiftInvMap βInv) :=
            (kComp_assoc _ _ _).symm
      _ = kComp (kComp g (kMk (chShiftUnitInv Y))) (kShiftInvMap βInv) := by rw [hunitInv_nat g]
      _ = kComp g (kComp (kMk (chShiftUnitInv Y)) (kShiftInvMap βInv)) := kComp_assoc _ _ _
  · have hsh_unitInv : kShiftMap (kMk (chShiftUnitInv X)) = kMk (chShiftCounit (chShift X)) := by
      have h1 := congrArg (fun k => kComp k (kShiftMap (kMk (chShiftUnitInv X)))) (hsh_tri X)
      rw [kComp_assoc, ← hsh_comp, hunit_inv', kId_comp] at h1
      change kComp (kMk (chShiftCounit (chShift X))) (kId (chShift (chShiftInv (chShift X)))) =
        kShiftMap (kMk (chShiftUnitInv X)) at h1
      rw [kComp_id] at h1
      exact h1.symm
    have h1 := congrArg kShiftInvMap hc3
    rw [hshInv_comp, hshInv_comp, hshInv_neg] at h1
    have h2 : kComp (kMk (chShiftUnitInv X')) (kShiftInvMap (kMk (coneOut φ))) =
        kComp α (kComp (kNeg h) (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv))) := by
      have h4 := congrArg (fun k => kComp (kMk (chShiftUnitInv X')) (kComp k (kShiftInvMap γInv))) h1
      rw [kComp_assoc (kShiftInvMap (kMk (coneOut φ))), ← hshInv_comp, hγR,
          hshInv_id, kComp_id, kComp_assoc (kShiftInvMap (kShiftMap α)),
          ← kComp_assoc (kMk (chShiftUnitInv X')), hunitInv_nat α,
          kComp_assoc α, ← kComp_assoc (kMk (chShiftUnitInv (chShift X))),
          kComp_neg, hunitInv_nat h, ← kNeg_comp, kComp_assoc (kNeg h)] at h4
      exact h4.symm
    calc kComp (kShiftMap (kComp (kMk (chShiftUnitInv X)) (kShiftInvMap αInv)))
          (kNeg (kComp (kMk (chShiftCounitInv X'))
            (kComp (kMk (chShiftUnitInv X')) (kShiftInvMap (kMk (coneOut φ))))))
        = kNeg (kComp (kComp (kMk (chShiftCounit (chShift X))) (kShiftMap (kShiftInvMap αInv)))
            (kComp (kMk (chShiftCounitInv X'))
              (kComp (kMk (chShiftUnitInv X')) (kShiftInvMap (kMk (coneOut φ)))))) := by
            rw [kComp_neg, hsh_comp, hsh_unitInv]
      _ = kNeg (kComp (kComp αInv (kMk (chShiftCounit X')))
            (kComp (kMk (chShiftCounitInv X'))
              (kComp (kMk (chShiftUnitInv X')) (kShiftInvMap (kMk (coneOut φ)))))) := by
            rw [← hcounit_nat αInv]
      _ = kNeg (kComp αInv (kComp (kMk (chShiftUnitInv X')) (kShiftInvMap (kMk (coneOut φ))))) := by
            rw [kComp_assoc αInv, ← kComp_assoc (kMk (chShiftCounit X')),
                hcounit_inv X', kId_comp]
      _ = kNeg (kComp αInv (kComp α (kComp (kNeg h) (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv))))) := by
            rw [h2]
      _ = kComp h (kComp (kMk (chShiftUnitInv Z)) (kShiftInvMap γInv)) := by
            rw [← kComp_assoc αInv, hαL, kId_comp,
                kNeg_comp, kNeg_neg]

private theorem kDistTri_mor {X Y Z X' Y' Z' : ChCx}
    {f : KHom X Y} {g : KHom Y Z} {h : KHom Z (chShift X)}
    {f' : KHom X' Y'} {g' : KHom Y' Z'} {h' : KHom Z' (chShift X')}
    (u : KHom X X') (v : KHom Y Y')
    (hd : KDistTri f g h) (hd' : KDistTri f' g' h')
    (hsq : kComp v f = kComp f' u) :
    ∃ w : KHom Z Z', kComp w g = kComp g' v ∧ kComp (kShiftMap u) h = kComp h' w := by
  obtain ⟨A, B, φ, α, β, γ, hα, hβ, hγ, hc1, hc2, hc3⟩ := hd
  obtain ⟨A', B', φ', α', β', γ', hα', hβ', hγ', hc1', hc2', hc3'⟩ := hd'
  obtain ⟨αInv, hαL, hαR⟩ := (kIsIso_iff α).mp hα
  obtain ⟨βInv, hβL, hβR⟩ := (kIsIso_iff β).mp hβ
  obtain ⟨γInv, hγL, hγR⟩ := (kIsIso_iff γ).mp hγ
  obtain ⟨α'Inv, hα'L, hα'R⟩ := (kIsIso_iff α').mp hα'
  obtain ⟨β'Inv, hβ'L, hβ'R⟩ := (kIsIso_iff β').mp hβ'
  obtain ⟨γ'Inv, hγ'L, hγ'R⟩ := (kIsIso_iff γ').mp hγ'
  let u0 : KHom A A' := kComp α' (kComp u αInv)
  let v0 : KHom B B' := kComp β' (kComp v βInv)
  have hsq0 : kComp v0 (kMk φ) = kComp (kMk φ') u0 := by
    have hβf : kComp β (kComp f αInv) = kMk φ := by
      rw [← kComp_assoc, hc1, kComp_assoc, hαR, kComp_id]
    calc kComp v0 (kMk φ)
        = kComp β' (kComp v (kComp βInv (kComp β (kComp f αInv)))) := by
            dsimp only [v0]; rw [← hβf, kComp_assoc, kComp_assoc]
      _ = kComp β' (kComp (kComp v f) αInv) := by
            rw [← kComp_assoc βInv, hβL, kId_comp, ← kComp_assoc v]
      _ = kComp (kComp β' f') (kComp u αInv) := by
            rw [hsq, kComp_assoc f', ← kComp_assoc β']
      _ = kComp (kMk φ') u0 := by
            rw [hc1', kComp_assoc]
  cases hu0_eq : u0 with | up qu => cases hv0_eq : v0 with | up qv =>
  rw [hu0_eq, hv0_eq] at hsq0
  refine Quot.inductionOn qu (fun u' => Quot.inductionOn qv (fun v' hsq0' hu0' hv0' => ?_)) hsq0 hu0_eq hv0_eq
  obtain ⟨s, hs⟩ := kMk_eq_iff.mp hsq0'
  let w' : ChMap (chCone φ) (chCone φ') :=
    ⟨fun n => ⟨fun p => ((u'.f (n + 1)).fn p.1, (B'.obj n).add ((v'.f n).fn p.2) ((s n).fn p.1)),
      fun p q => Prod.ext (by dsimp only [chCone, abProd]; exact (u'.f (n + 1)).map_add _ _) (by
        dsimp only [chCone, abProd]
        rw [(v'.f n).map_add, (s n).map_add]
        let G := B'.obj n
        calc G.add (G.add ((v'.f n).fn p.2) ((v'.f n).fn q.2)) (G.add ((s n).fn p.1) ((s n).fn q.1))
            = G.add ((v'.f n).fn p.2) (G.add ((v'.f n).fn q.2) (G.add ((s n).fn p.1) ((s n).fn q.1))) := G.add_assoc _ _ _
          _ = G.add ((v'.f n).fn p.2) (G.add ((s n).fn p.1) (G.add ((v'.f n).fn q.2) ((s n).fn q.1))) := by
              rw [← G.add_assoc ((v'.f n).fn q.2), G.add_comm ((v'.f n).fn q.2), G.add_assoc]
          _ = G.add (G.add ((v'.f n).fn p.2) ((s n).fn p.1)) (G.add ((v'.f n).fn q.2) ((s n).fn q.1)) := (G.add_assoc _ _ _).symm)⟩,
     fun n p => Prod.ext
       (by
         change (A'.obj (n + 1 + 1)).neg ((A'.d (n + 1)).fn ((u'.f (n + 1)).fn p.1)) =
           (u'.f (n + 1 + 1)).fn ((A.obj (n + 1 + 1)).neg ((A.d (n + 1)).fn p.1))
         rw [abHom_map_neg, u'.comm (n + 1)])
       (by
         change (B'.obj (n + 1)).add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))
             ((B'.d n).fn ((B'.obj n).add ((v'.f n).fn p.2) ((s n).fn p.1))) =
           (B'.obj (n + 1)).add ((v'.f (n + 1)).fn ((B.obj (n + 1)).add ((φ.f (n + 1)).fn p.1) ((B.d n).fn p.2)))
             ((s (n + 1)).fn ((A.obj (n + 1 + 1)).neg ((A.d (n + 1)).fn p.1)))
         rw [(B'.d n).map_add, v'.comm n, (v'.f (n + 1)).map_add, abHom_map_neg]
         have hs1 := hs n p.1
         let G := B'.obj (n + 1)
         have hsub : G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1)) ((B'.d n).fn ((s n).fn p.1)) =
             G.add ((v'.f (n + 1)).fn ((φ.f (n + 1)).fn p.1))
               (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1))) := by
           have h1 := congrArg (fun z => G.add z (G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))
             (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1))))) hs1
           have hL : G.add (G.add ((v'.f (n + 1)).fn ((φ.f (n + 1)).fn p.1))
               (G.neg ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))))
               (G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))
                 (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1)))) =
               G.add ((v'.f (n + 1)).fn ((φ.f (n + 1)).fn p.1))
                 (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1))) := by
             rw [G.add_assoc, ← G.add_assoc (G.neg _), G.add_comm (G.neg _), G.add_neg, ab_zero_add]
           have hR : G.add (G.add ((B'.d n).fn ((s n).fn p.1)) ((s (n + 1)).fn ((A.d (n + 1)).fn p.1)))
               (G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))
                 (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1)))) =
               G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1)) ((B'.d n).fn ((s n).fn p.1)) := by
             rw [G.add_comm ((φ'.f (n + 1)).fn _), G.add_assoc, ← G.add_assoc ((s (n + 1)).fn _),
                 G.add_neg, ab_zero_add, G.add_comm]
           dsimp only [chComp, abComp] at h1
           rw [hL, hR] at h1
           exact h1.symm
         calc G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1))
                (G.add ((v'.f (n + 1)).fn ((B.d n).fn p.2)) ((B'.d n).fn ((s n).fn p.1)))
             = G.add ((v'.f (n + 1)).fn ((B.d n).fn p.2))
                (G.add ((φ'.f (n + 1)).fn ((u'.f (n + 1)).fn p.1)) ((B'.d n).fn ((s n).fn p.1))) := by
               rw [← G.add_assoc, G.add_comm ((φ'.f (n + 1)).fn _), G.add_assoc]
           _ = G.add ((v'.f (n + 1)).fn ((B.d n).fn p.2))
                (G.add ((v'.f (n + 1)).fn ((φ.f (n + 1)).fn p.1))
                  (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1)))) := by rw [hsub]
           _ = G.add (G.add ((v'.f (n + 1)).fn ((φ.f (n + 1)).fn p.1))
                  ((v'.f (n + 1)).fn ((B.d n).fn p.2)))
                (G.neg ((s (n + 1)).fn ((A.d (n + 1)).fn p.1))) := by
               rw [← G.add_assoc, G.add_comm ((v'.f (n + 1)).fn ((B.d n).fn p.2))] )⟩
  have hw1 : kComp (kMk w') (kMk (coneIn φ)) = kComp (kMk (coneIn φ')) (kMk v') := by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n y
    exact Prod.ext (abHom_map_zero _) (by
      change (B'.obj n).add ((v'.f n).fn y) ((s n).fn (A.obj (n + 1)).zero) = (v'.f n).fn y
      rw [abHom_map_zero, (B'.obj n).add_zero])
  have hw2 : kComp (kMk (coneOut φ')) (kMk w') = kComp (kShiftMap (kMk u')) (kMk (coneOut φ)) := rfl
  refine ⟨kComp γ'Inv (kComp (kMk w') γ), ?_, ?_⟩
  · have hv0_eq2 : kMk v' = kComp β' (kComp v βInv) := hv0'.symm
    have hv0' : kComp (kMk v') β = kComp β' v := by
      rw [hv0_eq2, kComp_assoc, kComp_assoc, hβL, kComp_id]
    calc kComp (kComp γ'Inv (kComp (kMk w') γ)) g
        = kComp γ'Inv (kComp (kMk w') (kComp γ g)) := by rw [kComp_assoc, kComp_assoc]
      _ = kComp γ'Inv (kComp (kComp (kMk w') (kMk (coneIn φ))) β) := by rw [hc2, ← kComp_assoc (kMk w')]
      _ = kComp γ'Inv (kComp (kMk (coneIn φ')) (kComp (kMk v') β)) := by rw [hw1, kComp_assoc]
      _ = kComp γ'Inv (kComp (kMk (coneIn φ')) (kComp β' v)) := by rw [hv0']
      _ = kComp γ'Inv (kComp (kComp γ' g') v) := by rw [← kComp_assoc (kMk (coneIn φ')), ← hc2']
      _ = kComp g' v := by rw [← kComp_assoc, ← kComp_assoc, hγ'L, kId_comp]
  · have hsh_comp : ∀ {P Q R : ChCx} (q : KHom Q R) (p : KHom P Q),
        kShiftMap (kComp q p) = kComp (kShiftMap q) (kShiftMap p) := by
      intro P Q R q p
      cases q with | up q1 => cases p with | up p1 =>
      refine Quot.inductionOn q1 (fun q' => Quot.inductionOn p1 (fun p' => rfl))
    have hu0_eq2 : kMk u' = kComp α' (kComp u αInv) := hu0'.symm
    have hu0' : kComp (kShiftMap (kMk u')) (kShiftMap α) = kComp (kShiftMap α') (kShiftMap u) := by
      rw [hu0_eq2, hsh_comp, hsh_comp, kComp_assoc, kComp_assoc, ← hsh_comp, hαL]
      change kComp (kShiftMap α') (kComp (kShiftMap u) (kId (chShift X))) = _
      rw [kComp_id]
    have hsh_α'L : kComp (kShiftMap α'Inv) (kShiftMap α') = kId (chShift X') := by
      rw [← hsh_comp, hα'L]; rfl
    have hc3'_inv : kComp h' γ'Inv = kComp (kShiftMap α'Inv) (kMk (coneOut φ')) := by
      have h1 := congrArg (fun k => kComp (kShiftMap α'Inv) (kComp k γ'Inv)) hc3'
      rw [kComp_assoc (kShiftMap α'), ← kComp_assoc (kShiftMap α'Inv), hsh_α'L, kId_comp,
          kComp_assoc (kMk (coneOut φ')), hγ'R, kComp_id] at h1
      exact h1
    calc kComp (kShiftMap u) h
        = kComp (kShiftMap α'Inv) (kComp (kShiftMap α') (kComp (kShiftMap u) h)) := by
            rw [← kComp_assoc, hsh_α'L, kId_comp]
      _ = kComp (kShiftMap α'Inv) (kComp (kComp (kShiftMap (kMk u')) (kShiftMap α)) h) := by
            rw [← kComp_assoc (kShiftMap α'), ← hu0']
      _ = kComp (kShiftMap α'Inv) (kComp (kShiftMap (kMk u')) (kComp (kMk (coneOut φ)) γ)) := by
            rw [kComp_assoc (kShiftMap (kMk u')), hc3]
      _ = kComp (kShiftMap α'Inv) (kComp (kComp (kMk (coneOut φ')) (kMk w')) γ) := by
            rw [← kComp_assoc (kShiftMap (kMk u')), ← hw2]
      _ = kComp (kComp (kShiftMap α'Inv) (kMk (coneOut φ'))) (kComp (kMk w') γ) := by
            rw [kComp_assoc (kMk (coneOut φ')), ← kComp_assoc (kShiftMap α'Inv)]
      _ = kComp h' (kComp γ'Inv (kComp (kMk w') γ)) := by
            rw [← hc3'_inv, kComp_assoc]

private def KAb : TriCat.{1} where
  toAddCat := KAbAddCat
  shift := chShift
  shiftInv := chShiftInv
  shiftMap := fun u => kShiftMap u
  shiftInvMap := fun u => kShiftInvMap u
  shiftMap_id := fun _ => rfl
  shiftMap_comp := fun g f => by
    cases g with | up qg => cases f with | up qf =>
    refine Quot.inductionOn qg (fun g' => Quot.inductionOn qf (fun f' => rfl))
  shiftMap_add := fun f g => by
    cases f with | up qf => cases g with | up qg =>
    refine Quot.inductionOn qf (fun f' => Quot.inductionOn qg (fun g' => rfl))
  shiftInvMap_id := fun _ => rfl
  shiftInvMap_comp := fun g f => by
    cases g with | up qg => cases f with | up qf =>
    refine Quot.inductionOn qg (fun g' => Quot.inductionOn qf (fun f' => rfl))
  shiftInvMap_add := fun f g => by
    cases f with | up qf => cases g with | up qg =>
    refine Quot.inductionOn qf (fun f' => Quot.inductionOn qg (fun g' => rfl))
  shiftUnit := fun X => kMk (chShiftUnit X)
  shiftUnitInv := fun X => kMk (chShiftUnitInv X)
  shiftUnit_inv := fun X => by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  shiftUnit_inv' := fun X => by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  shiftUnit_nat := fun {X Y} u => by
    cases u with | up q =>
    refine Quot.inductionOn q (fun u' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x
    have h1 : n = (n - 1) + 1 := by omega
    have hnat : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (u'.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg Y.obj hm)).fn ((u'.f m).fn y) := by
      intro m k hm y; subst hm; rfl
    exact hnat n ((n - 1) + 1) h1 x
  shiftCounit := fun X => kMk (chShiftCounit X)
  shiftCounitInv := fun X => kMk (chShiftCounitInv X)
  shiftCounit_inv := fun X => by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  shiftCounit_inv' := fun X => by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  shiftCounit_nat := fun {X Y} u => by
    cases u with | up q =>
    refine Quot.inductionOn q (fun u' => ?_)
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x
    have h1 : (n + 1) - 1 = n := by omega
    have hnat : ∀ (m k : Int) (hm : m = k) (y : (X.obj m).A),
        (u'.f k).fn ((abCast (congrArg X.obj hm)).fn y) =
          (abCast (congrArg Y.obj hm)).fn ((u'.f m).fn y) := by
      intro m k hm y; subst hm; rfl
    exact hnat ((n + 1) - 1) n h1 x
  shift_triangle := fun X => by
    apply congrArg ULift.up; apply congrArg (Quot.mk _)
    exact chMap_ext (fun n x => abCast_fn_self _ _ x)
  DistTri := fun u v w => KDistTri u v w
  tri_id := kDistTri_id
  tri_cone := fun {X Y} f => by
    cases f with | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    exact ⟨chCone f', kMk (coneIn f'), kMk (coneOut f'), kDistTri_std f'⟩
  tri_rot_fwd := fun hd => kDistTri_rot_fwd hd
  tri_rot_bwd := fun hd => kDistTri_rot_bwd hd
  tri_iso := fun u v w hu hv hw h1 h2 h3 hd => kDistTri_iso u v w hu hv hw h1 h2 h3 hd
  tri_mor := fun u v hd hd' hsq => kDistTri_mor u v hd hd' hsq

/-! ### Section 6B: Countable Coproducts in K(Ab), Compact Objects, and Nonzero Phantom Map -/

private def chCoprod (X : Nat → ChCx) : ChCx where
  obj := fun n => abCoprod (fun k => (X k).obj n)
  d := fun n => abCoprodDesc (fun k => (X k).obj n) (abCoprod (fun k => (X k).obj (n + 1)))
    (fun k => abComp (abCoprodInj (fun j => (X j).obj (n + 1)) k) ((X k).d n))
  d_sq := fun n x => by
    let d0 := abCoprodDesc (fun k => (X k).obj n) (abCoprod (fun k => (X k).obj (n + 1)))
      (fun k => abComp (abCoprodInj (fun j => (X j).obj (n + 1)) k) ((X k).d n))
    let d1 := abCoprodDesc (fun k => (X k).obj (n + 1)) (abCoprod (fun k => (X k).obj (n + 1 + 1)))
      (fun k => abComp (abCoprodInj (fun j => (X j).obj (n + 1 + 1)) k) ((X k).d (n + 1)))
    have h1 := abCoprodDesc_uniq (fun k => (X k).obj n)
      (abCoprod (fun k => (X k).obj (n + 1 + 1)))
      (fun k => abZeroHom ((X k).obj n) (abCoprod (fun j => (X j).obj (n + 1 + 1))))
      (abComp d1 d0)
      (fun k => by
        apply abHom_ext; intro a
        have hd0 : d0.fn ((abCoprodInj (fun j => (X j).obj n) k).fn a) =
            (abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a) :=
          congrArg (fun f : AbHom _ _ => f.fn a)
            (abCoprodDesc_inj (fun j => (X j).obj n) (abCoprod (fun j => (X j).obj (n + 1)))
              (fun j => abComp (abCoprodInj (fun i => (X i).obj (n + 1)) j) ((X j).d n)) k)
        have hd1 : d1.fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a)) =
            (abCoprodInj (fun j => (X j).obj (n + 1 + 1)) k).fn (((X k).d (n + 1)).fn (((X k).d n).fn a)) :=
          congrArg (fun f : AbHom _ _ => f.fn (((X k).d n).fn a))
            (abCoprodDesc_inj (fun j => (X j).obj (n + 1)) (abCoprod (fun j => (X j).obj (n + 1 + 1)))
              (fun j => abComp (abCoprodInj (fun i => (X i).obj (n + 1 + 1)) j) ((X j).d (n + 1))) k)
        calc d1.fn (d0.fn ((abCoprodInj (fun j => (X j).obj n) k).fn a))
            = d1.fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a)) :=
                congrArg d1.fn hd0
          _ = (abCoprodInj (fun j => (X j).obj (n + 1 + 1)) k).fn (((X k).d (n + 1)).fn (((X k).d n).fn a)) := hd1
          _ = (abCoprod (fun j => (X j).obj (n + 1 + 1))).zero := by
                rw [(X k).d_sq n a, abHom_map_zero])
    have h2 := abCoprodDesc_uniq (fun k => (X k).obj n)
      (abCoprod (fun k => (X k).obj (n + 1 + 1)))
      (fun k => abZeroHom ((X k).obj n) (abCoprod (fun j => (X j).obj (n + 1 + 1))))
      (abZeroHom (abCoprod (fun k => (X k).obj n)) (abCoprod (fun k => (X k).obj (n + 1 + 1))))
      (fun _ => rfl)
    exact congrArg (fun f : AbHom _ _ => f.fn x) (h1.trans h2.symm)

private theorem chCoprod_d_inj (X : Nat → ChCx) (n : Int) (k : Nat) (a : ((X k).obj n).A) :
    ((chCoprod X).d n).fn ((abCoprodInj (fun j => (X j).obj n) k).fn a) =
      (abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a) :=
  congrArg (fun f : AbHom _ _ => f.fn a)
    (abCoprodDesc_inj (fun j => (X j).obj n) (abCoprod (fun j => (X j).obj (n + 1)))
      (fun j => abComp (abCoprodInj (fun i => (X i).obj (n + 1)) j) ((X j).d n)) k)

private def chCoprodInj (X : Nat → ChCx) (k : Nat) : ChMap (X k) (chCoprod X) where
  f := fun n => abCoprodInj (fun j => (X j).obj n) k
  comm := fun n x => chCoprod_d_inj X n k x

private def chCoprodDesc (X : Nat → ChCx) (Y : ChCx) (g : ∀ k, ChMap (X k) Y) :
    ChMap (chCoprod X) Y where
  f := fun n => abCoprodDesc (fun k => (X k).obj n) (Y.obj n) (fun k => (g k).f n)
  comm := fun n x => by
    let f0 := abCoprodDesc (fun k => (X k).obj n) (Y.obj n) (fun k => (g k).f n)
    let f1 := abCoprodDesc (fun k => (X k).obj (n + 1)) (Y.obj (n + 1)) (fun k => (g k).f (n + 1))
    have h1 := abCoprodDesc_uniq (fun k => (X k).obj n) (Y.obj (n + 1))
      (fun k => abComp (Y.d n) ((g k).f n))
      (abComp (Y.d n) f0)
      (fun k => by
        apply abHom_ext; intro a
        have hf0 : f0.fn ((abCoprodInj (fun j => (X j).obj n) k).fn a) = ((g k).f n).fn a :=
          congrArg (fun h : AbHom _ _ => h.fn a)
            (abCoprodDesc_inj (fun j => (X j).obj n) (Y.obj n) (fun j => (g j).f n) k)
        exact congrArg (Y.d n).fn hf0)
    have h2 := abCoprodDesc_uniq (fun k => (X k).obj n) (Y.obj (n + 1))
      (fun k => abComp (Y.d n) ((g k).f n))
      (abComp f1 ((chCoprod X).d n))
      (fun k => by
        apply abHom_ext; intro a
        have hf1 : f1.fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a)) =
            ((g k).f (n + 1)).fn (((X k).d n).fn a) :=
          congrArg (fun h : AbHom _ _ => h.fn (((X k).d n).fn a))
            (abCoprodDesc_inj (fun j => (X j).obj (n + 1)) (Y.obj (n + 1)) (fun j => (g j).f (n + 1)) k)
        calc f1.fn (((chCoprod X).d n).fn ((abCoprodInj (fun j => (X j).obj n) k).fn a))
            = f1.fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn (((X k).d n).fn a)) :=
                congrArg f1.fn (chCoprod_d_inj X n k a)
          _ = ((g k).f (n + 1)).fn (((X k).d n).fn a) := hf1
          _ = (Y.d n).fn (((g k).f n).fn a) := ((g k).comm n a).symm)
    exact congrArg (fun f : AbHom _ _ => f.fn x) (h1.trans h2.symm)

private theorem chCoprodDesc_inj (X : Nat → ChCx) (Y : ChCx) (g : ∀ k, ChMap (X k) Y) (k : Nat) :
    chComp (chCoprodDesc X Y g) (chCoprodInj X k) = g k := by
  apply chMap_ext; intro n x
  exact congrArg (fun f : AbHom _ _ => f.fn x)
    (abCoprodDesc_inj (fun j => (X j).obj n) (Y.obj n) (fun j => (g j).f n) k)

private theorem chHtpy_coprodDesc (X : Nat → ChCx) (Y : ChCx) (h₁ h₂ : ChMap (chCoprod X) Y)
    (hh : ∀ k, ChHtpy (X k) Y (chComp h₁ (chCoprodInj X k)) (chComp h₂ (chCoprodInj X k))) :
    ChHtpy (chCoprod X) Y h₁ h₂ := by
  let s_k : ∀ k n, AbHom ((X k).obj (n + 1)) (Y.obj n) := fun k => Classical.choose (hh k)
  have hs_k : ∀ k n (x : ((X k).obj (n + 1)).A),
      (Y.obj (n + 1)).add ((h₁.f (n + 1)).fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn x))
        ((Y.obj (n + 1)).neg ((h₂.f (n + 1)).fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn x))) =
      (Y.obj (n + 1)).add ((Y.d n).fn ((s_k k n).fn x)) ((s_k k (n + 1)).fn (((X k).d (n + 1)).fn x)) :=
    fun k => Classical.choose_spec (hh k)
  let s : ∀ n, AbHom ((chCoprod X).obj (n + 1)) (Y.obj n) :=
    fun n => abCoprodDesc (fun k => (X k).obj (n + 1)) (Y.obj n) (fun k => s_k k n)
  refine ⟨s, fun n x => ?_⟩
  let lhs : AbHom ((chCoprod X).obj (n + 1)) (Y.obj (n + 1)) :=
    abAddHom (h₁.f (n + 1)) (abNegHom (h₂.f (n + 1)))
  let rhs : AbHom ((chCoprod X).obj (n + 1)) (Y.obj (n + 1)) :=
    abAddHom (abComp (Y.d n) (s n)) (abComp (s (n + 1)) ((chCoprod X).d (n + 1)))
  let tgt : ∀ k, AbHom ((X k).obj (n + 1)) (Y.obj (n + 1)) :=
    fun k => abAddHom (abComp (h₁.f (n + 1)) (abCoprodInj (fun j => (X j).obj (n + 1)) k))
      (abNegHom (abComp (h₂.f (n + 1)) (abCoprodInj (fun j => (X j).obj (n + 1)) k)))
  have hL := abCoprodDesc_uniq (fun k => (X k).obj (n + 1)) (Y.obj (n + 1)) tgt lhs (fun k => rfl)
  have hR := abCoprodDesc_uniq (fun k => (X k).obj (n + 1)) (Y.obj (n + 1)) tgt rhs (fun k => by
    apply abHom_ext; intro a
    have hsn : (s n).fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn a) = (s_k k n).fn a :=
      congrArg (fun f : AbHom _ _ => f.fn a)
        (abCoprodDesc_inj (fun j => (X j).obj (n + 1)) (Y.obj n) (fun j => s_k j n) k)
    have hsn1 : (s (n + 1)).fn ((abCoprodInj (fun j => (X j).obj (n + 1 + 1)) k).fn (((X k).d (n + 1)).fn a)) =
        (s_k k (n + 1)).fn (((X k).d (n + 1)).fn a) :=
      congrArg (fun f : AbHom _ _ => f.fn (((X k).d (n + 1)).fn a))
        (abCoprodDesc_inj (fun j => (X j).obj (n + 1 + 1)) (Y.obj (n + 1)) (fun j => s_k j (n + 1)) k)
    change (Y.obj (n + 1)).add
      ((Y.d n).fn ((s n).fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn a)))
      ((s (n + 1)).fn (((chCoprod X).d (n + 1)).fn ((abCoprodInj (fun j => (X j).obj (n + 1)) k).fn a))) = _
    rw [hsn, chCoprod_d_inj, hsn1]
    exact (hs_k k n a).symm)
  exact congrArg (fun f : AbHom _ _ => f.fn x) (hL.trans hR.symm)

private theorem kCoprod_desc_inj (X : Nat → ChCx) (Y : ChCx) (u : ∀ k, KHom (X k) Y)
    (hrep : ∀ k, ∃ f : ChMap (X k) Y, kMk f = u k) (k : Nat) :
    kComp (kMk (chCoprodDesc X Y (fun j => Classical.choose (hrep j)))) (kMk (chCoprodInj X k)) = u k := by
  change kMk (chComp (chCoprodDesc X Y (fun j => Classical.choose (hrep j))) (chCoprodInj X k)) = u k
  rw [chCoprodDesc_inj]
  exact Classical.choose_spec (hrep k)

private theorem kCoprod_desc_uniq (X : Nat → ChCx) (Y : ChCx) (u : ∀ k, KHom (X k) Y)
    (hrep : ∀ k, ∃ f : ChMap (X k) Y, kMk f = u k)
    (h : KHom (chCoprod X) Y) (hh : ∀ k, kComp h (kMk (chCoprodInj X k)) = u k) :
    h = kMk (chCoprodDesc X Y (fun j => Classical.choose (hrep j))) := by
  cases h with
  | up qh =>
    revert hh
    refine Quot.inductionOn qh (fun h' hh' => ?_)
    change kMk h' = kMk (chCoprodDesc X Y (fun j => Classical.choose (hrep j)))
    rw [kMk_eq_iff]
    apply chHtpy_coprodDesc
    intro k
    have hk1 : kMk (chComp h' (chCoprodInj X k)) = u k := hh' k
    have hk2 : kMk (chComp (chCoprodDesc X Y (fun j => Classical.choose (hrep j))) (chCoprodInj X k)) = u k := by
      rw [chCoprodDesc_inj]
      exact Classical.choose_spec (hrep k)
    exact kMk_eq_iff.mp (hk1.trans hk2.symm)

private noncomputable def KAb_coprod : HasCountableCoproducts KAb.toAddCat where
  coprod := chCoprod
  inj := fun X k => kMk (chCoprodInj X k)
  desc := fun X Y u =>
    have hrep : ∀ k, ∃ f : ChMap (X k) Y, kMk f = u k := fun k => by
      cases h : u k with
      | up q => exact Quot.inductionOn q (fun f => ⟨f, rfl⟩)
    kMk (chCoprodDesc X Y (fun k => Classical.choose (hrep k)))
  desc_inj := fun X Y u k =>
    kCoprod_desc_inj X Y u (fun j => by
      cases h : u j with
      | up q => exact Quot.inductionOn q (fun f => ⟨f, rfl⟩)) k
  desc_uniq := fun X Y u h hh =>
    kCoprod_desc_uniq X Y u (fun j => by
      cases h' : u j with
      | up q => exact Quot.inductionOn q (fun f => ⟨f, rfl⟩)) h hh

/-! #### Integer Scalar Multiplication and Compactness of Concentrated Complexes -/

private def abNsmul (G : AbGrp) (a : G.A) : Nat → G.A
  | 0 => G.zero
  | n + 1 => G.add (abNsmul G a n) a

private theorem abNsmul_add (G : AbGrp) (a : G.A) (m n : Nat) :
    abNsmul G a (m + n) = G.add (abNsmul G a m) (abNsmul G a n) := by
  induction n with
  | zero => exact (G.add_zero _).symm
  | succ n ih =>
    change G.add (abNsmul G a (m + n)) a = G.add (abNsmul G a m) (G.add (abNsmul G a n) a)
    rw [ih, G.add_assoc]

private theorem abNsmul_zero (G : AbGrp) (n : Nat) : abNsmul G G.zero n = G.zero := by
  induction n with
  | zero => rfl
  | succ n ih => change G.add (abNsmul G G.zero n) G.zero = G.zero; rw [ih, G.add_zero]

private theorem abHom_nsmul {G H : AbGrp} (f : AbHom G H) (a : G.A) (n : Nat) :
    f.fn (abNsmul G a n) = abNsmul H (f.fn a) n := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ n ih =>
    change f.fn (G.add (abNsmul G a n) a) = H.add (abNsmul H (f.fn a) n) (f.fn a)
    rw [f.map_add, ih]

private def abZsmul (G : AbGrp) (a : G.A) : Int → G.A
  | Int.ofNat n => abNsmul G a n
  | Int.negSucc n => G.neg (abNsmul G a (n + 1))

private theorem abZsmul_zero (G : AbGrp) (z : Int) : abZsmul G G.zero z = G.zero := by
  cases z with
  | ofNat n => exact abNsmul_zero G n
  | negSucc n => change G.neg (abNsmul G G.zero (n + 1)) = G.zero; rw [abNsmul_zero, ab_neg_zero]

private theorem abZsmul_sub_nat (G : AbGrp) (a : G.A) (m n : Nat) :
    abZsmul G a ((m : Int) - (n : Int)) = G.add (abNsmul G a m) (G.neg (abNsmul G a n)) := by
  by_cases h : n ≤ m
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    have heq : (m : Int) - (n : Int) = Int.ofNat k := by
      change (m : Int) - (n : Int) = (k : Int)
      omega
    rw [heq, hk]
    change abNsmul G a k = G.add (abNsmul G a (n + k)) (G.neg (abNsmul G a n))
    rw [abNsmul_add, G.add_comm (abNsmul G a n), G.add_assoc, G.add_neg, G.add_zero]
  · have hlt : m < n := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have heq : (m : Int) - (n : Int) = Int.negSucc k := by
      have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      omega
    rw [heq, hk]
    change G.neg (abNsmul G a (k + 1)) = G.add (abNsmul G a m) (G.neg (abNsmul G a (m + 1 + k)))
    have hmk : m + 1 + k = m + (k + 1) := by omega
    rw [hmk, abNsmul_add G a m (k + 1), ab_neg_add, ← G.add_assoc, G.add_neg, ab_zero_add]

private theorem abZsmul_add (G : AbGrp) (a : G.A) (x y : Int) :
    abZsmul G a (x + y) = G.add (abZsmul G a x) (abZsmul G a y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact abNsmul_add G a m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h]
      exact abZsmul_sub_nat G a m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h, G.add_comm]
      exact abZsmul_sub_nat G a n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        have h3 : Int.negSucc (m + n + 1) = -((m + n + 2 : Nat) : Int) := rfl
        omega
      rw [h]
      change G.neg (abNsmul G a (m + n + 1 + 1)) = G.add (G.neg (abNsmul G a (m + 1))) (G.neg (abNsmul G a (n + 1)))
      have hm : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hm, abNsmul_add, ab_neg_add]

private theorem abHom_zsmul {G H : AbGrp} (f : AbHom G H) (a : G.A) (z : Int) :
    f.fn (abZsmul G a z) = abZsmul H (f.fn a) z := by
  cases z with
  | ofNat n => exact abHom_nsmul f a n
  | negSucc n =>
    change f.fn (G.neg (abNsmul G a (n + 1))) = H.neg (abNsmul H (f.fn a) (n + 1))
    rw [abHom_map_neg, abHom_nsmul]

private theorem abZsmul_one (G : AbGrp) (a : G.A) : abZsmul G a 1 = a :=
  ab_zero_add G a

private theorem abZsmul_int (a z : Int) : abZsmul abInt a z = (z * a : Int) := by
  have hnat : ∀ n : Nat, abNsmul abInt a n = ((n : Int) * a : Int) := by
    intro n
    induction n with
    | zero => exact (Int.zero_mul a).symm
    | succ n ih =>
      have hstep : abNsmul abInt a (n + 1) = abInt.add (abNsmul abInt a n) a := rfl
      rw [hstep, ih]
      change (n : Int) * a + a = ((n + 1 : Nat) : Int) * a
      have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hstep : abZsmul abInt a (Int.negSucc n) = abInt.neg (abNsmul abInt a (n + 1)) := rfl
    rw [hstep, hnat (n + 1)]
    change -(((n + 1 : Nat) : Int) * a) = Int.negSucc n * a
    have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [h1, Int.neg_mul]

private def abIntHom (G : AbGrp) (a : G.A) : AbHom abInt G where
  fn := fun z => abZsmul G a z
  map_add := fun x y => abZsmul_add G a x y

private theorem abIntHom_eq {G : AbGrp} (f : AbHom abInt G) :
    f = abIntHom G (f.fn (1 : Int)) := by
  apply abHom_ext; intro z
  let z' : Int := z
  have hz : z' = abZsmul abInt (1 : Int) z' := by
    rw [abZsmul_int, Int.mul_one]
  calc f.fn z' = f.fn (abZsmul abInt (1 : Int) z') := congrArg f.fn hz
    _ = abZsmul G (f.fn (1 : Int)) z' := abHom_zsmul f (1 : Int) z'

private theorem abIntHom_ext {G : AbGrp} {f g : AbHom abInt G} (h : f.fn (1 : Int) = g.fn (1 : Int)) : f = g := by
  rw [abIntHom_eq f, abIntHom_eq g, h]

private theorem abZero_hom_eq {G : AbGrp} (f g : AbHom abZero G) : f = g := by
  apply abHom_ext; intro x
  cases x
  change f.fn abZero.zero = g.fn abZero.zero
  rw [abHom_map_zero, abHom_map_zero]

private def chIntShift (m : Int) : ChCx where
  obj := fun n => if n = m then abInt else abZero
  d := fun _ => abZeroHom _ _
  d_sq := fun _ _ => rfl

private theorem chIntShift_obj_eq (m : Int) : (chIntShift m).obj m = abInt := by
  dsimp only [chIntShift]; exact if_pos rfl

private theorem chIntShift_obj_ne (m n : Int) (h : n ≠ m) : (chIntShift m).obj n = abZero := by
  dsimp only [chIntShift]; exact if_neg h

private def chIntShiftMap {m : Int} {Y : ChCx} (a : (Y.obj m).A)
    (ha : (Y.d m).fn a = (Y.obj (m + 1)).zero) : ChMap (chIntShift m) Y where
  f := fun n =>
    if h : n = m then
      abComp (abCast (congrArg Y.obj h.symm))
        (abComp (abIntHom (Y.obj m) a) (abCast (by rw [h, chIntShift_obj_eq])))
    else
      abZeroHom _ _
  comm := fun n x => by
    by_cases h : n = m
    · subst h
      have hne : n + 1 ≠ n := by omega
      simp only [dite_true, dif_neg hne, abComp, abZeroHom, abIntHom]
      let z : Int := (abCast (chIntShift_obj_eq n)).fn x
      change (Y.d n).fn (abZsmul (Y.obj n) a z) = (Y.obj (n + 1)).zero
      rw [abHom_zsmul, ha, abZsmul_zero]
    · simp only [dif_neg h, abZeroHom]
      by_cases h2 : n + 1 = m
      · subst h2
        rw [abHom_map_zero]
        have hx0 : ((chIntShift (n + 1)).d n).fn x = ((chIntShift (n + 1)).obj (n + 1)).zero := rfl
        rw [hx0, abHom_map_zero]
      · simp only [dif_neg h2, abHom_map_zero]

private def chFinSumCoprod (X : Nat → ChCx) (C : ChCx) (g : ∀ k, ChMap C (X k)) :
    Nat → ChMap C (chCoprod X)
  | 0 => chZero C (chCoprod X)
  | N + 1 => chAdd (chFinSumCoprod X C g N) (chComp (chCoprodInj X N) (g N))

private theorem finSumCoprod_kMk (X : Nat → ChCx) (C : ChCx) (g : ∀ k, ChMap C (X k)) (N : Nat) :
    finSumCoprod KAb.toAddCat KAb_coprod X C (fun k => kMk (g k)) N =
      kMk (chFinSumCoprod X C g N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change KAb.add (finSumCoprod KAb.toAddCat KAb_coprod X C (fun k => kMk (g k)) N)
      (KAb.comp (KAb_coprod.inj X N) (kMk (g N))) = _
    rw [ih]; rfl

private theorem chFinSumCoprod_fn (X : Nat → ChCx) (C : ChCx) (g : ∀ k, ChMap C (X k))
    (N : Nat) (n : Int) (x : (C.obj n).A) :
    ((chFinSumCoprod X C g N).f n).fn x =
      finSumAb (abCoprod (fun k => (X k).obj n))
        (fun k => (abCoprodInj (fun j => (X j).obj n) k).fn (((g k).f n).fn x)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (abCoprod (fun k => (X k).obj n)).add (((chFinSumCoprod X C g N).f n).fn x)
      ((abCoprodInj (fun j => (X j).obj n) N).fn (((g N).f n).fn x)) = _
    rw [ih]; rfl

private theorem abCoprodProj_d (X : Nat → ChCx) (n : Int) (k : Nat) (x : FinSuppPre (fun j => (X j).obj n)) :
    (abCoprodProj (fun j => (X j).obj (n + 1)) k).fn (((chCoprod X).d n).fn (Quot.mk _ x)) =
      ((X k).d n).fn (x.val k) := by
  have h1 : abComp (abCoprodProj (fun j => (X j).obj (n + 1)) k) ((chCoprod X).d n) =
      abComp ((X k).d n) (abCoprodProj (fun j => (X j).obj n) k) := by
    have hL := abCoprodDesc_uniq (fun j => (X j).obj n) ((X k).obj (n + 1))
      (fun j => if h : j = k then abComp (abCast (congrArg (fun i => (X i).obj (n + 1)) h)) ((X j).d n)
        else abZeroHom ((X j).obj n) ((X k).obj (n + 1)))
      (abComp (abCoprodProj (fun j => (X j).obj (n + 1)) k) ((chCoprod X).d n))
      (fun j => by
        apply abHom_ext; intro a
        change (abCoprodProj (fun i => (X i).obj (n + 1)) k).fn
          (((chCoprod X).d n).fn ((abCoprodInj (fun i => (X i).obj n) j).fn a)) = _
        rw [chCoprod_d_inj]
        change (abComp (abCoprodProj (fun i => (X i).obj (n + 1)) k)
          (abCoprodInj (fun i => (X i).obj (n + 1)) j)).fn (((X j).d n).fn a) = _
        dsimp only [abCoprodProj]
        rw [abCoprodDesc_inj]
        by_cases hj : j = k
        · subst hj; simp only [dite_true]; rfl
        · simp [hj, abZeroHom])
    have hR := abCoprodDesc_uniq (fun j => (X j).obj n) ((X k).obj (n + 1))
      (fun j => if h : j = k then abComp (abCast (congrArg (fun i => (X i).obj (n + 1)) h)) ((X j).d n)
        else abZeroHom ((X j).obj n) ((X k).obj (n + 1)))
      (abComp ((X k).d n) (abCoprodProj (fun j => (X j).obj n) k))
      (fun j => by
        apply abHom_ext; intro a
        change ((X k).d n).fn ((abComp (abCoprodProj (fun i => (X i).obj n) k)
          (abCoprodInj (fun i => (X i).obj n) j)).fn a) = _
        dsimp only [abCoprodProj]
        rw [abCoprodDesc_inj]
        by_cases hj : j = k
        · subst hj; simp only [dite_true]; rfl
        · simp [hj, abZeroHom, abHom_map_zero])
    exact hL.trans hR.symm
  calc (abCoprodProj (fun j => (X j).obj (n + 1)) k).fn (((chCoprod X).d n).fn (Quot.mk _ x))
      = ((X k).d n).fn ((abCoprodProj (fun j => (X j).obj n) k).fn (Quot.mk _ x)) :=
          congrArg (fun f : AbHom (abCoprod (fun j => (X j).obj n)) ((X k).obj (n + 1)) =>
            f.fn (Quot.mk (FinSuppEq (fun j => (X j).obj n)) x)) h1
    _ = ((X k).d n).fn (x.val k) := by rw [abCoprodProj_mk]

private theorem isCompact_chIntShift_aux (m : Int) (X : Nat → ChCx) (f : KHom (chIntShift m) (chCoprod X)) :
    ∃ (N : Nat) (g : ∀ k, KHom (chIntShift m) (X k)),
      (∀ k, N ≤ k → g k = kZero) ∧
      f = finSumCoprod KAb.toAddCat KAb_coprod X (chIntShift m) g N := by
  cases hf : f with
  | up qf =>
    refine Quot.inductionOn qf (fun f' => ?_)
    let one_m : ((chIntShift m).obj m).A := (abCast (chIntShift_obj_eq m).symm).fn (1 : Int)
    let q : (abCoprod (fun k => (X k).obj m)).A := (f'.f m).fn one_m
    have hq_eq : (f'.f m).fn one_m = q := rfl
    refine Quot.inductionOn q (fun p hp => ?_) hq_eq
    have hd_zero : ∀ k, ((X k).d m).fn (p.val k) = ((X k).obj (m + 1)).zero := by
      intro k
      have hcomm := f'.comm m one_m
      have hd0 : ((chIntShift m).d m).fn one_m = ((chIntShift m).obj (m + 1)).zero := rfl
      rw [hp, hd0, abHom_map_zero] at hcomm
      calc ((X k).d m).fn (p.val k)
          = (abCoprodProj (fun j => (X j).obj (m + 1)) k).fn (((chCoprod X).d m).fn (Quot.mk _ p)) :=
              (abCoprodProj_d X m k p).symm
        _ = (abCoprodProj (fun j => (X j).obj (m + 1)) k).fn ((chCoprod X).obj (m + 1)).zero := by
              rw [hcomm]
        _ = ((X k).obj (m + 1)).zero := abHom_map_zero _
    let g : ∀ k, ChMap (chIntShift m) (X k) := fun k => chIntShiftMap (p.val k) (hd_zero k)
    refine ⟨p.bound, fun k => kMk (g k), ?_, ?_⟩
    · intro k hk
      apply congrArg ULift.up; apply congrArg (Quot.mk _)
      apply chMap_ext; intro n x
      by_cases hn : n = m
      · subst hn
        dsimp only [g, chIntShiftMap]
        rw [dif_pos rfl]
        let z : Int := (abCast (chIntShift_obj_eq n)).fn x
        change abZsmul ((X k).obj n) (p.val k) z = ((X k).obj n).zero
        rw [p.zero_above k hk, abZsmul_zero]
      · dsimp only [g, chIntShiftMap]
        rw [dif_neg hn]; rfl
    · symm
      rw [finSumCoprod_kMk]
      apply congrArg ULift.up; apply congrArg (Quot.mk _)
      apply chMap_ext; intro n x
      by_cases hn : n = m
      · subst hn
        have heq_ab : abComp ((chFinSumCoprod X (chIntShift n) g p.bound).f n)
            (abCast (chIntShift_obj_eq n).symm) =
            abComp (f'.f n) (abCast (chIntShift_obj_eq n).symm) := by
          apply abIntHom_ext
          change ((chFinSumCoprod X (chIntShift n) g p.bound).f n).fn one_m = (f'.f n).fn one_m
          rw [hp, chFinSumCoprod_fn]
          have hgk : ∀ k, ((g k).f n).fn one_m = p.val k := by
            intro k
            dsimp only [g, chIntShiftMap]
            rw [dif_pos rfl]
            let one : abInt.A := (1 : Int)
            have h1 : (abCast (chIntShift_obj_eq n)).fn ((abCast (chIntShift_obj_eq n).symm).fn one) = one :=
              abCast_fn_self _ _ one
            change abZsmul ((X k).obj n) (p.val k)
              ((abCast (chIntShift_obj_eq n)).fn ((abCast (chIntShift_obj_eq n).symm).fn one)) = p.val k
            rw [h1, abZsmul_one]
          rw [finSumAb_congr _ _ (fun k => (abCoprodInj (fun j => (X j).obj n) k).fn (p.val k))
            p.bound (fun k _ => by rw [hgk k])]
          have hrecon : ∀ M : Nat,
              (Quot.mk (FinSuppEq (fun j => (X j).obj n))
                ⟨M, fun k => if k < M then p.val k else ((X k).obj n).zero,
                 fun k hk => if_neg (Nat.not_lt.mpr hk)⟩ : (abCoprod (fun j => (X j).obj n)).A) =
              finSumAb (abCoprod (fun j => (X j).obj n))
                (fun k => (abCoprodInj (fun j => (X j).obj n) k).fn (p.val k)) M := by
            intro M
            induction M with
            | zero => exact Quot.sound (fun k => by simp)
            | succ M ih =>
              simp only [finSumAb, ← ih]
              apply Quot.sound; intro k; dsimp only
              by_cases hlt : k < M
              · have hlt' : k < M + 1 := Nat.lt_succ_of_lt hlt
                have hne : k ≠ M := by omega
                simp [hlt, hlt', hne, ((X k).obj n).add_zero]
              · by_cases heq : k = M
                · subst heq
                  have hlt' : k < k + 1 := Nat.lt_succ_self k
                  simp [hlt, hlt', ab_zero_add]
                · have hlt' : ¬ (k < M + 1) := by omega
                  simp [hlt, hlt', heq, ((X k).obj n).add_zero]
          rw [← hrecon p.bound]
          apply Quot.sound; intro k; dsimp only
          by_cases hlt : k < p.bound
          · simp [hlt]
          · simp [hlt, p.zero_above k (by omega)]
        have hx' : x = (abCast (chIntShift_obj_eq n).symm).fn ((abCast (chIntShift_obj_eq n)).fn x) :=
          (abCast_fn_self _ _ x).symm
        rw [hx']
        exact congrArg (fun h : AbHom _ _ => h.fn ((abCast (chIntShift_obj_eq n)).fn x)) heq_ab
      · have h0 : abComp ((chFinSumCoprod X (chIntShift m) g p.bound).f n)
            (abCast (chIntShift_obj_ne m n hn).symm) =
            abComp (f'.f n) (abCast (chIntShift_obj_ne m n hn).symm) :=
          abZero_hom_eq _ _
        have hx' : x = (abCast (chIntShift_obj_ne m n hn).symm).fn
            ((abCast (chIntShift_obj_ne m n hn)).fn x) :=
          (abCast_fn_self _ _ x).symm
        rw [hx']
        exact congrArg (fun h : AbHom _ _ => h.fn ((abCast (chIntShift_obj_ne m n hn)).fn x)) h0

private theorem isCompact_chIntShift (m : Int) :
    IsCompactObj KAb.toAddCat KAb_coprod (chIntShift m) :=
  fun X f => isCompact_chIntShift_aux m X f

private theorem isCompact_of_iso {A : AddCat.{1}} (hc : HasCountableCoproducts A)
    {C D : A.Obj} (f : A.Hom C D) (hf : IsIso A f) (hD : IsCompactObj A hc D) :
    IsCompactObj A hc C := by
  obtain ⟨fInv, hfL, _⟩ := hf
  intro X u
  obtain ⟨N, g, hg0, hg⟩ := hD X (A.comp u fInv)
  refine ⟨N, fun k => A.comp (g k) f, fun k hk => by dsimp only; rw [hg0 k hk, A.zero_comp], ?_⟩
  have h1 : ∀ M, finSumCoprod A hc X C (fun k => A.comp (g k) f) M =
      A.comp (finSumCoprod A hc X D g M) f := by
    intro M
    induction M with
    | zero => exact (A.zero_comp f).symm
    | succ M ih =>
      change A.add (finSumCoprod A hc X C (fun k => A.comp (g k) f) M)
          (A.comp (hc.inj X M) (A.comp (g M) f)) =
        A.comp (A.add (finSumCoprod A hc X D g M) (A.comp (hc.inj X M) (g M))) f
      rw [ih, A.add_comp, A.comp_assoc]
  rw [h1 N, ← hg, A.comp_assoc, hfL, A.comp_id]

private theorem chIntShift_shift_iso (m : Int) :
    ∃ e : KHom (chShift (chIntShift m)) (chIntShift (m - 1)), IsIso KAb.toAddCat e := by
  have heq : ∀ n : Int, (chShift (chIntShift m)).obj n = (chIntShift (m - 1)).obj n := by
    intro n
    dsimp only [chShift, chIntShift]
    by_cases h : n + 1 = m
    · have h' : n = m - 1 := by omega
      rw [if_pos h, if_pos h']
    · have h' : n ≠ m - 1 := by omega
      rw [if_neg h, if_neg h']
  let φ : ChMap (chShift (chIntShift m)) (chIntShift (m - 1)) :=
    ⟨fun n => abCast (heq n), fun n x => by
      change (abZeroHom _ _).fn _ = (abCast (heq (n + 1))).fn (((chShift (chIntShift m)).d n).fn x)
      have h0 : ((chShift (chIntShift m)).d n).fn x = ((chShift (chIntShift m)).obj (n + 1)).zero :=
        ab_neg_zero _
      rw [h0, abHom_map_zero]; rfl⟩
  let ψ : ChMap (chIntShift (m - 1)) (chShift (chIntShift m)) :=
    ⟨fun n => abCast (heq n).symm, fun n x => by
      change ((chShift (chIntShift m)).d n).fn _ = (abCast (heq (n + 1)).symm).fn ((abZeroHom _ _).fn x)
      have h0 : ((chShift (chIntShift m)).d n).fn ((abCast (heq n).symm).fn x) =
          ((chShift (chIntShift m)).obj (n + 1)).zero := ab_neg_zero _
      rw [h0]; exact (abHom_map_zero _).symm⟩
  refine ⟨kMk φ, (kIsIso_iff _).mpr ⟨kMk ψ, ?_, ?_⟩⟩
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x; exact abCast_fn_self _ _ x
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x; exact abCast_fn_self _ _ x

private theorem chIntShift_shiftInv_iso (m : Int) :
    ∃ e : KHom (chShiftInv (chIntShift m)) (chIntShift (m + 1)), IsIso KAb.toAddCat e := by
  have heq : ∀ n : Int, (chShiftInv (chIntShift m)).obj n = (chIntShift (m + 1)).obj n := by
    intro n
    dsimp only [chShiftInv, chIntShift]
    by_cases h : n - 1 = m
    · have h' : n = m + 1 := by omega
      rw [if_pos h, if_pos h']
    · have h' : n ≠ m + 1 := by omega
      rw [if_neg h, if_neg h']
  have hd_zero : ∀ (n : Int) (y : ((chShiftInv (chIntShift m)).obj n).A),
      ((chShiftInv (chIntShift m)).d n).fn y = ((chShiftInv (chIntShift m)).obj (n + 1)).zero := by
    intro n y
    change (abCast _).fn (((chIntShift m).obj ((n - 1) + 1)).neg ((chIntShift m).obj ((n - 1) + 1)).zero) =
      ((chIntShift m).obj ((n + 1) - 1)).zero
    rw [ab_neg_zero, abHom_map_zero]
  let φ : ChMap (chShiftInv (chIntShift m)) (chIntShift (m + 1)) :=
    ⟨fun n => abCast (heq n), fun n x => by
      change (abZeroHom _ _).fn _ = (abCast (heq (n + 1))).fn (((chShiftInv (chIntShift m)).d n).fn x)
      rw [hd_zero, abHom_map_zero]; rfl⟩
  let ψ : ChMap (chIntShift (m + 1)) (chShiftInv (chIntShift m)) :=
    ⟨fun n => abCast (heq n).symm, fun n x => by
      change ((chShiftInv (chIntShift m)).d n).fn ((abCast (heq n).symm).fn x) =
        (abCast (heq (n + 1)).symm).fn ((chIntShift (m + 1)).obj (n + 1)).zero
      rw [hd_zero, abHom_map_zero]⟩
  refine ⟨kMk φ, (kIsIso_iff _).mpr ⟨kMk ψ, ?_, ?_⟩⟩
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x; exact abCast_fn_self _ _ x
  · apply congrArg ULift.up; apply congrArg (Quot.mk _)
    apply chMap_ext; intro n x; exact abCast_fn_self _ _ x

/-! #### Explicit Nonzero Phantom Map via 2-Adic lim^1 in K(Ab) -/

private theorem chShift_int0_m1 : (chShift (chIntShift 0)).obj (-1) = abInt := by
  dsimp only [chShift, chIntShift]; exact if_pos (by omega)

private def chMul2 : ChMap (chIntShift 0) (chIntShift 0) where
  f := fun n =>
    if h : n = 0 then
      abComp (abCast (show (chIntShift 0).obj n = abInt by rw [h, chIntShift_obj_eq]).symm)
        (abComp (abIntHom abInt (2 : Int))
          (abCast (show (chIntShift 0).obj n = abInt by rw [h, chIntShift_obj_eq])))
    else abZeroHom _ _
  comm := fun n x => by
    have h0 : ((chIntShift 0).d n).fn x = ((chIntShift 0).obj (n + 1)).zero := rfl
    rw [h0, abHom_map_zero]; rfl

private def evalShiftInt (u : KHom (chShift (chIntShift 0)) (chIntShift (-1))) : Int :=
  Quot.lift
    (fun f : ChMap (chShift (chIntShift 0)) (chIntShift (-1)) =>
      ((abCast (chIntShift_obj_eq (-1))).fn ((f.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int))) : Int))
    (fun f g hfg => by
      obtain ⟨s, hs⟩ := hfg
      have h21 : ((-2 : Int) + 1) = -1 := rfl
      let x0 : ((chShift (chIntShift 0)).obj ((-2 : Int) + 1)).A :=
        (abCast chShift_int0_m1.symm).fn (1 : Int)
      have hEq := hs (-2) x0
      have hzero : ∀ {G : AbGrp} (a b : G.A), G.add a (G.neg b) = G.zero → a = b := by
        intro G a b hab
        calc a = G.add a (G.add (G.neg b) b) := by rw [G.add_comm (G.neg b), G.add_neg, G.add_zero]
          _ = G.add (G.add a (G.neg b)) b := (G.add_assoc _ _ _).symm
          _ = b := by rw [hab, ab_zero_add]
      have hd1 : ((chIntShift (-1)).d (-2)).fn ((s (-2)).fn x0) =
          ((chIntShift (-1)).obj ((-2 : Int) + 1)).zero := rfl
      have hd2 : ((chShift (chIntShift 0)).d ((-2 : Int) + 1)).fn x0 =
          ((chShift (chIntShift 0)).obj (((-2 : Int) + 1) + 1)).zero := by
        change ((chIntShift 0).obj (((-2 : Int) + 1) + 1 + 1)).neg
            ((chIntShift 0).obj (((-2 : Int) + 1) + 1 + 1)).zero = _
        exact ab_neg_zero _
      have hrhs : ((chIntShift (-1)).obj ((-2 : Int) + 1)).add
          (((chIntShift (-1)).d (-2)).fn ((s (-2)).fn x0))
          ((s ((-2 : Int) + 1)).fn (((chShift (chIntShift 0)).d ((-2 : Int) + 1)).fn x0)) =
          ((chIntShift (-1)).obj ((-2 : Int) + 1)).zero := by
        rw [hd1, hd2, abHom_map_zero, ((chIntShift (-1)).obj ((-2 : Int) + 1)).add_zero]
      have hfg1 : (f.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)) =
          (g.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)) :=
        hzero _ _ (hEq.trans hrhs)
      exact congrArg (abCast (chIntShift_obj_eq (-1))).fn hfg1)
    u.down

private def ofShiftIntMap (z : Int) : ChMap (chShift (chIntShift 0)) (chIntShift (-1)) where
  f := fun n =>
    if h : n = -1 then
      abComp (abCast (show (chIntShift (-1)).obj n = abInt by rw [h, chIntShift_obj_eq]).symm)
        (abComp (abIntHom abInt z)
          (abCast (show (chShift (chIntShift 0)).obj n = abInt by rw [h]; exact chShift_int0_m1)))
    else abZeroHom _ _
  comm := fun n x => by
    have h0 : ((chShift (chIntShift 0)).d n).fn x = ((chShift (chIntShift 0)).obj (n + 1)).zero :=
      ab_neg_zero _
    rw [h0, abHom_map_zero]; rfl

private def ofShiftInt (z : Int) : KHom (chShift (chIntShift 0)) (chIntShift (-1)) :=
  kMk (ofShiftIntMap z)

private theorem evalShiftInt_ofShiftInt (z : Int) : evalShiftInt (ofShiftInt z) = z := by
  let one : abInt.A := (1 : Int)
  change (abCast (chIntShift_obj_eq (-1))).fn
    (((ofShiftIntMap z).f (-1)).fn ((abCast chShift_int0_m1.symm).fn one)) = (z : abInt.A)
  dsimp only [ofShiftIntMap]
  rw [dif_pos rfl]
  have h1 : (abCast chShift_int0_m1).fn ((abCast chShift_int0_m1.symm).fn one) = one :=
    abCast_fn_self _ _ one
  change (abCast (chIntShift_obj_eq (-1))).fn ((abCast (chIntShift_obj_eq (-1)).symm).fn
    (abZsmul abInt z ((abCast chShift_int0_m1).fn ((abCast chShift_int0_m1.symm).fn one)))) = (z : abInt.A)
  rw [h1, abCast_fn_self]
  exact abZsmul_one abInt z

private theorem evalShiftInt_add (u v : KHom (chShift (chIntShift 0)) (chIntShift (-1))) :
    evalShiftInt (kAdd u v) = evalShiftInt u + evalShiftInt v := by
  cases u with | up qu => cases v with | up qv =>
  refine Quot.inductionOn qu (fun u' => Quot.inductionOn qv (fun v' => ?_))
  change (abCast (chIntShift_obj_eq (-1))).fn
    (((chIntShift (-1)).obj (-1)).add
      ((u'.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)))
      ((v'.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)))) = _
  exact (abCast (chIntShift_obj_eq (-1))).map_add _ _

private theorem evalShiftInt_neg (u : KHom (chShift (chIntShift 0)) (chIntShift (-1))) :
    evalShiftInt (kNeg u) = - evalShiftInt u := by
  cases u with | up qu =>
  refine Quot.inductionOn qu (fun u' => ?_)
  change (abCast (chIntShift_obj_eq (-1))).fn
    (((chIntShift (-1)).obj (-1)).neg
      ((u'.f (-1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)))) = _
  exact abHom_map_neg (abCast (chIntShift_obj_eq (-1))) _

private theorem evalShiftInt_comp_mul2 (u : KHom (chShift (chIntShift 0)) (chIntShift (-1))) :
    evalShiftInt (kComp u (kShiftMap (kMk chMul2))) = 2 * evalShiftInt u := by
  cases u with | up qu =>
  refine Quot.inductionOn qu (fun u' => ?_)
  change ((abCast (chIntShift_obj_eq (-1))).fn
    ((u'.f (-1)).fn ((chMul2.f ((-1 : Int) + 1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)))) : Int) = _
  have h0 : ((-1 : Int) + 1 = 0) := by omega
  have hmul : (chMul2.f ((-1 : Int) + 1)).fn ((abCast chShift_int0_m1.symm).fn (1 : Int)) =
      ((chShift (chIntShift 0)).obj (-1)).add
        ((abCast chShift_int0_m1.symm).fn (1 : Int))
        ((abCast chShift_int0_m1.symm).fn (1 : Int)) := by
    dsimp only [chMul2]
    rw [dif_pos h0]
    let one : abInt.A := (1 : Int)
    let z1 : abInt.A := (abCast (show (chIntShift 0).obj ((-1 : Int) + 1) = abInt by rw [h0, chIntShift_obj_eq])).fn
      ((abCast chShift_int0_m1.symm).fn one)
    have hz1 : z1 = one := abCast_fn_self _ _ one
    change (abCast (show (chIntShift 0).obj ((-1 : Int) + 1) = abInt by rw [h0, chIntShift_obj_eq]).symm).fn
      (abZsmul abInt (2 : Int) z1) = _
    rw [hz1]
    have hzo : abZsmul abInt (2 : Int) one = (2 : Int) := abZsmul_one abInt (2 : Int)
    rw [hzo]
    have h2 : ((2 : Int) : abInt.A) = abInt.add one one := rfl
    rw [h2]
    exact (abCast (show (chIntShift 0).obj ((-1 : Int) + 1) = abInt by rw [h0, chIntShift_obj_eq]).symm).map_add one one
  rw [hmul, (u'.f (-1)).map_add, (abCast (chIntShift_obj_eq (-1))).map_add]
  change evalShiftInt (kMk u') + evalShiftInt (kMk u') = 2 * evalShiftInt (kMk u')
  omega

private theorem ofShiftInt_add (a b : Int) :
    ofShiftInt (a + b) = kAdd (ofShiftInt a) (ofShiftInt b) := by
  apply congrArg ULift.up; apply congrArg (Quot.mk _)
  apply chMap_ext; intro n x
  by_cases hn : n = -1
  · subst hn
    change ((ofShiftIntMap (a + b)).f (-1)).fn x =
      ((chIntShift (-1)).obj (-1)).add (((ofShiftIntMap a).f (-1)).fn x) (((ofShiftIntMap b).f (-1)).fn x)
    dsimp only [ofShiftIntMap]
    rw [dif_pos rfl]
    let z : Int := (abCast (show (chShift (chIntShift 0)).obj (-1) = abInt from chShift_int0_m1)).fn x
    change (abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt (a + b) z) =
      ((chIntShift (-1)).obj (-1)).add
        ((abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt a z))
        ((abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt b z))
    rw [← (abCast (chIntShift_obj_eq (-1)).symm).map_add]
    congr 1
    rw [abZsmul_int, abZsmul_int, abZsmul_int]
    exact Int.mul_add z a b
  · change ((ofShiftIntMap (a + b)).f n).fn x =
      ((chIntShift (-1)).obj n).add (((ofShiftIntMap a).f n).fn x) (((ofShiftIntMap b).f n).fn x)
    dsimp only [ofShiftIntMap]
    rw [dif_neg hn, dif_neg hn, dif_neg hn]
    exact (((chIntShift (-1)).obj n).add_zero _).symm

private theorem ofShiftInt_neg (a : Int) :
    ofShiftInt (-a) = kNeg (ofShiftInt a) := by
  apply congrArg ULift.up; apply congrArg (Quot.mk _)
  apply chMap_ext; intro n x
  by_cases hn : n = -1
  · subst hn
    change ((ofShiftIntMap (-a)).f (-1)).fn x =
      ((chIntShift (-1)).obj (-1)).neg (((ofShiftIntMap a).f (-1)).fn x)
    dsimp only [ofShiftIntMap]
    rw [dif_pos rfl]
    let z : Int := (abCast (show (chShift (chIntShift 0)).obj (-1) = abInt from chShift_int0_m1)).fn x
    change (abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt (-a) z) =
      ((chIntShift (-1)).obj (-1)).neg ((abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt a z))
    rw [← abHom_map_neg (abCast (chIntShift_obj_eq (-1)).symm)]
    congr 1
    rw [abZsmul_int, abZsmul_int]
    exact Int.mul_neg z a
  · change ((ofShiftIntMap (-a)).f n).fn x =
      ((chIntShift (-1)).obj n).neg (((ofShiftIntMap a).f n).fn x)
    dsimp only [ofShiftIntMap]
    rw [dif_neg hn, dif_neg hn]
    exact (ab_neg_zero ((chIntShift (-1)).obj n)).symm

private theorem ofShiftInt_mul2 (a : Int) :
    ofShiftInt (2 * a) = kComp (ofShiftInt a) (kShiftMap (kMk chMul2)) := by
  apply congrArg ULift.up; apply congrArg (Quot.mk _)
  apply chMap_ext; intro n x
  by_cases hn : n = -1
  · subst hn
    have h0 : ((-1 : Int) + 1 = 0) := by omega
    change ((ofShiftIntMap (2 * a)).f (-1)).fn x =
      ((ofShiftIntMap a).f (-1)).fn ((chMul2.f ((-1 : Int) + 1)).fn x)
    dsimp only [ofShiftIntMap, chMul2]
    rw [dif_pos rfl, dif_pos rfl, dif_pos h0]
    let z : Int := (abCast chShift_int0_m1).fn x
    let w : abInt.A := (abCast chShift_int0_m1).fn
      ((abCast (show (chIntShift 0).obj ((-1 : Int) + 1) = abInt by rw [h0, chIntShift_obj_eq]).symm).fn
        (abZsmul abInt (2 : Int) z))
    have hw : (w : Int) = z * 2 := by
      have hw1 : w = abZsmul abInt (2 : Int) z := abCast_fn_self _ _ _
      rw [hw1]
      exact abZsmul_int 2 z
    change (abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt (2 * a) z) =
      (abCast (chIntShift_obj_eq (-1)).symm).fn (abZsmul abInt a w)
    congr 1
    let w' : Int := w
    have hw' : w' = z * 2 := hw
    have hmul : z * (2 * a) = w' * a := by rw [hw']; exact (Int.mul_assoc z 2 a).symm
    exact (abZsmul_int (2 * a) z).trans (hmul.trans (abZsmul_int a w').symm)
  · change ((ofShiftIntMap (2 * a)).f n).fn x =
      ((ofShiftIntMap a).f n).fn ((chMul2.f (n + 1)).fn x)
    dsimp only [ofShiftIntMap]
    rw [dif_neg hn, dif_neg hn]; rfl

private theorem isIso_comp {C : AddCat.{1}} {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp g f) := by
  obtain ⟨fInv, hfL, hfR⟩ := hf
  obtain ⟨gInv, hgL, hgR⟩ := hg
  refine ⟨C.comp fInv gInv, ?_, ?_⟩
  · calc C.comp (C.comp fInv gInv) (C.comp g f)
        = C.comp fInv (C.comp (C.comp gInv g) f) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp fInv f := by rw [hgL, C.id_comp]
      _ = C.id X := hfL
  · calc C.comp (C.comp g f) (C.comp fInv gInv)
        = C.comp g (C.comp (C.comp f fInv) gInv) := by rw [C.comp_assoc, C.comp_assoc]
      _ = C.comp g gInv := by rw [hfR, C.id_comp]
      _ = C.id Z := hgR

private theorem isIso_shiftMap {T : TriCat.{1}} {X Y : T.Obj} {f : T.Hom X Y}
    (hf : IsIso T.toAddCat f) : IsIso T.toAddCat (T.shiftMap f) := by
  obtain ⟨fInv, hfL, hfR⟩ := hf
  exact ⟨T.shiftMap fInv, by rw [← T.shiftMap_comp, hfL, T.shiftMap_id],
    by rw [← T.shiftMap_comp, hfR, T.shiftMap_id]⟩

private theorem isIso_shiftInvMap {T : TriCat.{1}} {X Y : T.Obj} {f : T.Hom X Y}
    (hf : IsIso T.toAddCat f) : IsIso T.toAddCat (T.shiftInvMap f) := by
  obtain ⟨fInv, hfL, hfR⟩ := hf
  exact ⟨T.shiftInvMap fInv, by rw [← T.shiftInvMap_comp, hfL, T.shiftInvMap_id],
    by rw [← T.shiftInvMap_comp, hfR, T.shiftInvMap_id]⟩

private theorem part5 :
    ∃ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
      (S : T.Obj → Prop) (X : IndSeqObj T.toAddCat) (M : T.Obj)
      (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
      (Y : T.Obj) (φ : T.Hom M Y),
      (∀ C, S C → IsCompactObj T.toAddCat hc C) ∧
      (∀ C, S C → S (T.shift C) ∧ S (T.shiftInv C)) ∧
      (∀ n, S (X.obj n)) ∧
      IsMilnorHocolim T hc X M κ bd ∧
      IsPhantom T.toAddCat S φ ∧
      φ ≠ T.zero := by
  let S : KAb.Obj → Prop := fun C =>
    ∃ m : Int, ∃ f : KAb.Hom C (chIntShift m), IsIso KAb.toAddCat f
  have hS_comp : ∀ C, S C → IsCompactObj KAb.toAddCat KAb_coprod C := by
    rintro C ⟨m, f, hf⟩
    exact isCompact_of_iso KAb_coprod f hf (isCompact_chIntShift m)
  have hS_shift : ∀ C, S C → S (KAb.shift C) ∧ S (KAb.shiftInv C) := by
    rintro C ⟨m, f, hf⟩
    constructor
    · obtain ⟨e, he⟩ := chIntShift_shift_iso m
      exact ⟨m - 1, KAb.comp e (KAb.shiftMap f), isIso_comp (isIso_shiftMap hf) he⟩
    · obtain ⟨e, he⟩ := chIntShift_shiftInv_iso m
      exact ⟨m + 1, KAb.comp e (KAb.shiftInvMap f), isIso_comp (isIso_shiftInvMap hf) he⟩
  let X : IndSeqObj KAb.toAddCat :=
    { obj := fun _ => chIntShift 0
      step := fun _ => kMk chMul2 }
  have hX_S : ∀ n, S (X.obj n) := fun _ => ⟨0, kId (chIntShift 0), ⟨kId _, rfl, rfl⟩⟩
  obtain ⟨M, κ, bd, hM⟩ := KAb.tri_cone (milnorDiff KAb.toAddCat KAb_coprod X)
  let Y : KAb.Obj := chIntShift (-1)
  obtain ⟨δ, π, hπ, hδ_inj, _, hexact, hphant⟩ := part3 KAb KAb_coprod X M κ bd Y hM
  let Φ : Lim1 twoAdicInvSys → Lim1 (shiftHomInvSys KAb X Y) :=
    Quot.lift
      (fun a => Quot.mk _ (fun n => ofShiftInt (a n)))
      (fun a₁ a₂ ⟨b, hb⟩ => Quot.sound ⟨fun n => ofShiftInt (b n), fun n => by
        let x₁ : Int := a₁ n
        let x₂ : Int := a₂ n
        let y₀ : Int := b n
        let y₁ : Int := b (n + 1)
        have hbn : x₁ + -x₂ = y₀ + -(2 * y₁) := hb n
        change kAdd (ofShiftInt x₁) (kNeg (ofShiftInt x₂)) =
          kAdd (ofShiftInt y₀) (kNeg (kComp (ofShiftInt y₁) (kShiftMap (kMk chMul2))))
        rw [← ofShiftInt_mul2, ← ofShiftInt_neg, ← ofShiftInt_neg,
            ← ofShiftInt_add, ← ofShiftInt_add, hbn]⟩)
  let Ψ : Lim1 (shiftHomInvSys KAb X Y) → Lim1 twoAdicInvSys :=
    Quot.lift
      (fun u => Quot.mk _ (fun n => evalShiftInt (u n)))
      (fun u₁ u₂ ⟨v, hv⟩ => Quot.sound ⟨fun n => evalShiftInt (v n), fun n => by
        let f₁ : KHom (chShift (chIntShift 0)) (chIntShift (-1)) := u₁ n
        let f₂ : KHom (chShift (chIntShift 0)) (chIntShift (-1)) := u₂ n
        let g₀ : KHom (chShift (chIntShift 0)) (chIntShift (-1)) := v n
        let g₁ : KHom (chShift (chIntShift 0)) (chIntShift (-1)) := v (n + 1)
        have hvn : kAdd f₁ (kNeg f₂) = kAdd g₀ (kNeg (kComp g₁ (kShiftMap (kMk chMul2)))) := hv n
        have hev := congrArg evalShiftInt hvn
        change evalShiftInt f₁ + -evalShiftInt f₂ = evalShiftInt g₀ + -(2 * evalShiftInt g₁)
        rw [← evalShiftInt_neg, ← evalShiftInt_add, ← evalShiftInt_comp_mul2,
            ← evalShiftInt_neg, ← evalShiftInt_add]
        exact hev⟩)
  have hΨΦ : ∀ ξ, Ψ (Φ ξ) = ξ := fun ξ =>
    Quot.inductionOn ξ (fun a => congrArg (Quot.mk _) (funext (fun n => evalShiftInt_ofShiftInt (a n))))
  obtain ⟨ξ₁, ξ₂, hne⟩ := twoAdic_lim1_nontrivial
  let φ₁ : KAb.Hom M Y := δ (Φ ξ₁)
  let φ₂ : KAb.Hom M Y := δ (Φ ξ₂)
  let φ : KAb.Hom M Y := KAb.add φ₁ (KAb.neg φ₂)
  have hπ1 : ∀ n, (π φ₁).val n = KAb.zero := (hexact φ₁).mpr ⟨Φ ξ₁, rfl⟩
  have hπ2 : ∀ n, (π φ₂).val n = KAb.zero := (hexact φ₂).mpr ⟨Φ ξ₂, rfl⟩
  have hπφ : ∀ n, (π φ).val n = KAb.zero := by
    intro n
    rw [hπ φ n]
    change KAb.comp (KAb.add φ₁ (KAb.neg φ₂)) (KAb.comp κ (KAb_coprod.inj X.obj n)) = KAb.zero
    rw [KAb.add_comp, neg_comp KAb.toAddCat, ← hπ φ₁ n, ← hπ φ₂ n, hπ1 n, hπ2 n,
        neg_zero KAb.toAddCat, KAb.add_zero]
  have hφ_phant : IsPhantom KAb.toAddCat S φ :=
    (hphant S hS_comp hX_S φ).mpr hπφ
  have hφ_ne : φ ≠ KAb.zero := by
    intro h0
    have h12 : φ₁ = φ₂ := by
      calc φ₁ = KAb.add φ₁ (KAb.add (KAb.neg φ₂) φ₂) := by
              rw [KAb.add_comm (KAb.neg φ₂), KAb.add_neg, KAb.add_zero]
        _ = KAb.add φ φ₂ := (KAb.add_assoc _ _ _).symm
        _ = φ₂ := by rw [h0, KAb.add_comm, KAb.add_zero]
    have hΦeq : Φ ξ₁ = Φ ξ₂ := hδ_inj h12
    have hξeq : ξ₁ = ξ₂ := by
      calc ξ₁ = Ψ (Φ ξ₁) := (hΨΦ ξ₁).symm
        _ = Ψ (Φ ξ₂) := congrArg Ψ hΦeq
        _ = ξ₂ := hΨΦ ξ₂
    exact hne hξeq
  exact ⟨KAb, KAb_coprod, S, X, M, κ, bd, Y, φ,
    hS_comp, hS_shift, hX_S, hM, hφ_phant, hφ_ne⟩

end OMA.S_mo_179441.Proof

theorem OMA.solution : type_of% @OMA.S_mo_179441.main :=
  ⟨OMA.S_mo_179441.Proof.part1,
   OMA.S_mo_179441.Proof.part2,
   OMA.S_mo_179441.Proof.part3,
   ⟨OMA.S_mo_179441.Proof.part4_split, OMA.S_mo_179441.Proof.twoAdic_lim1_nontrivial⟩,
   OMA.S_mo_179441.Proof.part5⟩
