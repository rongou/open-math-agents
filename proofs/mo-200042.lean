import OMAStatements.S_mo_200042

namespace OMA.P_mo_200042

open OMA.S_mo_200042

universe u

/-! ## Section 1: Preadditive, Triangulated, and t-Structure Foundations -/

section TriLemmas

variable (C : TriangulatedCat.{u})

private lemma add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private lemma add_right_neg {X Y : C.Obj} (f : C.Hom X Y) : C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.add_left_neg]

private lemma add_left_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (hEq : C.add f g = C.add f h) : g = h := by
  have h1 := congrArg (C.add (C.neg f)) hEq
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private lemma neg_eq_of_add_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero X Y) : g = C.neg f := by
  apply add_left_cancel C (f := f)
  rw [h, add_right_neg C]

private lemma neg_zero (X Y : C.Obj) : C.neg (C.zero X Y) = C.zero X Y :=
  (neg_eq_of_add_eq_zero C (C.zero_add (C.zero X Y))).symm

private lemma neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f :=
  (neg_eq_of_add_eq_zero C (C.add_left_neg f)).symm

private lemma comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.comp_add, add_right_neg C, C.comp_zero]

private lemma neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.add_comp, add_right_neg C, C.zero_comp]

private lemma eq_of_add_neg_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero X Y) : f = g := by
  have h1 := congrArg (fun k => C.add k g) h
  rw [C.add_assoc, C.add_left_neg, add_zero C, C.zero_add] at h1
  exact h1

private lemma shiftMap_zero (X Y : C.Obj) :
    C.shiftMap (C.zero X Y) = C.zero (C.shift X) (C.shift Y) := by
  apply add_left_cancel C (f := C.shiftMap (C.zero X Y))
  rw [← C.shiftMap_add, C.zero_add, add_zero C]

private lemma shiftMap_neg {X Y : C.Obj} (f : C.Hom X Y) :
    C.shiftMap (C.neg f) = C.neg (C.shiftMap f) := by
  apply neg_eq_of_add_eq_zero C
  rw [← C.shiftMap_add, add_right_neg C, shiftMap_zero C]

private lemma unshiftMap_inj {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.unshiftMap f = C.unshiftMap g) : f = g := by
  have h1 : C.comp f (C.shiftUnshift X) = C.comp g (C.shiftUnshift X) := by
    rw [C.shiftUnshift_nat f, C.shiftUnshift_nat g, h]
  have h2 := congrArg (fun k => C.comp k (C.shiftUnshiftInv X)) h1
  rw [C.comp_assoc, C.comp_assoc, C.shiftUnshift_inv X, C.comp_id, C.comp_id] at h2
  exact h2

private lemma shiftMap_surj {X Y : C.Obj} (m : C.Hom (C.shift X) (C.shift Y)) :
    ∃ f : C.Hom X Y, C.shiftMap f = m := by
  let f : C.Hom X Y := C.comp (C.unshiftShift Y) (C.comp (C.unshiftMap m) (C.unshiftShiftInv X))
  refine ⟨f, unshiftMap_inj C ?_⟩
  have h1 : C.comp (C.unshiftShift Y) (C.unshiftMap (C.shiftMap f)) =
      C.comp (C.unshiftShift Y) (C.unshiftMap m) := by
    rw [← C.unshiftShift_nat f]
    dsimp only [f]
    rw [C.comp_assoc, C.comp_assoc, C.unshiftShift_inv' X, C.comp_id]
  have h2 := congrArg (C.comp (C.unshiftShiftInv Y)) h1
  rw [← C.comp_assoc, ← C.comp_assoc, C.unshiftShift_inv' Y, C.id_comp, C.id_comp] at h2
  exact h2

private def isoRefl (X : C.Obj) : TriIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

private def isoSymm {X Y : C.Obj} (e : TriIso C X Y) : TriIso C Y X :=
  ⟨e.invHom, e.toHom, e.to_inv, e.inv_to⟩

private def isoTrans {X Y Z : C.Obj} (e₁ : TriIso C X Y) (e₂ : TriIso C Y Z) : TriIso C X Z where
  toHom := C.comp e₂.toHom e₁.toHom
  invHom := C.comp e₁.invHom e₂.invHom
  inv_to := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.invHom, e₂.inv_to, C.id_comp, e₁.inv_to]
  to_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.toHom, e₁.to_inv, C.id_comp, e₂.to_inv]

private def shiftIsoOfIso {X Y : C.Obj} (e : TriIso C X Y) : TriIso C (C.shift X) (C.shift Y) where
  toHom := C.shiftMap e.toHom
  invHom := C.shiftMap e.invHom
  inv_to := by rw [← C.shiftMap_comp, e.inv_to, C.shiftMap_id]
  to_inv := by rw [← C.shiftMap_comp, e.to_inv, C.shiftMap_id]

private def unshiftIsoOfIso {X Y : C.Obj} (e : TriIso C X Y) :
    TriIso C (C.unshift X) (C.unshift Y) where
  toHom := C.unshiftMap e.toHom
  invHom := C.unshiftMap e.invHom
  inv_to := by rw [← C.unshiftMap_comp, e.inv_to, C.unshiftMap_id]
  to_inv := by rw [← C.unshiftMap_comp, e.to_inv, C.unshiftMap_id]

private def functorMapIso {D : TriangulatedCat.{u}} (F : TriFunctor C D) {X Y : C.Obj}
    (e : TriIso C X Y) : TriIso D (F.obj X) (F.obj Y) where
  toHom := F.map e.toHom
  invHom := F.map e.invHom
  inv_to := by rw [← F.map_comp, e.inv_to, F.map_id]
  to_inv := by rw [← F.map_comp, e.to_inv, F.map_id]

private def functorUnshiftIso {D : TriangulatedCat.{u}} (F : TriFunctor C D) (X : C.Obj) :
    TriIso D (F.obj (C.unshift X)) (D.unshift (F.obj X)) :=
  let e1 : TriIso D (F.obj (C.unshift X)) (D.unshift (D.shift (F.obj (C.unshift X)))) :=
    ⟨D.unshiftShiftInv _, D.unshiftShift _, D.unshiftShift_inv _, D.unshiftShift_inv' _⟩
  let e2 : TriIso D (D.unshift (D.shift (F.obj (C.unshift X))))
      (D.unshift (F.obj (C.shift (C.unshift X)))) :=
    unshiftIsoOfIso D (isoSymm D (F.shiftIso (C.unshift X)))
  let e3 : TriIso D (D.unshift (F.obj (C.shift (C.unshift X)))) (D.unshift (F.obj X)) :=
    unshiftIsoOfIso D (functorMapIso C F
      ⟨C.shiftUnshift X, C.shiftUnshiftInv X, C.shiftUnshift_inv' X, C.shiftUnshift_inv X⟩)
  isoTrans D e1 (isoTrans D e2 e3)

private lemma hom_zero_of_iso_zeroObj_left {X Y : C.Obj} (e : TriIso C X C.zeroObj)
    (f : C.Hom X Y) : f = C.zero X Y := by
  have h1 : C.comp f e.invHom = C.zero C.zeroObj Y := C.zeroObj_from Y _
  have h2 := congrArg (fun k => C.comp k e.toHom) h1
  rw [C.comp_assoc, e.inv_to, C.comp_id, C.zero_comp] at h2
  exact h2

private def isoZeroObjOfIdZero {X : C.Obj} (h : C.id X = C.zero X X) : TriIso C X C.zeroObj where
  toHom := C.zero X C.zeroObj
  invHom := C.zero C.zeroObj X
  inv_to := by rw [C.comp_zero, h]
  to_inv := (C.zeroObj_to C.zeroObj _).trans (C.zeroObj_to C.zeroObj _).symm

private lemma distTri_comp_zero {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) : C.comp g f = C.zero X Z := by
  have hid := C.distTri_id X
  obtain ⟨c, hc, _⟩ := C.distTri_morph (C.id X) f hid ht (by rw [C.comp_id])
  have hc0 : c = C.zero C.zeroObj Z := C.zeroObj_from Z c
  rw [hc0, C.zero_comp] at hc
  exact hc.symm

private lemma distTri_comp_zero₂ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) : C.comp h g = C.zero Y (C.shift X) :=
  distTri_comp_zero C (C.distTri_rot ht)

private lemma distTri_zero_id (W : C.Obj) :
    C.DistTri (C.zero C.zeroObj W) (C.id W) (C.zero W (C.shift C.zeroObj)) := by
  have h2 := C.distTri_rot (C.distTri_rot (C.distTri_id (C.unshift W)))
  have hs0 : C.shiftMap (C.zero (C.unshift W) C.zeroObj) =
      C.zero (C.shift (C.unshift W)) (C.shift C.zeroObj) := shiftMap_zero C _ _
  refine C.distTri_iso (C.id C.zeroObj) (C.id C.zeroObj)
    (C.shiftUnshift W) (C.shiftUnshiftInv W)
    (C.neg (C.shiftUnshift W)) (C.neg (C.shiftUnshiftInv W))
    (C.id_comp _) (C.id_comp _)
    (C.shiftUnshift_inv' W) (C.shiftUnshift_inv W)
    (by rw [neg_comp C, comp_neg C, neg_neg C, C.shiftUnshift_inv' W])
    (by rw [neg_comp C, comp_neg C, neg_neg C, C.shiftUnshift_inv W])
    (by rw [C.comp_zero, C.zero_comp])
    (by rw [C.shiftMap_id, comp_neg C, C.comp_id, C.id_comp, neg_neg C])
    (by rw [hs0, neg_zero C, C.comp_zero, C.zero_comp])
    h2

private lemma distTri_fiber {X Y : C.Obj} (u : C.Hom X Y) :
    ∃ (F : C.Obj) (f : C.Hom F X) (h : C.Hom Y (C.shift F)), C.DistTri f u h := by
  obtain ⟨W, v, w, htW⟩ := C.distTri_cone u
  let F := C.unshift W
  obtain ⟨f, hf⟩ := shiftMap_surj C (C.neg (C.comp w (C.shiftUnshift W)))
  refine ⟨F, f, C.comp (C.shiftUnshiftInv W) v, ?_⟩
  apply C.distTri_rot_inv
  have hnegf : C.neg (C.shiftMap f) = C.comp w (C.shiftUnshift W) := by
    rw [hf, neg_neg C]
  rw [hnegf]
  refine C.distTri_iso (C.id X) (C.id X) (C.id Y) (C.id Y)
    (C.shiftUnshiftInv W) (C.shiftUnshift W)
    (C.id_comp _) (C.id_comp _) (C.id_comp _) (C.id_comp _)
    (C.shiftUnshift_inv W) (C.shiftUnshift_inv' W)
    (by rw [C.id_comp, C.comp_id])
    (by rw [C.comp_id])
    (by rw [C.shiftMap_id, C.id_comp, C.comp_assoc, C.shiftUnshift_inv W, C.comp_id])
    htW

private lemma distTri_exact_hom_left {X Y Z W : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) (k : C.Hom Y W)
    (hk : C.comp k f = C.zero X W) : ∃ m : C.Hom Z W, C.comp m g = k := by
  have hw := distTri_zero_id C W
  obtain ⟨m, hm, _⟩ := C.distTri_morph (C.zero X C.zeroObj) k ht hw (by rw [hk, C.zero_comp])
  rw [C.id_comp] at hm
  exact ⟨m, hm⟩

private lemma distTri_exact_hom_right {X Y Z W : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) (k : C.Hom W Y)
    (hk : C.comp g k = C.zero W Z) : ∃ m : C.Hom W X, C.comp f m = k := by
  have ht1 := C.distTri_rot ht
  have hw1 := C.distTri_rot (C.distTri_id W)
  obtain ⟨c, _, hc2⟩ := C.distTri_morph k (C.zero C.zeroObj Z) hw1 ht1
    (by rw [C.comp_zero, hk])
  rw [C.shiftMap_id, comp_neg C, C.comp_id, neg_comp C] at hc2
  have hc2' : C.shiftMap k = C.comp (C.shiftMap f) c := by
    have hneg := congrArg C.neg hc2
    rw [neg_neg C, neg_neg C] at hneg
    exact hneg
  let m : C.Hom W X := C.comp (C.unshiftShift X) (C.comp (C.unshiftMap c) (C.unshiftShiftInv W))
  refine ⟨m, ?_⟩
  have hnat := C.unshiftShift_nat f
  calc
    C.comp f m
      = C.comp (C.comp f (C.unshiftShift X)) (C.comp (C.unshiftMap c) (C.unshiftShiftInv W)) := by
          rw [C.comp_assoc]
    _ = C.comp (C.comp (C.unshiftShift Y) (C.unshiftMap (C.shiftMap f)))
          (C.comp (C.unshiftMap c) (C.unshiftShiftInv W)) := by
          rw [hnat]
    _ = C.comp (C.unshiftShift Y)
          (C.comp (C.unshiftMap (C.comp (C.shiftMap f) c)) (C.unshiftShiftInv W)) := by
          rw [C.comp_assoc, ← C.comp_assoc (C.unshiftMap (C.shiftMap f)), ← C.unshiftMap_comp]
    _ = C.comp (C.unshiftShift Y) (C.comp (C.unshiftMap (C.shiftMap k)) (C.unshiftShiftInv W)) := by
          rw [← hc2']
    _ = C.comp (C.comp k (C.unshiftShift W)) (C.unshiftShiftInv W) := by
          rw [← C.comp_assoc, ← C.unshiftShift_nat k]
    _ = k := by
          rw [C.comp_assoc, C.unshiftShift_inv W, C.comp_id]

private lemma distTri_hom_left_inj {X Y Z W : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) (m₁ m₂ : C.Hom Z W)
    (heq : C.comp m₁ g = C.comp m₂ g)
    (hzero : ∀ t : C.Hom (C.shift X) W, t = C.zero (C.shift X) W) : m₁ = m₂ := by
  have hdiff : C.comp (C.add m₁ (C.neg m₂)) g = C.zero Y W := by
    rw [C.add_comp, neg_comp C, heq, add_right_neg C]
  obtain ⟨t, htEq⟩ := distTri_exact_hom_left C (C.distTri_rot ht) (C.add m₁ (C.neg m₂)) hdiff
  rw [hzero t, C.zero_comp] at htEq
  exact eq_of_add_neg_eq_zero C htEq.symm

private lemma distTriIsoOfZeroLeft {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) (eX : TriIso C X C.zeroObj) :
    Nonempty (TriIso C Y Z) := by
  have hf0 : C.comp (C.id Y) f = C.zero X Y := hom_zero_of_iso_zeroObj_left C eX _
  obtain ⟨r, hr⟩ := distTri_exact_hom_left C ht (C.id Y) hf0
  have hsh0 : ∀ W (t : C.Hom (C.shift X) W), t = C.zero (C.shift X) W := fun W t =>
    hom_zero_of_iso_zeroObj_left C
      (isoTrans C (shiftIsoOfIso C eX)
        (isoZeroObjOfIdZero C
          (by rw [← C.shiftMap_id, C.zeroObj_to C.zeroObj (C.id C.zeroObj), shiftMap_zero C]))) t
  have hgr : C.comp g r = C.id Z := by
    apply distTri_hom_left_inj C ht (C.comp g r) (C.id Z) _ (hsh0 Z)
    rw [C.comp_assoc, hr, C.comp_id, C.id_comp]
  exact ⟨⟨g, r, hr, hgr⟩⟩

private lemma distTriIsoOfZeroRight {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {h : C.Hom Z (C.shift X)} (ht : C.DistTri f g h) (eZ : TriIso C Z C.zeroObj) :
    Nonempty (TriIso C X Y) := by
  have ht2 := C.distTri_rot (C.distTri_rot ht)
  obtain ⟨eShift⟩ := distTriIsoOfZeroLeft C ht2 eZ
  let u := unshiftIsoOfIso C eShift
  let eX : TriIso C X (C.unshift (C.shift X)) :=
    ⟨C.unshiftShiftInv X, C.unshiftShift X, C.unshiftShift_inv X, C.unshiftShift_inv' X⟩
  let eY : TriIso C (C.unshift (C.shift Y)) Y :=
    ⟨C.unshiftShift Y, C.unshiftShiftInv Y, C.unshiftShift_inv' Y, C.unshiftShift_inv Y⟩
  exact ⟨isoTrans C eX (isoTrans C u eY)⟩

/-- Triangulated five-lemma: if a morphism of distinguished triangles has isomorphisms on
    the first two vertices, then the third morphism is an isomorphism. -/
private lemma distTriFiveLemma {X Y Z X' Y' Z' : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    {f' : C.Hom X' Y'} {g' : C.Hom Y' Z'} {h' : C.Hom Z' (C.shift X')}
    (ht : C.DistTri f g h) (ht' : C.DistTri f' g' h')
    (a : TriIso C X X') (b : TriIso C Y Y')
    (c : C.Hom Z Z')
    (hbf : C.comp b.toHom f = C.comp f' a.toHom)
    (hcg : C.comp c g = C.comp g' b.toHom)
    (hch : C.comp (C.shiftMap a.toHom) h = C.comp h' c) : Nonempty (TriIso C Z Z') := by
  have hsurj : ∀ (W : C.Obj) (v : C.Hom W Z'), ∃ u : C.Hom W Z, C.comp c u = v := by
    intro W v
    let w1 : C.Hom W (C.shift X) := C.comp (C.shiftMap a.invHom) (C.comp h' v)
    have hfw1 : C.comp (C.neg (C.shiftMap f)) w1 = C.zero W (C.shift Y) := by
      have hcomm : C.comp (C.shiftMap f) (C.shiftMap a.invHom) =
          C.comp (C.shiftMap b.invHom) (C.shiftMap f') := by
        rw [← C.shiftMap_comp, ← C.shiftMap_comp]
        congr 1
        have h1 := congrArg (fun k => C.comp b.invHom (C.comp k a.invHom)) hbf
        rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc b.invHom b.toHom, b.inv_to, C.id_comp,
          ← C.comp_assoc b.invHom, a.to_inv, C.comp_id] at h1
        exact h1
      rw [neg_comp C, ← C.comp_assoc, hcomm, C.comp_assoc, ← C.comp_assoc (C.shiftMap f') h']
      have hfh' : C.comp (C.neg (C.shiftMap f')) h' = C.zero Z' (C.shift Y') :=
        distTri_comp_zero₂ C (C.distTri_rot ht')
      have hfh'' : C.comp (C.shiftMap f') h' = C.zero Z' (C.shift Y') := by
        rw [neg_comp C] at hfh'
        have := congrArg C.neg hfh'
        rw [neg_neg C, neg_zero C] at this
        exact this
      rw [hfh'', C.zero_comp, C.comp_zero, neg_zero C]
    obtain ⟨u₁, hu₁⟩ := distTri_exact_hom_right C (C.distTri_rot (C.distTri_rot ht)) w1 hfw1
    have hvdiff : C.comp h' (C.add v (C.neg (C.comp c u₁))) = C.zero W (C.shift X') := by
      rw [C.comp_add, comp_neg C, ← C.comp_assoc h' c, ← hch, C.comp_assoc, hu₁,
        ← C.comp_assoc, ← C.shiftMap_comp, a.to_inv, C.shiftMap_id, C.id_comp, add_right_neg C]
    obtain ⟨y', hy'⟩ := distTri_exact_hom_right C (C.distTri_rot ht') (C.add v (C.neg (C.comp c u₁))) hvdiff
    let u : C.Hom W Z := C.add u₁ (C.comp g (C.comp b.invHom y'))
    refine ⟨u, ?_⟩
    rw [C.comp_add, ← C.comp_assoc c g, hcg, C.comp_assoc g', ← C.comp_assoc b.toHom b.invHom,
      b.to_inv, C.id_comp, hy', C.add_comm (C.comp c u₁), C.add_assoc, C.add_left_neg, add_zero C]
  have hinj : ∀ (W : C.Obj) (u : C.Hom W Z), C.comp c u = C.zero W Z' → u = C.zero W Z := by
    intro W u hcu
    have hhu : C.comp h u = C.zero W (C.shift X) := by
      have h1 := congrArg (C.comp (C.shiftMap a.invHom)) (by
        calc C.comp (C.shiftMap a.toHom) (C.comp h u)
            = C.comp (C.comp (C.shiftMap a.toHom) h) u := by rw [C.comp_assoc]
          _ = C.comp (C.comp h' c) u := by rw [hch]
          _ = C.comp h' (C.comp c u) := by rw [C.comp_assoc]
          _ = C.zero W (C.shift X') := by rw [hcu, C.comp_zero])
      rw [← C.comp_assoc, ← C.shiftMap_comp, a.inv_to, C.shiftMap_id, C.id_comp, C.comp_zero] at h1
      exact h1
    obtain ⟨y, hy⟩ := distTri_exact_hom_right C (C.distTri_rot ht) u hhu
    have hgy' : C.comp g' (C.comp b.toHom y) = C.zero W Z' := by
      rw [← C.comp_assoc g' b.toHom, ← hcg, C.comp_assoc, hy, hcu]
    obtain ⟨x', hx'⟩ := distTri_exact_hom_right C ht' (C.comp b.toHom y) hgy'
    have hyfx : y = C.comp f (C.comp a.invHom x') := by
      have h1 := congrArg (C.comp b.invHom) hx'
      rw [← C.comp_assoc b.invHom b.toHom, b.inv_to, C.id_comp] at h1
      rw [← h1]
      have h2 := congrArg (fun k => C.comp b.invHom (C.comp k (C.comp a.invHom x'))) hbf
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc b.invHom b.toHom, b.inv_to, C.id_comp,
        ← C.comp_assoc a.toHom a.invHom, a.to_inv, C.id_comp] at h2
      exact h2.symm
    rw [← hy, hyfx, ← C.comp_assoc g f, distTri_comp_zero C ht, C.zero_comp]
  obtain ⟨cInv, hcInv⟩ := hsurj Z' (C.id Z')
  have hinv_to : C.comp cInv c = C.id Z := by
    apply eq_of_add_neg_eq_zero C
    apply hinj Z
    rw [C.comp_add, comp_neg C, ← C.comp_assoc c cInv, hcInv, C.id_comp, C.comp_id, add_right_neg C]
  exact ⟨⟨c, cInv, hinv_to, hcInv⟩⟩

private lemma distTri_iso_first {X Y Z X' Y' Z' : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)}
    {f' : C.Hom X' Y'} {g' : C.Hom Y' Z'} {h' : C.Hom Z' (C.shift X')}
    (ht : C.DistTri f g h) (ht' : C.DistTri f' g' h')
    (b : TriIso C Y Y') (c : TriIso C Z Z')
    (hcg : C.comp c.toHom g = C.comp g' b.toHom) : Nonempty (TriIso C X X') := by
  have ht1 := C.distTri_rot ht
  have ht1' := C.distTri_rot ht'
  obtain ⟨s, hs1, hs2⟩ := C.distTri_morph b.toHom c.toHom ht1 ht1' hcg
  obtain ⟨eShift⟩ := distTriFiveLemma C ht1 ht1' b c s hcg hs1 hs2
  let u := unshiftIsoOfIso C eShift
  let eX : TriIso C X (C.unshift (C.shift X)) :=
    ⟨C.unshiftShiftInv X, C.unshiftShift X, C.unshiftShift_inv X, C.unshiftShift_inv' X⟩
  let eX' : TriIso C (C.unshift (C.shift X')) X' :=
    ⟨C.unshiftShift X', C.unshiftShiftInv X', C.unshiftShift_inv' X', C.unshiftShift_inv X'⟩
  exact ⟨isoTrans C eX (isoTrans C u eX')⟩

end TriLemmas

/-! ## Section 2: BBD Gluing Theorem for Recollements -/

section BBDGluing

variable {D0 D D1 : TriangulatedCat.{u}}

private def recollement_iR_qR_zero (r : Recollement D0 D D1) (Y : D1.Obj) :
    TriIso D0 (r.iR.obj (r.qR.obj Y)) D0.zeroObj := by
  apply isoZeroObjOfIdZero D0
  let X := r.iR.obj (r.qR.obj Y)
  have h1 : r.adj_q_qR.toLeft (r.adj_i_iR.toLeft (D0.id X)) = D1.zero (r.q.obj (r.i.obj X)) Y :=
    hom_zero_of_iso_zeroObj_left D1 (r.q_i_zero X) _
  have h2 : r.adj_i_iR.toLeft (D0.id X) = D.zero (r.i.obj X) (r.qR.obj Y) := by
    rw [← r.adj_q_qR.right_inv (r.adj_i_iR.toLeft (D0.id X)), h1, r.adj_q_qR.toRight_zero]
  rw [← r.adj_i_iR.right_inv (D0.id X), h2, r.adj_i_iR.toRight_zero]

private lemma glued_ortho (r : Recollement D0 D D1)
    (t0 : TStructure D0) (t1 : TStructure D1)
    {X Y : D.Obj} (hX : gluedL r t0 t1 X) (hY : gluedR r t0 t1 Y) (f : D.Hom X Y) :
    f = D.zero X Y := by
  obtain ⟨a, b, c, ht⟩ := r.tri_qL_iL X
  have hfa : D.comp f a = D.zero (r.qL.obj (r.q.obj X)) Y := by
    have hq : r.adj_qL_q.toRight (D.comp f a) = D1.zero (r.q.obj X) (r.q.obj Y) :=
      t1.ortho hX.1 hY.1 _
    rw [← r.adj_qL_q.left_inv (D.comp f a), hq, r.adj_qL_q.toLeft_zero]
  obtain ⟨g, hg⟩ := distTri_exact_hom_left D ht f hfa
  have hg0 : g = D.zero (r.i.obj (r.iL.obj X)) Y := by
    have hi : r.adj_i_iR.toRight g = D0.zero (r.iL.obj X) (r.iR.obj Y) :=
      t0.ortho hX.2 hY.2 _
    rw [← r.adj_i_iR.left_inv g, hi, r.adj_i_iR.toLeft_zero]
  rw [← hg, hg0, D.zero_comp]

private lemma glued_trunc (r : Recollement D0 D D1)
    (t0 : TStructure D0) (t1 : TStructure D1) (X : D.Obj) :
    ∃ (A B : D.Obj) (f : D.Hom A X) (g : D.Hom X B) (h : D.Hom B (D.shift A)),
      gluedL r t0 t1 A ∧ gluedR r t0 t1 B ∧ D.DistTri f g h := by
  -- Step 1: Truncate q X with respect to t1
  obtain ⟨A1, B1, f1, g1, h1, hA1, hB1, ht1⟩ := t1.trunc (r.q.obj X)
  -- Step 2: Fiber of adjunction map u1 : X -> qR B1
  let u1 : D.Hom X (r.qR.obj B1) := r.adj_q_qR.toRight g1
  obtain ⟨X', x'ToX, qRB1ToShX', htX'⟩ := distTri_fiber D u1
  -- Show q X' ≅ A1, hence q X' ∈ t1.aisleL
  have hqX'_iso : Nonempty (TriIso D1 (r.q.obj X') A1) :=
    distTri_iso_first D1 (r.q.map_distTri htX') ht1
      (isoRefl D1 (r.q.obj X)) (r.q_qR_iso B1)
      (by dsimp [isoRefl]; rw [D1.comp_id]; exact r.q_qR_counit_nat g1)
  obtain ⟨eqX'⟩ := hqX'_iso
  have hqX'_le : t1.aisleL (r.q.obj X') := t1.aisleL_iso (isoSymm D1 eqX') hA1
  -- Step 3: Truncate iL X' with respect to t0
  obtain ⟨A0, B0, f0, g0, h0, hA0, hB0, ht0⟩ := t0.trunc (r.iL.obj X')
  -- Step 4: Fiber of adjunction map u0 : X' -> i B0
  let u0 : D.Hom X' (r.i.obj B0) := r.adj_iL_i.toRight g0
  obtain ⟨A, aToX', iB0ToShA, htA⟩ := distTri_fiber D u0
  -- Verify A ∈ gluedL: q A ≅ q X' ∈ t1.aisleL and iL A ≅ A0 ∈ t0.aisleL
  obtain ⟨eqA⟩ := distTriIsoOfZeroRight D1 (r.q.map_distTri htA) (r.q_i_zero B0)
  have hqA_le : t1.aisleL (r.q.obj A) := t1.aisleL_iso (isoSymm D1 eqA) hqX'_le
  have hiLA_iso : Nonempty (TriIso D0 (r.iL.obj A) A0) :=
    distTri_iso_first D0 (r.iL.map_distTri htA) ht0
      (isoRefl D0 (r.iL.obj X')) (r.iL_i_iso B0)
      (by dsimp [isoRefl]; rw [D0.comp_id]; exact r.iL_i_unit_nat g0)
  obtain ⟨eiLA⟩ := hiLA_iso
  have hiLA_le : t0.aisleL (r.iL.obj A) := t0.aisleL_iso (isoSymm D0 eiLA) hA0
  -- Step 5: Octahedral axiom on A -> X' -> X
  obtain ⟨B, xToB, bToShA, htB⟩ := D.distTri_cone (D.comp x'ToX aToX')
  obtain ⟨u, v, _, _, _, _, htOcta⟩ := D.distTri_octa htA htX' htB
  -- htOcta : DistTri (i B0) B (qR B1) u v _
  -- Verify B ∈ gluedR: q B ≅ q (qR B1) ≅ B1 ∈ t1.aisleR and iR B ≅ iR (i B0) ≅ B0 ∈ t0.aisleR
  obtain ⟨eqB⟩ := distTriIsoOfZeroLeft D1 (r.q.map_distTri htOcta) (r.q_i_zero B0)
  have hqB_ge : t1.aisleR (r.q.obj B) :=
    t1.aisleR_iso (isoSymm D1 (isoTrans D1 eqB (r.q_qR_iso B1))) hB1
  obtain ⟨eiRB⟩ := distTriIsoOfZeroRight D0 (r.iR.map_distTri htOcta) (recollement_iR_qR_zero r B1)
  have hiRB_ge : t0.aisleR (r.iR.obj B) :=
    t0.aisleR_iso (isoTrans D0 (isoSymm D0 (r.iR_i_iso B0)) eiRB) hB0
  exact ⟨A, B, D.comp x'ToX aToX', xToB, bToShA, ⟨hqA_le, hiLA_le⟩, ⟨hqB_ge, hiRB_ge⟩, htB⟩

private def glueTStructure (r : Recollement D0 D D1)
    (t0 : TStructure D0) (t1 : TStructure D1) : TStructure D where
  aisleL := gluedL r t0 t1
  aisleR := gluedR r t0 t1
  aisleL_iso e hX :=
    ⟨t1.aisleL_iso (functorMapIso D r.q e) hX.1,
     t0.aisleL_iso (functorMapIso D r.iL e) hX.2⟩
  aisleR_iso e hY :=
    ⟨t1.aisleR_iso (functorMapIso D r.q e) hY.1,
     t0.aisleR_iso (functorMapIso D r.iR e) hY.2⟩
  ortho hX hY f := glued_ortho r t0 t1 hX hY f
  shift_le hX :=
    ⟨t1.aisleL_iso (isoSymm D1 (r.q.shiftIso _)) (t1.shift_le hX.1),
     t0.aisleL_iso (isoSymm D0 (r.iL.shiftIso _)) (t0.shift_le hX.2)⟩
  unshift_ge hY :=
    ⟨t1.aisleR_iso (isoSymm D1 (functorUnshiftIso D r.q _)) (t1.unshift_ge hY.1),
     t0.aisleR_iso (isoSymm D0 (functorUnshiftIso D r.iR _)) (t0.unshift_ge hY.2)⟩
  trunc X := glued_trunc r t0 t1 X

end BBDGluing

/-! ## Section 3: 3-Recollement Associativity & General n-Stratum Gluing -/

section MultipleGluing

private lemma glue3_assoc {D0 D1 D2 D01 D12 D : TriangulatedCat.{u}}
    (c3 : Compatible3Recollement D0 D1 D2 D01 D12 D)
    (t0 : TStructure D0) (t1 : TStructure D1) (t2 : TStructure D2) :
    ∃ (t01 : TStructure D01) (t12 : TStructure D12) (tL tR : TStructure D),
      (∀ X, t01.aisleL X ↔ gluedL c3.r01 t0 t1 X) ∧
      (∀ Y, t01.aisleR Y ↔ gluedR c3.r01 t0 t1 Y) ∧
      (∀ X, t12.aisleL X ↔ gluedL c3.r12 t1 t2 X) ∧
      (∀ Y, t12.aisleR Y ↔ gluedR c3.r12 t1 t2 Y) ∧
      (∀ X, tL.aisleL X ↔ gluedL c3.r01_2 t01 t2 X) ∧
      (∀ Y, tL.aisleR Y ↔ gluedR c3.r01_2 t01 t2 Y) ∧
      (∀ X, tR.aisleL X ↔ gluedL c3.r0_12 t0 t12 X) ∧
      (∀ Y, tR.aisleR Y ↔ gluedR c3.r0_12 t0 t12 Y) ∧
      (∀ X, tL.aisleL X ↔ tR.aisleL X) ∧
      (∀ Y, tL.aisleR Y ↔ tR.aisleR Y) ∧
      (∀ X, tL.aisleL X ↔
        t0.aisleL (c3.r0_12.iL.obj X) ∧
        t1.aisleL (c3.r12.iL.obj (c3.r0_12.q.obj X)) ∧
        t2.aisleL (c3.r01_2.q.obj X)) ∧
      (∀ Y, tL.aisleR Y ↔
        t0.aisleR (c3.r0_12.iR.obj Y) ∧
        t1.aisleR (c3.r12.iR.obj (c3.r0_12.q.obj Y)) ∧
        t2.aisleR (c3.r01_2.q.obj Y)) := by
  let t01 := glueTStructure c3.r01 t0 t1
  let t12 := glueTStructure c3.r12 t1 t2
  let tL := glueTStructure c3.r01_2 t01 t2
  let tR := glueTStructure c3.r0_12 t0 t12
  refine ⟨t01, t12, tL, tR, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro X
    constructor
    · rintro ⟨h2, h1, h0⟩
      exact ⟨⟨t2.aisleL_iso (c3.iso_2 X) h2, t1.aisleL_iso (c3.iso_1L X) h1⟩,
        t0.aisleL_iso (c3.iso_0L X) h0⟩
    · rintro ⟨⟨h2, h1⟩, h0⟩
      exact ⟨t2.aisleL_iso (isoSymm D2 (c3.iso_2 X)) h2,
        ⟨t1.aisleL_iso (isoSymm D1 (c3.iso_1L X)) h1,
         t0.aisleL_iso (isoSymm D0 (c3.iso_0L X)) h0⟩⟩
  · intro Y
    constructor
    · rintro ⟨h2, h1, h0⟩
      exact ⟨⟨t2.aisleR_iso (c3.iso_2 Y) h2, t1.aisleR_iso (c3.iso_1R Y) h1⟩,
        t0.aisleR_iso (c3.iso_0R Y) h0⟩
    · rintro ⟨⟨h2, h1⟩, h0⟩
      exact ⟨t2.aisleR_iso (isoSymm D2 (c3.iso_2 Y)) h2,
        ⟨t1.aisleR_iso (isoSymm D1 (c3.iso_1R Y)) h1,
         t0.aisleR_iso (isoSymm D0 (c3.iso_0R Y)) h0⟩⟩
  · intro X
    constructor
    · rintro ⟨h2, h1, h0⟩
      exact ⟨t0.aisleL_iso (c3.iso_0L X) h0, t1.aisleL_iso (c3.iso_1L X) h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h2, t1.aisleL_iso (isoSymm D1 (c3.iso_1L X)) h1,
        t0.aisleL_iso (isoSymm D0 (c3.iso_0L X)) h0⟩
  · intro Y
    constructor
    · rintro ⟨h2, h1, h0⟩
      exact ⟨t0.aisleR_iso (c3.iso_0R Y) h0, t1.aisleR_iso (c3.iso_1R Y) h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h2, t1.aisleR_iso (isoSymm D1 (c3.iso_1R Y)) h1,
        t0.aisleR_iso (isoSymm D0 (c3.iso_0R Y)) h0⟩

private lemma glueIterated : ∀ (n : Nat) {D : TriangulatedCat.{u}}
    (ir : IteratedRecollement.{u} n D)
    (ts : ∀ k : Fin (n + 1), TStructure (ir.stratum k)),
    ∃ t : TStructure D,
      (∀ X, t.aisleL X ↔ ∀ k : Fin (n + 1), (ts k).aisleL ((ir.projL k).obj X)) ∧
      (∀ Y, t.aisleR Y ↔ ∀ k : Fin (n + 1), (ts k).aisleR ((ir.projR k).obj Y))
  | 0, _, .base D, ts => by
      refine ⟨ts ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
      · intro X
        constructor
        · intro h k
          have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
          rw [hk]
          exact h
        · intro h
          exact h ⟨0, Nat.zero_lt_one⟩
      · intro Y
        constructor
        · intro h k
          have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
          rw [hk]
          exact h
        · intro h
          exact h ⟨0, Nat.zero_lt_one⟩
  | n + 1, _, .step rest r, ts => by
      let t0 := ts ⟨0, Nat.zero_lt_succ _⟩
      let tsRest : ∀ k : Fin (n + 1), TStructure (rest.stratum k) :=
        fun k => ts ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      obtain ⟨tRest, hLRest, hRRest⟩ := glueIterated n rest tsRest
      refine ⟨glueTStructure r t0 tRest, ?_, ?_⟩
      · intro X
        constructor
        · rintro ⟨h1, h0⟩ k
          cases k with
          | mk kv hk =>
            cases kv with
            | zero => exact h0
            | succ j =>
                exact (hLRest (r.q.obj X)).mp h1 ⟨j, Nat.lt_of_succ_lt_succ hk⟩
        · intro h
          refine ⟨(hLRest (r.q.obj X)).mpr (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩),
            h ⟨0, Nat.zero_lt_succ _⟩⟩
      · intro Y
        constructor
        · rintro ⟨h1, h0⟩ k
          cases k with
          | mk kv hk =>
            cases kv with
            | zero => exact h0
            | succ j =>
                exact (hRRest (r.q.obj Y)).mp h1 ⟨j, Nat.lt_of_succ_lt_succ hk⟩
        · intro h
          refine ⟨(hRRest (r.q.obj Y)).mpr (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩),
            h ⟨0, Nat.zero_lt_succ _⟩⟩

end MultipleGluing

/-! ## Section 4: Product Triangulated Category and 3-Fold Product Recollement -/

section ProductRecollement

private abbrev prodTriCat (C D : TriangulatedCat.{u}) : TriangulatedCat.{u} where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc h g f := Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)
  zero X Y := (C.zero X.1 Y.1, D.zero X.2 Y.2)
  add f g := (C.add f.1 g.1, D.add f.2 g.2)
  neg f := (C.neg f.1, D.neg f.2)
  add_assoc f g h := Prod.ext (C.add_assoc f.1 g.1 h.1) (D.add_assoc f.2 g.2 h.2)
  zero_add f := Prod.ext (C.zero_add f.1) (D.zero_add f.2)
  add_left_neg f := Prod.ext (C.add_left_neg f.1) (D.add_left_neg f.2)
  add_comm f g := Prod.ext (C.add_comm f.1 g.1) (D.add_comm f.2 g.2)
  comp_zero g := Prod.ext (C.comp_zero g.1) (D.comp_zero g.2)
  zero_comp f := Prod.ext (C.zero_comp f.1) (D.zero_comp f.2)
  comp_add g f₁ f₂ := Prod.ext (C.comp_add g.1 f₁.1 f₂.1) (D.comp_add g.2 f₁.2 f₂.2)
  add_comp g₁ g₂ f := Prod.ext (C.add_comp g₁.1 g₂.1 f.1) (D.add_comp g₁.2 g₂.2 f.2)
  zeroObj := (C.zeroObj, D.zeroObj)
  zeroObj_from X f := Prod.ext (C.zeroObj_from X.1 f.1) (D.zeroObj_from X.2 f.2)
  zeroObj_to X f := Prod.ext (C.zeroObj_to X.1 f.1) (D.zeroObj_to X.2 f.2)
  shift X := (C.shift X.1, D.shift X.2)
  shiftMap f := (C.shiftMap f.1, D.shiftMap f.2)
  shiftMap_id X := Prod.ext (C.shiftMap_id X.1) (D.shiftMap_id X.2)
  shiftMap_comp g f := Prod.ext (C.shiftMap_comp g.1 f.1) (D.shiftMap_comp g.2 f.2)
  shiftMap_add f g := Prod.ext (C.shiftMap_add f.1 g.1) (D.shiftMap_add f.2 g.2)
  unshift X := (C.unshift X.1, D.unshift X.2)
  unshiftMap f := (C.unshiftMap f.1, D.unshiftMap f.2)
  unshiftMap_id X := Prod.ext (C.unshiftMap_id X.1) (D.unshiftMap_id X.2)
  unshiftMap_comp g f := Prod.ext (C.unshiftMap_comp g.1 f.1) (D.unshiftMap_comp g.2 f.2)
  unshiftMap_add f g := Prod.ext (C.unshiftMap_add f.1 g.1) (D.unshiftMap_add f.2 g.2)
  shiftUnshift X := (C.shiftUnshift X.1, D.shiftUnshift X.2)
  shiftUnshiftInv X := (C.shiftUnshiftInv X.1, D.shiftUnshiftInv X.2)
  shiftUnshift_inv X := Prod.ext (C.shiftUnshift_inv X.1) (D.shiftUnshift_inv X.2)
  shiftUnshift_inv' X := Prod.ext (C.shiftUnshift_inv' X.1) (D.shiftUnshift_inv' X.2)
  shiftUnshift_nat f := Prod.ext (C.shiftUnshift_nat f.1) (D.shiftUnshift_nat f.2)
  unshiftShift X := (C.unshiftShift X.1, D.unshiftShift X.2)
  unshiftShiftInv X := (C.unshiftShiftInv X.1, D.unshiftShiftInv X.2)
  unshiftShift_inv X := Prod.ext (C.unshiftShift_inv X.1) (D.unshiftShift_inv X.2)
  unshiftShift_inv' X := Prod.ext (C.unshiftShift_inv' X.1) (D.unshiftShift_inv' X.2)
  unshiftShift_nat f := Prod.ext (C.unshiftShift_nat f.1) (D.unshiftShift_nat f.2)
  DistTri f g h := C.DistTri f.1 g.1 h.1 ∧ D.DistTri f.2 g.2 h.2
  distTri_id X := ⟨C.distTri_id X.1, D.distTri_id X.2⟩
  distTri_cone f := by
    obtain ⟨Z1, g1, h1, ht1⟩ := C.distTri_cone f.1
    obtain ⟨Z2, g2, h2, ht2⟩ := D.distTri_cone f.2
    exact ⟨(Z1, Z2), (g1, g2), (h1, h2), ht1, ht2⟩
  distTri_iso a aInv b bInv c cInv ha1 ha2 hb1 hb2 hc1 hc2 hbf hcg hch ht :=
    ⟨C.distTri_iso a.1 aInv.1 b.1 bInv.1 c.1 cInv.1
        (congrArg Prod.fst ha1) (congrArg Prod.fst ha2)
        (congrArg Prod.fst hb1) (congrArg Prod.fst hb2)
        (congrArg Prod.fst hc1) (congrArg Prod.fst hc2)
        (congrArg Prod.fst hbf) (congrArg Prod.fst hcg) (congrArg Prod.fst hch) ht.1,
     D.distTri_iso a.2 aInv.2 b.2 bInv.2 c.2 cInv.2
        (congrArg Prod.snd ha1) (congrArg Prod.snd ha2)
        (congrArg Prod.snd hb1) (congrArg Prod.snd hb2)
        (congrArg Prod.snd hc1) (congrArg Prod.snd hc2)
        (congrArg Prod.snd hbf) (congrArg Prod.snd hcg) (congrArg Prod.snd hch) ht.2⟩
  distTri_rot ht := ⟨C.distTri_rot ht.1, D.distTri_rot ht.2⟩
  distTri_rot_inv ht := ⟨C.distTri_rot_inv ht.1, D.distTri_rot_inv ht.2⟩
  distTri_morph a b ht ht' hbf := by
    obtain ⟨c1, h1, h2⟩ := C.distTri_morph a.1 b.1 ht.1 ht'.1 (congrArg Prod.fst hbf)
    obtain ⟨c2, h3, h4⟩ := D.distTri_morph a.2 b.2 ht.2 ht'.2 (congrArg Prod.snd hbf)
    exact ⟨(c1, c2), Prod.ext h1 h3, Prod.ext h2 h4⟩
  distTri_octa ht1 ht2 ht3 := by
    obtain ⟨u1, v1, a1, b1, c1, d1, e1⟩ := C.distTri_octa ht1.1 ht2.1 ht3.1
    obtain ⟨u2, v2, a2, b2, c2, d2, e2⟩ := D.distTri_octa ht1.2 ht2.2 ht3.2
    exact ⟨(u1, u2), (v1, v2), Prod.ext a1 a2, Prod.ext b1 b2, Prod.ext c1 c2,
      Prod.ext d1 d2, ⟨e1, e2⟩⟩

private def fstFunctor (C D : TriangulatedCat.{u}) : TriFunctor (prodTriCat C D) C where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  shiftIso X := isoRefl C (C.shift X.1)
  shiftIso_nat f := by change C.comp (C.shiftMap f.1) (C.id _) = C.comp (C.id _) (C.shiftMap f.1); rw [C.comp_id, C.id_comp]
  map_distTri ht := by change C.DistTri _ _ (C.comp (C.id _) _); rw [C.id_comp]; exact ht.1

private def sndFunctor (C D : TriangulatedCat.{u}) : TriFunctor (prodTriCat C D) D where
  obj X := X.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  shiftIso X := isoRefl D (D.shift X.2)
  shiftIso_nat f := by change D.comp (D.shiftMap f.2) (D.id _) = D.comp (D.id _) (D.shiftMap f.2); rw [D.comp_id, D.id_comp]
  map_distTri ht := by change D.DistTri _ _ (D.comp (D.id _) _); rw [D.id_comp]; exact ht.2

private def inlFunctor (C D : TriangulatedCat.{u}) : TriFunctor C (prodTriCat C D) where
  obj X := (X, D.zeroObj)
  map f := (f, D.zero D.zeroObj D.zeroObj)
  map_id X := Prod.ext rfl (D.zeroObj_to D.zeroObj _).symm
  map_comp g f := Prod.ext rfl (D.comp_zero _).symm
  map_add f g := Prod.ext rfl (D.zero_add _).symm
  shiftIso X :=
    ⟨(C.id (C.shift X), D.zero D.zeroObj (D.shift D.zeroObj)),
     (C.id (C.shift X), D.zero (D.shift D.zeroObj) D.zeroObj),
     Prod.ext (C.id_comp _) ((D.zeroObj_to D.zeroObj _).trans (D.zeroObj_to D.zeroObj _).symm),
     Prod.ext (C.id_comp _) (by
       change D.comp _ (D.zero _ _) = D.id (D.shift D.zeroObj)
       rw [D.comp_zero, ← D.shiftMap_id, D.zeroObj_to D.zeroObj (D.id D.zeroObj), shiftMap_zero D])⟩
  shiftIso_nat f := Prod.ext
    (by dsimp [prodTriCat]; rw [C.comp_id, C.id_comp])
    (by dsimp [prodTriCat]; rw [D.comp_zero, D.zero_comp])
  map_distTri ht := by
    refine ⟨by dsimp [prodTriCat]; rw [C.id_comp]; exact ht, ?_⟩
    dsimp [prodTriCat]
    have h0 : D.DistTri (D.id D.zeroObj) (D.zero D.zeroObj D.zeroObj)
        (D.zero D.zeroObj (D.shift D.zeroObj)) := D.distTri_id D.zeroObj
    rw [D.zeroObj_to D.zeroObj (D.id D.zeroObj)] at h0
    rw [D.comp_zero]
    exact h0

private def inrFunctor (C D : TriangulatedCat.{u}) : TriFunctor D (prodTriCat C D) where
  obj Y := (C.zeroObj, Y)
  map g := (C.zero C.zeroObj C.zeroObj, g)
  map_id Y := Prod.ext (C.zeroObj_to C.zeroObj _).symm rfl
  map_comp g f := Prod.ext (C.comp_zero _).symm rfl
  map_add f g := Prod.ext (C.zero_add _).symm rfl
  shiftIso Y :=
    ⟨(C.zero C.zeroObj (C.shift C.zeroObj), D.id (D.shift Y)),
     (C.zero (C.shift C.zeroObj) C.zeroObj, D.id (D.shift Y)),
     Prod.ext ((C.zeroObj_to C.zeroObj _).trans (C.zeroObj_to C.zeroObj _).symm) (D.id_comp _),
     Prod.ext (by
       change C.comp _ (C.zero _ _) = C.id (C.shift C.zeroObj)
       rw [C.comp_zero, ← C.shiftMap_id, C.zeroObj_to C.zeroObj (C.id C.zeroObj), shiftMap_zero C])
       (D.id_comp _)⟩
  shiftIso_nat g := Prod.ext
    (by dsimp [prodTriCat]; rw [C.comp_zero, C.zero_comp])
    (by dsimp [prodTriCat]; rw [D.comp_id, D.id_comp])
  map_distTri ht := by
    refine ⟨?_, by dsimp [prodTriCat]; rw [D.id_comp]; exact ht⟩
    dsimp [prodTriCat]
    have h0 : C.DistTri (C.id C.zeroObj) (C.zero C.zeroObj C.zeroObj)
        (C.zero C.zeroObj (C.shift C.zeroObj)) := C.distTri_id C.zeroObj
    rw [C.zeroObj_to C.zeroObj (C.id C.zeroObj)] at h0
    rw [C.comp_zero]
    exact h0

private def prodRecollement (C D : TriangulatedCat.{u}) :
    Recollement C (prodTriCat C D) D where
  iL := fstFunctor C D
  i := inlFunctor C D
  iR := fstFunctor C D
  qL := inrFunctor C D
  q := sndFunctor C D
  qR := inrFunctor C D
  adj_iL_i :=
    { toRight := fun f => (f, D.zero _ D.zeroObj)
      toLeft := fun g => g.1
      left_inv := fun _ => rfl
      right_inv := fun g => Prod.ext rfl (D.zeroObj_to _ g.2).symm
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_i_iR :=
    { toRight := fun f => f.1
      toLeft := fun g => (g, D.zero D.zeroObj _)
      left_inv := fun f => Prod.ext rfl (D.zeroObj_from _ f.2).symm
      right_inv := fun _ => rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_qL_q :=
    { toRight := fun f => f.2
      toLeft := fun g => (C.zero C.zeroObj _, g)
      left_inv := fun f => Prod.ext (C.zeroObj_from _ f.1).symm rfl
      right_inv := fun _ => rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_q_qR :=
    { toRight := fun f => (C.zero _ C.zeroObj, f)
      toLeft := fun g => g.2
      left_inv := fun _ => rfl
      right_inv := fun g => Prod.ext (C.zeroObj_to _ g.1).symm rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  iL_i_iso X := isoRefl C X
  iR_i_iso X := isoRefl C X
  q_qL_iso Y := isoRefl D Y
  q_qR_iso Y := isoRefl D Y
  q_i_zero _ := isoRefl D D.zeroObj
  tri_qL_iL X :=
    ⟨(C.zero C.zeroObj X.1, D.id X.2),
     (C.id X.1, D.zero X.2 D.zeroObj),
     (C.zero X.1 (C.shift C.zeroObj), D.zero D.zeroObj (D.shift X.2)),
     ⟨distTri_zero_id C X.1, D.distTri_id X.2⟩⟩
  tri_iR_qR X :=
    ⟨(C.id X.1, D.zero D.zeroObj X.2),
     (C.zero X.1 C.zeroObj, D.id X.2),
     (C.zero C.zeroObj (C.shift X.1), D.zero X.2 (D.shift D.zeroObj)),
     ⟨C.distTri_id X.1, distTri_zero_id D X.2⟩⟩
  q_qR_counit_nat g := D.id_comp g
  iL_i_unit_nat g := C.id_comp g

private def prod3Recollement0_12 (K : TriangulatedCat.{u}) :
    Recollement K (prodTriCat (prodTriCat K K) K) (prodTriCat K K) where
  iL := compTriFunctor (fstFunctor K K) (fstFunctor (prodTriCat K K) K)
  i := compTriFunctor (inlFunctor (prodTriCat K K) K) (inlFunctor K K)
  iR := compTriFunctor (fstFunctor K K) (fstFunctor (prodTriCat K K) K)
  qL :=
    { obj := fun Y => ((K.zeroObj, Y.1), Y.2)
      map := fun g => ((K.zero K.zeroObj K.zeroObj, g.1), g.2)
      map_id := fun _ => Prod.ext (Prod.ext (K.zeroObj_to K.zeroObj _).symm rfl) rfl
      map_comp := fun _ _ => Prod.ext (Prod.ext (K.comp_zero _).symm rfl) rfl
      map_add := fun _ _ => Prod.ext (Prod.ext (K.zero_add _).symm rfl) rfl
      shiftIso := fun Y =>
        ⟨((K.zero K.zeroObj (K.shift K.zeroObj), K.id (K.shift Y.1)), K.id (K.shift Y.2)),
         ((K.zero (K.shift K.zeroObj) K.zeroObj, K.id (K.shift Y.1)), K.id (K.shift Y.2)),
         Prod.ext (Prod.ext ((K.zeroObj_to K.zeroObj _).trans (K.zeroObj_to K.zeroObj _).symm)
           (K.id_comp _)) (K.id_comp _),
         Prod.ext (Prod.ext (by
           change K.comp _ (K.zero _ _) = K.id (K.shift K.zeroObj)
           rw [K.comp_zero, ← K.shiftMap_id, K.zeroObj_to K.zeroObj (K.id K.zeroObj), shiftMap_zero K])
           (K.id_comp _)) (K.id_comp _)⟩
      shiftIso_nat := fun _ =>
        Prod.ext (Prod.ext (by dsimp [prodTriCat]; rw [K.comp_zero, K.zero_comp])
            (by dsimp [prodTriCat]; rw [K.comp_id, K.id_comp]))
          (by dsimp [prodTriCat]; rw [K.comp_id, K.id_comp])
      map_distTri := fun ht => by
        refine ⟨⟨?_, by dsimp [prodTriCat]; rw [K.id_comp]; exact ht.1⟩,
          by dsimp [prodTriCat]; rw [K.id_comp]; exact ht.2⟩
        dsimp [prodTriCat]
        have h0 := K.distTri_id K.zeroObj
        rw [K.zeroObj_to K.zeroObj (K.id K.zeroObj)] at h0
        rw [K.comp_zero]
        exact h0 }
  q :=
    { obj := fun X => (X.1.2, X.2)
      map := fun f => (f.1.2, f.2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_add := fun _ _ => rfl
      shiftIso := fun X => isoRefl (prodTriCat K K) (K.shift X.1.2, K.shift X.2)
      shiftIso_nat := fun f => Prod.ext (by change K.comp (K.shiftMap f.1.2) (K.id _) = K.comp (K.id _) (K.shiftMap f.1.2); rw [K.comp_id, K.id_comp]) (by change K.comp (K.shiftMap f.2) (K.id _) = K.comp (K.id _) (K.shiftMap f.2); rw [K.comp_id, K.id_comp])
      map_distTri := fun ht =>
        ⟨by change K.DistTri _ _ (K.comp (K.id _) _); rw [K.id_comp]; exact ht.1.2, by change K.DistTri _ _ (K.comp (K.id _) _); rw [K.id_comp]; exact ht.2⟩ }
  qR :=
    { obj := fun Y => ((K.zeroObj, Y.1), Y.2)
      map := fun g => ((K.zero K.zeroObj K.zeroObj, g.1), g.2)
      map_id := fun _ => Prod.ext (Prod.ext (K.zeroObj_to K.zeroObj _).symm rfl) rfl
      map_comp := fun _ _ => Prod.ext (Prod.ext (K.comp_zero _).symm rfl) rfl
      map_add := fun _ _ => Prod.ext (Prod.ext (K.zero_add _).symm rfl) rfl
      shiftIso := fun Y =>
        ⟨((K.zero K.zeroObj (K.shift K.zeroObj), K.id (K.shift Y.1)), K.id (K.shift Y.2)),
         ((K.zero (K.shift K.zeroObj) K.zeroObj, K.id (K.shift Y.1)), K.id (K.shift Y.2)),
         Prod.ext (Prod.ext ((K.zeroObj_to K.zeroObj _).trans (K.zeroObj_to K.zeroObj _).symm)
           (K.id_comp _)) (K.id_comp _),
         Prod.ext (Prod.ext (by
           change K.comp _ (K.zero _ _) = K.id (K.shift K.zeroObj)
           rw [K.comp_zero, ← K.shiftMap_id, K.zeroObj_to K.zeroObj (K.id K.zeroObj), shiftMap_zero K])
           (K.id_comp _)) (K.id_comp _)⟩
      shiftIso_nat := fun _ =>
        Prod.ext (Prod.ext (by dsimp [prodTriCat]; rw [K.comp_zero, K.zero_comp])
            (by dsimp [prodTriCat]; rw [K.comp_id, K.id_comp]))
          (by dsimp [prodTriCat]; rw [K.comp_id, K.id_comp])
      map_distTri := fun ht => by
        refine ⟨⟨?_, by dsimp [prodTriCat]; rw [K.id_comp]; exact ht.1⟩,
          by dsimp [prodTriCat]; rw [K.id_comp]; exact ht.2⟩
        dsimp [prodTriCat]
        have h0 := K.distTri_id K.zeroObj
        rw [K.zeroObj_to K.zeroObj (K.id K.zeroObj)] at h0
        rw [K.comp_zero]
        exact h0 }
  adj_iL_i :=
    { toRight := fun f => ((f, K.zero _ K.zeroObj), K.zero _ K.zeroObj)
      toLeft := fun g => g.1.1
      left_inv := fun _ => rfl
      right_inv := fun g =>
        Prod.ext (Prod.ext rfl (K.zeroObj_to _ g.1.2).symm) (K.zeroObj_to _ g.2).symm
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_i_iR :=
    { toRight := fun f => f.1.1
      toLeft := fun g => ((g, K.zero K.zeroObj _), K.zero K.zeroObj _)
      left_inv := fun f =>
        Prod.ext (Prod.ext rfl (K.zeroObj_from _ f.1.2).symm) (K.zeroObj_from _ f.2).symm
      right_inv := fun _ => rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_qL_q :=
    { toRight := fun f => (f.1.2, f.2)
      toLeft := fun g => ((K.zero K.zeroObj _, g.1), g.2)
      left_inv := fun f => Prod.ext (Prod.ext (K.zeroObj_from _ f.1.1).symm rfl) rfl
      right_inv := fun _ => rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  adj_q_qR :=
    { toRight := fun f => ((K.zero _ K.zeroObj, f.1), f.2)
      toLeft := fun g => (g.1.2, g.2)
      left_inv := fun _ => rfl
      right_inv := fun g => Prod.ext (Prod.ext (K.zeroObj_to _ g.1.1).symm rfl) rfl
      toRight_zero := fun _ _ => rfl
      toLeft_zero := fun _ _ => rfl }
  iL_i_iso X := isoRefl K X
  iR_i_iso X := isoRefl K X
  q_qL_iso Y := isoRefl (prodTriCat K K) Y
  q_qR_iso Y := isoRefl (prodTriCat K K) Y
  q_i_zero _ := isoRefl (prodTriCat K K) (K.zeroObj, K.zeroObj)
  tri_qL_iL X :=
    ⟨((K.zero K.zeroObj X.1.1, K.id X.1.2), K.id X.2),
     ((K.id X.1.1, K.zero X.1.2 K.zeroObj), K.zero X.2 K.zeroObj),
     ((K.zero X.1.1 (K.shift K.zeroObj), K.zero K.zeroObj (K.shift X.1.2)),
       K.zero K.zeroObj (K.shift X.2)),
     ⟨⟨distTri_zero_id K X.1.1, K.distTri_id X.1.2⟩, K.distTri_id X.2⟩⟩
  tri_iR_qR X :=
    ⟨((K.id X.1.1, K.zero K.zeroObj X.1.2), K.zero K.zeroObj X.2),
     ((K.zero X.1.1 K.zeroObj, K.id X.1.2), K.id X.2),
     ((K.zero K.zeroObj (K.shift X.1.1), K.zero X.1.2 (K.shift K.zeroObj)),
       K.zero X.2 (K.shift K.zeroObj)),
     ⟨⟨K.distTri_id X.1.1, distTri_zero_id K X.1.2⟩, distTri_zero_id K X.2⟩⟩
  q_qR_counit_nat g := Prod.ext (K.id_comp g.1) (K.id_comp g.2)
  iL_i_unit_nat g := K.id_comp g

private def prodCompatible3Recollement (K : TriangulatedCat.{u}) :
    Compatible3Recollement K K K (prodTriCat K K) (prodTriCat K K)
      (prodTriCat (prodTriCat K K) K) where
  r01 := prodRecollement K K
  r01_2 := prodRecollement (prodTriCat K K) K
  r12 := prodRecollement K K
  r0_12 := prod3Recollement0_12 K
  iso_0L X := isoRefl K X.1.1
  iso_0R X := isoRefl K X.1.1
  iso_1L X := isoRefl K X.1.2
  iso_1R X := isoRefl K X.1.2
  iso_2 X := isoRefl K X.2

end ProductRecollement

/-! ## Section 5: Concrete Homotopy Category K(Ab) on CochainComplex -/

section HomotopyCategory

/-! ### 5A: Abelian groups, chain maps, chain homotopy, shift, and unshift -/

private lemma ab_add_zero (A : AbGrp) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGrp) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGrp) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  apply ab_add_left_cancel A (a := A.zero)
  rw [ab_add_right_neg, A.zero_add]

private lemma ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private lemma ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg, A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc,
    ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private lemma ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private lemma ab_cancel_mid (A : AbGrp) (a b : A.carrier) :
    A.add (A.add a b) (A.neg a) = b := by
  rw [A.add_comm a b, A.add_assoc, ab_add_right_neg, ab_add_zero]

private lemma ab_add_four (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma ab_hom_zero {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel B (a := f A.zero)
  rw [ab_add_zero, ← h]

private lemma ab_hom_neg {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.carrier) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_add_left_cancel B (a := f x)
  rw [ab_add_right_neg, ← hf, ab_add_right_neg, ab_hom_zero f hf]

private def zeroAbGrp : AbGrp where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private abbrev prodAbGrp (A B : AbGrp) : AbGrp where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

private lemma complex_d_zero (X : CochainComplex) (n : Int) :
    X.d n (X.deg n).zero = (X.deg (n + 1)).zero :=
  ab_hom_zero (X.d n) (X.d_add n)

private lemma complex_d_neg (X : CochainComplex) (n : Int) (x : (X.deg n).carrier) :
    X.d n ((X.deg n).neg x) = (X.deg (n + 1)).neg (X.d n x) :=
  ab_hom_neg (X.d n) (X.d_add n) x

private def zeroComplex : CochainComplex where
  deg _ := zeroAbGrp
  d _ _ := PUnit.unit
  d_add _ _ _ := rfl
  d_comp_d _ _ := rfl

private def intComplex0 : CochainComplex where
  deg n := if n = 0 then intAbGrp else zeroAbGrp
  d n _ := (if n + 1 = 0 then intAbGrp else zeroAbGrp).zero
  d_add n _ _ := ((if n + 1 = 0 then intAbGrp else zeroAbGrp).zero_add _).symm
  d_comp_d _ _ := rfl

private structure ChainMap (X Y : CochainComplex) where
  f : ∀ n, (X.deg n).carrier → (Y.deg n).carrier
  f_add : ∀ n x y, f n ((X.deg n).add x y) = (Y.deg n).add (f n x) (f n y)
  comm : ∀ n x, Y.d n (f n x) = f (n + 1) (X.d n x)

private lemma cm_zero {X Y : CochainComplex} (g : ChainMap X Y) (n : Int) :
    g.f n (X.deg n).zero = (Y.deg n).zero :=
  ab_hom_zero (g.f n) (g.f_add n)

private lemma cm_neg {X Y : CochainComplex} (g : ChainMap X Y) (n : Int) (x : (X.deg n).carrier) :
    g.f n ((X.deg n).neg x) = (Y.deg n).neg (g.f n x) :=
  ab_hom_neg (g.f n) (g.f_add n) x

private def cmId (X : CochainComplex) : ChainMap X X where
  f _ x := x
  f_add _ _ _ := rfl
  comm _ _ := rfl

private def cmComp {X Y Z : CochainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) :
    ChainMap X Z where
  f n x := g.f n (f.f n x)
  f_add n x y := by rw [f.f_add, g.f_add]
  comm n x := by rw [g.comm, f.comm]

private def cmZero (X Y : CochainComplex) : ChainMap X Y where
  f n _ := (Y.deg n).zero
  f_add n _ _ := ((Y.deg n).zero_add _).symm
  comm n _ := complex_d_zero Y n

private def cmAdd {X Y : CochainComplex} (f g : ChainMap X Y) : ChainMap X Y where
  f n x := (Y.deg n).add (f.f n x) (g.f n x)
  f_add n x y := by rw [f.f_add, g.f_add, ab_add_four]
  comm n x := by rw [Y.d_add, f.comm, g.comm]

private def cmNeg {X Y : CochainComplex} (f : ChainMap X Y) : ChainMap X Y where
  f n x := (Y.deg n).neg (f.f n x)
  f_add n x y := by rw [f.f_add, ab_neg_add]
  comm n x := by rw [complex_d_neg, f.comm]

private lemma cm_ext {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ∀ n x, f.f n x = g.f n x) : f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

/-- Chain homotopy `f ~ g` indexed without Int subtraction casts:
    `s n : X^{n+1} -> Y^n` satisfying `f^{n+1} - g^{n+1} = d_Y^n ∘ s^n + s^{n+1} ∘ d_X^{n+1}`. -/
private def ChainHomotopy {X Y : CochainComplex} (f g : ChainMap X Y) : Prop :=
  ∃ s : ∀ n : Int, (X.deg (n + 1)).carrier → (Y.deg n).carrier,
    (∀ n x y, s n ((X.deg (n + 1)).add x y) = (Y.deg n).add (s n x) (s n y)) ∧
    ∀ n x,
      (Y.deg (n + 1)).add (f.f (n + 1) x) ((Y.deg (n + 1)).neg (g.f (n + 1) x)) =
      (Y.deg (n + 1)).add (Y.d n (s n x)) (s (n + 1) (X.d (n + 1) x))

private lemma ch_refl {X Y : CochainComplex} (f : ChainMap X Y) : ChainHomotopy f f :=
  ⟨fun n _ => (Y.deg n).zero, fun n _ _ => ((Y.deg n).zero_add _).symm, fun n x => by
    rw [ab_add_right_neg, complex_d_zero, (Y.deg (n + 1)).zero_add]⟩

private lemma ch_symm {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy g f := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => (Y.deg n).neg (s n x),
    fun n x y => by dsimp only; rw [hs_add, ab_neg_add], fun n x => ?_⟩
  dsimp only; rw [complex_d_neg, ← ab_neg_add, ← hs n x, ab_neg_add, ab_neg_neg, (Y.deg (n + 1)).add_comm]

private lemma ch_trans {X Y : CochainComplex} {f g h : ChainMap X Y}
    (h1 : ChainHomotopy f g) (h2 : ChainHomotopy g h) : ChainHomotopy f h := by
  obtain ⟨s1, hs1_add, hs1⟩ := h1
  obtain ⟨s2, hs2_add, hs2⟩ := h2
  refine ⟨fun n x => (Y.deg n).add (s1 n x) (s2 n x),
    fun n x y => by dsimp only; rw [hs1_add, hs2_add, ab_add_four], fun n x => ?_⟩
  dsimp only; rw [Y.d_add, ab_add_four, ← hs1 n x, ← hs2 n x]
  let A := Y.deg (n + 1)
  calc
    A.add (f.f (n + 1) x) (A.neg (h.f (n + 1) x))
      = A.add (f.f (n + 1) x) (A.add A.zero (A.neg (h.f (n + 1) x))) := by rw [A.zero_add]
    _ = A.add (f.f (n + 1) x)
          (A.add (A.add (A.neg (g.f (n + 1) x)) (g.f (n + 1) x)) (A.neg (h.f (n + 1) x))) := by
        rw [A.add_left_neg]
    _ = A.add (A.add (f.f (n + 1) x) (A.neg (g.f (n + 1) x)))
          (A.add (g.f (n + 1) x) (A.neg (h.f (n + 1) x))) := by
        rw [A.add_assoc, A.add_assoc]

private lemma ch_comp_left {X Y Z : CochainComplex} (g : ChainMap Y Z)
    {f1 f2 : ChainMap X Y} (h : ChainHomotopy f1 f2) :
    ChainHomotopy (cmComp g f1) (cmComp g f2) := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => g.f n (s n x),
    fun n x y => by dsimp only; rw [hs_add, g.f_add], fun n x => ?_⟩
  change (Z.deg (n + 1)).add (g.f (n + 1) (f1.f (n + 1) x))
      ((Z.deg (n + 1)).neg (g.f (n + 1) (f2.f (n + 1) x))) = _
  rw [g.comm, ← g.f_add, ← hs n x, g.f_add, cm_neg]

private lemma ch_comp_right {X Y Z : CochainComplex} {g1 g2 : ChainMap Y Z}
    (h : ChainHomotopy g1 g2) (f : ChainMap X Y) :
    ChainHomotopy (cmComp g1 f) (cmComp g2 f) := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => s n (f.f (n + 1) x),
    fun n x y => by dsimp only; rw [f.f_add, hs_add], fun n x => ?_⟩
  change (Z.deg (n + 1)).add (g1.f (n + 1) (f.f (n + 1) x))
      ((Z.deg (n + 1)).neg (g2.f (n + 1) (f.f (n + 1) x))) = _
  dsimp only; rw [← f.comm, ← hs n (f.f (n + 1) x)]

private lemma ch_add {X Y : CochainComplex} {f1 f2 g1 g2 : ChainMap X Y}
    (hf : ChainHomotopy f1 f2) (hg : ChainHomotopy g1 g2) :
    ChainHomotopy (cmAdd f1 g1) (cmAdd f2 g2) := by
  obtain ⟨sf, hsf_add, hsf⟩ := hf
  obtain ⟨sg, hsg_add, hsg⟩ := hg
  refine ⟨fun n x => (Y.deg n).add (sf n x) (sg n x),
    fun n x y => by dsimp only; rw [hsf_add, hsg_add, ab_add_four], fun n x => ?_⟩
  change (Y.deg (n + 1)).add ((Y.deg (n + 1)).add (f1.f (n + 1) x) (g1.f (n + 1) x))
      ((Y.deg (n + 1)).neg ((Y.deg (n + 1)).add (f2.f (n + 1) x) (g2.f (n + 1) x))) = _
  dsimp only; rw [ab_neg_add, ab_add_four, hsf, hsg, Y.d_add, ab_add_four]

private lemma ch_neg {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy (cmNeg f) (cmNeg g) := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => (Y.deg n).neg (s n x),
    fun n x y => by dsimp only; rw [hs_add, ab_neg_add], fun n x => ?_⟩
  change (Y.deg (n + 1)).add ((Y.deg (n + 1)).neg (f.f (n + 1) x))
      ((Y.deg (n + 1)).neg ((Y.deg (n + 1)).neg (g.f (n + 1) x))) = _
  dsimp only; rw [← ab_neg_add, hs n x, ab_neg_add, complex_d_neg]

private def KHom0 (X Y : CochainComplex) : Type := Quot (@ChainHomotopy X Y)

private def mkK {X Y : CochainComplex} (f : ChainMap X Y) : KHom0 X Y := Quot.mk _ f

private lemma mkK_eq {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) : mkK f = mkK g := Quot.sound h

private lemma ch_of_mkK_eq {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : mkK f = mkK g) : ChainHomotopy f g := by
  have heqv : Equivalence (@ChainHomotopy X Y) :=
    ⟨@ch_refl X Y, @ch_symm X Y, @ch_trans X Y⟩
  exact Quotient.exact (s := ⟨@ChainHomotopy X Y, heqv⟩) h

private def kId (X : CochainComplex) : KHom0 X X := mkK (cmId X)

private def kZero (X Y : CochainComplex) : KHom0 X Y := mkK (cmZero X Y)

private def kComp {X Y Z : CochainComplex} (g : KHom0 Y Z) (f : KHom0 X Y) : KHom0 X Z :=
  Quot.lift (fun g' => Quot.lift (fun f' => mkK (cmComp g' f'))
      (fun _ _ h => mkK_eq (ch_comp_left g' h)) f)
    (fun _ _ h => Quot.inductionOn f (fun f' => mkK_eq (ch_comp_right h f'))) g

private def kAdd {X Y : CochainComplex} (f g : KHom0 X Y) : KHom0 X Y :=
  Quot.lift (fun f' => Quot.lift (fun g' => mkK (cmAdd f' g'))
      (fun _ _ h => mkK_eq (ch_add (ch_refl f') h)) g)
    (fun _ _ h => Quot.inductionOn g (fun g' => mkK_eq (ch_add h (ch_refl g')))) f

private def kNeg {X Y : CochainComplex} : KHom0 X Y → KHom0 X Y :=
  Quot.lift (fun f => mkK (cmNeg f)) (fun _ _ h => mkK_eq (ch_neg h))

private lemma kComp_mk {X Y Z : CochainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) :
    kComp (mkK g) (mkK f) = mkK (cmComp g f) := rfl

private lemma kAdd_mk {X Y : CochainComplex} (f g : ChainMap X Y) :
    kAdd (mkK f) (mkK g) = mkK (cmAdd f g) := rfl

private lemma kNeg_mk {X Y : CochainComplex} (f : ChainMap X Y) :
    kNeg (mkK f) = mkK (cmNeg f) := rfl

private lemma k_id_comp {X Y} (f : KHom0 X Y) : kComp (kId Y) f = f :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_comp_id {X Y} (f : KHom0 X Y) : kComp f (kId X) = f :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_comp_assoc {W X Y Z} (h : KHom0 Y Z) (g : KHom0 X Y) (f : KHom0 W X) :
    kComp (kComp h g) f = kComp h (kComp g f) :=
  Quot.inductionOn h fun _ => Quot.inductionOn g fun _ => Quot.inductionOn f fun _ =>
    congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_add_assoc {X Y} (f g h : KHom0 X Y) :
    kAdd (kAdd f g) h = kAdd f (kAdd g h) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => Quot.inductionOn h fun _ =>
    congrArg mkK (cm_ext fun n _ => (Y.deg n).add_assoc _ _ _)

private lemma k_zero_add {X Y} (f : KHom0 X Y) : kAdd (kZero X Y) f = f :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun n _ => (Y.deg n).zero_add _)

private lemma k_add_left_neg {X Y} (f : KHom0 X Y) : kAdd (kNeg f) f = kZero X Y :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun n _ => (Y.deg n).add_left_neg _)

private lemma k_add_comm {X Y} (f g : KHom0 X Y) : kAdd f g = kAdd g f :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ =>
    congrArg mkK (cm_ext fun n _ => (Y.deg n).add_comm _ _)

private lemma k_comp_zero {X Y Z} (g : KHom0 Y Z) : kComp g (kZero X Y) = kZero X Z :=
  Quot.inductionOn g fun g => congrArg mkK (cm_ext fun n _ => cm_zero g n)

private lemma k_zero_comp {X Y Z} (f : KHom0 X Y) : kComp (kZero Y Z) f = kZero X Z :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_comp_add {X Y Z} (g : KHom0 Y Z) (f1 f2 : KHom0 X Y) :
    kComp g (kAdd f1 f2) = kAdd (kComp g f1) (kComp g f2) :=
  Quot.inductionOn g fun g => Quot.inductionOn f1 fun _ => Quot.inductionOn f2 fun _ =>
    congrArg mkK (cm_ext fun n _ => g.f_add n _ _)

private lemma k_add_comp {X Y Z} (g1 g2 : KHom0 Y Z) (f : KHom0 X Y) :
    kComp (kAdd g1 g2) f = kAdd (kComp g1 f) (kComp g2 f) :=
  Quot.inductionOn g1 fun _ => Quot.inductionOn g2 fun _ => Quot.inductionOn f fun _ =>
    congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_zeroObj_from (X : CochainComplex) (f : KHom0 zeroComplex X) :
    f = kZero zeroComplex X :=
  Quot.inductionOn f fun f => congrArg mkK (cm_ext fun n x => by
    cases x
    exact cm_zero f n)

private lemma k_zeroObj_to (X : CochainComplex) (f : KHom0 X zeroComplex) :
    f = kZero X zeroComplex :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

/-! Shift and unshift on cochain complexes -/

private abbrev shiftComplex (X : CochainComplex) : CochainComplex where
  deg n := X.deg (n + 1)
  d n x := (X.deg (n + 1 + 1)).neg (X.d (n + 1) x)
  d_add n x y := by rw [X.d_add, ab_neg_add]
  d_comp_d n x := by rw [complex_d_neg, X.d_comp_d, ab_neg_zero, ab_neg_zero]

private def cmShift {X Y : CochainComplex} (f : ChainMap X Y) :
    ChainMap (shiftComplex X) (shiftComplex Y) where
  f n x := f.f (n + 1) x
  f_add n x y := f.f_add (n + 1) x y
  comm n x := by
    change (Y.deg (n + 1 + 1)).neg (Y.d (n + 1) (f.f (n + 1) x)) =
      f.f (n + 1 + 1) ((X.deg (n + 1 + 1)).neg (X.d (n + 1) x))
    rw [cm_neg, f.comm]

private lemma ch_shift {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy (cmShift f) (cmShift g) := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => (Y.deg (n + 1)).neg (s (n + 1) x),
    fun n x y => by dsimp only; rw [hs_add, ab_neg_add], fun n x => ?_⟩
  change (Y.deg (n + 1 + 1)).add (f.f (n + 1 + 1) x) ((Y.deg (n + 1 + 1)).neg (g.f (n + 1 + 1) x)) =
    (Y.deg (n + 1 + 1)).add
      ((Y.deg (n + 1 + 1)).neg (Y.d (n + 1) ((Y.deg (n + 1)).neg (s (n + 1) x))))
      ((Y.deg (n + 1 + 1)).neg (s (n + 1 + 1) ((X.deg (n + 1 + 1 + 1)).neg (X.d (n + 1 + 1) x))))
  rw [complex_d_neg, ab_neg_neg, ab_hom_neg (s (n + 1 + 1)) (hs_add (n + 1 + 1)), ab_neg_neg]
  exact hs (n + 1) x

private def kShift {X Y : CochainComplex} :
    KHom0 X Y → KHom0 (shiftComplex X) (shiftComplex Y) :=
  Quot.lift (fun f => mkK (cmShift f)) (fun _ _ h => mkK_eq (ch_shift h))

private def degCast (X : CochainComplex) {m n : Int} (h : m = n) :
    (X.deg m).carrier → (X.deg n).carrier :=
  h ▸ fun x => x

private lemma degCast_add (X : CochainComplex) {m n : Int} (h : m = n)
    (x y : (X.deg m).carrier) :
    degCast X h ((X.deg m).add x y) = (X.deg n).add (degCast X h x) (degCast X h y) := by
  subst h; rfl

private lemma degCast_neg (X : CochainComplex) {m n : Int} (h : m = n)
    (x : (X.deg m).carrier) :
    degCast X h ((X.deg m).neg x) = (X.deg n).neg (degCast X h x) := by
  subst h; rfl

private lemma degCast_zero (X : CochainComplex) {m n : Int} (h : m = n) :
    degCast X h (X.deg m).zero = (X.deg n).zero := by
  subst h; rfl

private lemma degCast_comp (X : CochainComplex) {a b c : Int} (h1 : a = b) (h2 : b = c)
    (x : (X.deg a).carrier) :
    degCast X h2 (degCast X h1 x) = degCast X (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma degCast_rfl (X : CochainComplex) {a : Int} (h : a = a) (x : (X.deg a).carrier) :
    degCast X h x = x := rfl

private lemma degCast_d (X : CochainComplex) {m n : Int} (h : m = n) (x : (X.deg m).carrier) :
    X.d n (degCast X h x) = degCast X (congrArg (· + 1) h) (X.d m x) := by
  subst h; rfl

private lemma degCast_cm {X Y : CochainComplex} (f : ChainMap X Y) {m n : Int} (h : m = n)
    (x : (X.deg m).carrier) :
    f.f n (degCast X h x) = degCast Y h (f.f m x) := by
  subst h; rfl

private lemma int_sub_add_one (n : Int) : n - 1 + 1 = n := Int.sub_add_cancel n 1
private lemma int_add_sub_one (n : Int) : n + 1 - 1 = n := Int.add_sub_cancel n 1
private lemma int_sub_one_add (n : Int) : n - 1 + 1 = n + 1 - 1 := by
  rw [int_sub_add_one, int_add_sub_one]

private abbrev unshiftComplex (X : CochainComplex) : CochainComplex where
  deg n := X.deg (n - 1)
  d n x := degCast X (int_sub_one_add n) ((X.deg (n - 1 + 1)).neg (X.d (n - 1) x))
  d_add n x y := by rw [X.d_add, ab_neg_add, degCast_add]
  d_comp_d n x := by
    rw [degCast_d, degCast_neg, complex_d_neg, degCast_neg, degCast_neg,
      ab_neg_neg, degCast_comp, X.d_comp_d, degCast_zero]

private def cmUnshift {X Y : CochainComplex} (f : ChainMap X Y) :
    ChainMap (unshiftComplex X) (unshiftComplex Y) where
  f n x := f.f (n - 1) x
  f_add n x y := f.f_add (n - 1) x y
  comm n x := by
    change degCast Y (int_sub_one_add n) ((Y.deg (n - 1 + 1)).neg (Y.d (n - 1) (f.f (n - 1) x))) =
      f.f (n + 1 - 1) (degCast X (int_sub_one_add n) ((X.deg (n - 1 + 1)).neg (X.d (n - 1) x)))
    rw [degCast_cm, cm_neg, f.comm]

private lemma ch_unshift {X Y : CochainComplex} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) : ChainHomotopy (cmUnshift f) (cmUnshift g) := by
  obtain ⟨s, hs_add, hs⟩ := h
  refine ⟨fun n x => (Y.deg (n - 1)).neg (s (n - 1) (degCast X (int_sub_one_add n).symm x)),
    fun n x y => by dsimp only; rw [degCast_add, hs_add, ab_neg_add], fun n x => ?_⟩
  have hx := hs (n - 1) (degCast X (int_sub_one_add n).symm x)
  have h1 := congrArg (degCast Y (int_sub_one_add n)) hx
  rw [degCast_add, degCast_neg, ← degCast_cm f, ← degCast_cm g, degCast_comp, degCast_rfl,
    degCast_add] at h1
  dsimp only [unshiftComplex, cmUnshift]
  rw [h1]
  congr 1
  · rw [complex_d_neg, ab_neg_neg]
  · rw [degCast_comp, degCast_rfl, ab_hom_neg (s (n + 1 - 1)) (hs_add (n + 1 - 1)), ab_neg_neg]
    have hcast : ∀ {a b : Int} (he : a = b) (z : (X.deg a).carrier),
        degCast Y he (s a (X.d a z)) = s b (X.d b (degCast X he z)) := by
      intro a b he z; subst he; rfl
    rw [hcast (int_sub_one_add n), degCast_comp, degCast_rfl]

private def kUnshift {X Y : CochainComplex} :
    KHom0 X Y → KHom0 (unshiftComplex X) (unshiftComplex Y) :=
  Quot.lift (fun f => mkK (cmUnshift f)) (fun _ _ h => mkK_eq (ch_unshift h))

private def cmShiftUnshift (X : CochainComplex) :
    ChainMap (shiftComplex (unshiftComplex X)) X where
  f n x := degCast X (int_add_sub_one n) x
  f_add n x y := degCast_add X _ x y
  comm n x := by
    change X.d n (degCast X (int_add_sub_one n) x) =
      degCast X (int_add_sub_one (n + 1))
        ((X.deg (n + 1 + 1 - 1)).neg (degCast X (int_sub_one_add (n + 1))
          ((X.deg (n + 1 - 1 + 1)).neg (X.d (n + 1 - 1) x))))
    rw [degCast_neg, degCast_comp, degCast_neg, ab_neg_neg, degCast_d]

private def cmShiftUnshiftInv (X : CochainComplex) :
    ChainMap X (shiftComplex (unshiftComplex X)) where
  f n x := degCast X (int_add_sub_one n).symm x
  f_add n x y := degCast_add X _ x y
  comm n x := by
    dsimp only [shiftComplex, unshiftComplex]
    rw [degCast_d, degCast_neg, degCast_comp, ab_neg_neg]

private lemma degCast_shift (X : CochainComplex) {m n : Int} (h : m = n)
    (x : (X.deg (m + 1)).carrier) :
    degCast (shiftComplex X) h x = degCast X (congrArg (· + 1) h) x := by
  subst h; rfl

private def cmUnshiftShift (X : CochainComplex) :
    ChainMap (unshiftComplex (shiftComplex X)) X where
  f n x := degCast X (int_sub_add_one n) x
  f_add n x y := degCast_add X _ x y
  comm n x := by
    change X.d n (degCast X (int_sub_add_one n) x) =
      degCast X (int_sub_add_one (n + 1)) (degCast (shiftComplex X) (int_sub_one_add n)
        ((X.deg (n - 1 + 1 + 1)).neg ((X.deg (n - 1 + 1 + 1)).neg (X.d (n - 1 + 1) x))))
    rw [ab_neg_neg, degCast_shift, degCast_comp, degCast_d]

private def cmUnshiftShiftInv (X : CochainComplex) :
    ChainMap X (unshiftComplex (shiftComplex X)) where
  f n x := degCast X (int_sub_add_one n).symm x
  f_add n x y := degCast_add X _ x y
  comm n x := by
    change degCast (shiftComplex X) (int_sub_one_add n)
        ((X.deg (n - 1 + 1 + 1)).neg ((X.deg (n - 1 + 1 + 1)).neg
          (X.d (n - 1 + 1) (degCast X (int_sub_add_one n).symm x)))) =
      degCast X (int_sub_add_one (n + 1)).symm (X.d n x)
    rw [ab_neg_neg, degCast_shift, degCast_d, degCast_comp]


/-! ### 5B: Mapping cones, distinguished triangles, and Verdier axioms TR1-TR4 -/

private structure KIso0 (X Y : CochainComplex) where
  toHom : KHom0 X Y
  invHom : KHom0 Y X
  inv_to : kComp invHom toHom = kId X
  to_inv : kComp toHom invHom = kId Y

private def kIsoRefl (X : CochainComplex) : KIso0 X X :=
  ⟨kId X, kId X, k_id_comp _, k_id_comp _⟩

private def kIsoSymm {X Y : CochainComplex} (e : KIso0 X Y) : KIso0 Y X :=
  ⟨e.invHom, e.toHom, e.to_inv, e.inv_to⟩

private def kIsoTrans {X Y Z : CochainComplex} (e1 : KIso0 X Y) (e2 : KIso0 Y Z) : KIso0 X Z where
  toHom := kComp e2.toHom e1.toHom
  invHom := kComp e1.invHom e2.invHom
  inv_to := by rw [k_comp_assoc, ← k_comp_assoc e2.invHom e2.toHom, e2.inv_to, k_id_comp, e1.inv_to]
  to_inv := by rw [k_comp_assoc, ← k_comp_assoc e1.toHom e1.invHom, e1.to_inv, k_id_comp, e2.to_inv]

private lemma k_shift_id (X : CochainComplex) : kShift (kId X) = kId (shiftComplex X) :=
  congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_shift_comp {X Y Z} (g : KHom0 Y Z) (f : KHom0 X Y) :
    kShift (kComp g f) = kComp (kShift g) (kShift f) :=
  Quot.inductionOn g fun _ => Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_shift_add {X Y} (f g : KHom0 X Y) :
    kShift (kAdd f g) = kAdd (kShift f) (kShift g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_shift_neg {X Y} (f : KHom0 X Y) :
    kShift (kNeg f) = kNeg (kShift f) :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_unshift_id (X : CochainComplex) : kUnshift (kId X) = kId (unshiftComplex X) :=
  congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_unshift_comp {X Y Z} (g : KHom0 Y Z) (f : KHom0 X Y) :
    kUnshift (kComp g f) = kComp (kUnshift g) (kUnshift f) :=
  Quot.inductionOn g fun _ => Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_unshift_add {X Y} (f g : KHom0 X Y) :
    kUnshift (kAdd f g) = kAdd (kUnshift f) (kUnshift g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_unshift_neg {X Y} (f : KHom0 X Y) :
    kUnshift (kNeg f) = kNeg (kUnshift f) :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_neg_comp {X Y Z} (g : KHom0 Y Z) (f : KHom0 X Y) :
    kComp (kNeg g) f = kNeg (kComp g f) :=
  Quot.inductionOn g fun _ => Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun _ _ => rfl)

private lemma k_comp_neg {X Y Z} (g : KHom0 Y Z) (f : KHom0 X Y) :
    kComp g (kNeg f) = kNeg (kComp g f) :=
  Quot.inductionOn g fun g => Quot.inductionOn f fun _ =>
    congrArg mkK (cm_ext fun n _ => cm_neg g n _)

private lemma k_neg_neg {X Y} (f : KHom0 X Y) : kNeg (kNeg f) = f :=
  Quot.inductionOn f fun _ => congrArg mkK (cm_ext fun n _ => ab_neg_neg (Y.deg n) _)

private def kIsoShift {X Y : CochainComplex} (e : KIso0 X Y) :
    KIso0 (shiftComplex X) (shiftComplex Y) where
  toHom := kShift e.toHom
  invHom := kShift e.invHom
  inv_to := by rw [← k_shift_comp, e.inv_to, k_shift_id]
  to_inv := by rw [← k_shift_comp, e.to_inv, k_shift_id]

private def kIsoUnshift {X Y : CochainComplex} (e : KIso0 X Y) :
    KIso0 (unshiftComplex X) (unshiftComplex Y) where
  toHom := kUnshift e.toHom
  invHom := kUnshift e.invHom
  inv_to := by rw [← k_unshift_comp, e.inv_to, k_unshift_id]
  to_inv := by rw [← k_unshift_comp, e.to_inv, k_unshift_id]

private def kIsoShiftUnshift (X : CochainComplex) :
    KIso0 (shiftComplex (unshiftComplex X)) X where
  toHom := mkK (cmShiftUnshift X)
  invHom := mkK (cmShiftUnshiftInv X)
  inv_to := congrArg mkK (cm_ext fun _ _ => by dsimp [cmComp, cmShiftUnshift, cmShiftUnshiftInv]; rw [degCast_comp, degCast_rfl]; rfl)
  to_inv := congrArg mkK (cm_ext fun _ _ => by dsimp [cmComp, cmShiftUnshift, cmShiftUnshiftInv]; rw [degCast_comp, degCast_rfl]; rfl)

private def kIsoUnshiftShift (X : CochainComplex) :
    KIso0 (unshiftComplex (shiftComplex X)) X where
  toHom := mkK (cmUnshiftShift X)
  invHom := mkK (cmUnshiftShiftInv X)
  inv_to := congrArg mkK (cm_ext fun _ _ => by dsimp [cmComp, cmUnshiftShift, cmUnshiftShiftInv]; rw [degCast_comp, degCast_rfl]; rfl)
  to_inv := congrArg mkK (cm_ext fun _ _ => by dsimp [cmComp, cmUnshiftShift, cmUnshiftShiftInv]; rw [degCast_comp, degCast_rfl]; rfl)

private lemma k_shiftUnshift_nat {X Y : CochainComplex} (f : KHom0 X Y) :
    kComp f (mkK (cmShiftUnshift X)) =
      kComp (mkK (cmShiftUnshift Y)) (kShift (kUnshift f)) :=
  Quot.inductionOn f fun f => congrArg mkK (cm_ext fun n x => by
    dsimp [cmComp, cmShiftUnshift, cmShift, cmUnshift]
    exact degCast_cm f _ x)

private lemma k_unshiftShift_nat {X Y : CochainComplex} (f : KHom0 X Y) :
    kComp f (mkK (cmUnshiftShift X)) =
      kComp (mkK (cmUnshiftShift Y)) (kUnshift (kShift f)) :=
  Quot.inductionOn f fun f => congrArg mkK (cm_ext fun n x => by
    dsimp [cmComp, cmUnshiftShift, cmShift, cmUnshift]
    exact degCast_cm f _ x)

private abbrev coneComplex {X Y : CochainComplex} (f : ChainMap X Y) : CochainComplex where
  deg n := prodAbGrp (X.deg (n + 1)) (Y.deg n)
  d n p := ((X.deg (n + 1 + 1)).neg (X.d (n + 1) p.1),
            (Y.deg (n + 1)).add (f.f (n + 1) p.1) (Y.d n p.2))
  d_add n p q := Prod.ext
    (by rw [X.d_add, ab_neg_add])
    (by rw [f.f_add, Y.d_add, ab_add_four])
  d_comp_d n p := Prod.ext
    (by rw [complex_d_neg, X.d_comp_d, ab_neg_zero, ab_neg_zero])
    (by rw [cm_neg, Y.d_add, f.comm, Y.d_comp_d, ab_add_zero, (Y.deg (n + 1 + 1)).add_left_neg])

private def coneIn {X Y : CochainComplex} (f : ChainMap X Y) :
    ChainMap Y (coneComplex f) where
  f n y := ((X.deg (n + 1)).zero, y)
  f_add n y1 y2 := Prod.ext ((X.deg (n + 1)).zero_add _).symm rfl
  comm n y := Prod.ext
    (by dsimp only [coneComplex]; rw [complex_d_zero, ab_neg_zero])
    (by dsimp only [coneComplex]; rw [cm_zero, (Y.deg (n + 1)).zero_add])

private def coneOut {X Y : CochainComplex} (f : ChainMap X Y) :
    ChainMap (coneComplex f) (shiftComplex X) where
  f _ p := p.1
  f_add _ _ _ := rfl
  comm _ _ := rfl

private def KDistTri {X Y Z : CochainComplex}
    (u : KHom0 X Y) (v : KHom0 Y Z) (w : KHom0 Z (shiftComplex X)) : Prop :=
  ∃ (A B : CochainComplex) (f : ChainMap A B)
    (a : KIso0 A X) (b : KIso0 B Y) (c : KIso0 (coneComplex f) Z),
    kComp b.toHom (mkK f) = kComp u a.toHom ∧
    kComp c.toHom (mkK (coneIn f)) = kComp v b.toHom ∧
    kComp (kShift a.toHom) (mkK (coneOut f)) = kComp w c.toHom

private lemma kDistTri_std {X Y : CochainComplex} (f : ChainMap X Y) :
    KDistTri (mkK f) (mkK (coneIn f)) (mkK (coneOut f)) :=
  ⟨X, Y, f, kIsoRefl X, kIsoRefl Y, kIsoRefl (coneComplex f),
    by dsimp [kIsoRefl]; rw [k_id_comp, k_comp_id],
    by dsimp [kIsoRefl]; rw [k_id_comp, k_comp_id],
    by dsimp [kIsoRefl]; rw [k_shift_id, k_id_comp, k_comp_id]⟩

private lemma kDistTri_iso {X Y Z X' Y' Z' : CochainComplex}
    {u : KHom0 X Y} {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)}
    {u' : KHom0 X' Y'} {v' : KHom0 Y' Z'} {w' : KHom0 Z' (shiftComplex X')}
    (a : KIso0 X X') (b : KIso0 Y Y') (c : KIso0 Z Z')
    (hbu : kComp b.toHom u = kComp u' a.toHom)
    (hcv : kComp c.toHom v = kComp v' b.toHom)
    (hcw : kComp (kShift a.toHom) w = kComp w' c.toHom)
    (ht : KDistTri u v w) : KDistTri u' v' w' := by
  obtain ⟨A, B, f, a0, b0, c0, h1, h2, h3⟩ := ht
  refine ⟨A, B, f, kIsoTrans a0 a, kIsoTrans b0 b, kIsoTrans c0 c, ?_, ?_, ?_⟩
  · dsimp [kIsoTrans]
    rw [k_comp_assoc, h1, ← k_comp_assoc, hbu, k_comp_assoc]
  · dsimp [kIsoTrans]
    rw [k_comp_assoc, h2, ← k_comp_assoc, hcv, k_comp_assoc]
  · dsimp [kIsoTrans]
    rw [k_shift_comp, k_comp_assoc, h3, ← k_comp_assoc, hcw, k_comp_assoc]

private lemma kDistTri_id (X : CochainComplex) :
    KDistTri (kId X) (kZero X zeroComplex) (kZero zeroComplex (shiftComplex X)) := by
  have hc0 : ChainHomotopy (cmId (coneComplex (cmId X))) (cmZero (coneComplex (cmId X)) (coneComplex (cmId X))) := by
    refine ⟨fun n p => (p.2, (X.deg n).zero),
      fun n p q => Prod.ext rfl ((X.deg n).zero_add _).symm, fun n p => ?_⟩
    dsimp only [cmId, cmZero, coneComplex, prodAbGrp]
    rw [ab_neg_zero, ab_add_zero, ab_neg_zero, ab_add_zero]
    refine Prod.ext ?_ ?_
    · rw [(X.deg (n + 1 + 1)).add_comm, (X.deg (n + 1 + 1)).add_assoc,
        ab_add_right_neg, ab_add_zero]
    · rw [complex_d_zero, ab_add_zero, ab_add_zero]
  let eC : KIso0 (coneComplex (cmId X)) zeroComplex :=
    ⟨kZero _ _, kZero _ _,
      by rw [k_comp_zero]; exact (mkK_eq hc0).symm,
      (k_zeroObj_to _ _).trans (k_zeroObj_to _ _).symm⟩
  exact kDistTri_iso (kIsoRefl X) (kIsoRefl X) eC
    (by dsimp [kIsoRefl]; rw [k_id_comp, k_comp_id]; rfl)
    ((k_zeroObj_to _ _).trans (k_zeroObj_to _ _).symm)
    (by
      dsimp [kIsoRefl, eC]
      rw [k_shift_id, k_id_comp, k_zero_comp]
      have h0 : mkK (coneOut (cmId X)) = kComp (mkK (coneOut (cmId X))) (kId (coneComplex (cmId X))) :=
        (k_comp_id _).symm
      rw [h0, show kId (coneComplex (cmId X)) = kZero _ _ from mkK_eq hc0, k_comp_zero])
    (kDistTri_std (cmId X))

private lemma kDistTri_cone {X Y : CochainComplex} (u : KHom0 X Y) :
    ∃ (Z : CochainComplex) (v : KHom0 Y Z) (w : KHom0 Z (shiftComplex X)), KDistTri u v w :=
  Quot.inductionOn u fun f => ⟨coneComplex f, mkK (coneIn f), mkK (coneOut f), kDistTri_std f⟩

/-- TR3 morphism on standard mapping cones from a homotopy-commutative square `b ∘ f ~ f' ∘ a`. -/
private def cmConeMorph {X Y X' Y' : CochainComplex}
    {f : ChainMap X Y} {f' : ChainMap X' Y'}
    (a : ChainMap X X') (b : ChainMap Y Y')
    (s : ∀ n : Int, (X.deg (n + 1)).carrier → (Y'.deg n).carrier)
    (hs_add : ∀ n x y, s n ((X.deg (n + 1)).add x y) = (Y'.deg n).add (s n x) (s n y))
    (hs : ∀ n x,
      (Y'.deg (n + 1)).add (b.f (n + 1) (f.f (n + 1) x))
        ((Y'.deg (n + 1)).neg (f'.f (n + 1) (a.f (n + 1) x))) =
      (Y'.deg (n + 1)).add (Y'.d n (s n x)) (s (n + 1) (X.d (n + 1) x))) :
    ChainMap (coneComplex f) (coneComplex f') where
  f n p := (a.f (n + 1) p.1, (Y'.deg n).add (b.f n p.2) (s n p.1))
  f_add n p q := Prod.ext (a.f_add (n + 1) p.1 q.1)
    (by rw [b.f_add, hs_add, ab_add_four])
  comm n p := Prod.ext
    (by dsimp only [coneComplex]; rw [cm_neg, a.comm])
    (by
      let A := Y'.deg (n + 1)
      have hsq := hs n p.1
      have h1 : A.add (f'.f (n + 1) (a.f (n + 1) p.1)) (A.add (Y'.d n (s n p.1)) (s (n + 1) (X.d (n + 1) p.1))) =
          b.f (n + 1) (f.f (n + 1) p.1) := by
        rw [← hsq, A.add_comm (b.f (n + 1) (f.f (n + 1) p.1)), ← A.add_assoc,
          ab_add_right_neg, A.zero_add]
      have h2 : A.add (f'.f (n + 1) (a.f (n + 1) p.1)) (Y'.d n (s n p.1)) =
          A.add (b.f (n + 1) (f.f (n + 1) p.1)) (A.neg (s (n + 1) (X.d (n + 1) p.1))) := by
        apply ab_add_left_cancel A (a := s (n + 1) (X.d (n + 1) p.1))
        rw [A.add_comm (s (n + 1) _), A.add_assoc, h1, A.add_comm (s (n + 1) _),
          A.add_assoc, A.add_left_neg, ab_add_zero]
      dsimp only [coneComplex, prodAbGrp]
      rw [Y'.d_add, b.comm, b.f_add, ab_hom_neg (s (n + 1)) (hs_add (n + 1)),
        ← A.add_assoc (f'.f (n + 1) (a.f (n + 1) p.1)),
        A.add_comm (f'.f (n + 1) (a.f (n + 1) p.1)) (b.f (n + 1) (Y.d n p.2)),
        A.add_assoc (b.f (n + 1) (Y.d n p.2)), h2,
        A.add_comm (b.f (n + 1) (Y.d n p.2)), A.add_assoc,
        A.add_comm (A.neg (s (n + 1) (X.d (n + 1) p.1))), ← A.add_assoc])

private lemma kDistTri_morph_std {X Y X' Y' : CochainComplex}
    {f : ChainMap X Y} {f' : ChainMap X' Y'}
    (a : KHom0 X X') (b : KHom0 Y Y') :
    kComp b (mkK f) = kComp (mkK f') a →
    ∃ c : KHom0 (coneComplex f) (coneComplex f'),
      kComp c (mkK (coneIn f)) = kComp (mkK (coneIn f')) b ∧
      kComp (kShift a) (mkK (coneOut f)) = kComp (mkK (coneOut f')) c :=
  Quot.inductionOn a fun a => Quot.inductionOn b fun b hbf => by
    obtain ⟨s, hs_add, hs⟩ := ch_of_mkK_eq hbf
    let c := cmConeMorph a b s hs_add hs
    refine ⟨mkK c, ?_, ?_⟩
    · exact congrArg mkK (cm_ext fun n y => Prod.ext (cm_zero a (n + 1))
        (by dsimp [cmComp, c, cmConeMorph, coneIn]; rw [ab_hom_zero (s n) (hs_add n), ab_add_zero]))
    · exact congrArg mkK (cm_ext fun _ _ => rfl)

private lemma kDistTri_morph {X Y Z X' Y' Z' : CochainComplex}
    {u : KHom0 X Y} {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)}
    {u' : KHom0 X' Y'} {v' : KHom0 Y' Z'} {w' : KHom0 Z' (shiftComplex X')}
    (a : KHom0 X X') (b : KHom0 Y Y')
    (ht : KDistTri u v w) (ht' : KDistTri u' v' w')
    (hbu : kComp b u = kComp u' a) :
    ∃ c : KHom0 Z Z',
      kComp c v = kComp v' b ∧ kComp (kShift a) w = kComp w' c := by
  obtain ⟨A, B, f, a0, b0, c0, h1, h2, h3⟩ := ht
  obtain ⟨A', B', f', a0', b0', c0', h1', h2', h3'⟩ := ht'
  let a1 : KHom0 A A' := kComp a0'.invHom (kComp a a0.toHom)
  let b1 : KHom0 B B' := kComp b0'.invHom (kComp b b0.toHom)
  have hsq : kComp b1 (mkK f) = kComp (mkK f') a1 := by
    have h1'i : kComp b0'.invHom u' = kComp (mkK f') a0'.invHom := by
      have := congrArg (fun k => kComp b0'.invHom (kComp k a0'.invHom)) h1'
      rw [k_comp_assoc, k_comp_assoc, ← k_comp_assoc b0'.invHom b0'.toHom, b0'.inv_to, k_id_comp,
        a0'.to_inv, k_comp_id] at this
      exact this.symm
    dsimp only [a1, b1]
    rw [k_comp_assoc, k_comp_assoc, h1, ← k_comp_assoc b, hbu,
      ← k_comp_assoc b0'.invHom, ← k_comp_assoc b0'.invHom u', h1'i,
      k_comp_assoc, k_comp_assoc]
  obtain ⟨c1, hc1, hc2⟩ := kDistTri_morph_std a1 b1 hsq
  let c : KHom0 Z Z' := kComp c0'.toHom (kComp c1 c0.invHom)
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    have h2i : kComp c0.invHom v = kComp (mkK (coneIn f)) b0.invHom := by
      have := congrArg (fun k => kComp c0.invHom (kComp k b0.invHom)) h2
      rw [k_comp_assoc, k_comp_assoc, ← k_comp_assoc c0.invHom c0.toHom, c0.inv_to, k_id_comp,
        b0.to_inv, k_comp_id] at this
      exact this.symm
    rw [k_comp_assoc, k_comp_assoc, h2i, ← k_comp_assoc c1, hc1,
      ← k_comp_assoc c0'.toHom, ← k_comp_assoc c0'.toHom (mkK (coneIn f')), h2',
      k_comp_assoc, k_comp_assoc]
    dsimp only [b1]
    rw [k_comp_assoc, ← k_comp_assoc b0'.toHom b0'.invHom, b0'.to_inv, k_id_comp, k_comp_assoc,
      b0.to_inv, k_comp_id]
  · dsimp only [c]
    have h3i : kComp w' c0'.toHom = kComp (kShift a0'.toHom) (mkK (coneOut f')) := h3'.symm
    rw [← k_comp_assoc w', h3i, k_comp_assoc, ← k_comp_assoc (mkK (coneOut f')),
      ← hc2, k_comp_assoc, ← k_comp_assoc (kShift a0'.toHom), ← k_shift_comp,
      show kComp a0'.toHom a1 = kComp a a0.toHom by
        dsimp only [a1]; rw [← k_comp_assoc, a0'.to_inv, k_id_comp],
      k_shift_comp, k_comp_assoc, ← k_comp_assoc (kShift a0.toHom), h3,
      k_comp_assoc, c0.to_inv, k_comp_id]


/-! TR2: Rotation and inverse rotation of distinguished triangles -/

private lemma kDistTri_rot_std {X Y : CochainComplex} (f : ChainMap X Y) :
    KDistTri (mkK (coneIn f)) (mkK (coneOut f)) (kNeg (kShift (mkK f))) := by
  let phi : ChainMap (coneComplex (coneIn f)) (shiftComplex X) :=
    { f := fun _ p => p.2.1
      f_add := fun _ _ _ => rfl
      comm := fun n p => by
        dsimp only [coneComplex, coneIn, shiftComplex, prodAbGrp]
        rw [(X.deg (n + 1 + 1)).zero_add] }
  let psi : ChainMap (shiftComplex X) (coneComplex (coneIn f)) :=
    { f := fun n x => ((Y.deg (n + 1)).neg (f.f (n + 1) x), (x, (Y.deg n).zero))
      f_add := fun n x y => Prod.ext
        (by rw [f.f_add, ab_neg_add])
        (Prod.ext rfl ((Y.deg n).zero_add _).symm)
      comm := fun n x => Prod.ext
        (by
          dsimp only [coneComplex, shiftComplex, prodAbGrp]
          rw [complex_d_neg, ab_neg_neg, f.comm, cm_neg, ab_neg_neg])
        (Prod.ext (by dsimp only [coneComplex, coneIn, shiftComplex, prodAbGrp]; rw [(X.deg (n + 1 + 1)).zero_add]) (by
          dsimp only [coneComplex, coneIn, shiftComplex, prodAbGrp]
          rw [complex_d_zero, ab_add_zero, (Y.deg (n + 1)).add_left_neg])) }
  have hphi_psi : cmComp phi psi = cmId (shiftComplex X) := cm_ext fun _ _ => rfl
  have hpsi_phi : ChainHomotopy (cmComp psi phi) (cmId (coneComplex (coneIn f))) := by
    refine ⟨fun n p => ((Y.deg (n + 1)).neg p.2.2, ((X.deg (n + 1)).zero, (Y.deg n).zero)),
      fun n p q => Prod.ext (ab_neg_add _ _ _)
        (Prod.ext ((X.deg (n + 1)).zero_add _).symm ((Y.deg n).zero_add _).symm),
      fun n p => ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, coneIn, prodAbGrp]
      let A := Y.deg (n + 1 + 1)
      rw [complex_d_neg, ab_neg_neg, ab_neg_add, ab_neg_add,
        A.add_comm (A.neg p.1), ← A.add_assoc (Y.d (n + 1) p.2.2),
        ← A.add_assoc (Y.d (n + 1) p.2.2), ab_cancel_mid, A.add_comm]
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, coneIn, prodAbGrp]
      rw [complex_d_zero, ab_neg_zero, ab_add_right_neg, (X.deg (n + 1 + 1)).zero_add,
        (X.deg (n + 1 + 1)).zero_add]
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, coneIn, prodAbGrp]
      rw [cm_zero, complex_d_zero, (Y.deg (n + 1)).zero_add, (Y.deg (n + 1)).zero_add,
        ab_add_zero, ab_add_zero]
  let ePhi : KIso0 (coneComplex (coneIn f)) (shiftComplex X) :=
    ⟨mkK phi, mkK psi, mkK_eq hpsi_phi, congrArg mkK hphi_psi⟩
  have hcomm3 : kComp (kShift (kId Y)) (mkK (coneOut (coneIn f))) =
      kComp (kNeg (kShift (mkK f))) ePhi.toHom := by
    rw [k_shift_id, k_id_comp]
    apply (mkK_eq _).symm
    refine ⟨fun n p => (Y.deg (n + 1)).neg p.2.2,
      fun n p q => ab_neg_add _ _ _, fun n p => ?_⟩
    dsimp only [cmComp, cmNeg, cmShift, phi, coneOut, coneComplex, coneIn, shiftComplex, prodAbGrp]
    let A := Y.deg (n + 1 + 1)
    rw [complex_d_neg, ab_neg_neg, ab_neg_add, ab_neg_add,
      A.add_comm (A.neg p.1), ← A.add_assoc (Y.d (n + 1) p.2.2),
      ← A.add_assoc (Y.d (n + 1) p.2.2), ab_cancel_mid, A.add_comm]
  exact kDistTri_iso (kIsoRefl Y) (kIsoRefl (coneComplex f)) ePhi
    (by dsimp [kIsoRefl]; rw [k_id_comp, k_comp_id])
    (by
      dsimp [kIsoRefl, ePhi]
      rw [k_comp_id]
      exact congrArg mkK (cm_ext fun _ _ => rfl))
    hcomm3
    (kDistTri_std (coneIn f))

private lemma kDistTri_rot {X Y Z : CochainComplex}
    {u : KHom0 X Y} {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)}
    (ht : KDistTri u v w) : KDistTri v w (kNeg (kShift u)) := by
  obtain ⟨A, B, f, a, b, c, h1, h2, h3⟩ := ht
  exact kDistTri_iso b c (kIsoShift a) h2 h3
    (by
      dsimp [kIsoShift]
      rw [k_comp_neg, k_neg_comp, ← k_shift_comp, ← k_shift_comp, h1])
    (kDistTri_rot_std f)

private lemma kDistTri_unshift_neg {X Y Z : CochainComplex}
    {u : KHom0 X Y} {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)}
    (ht : KDistTri u v w) :
    KDistTri (kNeg (kUnshift u)) (kNeg (kUnshift v))
      (kComp (mkK (cmShiftUnshiftInv X)) (kComp (mkK (cmUnshiftShift X)) (kNeg (kUnshift w)))) := by
  -- First prove on standard cone of f : A -> B, then transport
  obtain ⟨A, B, f, a, b, c, h1, h2, h3⟩ := ht
  have hcast_cone : ∀ {m k : Int} (he : m = k)
      (p : (A.deg (m + 1)).carrier × (B.deg m).carrier),
      degCast (coneComplex f) he p = (degCast A (congrArg (· + 1) he) p.1, degCast B he p.2) := by
    intro m k he p; subst he; rfl
  let eC_to : ChainMap (coneComplex (cmUnshift f)) (unshiftComplex (coneComplex f)) :=
    { f := fun n p => (degCast A (int_sub_one_add n).symm p.1, (B.deg (n - 1)).neg p.2)
      f_add := fun n p q => Prod.ext (degCast_add A _ _ _) (ab_neg_add _ _ _)
      comm := fun n p => by
        change degCast (coneComplex f) (int_sub_one_add n) _ = _
        rw [hcast_cone]
        refine Prod.ext ?_ ?_
        · dsimp only [coneComplex, unshiftComplex, cmUnshift, prodAbGrp]
          rw [ab_neg_neg, degCast_d, degCast_comp, degCast_neg, degCast_comp, degCast_rfl,
            degCast_rfl, ab_neg_neg]
        · dsimp only [coneComplex, unshiftComplex, cmUnshift, prodAbGrp]
          rw [ab_neg_add, degCast_add, degCast_neg, degCast_neg, degCast_cm f,
            degCast_comp, degCast_rfl, complex_d_neg, ab_neg_add] }
  let eC_inv : ChainMap (unshiftComplex (coneComplex f)) (coneComplex (cmUnshift f)) :=
    { f := fun n p => (degCast A (int_sub_one_add n) p.1, (B.deg (n - 1)).neg p.2)
      f_add := fun n p q => Prod.ext (degCast_add A _ _ _) (ab_neg_add _ _ _)
      comm := fun n p => by
        change _ = (degCast A (int_sub_one_add (n + 1)) (degCast (coneComplex f) (int_sub_one_add n) _).1,
          (B.deg (n + 1 - 1)).neg (degCast (coneComplex f) (int_sub_one_add n) _).2)
        rw [hcast_cone]
        refine Prod.ext ?_ ?_
        · dsimp only [coneComplex, unshiftComplex, cmUnshift, prodAbGrp]
          rw [ab_neg_neg, degCast_neg, degCast_comp, degCast_d, degCast_comp, ab_neg_neg]
        · dsimp only [coneComplex, unshiftComplex, cmUnshift, prodAbGrp]
          rw [ab_neg_add, degCast_add, degCast_neg, degCast_neg, degCast_cm f,
            complex_d_neg, ab_neg_add, ab_neg_neg] }
  let eC : KIso0 (coneComplex (cmUnshift f)) (unshiftComplex (coneComplex f)) :=
    ⟨mkK eC_to, mkK eC_inv,
      congrArg mkK (cm_ext fun n p => Prod.ext (by dsimp [cmComp, cmId, eC_to, eC_inv]; rw [degCast_comp, degCast_rfl])
        (by dsimp [cmComp, cmId, eC_to, eC_inv]; rw [ab_neg_neg])),
      congrArg mkK (cm_ext fun n p => Prod.ext (by dsimp [cmComp, cmId, eC_to, eC_inv]; rw [degCast_comp, degCast_rfl])
        (by dsimp [cmComp, cmId, eC_to, eC_inv]; rw [ab_neg_neg]))⟩
  let negIdA : KIso0 (unshiftComplex A) (unshiftComplex A) :=
    ⟨kNeg (kId _), kNeg (kId _), by rw [k_neg_comp, k_comp_neg, k_neg_neg, k_id_comp],
      by rw [k_neg_comp, k_comp_neg, k_neg_neg, k_id_comp]⟩
  have hstd_unsh : KDistTri (kNeg (kUnshift (mkK f))) (kNeg (kUnshift (mkK (coneIn f))))
      (kComp (mkK (cmShiftUnshiftInv A)) (kComp (mkK (cmUnshiftShift A)) (kNeg (kUnshift (mkK (coneOut f)))))) := by
    refine kDistTri_iso negIdA (kIsoRefl (unshiftComplex B)) eC ?_ ?_ ?_ (kDistTri_std (cmUnshift f))
    · dsimp [negIdA, kIsoRefl]
      rw [k_id_comp, k_comp_neg, k_comp_id, k_neg_neg]
      rfl
    · dsimp [kIsoRefl, eC]
      rw [k_comp_id]
      exact congrArg mkK (cm_ext fun n y => Prod.ext (by dsimp [cmComp, cmNeg, cmUnshift, coneIn, eC_to]; rw [degCast_zero, ab_neg_zero]) rfl)
    · dsimp [negIdA, eC]
      rw [k_shift_neg, k_shift_id, k_neg_comp, k_id_comp, k_comp_neg, k_comp_neg]
      exact congrArg mkK (cm_ext fun n p => by
        dsimp [cmComp, cmNeg, coneOut, cmUnshift, cmUnshiftShift, cmShiftUnshiftInv, eC_to]
        rw [degCast_comp, degCast_comp, degCast_rfl])
  -- Transport hstd_unsh along (kIsoUnshift a, kIsoUnshift b, kIsoUnshift c)
  refine kDistTri_iso (kIsoUnshift a) (kIsoUnshift b) (kIsoUnshift c) ?_ ?_ ?_ hstd_unsh
  · dsimp [kIsoUnshift]
    rw [k_comp_neg, k_neg_comp, ← k_unshift_comp, ← k_unshift_comp, h1]
  · dsimp [kIsoUnshift]
    rw [k_comp_neg, k_neg_comp, ← k_unshift_comp, ← k_unshift_comp, h2]
  · dsimp [kIsoUnshift]
    have hnat1 := k_shiftUnshift_nat a.toHom
    have hnat2 := k_unshiftShift_nat a.toHom
    have hnat1i : kComp (kShift (kUnshift a.toHom)) (mkK (cmShiftUnshiftInv A)) =
        kComp (mkK (cmShiftUnshiftInv X)) a.toHom := by
      have hA := (kIsoShiftUnshift A).to_inv
      have hX := (kIsoShiftUnshift X).inv_to
      dsimp [kIsoShiftUnshift] at hA hX
      have := congrArg (fun k => kComp (mkK (cmShiftUnshiftInv X)) (kComp k (mkK (cmShiftUnshiftInv A)))) hnat1
      rw [k_comp_assoc, k_comp_assoc, hA, k_comp_id,
        ← k_comp_assoc (mkK (cmShiftUnshiftInv X)), hX, k_id_comp] at this
      exact this.symm
    rw [← k_comp_assoc (kShift (kUnshift a.toHom)), hnat1i, k_comp_assoc,
      ← k_comp_assoc a.toHom, hnat2, k_comp_assoc, k_comp_assoc,
      k_comp_neg, k_comp_neg, ← k_unshift_comp, h3, k_unshift_comp,
      k_comp_assoc, k_neg_comp, k_comp_neg, k_comp_neg, k_comp_neg]

private lemma kDistTri_rot_inv {X Y Z : CochainComplex}
    {u : KHom0 X Y} {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)}
    (ht : KDistTri v w (kNeg (kShift u))) : KDistTri u v w := by
  have ht2 := kDistTri_rot (kDistTri_rot ht)
  have ht3 := kDistTri_unshift_neg ht2
  rw [k_unshift_neg, k_neg_neg, k_unshift_neg, k_neg_neg, k_unshift_neg, k_neg_neg] at ht3
  refine kDistTri_iso (kIsoUnshiftShift X) (kIsoUnshiftShift Y) (kIsoUnshiftShift Z) ?_ ?_ ?_ ht3
  · exact (k_unshiftShift_nat u).symm
  · exact (k_unshiftShift_nat v).symm
  · dsimp [kIsoUnshiftShift]
    have h1 := k_unshiftShift_nat w
    rw [← k_comp_assoc, ← k_comp_assoc]
    have h2 : kComp (kShift (mkK (cmUnshiftShift X))) (mkK (cmShiftUnshiftInv (shiftComplex X))) =
        kId (shiftComplex X) := by
      exact congrArg mkK (cm_ext fun n x => by
        dsimp [cmComp, cmShift, cmUnshiftShift, cmShiftUnshiftInv]
        rw [degCast_shift, degCast_comp, degCast_rfl]; rfl)
    rw [h2, k_id_comp, ← h1]

/-! Cone isomorphism from homotopy-commutative square of isomorphisms -/

private def cmConeAuto {A B : CochainComplex} (f : ChainMap A B)
    (phi : ∀ n : Int, (A.deg (n + 1)).carrier → (B.deg n).carrier)
    (hphi_add : ∀ n x y, phi n ((A.deg (n + 1)).add x y) = (B.deg n).add (phi n x) (phi n y))
    (hphi_d : ∀ n x, B.d n (phi n x) = (B.deg (n + 1)).neg (phi (n + 1) (A.d (n + 1) x))) :
    ChainMap (coneComplex f) (coneComplex f) where
  f n p := (p.1, (B.deg n).add p.2 (phi n p.1))
  f_add n p q := Prod.ext rfl (by rw [hphi_add, ab_add_four])
  comm n p := Prod.ext rfl (by
    dsimp only [coneComplex, prodAbGrp]
    rw [B.d_add, hphi_d, ab_hom_neg (phi (n + 1)) (hphi_add (n + 1)),
      (B.deg (n + 1)).add_assoc])

private def kConeAuto_iso {A B : CochainComplex} (f : ChainMap A B)
    (phi : ∀ n : Int, (A.deg (n + 1)).carrier → (B.deg n).carrier)
    (hphi_add : ∀ n x y, phi n ((A.deg (n + 1)).add x y) = (B.deg n).add (phi n x) (phi n y))
    (hphi_d : ∀ n x, B.d n (phi n x) = (B.deg (n + 1)).neg (phi (n + 1) (A.d (n + 1) x))) :
    KIso0 (coneComplex f) (coneComplex f) := by
  let phiNeg : ∀ n : Int, (A.deg (n + 1)).carrier → (B.deg n).carrier :=
    fun n x => (B.deg n).neg (phi n x)
  have hneg_add : ∀ n x y, phiNeg n ((A.deg (n + 1)).add x y) = (B.deg n).add (phiNeg n x) (phiNeg n y) :=
    fun n x y => by dsimp only [phiNeg]; rw [hphi_add, ab_neg_add]
  have hneg_d : ∀ n x, B.d n (phiNeg n x) = (B.deg (n + 1)).neg (phiNeg (n + 1) (A.d (n + 1) x)) :=
    fun n x => by dsimp only [phiNeg]; rw [complex_d_neg, hphi_d]
  refine ⟨mkK (cmConeAuto f phi hphi_add hphi_d), mkK (cmConeAuto f phiNeg hneg_add hneg_d), ?_, ?_⟩
  · exact congrArg mkK (cm_ext fun n p => Prod.ext rfl (by
      dsimp only [cmComp, cmId, cmConeAuto, phiNeg]
      rw [(B.deg n).add_assoc, ab_add_right_neg, ab_add_zero]))
  · exact congrArg mkK (cm_ext fun n p => Prod.ext rfl (by
      dsimp only [cmComp, cmId, cmConeAuto, phiNeg]
      rw [(B.deg n).add_assoc, (B.deg n).add_left_neg, ab_add_zero]))

private lemma kConeMorph_left_inv {A B X Y : CochainComplex}
    {f0 : ChainMap A B} {f : ChainMap X Y}
    (a : ChainMap A X) (a' : ChainMap X A) (b : ChainMap B Y) (b' : ChainMap Y B)
    (ha : ChainHomotopy (cmComp a' a) (cmId A))
    (hb : ChainHomotopy (cmComp b' b) (cmId B))
    (s : ∀ n : Int, (A.deg (n + 1)).carrier → (Y.deg n).carrier)
    (hs_add : ∀ n x y, s n ((A.deg (n + 1)).add x y) = (Y.deg n).add (s n x) (s n y))
    (hs : ∀ n x,
      (Y.deg (n + 1)).add (b.f (n + 1) (f0.f (n + 1) x))
        ((Y.deg (n + 1)).neg (f.f (n + 1) (a.f (n + 1) x))) =
      (Y.deg (n + 1)).add (Y.d n (s n x)) (s (n + 1) (A.d (n + 1) x)))
    (t : ∀ n : Int, (X.deg (n + 1)).carrier → (B.deg n).carrier)
    (ht_add : ∀ n x y, t n ((X.deg (n + 1)).add x y) = (B.deg n).add (t n x) (t n y))
    (ht : ∀ n x,
      (B.deg (n + 1)).add (b'.f (n + 1) (f.f (n + 1) x))
        ((B.deg (n + 1)).neg (f0.f (n + 1) (a'.f (n + 1) x))) =
      (B.deg (n + 1)).add (B.d n (t n x)) (t (n + 1) (X.d (n + 1) x))) :
    ∃ U : KIso0 (coneComplex f0) (coneComplex f0),
      kComp (mkK (cmConeMorph a' b' t ht_add ht)) (mkK (cmConeMorph a b s hs_add hs)) = U.toHom := by
  obtain ⟨ha_s, ha_add, ha_eq⟩ := ha
  obtain ⟨hb_s, hb_add, hb_eq⟩ := hb
  dsimp only [cmComp, cmId] at ha_eq hb_eq
  let c := cmConeMorph a b s hs_add hs
  let c' := cmConeMorph a' b' t ht_add ht
  let cc := cmComp c' c
  let H : ∀ n : Int, ((coneComplex f0).deg (n + 1)).carrier → ((coneComplex f0).deg n).carrier :=
    fun n p => ((A.deg (n + 1)).neg (ha_s (n + 1) p.1), hb_s n p.2)
  have hH_add : ∀ n p q, H n (((coneComplex f0).deg (n + 1)).add p q) =
      ((coneComplex f0).deg n).add (H n p) (H n q) :=
    fun n p q => Prod.ext (by dsimp only [H]; rw [ha_add, ab_neg_add]) (hb_add n p.2 q.2)
  -- Define phi n x = second coord of (cc - (dH + Hd))(x, 0)
  let phi : ∀ n : Int, (A.deg (n + 1)).carrier → (B.deg n).carrier := fun n x =>
    let D := B.deg n
    D.add (D.add (b'.f n (s n x)) (t n (a.f (n + 1) x)))
      (D.neg (D.add (f0.f n ((A.deg n).neg (ha_s n x))) (hb_s n (f0.f (n + 1) x))))
  -- Wait: notice ha_s n needs (A.deg (n+1)).carrier, and H at degree n+1 uses ha_s (n+1) on p.1 : A^{n+2}.
  -- So at degree n+1, dH + Hd on (x, y) : A^{n+2} x B^{n+1} has:
  -- 1st coord: -d(-ha_s (n+1) x) + (-ha_s (n+2) (-d x)) = d(ha_s (n+1) x) + ha_s (n+2) (d x) = a'(a x) - x
  -- 2nd coord: f0(-ha_s (n+1) x) + d(hb_s n y) + hb_s (n+1) (f0 x + d y)
  --          = (b'(b y) - y) + (f0(-ha_s (n+1) x) + hb_s (n+1) (f0 x))!
  -- Let's shift phi index to match: for x : A^{n+1}, we need ha_s n x : A^n and hb_s n (f0.f n ...)?
  -- Wait: x : A^{n+1} -> f0.f (n+1) x : B^{n+1} -> hb_s n (f0.f (n+1) x) : B^n!
  -- And ha_s n x : A^n -> f0.f n (ha_s n x) : B^n!
  -- YES!! BOTH land in B^n with ZERO casts!!
  have hphi_add : ∀ n x y, phi n ((A.deg (n + 1)).add x y) = (B.deg n).add (phi n x) (phi n y) := by
    intro n x y
    dsimp only [phi]
    rw [hs_add, b'.f_add, a.f_add, ht_add, ab_add_four, ha_add, cm_neg, f0.f_add, ab_neg_add,
      f0.f_add, hb_add, ab_add_four, ab_neg_add, ab_neg_add, ab_neg_add, ab_add_four,
      cm_neg, cm_neg, ab_neg_add, ab_neg_add,
      ab_add_four (B.deg n) ((B.deg n).neg ((B.deg n).neg (f0.f n (ha_s n x)))), ab_add_four]
  have hphi_d : ∀ n x, B.d n (phi n x) = (B.deg (n + 1)).neg (phi (n + 1) (A.d (n + 1) x)) := by
    intro n x
    let E := B.deg (n + 1)
    -- Compute B.d n (phi n x) + phi (n+1) (A.d (n+1) x) = 0 directly from hs, ht, ha_eq, hb_eq!
    have hsum : E.add (B.d n (phi n x)) (phi (n + 1) (A.d (n + 1) x)) = E.zero := by
      dsimp only [phi]
      rw [B.d_add, B.d_add, complex_d_neg, B.d_add, b'.comm, f0.comm, complex_d_neg, cm_neg, cm_neg]
      -- Group terms into (b' s + s d), (t a + t a d), (-f0 ha), (-hb f0)
      have h_s : E.add (b'.f (n + 1) (Y.d n (s n x))) (b'.f (n + 1) (s (n + 1) (A.d (n + 1) x))) =
          E.add (b'.f (n + 1) (b.f (n + 1) (f0.f (n + 1) x)))
            (E.neg (b'.f (n + 1) (f.f (n + 1) (a.f (n + 1) x)))) := by
        rw [← b'.f_add, ← hs n x, b'.f_add, cm_neg]
      have h_t : E.add (B.d n (t n (a.f (n + 1) x))) (t (n + 1) (a.f (n + 1 + 1) (A.d (n + 1) x))) =
          E.add (b'.f (n + 1) (f.f (n + 1) (a.f (n + 1) x)))
            (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))) := by
        rw [← a.comm, ← ht n (a.f (n + 1) x)]
      have h_ha : E.add (f0.f (n + 1) (A.d n (ha_s n x))) (f0.f (n + 1) (ha_s (n + 1) (A.d (n + 1) x))) =
          E.add (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x))) (E.neg (f0.f (n + 1) x)) := by
        rw [← f0.f_add, ← ha_eq n x, f0.f_add, cm_neg]
      have h_hb : E.add (B.d n (hb_s n (f0.f (n + 1) x))) (hb_s (n + 1) (f0.f (n + 1 + 1) (A.d (n + 1) x))) =
          E.add (b'.f (n + 1) (b.f (n + 1) (f0.f (n + 1) x))) (E.neg (f0.f (n + 1) x)) := by
        rw [← f0.comm, ← hb_eq n (f0.f (n + 1) x)]
      -- Combine: (h_s + h_t) - (h_ha + h_hb) = 0!
      have h1 : E.add (E.add (b'.f (n + 1) (Y.d n (s n x))) (B.d n (t n (a.f (n + 1) x))))
          (E.add (b'.f (n + 1) (s (n + 1) (A.d (n + 1) x))) (t (n + 1) (a.f (n + 1 + 1) (A.d (n + 1) x)))) =
          E.add (b'.f (n + 1) (b.f (n + 1) (f0.f (n + 1) x)))
            (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))) := by
        rw [ab_add_four, h_s, h_t, E.add_assoc, ← E.add_assoc (E.neg _), E.add_left_neg, E.zero_add]
      have h2 : E.add (E.add (E.neg (f0.f (n + 1) (A.d n (ha_s n x)))) (B.d n (hb_s n (f0.f (n + 1) x))))
          (E.add (E.neg (f0.f (n + 1) (ha_s (n + 1) (A.d (n + 1) x))))
            (hb_s (n + 1) (f0.f (n + 1 + 1) (A.d (n + 1) x)))) =
          E.add (b'.f (n + 1) (b.f (n + 1) (f0.f (n + 1) x)))
            (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))) := by
        rw [ab_add_four, ← ab_neg_add, h_ha, h_hb, ab_neg_add, ab_neg_neg,
          E.add_comm (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))),
          E.add_assoc, E.add_comm (b'.f (n + 1) (b.f (n + 1) (f0.f (n + 1) x))),
          ← E.add_assoc (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))),
          E.add_comm (E.neg (f0.f (n + 1) (a'.f (n + 1) (a.f (n + 1) x)))),
          ← E.add_assoc, E.add_assoc (f0.f (n + 1) x), ← E.add_assoc, ← E.add_assoc, ab_add_right_neg, E.zero_add, E.add_comm]
      rw [ab_add_four, h1, ← ab_neg_add, h2, ab_add_right_neg]
    apply ab_add_left_cancel E (a := phi (n + 1) (A.d (n + 1) x))
    rw [ab_add_right_neg, E.add_comm, hsum]
  let U := cmConeAuto f0 phi hphi_add hphi_d
  have hccU : ChainHomotopy cc U := by
    refine ⟨H, hH_add, fun n p => ?_⟩
    dsimp only [cc, cmComp, c, c', cmConeMorph, U, cmConeAuto, H, coneComplex, prodAbGrp]
    refine Prod.ext ?_ ?_
    · rw [complex_d_neg, ab_neg_neg, ab_hom_neg (ha_s (n + 1 + 1)) (ha_add (n + 1 + 1)),
        ab_neg_neg, ha_eq (n + 1) p.1]
    · let E := B.deg (n + 1)
      have hby := hb_eq n p.2
      dsimp only [phi]
      rw [b'.f_add, E.add_assoc (b'.f (n + 1) (b.f (n + 1) p.2)), ab_neg_add, ab_neg_add,
        ab_neg_neg, ab_add_four E (b'.f (n + 1) (b.f (n + 1) p.2)),
        hby, E.add_comm (E.neg (E.add (b'.f (n + 1) (s (n + 1) p.1)) (t (n + 1) (a.f (n + 1 + 1) p.1)))),
        ← E.add_assoc (E.add (b'.f (n + 1) (s (n + 1) p.1)) (t (n + 1) (a.f (n + 1 + 1) p.1))),
        ab_cancel_mid, hb_add, ab_add_four E (f0.f (n + 1) ((A.deg (n + 1)).neg (ha_s (n + 1) p.1))),
        E.add_comm (E.add (B.d n (hb_s n p.2)) (hb_s (n + 1) (B.d (n + 1) p.2)))]
  exact ⟨kConeAuto_iso f0 phi hphi_add hphi_d, mkK_eq hccU⟩

private lemma kConeIsoOfSquare {A B X Y : CochainComplex}
    {f0 : ChainMap A B} {f : ChainMap X Y}
    (a : KIso0 A X) (b : KIso0 B Y)
    (hsq : kComp b.toHom (mkK f0) = kComp (mkK f) a.toHom) :
    ∃ c : KIso0 (coneComplex f0) (coneComplex f),
      kComp c.toHom (mkK (coneIn f0)) = kComp (mkK (coneIn f)) b.toHom ∧
      kComp (kShift a.toHom) (mkK (coneOut f0)) = kComp (mkK (coneOut f)) c.toHom := by
  have hsq' : kComp b.invHom (mkK f) = kComp (mkK f0) a.invHom := by
    have := congrArg (fun k => kComp b.invHom (kComp k a.invHom)) hsq
    rw [k_comp_assoc, k_comp_assoc, ← k_comp_assoc b.invHom b.toHom, b.inv_to, k_id_comp,
      a.to_inv, k_comp_id] at this
    exact this.symm
  rcases a with ⟨ta, ia, ha1, ha2⟩
  rcases b with ⟨tb, ib, hb1, hb2⟩
  revert ha1 ha2 hb1 hb2 hsq hsq'
  refine Quot.inductionOn ta fun a => Quot.inductionOn ia fun a' =>
    Quot.inductionOn tb fun b => Quot.inductionOn ib fun b' => ?_
  intro ha1 ha2 hb1 hb2 hsq hsq'
  obtain ⟨s, hs_add, hs⟩ := ch_of_mkK_eq hsq
  obtain ⟨t, ht_add, ht⟩ := ch_of_mkK_eq hsq'
  let c := cmConeMorph a b s hs_add hs
  let c' := cmConeMorph a' b' t ht_add ht
  obtain ⟨U, hU⟩ := kConeMorph_left_inv a a' b b'
    (ch_of_mkK_eq ha1) (ch_of_mkK_eq hb1) s hs_add hs t ht_add ht
  obtain ⟨V, hV⟩ := kConeMorph_left_inv a' a b' b
    (ch_of_mkK_eq ha2) (ch_of_mkK_eq hb2) t ht_add ht s hs_add hs
  let L : KHom0 (coneComplex f) (coneComplex f0) := kComp U.invHom (mkK c')
  let R : KHom0 (coneComplex f) (coneComplex f0) := kComp (mkK c') V.invHom
  have hLc : kComp L (mkK c) = kId (coneComplex f0) := by
    dsimp only [L]; rw [k_comp_assoc, hU, U.inv_to]
  have hcR : kComp (mkK c) R = kId (coneComplex f) := by
    dsimp only [R]; rw [← k_comp_assoc, hV, V.to_inv]
  have hLR : L = R := by
    calc L = kComp L (kId (coneComplex f)) := (k_comp_id L).symm
      _ = kComp L (kComp (mkK c) R) := by rw [hcR]
      _ = kComp (kComp L (mkK c)) R := (k_comp_assoc L (mkK c) R).symm
      _ = R := by rw [hLc, k_id_comp]
  have hcL : kComp (mkK c) L = kId (coneComplex f) := by rw [hLR]; exact hcR
  refine ⟨⟨mkK c, L, hLc, hcL⟩, ?_, ?_⟩
  · exact congrArg mkK (cm_ext fun n y => Prod.ext (cm_zero a (n + 1))
      (by dsimp [cmComp, c, cmConeMorph, coneIn]; rw [ab_hom_zero (s n) (hs_add n), ab_add_zero]))
  · exact congrArg mkK (cm_ext fun _ _ => rfl)

/-! TR4: Octahedral axiom on standard cones, then arbitrary distinguished triangles -/

private lemma kOcta_std {X Y Z : CochainComplex} (f : ChainMap X Y) (g : ChainMap Y Z) :
    ∃ (u : KHom0 (coneComplex f) (coneComplex (cmComp g f)))
      (v : KHom0 (coneComplex (cmComp g f)) (coneComplex g)),
      kComp u (mkK (coneIn f)) = kComp (mkK (coneIn (cmComp g f))) (mkK g) ∧
      kComp (mkK (coneOut (cmComp g f))) u = mkK (coneOut f) ∧
      kComp v (mkK (coneIn (cmComp g f))) = mkK (coneIn g) ∧
      kComp (mkK (coneOut g)) v = kComp (kShift (mkK f)) (mkK (coneOut (cmComp g f))) ∧
      KDistTri u v (kComp (kShift (mkK (coneIn f))) (mkK (coneOut g))) := by
  let h := cmComp g f
  let uCm : ChainMap (coneComplex f) (coneComplex h) :=
    { f := fun n p => (p.1, g.f n p.2)
      f_add := fun n p q => Prod.ext rfl (g.f_add n p.2 q.2)
      comm := fun n p => Prod.ext rfl (by
        dsimp only [coneComplex, h, cmComp, prodAbGrp]
        rw [g.f_add, g.comm]) }
  let vCm : ChainMap (coneComplex h) (coneComplex g) :=
    { f := fun n p => (f.f (n + 1) p.1, p.2)
      f_add := fun n p q => Prod.ext (f.f_add (n + 1) p.1 q.1) rfl
      comm := fun n p => Prod.ext (by
        dsimp only [coneComplex, prodAbGrp]
        rw [cm_neg, f.comm]) rfl }
  let wCm : ChainMap (coneComplex g) (shiftComplex (coneComplex f)) :=
    cmComp (cmShift (coneIn f)) (coneOut g)
  let phi : ChainMap (coneComplex uCm) (coneComplex g) :=
    { f := fun n p => ((Y.deg (n + 1)).add p.1.2 (f.f (n + 1) p.2.1), p.2.2)
      f_add := fun n p q => Prod.ext (by rw [f.f_add, ab_add_four]) rfl
      comm := fun n p => Prod.ext
        (by
          dsimp only [coneComplex, uCm, h, cmComp, prodAbGrp]
          let A := Y.deg (n + 1 + 1)
          rw [Y.d_add, f.comm, ab_neg_add, f.f_add, cm_neg, ab_neg_add,
            A.add_comm (A.neg (f.f (n + 1 + 1) p.1.1)), A.add_assoc,
            ← A.add_assoc (A.neg (f.f (n + 1 + 1) p.1.1)), A.add_left_neg, A.zero_add])
        (by
          dsimp only [coneComplex, uCm, h, cmComp, prodAbGrp]
          rw [g.f_add, (Z.deg (n + 1)).add_assoc]) }
  let psi : ChainMap (coneComplex g) (coneComplex uCm) :=
    { f := fun n p => (((X.deg (n + 1 + 1)).zero, p.1), ((X.deg (n + 1)).zero, p.2))
      f_add := fun n p q => Prod.ext
        (Prod.ext ((X.deg (n + 1 + 1)).zero_add _).symm rfl)
        (Prod.ext ((X.deg (n + 1)).zero_add _).symm rfl)
      comm := fun n p => Prod.ext
        (Prod.ext (by dsimp only [coneComplex, uCm, prodAbGrp]; rw [complex_d_zero, ab_neg_zero, ab_neg_zero])
          (by dsimp only [coneComplex, uCm, prodAbGrp]; rw [cm_zero, (Y.deg (n + 1 + 1)).zero_add]))
        (Prod.ext (by dsimp only [coneComplex, uCm, h, cmComp, prodAbGrp]; rw [complex_d_zero, ab_neg_zero, (X.deg (n + 1 + 1)).zero_add])
          (by dsimp only [coneComplex, uCm, h, cmComp, prodAbGrp]; rw [cm_zero f, cm_zero g, (Z.deg (n + 1)).zero_add])) }
  have hphi_psi : cmComp phi psi = cmId (coneComplex g) :=
    cm_ext fun n p => Prod.ext (by dsimp [cmComp, cmId, phi, psi]; rw [cm_zero, ab_add_zero]) rfl
  have hpsi_phi : ChainHomotopy (cmComp psi phi) (cmId (coneComplex uCm)) := by
    refine ⟨fun n p => (((X.deg (n + 1 + 1)).neg p.2.1, (Y.deg (n + 1)).zero),
        ((X.deg (n + 1)).zero, (Z.deg n).zero)),
      fun n p q => Prod.ext
        (Prod.ext (ab_neg_add _ _ _) ((Y.deg (n + 1)).zero_add _).symm)
        (Prod.ext ((X.deg (n + 1)).zero_add _).symm ((Z.deg n).zero_add _).symm),
      fun n p => ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, uCm, h, prodAbGrp]
      let A := X.deg (n + 1 + 1 + 1)
      rw [complex_d_neg, ab_neg_add, ab_neg_neg, A.zero_add,
        A.add_comm (A.neg p.1.1), ← A.add_assoc, ab_neg_neg, A.add_left_neg, A.zero_add]
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, uCm, h, prodAbGrp]
      rw [cm_neg, complex_d_zero, ab_add_zero, ab_add_zero, ab_neg_neg, ab_cancel_mid]
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, uCm, h, prodAbGrp]
      rw [complex_d_zero, ab_neg_zero, ab_add_zero, (X.deg (n + 1 + 1)).zero_add, ab_add_zero]
    · dsimp only [cmComp, cmId, phi, psi, coneComplex, uCm, h, prodAbGrp]
      rw [cm_zero f, cm_zero g, complex_d_zero, (Z.deg (n + 1)).zero_add, (Z.deg (n + 1)).zero_add,
        ab_add_zero, ab_add_right_neg]
  let ePhi : KIso0 (coneComplex uCm) (coneComplex g) :=
    ⟨mkK phi, mkK psi, mkK_eq hpsi_phi, congrArg mkK hphi_psi⟩
  have hcomm3 : kComp (kShift (kId (coneComplex f))) (mkK (coneOut uCm)) =
      kComp (mkK wCm) ePhi.toHom := by
    rw [k_shift_id, k_id_comp]
    apply (mkK_eq _).symm
    refine ⟨fun n p => ((X.deg (n + 1 + 1)).neg p.2.1, (Y.deg (n + 1)).zero),
      fun n p q => Prod.ext (ab_neg_add _ _ _) ((Y.deg (n + 1)).zero_add _).symm,
      fun n p => ?_⟩
    refine Prod.ext ?_ ?_
    · dsimp only [cmComp, wCm, cmShift, coneIn, coneOut, phi, coneComplex, uCm, h, shiftComplex, prodAbGrp]
      let A := X.deg (n + 1 + 1 + 1)
      rw [complex_d_neg, ab_neg_add, ab_neg_neg, A.zero_add,
        A.add_comm (A.neg p.1.1), ← A.add_assoc, ab_neg_neg, A.add_left_neg, A.zero_add]
    · dsimp only [cmComp, wCm, cmShift, coneIn, coneOut, phi, coneComplex, uCm, h, shiftComplex, prodAbGrp]
      rw [cm_neg, complex_d_zero, ab_add_zero, ab_add_zero, ab_neg_neg, ab_cancel_mid]
  refine ⟨mkK uCm, mkK vCm, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg mkK (cm_ext fun _ _ => rfl)
  · exact congrArg mkK (cm_ext fun _ _ => rfl)
  · exact congrArg mkK (cm_ext fun n z => Prod.ext (cm_zero f (n + 1)) rfl)
  · exact congrArg mkK (cm_ext fun _ _ => rfl)
  · exact kDistTri_iso (kIsoRefl (coneComplex f)) (kIsoRefl (coneComplex h)) ePhi
      (by dsimp [kIsoRefl]; rw [k_id_comp, k_comp_id])
      (by
        dsimp [kIsoRefl, ePhi]
        rw [k_comp_id]
        exact congrArg mkK (cm_ext fun n p => Prod.ext (by dsimp [cmComp, phi, coneIn, vCm]; rw [(Y.deg (n + 1)).zero_add]) rfl))
      hcomm3
      (kDistTri_std uCm)


private lemma kDistTri_iso_cone {X Y Z : CochainComplex} (f : ChainMap X Y)
    {v : KHom0 Y Z} {w : KHom0 Z (shiftComplex X)} (ht : KDistTri (mkK f) v w) :
    ∃ e : KIso0 (coneComplex f) Z,
      kComp e.toHom (mkK (coneIn f)) = v ∧
      kComp w e.toHom = mkK (coneOut f) := by
  obtain ⟨A, B, f0, a, b, c0, h1, h2, h3⟩ := ht
  obtain ⟨c1, hc1, hc2⟩ := kConeIsoOfSquare a b h1
  let e := kIsoTrans (kIsoSymm c1) c0
  have he1 : kComp e.toHom (mkK (coneIn f)) = v := by
    dsimp only [e, kIsoTrans, kIsoSymm]
    have h1i : kComp c1.invHom (mkK (coneIn f)) = kComp (mkK (coneIn f0)) b.invHom := by
      have := congrArg (fun k => kComp c1.invHom (kComp k b.invHom)) hc1
      rw [k_comp_assoc, k_comp_assoc, ← k_comp_assoc c1.invHom c1.toHom, c1.inv_to, k_id_comp,
        b.to_inv, k_comp_id] at this
      exact this.symm
    rw [k_comp_assoc, h1i, ← k_comp_assoc c0.toHom, h2, k_comp_assoc, b.to_inv, k_comp_id]
  have he2 : kComp w e.toHom = mkK (coneOut f) := by
    dsimp only [e, kIsoTrans, kIsoSymm]
    have h2i : kComp (mkK (coneOut f0)) c1.invHom = kComp (kShift a.invHom) (mkK (coneOut f)) := by
      have := congrArg (fun k => kComp (kShift a.invHom) (kComp k c1.invHom)) hc2
      rw [k_comp_assoc, k_comp_assoc, ← k_comp_assoc (kShift a.invHom) (kShift a.toHom),
        ← k_shift_comp, a.inv_to, k_shift_id, k_id_comp, c1.to_inv, k_comp_id] at this
      exact this
    rw [← k_comp_assoc w, ← h3, k_comp_assoc, h2i, ← k_comp_assoc, ← k_shift_comp,
      a.to_inv, k_shift_id, k_id_comp]
  exact ⟨e, he1, he2⟩

private lemma kDistTri_octa {X Y Z Cf Cg Ch : CochainComplex}
    {f : KHom0 X Y} {g : KHom0 Y Z}
    {i1 : KHom0 Y Cf} {p1 : KHom0 Cf (shiftComplex X)}
    {i2 : KHom0 Z Cg} {p2 : KHom0 Cg (shiftComplex Y)}
    {i3 : KHom0 Z Ch} {p3 : KHom0 Ch (shiftComplex X)} :
    KDistTri f i1 p1 → KDistTri g i2 p2 → KDistTri (kComp g f) i3 p3 →
    ∃ (u : KHom0 Cf Ch) (v : KHom0 Ch Cg),
      kComp u i1 = kComp i3 g ∧ kComp p3 u = p1 ∧
      kComp v i3 = i2 ∧ kComp p2 v = kComp (kShift f) p3 ∧
      KDistTri u v (kComp (kShift i1) p2) :=
  Quot.inductionOn f fun f => Quot.inductionOn g fun g ht1 ht2 ht3 => by
    obtain ⟨e1, he1_in, he1_out⟩ := kDistTri_iso_cone f ht1
    obtain ⟨e2, he2_in, he2_out⟩ := kDistTri_iso_cone g ht2
    obtain ⟨e3, he3_in, he3_out⟩ := kDistTri_iso_cone (cmComp g f) ht3
    obtain ⟨u0, v0, hu1, hu2, hv1, hv2, ht0⟩ := kOcta_std f g
    let u : KHom0 Cf Ch := kComp e3.toHom (kComp u0 e1.invHom)
    let v : KHom0 Ch Cg := kComp e2.toHom (kComp v0 e3.invHom)
    refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [u]
      rw [← he1_in, k_comp_assoc, k_comp_assoc, ← k_comp_assoc e1.invHom e1.toHom, e1.inv_to,
        k_id_comp, hu1, ← k_comp_assoc e3.toHom, he3_in]; rfl
    · dsimp only [u]
      rw [← k_comp_assoc p3, he3_out, ← k_comp_assoc (mkK (coneOut (cmComp g f))), hu2,
        ← he1_out, k_comp_assoc, e1.to_inv, k_comp_id]
    · dsimp only [v]
      rw [← he3_in, k_comp_assoc, k_comp_assoc, ← k_comp_assoc e3.invHom e3.toHom, e3.inv_to,
        k_id_comp, hv1, he2_in]
    · dsimp only [v]
      rw [← k_comp_assoc p2, he2_out, ← k_comp_assoc (mkK (coneOut g)), hv2,
        k_comp_assoc, ← he3_out, k_comp_assoc, e3.to_inv, k_comp_id]; rfl
    · refine kDistTri_iso e1 e3 e2 ?_ ?_ ?_ ht0
      · dsimp only [u]; rw [k_comp_assoc, k_comp_assoc, e1.inv_to, k_comp_id]
      · dsimp only [v]; rw [k_comp_assoc, k_comp_assoc, e3.inv_to, k_comp_id]
      · rw [← k_comp_assoc (kShift e1.toHom), ← k_shift_comp, he1_in, k_comp_assoc, he2_out]

/-! ### 5C: Assembling `cochainHomotopyCat : TriangulatedCat.{1}` and non-triviality -/

private def cochainHomotopyCat : TriangulatedCat.{1} where
  Obj := CochainComplex
  Hom X Y := ULift.{1, 0} (KHom0 X Y)
  id X := ULift.up (kId X)
  comp g f := ULift.up (kComp g.down f.down)
  id_comp f := congrArg ULift.up (k_id_comp f.down)
  comp_id f := congrArg ULift.up (k_comp_id f.down)
  comp_assoc h g f := congrArg ULift.up (k_comp_assoc h.down g.down f.down)
  zero X Y := ULift.up (kZero X Y)
  add f g := ULift.up (kAdd f.down g.down)
  neg f := ULift.up (kNeg f.down)
  add_assoc f g h := congrArg ULift.up (k_add_assoc f.down g.down h.down)
  zero_add f := congrArg ULift.up (k_zero_add f.down)
  add_left_neg f := congrArg ULift.up (k_add_left_neg f.down)
  add_comm f g := congrArg ULift.up (k_add_comm f.down g.down)
  comp_zero g := congrArg ULift.up (k_comp_zero g.down)
  zero_comp f := congrArg ULift.up (k_zero_comp f.down)
  comp_add g f1 f2 := congrArg ULift.up (k_comp_add g.down f1.down f2.down)
  add_comp g1 g2 f := congrArg ULift.up (k_add_comp g1.down g2.down f.down)
  zeroObj := zeroComplex
  zeroObj_from X f := congrArg ULift.up (k_zeroObj_from X f.down)
  zeroObj_to X f := congrArg ULift.up (k_zeroObj_to X f.down)
  shift := shiftComplex
  shiftMap f := ULift.up (kShift f.down)
  shiftMap_id X := congrArg ULift.up (k_shift_id X)
  shiftMap_comp g f := congrArg ULift.up (k_shift_comp g.down f.down)
  shiftMap_add f g := congrArg ULift.up (k_shift_add f.down g.down)
  unshift := unshiftComplex
  unshiftMap f := ULift.up (kUnshift f.down)
  unshiftMap_id X := congrArg ULift.up (k_unshift_id X)
  unshiftMap_comp g f := congrArg ULift.up (k_unshift_comp g.down f.down)
  unshiftMap_add f g := congrArg ULift.up (k_unshift_add f.down g.down)
  shiftUnshift X := ULift.up (mkK (cmShiftUnshift X))
  shiftUnshiftInv X := ULift.up (mkK (cmShiftUnshiftInv X))
  shiftUnshift_inv X := congrArg ULift.up (kIsoShiftUnshift X).to_inv
  shiftUnshift_inv' X := congrArg ULift.up (kIsoShiftUnshift X).inv_to
  shiftUnshift_nat f := congrArg ULift.up (k_shiftUnshift_nat f.down)
  unshiftShift X := ULift.up (mkK (cmUnshiftShift X))
  unshiftShiftInv X := ULift.up (mkK (cmUnshiftShiftInv X))
  unshiftShift_inv X := congrArg ULift.up (kIsoUnshiftShift X).to_inv
  unshiftShift_inv' X := congrArg ULift.up (kIsoUnshiftShift X).inv_to
  unshiftShift_nat f := congrArg ULift.up (k_unshiftShift_nat f.down)
  DistTri f g h := KDistTri f.down g.down h.down
  distTri_id X := kDistTri_id X
  distTri_cone f := by
    obtain ⟨Z, g, h, ht⟩ := kDistTri_cone f.down
    exact ⟨Z, ULift.up g, ULift.up h, ht⟩
  distTri_iso a aInv b bInv c cInv ha1 ha2 hb1 hb2 hc1 hc2 hbf hcg hch ht :=
    kDistTri_iso
      ⟨a.down, aInv.down, congrArg ULift.down ha1, congrArg ULift.down ha2⟩
      ⟨b.down, bInv.down, congrArg ULift.down hb1, congrArg ULift.down hb2⟩
      ⟨c.down, cInv.down, congrArg ULift.down hc1, congrArg ULift.down hc2⟩
      (congrArg ULift.down hbf) (congrArg ULift.down hcg) (congrArg ULift.down hch) ht
  distTri_rot ht := kDistTri_rot ht
  distTri_rot_inv ht := kDistTri_rot_inv ht
  distTri_morph a b ht ht' hbf := by
    obtain ⟨c, h1, h2⟩ := kDistTri_morph a.down b.down ht ht' (congrArg ULift.down hbf)
    exact ⟨ULift.up c, congrArg ULift.up h1, congrArg ULift.up h2⟩
  distTri_octa ht1 ht2 ht3 := by
    obtain ⟨u, v, a, b, c, d, e⟩ := kDistTri_octa ht1 ht2 ht3
    exact ⟨ULift.up u, ULift.up v, congrArg ULift.up a, congrArg ULift.up b,
      congrArg ULift.up c, congrArg ULift.up d, e⟩

private lemma intComplex0_id_ne_zero :
    cochainHomotopyCat.id intComplex0 ≠ cochainHomotopyCat.zero intComplex0 intComplex0 := by
  intro heq
  have hk : mkK (cmId intComplex0) = mkK (cmZero intComplex0 intComplex0) := congrArg ULift.down heq
  obtain ⟨s, hs_add, hs⟩ := ch_of_mkK_eq hk
  have h0 := hs (-1) (show (intComplex0.deg (-1 + 1)).carrier from (1 : Int))
  have hs0 : s (-1 + 1) (intComplex0.d (-1 + 1) (show (intComplex0.deg (-1 + 1)).carrier from (1 : Int))) =
      (intComplex0.deg (-1 + 1)).zero := ab_hom_zero (s (-1 + 1)) (hs_add (-1 + 1))
  rw [hs0] at h0
  change (1 : Int) + -(0 : Int) = (0 : Int) + (0 : Int) at h0
  omega

end HomotopyCategory

end OMA.P_mo_200042

/-! ## Section 6: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_200042.main :=
  ⟨fun r t0 t1 => ⟨OMA.P_mo_200042.glueTStructure r t0 t1, fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
   fun c3 t0 t1 t2 => OMA.P_mo_200042.glue3_assoc c3 t0 t1 t2,
   fun n {_D} ir ts => OMA.P_mo_200042.glueIterated n ir ts,
   ⟨OMA.P_mo_200042.cochainHomotopyCat,
    OMA.P_mo_200042.prodTriCat OMA.P_mo_200042.cochainHomotopyCat OMA.P_mo_200042.cochainHomotopyCat,
    OMA.P_mo_200042.prodTriCat OMA.P_mo_200042.cochainHomotopyCat OMA.P_mo_200042.cochainHomotopyCat,
    OMA.P_mo_200042.prodTriCat
      (OMA.P_mo_200042.prodTriCat OMA.P_mo_200042.cochainHomotopyCat OMA.P_mo_200042.cochainHomotopyCat)
      OMA.P_mo_200042.cochainHomotopyCat,
    rfl,
    ⟨OMA.P_mo_200042.intComplex0, OMA.P_mo_200042.intComplex0_id_ne_zero⟩,
    ⟨OMA.P_mo_200042.prodCompatible3Recollement OMA.P_mo_200042.cochainHomotopyCat⟩⟩⟩
