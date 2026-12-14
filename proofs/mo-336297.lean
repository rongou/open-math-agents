import OMAStatements.S_mo_336297
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/- Crux: There exist a topological space X : Type and an abelian sheaf F on X
   such that every element y of sheafCohomology F 2 equals zero, and there
   exists an element z of cechCohomology (F.cohomologyPresheaf 1) 1 with z ≠ 0.
   X is the face poset of the tetrahedron cut along an edge, with a bottom
   element, and F has stalk ℤ/2 at bottom and zero at every other point. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Limits.FormalCoproduct
open OMA.S_mo_336297

namespace OMA.CutTetrahedron

universe u

def Pt := ULift.{u} (Fin 16)

instance : OfNat Pt.{u} n := ⟨⟨OfNat.ofNat n⟩⟩
instance : Fintype Pt.{u} := inferInstanceAs (Fintype (ULift.{u} (Fin 16)))
instance : DecidableEq Pt.{u} := inferInstanceAs (DecidableEq (ULift.{u} (Fin 16)))

private def faces (p : Pt.{u}) : Finset Pt.{u} :=
  match (show ULift.{u} (Fin 16) from p).down.val with
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {0, 3}
  | 4 => {0, 4}
  | 5 => {0, 1, 2, 5}
  | 6 => {0, 1, 2, 6}
  | 7 => {0, 1, 3, 7}
  | 8 => {0, 1, 4, 8}
  | 9 => {0, 2, 3, 9}
  | 10 => {0, 2, 4, 10}
  | 11 => {0, 3, 4, 11}
  | 12 => {0, 1, 2, 3, 5, 7, 9, 12}
  | 13 => {0, 1, 2, 4, 6, 8, 10, 13}
  | 14 => {0, 1, 3, 4, 7, 8, 11, 14}
  | _ => {0, 2, 3, 4, 9, 10, 11, 15}

instance : LE Pt.{u} := ⟨fun a b => a ∈ faces b⟩
instance (a b : Pt.{u}) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a ∈ faces b))

private theorem faceRefl : ∀ a : Pt.{u}, a ≤ a := by decide
private theorem faceTrans : ∀ a b c : Pt.{u}, a ≤ b → b ≤ c → a ≤ c := by decide
private theorem faceAnti : ∀ a b : Pt.{u}, a ≤ b → b ≤ a → a = b := by decide

instance : PartialOrder Pt.{u} where
  le_refl := faceRefl
  le_trans := fun a b c => faceTrans a b c
  le_antisymm := fun a b => faceAnti a b

instance : TopologicalSpace Pt.{u} where
  IsOpen := IsLowerSet
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht _ _ h hst => ⟨hs h hst.1, ht h hst.2⟩
  isOpen_sUnion := fun _ hs _ _ h hmem => by
    obtain ⟨s, hs', hx⟩ := Set.mem_sUnion.mp hmem
    exact Set.mem_sUnion.mpr ⟨s, hs', hs s hs' h hx⟩

private def down (p : Pt.{u}) : Opens Pt.{u} :=
  ⟨{a | a ≤ p}, fun _ _ h hx => le_trans h hx⟩

private theorem down_le {p : Pt.{u}} {U : Opens Pt.{u}} (h : p ∈ U) : down.{u} p ≤ U :=
  fun _ hx => U.isOpen hx h

private theorem mem_down (p : Pt.{u}) : p ∈ down.{u} p := faceRefl p

private def triangle (i : Fin 4) : Pt.{u} :=
  match i.val with
  | 0 => 12
  | 1 => 13
  | 2 => 14
  | _ => 15

private def W (i : Fin 4) : Opens Pt.{u} := down.{u} (triangle.{u} i)

private theorem inTriangle : ∀ p : Pt.{u}, ∃ i : Fin 4, p ≤ triangle.{u} i := by decide

private def mainCover : OpenCover Pt.{u} :=
  ⟨Set.range W.{u}, fun p => by
    obtain ⟨i, hi⟩ := inTriangle p
    exact ⟨W.{u} i, ⟨i, rfl⟩, hi⟩⟩

private theorem pair01 : W.{u} 0 ⊓ W.{u} 1 = down.{u} 1 ⊔ down.{u} 2 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, p ≤ triangle.{u} 0 ∧ p ≤ triangle.{u} 1 → p ≤ 1 ∨ p ≤ 2 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 1 ∨ p ≤ 2 → p ≤ triangle.{u} 0 ∧ p ≤ triangle.{u} 1 by decide)

private theorem pairFaces : ∀ i j : Fin 4, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    ∃ a : Pt.{u}, ∀ p : Pt.{u}, (p ≤ triangle.{u} i ∧ p ≤ triangle.{u} j) ↔ p ≤ a := by decide

private theorem triangle_mem_iff : ∀ i j : Fin 4, triangle.{u} i ≤ triangle.{u} j ↔ i = j :=
  by decide

private theorem bottom_le : ∀ p : Pt.{u}, (0 : Pt.{u}) ≤ p := by decide

private def sections (U : Opens Pt.{u}) : AddSubgroup (PLift ((0 : Pt.{u}) ∈ U) → ULift.{u} (ZMod 2)) where
  carrier := {f | ∀ p : Pt.{u}, p ∈ U → p ≠ 0 → ∀ h, f h = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun hf hg p hp hn h => by
    simpa only [Pi.add_apply, hf p hp hn h, hg p hp hn h, add_zero]
  neg_mem' := fun hf p hp hn h => by
    exact show -_ = 0 by rw [hf p hp hn h, neg_zero]

private def examplePresh : Presh Pt.{u} where
  obj U := AddCommGrpCat.of (sections U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun x =>
        ⟨fun h => x.val ⟨f.unop.le h.down⟩, fun p hp hn h => x.property p (f.unop.le hp) hn _⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem exampleSheaf_condition : Presheaf.IsSheaf (Opens.grothendieckTopology Pt.{u})
    examplePresh := by
  classical
  let P : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of Pt.{u}) := examplePresh
  change P.IsSheaf
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P).2
  intro ι U s hs
  change (i : ι) → sections (U i) at s
  have compare (i j : ι) (hi : (0 : Pt.{u}) ∈ U i) (hj : (0 : Pt.{u}) ∈ U j) :
      (s i).val ⟨hi⟩ = (s j).val ⟨hj⟩ :=
    congrArg (fun x : sections (U i ⊓ U j) => x.val ⟨⟨hi, hj⟩⟩) (hs i j)
  let idx (h : (0 : Pt.{u}) ∈ iSup U) := (Opens.mem_iSup.mp h).choose
  have idx_mem (h : (0 : Pt.{u}) ∈ iSup U) : (0 : Pt.{u}) ∈ U (idx h) :=
    (Opens.mem_iSup.mp h).choose_spec
  let glue (h : PLift ((0 : Pt.{u}) ∈ iSup U)) := (s (idx h.down)).val ⟨idx_mem h.down⟩
  have glue_mem : glue ∈ sections (iSup U) := by
    intro p hp hn h
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hp
    have h0 := (U j).isOpen (bottom_le p) hj
    exact (compare _ j (idx_mem h.down) h0).trans ((s j).property p hj hn ⟨h0⟩)
  have glue_restrict : TopCat.Presheaf.IsGluing P U s
      (show sections (iSup U) from ⟨glue, glue_mem⟩) := by
    intro j
    apply Subtype.ext
    funext h
    exact compare _ j _ h.down
  refine ⟨⟨glue, glue_mem⟩, glue_restrict, ?_⟩
  intro t ht
  apply Subtype.ext
  funext h
  exact congrArg (fun x : sections (U (idx h.down)) => x.val ⟨idx_mem h.down⟩) (ht (idx h.down))

private def F : AbSheaf Pt.{u} := ⟨examplePresh, exampleSheaf_condition⟩

private theorem zero_section {U : Opens Pt.{u}} (p : Pt.{u}) (hp : p ∈ U) (hn : p ≠ 0)
    (x : F.{u}.obj.obj (op U)) : x = 0 := by
  apply Subtype.ext
  funext h
  exact x.property p hp hn h

private theorem bottom_faces : ∀ p : Pt.{u}, p ≤ 0 → p = 0 := by decide

private def bottomSection : F.{u}.obj.obj (op (down.{u} 0)) :=
  ⟨fun _ => 1, fun p hp hn _ => False.elim (hn (bottom_faces p hp))⟩

private theorem bottomSection_ne : bottomSection.{u} ≠ 0 := by
  intro h
  have h' := congrArg (fun x : sections (down.{u} 0) => x.val ⟨mem_down 0⟩) h
  exact one_ne_zero (show (1 : ULift.{u} (ZMod 2)) = 0 from h')

private noncomputable abbrev FreeOpen (U : Opens Pt.{u}) : AbSheaf Pt.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology Pt.{u}) AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

set_option maxHeartbeats 160000 in
private theorem sectionHom_natural {G H : AbSheaf Pt.{u}} (f : G ⟶ H) (U : Opens Pt.{u})
    (x : G.obj.obj (op U)) :
    sectionHom G (op U) x ≫ f = sectionHom H (op U) (f.hom.app (op U) x) := by
  simp only [sectionHom, Equiv.trans_apply, unop_op]
  erw [← Adjunction.homEquiv_naturality_right_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 2
  exact (Equiv.eq_symm_apply _).2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)

set_option maxHeartbeats 160000 in
private theorem projective_down (p : Pt.{u}) : Projective (FreeOpen (down.{u} p)) := by
  constructor
  intro G H f g hg
  let x := (sectionHom H (op (down.{u} p))).symm f
  haveI : Sheaf.IsLocallySurjective g :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat g).2 hg
  have h := Presheaf.imageSieve_mem (Opens.grothendieckTopology Pt.{u}) g.hom x
  obtain ⟨U, inc, ⟨s, hs⟩, hp⟩ := h p (mem_down p)
  have hi : U = down.{u} p := le_antisymm inc.le (down_le hp)
  subst U
  have hi : inc = 𝟙 _ := Subsingleton.elim _ _
  subst inc
  refine ⟨sectionHom G _ s, ?_⟩
  change sectionHom G (op (down.{u} p)) s ≫ g = f
  rw [sectionHom_natural g (down.{u} p) s]
  have hs' : g.hom.app (op (down.{u} p)) s = x := by simpa using hs
  rw [hs']
  exact Equiv.apply_symm_apply _ _

set_option maxHeartbeats 160000 in
private theorem higher_down (p : Pt.{u}) (n : ℕ) (x : F.{u}.H' (n + 1) (down.{u} p)) : x = 0 := by
  letI := projective_down p
  change Abelian.Ext (FreeOpen (down.{u} p)) F.{u} (n + 1) at x
  exact Abelian.Ext.eq_zero_of_projective x

private noncomputable def H0Equiv (U : Opens Pt.{u}) : (F.{u}.H' 0 U : Type u) ≃ F.{u}.obj.obj (op U) :=
  Abelian.Ext.homEquiv₀.trans (sectionHom F.{u} (op U)).symm

private theorem H0_zero {U : Opens Pt.{u}} (p : Pt.{u}) (hp : p ∈ U) (hn : p ≠ 0)
    (x : F.{u}.H' 0 U) : x = 0 := by
  apply (H0Equiv U).injective
  rw [zero_section p hp hn ((H0Equiv U) x), zero_section p hp hn ((H0Equiv U) 0)]

set_option maxHeartbeats 200000 in
private theorem mvVanish (U V : Opens Pt.{u}) (n : ℕ)
    (h₁ : ∀ x : F.{u}.H' n (U ⊓ V), x = 0)
    (h₂ : ∀ x : F.{u}.H' (n + 1) U, x = 0)
    (h₃ : ∀ x : F.{u}.H' (n + 1) V, x = 0)
    (x : F.{u}.H' (n + 1) (U ⊔ V)) : x = 0 := by
  let S := Opens.mayerVietorisSquare U V
  have he := (S.sequence_exact F.{u} n (n + 1) rfl).exact 2
  have hx : S.toBiprod F.{u} (n + 1) x = 0 := by
    let a : F.{u}.H' (n + 1) U := (F.{u}.cohomologyPresheaf (n + 1)).map S.f₂₄.op x
    let b : F.{u}.H' (n + 1) V := (F.{u}.cohomologyPresheaf (n + 1)).map S.f₃₄.op x
    exact (S.toBiprod_apply (F := F.{u}) x).trans
      ((congrArg (fun t : F.{u}.H' (n + 1) U × F.{u}.H' (n + 1) V =>
        (AddCommGrpCat.biprodIsoProd _ _).inv t) (Prod.ext (h₂ a) (h₃ b))).trans (map_zero _))
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 he x hx
  change S.δ F.{u} n (n + 1) rfl y = x at hy
  exact hy.symm.trans ((congrArg (S.δ F.{u} n (n + 1) rfl) (h₁ y)).trans (map_zero _))

private theorem down12 : down.{u} 1 ⊓ down.{u} 2 = down.{u} 0 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, p ≤ 1 ∧ p ≤ 2 → p ≤ 0 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 0 → p ≤ 1 ∧ p ≤ 2 by decide)

set_option maxHeartbeats 200000 in
private theorem cutPair_class : ∃ e : F.{u}.H' 1 (W.{u} 0 ⊓ W.{u} 1), e ≠ 0 := by
  rw [pair01]
  let S := Opens.mayerVietorisSquare (down.{u} 1) (down.{u} 2)
  have h0 (t : F.{u}.H' 0 (down.{u} 1 ⊓ down.{u} 2)) (ht : S.δ F.{u} 0 1 rfl t = 0) : t = 0 := by
    have he := (S.sequence_exact F.{u} 0 1 rfl).exact 1
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 he t ht
    change S.fromBiprod F.{u} 0 y = t at hy
    let e := (AddCommGrpCat.biprodIsoProd (F.{u}.H' 0 (down.{u} 1))
      (F.{u}.H' 0 (down.{u} 2))).addCommGroupIsoToAddEquiv
    have h₁ : ∀ a : F.{u}.H' 0 (down.{u} 1), a = 0 :=
      H0_zero 1 (mem_down 1) (by decide)
    have h₂ : ∀ a : F.{u}.H' 0 (down.{u} 2), a = 0 :=
      H0_zero 2 (mem_down 2) (by decide)
    have hprod : e y = e 0 := by
      apply Prod.ext
      · exact (h₁ _).trans (h₁ _).symm
      · exact (h₂ _).trans (h₂ _).symm
    exact hy.symm.trans ((congrArg (S.fromBiprod F.{u} 0) (e.injective hprod)).trans (map_zero _))
  by_contra he
  push_neg at he
  have hz : ∀ t : F.{u}.H' 0 (down.{u} 1 ⊓ down.{u} 2), t = 0 := fun t => h0 t (he _)
  have hz' : ∀ t : F.{u}.H' 0 (down.{u} 0), t = 0 := down12 ▸ hz
  exact bottomSection_ne ((H0Equiv _).symm.injective ((hz' _).trans (hz' _).symm))

private theorem join02 : W.{u} 0 ⊓ W.{u} 2 = down.{u} 7 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, p ≤ 12 ∧ p ≤ 14 → p ≤ 7 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 7 → p ≤ 12 ∧ p ≤ 14 by decide)

private theorem join023 : (W.{u} 0 ⊔ W.{u} 2) ⊓ W.{u} 3 = down.{u} 9 ⊔ down.{u} 11 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, (p ≤ 12 ∨ p ≤ 14) ∧ p ≤ 15 → p ≤ 9 ∨ p ≤ 11 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 9 ∨ p ≤ 11 → (p ≤ 12 ∨ p ≤ 14) ∧ p ≤ 15 by decide)

private theorem join0231 : (W.{u} 0 ⊔ W.{u} 2 ⊔ W.{u} 3) ⊓ W.{u} 1 = down.{u} 8 ⊔ down.{u} 10 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, ((p ≤ 12 ∨ p ≤ 14) ∨ p ≤ 15) ∧ p ≤ 13 →
      p ≤ 8 ∨ p ≤ 10 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 8 ∨ p ≤ 10 →
      ((p ≤ 12 ∨ p ≤ 14) ∨ p ≤ 15) ∧ p ≤ 13 by decide)

private theorem edgesMeet3 : down.{u} 9 ⊓ down.{u} 11 = down.{u} 3 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, p ≤ 9 ∧ p ≤ 11 → p ≤ 3 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 3 → p ≤ 9 ∧ p ≤ 11 by decide)

private theorem edgesMeet4 : down.{u} 8 ⊓ down.{u} 10 = down.{u} 4 := by
  apply le_antisymm
  · exact (show ∀ p : Pt.{u}, p ≤ 8 ∧ p ≤ 10 → p ≤ 4 by decide)
  · exact (show ∀ p : Pt.{u}, p ≤ 4 → p ≤ 8 ∧ p ≤ 10 by decide)

private theorem allTriangles : W.{u} 0 ⊔ W.{u} 2 ⊔ W.{u} 3 ⊔ W.{u} 1 = ⊤ := by
  apply le_antisymm le_top
  intro p _
  exact (show ∀ p : Pt.{u}, ((p ≤ 12 ∨ p ≤ 14) ∨ p ≤ 15) ∨ p ≤ 13 by decide) p

private theorem top_local_zero : ∀ x : F.{u}.H' 2 (⊤ : Opens Pt.{u}), x = 0 := by
  rw [← allTriangles]
  apply mvVanish _ _ 1 _ _ (higher_down _ 1)
  · change ∀ x : F.{u}.H' 1 ((W.{u} 0 ⊔ W.{u} 2 ⊔ W.{u} 3) ⊓ W.{u} 1), x = 0
    rw [join0231]
    apply mvVanish _ _ 0 _ (higher_down _ 0) (higher_down _ 0)
    rw [edgesMeet4]
    exact H0_zero 4 (mem_down 4) (by decide)
  · apply mvVanish _ _ 1 _ _ (higher_down _ 1)
    · change ∀ x : F.{u}.H' 1 ((W.{u} 0 ⊔ W.{u} 2) ⊓ W.{u} 3), x = 0
      rw [join023]
      apply mvVanish _ _ 0 _ (higher_down _ 0) (higher_down _ 0)
      rw [edgesMeet3]
      exact H0_zero 3 (mem_down 3) (by decide)
    · apply mvVanish _ _ 1 _ (higher_down _ 1) (higher_down _ 1)
      change ∀ x : F.{u}.H' 1 (W.{u} 0 ⊓ W.{u} 2), x = 0
      rw [join02]
      exact higher_down _ 0

private noncomputable abbrev J := Opens.grothendieckTopology Pt.{u}
private noncomputable abbrev Zsheaf :=
  (constantSheaf J.{u} AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

set_option maxHeartbeats 1000000 in
private noncomputable def topFree : Zsheaf.{u} ≅ FreeOpen (⊤ : Opens Pt.{u}) := by
  let T : Opens Pt.{u} := ⊤
  let Ev : AbSheaf Pt.{u} ⥤ Type u :=
    sheafToPresheaf J.{u} AddCommGrpCat ⋙ (evaluation _ _).obj (op T) ⋙ forget _
  let e₁ : Ev.CorepresentableBy Zsheaf :=
    { homEquiv := fun {G} =>
        (Abelian.Ext.homEquiv₀ (X := Zsheaf.{u}) (Y := G)).symm.trans
          (Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal T)).toEquiv
      homEquiv_comp := by
        intro G H g f
        change Sheaf.H.equiv₀ H _ (Abelian.Ext.mk₀ (f ≫ g)) =
          g.hom.app (op T) (Sheaf.H.equiv₀ G _ (Abelian.Ext.mk₀ f))
        exact (congrArg (Sheaf.H.equiv₀ H (isTerminalTop : IsTerminal T))
          (Abelian.Ext.mk₀_comp_mk₀ f g).symm).trans
            (Sheaf.H.equiv₀_naturality (isTerminalTop : IsTerminal T) g
              (Abelian.Ext.mk₀ f)).symm }
  let e₂ : Ev.CorepresentableBy (FreeOpen T) :=
    { homEquiv := fun {G} => (sectionHom G (op T)).symm
      homEquiv_comp := by
        intro G H g f
        apply (sectionHom H (op T)).injective
        let x := (sectionHom G (op T)).symm f
        exact (Equiv.apply_symm_apply _ _).trans
          ((congrArg (fun a => a ≫ g) (Equiv.apply_symm_apply (sectionHom G (op T)) f)).symm.trans
            (sectionHom_natural g T x)) }
  exact e₁.uniqueUpToIso e₂

set_option maxHeartbeats 200000 in
private theorem global_zero (x : sheafCohomology F.{u} 2) : x = 0 := by
  change Abelian.Ext Zsheaf.{u} F.{u} 2 at x
  let y : F.{u}.H' 2 (⊤ : Opens Pt.{u}) :=
    (Abelian.Ext.mk₀ topFree.{u}.inv).comp x (zero_add 2)
  have hy : y = 0 := top_local_zero y
  have h := congrArg (fun (z : Abelian.Ext (FreeOpen (⊤ : Opens Pt.{u})) F.{u} 2) =>
    (Abelian.Ext.mk₀ topFree.{u}.hom).comp z (zero_add 2)) hy
  change (Abelian.Ext.mk₀ topFree.{u}.hom).comp
      ((Abelian.Ext.mk₀ topFree.{u}.inv).comp x (zero_add 2)) (zero_add 2) = _ at h
  simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp] using
    h.trans (Abelian.Ext.comp_zero (Abelian.Ext.mk₀ topFree.{u}.hom) F.{u} 2 2 (zero_add 2))

private noncomputable abbrev P := F.{u}.cohomologyPresheaf 1

private abbrev Tuple (S : OpenCover Pt.{u}) (n : ℕ) := Fin (n + 1) → S.val

private noncomputable abbrev meet {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n) :=
  (intersections S n).obj k

private noncomputable abbrev groups (S : OpenCover Pt.{u}) (n : ℕ) (k : Tuple S n) :=
  P.{u}.obj (op (meet k))

private theorem meet_le {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n) (i : Fin (n + 1)) :
    meet k ≤ (k i).val := (Pi.π (fun j => (k j).val) i).le

private theorem le_meet {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n) {V : Opens Pt.{u}}
    (h : ∀ i, V ≤ (k i).val) : V ≤ meet k :=
  (Pi.lift (f := fun i => (k i).val) (fun i => homOfLE (h i))).le

private noncomputable def value {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n)
    {V : Opens Pt.{u}} (h : V ≤ meet k) : (coverComplex P.{u} S).X n ⟶ P.{u}.obj (op V) :=
  coverComponent P.{u} S n k ≫ P.{u}.map (homOfLE h).op

private theorem value_self {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n)
    (x : (coverComplex P.{u} S).X n) : value k le_rfl x = coverComponent P.{u} S n k x := by
  simp [value]

private theorem value_factor {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n)
    {U V : Opens Pt.{u}} (hu : U ≤ meet k) (hv : V ≤ U) :
    value k (hv.trans hu) = value k hu ≫ P.{u}.map (homOfLE hv).op := by
  unfold value
  rw [Category.assoc, ← P.{u}.map_comp]
  rfl

private theorem value_congr {S : OpenCover Pt.{u}} {n : ℕ} {k k' : Tuple S n} (hk : k = k')
    {V : Opens Pt.{u}} (h : V ≤ meet k) (h' : V ≤ meet k') : value k h = value k' h' := by
  subst k'
  rfl

private theorem value_principal {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S n)
    {p : Pt.{u}} {V : Opens Pt.{u}} (hp : down.{u} p ≤ meet k) (hv : V ≤ down.{u} p)
    (x : (coverComplex P.{u} S).X n) : value k (hv.trans hp) x = 0 := by
  rw [value_factor k hp hv, ConcreteCategory.comp_apply]
  exact (congrArg (P.{u}.map (homOfLE hv).op) (higher_down p 0 (value k hp x))).trans (map_zero _)

private abbrev one {α : Type u} (a : α) : Fin 1 → α := ![a]
private abbrev two {α : Type u} (a b : α) : Fin 2 → α := ![a, b]
private abbrev three {α : Type u} (a b c : α) : Fin 3 → α := ![a, b, c]

private def drop {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S (n+1)) (j : Fin (n+2)) :
    Tuple S n := k ∘ j.succAbove

private theorem le_drop {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S (n+1)) (j : Fin (n+2)) :
    meet k ≤ meet (drop k j) :=
  le_meet _ fun i => meet_le k (j.succAbove i)

set_option maxHeartbeats 240000 in
private theorem value_coface {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S (n+1))
    (j : Fin (n+2)) {V : Opens Pt.{u}} (h : V ≤ meet k) :
    ((cechSections P.{u}).obj (op (coverFamily S))).δ j ≫ value k h =
      value (drop k j) (h.trans (le_drop k j)) := by
  unfold value coverComponent
  erw [← Category.assoc]
  change (Pi.lift (f := groups S (n+1)) (fun i => Pi.π (groups S n) (drop i j) ≫ P.{u}.map
    (((coverFamily S).mapPower (Fin.succAbove j)).φ i).op)) ≫ Pi.π (groups S (n+1)) k ≫
      P.{u}.map (homOfLE h).op = _
  rw [Pi.lift_π_assoc, Category.assoc]
  change Pi.π (groups S n) (drop k j) ≫
      P.{u}.map (homOfLE (le_drop k j)).op ≫ P.{u}.map (homOfLE h).op =
    Pi.π (groups S n) (drop k j) ≫ P.{u}.map (homOfLE (h.trans (le_drop k j))).op
  exact congrArg (fun q : P.{u}.obj (op (meet (drop k j))) ⟶ P.{u}.obj (op V) =>
    Pi.π (groups S n) (drop k j) ≫ q)
    (P.{u}.map_comp (homOfLE (le_drop k j)).op (homOfLE h).op).symm

set_option maxHeartbeats 600000 in
private theorem value_d {S : OpenCover Pt.{u}} {n : ℕ} (k : Tuple S (n+1))
    {V : Opens Pt.{u}} (h : V ≤ meet k) (x : (coverComplex P.{u} S).X n) :
    value k h ((coverComplex P.{u} S).d n (n+1) x) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • value (drop k j) (h.trans (le_drop k j)) x := by
  let Q : CosimplicialObject AddCommGrpCat.{u} := (cechSections P.{u}).obj (op (coverFamily S))
  let A : AddCommGrpCat.{u} := Q.obj (SimplexCategory.mk n)
  let B : AddCommGrpCat.{u} := Q.obj (SimplexCategory.mk (n+1))
  let D := P.{u}.obj (op V)
  let v : B ⟶ D := value k h
  let face (j : Fin (n+2)) : A ⟶ B := Q.δ j
  let x' : A := x
  let ev : (A ⟶ B) →+ D :=
    { toFun := fun f => v.hom (f.hom x')
      map_add' := fun f g => map_add v.hom (f.hom x') (g.hom x')
      map_zero' := map_zero v.hom }
  have hd : (coverComplex P.{u} S).d n (n + 1) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • face j :=
    CochainComplex.of_d (fun m => Q.obj (SimplexCategory.mk m))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD Q) n
  change ev ((coverComplex P.{u} S).d n (n+1)) = _
  refine (congrArg ev hd).trans ((map_sum ev _ _).trans ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine (map_zsmul ev ((-1 : ℤ) ^ (j : ℕ)) (face j)).trans ?_
  exact congrArg (fun w : D => (-1 : ℤ) ^ (j : ℕ) • w)
    (ConcreteCategory.congr_hom (value_coface k j h) x)

private theorem drop_two {α : Type u} (a b : α) :
    (two a b ∘ (0 : Fin 2).succAbove = one b) ∧
      (two a b ∘ (1 : Fin 2).succAbove = one a) := by
  constructor <;> funext i <;> fin_cases i <;> rfl

private theorem drop_three {α : Type u} (a b c : α) :
    (three a b c ∘ (0 : Fin 3).succAbove = two b c) ∧
      (three a b c ∘ (1 : Fin 3).succAbove = two a c) ∧
      (three a b c ∘ (2 : Fin 3).succAbove = two a b) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

private theorem le_one {S : OpenCover Pt.{u}} (a : S.val) {V : Opens Pt.{u}} (h : V ≤ a.val) :
    V ≤ meet (one a) := le_meet _ (fun i => by fin_cases i; exact h)

private theorem le_two {S : OpenCover Pt.{u}} (a b : S.val) {V : Opens Pt.{u}}
    (ha : V ≤ a.val) (hb : V ≤ b.val) : V ≤ meet (two a b) :=
  le_meet _ (fun i => by fin_cases i; exacts [ha, hb])

private theorem le_three {S : OpenCover Pt.{u}} (a b c : S.val) {V : Opens Pt.{u}}
    (ha : V ≤ a.val) (hb : V ≤ b.val) (hc : V ≤ c.val) : V ≤ meet (three a b c) :=
  le_meet _ (fun i => by fin_cases i; exacts [ha, hb, hc])

private theorem value_d₀ {S : OpenCover Pt.{u}} (a b : S.val) {V : Opens Pt.{u}}
    (ha : V ≤ a.val) (hb : V ≤ b.val) (x : (coverComplex P.{u} S).X 0) :
    value (two a b) (le_two a b ha hb) ((coverComplex P.{u} S).d 0 1 x) =
      value (one b) (le_one b hb) x - value (one a) (le_one a ha) x := by
  rw [value_d, Fin.sum_univ_two]
  simp only [drop, (drop_two a b).1, (drop_two a b).2, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private theorem value_d₁ {S : OpenCover Pt.{u}} (a b c : S.val) {V : Opens Pt.{u}}
    (ha : V ≤ a.val) (hb : V ≤ b.val) (hc : V ≤ c.val) (x : (coverComplex P.{u} S).X 1) :
    value (three a b c) (le_three a b c ha hb hc) ((coverComplex P.{u} S).d 1 2 x) =
      value (two b c) (le_two b c hb hc) x - value (two a c) (le_two a c ha hc) x +
        value (two a b) (le_two a b ha hb) x := by
  rw [value_d, Fin.sum_univ_three]
  simp only [drop, (drop_three a b c).1, (drop_three a b c).2.1, (drop_three a b c).2.2,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_sq, one_pow, one_zsmul,
    neg_one_zsmul, sub_eq_add_neg, add_assoc]

private noncomputable abbrev Cut := W.{u} 0 ⊓ W.{u} 1

private noncomputable def pick (S : OpenCover Pt.{u}) (i : Fin 4) : S.val :=
  ⟨(S.property (triangle.{u} i)).choose, (S.property (triangle.{u} i)).choose_spec.1⟩

private theorem pick_le (S : OpenCover Pt.{u}) (i : Fin 4) : W.{u} i ≤ (pick S i).val :=
  down_le (S.property (triangle.{u} i)).choose_spec.2

private noncomputable abbrev atCut {S : OpenCover Pt.{u}} (a b : S.val)
    (ha : W.{u} 0 ≤ a.val) (hb : W.{u} 1 ≤ b.val) :=
  value (two a b) (le_two a b (inf_le_left.trans ha) (inf_le_right.trans hb))

set_option maxHeartbeats 300000 in
private theorem atCut_indep {S : OpenCover Pt.{u}} (a a' b b' : S.val)
    (ha : W.{u} 0 ≤ a.val) (ha' : W.{u} 0 ≤ a'.val) (hb : W.{u} 1 ≤ b.val) (hb' : W.{u} 1 ≤ b'.val)
    (x : (coverComplex P.{u} S).X 1) (hx : (coverComplex P.{u} S).d 1 2 x = 0) :
    atCut a b ha hb x = atCut a' b' ha' hb' x := by
  have hleft : Cut.{u} ≤ a.val := inf_le_left.trans ha
  have hleft' : Cut.{u} ≤ a'.val := inf_le_left.trans ha'
  have hright : Cut.{u} ≤ b.val := inf_le_right.trans hb
  have hright' : Cut.{u} ≤ b'.val := inf_le_right.trans hb'
  have hz₁ := congrArg (value (three a a' b) (le_three a a' b hleft hleft' hright)) hx
  have hz₂ := congrArg (value (three a' b b') (le_three a' b b' hleft' hright hright')) hx
  have h₁ := value_principal (two a a') (le_two a a' ha ha') (inf_le_left : Cut.{u} ≤ W.{u} 0) x
  have h₂ := value_principal (two b b') (le_two b b' hb hb') (inf_le_right : Cut.{u} ≤ W.{u} 1) x
  rw [value_d₁ a a' b hleft hleft' hright, map_zero, h₁, add_zero] at hz₁
  rw [value_d₁ a' b b' hleft' hright hright', map_zero, h₂, zero_sub, neg_add_eq_sub] at hz₂
  exact (sub_eq_zero.mp hz₁).symm.trans (sub_eq_zero.mp hz₂)

private noncomputable def evalCover (S : OpenCover Pt.{u}) :
    (coverComplex P.{u} S).cycles 1 ⟶ P.{u}.obj (op Cut.{u}) :=
  (coverComplex P.{u} S).iCycles 1 ≫ atCut (pick S 0) (pick S 1) (pick_le S 0) (pick_le S 1)

set_option maxHeartbeats 240000 in
private theorem eval_boundary (S : OpenCover Pt.{u}) :
    ((coverComplex P.{u} S).sc 1).toCycles ≫ evalCover S = 0 := by
  let K := coverComplex P.{u} S
  change (K.sc 1).toCycles ≫ (K.sc 1).iCycles ≫ _ = _
  erw [← Category.assoc, ShortComplex.toCycles_i]
  change K.d ((ComplexShape.up ℕ).prev 1) 1 ≫ _ = _
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  suffices H : ∀ m : ℕ, m = 0 → K.d m 1 ≫ atCut (pick S 0) (pick S 1) (pick_le S 0) (pick_le S 1) = 0 by
    exact H _ hprev
  intro m hm
  subst m
  apply AddCommGrpCat.hom_ext
  ext x
  let a := pick S 0
  let b := pick S 1
  have ha : Cut.{u} ≤ a.val := inf_le_left.trans (pick_le S 0)
  have hb : Cut.{u} ≤ b.val := inf_le_right.trans (pick_le S 1)
  change value (two a b) (le_two a b ha hb) (K.d 0 1 x) = 0
  exact (value_d₀ a b ha hb x).trans (sub_eq_zero.mpr
    ((value_principal (one b) (le_one b (pick_le S 1)) (inf_le_right : Cut.{u} ≤ W.{u} 1) x).trans
      (value_principal (one a) (le_one a (pick_le S 0)) (inf_le_left : Cut.{u} ≤ W.{u} 0) x).symm))

private noncomputable def evalHomology (S : OpenCover Pt.{u}) :
    (coverComplex P.{u} S).homology 1 ⟶ P.{u}.obj (op Cut.{u}) :=
  ((coverComplex P.{u} S).sc 1).descHomology (evalCover S) (eval_boundary S)

private abbrev Covers := InducedCategory (FormalCoproduct (Opens Pt.{u})) (coverFamily (X := Pt.{u}))

private noncomputable abbrev asRefinement {S T : Covers.{u}} (f : op S ⟶ op T) :
    coverFamily T ⟶ coverFamily S :=
  (inducedFunctor (coverFamily (X := Pt.{u}))).map f.unop

private noncomputable abbrev refineChain {S T : Covers.{u}} (f : op S ⟶ op T) :
    coverComplex P.{u} S ⟶ coverComplex P.{u} T :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map ((cechSections P.{u}).map (asRefinement f).op)

set_option maxHeartbeats 250000 in
private theorem value_refinement {S T : Covers.{u}} (f : op S ⟶ op T) {n : ℕ}
    (k : Tuple T n) {V : Opens Pt.{u}} (h : V ≤ meet k) :
    (refineChain f).f n ≫ value k h =
      value ((asRefinement f).f ∘ k)
        (le_meet _ fun i => h.trans ((meet_le k i).trans ((asRefinement f).φ (k i)).le)) := by
  unfold value coverComponent
  erw [← Category.assoc]
  change (Pi.lift (f := groups T n) (fun i => Pi.π (groups S n) ((asRefinement f).f ∘ i) ≫ P.{u}.map
    ((FormalCoproduct.powerMap (asRefinement f) (Fin (n + 1))).φ i).op)) ≫ Pi.π (groups T n) k ≫
      P.{u}.map (homOfLE h).op = _
  rw [Pi.lift_π_assoc, Category.assoc]
  let j := (asRefinement f).f ∘ k
  have hmk : meet k ≤ meet j := le_meet _ fun i => (meet_le k i).trans ((asRefinement f).φ (k i)).le
  change Pi.π (groups S n) j ≫ P.{u}.map (homOfLE hmk).op ≫ P.{u}.map (homOfLE h).op =
    Pi.π (groups S n) j ≫ P.{u}.map (homOfLE (h.trans hmk)).op
  exact congrArg (fun q : P.{u}.obj (op (meet j)) ⟶ P.{u}.obj (op V) =>
    Pi.π (groups S n) j ≫ q)
    (P.{u}.map_comp (homOfLE hmk).op (homOfLE h).op).symm

set_option maxHeartbeats 450000 in
private theorem eval_natural {S T : Covers.{u}} (f : op S ⟶ op T) :
    HomologicalComplex.homologyMap (refineChain f) 1 ≫ evalHomology T = evalHomology S := by
  rw [← cancel_epi ((coverComplex P.{u} S).homologyπ 1)]
  erw [HomologicalComplex.homologyπ_naturality_assoc]
  change HomologicalComplex.cyclesMap (refineChain f) 1 ≫
    ((coverComplex P.{u} T).sc 1).homologyπ ≫ evalHomology T =
    ((coverComplex P.{u} S).sc 1).homologyπ ≫ evalHomology S
  unfold evalHomology
  erw [ShortComplex.π_descHomology, ShortComplex.π_descHomology]
  change HomologicalComplex.cyclesMap (refineChain f) 1 ≫ evalCover T = evalCover S
  unfold evalCover
  erw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  unfold atCut
  let k := two (pick T 0) (pick T 1)
  have hk : Cut.{u} ≤ meet k := le_two _ _ (inf_le_left.trans (pick_le T 0)) (inf_le_right.trans (pick_le T 1))
  let l := (coverComplex P.{u} S).iCycles 1
  change l ≫ (refineChain f).f 1 ≫ value k hk = _
  refine (congrArg (fun q : (coverComplex P.{u} S).X 1 ⟶ P.{u}.obj (op Cut.{u}) => l ≫ q)
    (value_refinement f k hk)).trans ?_
  apply AddCommGrpCat.hom_ext
  ext c
  let a := pick T 0
  let b := pick T 1
  let r := asRefinement f
  have ht : r.f ∘ two a b = two (r.f a) (r.f b) := by
    funext i
    fin_cases i <;> rfl
  change value (r.f ∘ two a b) _ ((coverComplex P.{u} S).iCycles 1 c) =
    atCut (pick S 0) (pick S 1) (pick_le S 0) (pick_le S 1) ((coverComplex P.{u} S).iCycles 1 c)
  have hh : (coverComplex P.{u} S).d 1 2 ((coverComplex P.{u} S).iCycles 1 c) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.iCycles_d (coverComplex P.{u} S) 1 2) c
  have ha : W.{u} 0 ≤ (r.f a).val := (pick_le T 0).trans (r.φ a).le
  have hb : W.{u} 1 ≤ (r.f b).val := (pick_le T 1).trans (r.φ b).le
  have hm : Cut.{u} ≤ meet (two (r.f a) (r.f b)) :=
    le_two (r.f a) (r.f b) (inf_le_left.trans ha) (inf_le_right.trans hb)
  refine (ConcreteCategory.congr_hom (value_congr ht _ hm) _).trans ?_
  exact atCut_indep (r.f a) (pick S 0) (r.f b) (pick S 1)
    ha (pick_le S 0) hb (pick_le S 1) _ hh

private noncomputable def evalCocone : Cocone (coverHomologyDiagram P.{u} 1) :=
    { pt := P.{u}.obj (op Cut.{u})
      ι :=
        { app := fun S => evalHomology S.unop
          naturality := by
            intro S T f
            change HomologicalComplex.homologyMap (refineChain (S := S.unop) (T := T.unop) f) 1 ≫
              evalHomology T.unop = evalHomology S.unop ≫ 𝟙 _
            erw [Category.comp_id]
            exact eval_natural f } }

private noncomputable def evalColimit : cechCohomology P.{u} 1 ⟶ P.{u}.obj (op Cut.{u}) :=
  colimit.desc (coverHomologyDiagram P.{u} 1) evalCocone

set_option maxHeartbeats 200000 in
private theorem eval_cechClass (S : OpenCover Pt.{u}) (c : (coverComplex P.{u} S).cycles 1) :
    evalColimit.{u} (cechClass P.{u} S 1 c) = evalCover S c := by
  have hi := colimit.ι_desc evalCocone (op S)
  exact (ConcreteCategory.congr_hom hi ((coverComplex P.{u} S).homologyπ 1 c)).trans
    (ConcreteCategory.congr_hom (ShortComplex.π_descHomology ((coverComplex P.{u} S).sc 1) (evalCover S) (eval_boundary S)) c)

private def member (i : Fin 4) : mainCover.{u}.val := ⟨W.{u} i, i, rfl⟩

private theorem member_surj (a : mainCover.{u}.val) : ∃ i, member.{u} i = a := by
  obtain ⟨i, hi⟩ := a.property
  exact ⟨i, Subtype.ext hi⟩

private theorem member_ne : member.{u} 0 ≠ member.{u} 1 := by
  intro h
  have hW : W.{u} 0 = W.{u} 1 := congrArg Subtype.val h
  exact (by decide : (0 : Fin 4) ≠ 1) ((triangle_mem_iff 0 1).mp
    (show triangle.{u} 0 ∈ W.{u} 1 from hW ▸ mem_down (triangle.{u} 0)))

private noncomputable def coord (e : P.{u}.obj (op Cut.{u})) (a b : mainCover.{u}.val)
    {V : Opens Pt.{u}} (ha : V ≤ a.val) (hb : V ≤ b.val) : P.{u}.obj (op V) := by
  classical
  exact if h : a = member.{u} 0 ∧ b = member.{u} 1 then
    P.{u}.map (homOfLE (show V ≤ Cut.{u} from le_inf
      (show V ≤ (member.{u} 0).val by simpa only [h.1] using ha)
      (show V ≤ (member.{u} 1).val by simpa only [h.2] using hb))).op e
  else if h : a = member.{u} 1 ∧ b = member.{u} 0 then
    -(P.{u}.map (homOfLE (show V ≤ Cut.{u} from le_inf
      (show V ≤ (member.{u} 0).val by simpa only [h.2] using hb)
      (show V ≤ (member.{u} 1).val by simpa only [h.1] using ha))).op e)
  else 0

private theorem coord_restrict (e : P.{u}.obj (op Cut.{u})) (a b : mainCover.{u}.val)
    {U V : Opens Pt.{u}} (h : V ≤ U) (ha : U ≤ a.val) (hb : U ≤ b.val) :
    P.{u}.map (homOfLE h).op (coord e a b ha hb) = coord e a b (h.trans ha) (h.trans hb) := by
  classical
  unfold coord
  split_ifs
  · rw [← ConcreteCategory.comp_apply, ← P.{u}.map_comp]
    rfl
  · rw [map_neg, ← ConcreteCategory.comp_apply, ← P.{u}.map_comp]
    rfl
  · exact map_zero _

private noncomputable def cochainSource (e : P.{u}.obj (op Cut.{u})) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (coverComplex P.{u} mainCover.{u}).X 1 :=
  Pi.lift fun k : Tuple mainCover.{u} 1 => AddCommGrpCat.ofHom
    (uliftZMultiplesHom _ (coord e (k 0) (k 1) (meet_le k 0) (meet_le k 1)))

private noncomputable def testCochain (e : P.{u}.obj (op Cut.{u})) : (coverComplex P.{u} mainCover.{u}).X 1 :=
  cochainSource e ⟨1⟩

set_option maxHeartbeats 300000 in
private theorem value_test (e : P.{u}.obj (op Cut.{u})) (a b : mainCover.{u}.val)
    {V : Opens Pt.{u}} (ha : V ≤ a.val) (hb : V ≤ b.val) :
    value (two a b) (le_two a b ha hb) (testCochain e) = coord e a b ha hb := by
  let k := two a b
  have hπ : cochainSource e ≫ Pi.π (groups mainCover.{u} 1) k =
      AddCommGrpCat.ofHom (uliftZMultiplesHom _ (coord e a b (meet_le k 0) (meet_le k 1))) :=
    Pi.lift_π _ k
  have hv := ConcreteCategory.congr_hom hπ (⟨1⟩ : ULift.{u} ℤ)
  have hv' : Pi.π (groups mainCover.{u} 1) k (testCochain e) =
      (1 : ℤ) • coord e a b (meet_le k 0) (meet_le k 1) := hv
  exact (congrArg (P.{u}.map (homOfLE (le_two a b ha hb)).op)
    (hv'.trans (one_zsmul _))).trans (coord_restrict e a b _ _ _)

private theorem tripleFaces : ∀ i j k : Fin 4,
    ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1)) ∨
      ∃ p : Pt.{u}, ∀ x : Pt.{u}, (x ≤ triangle.{u} i ∧ x ≤ triangle.{u} j ∧ x ≤ triangle.{u} k) ↔ x ≤ p := by
  decide

private theorem components_zero {S : OpenCover Pt.{u}} {n : ℕ} (x : (coverComplex P.{u} S).X n)
    (h : ∀ k : Tuple S n, coverComponent P.{u} S n k x = 0) : x = 0 := by
  let g := (AddCommGrpCat.uliftZMultiplesAddEquiv ((coverComplex P.{u} S).X n)).symm x
  have hgen : ∀ (A : AddCommGrpCat.{u}) (f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A),
      AddCommGrpCat.uliftZMultiplesAddEquiv A f = f ⟨1⟩ := fun _ _ => rfl
  have hx : g ⟨1⟩ = x :=
    (hgen _ g).symm.trans ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply x)
  have hg : g = 0 := by
    change (show AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ∏ᶜ groups S n from g) = 0
    apply Pi.hom_ext
    intro k
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [hgen, hgen, zero_comp]
    exact (congrArg (coverComponent P.{u} S n k) hx).trans ((h k).trans (by simp))
  simpa [hg] using hx.symm

set_option maxHeartbeats 300000 in
private theorem testCocycle (e : P.{u}.obj (op Cut.{u})) :
    (coverComplex P.{u} mainCover.{u}).d 1 2 (testCochain e) = 0 := by
  apply components_zero
  intro t
  obtain ⟨i, hi⟩ := member_surj (t 0)
  obtain ⟨j, hj⟩ := member_surj (t 1)
  obtain ⟨k, hk⟩ := member_surj (t 2)
  let s := three (member.{u} i) (member.{u} j) (member.{u} k)
  have hs : t = s := by
    funext v
    fin_cases v <;> first | exact hi.symm | exact hj.symm | exact hk.symm
  subst t
  let a := member.{u} i
  let b := member.{u} j
  let c := member.{u} k
  have ha : meet s ≤ a.val := meet_le s 0
  have hb : meet s ≤ b.val := meet_le s 1
  have hc : meet s ≤ c.val := meet_le s 2
  rw [← value_self]
  rcases tripleFaces i j k with h | ⟨p, hp⟩
  · change value (three a b c) (le_three a b c ha hb hc) _ = 0
    rw [value_d₁ a b c ha hb hc, value_test e b c hb hc, value_test e a c ha hc,
      value_test e a b ha hb]
    have hm : member.{u} 0 ≠ member.{u} 1 := member_ne.{u}
    rcases h with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
      simp [a, b, c, coord, hm, Ne.symm hm]
  · have hdown : down.{u} p ≤ meet s := le_three a b c
      (fun x hx => ((hp x).mpr hx).1)
      (fun x hx => ((hp x).mpr hx).2.1)
      (fun x hx => ((hp x).mpr hx).2.2)
    have hmeet : meet s ≤ down.{u} p := fun x hx => (hp x).mp ⟨ha hx, hb hx, hc hx⟩
    exact value_principal s hdown hmeet _

set_option maxHeartbeats 250000 in
private theorem cech_nonzero : ∃ z : cechCohomology P.{u} 1, z ≠ 0 := by
  obtain ⟨e, he⟩ := cutPair_class
  let C := coverComplex P.{u} mainCover.{u}
  have hz : testCochain e ∈ (C.sc 1).g.hom.ker := by
    change C.d 1 ((ComplexShape.up ℕ).next 1) (testCochain e) = 0
    have hn : (ComplexShape.up ℕ).next 1 = 2 :=
      (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
    rw [hn]
    exact testCocycle e
  let c : C.cycles 1 := (C.sc 1).abCyclesIso.inv ⟨testCochain e, hz⟩
  have hc : C.iCycles 1 c = testCochain e :=
    ShortComplex.abCyclesIso_inv_apply_iCycles _ _
  have hout : evalCover mainCover.{u} c = e := by
    change atCut (pick mainCover.{u} 0) (pick mainCover.{u} 1) (pick_le _ 0) (pick_le _ 1)
      (C.iCycles 1 c) = e
    rw [hc, atCut_indep _ (member.{u} 0) _ (member.{u} 1) _ le_rfl _ le_rfl _ (testCocycle e)]
    refine (value_test e (member.{u} 0) (member.{u} 1) inf_le_left inf_le_right).trans ?_
    unfold coord
    rw [dif_pos ⟨rfl, rfl⟩]
    change P.{u}.map (𝟙 (op Cut.{u})) e = e
    exact ConcreteCategory.congr_hom (P.{u}.map_id (op Cut.{u})) e
  refine ⟨cechClass P.{u} mainCover.{u} 1 c, ?_⟩
  intro h
  apply he
  rw [← hout, ← eval_cechClass, h, map_zero]

end OMA.CutTetrahedron

open OMA.CutTetrahedron in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336297.main) := by
  intro h
  obtain ⟨i, p, _, _, _, hp, _⟩ := h _ F
  obtain ⟨z, hz⟩ := cech_nonzero
  obtain ⟨y, rfl⟩ := hp z
  change AddCommGrpCat.Hom.hom p y ≠ 0 at hz
  exact hz ((congrArg (AddCommGrpCat.Hom.hom p) (global_zero y)).trans (map_zero (AddCommGrpCat.Hom.hom p)))
