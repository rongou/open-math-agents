import OMAStatements.S_mo_495094
import Mathlib

-- Problem: mo-495094
-- Upstream: https://mathoverflow.net/questions/495094
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_495094

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite

universe u v

noncomputable section

variable {X : TopCat.{u}} {C : Type v} [Category.{u} C] [HasZeroMorphisms C]
  [HasZeroObject C] (a b : X) (A : C)
  [∀ U : Opens X, Decidable (a ∈ U)] [∀ U : Opens X, Decidable (b ∈ U)]

def skyMap (h : ∀ U : Opens X, a ∈ U → b ∈ U) :
    skyscraperPresheaf b A ⟶ skyscraperPresheaf a A where
  app U := if ha : a ∈ U.unop then
    eqToHom (by simp only [skyscraperPresheaf_obj, if_pos ha, if_pos (h _ ha)])
    else 0
  naturality U V f := by
    by_cases ha : a ∈ V.unop
    · have haU : a ∈ U.unop := f.unop.le ha
      have hbV : b ∈ V.unop := h _ ha
      have hbU : b ∈ U.unop := h _ haU
      simp only [skyscraperPresheaf_map, dif_pos ha, dif_pos haU, dif_pos hbV]
      change eqToHom _ ≫ eqToHom _ = eqToHom _ ≫ eqToHom _
      erw [eqToHom_trans, eqToHom_trans]
    · have hz : IsZero ((skyscraperPresheaf a A).obj V) :=
        (isTerminalSkyscraperSheafObjObjOfNotMem (A := A) ha).isZero
      exact hz.eq_of_tgt _ _

def skyEpi (h : ∀ U : Opens X, a ∈ U → b ∈ U) :
    skyscraperSheaf b A ⟶ skyscraperSheaf a A :=
  ⟨skyMap a b A h⟩

theorem skyEpi_epi (h : ∀ U : Opens X, a ∈ U → b ∈ U) :
    Epi (skyEpi a b A h) := by
  have hApp : ∀ U, Epi ((skyMap a b A h).app U) := by
    intro U
    by_cases ha : a ∈ U.unop
    · simp only [skyMap, dif_pos ha]
      infer_instance
    · exact (isTerminalSkyscraperSheafObjObjOfNotMem (A := A) ha).isZero.epi _
  have hEpi : Epi (skyMap a b A h) := NatTrans.epi_of_epi_app _
  have : Epi (skyEpi a b A h).hom := hEpi
  exact Sheaf.Hom.epi_of_presheaf_epi _ _ _


theorem notProjective (h : ∀ U : Opens X, a ∈ U → b ∈ U)
    (U : Opens X) (ha : a ∉ U) (hb : b ∈ U) (hA : 𝟙 A ≠ 0) :
    ¬ Projective (skyscraperSheaf a A) := by
  intro hp
  have := skyEpi_epi a b A h
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 (skyscraperSheaf a A)) (skyEpi a b A h)
  let t : skyscraperPresheaf a A ⟶ skyscraperPresheaf b A := s.1
  have htcomp : t ≫ skyMap a b A h = 𝟙 (skyscraperPresheaf a A) :=
    congrArg (fun e : skyscraperSheaf a A ⟶ skyscraperSheaf a A => e.1) hs
  let T : (Opens X)ᵒᵖ := op ⊤
  let V : (Opens X)ᵒᵖ := op U
  let f : T ⟶ V := (homOfLE le_top : U ⟶ ⊤).op
  have ht_nat := t.naturality f
  have hz : IsZero ((skyscraperPresheaf a A).obj V) :=
    (isTerminalSkyscraperSheafObjObjOfNotMem (A := A) ha).isZero
  have hr : (skyscraperPresheaf a A).map f = 0 := hz.eq_of_tgt _ _
  have hzero : t.app T ≫ (skyscraperPresheaf b A).map f = 0 := by
    rw [hr, zero_comp] at ht_nat
    exact ht_nat.symm
  have hmap : (skyscraperPresheaf b A).map f = eqToHom (show
      (skyscraperPresheaf b A).obj T = (skyscraperPresheaf b A).obj V from by
        simp only [skyscraperPresheaf_obj, if_pos (show b ∈ T.unop from trivial),
          if_pos (show b ∈ V.unop from hb)]) := by
    simp only [skyscraperPresheaf_map, dif_pos (show b ∈ V.unop from hb)]
    rfl
  have : IsIso ((skyscraperPresheaf b A).map f) := by
    rw [hmap]
    infer_instance
  have ht0 : t.app T = 0 :=
    (cancel_mono ((skyscraperPresheaf b A).map f)).mp (by rw [hzero, zero_comp])
  have ht := congrArg (fun e : skyscraperPresheaf a A ⟶ skyscraperPresheaf a A =>
    e.app T) htcomp
  change t.app T ≫ (skyMap a b A h).app T =
    𝟙 ((skyscraperPresheaf a A).obj T) at ht
  rw [ht0, zero_comp] at ht
  have hobj : (skyscraperPresheaf a A).obj T = A := by
    simp only [skyscraperPresheaf_obj, if_pos (show a ∈ T.unop from trivial)]
  have hZ : IsZero ((skyscraperPresheaf a A).obj T) := (IsZero.iff_id_eq_zero _).2 ht.symm
  have hZ' : IsZero A := hobj ▸ hZ
  exact hA ((IsZero.iff_id_eq_zero _).mp hZ')

theorem dimensionZero (Y : Type u) [TopologicalSpace Y] (bot : Y)
    (hbot : ∀ U : Opens Y, bot ∈ U → U = ⊤) :
    OMA.S_mo_495094.HasCoveringDimension Y 0 := by
  refine ⟨⟨bot⟩, ?_, fun m hm => (Nat.not_lt_zero m hm).elim⟩
  intro 𝒰 _ hcover
  obtain ⟨B, hB, hb⟩ := hcover bot
  have htop : (⊤ : Opens Y) ∈ 𝒰 := hbot B hb ▸ hB
  refine ⟨{⊤}, Set.finite_singleton _, ?_, ?_, ?_⟩
  · intro x
    exact ⟨⊤, rfl, Opens.mem_top x⟩
  · intro B hB
    exact ⟨⊤, htop, le_top⟩
  · intro x
    have hh : {B ∈ ({⊤} : Set (Opens Y)) | x ∈ B} ⊆ {⊤} := fun B hB => hB.1
    simpa only [Set.ncard_singleton, Nat.zero_add] using Set.ncard_le_ncard hh (Set.finite_singleton _)

theorem counterexample : ¬ (type_of% @OMA.S_mo_495094.main.{u}) := by
  classical
  intro H
  let X := Topology.WithUpperSet (ULift.{u} Bool)
  let a : X := ULift.up false
  let b : X := ULift.up true
  have hab : ∀ U : Opens X, a ∈ U → b ∈ U := by
    intro U ha
    exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen)
      (Bool.false_le true) ha
  have hbot : ∀ U : Opens X, a ∈ U → U = ⊤ := by
    intro U ha
    apply top_unique
    intro x _
    exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen)
      (show a ≤ x from Bool.false_le (ULift.down x)) ha
  let U : Opens X := Alexandrov.principalOpen b
  have ha : a ∉ U := by
    change ¬ true ≤ false
    decide
  have hb : b ∈ U := Alexandrov.self_mem_principalOpen b
  let k := ULift.{u} ℚ
  let A : ModuleCat.{u} k := ModuleCat.of k k
  have hA : 𝟙 A ≠ 0 := by
    intro he
    have hh := congrArg (fun f : A ⟶ A => f (1 : k)) he
    simp at hh
  have hp : Projective (skyscraperSheaf (X := TopCat.of X) a A) := by
    apply projective_iff_subsingleton_ext_one.mpr
    intro G
    exact H X 0 (dimensionZero X a hbot) k _ G 1 (by decide)
  exact notProjective (X := TopCat.of X) a b A hab U ha hb hA hp

end

end OMA.Aux_mo_495094

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495094.main) := by
  exact OMA.Aux_mo_495094.counterexample
