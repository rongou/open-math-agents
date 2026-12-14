import OMAReductions.R_arxiv_2309_16252_R3
import Mathlib

/-!
# Finite word tests for a dense abstractly perfect subgroup

For a fixed profinite group, test its discrete finite quotients using generating
tuples whose entries equal evaluations of commutator words. The words may vary
from one quotient to another; their menu and the tuple length must be uniform
for that profinite group. Compactness first chooses consistent words and then
chooses a generating tuple in the profinite group satisfying those words exactly.

This addresses Conjecture B2 of Nikolov, https://arxiv.org/abs/2309.16252 .
The distinction from the proved profinite universality statement B1 is explained in
Pagano and Shusterman, Remark 7.14, https://arxiv.org/html/2609.30200v1#S7 .
-/
namespace OMA.R_arxiv_2309_16252_R3_H2_R1

/-- Fixed finite word relations and generation can be tested in the open normal quotients. -/
def H1 : Prop :=
  ∀ (P : ProfiniteGrp.{0}) (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
    (∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i) →
    ∃ f : FreeGroup (Fin n) →* P, DenseRange f ∧ ∀ i, f (w i).val = f (FreeGroup.of i)

/-- A finite menu that succeeds in every quotient admits one consistent selection. -/
def H2 : Prop :=
  ∀ (P : ProfiniteGrp.{0}) (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))),
    (∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, ∃ w ∈ W, FreeGroup.lift q w.val = q i) →
    ∃ w : Fin n → commutator (FreeGroup (Fin n)), ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i

/-- The open finite-quotient assertion. The size and words may depend on P. -/
def H3 : Prop :=
  ∀ P : ProfiniteGrp.{0},
    (∃ s : Finset P, Dense (Subgroup.closure (s : Set P) : Set P)) →
    commutator P = ⊤ →
    ∃ (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))), ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, ∃ w ∈ W, FreeGroup.lift q w.val = q i

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro compactness consistent menus P hgen hperf
  obtain ⟨n,W,hm⟩ := menus P hgen hperf
  obtain ⟨w,hw⟩ := consistent P n W hm
  obtain ⟨f,hd,he⟩ := compactness P n w hw
  let g := f.rangeRestrict
  have hs : Function.Surjective g := f.rangeRestrict_surjective
  refine ⟨f.range, hd, Group.fg_of_surjective hs, ?_⟩
  apply top_unique
  rw [← MonoidHom.range_eq_top.mpr hs, MonoidHom.range_eq_map (f := g),
    ← FreeGroup.closure_range_of (Fin n), g.map_closure, Subgroup.closure_le]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have hi : g (FreeGroup.of i) = g (w i).val := Subtype.ext (he i).symm
  rw [hi, ← show (commutator (FreeGroup (Fin n))).map g = commutator f.range by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hs, commutator_def]]
  exact ⟨_,(w i).property,rfl⟩

end OMA.R_arxiv_2309_16252_R3_H2_R1

universe u

private theorem finite_words_of_dense_subgroup (P : ProfiniteGrp.{u}) (S : Subgroup P)
    (hd : Dense (S : Set P)) (hfg : Group.FG S) (hp : commutator S = ⊤) :
    ∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
      ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
        Function.Surjective (FreeGroup.lift q) ∧
          ∀ i, FreeGroup.lift q (w i).val = q i := by
  classical
  obtain ⟨T, hT, hfin⟩ := Group.fg_iff.mp hfg
  let := hfin.fintype
  let e := (Fintype.equivFin T).symm
  let g : Fin (Fintype.card T) → S := fun i => (e i).val
  let π := FreeGroup.lift g
  have hg : Set.range g = T := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hπ : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hT]
    apply (Subgroup.closure_le π.range).2
    intro y hy
    have hy' : y ∈ Set.range g := hg.symm ▸ hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  have hmap : Subgroup.map π (commutator (FreeGroup (Fin (Fintype.card T)))) = ⊤ := by
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π hπ, ← commutator_def, hp]
  have hw (i : Fin (Fintype.card T)) :
      ∃ w : commutator (FreeGroup (Fin (Fintype.card T))), π w.val = g i := by
    have hi : g i ∈ Subgroup.map π (commutator (FreeGroup (Fin (Fintype.card T)))) := by
      rw [hmap]
      exact Subgroup.mem_top _
    obtain ⟨v, hv, hvi⟩ := Subgroup.mem_map.mp hi
    exact ⟨⟨v, hv⟩, hvi⟩
  choose w hword using hw
  refine ⟨_, w, ?_⟩
  intro U
  let f := QuotientGroup.mk' U.toSubgroup
  let r := f.comp S.subtype
  have hval : DenseRange (Subtype.val : S → P) := by
    change Dense (Set.range (Subtype.val : S → P))
    convert hd using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have hr : DenseRange r :=
    (QuotientGroup.mk'_surjective U.toSubgroup).denseRange.comp hval
      QuotientGroup.continuous_mk
  have : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  have hsur : Function.Surjective r := by
    apply Set.range_eq_univ.mp
    rw [← (isClosed_discrete (Set.range r)).closure_eq]
    exact hr.closure_eq
  let q := r ∘ g
  have hlift : FreeGroup.lift q = r.comp π := by
    apply FreeGroup.ext_hom
    intro i
    simp [q, π]
  refine ⟨q, ?_, ?_⟩
  · rw [hlift]
    exact hsur.comp hπ
  · intro i
    rw [hlift]
    exact congrArg r (hword i)

namespace OMA.R_arxiv_2309_16252_R3_H2_R1

/-- A dense finitely generated perfect subgroup supplies even one fixed choice of words.
Thus the uniform menu does not strengthen Conjecture B2. -/
theorem menu_of_dense_subgroup (h : OMA.R_arxiv_2309_16252_R3.H2) : H3 := by
  classical
  intro P hg hp
  obtain ⟨S,hd,hfg,hs⟩ := h P hg hp
  obtain ⟨n,w,hw⟩ := finite_words_of_dense_subgroup P S hd hfg hs
  refine ⟨n,Finset.univ.image w,?_⟩
  intro U
  obtain ⟨q,hq,he⟩ := hw U
  exact ⟨q,hq,fun i => ⟨w i,Finset.mem_image_of_mem w (Finset.mem_univ i),he i⟩⟩

end OMA.R_arxiv_2309_16252_R3_H2_R1
