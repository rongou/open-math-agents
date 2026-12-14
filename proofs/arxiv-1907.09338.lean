/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit c4c113f4a679bf3c5734f0b3aa7e1050b8b6cf94).
Proof from @marcusbuffett (PR #113241, commit d3600780672bdebdd5c5c6202f2cfb50de2e874c).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d3600780672bdebdd5c5c6202f2cfb50de2e874c/proofs/arxiv-1907.09338.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1907_09338

/-!
The base partition follows the replacement of the greatest packed edge in a
fundamental circuit, as in Joó, arXiv:2009.08439, Proposition 4.1. To use Zorn's
lemma, keep a spanning certificate for each removed edge using only smaller
packed edges and the assigned covering edges. Well-founded induction transports
the certificates to the upper bound of a chain.
-/

open Set Matroid OMA.S_arxiv_1907_09338

namespace FiniteTreePartition

universe a b

private noncomputable def rankEdge {E : Type a} (e : E) : Ordinal.{a} :=
  (Ordinal.typein (@WellOrderingRel E)).toRelEmbedding e

private theorem rank_injective {E : Type a} :
    Function.Injective (@rankEdge E) :=
  Ordinal.typein_injective _

private def lower {E : Type a} (R T : Set E) (e : E) : Set E :=
  T ∩ (R ∪ {f | rankEdge f < rankEdge e})

private structure Good {E : Type a} {I : Type b}
    (M : Matroid E) (P R T : I → Set E) : Prop where
  indep : ∀ i, M.Indep (T i)
  inside : ∀ i, T i ⊆ P i ∪ R i
  apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  witness : ∀ i, ∀ e ∈ P i, e ∉ T i → e ∈ M.closure (lower (R i) (T i) e)

private def Advances {E : Type a} {I : Type b}
    (R T U : I → Set E) : Prop :=
  (∀ i, T i ∩ R i ⊆ U i ∩ R i) ∧ (∀ i, U i \ R i ⊆ T i \ R i)

private theorem good_base {E : Type a} {I : Type b}
    {M : Matroid E} {P R T : I → Set E}
    (hP : ∀ i, M.IsBase (P i)) (hT : Good M P R T) (i : I) : M.IsBase (T i) := by
  apply (hT.indep i).isBase_of_spanning
  apply (M.spanning_iff_ground_subset_closure (hT.indep i).subset_ground).2
  rw [← (hP i).closure_eq]
  apply M.closure_subset_closure_of_subset_closure
  intro e he
  by_cases het : e ∈ T i
  · exact M.subset_closure _ (hT.indep i).subset_ground het
  · exact M.closure_subset_closure inter_subset_left (hT.witness i e he het)

private theorem bound_chain {E : Type a} {I : Type b}
    (M : Matroid E) [M.Finitary] (hM : M.E = univ) (P R : I → Set E)
    (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (C : Set {T // Good M P R T})
    (hc : IsChain (fun s t => Advances R s.val t.val) C) (hne : C.Nonempty) :
    ∃ u : {T // Good M P R T}, ∀ t ∈ C, Advances R t.val u.val := by
  classical
  let : Std.Refl (fun s t : {T // Good M P R T} => Advances R s.val t.val) :=
    ⟨fun _ => ⟨fun _ => Subset.rfl, fun _ => Subset.rfl⟩⟩
  let U (i : I) : Set E := {e |
    (e ∈ R i ∧ ∃ t ∈ C, e ∈ t.val i) ∨
    (e ∉ R i ∧ ∀ t ∈ C, e ∈ t.val i)}
  have hupper (t : {T // Good M P R T}) (ht : t ∈ C) : Advances R t.val U := by
    constructor
    · intro i e he
      exact ⟨Or.inl ⟨he.2, t, ht, he.1⟩, he.2⟩
    · intro i e he
      rcases he.1 with ⟨hr, _⟩ | ⟨hr, hh⟩
      · exact (he.2 hr).elim
      · exact ⟨hh t ht, hr⟩
  have hfind (i : I) (F : Set E) (hfin : F.Finite) (hFU : F ⊆ U i) :
      ∃ t ∈ C, F ⊆ t.val i := by
    induction F, hfin using Set.Finite.induction_on with
    | empty =>
      obtain ⟨t, ht⟩ := hne
      exact ⟨t, ht, empty_subset _⟩
    | @insert e F _ _ ih =>
      obtain ⟨t, ht, hFt⟩ := ih (subset_insert _ _ |>.trans hFU)
      obtain ⟨hr, s, hs, hes⟩ | ⟨_, hh⟩ := hFU (mem_insert _ _)
      · obtain hts | hst := hc.total ht hs
        · refine ⟨s, hs, insert_subset hes ?_⟩
          intro x hx
          by_cases hxR : x ∈ R i
          · exact (hts.1 i ⟨hFt hx, hxR⟩).1
          · exact (hupper s hs).2 i ⟨hFU (mem_insert_of_mem _ hx), hxR⟩ |>.1
        · exact ⟨t, ht, insert_subset (hst.1 i ⟨hes, hr⟩).1 hFt⟩
      · exact ⟨t, ht, insert_subset (hh t ht) hFt⟩
  refine ⟨⟨U, ?_⟩, hupper⟩
  constructor
  · intro i
    apply (M.finitary_iff.mp inferInstance) _
    intro F hFU hfin
    obtain ⟨t, _, hFt⟩ := hfind i F hfin hFU
    exact (t.property.indep i).subset hFt
  · intro i e he
    obtain ⟨hr, _⟩ | ⟨_, h⟩ := he
    · exact Or.inr hr
    · obtain ⟨t, ht⟩ := hne
      exact t.property.inside i (h t ht)
  · intro i j hij
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨hri, s, hs, hsi⟩ | ⟨_, hi'⟩ := hi
    · obtain ⟨hrj, _⟩ | ⟨_, hj'⟩ := hj
      · exact disjoint_left.mp (hR i j hij) hri hrj
      · exact disjoint_left.mp (s.property.apart i j hij) hsi (hj' s hs)
    · obtain ⟨_, t, ht, htj⟩ | ⟨_, hj'⟩ := hj
      · exact disjoint_left.mp (t.property.apart i j hij) (hi' t ht) htj
      · obtain ⟨t, ht⟩ := hne
        exact disjoint_left.mp (t.property.apart i j hij) (hi' t ht) (hj' t ht)
  · intro i e
    refine (IsWellFounded.wf (r := @WellOrderingRel E)).induction
      (C := fun e => e ∈ P i → e ∉ U i → e ∈ M.closure (lower (R i) (U i) e)) e ?_
    intro e ih heP heU
    have hs : ∃ s ∈ C, e ∉ s.val i := by
      by_contra! h
      apply heU
      by_cases hr : e ∈ R i
      · obtain ⟨t, ht⟩ := hne
        exact Or.inl ⟨hr, t, ht, h t ht⟩
      · exact Or.inr ⟨hr, h⟩
    obtain ⟨s, hs, hes⟩ := hs
    apply M.closure_subset_closure_of_subset_closure _ (s.property.witness i e heP hes)
    intro f hf
    by_cases hfU : f ∈ U i
    · exact M.subset_closure _ (by rw [hM]; exact subset_univ _) ⟨hfU, hf.2⟩
    · have hfR : f ∉ R i := fun h => hfU (Or.inl ⟨h, s, hs, hf.1⟩)
      have hfp : f ∈ P i := (s.property.inside i hf.1).resolve_right hfR
      have hlt := hf.2.resolve_left hfR
      have hfcl := ih f ((Ordinal.typein_lt_typein _).mp hlt) hfp hfU
      apply M.closure_subset_closure _ hfcl
      rintro x ⟨hxU, hxR | hxlt⟩
      · exact ⟨hxU, Or.inl hxR⟩
      · have hxlt' : rankEdge x < rankEdge f := hxlt
        exact ⟨hxU, Or.inr (show rankEdge x < rankEdge e from hxlt'.trans hlt)⟩

private theorem improve {E : Type a} {I : Type b}
    (M : Matroid E) [M.Finitary] (hM : M.E = univ)
    {P R T : I → Set E} (hP : ∀ i, M.IsBase (P i))
    (hR : ∀ i, M.Indep (R i)) (hT : Good M P R T)
    (i : I) (e : E) (heR : e ∈ R i) (heT : ∀ j, e ∉ T j) :
    ∃ U, Good M P R U ∧ Advances R T U ∧ ¬ Advances R U T := by
  classical
  have hecl : e ∈ M.closure (T i) := by rw [(good_base hP hT i).closure_eq, hM]; trivial
  let C := M.fundCircuit e (T i)
  have hC : M.IsCircuit C := (hT.indep i).fundCircuit_isCircuit hecl (heT i)
  have hCsub : C ⊆ insert e (T i) := M.fundCircuit_subset_insert _ _
  have hdiff : (C \ R i).Nonempty := by
    by_contra! hn
    apply hC.not_indep
    apply (hR i).subset
    intro f hf
    by_contra hfr
    exact Set.notMem_empty f (hn ▸ ⟨hf,hfr⟩)
  have hfinite : (C \ R i).Finite := hC.finite.sdiff
  obtain ⟨f, hf, hfmax⟩ := hfinite.exists_maximalFor rankEdge _ hdiff
  have hfT : f ∈ T i := (mem_insert_iff.mp (hCsub hf.1)).resolve_left
    (fun heq => hf.2 (heq ▸ heR))
  let S := insert e (T i) \ {f}
  let U := Function.update T i S
  have hfLt : f ∈ M.closure (lower (R i) S f) := by
    apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem hf.1)
    intro x hx
    have hxf : x ≠ f := hx.2
    refine ⟨⟨hCsub hx.1, hx.2⟩, ?_⟩
    by_cases hxR : x ∈ R i
    · exact Or.inl hxR
    right
    change rankEdge x < rankEdge f
    apply lt_of_not_ge
    intro hge
    exact hxf (rank_injective (le_antisymm (hfmax ⟨hx.1, hxR⟩ hge) hge))
  have heS : e ∈ S := ⟨mem_insert _ _, fun h => hf.2 (h ▸ heR)⟩
  have oldIntoS : T i \ {f} ⊆ S := fun _ hx => ⟨mem_insert_of_mem _ hx.1, hx.2⟩
  have hiWitness (g : E) (hg : g ∈ P i) (hgs : g ∉ S) :
      g ∈ M.closure (lower (R i) S g) := by
    by_cases hgf : g = f
    · simpa [hgf] using hfLt
    have hgT : g ∉ T i := fun h => hgs (oldIntoS ⟨h, hgf⟩)
    apply M.closure_subset_closure_of_subset_closure _ (hT.witness i g hg hgT)
    intro x hx
    by_cases hxf : x = f
    · subst x
      have hfLg : rankEdge f < rankEdge g := hx.2.resolve_left hf.2
      apply M.closure_subset_closure _ hfLt
      rintro y ⟨hyS, hyR | hyLf⟩
      · exact ⟨hyS, Or.inl hyR⟩
      · have hyLf' : rankEdge y < rankEdge f := hyLf
        exact ⟨hyS, Or.inr (show rankEdge y < rankEdge g from hyLf'.trans hfLg)⟩
    · exact M.subset_closure _ (by rw [hM]; exact subset_univ _) ⟨oldIntoS ⟨hx.1, hxf⟩, hx.2⟩
  have unequal (j : I) (hj : j ≠ i) : U j = T j := Function.update_of_ne hj _ _
  have equal : U i = S := Function.update_self _ _ _
  have hApart (j : I) (hij : i ≠ j) : Disjoint S (T j) := by
    apply disjoint_left.mpr
    intro x hx hxt
    obtain rfl | hxt' := mem_insert_iff.mp hx.1
    · exact heT j hxt
    · exact disjoint_left.mp (hT.apart i j hij) hxt' hxt
  refine ⟨U, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      rw [equal]
      exact ((hT.indep i).mem_fundCircuit_iff hecl (heT i)).mp hf.1
    · rw [unequal j hji]
      exact hT.indep j
  · intro j
    by_cases hji : j = i
    · subst j
      rw [equal]
      intro x hx
      obtain rfl | hxt := mem_insert_iff.mp hx.1
      · exact Or.inr heR
      · exact hT.inside i hxt
    · rw [unequal j hji]
      exact hT.inside j
  · intro j k hjk
    by_cases hji : j = i
    · subst j
      rw [equal, unequal k hjk.symm]
      exact hApart k hjk
    by_cases hki : k = i
    · subst k
      rw [equal, unequal j hji]
      exact (hApart j (Ne.symm hji)).symm
    rw [unequal j hji, unequal k hki]
    exact hT.apart j k hjk
  · intro j
    by_cases hji : j = i
    · subst j
      rw [equal]
      exact hiWitness
    · rw [unequal j hji]
      exact hT.witness j
  · intro j
    by_cases hji : j = i
    · subst j
      rw [equal]
      intro x hx
      exact ⟨oldIntoS ⟨hx.1, fun h => hf.2 (h ▸ hx.2)⟩, hx.2⟩
    · rw [unequal j hji]
  · intro j
    by_cases hji : j = i
    · subst j
      rw [equal]
      intro x hx
      exact ⟨(mem_insert_iff.mp hx.1.1).resolve_left (fun h => hx.2 (h ▸ heR)), hx.2⟩
    · rw [unequal j hji]
  · intro hu
    exact heT i (hu.1 i ⟨equal.symm ▸ heS, heR⟩).1

private theorem partition_bases {E : Type a} {I : Type b}
    (M : Matroid E) [M.Finitary] (hM : M.E = univ)
    (P Q : I → Set E) (hP : ∀ i, M.IsBase (P i))
    (hQ : ∀ i, M.IsBase (Q i)) (hApart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hCover : ∀ e : E, ∃ i, e ∈ Q i) :
    ∃ T : I → Set E, (∀ i, M.IsBase (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ (∀ e : E, ∃ i, e ∈ T i) := by
  classical
  choose assign hassign using hCover
  let R (i : I) : Set E := {e | assign e = i}
  have hR (i : I) : M.Indep (R i) := (hQ i).indep.subset (fun e h => h ▸ hassign e)
  have hRd (i j : I) (hij : i ≠ j) : Disjoint (R i) (R j) :=
    disjoint_left.mpr (fun _ hi hj => hij (hi.symm.trans hj))
  let initial : {T // Good M P R T} :=
    ⟨P, ⟨fun i => (hP i).indep, fun i => subset_union_left, hApart, fun _ _ he hn => (hn he).elim⟩⟩
  let : Nonempty {T // Good M P R T} := ⟨initial⟩
  obtain ⟨t, maximal⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun s t : {T // Good M P R T} => Advances R s.val t.val)
    (bound_chain M hM P R hRd)
    (fun h₁ h₂ => ⟨fun i => (h₁.1 i).trans (h₂.1 i), fun i => (h₂.2 i).trans (h₁.2 i)⟩)
  refine ⟨t.val, good_base hP t.property, t.property.apart, fun e => ?_⟩
  by_contra! he
  obtain ⟨U, hU, inc, hnot⟩ := improve M hM hP hR t.property (assign e) e rfl he
  exact hnot (maximal ⟨U, hU⟩ inc)

section VectorMatroid

variable {E : Type a} {W : Type b} [AddCommGroup W] [Module ℚ W]

private theorem maximal_spans (f : E → W) (B : Set E)
    (hB : Maximal (LinearIndepOn ℚ f) B) (e : E) :
    f e ∈ Submodule.span ℚ (f '' B) := by
  by_contra hn
  obtain ⟨hi, hnot⟩ := hB.1.notMem_span_iff.mp hn
  exact hnot (hB.eq_of_subset hi (subset_insert _ _) ▸ mem_insert _ _)

private theorem independent_augment (f : E → W) {A B : Set E}
    (hA : LinearIndepOn ℚ f A) (hAn : ¬ Maximal (LinearIndepOn ℚ f) A)
    (hB : Maximal (LinearIndepOn ℚ f) B) :
    ∃ e ∈ B \ A, LinearIndepOn ℚ f (insert e A) := by
  classical
  by_contra! h
  have hspan : Submodule.span ℚ (f '' B) ≤ Submodule.span ℚ (f '' A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, heB, rfl⟩
    apply hA.mem_span_iff.mpr
    intro hind
    by_contra hnot
    exact h e ⟨heB, hnot⟩ hind
  apply hAn
  refine ⟨hA, ?_⟩
  intro C hC hAC e heC
  apply hA.mem_span_iff.mp (hspan (maximal_spans f B hB e))
  exact hC.mono (insert_subset heC hAC)

private noncomputable def vectorMatroid (f : E → W) : Matroid E :=
  (IndepMatroid.ofFinitary univ (LinearIndepOn ℚ f)
    (linearIndepOn_empty ℚ f) (fun _ _ h hsub => h.mono hsub)
    (fun _ _ hA hAn hB => independent_augment f hA hAn hB)
    (fun _ h => linearIndepOn_of_finite _ h)
    (fun _ _ => subset_univ _)).matroid

private instance (f : E → W) : (vectorMatroid f).Finitary := by
  unfold vectorMatroid
  infer_instance

private theorem tree_base {V : Type b} (source target : E → V) {B : Set E}
    (hB : SpanningTree source target B) :
    (vectorMatroid (incidence source target)).IsBase B := by
  rw [Matroid.isBase_iff_maximal_indep]
  change Maximal (LinearIndepOn ℚ (incidence source target)) B
  refine ⟨hB.1, ?_⟩
  intro C hC hBC e heC
  exact hB.1.mem_span_iff.mp (hB.2 _ _) (hC.mono (insert_subset heC hBC))

private theorem base_tree {V : Type b} (source target : E → V) {B P : Set E}
    (hP : SpanningTree source target P)
    (hB : (vectorMatroid (incidence source target)).IsBase B) :
    SpanningTree source target B := by
  have hmax := (Matroid.isBase_iff_maximal_indep.mp hB : Maximal
    (LinearIndepOn ℚ (incidence source target)) B)
  refine ⟨hmax.1, fun x y => ?_⟩
  apply (show Submodule.span ℚ (incidence source target '' P) ≤
      Submodule.span ℚ (incidence source target '' B) from ?_) (hP.2 x y)
  apply Submodule.span_le.mpr
  rintro _ ⟨e, _, rfl⟩
  exact maximal_spans _ _ hmax e

end VectorMatroid

theorem prove : type_of% @OMA.S_arxiv_1907_09338.main := by
  intro V E source target _ k
  refine ⟨?_, ?_⟩
  swap
  · rintro ⟨T, hT, hd, hc⟩
    exact ⟨⟨T, hT, hd⟩, ⟨T, hT, hc⟩⟩
  rintro ⟨⟨P, hP, hApart⟩, ⟨Q, hQ, hCover⟩⟩
  let M := vectorMatroid (incidence source target)
  have hCover' (e : E) : ∃ i, e ∈ Q i := by
    apply mem_iUnion.mp
    rw [hCover]
    trivial
  have hApart' (i j : Fin k) (hij : i ≠ j) : Disjoint (P i) (P j) :=
    hApart (mem_univ i) (mem_univ j) hij
  obtain ⟨T, hT, hTd, hTc⟩ :=
    partition_bases M rfl P Q (fun i => tree_base source target (hP i))
      (fun i => tree_base source target (hQ i)) hApart' hCover'
  refine ⟨T, fun i => base_tree source target (hP i) (hT i),
    fun i _ j _ hij => hTd i j hij, ?_⟩
  ext e
  simp [hTc e]

end FiniteTreePartition

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09338.main :=
  FiniteTreePartition.prove
