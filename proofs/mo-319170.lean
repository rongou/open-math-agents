import OMAStatements.S_mo_319170
import Mathlib.Algebra.Polynomial.Eval.Defs

open OMA.S_mo_319170

namespace OMA.P_mo_319170

section GrothendieckBasics

private lemma classOf_scissors {X : Type*} [TopologicalSpace X]
    (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F) :
    classOf V =
      classOf ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩ +
      classOf ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩ := by
  have hmem :
      FreeAbelianGroup.of V
        - FreeAbelianGroup.of ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
        - FreeAbelianGroup.of ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩
        ∈ scissorsRel X :=
    AddSubgroup.subset_closure ⟨V, F, hF, rfl⟩
  have hq :
      (QuotientAddGroup.mk
        (FreeAbelianGroup.of V
          - FreeAbelianGroup.of ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
          - FreeAbelianGroup.of ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) :
        GrothendieckGroup X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  simp only [QuotientAddGroup.mk_sub] at hq
  change classOf V
    - classOf ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
    - classOf ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩ = 0 at hq
  rw [sub_sub] at hq
  exact sub_eq_zero.mp hq

private lemma classOf_congr {X : Type*} [TopologicalSpace X]
    {V₁ V₂ : LocallyClosedSet X} (h : V₁.1 = V₂.1) :
    classOf V₁ = classOf V₂ := by
  have : V₁ = V₂ := Subtype.ext h
  rw [this]

private lemma classOf_empty {X : Type*} [TopologicalSpace X] :
    classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) = 0 := by
  have h := classOf_scissors (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X)
    ∅ isClosed_empty
  have h1 : classOf (⟨∅ ∩ ∅, isClosed_empty.isLocallyClosed.inter
      isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) =
      classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) :=
    classOf_congr (Set.empty_inter ∅)
  have h2 : classOf (⟨∅ \ ∅, isClosed_empty.isLocallyClosed.inter
      isClosed_empty.isOpen_compl.isLocallyClosed⟩ : LocallyClosedSet X) =
      classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) :=
    classOf_congr (Set.empty_sdiff ∅)
  rw [h1, h2] at h
  have h0 : classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) + 0 =
      classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) +
      classOf (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosedSet X) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h0).symm

private lemma classOf_sdiff_closed {X : Type*} [TopologicalSpace X]
    {Y Z : Set X} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    classOf ⟨Y \ Z, hY.isLocallyClosed.inter hZ.isOpen_compl.isLocallyClosed⟩ =
      classOf ⟨Y, hY.isLocallyClosed⟩ - classOf ⟨Z, hZ.isLocallyClosed⟩ := by
  have h := classOf_scissors ⟨Y, hY.isLocallyClosed⟩ Z hZ
  have hinter : classOf ⟨Y ∩ Z, hY.isLocallyClosed.inter hZ.isLocallyClosed⟩ =
      classOf ⟨Z, hZ.isLocallyClosed⟩ :=
    classOf_congr (Set.inter_eq_right.mpr hZY)
  rw [hinter] at h
  exact eq_sub_of_add_eq' h.symm

private noncomputable def liftGrothendieck {X : Type*} [TopologicalSpace X]
    {G : Type*} [AddCommGroup G] (χ : LocallyClosedSet X → G)
    (hχ : ∀ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
      χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
          + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) :
    GrothendieckGroup X →+ G :=
  QuotientAddGroup.lift (scissorsRel X) (FreeAbelianGroup.lift χ) (by
    intro g hg
    have hle : scissorsRel X ≤ (FreeAbelianGroup.lift χ).ker := by
      rw [scissorsRel, AddSubgroup.closure_le]
      rintro _ ⟨V, F, hF, rfl⟩
      simp [hχ V F hF]
    exact hle hg)

private lemma liftGrothendieck_classOf {X : Type*} [TopologicalSpace X]
    {G : Type*} [AddCommGroup G] (χ : LocallyClosedSet X → G)
    (hχ : ∀ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
      χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
          + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩)
    (V : LocallyClosedSet X) :
    liftGrothendieck χ hχ (classOf V) = χ V := by
  change QuotientAddGroup.lift (scissorsRel X) (FreeAbelianGroup.lift χ) _
    (QuotientAddGroup.mk (FreeAbelianGroup.of V)) = χ V
  rw [QuotientAddGroup.lift_mk]
  simp

private lemma grothendieck_hom_unique {X : Type*} [TopologicalSpace X]
    {G : Type*} [AddCommGroup G]
    (φ₁ φ₂ : GrothendieckGroup X →+ G)
    (h : ∀ V : LocallyClosedSet X, φ₁ (classOf V) = φ₂ (classOf V)) :
    φ₁ = φ₂ := by
  ext V
  exact h V

end GrothendieckBasics

section NoetherianAndAtoms

private lemma isConstructible_of_isOpen_noetherian {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hU : IsOpen U) :
    Topology.IsConstructible U := by
  have hretro : IsRetrocompact U := fun V _ _ =>
    TopologicalSpace.NoetherianSpace.isCompact (U ∩ V)
  exact hretro.isConstructible hU

private lemma isConstructible_of_isClosed_noetherian {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {F : Set X} (hF : IsClosed F) :
    Topology.IsConstructible F :=
  (isConstructible_of_isOpen_noetherian hF.isOpen_compl).of_compl

private lemma isConstructible_of_isLocallyClosed_noetherian {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {V : Set X} (hV : IsLocallyClosed V) :
    Topology.IsConstructible V := by
  rcases hV with ⟨U, F, hU, hF, rfl⟩
  exact (isConstructible_of_isOpen_noetherian hU).inter
    (isConstructible_of_isClosed_noetherian hF)

/-- Elementary locally closed atom cut out by a finite family `F : Fin m → Set X` of closed sets
and a subset `S : Finset (Fin m)`. -/
private def closedAtom {X : Type*} {m : ℕ} (F : Fin m → Set X) (S : Finset (Fin m)) : Set X :=
  (⋂ k ∈ S, F k) \ (⋃ k ∈ (Finset.univ \ S), F k)

private lemma mem_closedAtom {X : Type*} {m : ℕ} (F : Fin m → Set X) (S : Finset (Fin m)) (x : X) :
    x ∈ closedAtom F S ↔ ∀ k : Fin m, x ∈ F k ↔ k ∈ S := by
  simp only [closedAtom, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨h1, h2⟩ k
    constructor
    · intro hxk
      by_contra hkS
      exact h2 k hkS hxk
    · exact h1 k
  · intro h
    exact ⟨fun k hk => (h k).mpr hk, fun k hk hxk => hk ((h k).mp hxk)⟩

private lemma closedAtom_isLocallyClosed {X : Type*} [TopologicalSpace X] {m : ℕ}
    (F : Fin m → Set X) (hF : ∀ k, IsClosed (F k)) (S : Finset (Fin m)) :
    IsLocallyClosed (closedAtom F S) := by
  have h1 : IsClosed (⋂ k ∈ S, F k) := isClosed_biInter fun k _ => hF k
  have h2 : IsClosed (⋃ k ∈ (Finset.univ \ S), F k) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun k _ => hF k
  exact h1.isLocallyClosed.inter h2.isOpen_compl.isLocallyClosed

private lemma closedAtom_pairwiseDisjoint {X : Type*} {m : ℕ} (F : Fin m → Set X) :
    Set.PairwiseDisjoint (Set.univ : Set (Finset (Fin m))) (closedAtom F) := by
  intro S₁ _ S₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_closedAtom] at hx₁ hx₂
  apply hne
  ext k
  rw [← hx₁ k, hx₂ k]

private lemma exists_mem_closedAtom {X : Type*} {m : ℕ} (F : Fin m → Set X) (x : X) :
    ∃ S : Finset (Fin m), x ∈ closedAtom F S := by
  classical
  refine ⟨Finset.univ.filter (fun k => x ∈ F k), ?_⟩
  rw [mem_closedAtom]
  intro k
  simp

private lemma closedAtom_zero {X : Type*} (F : Fin 0 → Set X) (S : Finset (Fin 0)) :
    closedAtom F S = Set.univ := by
  ext x
  simp only [mem_closedAtom, Set.mem_univ, iff_true]
  intro k
  exact Fin.elim0 k

private lemma closedAtom_succ_insert {X : Type*} {m : ℕ} (F : Fin (m + 1) → Set X)
    (S' : Finset (Fin m)) :
    closedAtom F (insert (Fin.last m) (S'.map Fin.castSuccEmb)) =
      closedAtom (F ∘ Fin.castSucc) S' ∩ F (Fin.last m) := by
  ext x
  simp only [mem_closedAtom, Set.mem_inter_iff, Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun k => ?_, (h (Fin.last m)).mpr (Finset.mem_insert_self _ _)⟩
    have hk := h k.castSucc
    simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at hk
    rw [hk]
    constructor
    · rintro (heq | ⟨j, hj, hjeq⟩)
      · exact absurd heq (Fin.castSucc_ne_last k)
      · exact Fin.castSucc_inj.mp hjeq ▸ hj
    · intro hkS
      exact Or.inr ⟨k, hkS, rfl⟩
  · rintro ⟨h1, h2⟩ k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Finset.mem_insert_self, iff_true]
      exact h2
    · intro j
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      rw [h1 j]
      constructor
      · intro hj
        exact Or.inr ⟨j, hj, rfl⟩
      · rintro (heq | ⟨i, hi, hieq⟩)
        · exact absurd heq (Fin.castSucc_ne_last j)
        · exact Fin.castSucc_inj.mp hieq ▸ hi

private lemma closedAtom_succ_map {X : Type*} {m : ℕ} (F : Fin (m + 1) → Set X)
    (S' : Finset (Fin m)) :
    closedAtom F (S'.map Fin.castSuccEmb) =
      closedAtom (F ∘ Fin.castSucc) S' \ F (Fin.last m) := by
  ext x
  simp only [mem_closedAtom, Set.mem_sdiff, Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have hk := h k.castSucc
      simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hk
      rw [hk]
      constructor
      · rintro ⟨j, hj, hjeq⟩
        exact Fin.castSucc_inj.mp hjeq ▸ hj
      · intro hkS
        exact ⟨k, hkS, rfl⟩
    · intro hlast
      have := (h (Fin.last m)).mp hlast
      simp only [Finset.mem_map, Fin.castSuccEmb_apply] at this
      obtain ⟨j, _, hj⟩ := this
      exact Fin.castSucc_ne_last j hj
  · rintro ⟨h1, h2⟩ k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hlast; exact absurd hlast h2
      · rintro ⟨j, _, hj⟩; exact absurd hj (Fin.castSucc_ne_last j)
    · intro j
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      rw [h1 j]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨i, hi, hieq⟩; exact Fin.castSucc_inj.mp hieq ▸ hi

/-- Generic finite-atom scissors splitting: any invariant `μ` on a family `P` of subsets closed
under `· ∩ F` and `· \ F` (for closed `F`) satisfying `μ(A) = μ(A ∩ F) + μ(A \ F)` splits
additively over the atoms of any finite family of closed sets `F : Fin m → Set X`. -/
private lemma scissors_atom_sum {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G]
    (P : Set X → Prop)
    (hP_inter : ∀ {A F : Set X}, P A → IsClosed F → P (A ∩ F))
    (hP_sdiff : ∀ {A F : Set X}, P A → IsClosed F → P (A \ F))
    (μ : {A : Set X // P A} → G)
    (hμ : ∀ (A : {A : Set X // P A}) (F : Set X) (hF : IsClosed F),
      μ A = μ ⟨A.1 ∩ F, hP_inter A.2 hF⟩ + μ ⟨A.1 \ F, hP_sdiff A.2 hF⟩)
    (m : ℕ) (F : Fin m → Set X) (hF : ∀ k, IsClosed (F k))
    (A : {A : Set X // P A}) :
    ∀ hPA : ∀ S : Finset (Fin m), P (A.1 ∩ closedAtom F S),
      μ A = ∑ S : Finset (Fin m), μ ⟨A.1 ∩ closedAtom F S, hPA S⟩ := by
  induction m generalizing A with
  | zero =>
    intro hPA
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext k
      exact Fin.elim0 k
    rw [huniv, Finset.sum_singleton]
    congr 1
    apply Subtype.ext
    dsimp only
    rw [closedAtom_zero, Set.inter_univ]
  | succ m ih =>
    intro hPA
    let F' : Fin m → Set X := F ∘ Fin.castSucc
    have hF' : ∀ k : Fin m, IsClosed (F' k) := fun k => hF k.castSucc
    have hFlast : IsClosed (F (Fin.last m)) := hF (Fin.last m)
    have hsplit := hμ A (F (Fin.last m)) hFlast
    have hPA1 : ∀ S' : Finset (Fin m), P ((A.1 ∩ F (Fin.last m)) ∩ closedAtom F' S') := by
      intro S'
      have heq : (A.1 ∩ F (Fin.last m)) ∩ closedAtom F' S' =
          A.1 ∩ closedAtom F (insert (Fin.last m) (S'.map Fin.castSuccEmb)) := by
        rw [closedAtom_succ_insert]
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq]
      exact hPA _
    have hPA2 : ∀ S' : Finset (Fin m), P ((A.1 \ F (Fin.last m)) ∩ closedAtom F' S') := by
      intro S'
      have heq : (A.1 \ F (Fin.last m)) ∩ closedAtom F' S' =
          A.1 ∩ closedAtom F (S'.map Fin.castSuccEmb) := by
        rw [closedAtom_succ_map]
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [heq]
      exact hPA _
    have ih1 := ih F' hF' ⟨A.1 ∩ F (Fin.last m), hP_inter A.2 hFlast⟩ hPA1
    have ih2 := ih F' hF' ⟨A.1 \ F (Fin.last m), hP_sdiff A.2 hFlast⟩ hPA2
    rw [ih1, ih2] at hsplit
    rw [hsplit]
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (m + 1)) =>
      Fin.last m ∈ S)]
    congr 1
    · refine Finset.sum_bij (fun S' _ => insert (Fin.last m) (S'.map Fin.castSuccEmb))
        (fun S' _ => by simp)
        (fun S₁ _ S₂ _ h => ?_)
        (fun S hS => ?_)
        (fun S' _ => ?_)
      · ext k
        have hk := Finset.ext_iff.mp h k.castSucc
        simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at hk
        constructor
        · intro hk1
          rcases hk.mp (Or.inr ⟨k, hk1, rfl⟩) with heq | ⟨j, hj, hjeq⟩
          · exact absurd heq (Fin.castSucc_ne_last k)
          · exact Fin.castSucc_inj.mp hjeq ▸ hj
        · intro hk2
          rcases hk.mpr (Or.inr ⟨k, hk2, rfl⟩) with heq | ⟨j, hj, hjeq⟩
          · exact absurd heq (Fin.castSucc_ne_last k)
          · exact Fin.castSucc_inj.mp hjeq ▸ hj
      · rw [Finset.mem_filter] at hS
        refine ⟨Finset.univ.filter (fun k : Fin m => k.castSucc ∈ S), Finset.mem_univ _, ?_⟩
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [hS.2]
        · intro j
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.castSuccEmb_apply]
          constructor
          · rintro (heq | ⟨i, hi, hieq⟩)
            · exact absurd heq (Fin.castSucc_ne_last j)
            · exact Fin.castSucc_inj.mp hieq ▸ hi
          · intro hj
            exact Or.inr ⟨j, hj, rfl⟩
      · congr 1
        apply Subtype.ext
        dsimp only
        rw [closedAtom_succ_insert]
        ext x; simp only [Set.mem_inter_iff]; tauto
    · refine Finset.sum_bij (fun S' _ => S'.map Fin.castSuccEmb)
        (fun S' _ => by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ hj
          exact Fin.castSucc_ne_last j hj)
        (fun S₁ _ S₂ _ h => Finset.map_injective Fin.castSuccEmb h)
        (fun S hS => ?_)
        (fun S' _ => ?_)
      · rw [Finset.mem_filter] at hS
        refine ⟨Finset.univ.filter (fun k : Fin m => k.castSucc ∈ S), Finset.mem_univ _, ?_⟩
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply, hS.2, iff_false, not_exists, not_and]
          intro j _ hj
          exact Fin.castSucc_ne_last j hj
        · intro j
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨i, hi, hieq⟩
            exact Fin.castSucc_inj.mp hieq ▸ hi
          · intro hj
            exact ⟨j, hj, rfl⟩
      · congr 1
        apply Subtype.ext
        dsimp only
        rw [closedAtom_succ_map]
        ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto

/-- Every constructible set is a finite union of closed-set atoms. -/
private lemma isConstructible_exists_closedAtoms {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : Topology.IsConstructible C) :
    ∃ (m : ℕ) (F : Fin m → Set X), (∀ k, IsClosed (F k)) ∧
      ∃ I : Finset (Finset (Fin m)), C = ⋃ S ∈ I, closedAtom F S := by
  induction hC using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    refine ⟨1, fun _ => Uᶜ, fun _ => hUopen.isClosed_compl, {∅}, ?_⟩
    ext x
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, mem_closedAtom,
      Finset.notMem_empty, iff_false, Set.mem_compl_iff, not_not]
    constructor
    · intro hx _
      exact hx
    · intro h
      exact h 0
  | compl s _ ih =>
    obtain ⟨m, F, hF, I, rfl⟩ := ih
    classical
    refine ⟨m, F, hF, Finset.univ \ I, ?_⟩
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
    obtain ⟨S₀, hS₀⟩ := exists_mem_closedAtom F x
    constructor
    · intro hnot
      refine ⟨S₀, ?_, hS₀⟩
      intro hS₀I
      exact hnot ⟨S₀, hS₀I, hS₀⟩
    · rintro ⟨S, hSnI, hS⟩ ⟨T, hTI, hT⟩
      have hST : S = T := by
        by_contra hne
        exact Set.disjoint_left.mp (closedAtom_pairwiseDisjoint F (Set.mem_univ S)
          (Set.mem_univ T) hne) hS hT
      exact hSnI (hST ▸ hTI)
  | union s _ t _ ihs iht =>
    obtain ⟨m₁, F₁, hF₁, I₁, rfl⟩ := ihs
    obtain ⟨m₂, F₂, hF₂, I₂, rfl⟩ := iht
    classical
    let F : Fin (m₁ + m₂) → Set X := Fin.append F₁ F₂
    have hF : ∀ k, IsClosed (F k) := Fin.addCases (fun i => by simpa [F] using hF₁ i) (fun j => by simpa [F] using hF₂ j)
    let leftR : Finset (Fin (m₁ + m₂)) → Finset (Fin m₁) :=
      fun S => Finset.univ.filter (fun i : Fin m₁ => Fin.castAdd m₂ i ∈ S)
    let rightR : Finset (Fin (m₁ + m₂)) → Finset (Fin m₂) :=
      fun S => Finset.univ.filter (fun j : Fin m₂ => Fin.natAdd m₁ j ∈ S)
    let I : Finset (Finset (Fin (m₁ + m₂))) :=
      Finset.univ.filter (fun S => leftR S ∈ I₁ ∨ rightR S ∈ I₂)
    refine ⟨m₁ + m₂, F, hF, I, ?_⟩
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, I, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨S₀, hS₀⟩ := exists_mem_closedAtom F x
    have hL : x ∈ closedAtom F₁ (leftR S₀) := by
      rw [mem_closedAtom]
      intro i
      have hi := (mem_closedAtom F S₀ x).mp hS₀ (Fin.castAdd m₂ i)
      simp only [F, Fin.append_left] at hi
      simp only [leftR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    have hR : x ∈ closedAtom F₂ (rightR S₀) := by
      rw [mem_closedAtom]
      intro j
      have hj := (mem_closedAtom F S₀ x).mp hS₀ (Fin.natAdd m₁ j)
      simp only [F, Fin.append_right] at hj
      simp only [rightR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    constructor
    · rintro (⟨S₁, hS₁I, hS₁⟩ | ⟨S₂, hS₂I, hS₂⟩)
      · have heq : leftR S₀ = S₁ := by
          by_contra hne
          exact Set.disjoint_left.mp (closedAtom_pairwiseDisjoint F₁ (Set.mem_univ _)
            (Set.mem_univ _) hne) hL hS₁
        exact ⟨S₀, Or.inl (heq ▸ hS₁I), hS₀⟩
      · have heq : rightR S₀ = S₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (closedAtom_pairwiseDisjoint F₂ (Set.mem_univ _)
            (Set.mem_univ _) hne) hR hS₂
        exact ⟨S₀, Or.inr (heq ▸ hS₂I), hS₀⟩
    · rintro ⟨S, hSI, hS⟩
      have hSS₀ : S = S₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (closedAtom_pairwiseDisjoint F (Set.mem_univ _)
          (Set.mem_univ _) hne) hS hS₀
      subst hSS₀
      rcases hSI with h1 | h2
      · exact Or.inl ⟨leftR S, h1, hL⟩
      · exact Or.inr ⟨rightR S, h2, hR⟩

private lemma exists_closed_diff_decomp {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : Topology.IsConstructible C) :
    ∃ (m : ℕ) (Y Z : Fin m → Set X),
      (∀ i, IsClosed (Y i)) ∧ (∀ i, IsClosed (Z i)) ∧ (∀ i, Z i ⊆ Y i) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) ∧
      C = ⋃ i, (Y i \ Z i) := by
  obtain ⟨k, F, hF, I, rfl⟩ := isConstructible_exists_closedAtoms hC
  let e := I.equivFin
  refine ⟨I.card,
    fun i => ⋂ r ∈ (e.symm i).1, F r,
    fun i => (⋂ r ∈ (e.symm i).1, F r) ∩ (⋃ r ∈ (Finset.univ \ (e.symm i).1), F r),
    fun i => isClosed_biInter fun r _ => hF r,
    fun i => (isClosed_biInter fun r _ => hF r).inter
      (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun r _ => hF r),
    fun _ => Set.inter_subset_left, ?_, ?_⟩
  · intro i _ j _ hij
    have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h =>
      hij (e.symm.injective (Subtype.ext h))
    have hpiece : ∀ t : Fin I.card,
        (⋂ r ∈ (e.symm t).1, F r) \
          ((⋂ r ∈ (e.symm t).1, F r) ∩ (⋃ r ∈ (Finset.univ \ (e.symm t).1), F r)) =
        closedAtom F (e.symm t).1 := by
      intro t
      ext x; simp only [closedAtom, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    change Disjoint _ _
    dsimp only
    rw [hpiece i, hpiece j]
    exact closedAtom_pairwiseDisjoint F (Set.mem_univ _) (Set.mem_univ _) hne
  · ext x
    simp only [Set.mem_iUnion]
    have hpiece : ∀ t : Fin I.card,
        (⋂ r ∈ (e.symm t).1, F r) \
          ((⋂ r ∈ (e.symm t).1, F r) ∩ (⋃ r ∈ (Finset.univ \ (e.symm t).1), F r)) =
        closedAtom F (e.symm t).1 := by
      intro t
      ext y; simp only [closedAtom, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    simp_rw [hpiece]
    constructor
    · rintro ⟨S, hSI, hxS⟩
      refine ⟨e ⟨S, hSI⟩, ?_⟩
      simpa using hxS
    · rintro ⟨i, hxi⟩
      exact ⟨(e.symm i).1, (e.symm i).2, hxi⟩

end NoetherianAndAtoms

section WellDefinedClassAndExtension

/-- Given two finite disjoint closed-difference decompositions of the same set `C`, their
associated Grothendieck classes `∑ ([Y_i] - [Z_i])` are equal in `K_0(X)`. -/
private lemma decomp_sum_eq {X : Type*} [TopologicalSpace X]
    {m₁ m₂ : ℕ}
    {Y₁ Z₁ : Fin m₁ → Set X} (hY₁ : ∀ i, IsClosed (Y₁ i)) (hZ₁ : ∀ i, IsClosed (Z₁ i))
    (hsub₁ : ∀ i, Z₁ i ⊆ Y₁ i)
    (hdisj₁ : Set.PairwiseDisjoint (Set.univ : Set (Fin m₁)) (fun i => Y₁ i \ Z₁ i))
    {Y₂ Z₂ : Fin m₂ → Set X} (hY₂ : ∀ j, IsClosed (Y₂ j)) (hZ₂ : ∀ j, IsClosed (Z₂ j))
    (hsub₂ : ∀ j, Z₂ j ⊆ Y₂ j)
    (hdisj₂ : Set.PairwiseDisjoint (Set.univ : Set (Fin m₂)) (fun j => Y₂ j \ Z₂ j))
    (heq : (⋃ i, (Y₁ i \ Z₁ i)) = (⋃ j, (Y₂ j \ Z₂ j))) :
    ∑ i : Fin m₁,
      (classOf ⟨Y₁ i, (hY₁ i).isLocallyClosed⟩ - classOf ⟨Z₁ i, (hZ₁ i).isLocallyClosed⟩) =
    ∑ j : Fin m₂,
      (classOf ⟨Y₂ j, (hY₂ j).isLocallyClosed⟩ - classOf ⟨Z₂ j, (hZ₂ j).isLocallyClosed⟩) := by
  classical
  let F₁ : Fin (m₁ + m₁) → Set X := Fin.append Y₁ Z₁
  let F₂ : Fin (m₂ + m₂) → Set X := Fin.append Y₂ Z₂
  let F : Fin ((m₁ + m₁) + (m₂ + m₂)) → Set X := Fin.append F₁ F₂
  have hF₁ : ∀ k, IsClosed (F₁ k) := Fin.addCases (fun i => by dsimp only [F₁]; rw [Fin.append_left]; exact hY₁ i) (fun j => by dsimp only [F₁]; rw [Fin.append_right]; exact hZ₁ j)
  have hF₂ : ∀ k, IsClosed (F₂ k) := Fin.addCases (fun i => by dsimp only [F₂]; rw [Fin.append_left]; exact hY₂ i) (fun j => by dsimp only [F₂]; rw [Fin.append_right]; exact hZ₂ j)
  have hF : ∀ k, IsClosed (F k) := Fin.addCases (fun i => by simpa [F] using hF₁ i) (fun j => by simpa [F] using hF₂ j)
  let C : Set X := ⋃ i, (Y₁ i \ Z₁ i)
  have hLC : ∀ (A : LocallyClosedSet X) (S : Finset (Fin ((m₁ + m₁) + (m₂ + m₂)))),
      IsLocallyClosed (A.1 ∩ closedAtom F S) :=
    fun A S => A.2.inter (closedAtom_isLocallyClosed F hF S)
  have hsum_side :
      ∀ (m : ℕ) (Y Z : Fin m → Set X) (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i))
        (hsub : ∀ i, Z i ⊆ Y i)
        (hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i))
        (hCeq : (⋃ i, (Y i \ Z i)) = C)
        (hmemY : ∀ i : Fin m, ∃ k, F k = Y i)
        (hmemZ : ∀ i : Fin m, ∃ k, F k = Z i),
        ∑ i : Fin m,
          (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ((m₁ + m₁) + (m₂ + m₂))) =>
            (C ∩ closedAtom F S).Nonempty),
          classOf ⟨closedAtom F S, closedAtom_isLocallyClosed F hF S⟩ := by
    intro m Y Z hY hZ hsub hdisj hCeq hmemY hmemZ
    have hstep1 :
        ∑ i : Fin m,
          (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩) =
        ∑ i : Fin m,
          ∑ S : Finset (Fin ((m₁ + m₁) + (m₂ + m₂))),
            classOf ⟨(Y i \ Z i) ∩ closedAtom F S,
              hLC ⟨Y i \ Z i, (hY i).isLocallyClosed.inter (hZ i).isOpen_compl.isLocallyClosed⟩
                S⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← classOf_sdiff_closed (hY i) (hZ i) (hsub i)]
      exact scissors_atom_sum IsLocallyClosed
        (fun hA hF0 => hA.inter hF0.isLocallyClosed)
        (fun hA hF0 => hA.inter hF0.isOpen_compl.isLocallyClosed)
        classOf classOf_scissors _ F hF
        ⟨Y i \ Z i, (hY i).isLocallyClosed.inter (hZ i).isOpen_compl.isLocallyClosed⟩
        (fun S => hLC _ S)
    rw [hstep1, Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin ((m₁ + m₁) + (m₂ + m₂))) => (C ∩ closedAtom F S).Nonempty)]
    have hzero :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ((m₁ + m₁) + (m₂ + m₂))) =>
            ¬(C ∩ closedAtom F S).Nonempty),
          ∑ i : Fin m,
            classOf ⟨(Y i \ Z i) ∩ closedAtom F S,
              hLC ⟨Y i \ Z i, (hY i).isLocallyClosed.inter (hZ i).isOpen_compl.isLocallyClosed⟩
                S⟩ = 0 := by
      refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mem_filter] at hS
      have hempty : (Y i \ Z i) ∩ closedAtom F S = ∅ := by
        by_contra hne
        obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hxC : x ∈ C := hCeq ▸ Set.mem_iUnion.mpr ⟨i, hx1⟩
        exact hS.2 ⟨x, hxC, hx2⟩
      rw [classOf_congr (V₂ := ⟨∅, isClosed_empty.isLocallyClosed⟩) hempty, classOf_empty]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter] at hS
    obtain ⟨x₀, hx₀C, hx₀S⟩ := hS.2
    rw [← hCeq, Set.mem_iUnion] at hx₀C
    obtain ⟨i₀, hx₀i₀⟩ := hx₀C
    have hsub_atom : closedAtom F S ⊆ Y i₀ \ Z i₀ := by
      intro x hxS
      obtain ⟨kY, hkY⟩ := hmemY i₀
      obtain ⟨kZ, hkZ⟩ := hmemZ i₀
      have hxY : x ∈ Y i₀ := by
        rw [← hkY, (mem_closedAtom F S x).mp hxS kY, ← (mem_closedAtom F S x₀).mp hx₀S kY, hkY]
        exact hx₀i₀.1
      have hxZ : x ∉ Z i₀ := by
        rw [← hkZ, (mem_closedAtom F S x).mp hxS kZ, ← (mem_closedAtom F S x₀).mp hx₀S kZ, hkZ]
        exact hx₀i₀.2
      exact ⟨hxY, hxZ⟩
    rw [Finset.sum_eq_single i₀]
    · exact classOf_congr (Set.inter_eq_right.mpr hsub_atom)
    · intro i _ hii₀
      have hempty : (Y i \ Z i) ∩ closedAtom F S = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨hxi, hxS⟩
        exact Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ i₀) hii₀)
          hxi (hsub_atom hxS)
      rw [classOf_congr (V₂ := ⟨∅, isClosed_empty.isLocallyClosed⟩) hempty, classOf_empty]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have h1 := hsum_side m₁ Y₁ Z₁ hY₁ hZ₁ hsub₁ hdisj₁ rfl
    (fun i => ⟨Fin.castAdd (m₂ + m₂) (Fin.castAdd m₁ i), by simp [F, F₁]⟩)
    (fun i => ⟨Fin.castAdd (m₂ + m₂) (Fin.natAdd m₁ i), by dsimp only [F, F₁]; rw [Fin.append_left, Fin.append_right]⟩)
  have h2 := hsum_side m₂ Y₂ Z₂ hY₂ hZ₂ hsub₂ hdisj₂ heq.symm
    (fun j => ⟨Fin.natAdd (m₁ + m₁) (Fin.castAdd m₂ j), by simp [F, F₂]⟩)
    (fun j => ⟨Fin.natAdd (m₁ + m₁) (Fin.natAdd m₂ j), by dsimp only [F, F₂]; rw [Fin.append_right, Fin.append_right]⟩)
  rw [h1, h2]

private lemma part1_constructible_class (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    (∀ C : ConstructibleSet X,
      ∃ (m : ℕ) (Y Z : Fin m → Set X),
        (∀ i, IsClosed (Y i)) ∧ (∀ i, IsClosed (Z i)) ∧ (∀ i, Z i ⊆ Y i) ∧
        Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) ∧
        C.1 = ⋃ i, (Y i \ Z i)) ∧
    ∃! classC : ConstructibleSet X → GrothendieckGroup X,
      (∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
          (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
          (∀ i, Z i ⊆ Y i) →
          Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
          C.1 = ⋃ i, (Y i \ Z i) →
          classC C = ∑ i : Fin m,
            (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩)) ∧
      (∀ V : LocallyClosedSet X,
        ∃ hVc : Topology.IsConstructible V.1, classC ⟨V.1, hVc⟩ = classOf V) ∧
      (∀ C₁ C₂ : ConstructibleSet X, Disjoint C₁.1 C₂.1 →
        classC ⟨C₁.1 ∪ C₂.1, C₁.2.union C₂.2⟩ = classC C₁ + classC C₂) := by
  have hex : ∀ C : ConstructibleSet X,
      ∃ (m : ℕ) (Y Z : Fin m → Set X),
        (∀ i, IsClosed (Y i)) ∧ (∀ i, IsClosed (Z i)) ∧ (∀ i, Z i ⊆ Y i) ∧
        Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) ∧
        C.1 = ⋃ i, (Y i \ Z i) :=
    fun C => exists_closed_diff_decomp C.2
  refine ⟨hex, ?_⟩
  let classC : ConstructibleSet X → GrothendieckGroup X := fun C =>
    let m := (hex C).choose
    let Y := (hex C).choose_spec.choose
    let Z := (hex C).choose_spec.choose_spec.choose
    let h := (hex C).choose_spec.choose_spec.choose_spec
    ∑ i : Fin m,
      (classOf ⟨Y i, (h.1 i).isLocallyClosed⟩ - classOf ⟨Z i, (h.2.1 i).isLocallyClosed⟩)
  have hclassC_eq :
      ∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
        (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
        (∀ i, Z i ⊆ Y i) →
        Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
        C.1 = ⋃ i, (Y i \ Z i) →
        classC C = ∑ i : Fin m,
          (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩) := by
    intro C m Y Z hY hZ hsub hdisj hCeq
    dsimp only [classC]
    set m₀ := (hex C).choose
    set Y₀ := (hex C).choose_spec.choose
    set Z₀ := (hex C).choose_spec.choose_spec.choose
    have h₀ := (hex C).choose_spec.choose_spec.choose_spec
    exact decomp_sum_eq h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.1 hY hZ hsub hdisj
      (h₀.2.2.2.2.symm.trans hCeq)
  have hclassC_lc : ∀ V : LocallyClosedSet X,
      ∃ hVc : Topology.IsConstructible V.1, classC ⟨V.1, hVc⟩ = classOf V := by
    intro V
    have hVc := isConstructible_of_isLocallyClosed_noetherian V.2
    refine ⟨hVc, ?_⟩
    rcases V.2 with ⟨U, Y, hU, hY, hVY⟩
    let Z : Set X := Y ∩ Uᶜ
    have hZ : IsClosed Z := hY.inter hU.isClosed_compl
    have hZY : Z ⊆ Y := Set.inter_subset_left
    have hdiff : Y \ Z = V.1 := by
      rw [hVY]
      ext x; simp only [Z, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have h1 := hclassC_eq ⟨V.1, hVc⟩ 1 (fun _ => Y) (fun _ => Z) (fun _ => hY) (fun _ => hZ)
      (fun _ => hZY) (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
      (by simp [hdiff, Set.iUnion_const])
    rw [h1, Fin.sum_univ_one, ← classOf_sdiff_closed hY hZ hZY]
    exact classOf_congr hdiff
  have hclassC_add : ∀ C₁ C₂ : ConstructibleSet X, Disjoint C₁.1 C₂.1 →
      classC ⟨C₁.1 ∪ C₂.1, C₁.2.union C₂.2⟩ = classC C₁ + classC C₂ := by
    intro C₁ C₂ hdisjC
    obtain ⟨m₁, Y₁, Z₁, hY₁, hZ₁, hsub₁, hdisj₁, hC₁⟩ := hex C₁
    obtain ⟨m₂, Y₂, Z₂, hY₂, hZ₂, hsub₂, hdisj₂, hC₂⟩ := hex C₂
    let Y : Fin (m₁ + m₂) → Set X := Fin.append Y₁ Y₂
    let Z : Fin (m₁ + m₂) → Set X := Fin.append Z₁ Z₂
    have hY : ∀ k, IsClosed (Y k) := Fin.addCases (fun i => by simpa [Y] using hY₁ i) (fun j => by simpa [Y] using hY₂ j)
    have hZ : ∀ k, IsClosed (Z k) := Fin.addCases (fun i => by simpa [Z] using hZ₁ i) (fun j => by simpa [Z] using hZ₂ j)
    have hsub : ∀ k, Z k ⊆ Y k := Fin.addCases (fun i => by simpa [Y, Z] using hsub₁ i) (fun j => by simpa [Y, Z] using hsub₂ j)
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin (m₁ + m₂))) (fun k => Y k \ Z k) := by
      intro a _ b _ hab
      revert hab
      refine Fin.addCases (fun i => Fin.addCases (fun j hab => ?_) (fun j _ => ?_) b)
        (fun i => Fin.addCases (fun j _ => ?_) (fun j hab => ?_) b) a
      · simp only [Function.onFun, Y, Z, Fin.append_left]
        have hij : i ≠ j := fun h => hab (by subst h; rfl)
        exact hdisj₁ (Set.mem_univ i) (Set.mem_univ j) hij
      · simp only [Function.onFun, Y, Z, Fin.append_left, Fin.append_right]
        exact hdisjC.mono (hC₁ ▸ Set.subset_iUnion (fun r => Y₁ r \ Z₁ r) i)
          (hC₂ ▸ Set.subset_iUnion (fun r => Y₂ r \ Z₂ r) j)
      · simp only [Function.onFun, Y, Z, Fin.append_left, Fin.append_right]
        exact hdisjC.symm.mono (hC₂ ▸ Set.subset_iUnion (fun r => Y₂ r \ Z₂ r) i)
          (hC₁ ▸ Set.subset_iUnion (fun r => Y₁ r \ Z₁ r) j)
      · simp only [Function.onFun, Y, Z, Fin.append_right]
        have hij : i ≠ j := fun h => hab (by subst h; rfl)
        exact hdisj₂ (Set.mem_univ i) (Set.mem_univ j) hij
    have hunion : C₁.1 ∪ C₂.1 = ⋃ k : Fin (m₁ + m₂), (Y k \ Z k) := by
      rw [hC₁, hC₂]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨Fin.castAdd m₂ i, by simpa [Y, Z] using hi⟩
        · exact ⟨Fin.natAdd m₁ j, by simpa [Y, Z] using hj⟩
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · exact Or.inl ⟨i, by simpa [Y, Z] using hk⟩
        · exact Or.inr ⟨j, by simpa [Y, Z] using hk⟩
    rw [hclassC_eq ⟨C₁.1 ∪ C₂.1, C₁.2.union C₂.2⟩ (m₁ + m₂) Y Z hY hZ hsub hdisj hunion,
      hclassC_eq C₁ m₁ Y₁ Z₁ hY₁ hZ₁ hsub₁ hdisj₁ hC₁,
      hclassC_eq C₂ m₂ Y₂ Z₂ hY₂ hZ₂ hsub₂ hdisj₂ hC₂,
      Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Y, Z]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Y, Z]
  refine ⟨classC, ⟨hclassC_eq, hclassC_lc, hclassC_add⟩, ?_⟩
  intro classC' ⟨hC'eq, _, _⟩
  funext C
  obtain ⟨m, Y, Z, hY, hZ, hsub, hdisj, hC⟩ := hex C
  rw [hC'eq C m Y Z hY hZ hsub hdisj hC, hclassC_eq C m Y Z hY hZ hsub hdisj hC]

private lemma part2_euler_extension (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X]
    (G : Type*) [AddCommGroup G]
    (χ : LocallyClosedSet X → G)
    (hχ : ∀ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
      χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
          + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) :
    (∃! φ : GrothendieckGroup X →+ G, ∀ V : LocallyClosedSet X, φ (classOf V) = χ V) ∧
    (∀ (φ : GrothendieckGroup X →+ G), (∀ V : LocallyClosedSet X, φ (classOf V) = χ V) →
      ∃! χ_ext : ConstructibleSet X → G,
        (∀ (V : LocallyClosedSet X) (hVc : Topology.IsConstructible V.1),
          χ_ext ⟨V.1, hVc⟩ = χ V) ∧
        (∀ (C : ConstructibleSet X) (F : Set X), IsClosed F →
          ∃ (hCF : Topology.IsConstructible (C.1 ∩ F))
            (hCdF : Topology.IsConstructible (C.1 \ F)),
            χ_ext C = χ_ext ⟨C.1 ∩ F, hCF⟩ + χ_ext ⟨C.1 \ F, hCdF⟩) ∧
        (∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
            (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
            (∀ i, Z i ⊆ Y i) →
            Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
            C.1 = ⋃ i, (Y i \ Z i) →
            χ_ext C =
              ∑ i : Fin m, χ ⟨Y i \ Z i, (hY i).isLocallyClosed.inter
                (hZ i).isOpen_compl.isLocallyClosed⟩ ∧
            χ_ext C =
              φ (∑ i : Fin m,
                (classOf ⟨Y i, (hY i).isLocallyClosed⟩
                  - classOf ⟨Z i, (hZ i).isLocallyClosed⟩)))) := by
  refine ⟨⟨liftGrothendieck χ hχ, liftGrothendieck_classOf χ hχ,
    fun φ hφ => grothendieck_hom_unique φ (liftGrothendieck χ hχ)
      (fun V => (hφ V).trans (liftGrothendieck_classOf χ hχ V).symm)⟩, ?_⟩
  intro φ hφ
  obtain ⟨_, ⟨classC, ⟨hclassC_eq, hclassC_lc, hclassC_add⟩, _⟩⟩ :=
    part1_constructible_class X
  let χ_ext : ConstructibleSet X → G := fun C => φ (classC C)
  have h_lc : ∀ (V : LocallyClosedSet X) (hVc : Topology.IsConstructible V.1),
      χ_ext ⟨V.1, hVc⟩ = χ V := by
    intro V hVc
    obtain ⟨hVc', hEq⟩ := hclassC_lc V
    have hsub : (⟨V.1, hVc⟩ : ConstructibleSet X) = ⟨V.1, hVc'⟩ := rfl
    dsimp only [χ_ext]
    rw [hsub, hEq, hφ V]
  have h_sciss : ∀ (C : ConstructibleSet X) (F : Set X) (hF : IsClosed F),
      ∃ (hCF : Topology.IsConstructible (C.1 ∩ F))
        (hCdF : Topology.IsConstructible (C.1 \ F)),
        χ_ext C = χ_ext ⟨C.1 ∩ F, hCF⟩ + χ_ext ⟨C.1 \ F, hCdF⟩ := by
    intro C F hF
    have hFc := isConstructible_of_isClosed_noetherian hF
    have hCF : Topology.IsConstructible (C.1 ∩ F) := C.2.inter hFc
    have hCdF : Topology.IsConstructible (C.1 \ F) := C.2.sdiff hFc
    refine ⟨hCF, hCdF, ?_⟩
    have hdisj : Disjoint (C.1 ∩ F) (C.1 \ F) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1.2
    have hunion : (C.1 ∩ F) ∪ (C.1 \ F) = C.1 := Set.inter_union_sdiff C.1 F
    have hCsub : C = ⟨(C.1 ∩ F) ∪ (C.1 \ F), hCF.union hCdF⟩ := Subtype.ext hunion.symm
    dsimp only [χ_ext]
    conv_lhs => rw [hCsub]
    rw [hclassC_add ⟨C.1 ∩ F, hCF⟩ ⟨C.1 \ F, hCdF⟩ hdisj, map_add]
  have h_decomp :
      ∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
        (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
        (∀ i, Z i ⊆ Y i) →
        Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
        C.1 = ⋃ i, (Y i \ Z i) →
        χ_ext C =
          ∑ i : Fin m, χ ⟨Y i \ Z i, (hY i).isLocallyClosed.inter
            (hZ i).isOpen_compl.isLocallyClosed⟩ ∧
        χ_ext C =
          φ (∑ i : Fin m,
            (classOf ⟨Y i, (hY i).isLocallyClosed⟩
              - classOf ⟨Z i, (hZ i).isLocallyClosed⟩)) := by
    intro C m Y Z hY hZ hsub hdisj hC
    have h2 : χ_ext C =
        φ (∑ i : Fin m,
          (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩)) := by
      dsimp only [χ_ext]
      rw [hclassC_eq C m Y Z hY hZ hsub hdisj hC]
    refine ⟨?_, h2⟩
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← classOf_sdiff_closed (hY i) (hZ i) (hsub i), hφ]
  refine ⟨χ_ext, ⟨h_lc, h_sciss, h_decomp⟩, ?_⟩
  intro χ' ⟨h'_lc, h'_sciss, _⟩
  funext C
  obtain ⟨m, F, hF, I, hC⟩ := isConstructible_exists_closedAtoms C.2
  have hsciss_fn : ∀ (μ : ConstructibleSet X → G),
      (∀ (A : ConstructibleSet X) (F0 : Set X) (hF0 : IsClosed F0),
        ∃ (h1 : Topology.IsConstructible (A.1 ∩ F0))
          (h2 : Topology.IsConstructible (A.1 \ F0)),
          μ A = μ ⟨A.1 ∩ F0, h1⟩ + μ ⟨A.1 \ F0, h2⟩) →
      ∀ (A : ConstructibleSet X) (F0 : Set X) (hF0 : IsClosed F0),
        μ A = μ ⟨A.1 ∩ F0, A.2.inter (isConstructible_of_isClosed_noetherian hF0)⟩ +
              μ ⟨A.1 \ F0, A.2.sdiff (isConstructible_of_isClosed_noetherian hF0)⟩ := by
    intro μ hμ A F0 hF0
    obtain ⟨_, _, hEq⟩ := hμ A F0 hF0
    exact hEq
  have hPA : ∀ S : Finset (Fin m), Topology.IsConstructible (C.1 ∩ closedAtom F S) := fun S =>
    C.2.inter (isConstructible_of_isLocallyClosed_noetherian (closedAtom_isLocallyClosed F hF S))
  have hsplit1 := scissors_atom_sum Topology.IsConstructible
    (fun hA hF0 => hA.inter (isConstructible_of_isClosed_noetherian hF0))
    (fun hA hF0 => hA.sdiff (isConstructible_of_isClosed_noetherian hF0))
    χ' (hsciss_fn χ' h'_sciss) m F hF C hPA
  have hsplit2 := scissors_atom_sum Topology.IsConstructible
    (fun hA hF0 => hA.inter (isConstructible_of_isClosed_noetherian hF0))
    (fun hA hF0 => hA.sdiff (isConstructible_of_isClosed_noetherian hF0))
    χ_ext (hsciss_fn χ_ext h_sciss) m F hF C hPA
  rw [hsplit1, hsplit2]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hSI : S ∈ I
  · have hinter : C.1 ∩ closedAtom F S = closedAtom F S := by
      rw [hC]
      exact Set.inter_eq_right.mpr (Set.subset_biUnion_of_mem hSI)
    have hlcS : IsLocallyClosed (C.1 ∩ closedAtom F S) :=
      hinter.symm ▸ closedAtom_isLocallyClosed F hF S
    rw [h'_lc ⟨C.1 ∩ closedAtom F S, hlcS⟩ (hPA S),
        h_lc ⟨C.1 ∩ closedAtom F S, hlcS⟩ (hPA S)]
  · have hinter : C.1 ∩ closedAtom F S = ∅ := by
      rw [hC, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxC, hxS⟩
      rw [Set.mem_iUnion] at hxC
      obtain ⟨T, hxT⟩ := hxC
      rw [Set.mem_iUnion] at hxT
      obtain ⟨hTI, hxT⟩ := hxT
      have hST : S = T := by
        by_contra hne
        exact Set.disjoint_left.mp (closedAtom_pairwiseDisjoint F (Set.mem_univ S)
          (Set.mem_univ T) hne) hxS hxT
      exact hSI (hST ▸ hTI)
    have hlcS : IsLocallyClosed (C.1 ∩ closedAtom F S) :=
      hinter.symm ▸ isClosed_empty.isLocallyClosed
    rw [h'_lc ⟨C.1 ∩ closedAtom F S, hlcS⟩ (hPA S),
        h_lc ⟨C.1 ∩ closedAtom F S, hlcS⟩ (hPA S)]

end WellDefinedClassAndExtension

section AffinePlaneWitness

private lemma affineOrigin_isMaximal : affineOrigin.asIdeal.IsMaximal := by
  have hsurj : Function.Surjective
      (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) : MvPolynomial (Fin 2) ℂ →+* ℂ) :=
    fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

private lemma affineOrigin_isClosed_singleton :
    IsClosed ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal affineOrigin).mpr affineOrigin_isMaximal

private lemma affineOrigin_eq_compl_basicOpens :
    ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) =
      ((PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 ∪
       (PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1)ᶜ := by
  have hmem_D : ∀ (f : MvPolynomial (Fin 2) ℂ) (q : PrimeSpectrum (MvPolynomial (Fin 2) ℂ)),
      q ∈ (PrimeSpectrum.basicOpen f).1 ↔ f ∉ q.asIdeal := fun _ _ => Iff.rfl
  ext p
  simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union, hmem_D, not_or, not_not]
  constructor
  · rintro rfl
    exact ⟨by
        change MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) (MvPolynomial.X 0) = 0
        exact MvPolynomial.eval_X _,
      by
        change MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) (MvPolynomial.X 1) = 0
        exact MvPolynomial.eval_X _⟩
  · rintro ⟨hx, hy⟩
    have hle : affineOrigin.asIdeal ≤ p.asIdeal := by
      intro g hg
      have hmod : ∀ f : MvPolynomial (Fin 2) ℂ,
          f - MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) f) ∈ p.asIdeal := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
          simp only [MvPolynomial.eval_C, sub_self]
          exact p.asIdeal.zero_mem
        | add f₁ f₂ ih₁ ih₂ =>
          have h1 : (f₁ + f₂) - MvPolynomial.C (MvPolynomial.eval (fun _ => (0 : ℂ)) (f₁ + f₂)) =
              (f₁ - MvPolynomial.C (MvPolynomial.eval (fun _ => (0 : ℂ)) f₁)) +
              (f₂ - MvPolynomial.C (MvPolynomial.eval (fun _ => (0 : ℂ)) f₂)) := by
            rw [map_add, map_add]; ring
          rw [h1]
          exact p.asIdeal.add_mem ih₁ ih₂
        | mul_X f i _ =>
          have hi : MvPolynomial.X i ∈ p.asIdeal := by
            fin_cases i
            · exact hx
            · exact hy
          have h0 : MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) (f * MvPolynomial.X i) = 0 := by
            rw [map_mul, MvPolynomial.eval_X, mul_zero]
          rw [h0, map_zero, sub_zero]
          exact p.asIdeal.mul_mem_left f hi
      have hg0 : MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) g = 0 := hg
      have hm := hmod g
      rw [hg0, map_zero, sub_zero] at hm
      exact hm
    have heq : affineOrigin.asIdeal = p.asIdeal :=
      (affineOrigin_isMaximal.eq_of_le p.isPrime.ne_top hle)
    exact PrimeSpectrum.ext heq.symm

private lemma puncturedLineUnionOrigin_isConstructible :
    Topology.IsConstructible puncturedLineUnionOrigin := by
  have hD0 : Topology.IsConstructible
      (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 :=
    PrimeSpectrum.isConstructible_basicOpen
  have hD1 : Topology.IsConstructible
      (PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 :=
    PrimeSpectrum.isConstructible_basicOpen
  have hO : Topology.IsConstructible
      ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) := by
    rw [affineOrigin_eq_compl_basicOpens]
    exact (hD0.union hD1).compl
  exact hD0.union hO

private lemma puncturedLineUnionOrigin_not_isLocallyClosed :
    ¬ IsLocallyClosed puncturedLineUnionOrigin := by
  rintro ⟨U, F, hU, hF, hUF⟩
  let R := MvPolynomial (Fin 2) ℂ
  let x : R := MvPolynomial.X (0 : Fin 2)
  let y : R := MvPolynomial.X (1 : Fin 2)
  -- Generic point p0 = (0)
  let p₀ : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  -- Line ideal px = (x) = ker(eval₂ C [0, X])
  let evalLine : R →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
  let pₓ : PrimeSpectrum R := ⟨RingHom.ker evalLine, RingHom.ker_isPrime evalLine⟩
  have hp₀_mem : p₀ ∈ puncturedLineUnionOrigin := by
    left
    change x ∉ (⊥ : Ideal R)
    rw [Ideal.mem_bot]
    exact MvPolynomial.X_ne_zero (0 : Fin 2)
  have hO_mem : affineOrigin ∈ puncturedLineUnionOrigin := Or.inr rfl
  have hpₓ_not_mem : pₓ ∉ puncturedLineUnionOrigin := by
    rintro (hD | hO)
    · change x ∉ RingHom.ker evalLine at hD
      apply hD
      change evalLine x = 0
      dsimp only [evalLine, x]
      rw [MvPolynomial.eval₂Hom_X']
      simp
    · rw [Set.mem_singleton_iff] at hO
      have hyO : y ∈ affineOrigin.asIdeal := by
        change MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) (MvPolynomial.X 1) = 0
        exact MvPolynomial.eval_X _
      have hyp : y ∈ pₓ.asIdeal := hO ▸ hyO
      change evalLine y = 0 at hyp
      have hval : evalLine y = Polynomial.X := by
        dsimp only [evalLine, y]
        rw [MvPolynomial.eval₂Hom_X']
        simp
      rw [hval] at hyp
      exact Polynomial.X_ne_zero hyp
  have hle_0x : p₀.asIdeal ≤ pₓ.asIdeal := bot_le
  have hle_xO : pₓ.asIdeal ≤ affineOrigin.asIdeal := by
    intro g hg
    change evalLine g = 0 at hg
    change MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) g = 0
    have hcomp : ∀ q : R, Polynomial.eval 0 (evalLine q) =
        MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        dsimp only [evalLine]
        rw [MvPolynomial.eval₂Hom_C, Polynomial.eval_C, MvPolynomial.eval_C]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
      | mul_X f i ih =>
        rw [map_mul, Polynomial.eval_mul, map_mul, ih, MvPolynomial.eval_X]
        dsimp only [evalLine]
        rw [MvPolynomial.eval₂Hom_X']
        fin_cases i <;> simp
    rw [← hcomp g, hg, Polynomial.eval_zero]
  -- Closed sets are stable under specialization in PrimeSpectrum
  have hF_spec : ∀ {p q : PrimeSpectrum R}, p.asIdeal ≤ q.asIdeal → p ∈ F → q ∈ F := by
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus F).mp hF
    intro p q hpq hp
    exact Set.Subset.trans hp hpq
  -- Open sets are stable under generalization in PrimeSpectrum
  have hU_gen : ∀ {p q : PrimeSpectrum R}, p.asIdeal ≤ q.asIdeal → q ∈ U → p ∈ U := by
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Uᶜ).mp hU.isClosed_compl
    intro p q hpq hqU
    by_contra hpU
    have hpUc : p ∈ Uᶜ := hpU
    rw [hs] at hpUc
    have hqUc : q ∈ Uᶜ := by
      rw [hs]
      exact Set.Subset.trans hpUc hpq
    exact hqUc hqU
  have hp₀_F : p₀ ∈ F := (hUF ▸ hp₀_mem).2
  have hO_U : affineOrigin ∈ U := (hUF ▸ hO_mem).1
  have hpₓ_F : pₓ ∈ F := hF_spec hle_0x hp₀_F
  have hpₓ_U : pₓ ∈ U := hU_gen hle_xO hO_U
  exact hpₓ_not_mem (hUF ▸ ⟨hpₓ_U, hpₓ_F⟩)

private lemma part3_witness :
    Topology.IsConstructible puncturedLineUnionOrigin ∧
    ¬ IsLocallyClosed puncturedLineUnionOrigin ∧
    ∀ (χ : LocallyClosedSet (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) → ℤ),
      (∀ (V : LocallyClosedSet (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)))
         (F : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) (hF : IsClosed F),
        χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
            + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) →
      ∃ (φ : GrothendieckGroup (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) →+ ℤ)
        (hD : IsLocallyClosed
          (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1)
        (hV : IsLocallyClosed (PrimeSpectrum.zeroLocus
          ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ))))
        (hO : IsLocallyClosed ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)))),
        (∀ V, φ (classOf V) = χ V) ∧
        φ (classOf ⟨Set.univ, isOpen_univ.isLocallyClosed⟩
           - classOf ⟨PrimeSpectrum.zeroLocus
               ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ)), hV⟩
           + classOf ⟨{affineOrigin}, hO⟩) =
          χ ⟨(PrimeSpectrum.basicOpen
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1, hD⟩ +
          χ ⟨{affineOrigin}, hO⟩ := by
  refine ⟨puncturedLineUnionOrigin_isConstructible,
    puncturedLineUnionOrigin_not_isLocallyClosed, ?_⟩
  intro χ hχ
  let φ := liftGrothendieck χ hχ
  have hD : IsLocallyClosed
      (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 :=
    (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).2.isLocallyClosed
  have hVclosed : IsClosed (PrimeSpectrum.zeroLocus
      ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ))) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hV : IsLocallyClosed (PrimeSpectrum.zeroLocus
      ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ))) :=
    hVclosed.isLocallyClosed
  have hO : IsLocallyClosed ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) :=
    affineOrigin_isClosed_singleton.isLocallyClosed
  refine ⟨φ, hD, hV, hO, liftGrothendieck_classOf χ hχ, ?_⟩
  have hdiff :
      Set.univ \ PrimeSpectrum.zeroLocus
          ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ)) =
        (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 := by
    ext p
    simp [PrimeSpectrum.mem_zeroLocus]
  have hsub := classOf_sdiff_closed isClosed_univ hVclosed (Set.subset_univ _)
  have hEq : classOf ⟨Set.univ, isOpen_univ.isLocallyClosed⟩
      - classOf ⟨PrimeSpectrum.zeroLocus
          ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ)), hV⟩ =
      classOf ⟨(PrimeSpectrum.basicOpen
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1, hD⟩ := by
    rw [classOf_congr (V₁ := ⟨Set.univ, isOpen_univ.isLocallyClosed⟩)
      (V₂ := ⟨Set.univ, isClosed_univ.isLocallyClosed⟩) rfl, ← hsub]
    exact classOf_congr hdiff
  rw [hEq, map_add, liftGrothendieck_classOf, liftGrothendieck_classOf]

end AffinePlaneWitness

end OMA.P_mo_319170

theorem OMA.solution : type_of% @OMA.S_mo_319170.main :=
  ⟨OMA.P_mo_319170.part1_constructible_class,
   OMA.P_mo_319170.part2_euler_extension,
   OMA.P_mo_319170.part3_witness⟩
