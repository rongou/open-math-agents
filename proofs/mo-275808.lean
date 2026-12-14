import OMAStatements.S_mo_275808
/-
Crux. For every a : ℕ → ℝ and every C A : ℝ with 0 < C, assume
(∀ p : ℕ, ¬ p.Prime → a p = 0) and (∀ p : ℕ, p.Prime → |a p| ≤ C / p).
If (fun t : ℝ => ∑' p : ℕ, a p * (p : ℝ) ^ (-t)) tends to A along 𝓝[>] 0,
then (fun N : ℕ => ∑ p ∈ Finset.range (N + 1), a p) tends to A along atTop.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open MeasureTheory Set

namespace TauCeti

/-- A set is Lipschitz parametrizable in dimension `d` if it is covered by finitely many
Lipschitz images of the unit cube in `Fin d → ℝ`. -/
def IsLipschitzParametrizable {E : Type*} [PseudoEMetricSpace E] (d : ℕ) (S : Set E) : Prop :=
  ∃ (n : ℕ) (C : NNReal) (f : Fin n → (Fin d → ℝ) → E),
    (∀ i, LipschitzOnWith C (f i) (Icc (0 : Fin d → ℝ) 1)) ∧
      S ⊆ ⋃ i, f i '' Icc (0 : Fin d → ℝ) 1

/-- A set is Lipschitz parametrizable in dimension `d` if and only if finitely many unit-cube
charts, all Lipschitz with a common constant on the unit cube, cover it. -/
theorem isLipschitzParametrizable_iff {E : Type*} [PseudoEMetricSpace E] {d : ℕ} {S : Set E} :
    IsLipschitzParametrizable d S ↔
      ∃ (n : ℕ) (C : NNReal) (f : Fin n → (Fin d → ℝ) → E),
        (∀ i, LipschitzOnWith C (f i) (Icc (0 : Fin d → ℝ) 1)) ∧
          S ⊆ ⋃ i, f i '' Icc (0 : Fin d → ℝ) 1 :=
  Iff.rfl

namespace IsLipschitzParametrizable

variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
  {d : ℕ} {S T : Set E}

/-- Every subset of a Lipschitz-parametrizable set is Lipschitz parametrizable with the same
charts. -/
theorem mono (hT : IsLipschitzParametrizable d T) (hST : S ⊆ T) :
    IsLipschitzParametrizable d S := by
  obtain ⟨n, C, f, hf, hT⟩ := isLipschitzParametrizable_iff.1 hT
  exact isLipschitzParametrizable_iff.2 ⟨n, C, f, hf, hST.trans hT⟩

/-- The empty set is Lipschitz parametrizable in every dimension. -/
theorem empty : IsLipschitzParametrizable d (∅ : Set E) := by
  exact isLipschitzParametrizable_iff.2 ⟨0, 0, Fin.elim0, fun i ↦ i.elim0, Set.empty_subset _⟩

/-- A singleton is Lipschitz parametrizable in every dimension. -/
theorem singleton (x : E) : IsLipschitzParametrizable d ({x} : Set E) := by
  refine isLipschitzParametrizable_iff.2 ⟨1, 0, fun (_ : Fin 1) (_ : Fin d → ℝ) ↦ x,
    fun _ ↦ (LipschitzWith.const (α := Fin d → ℝ) x).lipschitzOnWith, ?_⟩
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp hy
  subst y
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  exact ⟨0, by simp⟩

/-- The union of two Lipschitz-parametrizable sets in the same dimension is Lipschitz
parametrizable. -/
theorem union (hS : IsLipschitzParametrizable d S) (hT : IsLipschitzParametrizable d T) :
    IsLipschitzParametrizable d (S ∪ T) := by
  obtain ⟨m, C, f, hf, hSf⟩ := isLipschitzParametrizable_iff.1 hS
  obtain ⟨n, D, g, hg, hTg⟩ := isLipschitzParametrizable_iff.1 hT
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let charts : Fin (m + n) → (Fin d → ℝ) → E := fun i ↦
    Sum.elim f g (e.symm i)
  refine isLipschitzParametrizable_iff.2 ⟨m + n, max C D, charts, ?_, ?_⟩
  · intro i
    rcases h : e.symm i with j | j
    · simpa only [charts, h, Sum.elim_inl] using (hf j).weaken (le_max_left C D)
    · simpa only [charts, h, Sum.elim_inr] using (hg j).weaken (le_max_right C D)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSf hx)
      refine Set.mem_iUnion.2 ⟨e (Sum.inl i), ?_⟩
      simpa only [charts, Equiv.symm_apply_apply, Sum.elim_inl] using hi
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hTg hx)
      refine Set.mem_iUnion.2 ⟨e (Sum.inr i), ?_⟩
      simpa only [charts, Equiv.symm_apply_apply, Sum.elim_inr] using hi

/-- A finite union of sets parametrized in the same dimension is Lipschitz parametrizable. -/
theorem biUnion_finset {I : Type*} (s : Finset I) {A : I → Set E}
    (hA : ∀ i ∈ s, IsLipschitzParametrizable d (A i)) :
    IsLipschitzParametrizable d (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [empty]
  | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hA i (Finset.mem_insert_self i s)).union
        (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- A union over a finite index type of sets parametrized in dimension `d` is Lipschitz
parametrizable in dimension `d`. -/
theorem iUnion {I : Type*} [Finite I] {A : I → Set E}
    (hA : ∀ i, IsLipschitzParametrizable d (A i)) :
    IsLipschitzParametrizable d (⋃ i, A i) := by
  classical
  cases nonempty_fintype I
  rw [← Set.biUnion_univ, ← Finset.coe_univ, Finset.set_biUnion_coe]
  exact biUnion_finset Finset.univ fun i _ ↦ hA i

/-- A product of parametrized sets is Lipschitz parametrizable in the sum of the dimensions. -/
theorem prod {G : Type*} [PseudoEMetricSpace G] {e : ℕ} {T : Set G}
    (hS : IsLipschitzParametrizable d S) (hT : IsLipschitzParametrizable e T) :
    IsLipschitzParametrizable (d + e) (S ×ˢ T) := by
  obtain ⟨m, C, f, hf, hSf⟩ := isLipschitzParametrizable_iff.1 hS
  obtain ⟨n, D, g, hg, hTg⟩ := isLipschitzParametrizable_iff.1 hT
  -- Reading off a block of coordinates is `1`-Lipschitz and carries the cube into the cube.
  have hlip : ∀ {a : ℕ} (σ : Fin a → Fin (d + e)),
      LipschitzOnWith 1 (fun (x : Fin (d + e) → ℝ) k ↦ x (σ k)) (Icc 0 1) := fun _ ↦
    (LipschitzWith.of_edist_le fun x y ↦
      edist_pi_le_iff.2 fun k ↦ edist_le_pi_edist x y _).lipschitzOnWith
  have hmaps : ∀ {a : ℕ} (σ : Fin a → Fin (d + e)),
      Set.MapsTo (fun (x : Fin (d + e) → ℝ) k ↦ x (σ k)) (Icc 0 1) (Icc 0 1) :=
    fun _ _ hz ↦ ⟨fun _ ↦ hz.1 _, fun _ ↦ hz.2 _⟩
  refine isLipschitzParametrizable_iff.2 ⟨m * n, max C D, fun p x ↦
    (f (finProdFinEquiv.symm p).1 fun k ↦ x (Fin.castAdd e k),
      g (finProdFinEquiv.symm p).2 fun k ↦ x (Fin.natAdd d k)),
    fun p ↦ LipschitzOnWith.prodMk ?_ ?_, ?_⟩
  · simpa [Function.comp_def] using (hf _).comp (hlip _) (hmaps _)
  · simpa [Function.comp_def] using (hg _).comp (hlip _) (hmaps _)
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.1 (hSf hu)
    obtain ⟨j, b, hb, rfl⟩ := Set.mem_iUnion.1 (hTg hv)
    -- `Fin.append a b` is the cube point whose two blocks parametrize `u` and `v`.
    refine Set.mem_iUnion.2 ⟨finProdFinEquiv (i, j), Fin.append a b, ⟨?_, ?_⟩, by simp⟩
    · exact Fin.addCases (fun l ↦ by simpa using ha.1 l) fun l ↦ by simpa using hb.1 l
    · exact Fin.addCases (fun l ↦ by simpa using ha.2 l) fun l ↦ by simpa using hb.2 l

/-- A finite set is Lipschitz parametrizable in every dimension. -/
theorem finite (hS : S.Finite) : IsLipschitzParametrizable d S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact empty
  | @insert x S _ hS ih =>
      rw [insert_eq, singleton_union]
      exact (singleton (d := d) x).union ih

/-- The image of a Lipschitz-parametrizable set under a Lipschitz map is Lipschitz
parametrizable. -/
theorem image {g : E → F} {K : NNReal} (hg : LipschitzWith K g)
    (hS : IsLipschitzParametrizable d S) : IsLipschitzParametrizable d (g '' S) := by
  obtain ⟨n, C, f, hf, hSf⟩ := isLipschitzParametrizable_iff.1 hS
  refine isLipschitzParametrizable_iff.2
    ⟨n, K * C, fun i ↦ g ∘ f i, fun i ↦ hg.comp_lipschitzOnWith (hf i), ?_⟩
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 (hSf hx)
  exact Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩

/-- The image of the unit cube of `ι → ℝ` under a map that is `C¹` on that cube is Lipschitz
parametrizable in dimension `#ι`. The cube is indexed by an arbitrary finite type `ι` of
cardinality `d`, not by `Fin d` itself. -/
theorem image_unitCube_of_contDiffOn {ι G : Type*} [Fintype ι] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {d : ℕ} (hd : Fintype.card ι = d) {f : (ι → ℝ) → G}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    IsLipschitzParametrizable d (f '' Icc (0 : ι → ℝ) 1) := by
  set e := Fintype.equivFinOfCardEq hd
  set T : (Fin d → ℝ) → (ι → ℝ) := fun x i ↦ x (e i)
  have hmaps : Set.MapsTo T (Icc (0 : Fin d → ℝ) 1) (Icc (0 : ι → ℝ) 1) :=
    fun y hy ↦ ⟨fun i ↦ hy.1 _, fun i ↦ hy.2 _⟩
  have hdiff : ContDiffOn ℝ 1 (f ∘ T) (Icc (0 : Fin d → ℝ) 1) :=
    ContDiffOn.comp hf
      (ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ by simpa only [T] using (contDiff_apply ℝ ℝ (n := 1) (e i)))) hmaps
  -- A `C¹` map is Lipschitz on the compact convex cube, so `f ∘ T` is a single chart.
  obtain ⟨C, hC⟩ :=
    ContDiffOn.exists_lipschitzOnWith hdiff one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine isLipschitzParametrizable_iff.2 ⟨1, C, fun _ ↦ f ∘ T, fun _ ↦ hC,
    Set.subset_iUnion_of_subset 0 ?_⟩
  -- Reindexing by `e` maps the `Fin d`-cube onto the `ι`-cube, so that chart covers the image.
  rw [Set.image_comp]
  exact Set.image_mono fun y hy ↦ ⟨fun j ↦ y (e.symm j),
    ⟨fun j ↦ hy.1 _, fun j ↦ hy.2 _⟩, funext fun i ↦ congrArg y (e.symm_apply_apply i)⟩


/-- The image of a Lipschitz-parametrizable set under a locally Lipschitz map is Lipschitz
parametrizable. -/
theorem image_of_locallyLipschitz {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {d : ℕ}
    {S : Set E} {g : E → F} (hg : LocallyLipschitz g) (hS : IsLipschitzParametrizable d S) :
    IsLipschitzParametrizable d (g '' S) := by
  obtain ⟨n, C, f, hf, hSf⟩ := isLipschitzParametrizable_iff.1 hS
  -- Each chart has compact image, so `g` is Lipschitz on it with some constant `D i`.
  choose D hD using fun i ↦ hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn (hf i).continuousOn)
  -- Finitely many charts, so the constants `D i * C` have a common bound.
  refine isLipschitzParametrizable_iff.2 ⟨n, Finset.univ.sup fun i ↦ D i * C, fun i ↦ g ∘ f i,
    fun i ↦ ((hD i).comp (hf i) (Set.mapsTo_image _ _)).weaken
      (Finset.le_sup (f := fun i ↦ D i * C) (Finset.mem_univ i)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 (hSf hx)
  exact Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩

end IsLipschitzParametrizable
end TauCeti

namespace TauCeti
open Set
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {s : Set X} {t : Set Y}

theorem frontier_image_subset_of_closure_subset (hf : IsOpenMap f)
    (hcl : closure (f '' s) ⊆ f '' closure s ∪ t) :
    frontier (f '' s) ⊆ f '' frontier s ∪ t := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib]
  apply Set.union_subset_union _ Set.sdiff_subset
  rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
  exact ⟨x, ⟨hx, fun hint ↦ hnot ⟨x, hint, rfl⟩⟩, rfl⟩

end TauCeti

namespace NumberField.Units
open Module InfinitePlace
variable (K : Type*) [Field K] [NumberField K]

theorem rank_add_nrComplexPlaces_add_one :
    rank K + InfinitePlace.nrComplexPlaces K + 1 = finrank ℚ K := by
  have h₁ := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h₂ := InfinitePlace.card_add_two_mul_card_eq_rank K
  -- `rank` is a truncated subtraction, so the count of places must be known to be positive.
  have h₃ : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  simp only [rank]
  omega

end NumberField.Units

open Finset Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units dirichletUnitTheorem
open scoped NumberField

namespace NumberField.mixedEmbedding.fundamentalCone

variable (K : Type*) [Field K] [NumberField K]

/-- `expMapBasis` is `C^n` for every `n`: it is an exponential in the `w₀` coordinate times a
product of real powers of the positive reals `w (fundSystem ...)` in the others. -/
theorem contDiff_expMapBasis {n : WithTop ℕ∞} : ContDiff ℝ n (⇑(expMapBasis (K := K))) := by
  classical
  simp_rw [funext expMapBasis_apply']
  fun_prop (disch := exact fun _ ↦ (InfinitePlace.pos_iff.mpr (by simp)).ne')

open scoped Classical in
/-- The face of `paramSet K` on which the unbounded `w₀` coordinate sits at its finite endpoint
`0`, parametrized by the remaining coordinates. -/
private noncomputable def faceMapZero (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  expMapBasis fun w ↦ if hw : w = w₀ then 0 else c ⟨w, hw⟩

open scoped Classical in
/-- The face of `paramSet K` on which the bounded coordinate `i` sits at the endpoint `a`,
parametrized by the remaining coordinates together with `t = exp (x w₀) ∈ (0, 1]` in the slot
that pinning `i` frees. -/
private noncomputable def faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ)
    (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  c i • expMapBasis fun w ↦ if hw : w = w₀ then 0 else
    if (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}) = i then a else c ⟨w, hw⟩

open scoped Classical in
/-- The `w₀` face map is `C¹`. -/
private theorem contDiff_faceMapZero : ContDiff ℝ 1 (faceMapZero K) := by
  refine (contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_)
  by_cases hw : w = w₀
  · simpa [hw] using contDiff_const
  · simpa [hw] using contDiff_apply ℝ ℝ _

open scoped Classical in
/-- A side face map is `C¹`. -/
private theorem contDiff_faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ) :
    ContDiff ℝ 1 (faceMapSide K i a) := by
  refine (contDiff_apply ℝ ℝ i).smul
    ((contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_))
  by_cases hw : w = w₀
  · simpa [hw] using contDiff_const
  · simp only [hw, ↓reduceDIte]
    by_cases hi : (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}) = i
    · simpa [hi] using contDiff_const
    · simpa [hi] using contDiff_apply ℝ ℝ _

/-- **The closure of the box image adds only the origin.** The origin is what the `w₀` coordinate
escapes to as it runs to `-∞`, and it is the sole reason the closure of the image is not the image
of the closure. -/
theorem closure_image_paramSet_subset :
    closure (expMapBasis '' paramSet K) ⊆ expMapBasis '' closure (paramSet K) ∪ {0} := by
  rw [← compactSet_eq_union]
  exact (isCompact_compactSet K).isClosed.closure_subset_iff.mpr
    ((Set.image_mono subset_closure).trans (expMapBasis_closure_subset_compactSet K))

/-- **The frontier of the box image lies in the image of the box boundary, plus the origin.**
This is the reduction the Lipschitz cover runs on: the boundary of a product of intervals is a
finite union of faces, so parametrizing it reduces to parametrizing each face. -/
theorem frontier_image_paramSet_subset :
    frontier (expMapBasis '' paramSet K) ⊆
      expMapBasis '' frontier (paramSet K) ∪ {0} :=
  TauCeti.frontier_image_subset_of_closure_subset
    (fun _ hs ↦ expMapBasis.isOpen_image_of_subset_source hs (by simp [expMapBasis_source]))
    (closure_image_paramSet_subset K)

variable {K}

open scoped Classical in
/-- **A point of the `w₀` face is hit by `faceMapZero`.** Its cube coordinates are the point's own
coordinates away from `w₀`, which lie in `Icc 0 1` because the point is in the closed box; the
pinned coordinate agrees because the point sits at the face's endpoint `x w₀ = 0`. -/
private theorem expMapBasis_mem_image_faceMapZero {x : realSpace K} (hx : x ∈ closure (paramSet K))
    (hx₀ : x w₀ = 0) :
    expMapBasis x ∈ faceMapZero K '' Set.Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
  rw [closure_paramSet, Set.mem_univ_pi] at hx
  have hmem : ∀ i : {w : InfinitePlace K // w ≠ w₀}, x i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ by simpa [i.property] using hx i
  refine ⟨fun i ↦ x i, ⟨fun i ↦ (hmem i).1, fun i ↦ (hmem i).2⟩, ?_⟩
  exact congrArg expMapBasis (funext fun w ↦ by by_cases hw : w = w₀ <;> simp [hw, hx₀])

open scoped Classical in
/-- **A point of the side face pinning `i` is hit by `faceMapSide`.** The substitution
`t = exp (x w₀) ∈ (0, 1]` moves the unbounded `w₀` direction into the cube coordinate freed by
pinning `i`, so the cube point is the original coordinates with `i` replaced by `t`. -/
private theorem expMapBasis_mem_image_faceMapSide {x : realSpace K} (hx : x ∈ closure (paramSet K))
    (i : {w : InfinitePlace K // w ≠ w₀}) :
    expMapBasis x ∈
      faceMapSide K i (x i) '' Set.Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
  rw [closure_paramSet, Set.mem_univ_pi] at hx
  have hx₀ : x w₀ ≤ 0 := by simpa using hx w₀
  have hmem : ∀ j : {w : InfinitePlace K // w ≠ w₀}, x j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ by simpa [j.property] using hx j
  refine ⟨Function.update (fun j : {w : InfinitePlace K // w ≠ w₀} ↦ x j) i (Real.exp (x w₀)),
    ⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using (Real.exp_pos (x w₀)).le
    · simpa [Function.update_of_ne hj] using (hmem j).1
  · rcases eq_or_ne j i with rfl | hj
    · simpa using Real.exp_le_one_iff.2 hx₀
    · simpa [Function.update_of_ne hj] using (hmem j).2
  · rw [faceMapSide, Function.update_self, expMapBasis_apply'' x]
    refine congrArg (fun z : realSpace K ↦ Real.exp (x w₀) • expMapBasis z) (funext fun w ↦ ?_)
    by_cases hw : w = w₀
    · simp [hw]
    · by_cases hwi : (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}) = i
      · simp [hw, hwi, ← Subtype.ext_iff.mp hwi]
      · simp [hw, hwi]

variable (K)

open scoped Classical in
/-- **The boundary of the box is covered by the faces.** A point of the closed box that misses the
open box has some coordinate at an endpoint: the `w₀` coordinate at `0`, or a bounded coordinate at
`0` or `1`. Those are exactly the faces parametrized by `faceMapZero` and `faceMapSide`. -/
private theorem image_frontier_paramSet_subset :
    expMapBasis '' frontier (paramSet K) ⊆
      faceMapZero K '' Set.Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 ∪
        ⋃ p : {w : InfinitePlace K // w ≠ w₀} × Bool,
          faceMapSide K p.1 (if p.2 then 1 else 0) ''
            Set.Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
  rintro _ ⟨x, ⟨hxc, hxi⟩, rfl⟩
  have hbox := (closure_paramSet K).subset hxc
  rw [Set.mem_univ_pi] at hbox
  rw [interior_paramSet] at hxi
  have hsome : ∃ w : InfinitePlace K,
      x w ∉ (if w = w₀ then Set.Iio (0 : ℝ) else Set.Ioo 0 1) := by
    by_contra hcon
    push_neg at hcon
    exact hxi (Set.mem_univ_pi.2 hcon)
  obtain ⟨w, hw⟩ := hsome
  by_cases hw₀ : w = w₀
  · subst hw₀
    have hge : (0 : ℝ) ≤ x w₀ := by simpa using hw
    exact Or.inl (expMapBasis_mem_image_faceMapZero hxc
      (le_antisymm (by simpa using hbox w₀) hge))
  · have hnot : x w ∉ Set.Ioo (0 : ℝ) 1 := by simpa [hw₀] using hw
    have hmem : x w ∈ Set.Icc (0 : ℝ) 1 := by simpa [hw₀] using hbox w
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    refine Or.inr ?_
    rcases hnot with h | h
    · exact Set.mem_iUnion.2 ⟨(⟨w, hw₀⟩, false), by
        simpa [le_antisymm h hmem.1] using expMapBasis_mem_image_faceMapSide hxc ⟨w, hw₀⟩⟩
    · exact Set.mem_iUnion.2 ⟨(⟨w, hw₀⟩, true), by
        simpa [le_antisymm hmem.2 h] using expMapBasis_mem_image_faceMapSide hxc ⟨w, hw₀⟩⟩

private theorem isLipschitzParametrizable_image_frontier_paramSet :
    TauCeti.IsLipschitzParametrizable (rank K)
      (expMapBasis '' frontier (paramSet K)) := by
  classical
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K :=
    (Fintype.card_congr (NumberField.Units.equivFinRank K)).symm.trans (Fintype.card_fin _)
  refine .mono ?_ (image_frontier_paramSet_subset K)
  refine .union
    (.image_unitCube_of_contDiffOn hcard (ContDiff.contDiffOn (contDiff_faceMapZero K))) ?_
  exact .iUnion fun p ↦ .image_unitCube_of_contDiffOn hcard
    (ContDiff.contDiffOn (contDiff_faceMapSide K p.1 _))

/-- **The frontier of the box image is Lipschitz parametrizable in codimension one.** This is the
hypothesis `TauCeti.IsLipschitzParametrizable.exists_ncard_smul_add_inter_le` needs to turn a
lattice-point count into a count with a power-saving error term; Mathlib's
`volume_frontier_normLeOne` gives only that the frontier is null, which yields a rate-free
asymptotic but no quantitative error bound.

The dimension is `rank K = #(InfinitePlace K) - 1`, one less than that of `realSpace K`. -/
theorem isLipschitzParametrizable_frontier_image_paramSet :
    TauCeti.IsLipschitzParametrizable (rank K) (frontier (expMapBasis '' paramSet K)) :=
  .mono ((isLipschitzParametrizable_image_frontier_paramSet K).union (.singleton 0)) <|
    frontier_image_paramSet_subset K

/-- **The frontier of the norm-≤-one region sits over the frontier of the box image.**
`normLeOne K` is the preimage of `expMapBasis '' paramSet K` under the continuous
`normAtAllPlaces`, and the frontier of a preimage lies in the preimage of the frontier. -/
theorem frontier_normLeOne_subset_preimage :
    frontier (normLeOne K) ⊆ normAtAllPlaces ⁻¹' frontier (expMapBasis '' paramSet K) := by
  rw [normLeOne_eq_preimage]
  exact (continuous_normAtAllPlaces K).frontier_preimage_subset _

/-- The lift of a point of `realSpace K` to the mixed space, given a choice of sign `s w` at each
real place and of angle at each complex place. The angles range over the unit cube and are
rescaled to `[-π, π]`, so that `liftMap` inverts `normAtAllPlaces` on the nose: every `x` is
`liftMap K s (normAtAllPlaces x, θ)` for the sign vector recording the signs of `x` at the real
places and the `θ` recording its arguments at the complex ones.

This is not `(polarSpaceCoord K).symm`: that inverts a local homeomorphism, so it is available
only for positive radii and angles in the open interval `(-π, π)`, and it keeps the signed value
at a real place instead of its norm. The cover below needs a map defined — and `C¹` — on the whole
closed cube, and needs the real places to carry a separate choice of sign. -/
private noncomputable def liftMap (s : {w : InfinitePlace K // IsReal w} → Bool)
    (p : realSpace K × ({w : InfinitePlace K // IsComplex w} → ℝ)) : mixedSpace K :=
  (fun w ↦ (if s w then 1 else -1) * p.1 w.val,
    fun w ↦ p.1 w.val • Complex.exp ((2 * Real.pi * p.2 w - Real.pi) • Complex.I))

open scoped Classical in
/-- Each lift is `C¹`: it is linear at the real places, and a product of a coordinate with a
complex exponential at the complex ones. -/
private theorem contDiff_liftMap (s : {w : InfinitePlace K // IsReal w} → Bool) :
    ContDiff ℝ 1 (liftMap K s) := by
  unfold liftMap
  fun_prop

omit [NumberField K] in
/-- **The lifts cover every fibre of `normAtAllPlaces`.** A point of the mixed space is recovered
from its vector of norms by choosing a sign at each real place and an argument at each complex
place, so the preimage of any `S` is covered by the `2 ^ r₁` lifts of `S` times the cube of
angles. -/
private theorem preimage_subset_iUnion_image_liftMap (S : Set (realSpace K)) :
    normAtAllPlaces ⁻¹' S ⊆ ⋃ s : {w : InfinitePlace K // IsReal w} → Bool,
      liftMap K s '' (S ×ˢ Set.Icc (0 : {w : InfinitePlace K // IsComplex w} → ℝ) 1) := by
  intro x hx
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- The sign bit at `w` records whether `x` is nonnegative there, and the cube coordinate at a
  -- complex place is the argument of `x w`, rescaled from `[-π, π]` to `[0, 1]`.
  refine Set.mem_iUnion.2 ⟨fun w ↦ decide (0 ≤ x.1 w), ⟨normAtAllPlaces x,
    fun w ↦ (Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi)⟩, ⟨hx, ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩, ?_⟩
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg (x.2 w)]) hpi.le
  · exact (div_le_one hpi).2 (by linarith [Complex.arg_le_pi (x.2 w)])
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · have hnorm : normAtAllPlaces x w.val = ‖x.1 w‖ := normAtPlace_apply_of_isReal w.property x
    by_cases h : 0 ≤ x.1 w
    · simp [liftMap, hnorm, h, Real.norm_of_nonneg h]
    · simp [liftMap, hnorm, h, Real.norm_of_nonpos (not_le.1 h).le]
  · have hnorm : normAtAllPlaces x w.val = ‖x.2 w‖ := normAtPlace_apply_of_isComplex w.property x
    have hang : 2 * Real.pi * ((Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi)) - Real.pi
        = Complex.arg (x.2 w) := by
      field_simp
      ring
    simp only [liftMap, hnorm, hang, Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I _

open scoped Classical in
/-- **The frontier of the norm-≤-one region is Lipschitz parametrizable in codimension one.**
This discharges the boundary hypothesis of `TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le` for
`normLeOne K`, whose frontier Mathlib knows only to be null (`volume_frontier_normLeOne`) — a
null frontier supports a rate-free limit but gives no quantitative or power-saving error bound.

The frontier lies over the frontier of the box image, which is parametrizable in dimension
`rank K`; each fibre of `normAtAllPlaces` adds the `r₂` angles at the complex places and a choice
of sign at each of the `r₁` real places, and `rank K + r₂ = finrank ℝ (mixedSpace K) - 1`. -/
theorem isLipschitzParametrizable_frontier_normLeOne :
    TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1) (frontier (normLeOne K)) := by
  have hcube : TauCeti.IsLipschitzParametrizable (nrComplexPlaces K)
      (Set.Icc (0 : {w : InfinitePlace K // IsComplex w} → ℝ) 1) := by
    simpa using TauCeti.IsLipschitzParametrizable.image_unitCube_of_contDiffOn
      (d := nrComplexPlaces K) (f := id) rfl contDiffOn_id
  -- `rank K + r₂` is the codimension-one dimension: the identity is
  -- `NumberField.Units.rank_add_nrComplexPlaces_add_one`, transported across
  -- `mixedEmbedding.finrank`.
  have hdim : rank K + nrComplexPlaces K = finrank ℝ (mixedSpace K) - 1 := by
    rw [mixedEmbedding.finrank, ← Units.rank_add_nrComplexPlaces_add_one K]
    omega
  rw [← hdim]
  refine .mono (.iUnion fun s ↦ .image_of_locallyLipschitz (contDiff_liftMap K s).locallyLipschitz
    ((isLipschitzParametrizable_frontier_image_paramSet K).prod hcube)) ?_
  exact (frontier_normLeOne_subset_preimage K).trans
    (preimage_subset_iUnion_image_liftMap K _)

end NumberField.mixedEmbedding.fundamentalCone

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open Bornology Metric Set

namespace AddSubgroup

section MetricSpace

variable {E : Type*} [AddGroup E] [MetricSpace E] [IsTopologicalAddGroup E] [ProperSpace E]

/-- A discrete additive subgroup of a proper metric additive group meets a bounded set in a finite
set. -/
theorem finite_inter (L : AddSubgroup E) [DiscreteTopology L] {s : Set E} (hs : IsBounded s) :
    (s ∩ (L : Set E)).Finite :=
  Metric.finite_isBounded_inter_isClosed
    (SetLike.isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology L›) hs
    AddSubgroup.isClosed_of_discrete

end MetricSpace

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- A set whose points are pairwise at distance at most `r` carries at most as many points of a
discrete additive subgroup as the closed ball of radius `r` centred at the origin does. -/
theorem ncard_inter_le_ncard_closedBall_inter (L : AddSubgroup E) [DiscreteTopology L]
    {s : Set E} {r : ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r) :
    (s ∩ (L : Set E)).ncard ≤ (closedBall (0 : E) r ∩ (L : Set E)).ncard := by
  rcases (s ∩ (L : Set E)).eq_empty_or_nonempty with h | ⟨z, hzs, hzL⟩
  · simp [h]
  refine ncard_le_ncard_of_injOn (· - z) (fun x ⟨hxs, hxL⟩ ↦ ⟨?_, L.sub_mem hxL hzL⟩)
    sub_left_injective.injOn (L.finite_inter isBounded_closedBall)
  simpa [dist_eq_norm] using hs x hxs z hzs

/-- A cover of `X` by finitely many sets of diameter at most `ρ` bounds the number of points of a
discrete subgroup in `X` by the number of sets times the number of points of the subgroup in the
closed ball of radius `ρ`. -/
theorem ncard_inter_le_card_mul_ncard_closedBall_inter {ι : Type*} [Fintype ι] (L : AddSubgroup E)
    [DiscreteTopology L] {X : Set E} (P : ι → Set E) {ρ : ℝ} (hcov : X ⊆ ⋃ p, P p)
    (hdist : ∀ p, ∀ u ∈ P p, ∀ v ∈ P p, dist u v ≤ ρ) :
    (X ∩ (L : Set E)).ncard ≤ Fintype.card ι * (closedBall (0 : E) ρ ∩ (L : Set E)).ncard := by
  calc (X ∩ (L : Set E)).ncard
      ≤ (⋃ p, P p ∩ (L : Set E)).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.finite_iUnion fun p ↦
          L.finite_inter (Metric.isBounded_iff.2 ⟨ρ, fun _ hu _ hv ↦ hdist p _ hu _ hv⟩))
        rw [← Set.iUnion_inter]
        exact Set.inter_subset_inter_left _ hcov
    _ ≤ ∑ p, (P p ∩ (L : Set E)).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _p : ι, (closedBall (0 : E) ρ ∩ (L : Set E)).ncard :=
        Finset.sum_le_sum fun p _ ↦
          AddSubgroup.ncard_inter_le_ncard_closedBall_inter L (hdist p)
    _ = _ := by simp

end AddSubgroup

namespace unitInterval
open scoped unitInterval

/-- The index of the arc containing a point `s` of the unit interval, `⌊r s⌋`, except that the
end point `1` belongs to the last arc. -/
noncomputable def arcIndex (r : ℕ) (s : I) : ℕ :=
  min ⌊(r : ℝ) * s⌋₊ (r - 1)

theorem arcIndex_lt {r : ℕ} (hr : 0 < r) (s : I) : arcIndex r s < r :=
  (min_le_right _ _).trans_lt (Nat.sub_lt hr one_pos)

theorem arcIndex_le_mul (r : ℕ) (s : I) : (arcIndex r s : ℝ) ≤ r * s :=
  (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by have := s.property.1; positivity))

theorem mul_le_arcIndex_add_one {r : ℕ} (hr : 0 < r) (s : I) :
    (r : ℝ) * s ≤ arcIndex r s + 1 := by
  rcases le_total ⌊(r : ℝ) * s⌋₊ (r - 1) with h | h
  · rw [arcIndex, min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [arcIndex, min_eq_right h]
    push_cast [Nat.cast_sub hr]
    simpa using mul_le_of_le_one_right (Nat.cast_nonneg r) s.property.2

end unitInterval
open Set

namespace LipschitzOnWith

variable {E : Type*} [PseudoMetricSpace E]

/-- A map that is Lipschitz with constant `C` on the unit cube `Icc 0 1` of `Fin d → ℝ` carries
that cube into a union of `m ^ d` pieces — one for each subcube of side `1 / m` — each of
diameter at most `C / m`.

This is the quantitative content of a chart of a Lipschitz parametrization: cutting the cube
finely enough covers the image by a prescribed number of arbitrarily small pieces, which is what
bounds the number of lattice cells such an image can meet. -/
theorem exists_cover_image_unitCube {d : ℕ} {C : NNReal} {f : (Fin d → ℝ) → E}
    (hf : LipschitzOnWith C f (Icc 0 1)) {m : ℕ} (hm : 0 < m) :
    ∃ T : (Fin d → Fin m) → Set E,
      (f '' Icc (0 : Fin d → ℝ) 1 ⊆ ⋃ k, T k) ∧
        ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, dist x y ≤ C / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- `Q k` is the subcube of side `1 / m` with lower corner `k / m`.
  set Q : (Fin d → Fin m) → Set (Fin d → ℝ) :=
    fun k ↦ {x | ∀ i, x i ∈ Icc (((k i : ℕ) : ℝ) / m) ((((k i : ℕ) : ℝ) + 1) / m)}
  have hQsub : ∀ k, Q k ⊆ Icc (0 : Fin d → ℝ) 1 := by
    intro k x hx
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun i ↦ le_trans (by positivity) (hx i).1, fun i ↦ (hx i).2.trans ?_⟩
    rw [div_le_one hmR]
    exact_mod_cast (Nat.succ_le_of_lt (k i).isLt : (k i : ℕ) + 1 ≤ m)
  have hQcov : Icc (0 : Fin d → ℝ) 1 ⊆ ⋃ k, Q k := by
    intro x hx
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply] at hx
    -- The subcube containing `x` is indexed by the arcs of the subdivision of the unit interval
    -- into `m` arcs containing the coordinates of `x`, the coordinate `1` being in the last arc.
    let s : Fin d → unitInterval := fun i ↦ ⟨x i, hx.1 i, hx.2 i⟩
    refine mem_iUnion.2 ⟨fun i ↦ ⟨unitInterval.arcIndex m (s i), unitInterval.arcIndex_lt hm _⟩,
      fun i ↦ ⟨(div_le_iff₀ hmR).2 ?_, (le_div_iff₀ hmR).2 ?_⟩⟩
    · rw [mul_comm]
      exact unitInterval.arcIndex_le_mul m (s i)
    · rw [mul_comm]
      exact unitInterval.mul_le_arcIndex_add_one hm (s i)
  have hQdist : ∀ k, ∀ x ∈ Q k, ∀ y ∈ Q k, dist x y ≤ 1 / m := by
    intro k x hx y hy
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    refine (Real.dist_le_of_mem_Icc (hx i) (hy i)).trans_eq ?_
    ring
  refine ⟨fun k ↦ f '' Q k, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hQcov hx)
    exact mem_iUnion.2 ⟨k, x, hk, rfl⟩
  · rintro k _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (f x) (f y) ≤ (C : ℝ) * dist x y :=
          hf.dist_le_mul x (hQsub k hx) y (hQsub k hy)
      _ ≤ (C : ℝ) * (1 / m) := by gcongr; exact hQdist k x hx y hy
      _ = (C : ℝ) / m := by ring

end LipschitzOnWith

open Asymptotics Bornology Filter Metric Set
open scoped Pointwise Topology

namespace TauCeti.IsLipschitzParametrizable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A bounded thickening of a dilated Lipschitz-parametrizable set meets a discrete subgroup in a
finite set. -/
theorem finite_smul_add_inter {d : ℕ} {S : Set E}
    (hS : IsLipschitzParametrizable d S) (L : AddSubgroup E) [DiscreteTopology L]
    {B : Set E} (hB : IsBounded B) (c : ℝ) :
    ((c • S + B) ∩ (L : Set E)).Finite := by
  obtain ⟨n, C, f, hf, hcov⟩ := isLipschitzParametrizable_iff.1 hS
  apply L.finite_inter
  apply isBounded_add
  · exact ((Bornology.isBounded_iUnion.2 fun i ↦
      ((isCompact_Icc.image_of_continuousOn (hf i).continuousOn).isBounded)).subset hcov).smul₀ c
  · exact hB

omit [ProperSpace E] in
/-- Dilating a set `T` of diameter at most `C / m` by `c` with `c * C / m ≤ 1` and adding a set of
points within `r` of the origin gives a set of diameter at most `1 + 2 * r`. -/
private theorem dist_smul_add_le {T B : Set E} {c C r : ℝ} {m : ℕ} (hc : 0 ≤ c)
    (hcm : c * C / m ≤ 1) (hT : ∀ w ∈ T, ∀ w' ∈ T, dist w w' ≤ C / m)
    (hrB : ∀ x ∈ B, dist x 0 ≤ r) :
    ∀ u ∈ c • T + B, ∀ v ∈ c • T + B, dist u v ≤ 1 + 2 * r := by
  intro u hu v hv
  rw [Set.mem_add] at hu hv
  obtain ⟨a, ⟨w, hw, rfl⟩, b, hb, rfl⟩ := hu
  obtain ⟨a', ⟨w', hw', rfl⟩, b', hb', rfl⟩ := hv
  have hchart : dist (c • w) (c • w') ≤ 1 := by
    rw [dist_smul₀, Real.norm_of_nonneg hc]
    calc c * dist w w' ≤ c * (C / m) := by gcongr; exact hT w hw w' hw'
      _ = c * C / m := by ring
      _ ≤ 1 := hcm
  calc dist (c • w + b) (c • w' + b')
      ≤ dist (c • w) (c • w') + dist b b' := dist_add_add_le _ _ _ _
    _ ≤ 1 + (dist b 0 + dist 0 b') := by gcongr; exact dist_triangle _ _ _
    _ ≤ 1 + (r + r) := by
        gcongr
        exacts [hrB b hb, dist_comm (0 : E) b' ▸ hrB b' hb']
    _ = 1 + 2 * r := by ring

/-- There is a number `m` of pieces, positive, with `c * C / m ≤ 1` and `m ≤ c * (C + 2)` when
`1 ≤ c`. -/
private theorem exists_nat_pieces {c C : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ c * C / m ≤ 1 ∧ (m : ℝ) ≤ c * (C + 2) := by
  have h₀ := Nat.le_ceil (c * C)
  have h₁ : ((⌈c * C⌉₊ : ℕ) : ℝ) < c * C + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨⌈c * C⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · refine (div_le_one (by positivity)).2 ?_
    push_cast
    linarith
  · push_cast
    nlinarith

/-- **The boundary count.**  If `S` is Lipschitz parametrizable in dimension `d` and `B` is
bounded, then for `c ≥ 1` the thickened dilate `c • S + B` contains at most `A * c ^ d` points of
a discrete subgroup `L`, with the constant `A` independent of `c`.

With `B = -F` for a bounded fundamental domain `F` of `L`, the left-hand side counts the cells of
`L` that meet `c • S`; taking `S` to be the frontier of a body and `d` its codimension-one
parametrization dimension is what produces a power-saving error in a lattice-point count. -/
theorem exists_ncard_smul_add_inter_le {d : ℕ} {S : Set E}
    (hS : IsLipschitzParametrizable d S) (L : AddSubgroup E) [DiscreteTopology L]
    {B : Set E} (hB : IsBounded B) :
    ∃ A ≥ (0 : ℝ), ∀ c : ℝ, 1 ≤ c →
      (((c • S + B) ∩ (L : Set E)).ncard : ℝ) ≤ A * c ^ d := by
  obtain ⟨n, C, f, hf, hcov⟩ := isLipschitzParametrizable_iff.1 hS
  obtain ⟨r, hr⟩ := hB.subset_closedBall 0
  have hrB : ∀ x ∈ B, dist x 0 ≤ r := fun x hx ↦ mem_closedBall.1 (hr hx)
  set N : ℕ := (closedBall (0 : E) (1 + 2 * r) ∩ (L : Set E)).ncard
  refine ⟨n * ((C : ℝ) + 2) ^ d * N, by positivity, fun c hc ↦ ?_⟩
  -- Cut each edge of the unit cube into `m` pieces, so that each of the `m ^ d` subcubes has
  -- image of diameter at most `c * C / m ≤ 1` after dilating by `c`.
  obtain ⟨m, hm0, hcm, hmc⟩ := exists_nat_pieces hc C.property
  choose T hTcov hTdist using fun i ↦ (hf i).exists_cover_image_unitCube hm0
  -- The thickened dilates of the pieces cover `c • S + B`.
  have hPcov : c • S + B ⊆ ⋃ p : Fin n × (Fin d → Fin m), c • T p.1 p.2 + B := by
    rintro u hu
    rw [Set.mem_add] at hu
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hs)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hTcov i hi)
    exact mem_iUnion.2 ⟨(i, k), Set.mem_add.2
      ⟨c • s, Set.smul_mem_smul_set hk, b, hb, rfl⟩⟩
  have hcount := L.ncard_inter_le_card_mul_ncard_closedBall_inter _ hPcov fun p ↦
    dist_smul_add_le (one_pos.trans_le hc).le hcm (hTdist p.1 p.2) hrB
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ] at hcount
  calc (((c • S + B) ∩ (L : Set E)).ncard : ℝ)
      ≤ ((n * m ^ d * N : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (n : ℝ) * (m : ℝ) ^ d * N := by push_cast; ring
    _ ≤ (n : ℝ) * (c * ((C : ℝ) + 2)) ^ d * N := by gcongr; exact hmc
    _ = (n * ((C : ℝ) + 2) ^ d * N) * c ^ d := by rw [mul_pow]; ring

/-- The boundary count as an asymptotic statement: if `S` is Lipschitz parametrizable in
dimension `d` and `B` is bounded, the number of points of a discrete subgroup `L` in the
thickened dilate `c • S + B` is `O(c ^ d)` as `c → ∞`. -/
theorem isBigO_ncard_smul_add_inter {d : ℕ} {S : Set E}
    (hS : IsLipschitzParametrizable d S) (L : AddSubgroup E) [DiscreteTopology L]
    {B : Set E} (hB : IsBounded B) :
    (fun c : ℝ ↦ (((c • S + B) ∩ (L : Set E)).ncard : ℝ)) =O[atTop] fun c : ℝ ↦ c ^ d := by
  obtain ⟨A, -, hA⟩ := hS.exists_ncard_smul_add_inter_le L hB
  refine isBigO_iff.2 ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) d)]
  exact hA c hc

end TauCeti.IsLipschitzParametrizable

open MeasureTheory Set
open scoped ENNReal Pointwise
namespace TauCeti

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- The union of finitely many pairwise disjoint translates of a measurable set has measure equal
to the number of translates times the measure of the set. -/
theorem _root_.MeasureTheory.Measure.measure_biUnion_sub_mem
    (mu : Measure E) [mu.IsAddRightInvariant]
    {G F : Set E} (hFm : MeasurableSet F)
    (hdisj : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F})
    {T : Finset E} (hT : ↑T ⊆ G) :
    mu (⋃ w ∈ T, {y : E | y - w ∈ F}) = T.card * mu F := by
  rw [measure_biUnion_finset (fun w₁ h₁ w₂ h₂ h ↦ hdisj w₁ (hT h₁) w₂ (hT h₂) h)
    fun w _ ↦ by
      have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
      rw [h]
      exact measurableSet_preimage (measurable_id.add_const (-w)) hFm]
  have htranslate (w : E) : mu {y : E | y - w ∈ F} = mu F := by
    have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
    rw [h, measure_preimage_add_right]
  simp_rw [htranslate]
  simp

end TauCeti
namespace TauCeti
open MeasureTheory Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The fundamental domain of a basis is convex: it is cut out by the conditions
`b.repr x i ∈ [0, 1)`, one convex condition per coordinate. -/
theorem _root_.ZSpan.convex_fundamentalDomain (β : Basis ι ℝ E) :
    Convex ℝ (ZSpan.fundamentalDomain β) := by
  intro x hx y hy a t ha ht hat
  rw [ZSpan.mem_fundamentalDomain] at hx hy ⊢
  intro i
  simpa using convex_Ico (0 : ℝ) 1 (hx i) (hy i) ha ht hat

/-- Two vectors in the integer span that translate the same point into the fundamental domain
in subtraction form are equal. -/
theorem _root_.ZSpan.eq_of_sub_mem_fundamentalDomain (β : Basis ι ℝ E)
    {x w₁ w₂ : E} (hw₁ : w₁ ∈ Submodule.span ℤ (Set.range β))
    (hw₂ : w₂ ∈ Submodule.span ℤ (Set.range β))
    (h₁ : x - w₁ ∈ ZSpan.fundamentalDomain β)
    (h₂ : x - w₂ ∈ ZSpan.fundamentalDomain β) : w₁ = w₂ := by
  refine β.repr.injective (Finsupp.ext fun i ↦ ?_)
  obtain ⟨a, ha⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₁ i
  obtain ⟨b, hb⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₂ i
  have h₁i := (ZSpan.mem_fundamentalDomain β).1 h₁ i
  have h₂i := (ZSpan.mem_fundamentalDomain β).1 h₂ i
  simp only [map_sub, Finsupp.sub_apply, ← ha, ← hb, eq_intCast, Set.mem_Ico] at h₁i h₂i ⊢
  have h₃ : (a : ℝ) < b + 1 := by linarith [h₁i.1, h₁i.2, h₂i.1, h₂i.2]
  have h₄ : (b : ℝ) < a + 1 := by linarith [h₁i.1, h₁i.2, h₂i.1, h₂i.2]
  have h₅ : a < b + 1 := by exact_mod_cast h₃
  have h₆ : b < a + 1 := by exact_mod_cast h₄
  rw [show a = b by omega]

end TauCeti

namespace TauCeti
open Set

variable {X : Type*} [TopologicalSpace X] {S V : Set X}

/-- **A preconnected set missing the frontier lies in the interior or in the exterior.** If `S` is
preconnected and disjoint from `frontier V`, then `S ⊆ interior V` or `S ⊆ (closure V)ᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl_closure (hS : IsPreconnected S)
    (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ (closure V)ᶜ := by
  have hsub : S ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hxf => h.le_bot ⟨hx, hxf⟩
  rw [interior_compl] at hsub
  exact hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hsub

/-- A preconnected set missing the frontier of a closed set `V` lies in `interior V` or in `Vᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl_of_isClosed (hS : IsPreconnected S)
    (hV : IsClosed V) (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ Vᶜ := by
  simpa only [hV.closure_eq] using hS.subset_interior_or_subset_compl_closure h

/-- **A preconnected set that meets both a set and its complement meets its frontier.** If `S` is
preconnected and contains a point of `V` and a point outside `V`, then `S` meets `frontier V`.

Nothing is assumed about `V`; a preconnected set missing the frontier is confined to the interior
or to the exterior of `V` and therefore cannot straddle `V`. -/
theorem _root_.IsPreconnected.inter_frontier_nonempty (hS : IsPreconnected S)
    (h₁ : (S ∩ V).Nonempty) (h₂ : (S \ V).Nonempty) : (S ∩ frontier V).Nonempty := by
  by_contra hcon
  rcases hS.subset_interior_or_subset_compl_closure
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hcon)) with h | h
  · obtain ⟨x, hxS, hxV⟩ := h₂
    exact hxV (interior_subset (h hxS))
  · obtain ⟨x, hxS, hxV⟩ := h₁
    exact h hxS (subset_closure hxV)

end TauCeti

open Asymptotics Bornology Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace TauCeti

section Counting

/-- The lattice points `w` of `L` whose cell `{y | y - w ∈ F}` meets `X`: the set `B` of the module
docstring. -/
private def cellsMeeting {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ ({y : E | y - w ∈ F} ∩ X).Nonempty}

/-- The lattice points `w` of `L` whose cell `{y | y - w ∈ F}` lies inside `X`: the set `A` of the
module docstring. -/
private def cellsInside {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ {y : E | y - w ∈ F} ⊆ X}

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L]
  {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] {F X : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lattice points whose cell meets a bounded set `X` are finitely many. -/
private theorem finite_cellsMeeting (hFb : IsBounded F) (hXb : IsBounded X) :
    (cellsMeeting L F X).Finite := by
  have hBsub : cellsMeeting L F X ⊆ (X + -F) ∩ (L : Set E) := by
    rintro w ⟨hwL, y, hyF, hyX⟩
    exact ⟨⟨y, hyX, -(y - w), by simpa using hyF, by simp⟩, hwL⟩
  exact (L.toAddSubgroup.finite_inter (isBounded_add hXb hFb.neg)).subset hBsub

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell meeting `X` and its complement meets `frontier X`, so it is counted by the thickened
frontier. -/
private theorem cellsMeeting_sdiff_subset (hFpc : IsPreconnected F) :
    cellsMeeting L F X \ cellsInside L F X ⊆ (frontier X + -F) ∩ (L : Set E) := by
  rintro w ⟨⟨hwL, hmeet⟩, hnA⟩
  obtain ⟨z, hzc, hzX⟩ := Set.not_subset.mp fun h ↦ hnA ⟨hwL, h⟩
  obtain ⟨y, hyc, hyfr⟩ :=
    ((Homeomorph.subRight w).isPreconnected_preimage.mpr hFpc).inter_frontier_nonempty
      hmeet ⟨z, hzc, hzX⟩
  exact ⟨⟨y, hyfr, -(y - w), by simpa using hyc, by simp⟩, hwL⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A point lies in its own cell when the cell contains `0`. -/
private theorem mem_cell_self (hF₀ : (0 : E) ∈ F) (w : E) : w ∈ {y : E | y - w ∈ F} := by
  simpa using hF₀

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell inside `X` meets `X`. -/
private theorem cellsInside_subset_cellsMeeting (hF₀ : (0 : E) ∈ F) :
    cellsInside L F X ⊆ cellsMeeting L F X :=
  fun w hw ↦ ⟨hw.1, ⟨w, mem_cell_self hF₀ w, hw.2 (mem_cell_self hF₀ w)⟩⟩

/-- The cells inside `X` have total volume at most that of `X`, which is at most the total volume
of the cells meeting `X`. -/
private theorem ncard_cells_mul_measureReal_bounds
    (hF₀ : (0 : E) ∈ F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F) (hXb : IsBounded X) :
    ((cellsInside L F X).ncard : ℝ) * μ.real F ≤ μ.real X ∧
      μ.real X ≤ ((cellsMeeting L F X).ncard : ℝ) * μ.real F := by
  classical
  have hdisj : ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F} := fun w₁ h₁ w₂ h₂ hne ↦
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (hFu y w₁ h₁ w₂ h₂ hy₁ hy₂)
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAfin : (cellsInside L F X).Finite := hBfin.subset (cellsInside_subset_cellsMeeting hF₀)
  have hAmeas :
      μ (⋃ w ∈ hAfin.toFinset, {y : E | y - w ∈ F}) = (cellsInside L F X).ncard * μ F := by
    rw [Measure.measure_biUnion_sub_mem μ hFm hdisj
        (fun w hw ↦ (hAfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hAfin]
  have hBmeas :
      μ (⋃ w ∈ hBfin.toFinset, {y : E | y - w ∈ F}) = (cellsMeeting L F X).ncard * μ F := by
    rw [Measure.measure_biUnion_sub_mem μ hFm hdisj
        (fun w hw ↦ (hBfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hBfin]
  have hlow : ((cellsInside L F X).ncard : ℝ≥0∞) * μ F ≤ μ X := by
    rw [← hAmeas]
    exact measure_mono (Set.iUnion₂_subset fun w hw ↦ (hAfin.mem_toFinset.mp hw).2)
  have hup : μ X ≤ ((cellsMeeting L F X).ncard : ℝ≥0∞) * μ F := by
    rw [← hBmeas]
    refine measure_mono fun x hx ↦ ?_
    obtain ⟨w, hwL, hwF⟩ := hFe x
    exact Set.mem_iUnion₂.mpr ⟨w, hBfin.mem_toFinset.mpr ⟨hwL, ⟨x, hwF, hx⟩⟩, hwF⟩
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono hXb.measure_lt_top.ne hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  · have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFb.measure_lt_top.ne) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h

/-- **Counting lattice points by cells.**  Let `F` be a bounded measurable preconnected set
containing `0` whose lattice translates `w + F`, for `w` in a discrete `L`, tile `E`.  Then for
every bounded set `X` the number of lattice points of `X`, weighted by the volume of `F`, differs
from the volume of `X` by at most the volume of `F` times the number of lattice points in the
thickened frontier `frontier X + -F`.

The hypotheses on `F` say exactly that it is a fundamental domain of the shape a counting argument
uses: `hFu` and `hFe` are uniqueness and existence of the cell containing a point, `hF₀` puts a
lattice point in its own cell, and preconnectedness is what makes a cell straddling `X` meet its
frontier.  No regularity is asked of `X`, and none of `frontier X`: the boundary term is
identified here and estimated by the caller. -/
theorem abs_ncard_inter_mul_sub_measureReal_le
    (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F)
    (hXb : IsBounded X) :
    |((X ∩ (L : Set E)).ncard : ℝ) * μ.real F - μ.real X| ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) * μ.real F := by
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAB : cellsInside L F X ⊆ cellsMeeting L F X := cellsInside_subset_cellsMeeting hF₀
  have hbadfin : ((frontier X + -F) ∩ (L : Set E)).Finite :=
    L.toAddSubgroup.finite_inter
      (isBounded_add (hXb.closure.subset frontier_subset_closure) hFb.neg)
  obtain ⟨h1, h2⟩ := ncard_cells_mul_measureReal_bounds (μ := μ) hF₀ hFb hFm hFu hFe hXb
  have hAX : cellsInside L F X ⊆ X ∩ (L : Set E) := fun w hw ↦
    ⟨hw.2 (mem_cell_self hF₀ w), hw.1⟩
  have hXB : X ∩ (L : Set E) ⊆ cellsMeeting L F X := fun w hw ↦
    ⟨hw.2, ⟨w, mem_cell_self hF₀ w, hw.1⟩⟩
  have hκ : (0 : ℝ) ≤ μ.real F := ENNReal.toReal_nonneg
  have h3 : ((cellsInside L F X).ncard : ℝ) ≤ ((X ∩ (L : Set E)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hAX (L.toAddSubgroup.finite_inter hXb))
  have h4 : ((X ∩ (L : Set E)).ncard : ℝ) ≤ ((cellsMeeting L F X).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hXB hBfin)
  have h5 : ((cellsMeeting L F X).ncard : ℝ) - (cellsInside L F X).ncard ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) := by
    have hle := Set.ncard_le_ncard (cellsMeeting_sdiff_subset hFpc) hbadfin
    rw [Set.ncard_sdiff hAB (hBfin.subset hAB)] at hle
    have hAle := Set.ncard_le_ncard hAB hBfin
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hAle] at hle
    linarith
  have e1 := mul_le_mul_of_nonneg_right h4 hκ
  have e2 := mul_le_mul_of_nonneg_right h3 hκ
  have e3 := mul_le_mul_of_nonneg_right h5 hκ
  rw [sub_mul] at e3
  rw [abs_le]
  constructor <;> linarith

end Counting

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem exists_abs_ncard_smul_inter_sub_le {D : Set E} (hDb : IsBounded D)
    (hDfr : IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D)) :
    ∃ A ≥ (0 : ℝ), ∀ (c : ℝ), 1 ≤ c →
      |(((c • D) ∩ (L : Set E)).ncard : ℝ) -
          μ.real D / ZLattice.covolume L μ * c ^ finrank ℝ E| ≤ A * c ^ (finrank ℝ E - 1) := by

  classical
  -- A fundamental domain for `L`, with the properties the estimate below consumes. Tiling is
  -- taken in subtraction form, which is the idiom the count uses.
  let b := Module.Free.chooseBasis ℤ L
  set β := b.ofZLatticeBasis ℝ L with hβ
  set F := ZSpan.fundamentalDomain β with hF
  have hmem : ∀ w : E, w ∈ (L : Set E) ↔ w ∈ Submodule.span ℤ (Set.range β) := fun w ↦ by
    rw [hβ, b.ofZLatticeBasis_span ℝ]
    exact Iff.rfl
  have hF₀ : (0 : E) ∈ F := by simp [hF, ZSpan.mem_fundamentalDomain]
  have hFpc : IsPreconnected F := (ZSpan.convex_fundamentalDomain β).isPreconnected
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded β
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet β
  have hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F →
      w₁ = w₂ := fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
    ZSpan.eq_of_sub_mem_fundamentalDomain β ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂
  have hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F := fun x ↦
    ⟨(ZSpan.floor β x : E), (hmem _).mpr (ZSpan.floor β x).property,
      ZSpan.fract_mem_fundamentalDomain β x⟩
  have hcov : ZLattice.covolume L μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)

  obtain ⟨A, hA0, hA⟩ := hDfr.exists_ncard_smul_add_inter_le L.toAddSubgroup hFb.neg
  refine ⟨A, hA0, fun c hc ↦ ?_⟩
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hκ : 0 < μ.real F := hcov ▸ ZLattice.covolume_pos L μ
  have hfront : frontier (c • D) = c • frontier D :=
    ((Homeomorph.smulOfNeZero c hc0.ne').image_frontier D).symm
  have hvol : μ.real (c • D) = c ^ finrank ℝ E * μ.real D := by
    rw [Measure.real, Measure.addHaar_smul_of_nonneg _ hc0.le, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (pow_nonneg hc0.le _)]
    rfl
  have h := abs_ncard_inter_mul_sub_measureReal_le (μ := μ) hF₀ hFpc hFb hFm hFu hFe (hDb.smul₀ c)
  rw [hfront, hvol] at h
  rw [hcov]
  have hEq : |(((c • D) ∩ (L : Set E)).ncard : ℝ) - μ.real D / μ.real F * c ^ finrank ℝ E| * μ.real F =
      |(((c • D) ∩ (L : Set E)).ncard : ℝ) * μ.real F - c ^ finrank ℝ E * μ.real D| := by
    rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ]
    congr 1
    field_simp
    <;> ring
  apply (mul_le_mul_iff_left₀ hκ).1
  rw [hEq]
  exact h.trans (mul_le_mul_of_nonneg_right (hA c hc) hκ.le)
end Lattice
end TauCeti
namespace OMA.Mo275808.IdealCount

open NumberField NumberField.Units Ideal MeasureTheory Module Filter
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped NumberField nonZeroDivisors Topology Real Pointwise

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def countClass (C : ClassGroup (𝓞 K)) (s : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = C}

-- Adapted from the fixed-class equivalence in Mathlib's NumberField.Ideal.Asymptotics.
private theorem countClass_eq {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    countClass K C s =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  unfold countClass
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

private theorem countClass_mul_eq_lattice {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    countClass K C s * torsionOrder K =
      ({x : mixedSpace K | x ∈ fundamentalCone K ∧
        mixedEmbedding.norm x ≤ s * absNorm (J : Ideal (𝓞 K))} ∩
          (idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard := by
  rw [countClass_eq K hJ, card_isPrincipal_dvd_norm_le, Set.ncard_def]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ x ∈ idealSet K J)
    (fun x ↦ mixedEmbedding.norm x ≤ s * absNorm (J : Ideal (𝓞 K)))).trans
      (Equiv.subtypeEquivProp ?_))
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, idealSet]
  tauto

private theorem dilate_normLeOne {c : ℝ} (hc : 0 < c) :
    c • normLeOne K =
      {x : mixedSpace K | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ c ^ finrank ℚ K} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyF, hyn⟩ := mem_normLeOne.mp hy
    refine ⟨smul_mem_of_mem hyF hc.ne', ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos hc]
    simpa using mul_le_mul_of_nonneg_left hyn (pow_nonneg hc.le _)
  · rintro ⟨hxF, hxn⟩
    refine ⟨c⁻¹ • x, mem_normLeOne.mpr ⟨smul_mem_of_mem hxF (inv_ne_zero hc.ne'), ?_⟩,
      smul_inv_smul₀ hc.ne' x⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hc), inv_pow]
    have hp : 0 < c ^ finrank ℚ K := pow_pos hc _
    simpa [inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_left hxn (inv_nonneg.mpr hp.le)

private theorem countClass_powerSaving (C : ClassGroup (𝓞 K)) :
    ∃ (ρ A : ℝ), 0 ≤ A ∧ ∀ s : ℝ, 1 ≤ s →
      |(countClass K C s : ℝ) - ρ * s| ≤ A * s ^ (((finrank ℚ K - 1 : ℕ) : ℝ) / finrank ℚ K) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := idealLattice K (FractionalIdeal.mk0 K J)
  let d := finrank ℚ K
  let r : ℝ := ((d - 1 : ℕ) : ℝ) / d
  let a : ℝ := absNorm (J : Ideal (𝓞 K))
  let t : ℝ := torsionOrder K
  let B : ℝ := volume.real (normLeOne K) / ZLattice.covolume L volume
  have hd : d ≠ 0 := (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have ha : 1 ≤ a := by
    dsimp [a]
    exact_mod_cast Nat.succ_le_of_lt (absNorm_pos_of_nonZeroDivisors J)
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast torsionOrder_pos K
  obtain ⟨A, hA, hbound⟩ :=
    TauCeti.exists_abs_ncard_smul_inter_sub_le (L := L) (μ := volume) (isBounded_normLeOne K)
      (isLipschitzParametrizable_frontier_normLeOne K)
  refine ⟨B * a / t, A * a ^ r / t, by positivity, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hsa : 1 ≤ s * a := by nlinarith
  let c : ℝ := (s * a) ^ ((d : ℝ)⁻¹)
  have hc : 1 ≤ c := Real.one_le_rpow hsa (by positivity)
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcd : c ^ d = s * a := Real.rpow_inv_natCast_pow (by positivity) hd
  have hcd' : c ^ (d - 1) = s ^ r * a ^ r := by
    rw [← Real.mul_rpow hs0 ha0, ← Real.rpow_natCast]
    dsimp [c, r]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hcount := hbound c hc
  rw [mixedEmbedding.finrank, show finrank ℚ K = d from rfl, hcd, hcd',
    dilate_normLeOne K hc0, hcd] at hcount
  change |((({x : mixedSpace K | x ∈ fundamentalCone K ∧
    mixedEmbedding.norm x ≤ s * absNorm (J : Ideal (𝓞 K))} ∩
      (L : Set (mixedSpace K))).ncard : ℕ) : ℝ) - B * (s * a)| ≤
        A * (s ^ r * a ^ r) at hcount
  rw [← countClass_mul_eq_lattice K hJ, Nat.cast_mul] at hcount
  change |(countClass K C s : ℝ) * t - B * (s * a)| ≤ A * (s ^ r * a ^ r) at hcount
  change |(countClass K C s : ℝ) - B * a / t * s| ≤ A * a ^ r / t * s ^ r
  apply (mul_le_mul_iff_left₀ ht).1
  calc
    _ = |(countClass K C s : ℝ) * t - B * (s * a)| := by
      rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
      congr 1
      field_simp
      <;> ring
    _ ≤ A * (s ^ r * a ^ r) := hcount
    _ = _ := by field_simp <;> ring

noncomputable def count (s : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s}

private theorem count_eq_sum (s : ℝ) (hs : 0 ≤ s) :
    count K s = ∑ C : ClassGroup (𝓞 K), countClass K C s := by
  classical
  have : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s} := by
    simp_rw [← Nat.le_floor_iff hs]
    exact @Fintype.ofFinite _ (Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊)
  let e := fun C : ClassGroup (𝓞 K) ↦ Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦ absNorm I.1 ≤ s) (fun I ↦ ClassGroup.mk0 I = C)
  simp_rw [count, countClass, ← Nat.card_congr (e _), Nat.card_eq_fintype_card, Fintype.subtype_card]
  rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := fun I ↦ ClassGroup.mk0 I.1)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

theorem count_powerSaving :
    ∃ (ρ A : ℝ), 0 ≤ A ∧ ∀ s : ℝ, 1 ≤ s →
      |(count K s : ℝ) - ρ * s| ≤ A * s ^ (((finrank ℚ K - 1 : ℕ) : ℝ) / finrank ℚ K) := by
  classical
  choose ρ A hA hbound using countClass_powerSaving K
  refine ⟨∑ C, ρ C, ∑ C, A C, Finset.sum_nonneg fun C _ ↦ hA C, fun s hs ↦ ?_⟩
  rw [count_eq_sum K s (zero_le_one.trans hs), Nat.cast_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ ↦ hbound C s hs)

theorem count_sub_residue_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 1 ≤ s →
      |(count K s : ℝ) - dedekindZeta_residue K * s| ≤
        A * s ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨ρ, A, hA, hbound⟩ := count_powerSaving K
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hd' : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr hd
  have hr : ((finrank ℚ K - 1 : ℕ) : ℝ) / finrank ℚ K =
      1 - (finrank ℚ K : ℝ)⁻¹ := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_div, div_self hd'.ne', one_div]
  simp only [hr] at hbound
  have hsmall : Tendsto (fun s : ℝ ↦ A * s ^ (-(finrank ℚ K : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (inv_pos.mpr hd')).const_mul A
  have herr : Tendsto (fun s : ℝ ↦ (count K s : ℝ) / s - ρ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun s hs ↦ ?_) hsmall
    have hs' : 0 < s := zero_lt_one.trans_le hs
    rw [Real.norm_eq_abs, show (count K s : ℝ) / s - ρ =
        ((count K s : ℝ) - ρ * s) / s by field_simp, abs_div, abs_of_pos hs']
    calc
      _ ≤ A * s ^ (1 - (finrank ℚ K : ℝ)⁻¹) / s :=
        div_le_div_of_nonneg_right (hbound s hs) hs'.le
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hs'.ne']
        congr 2
        ring
  have hlim : Tendsto (fun s : ℝ ↦ (count K s : ℝ) / s) atTop (𝓝 ρ) :=
    (by simpa only [zero_add, sub_add_cancel] using herr.add_const ρ)
  have hρ : ρ = dedekindZeta_residue K :=
    tendsto_nhds_unique hlim (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K)
  exact ⟨A, hA, hρ ▸ hbound⟩

end OMA.Mo275808.IdealCount

namespace OMA.Mo275808.IdealCount

open NumberField Ideal Finset
open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def normCoeff (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem sum_normCoeff (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, normCoeff K k = count K n := by
  classical
  unfold count normCoeff
  simp only [Nat.cast_le]
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

end OMA.Mo275808.IdealCount

namespace OMA.Mo275808.IdealCount

open scoped Topology nonZeroDivisors
open Filter Asymptotics Complex

variable (F : Type*) [Field F] [NumberField F]

theorem count_linear_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ 1, (count F x : ℝ) ≤ B * x := by
  obtain ⟨A, hA, h⟩ := count_sub_residue_bound F
  refine ⟨dedekindZeta_residue F + A, by positivity [dedekindZeta_residue_pos F], fun x hx => ?_⟩
  have hpow : x ^ (1 - (Module.finrank ℚ F : ℝ)⁻¹) ≤ x :=
    Real.rpow_le_self_of_one_le hx (sub_le_self _ (by positivity))
  nlinarith [(abs_le.mp (h x hx)).2, mul_le_mul_of_nonneg_left hpow hA]

theorem dedekindZeta_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (normCoeff F n : ℂ)) s := by
  obtain ⟨B, hB, hbound⟩ := count_linear_bound F
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (normCoeff F n : ℝ))
    (r := 1) _ (fun _ => by positivity) zero_le_one hs
  apply IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Real.rpow_one, ← Nat.cast_sum, sum_normCoeff, Real.norm_eq_abs, Nat.abs_cast]
  exact hbound n (by exact_mod_cast hn)

private theorem ideal_fiber_sums (s : ℂ) (n : ℕ) :
    (∑' j : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}, LSeries.term (fun _ => 1) s n) =
      LSeries.term (fun n => (normCoeff F n : ℂ)) s n := by
  haveI : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
  letI := Fintype.ofFinite {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  by_cases hn : n = 0
  · simp [hn]
  · simp [tsum_fintype, LSeries.term_of_ne_zero hn, normCoeff, Nat.card_eq_fintype_card, div_eq_mul_inv]

private theorem ideal_fiber_norm_sums (s : ℂ) (n : ℕ) :
    (∑' j : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}, ‖LSeries.term (fun _ => 1) s n‖) =
      ‖LSeries.term (fun n => (normCoeff F n : ℂ)) s n‖ := by
  haveI : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
  letI := Fintype.ofFinite {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  by_cases hn : n = 0
  · simp [hn]
  · simp [tsum_fintype, LSeries.term_of_ne_zero hn, normCoeff, Nat.card_eq_fintype_card, div_eq_mul_inv]

theorem ideal_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) => LSeries.term (fun _ => 1) s (Ideal.absNorm I))
      (dedekindZeta F s) := by
  let α := Ideal (𝓞 F)
  let β := fun n : ℕ => {I : α // Ideal.absNorm I = n}
  let f : (Σ n, β n) → ℂ := fun p => LSeries.term (fun _ => 1) s p.1
  have hσ : Summable (fun p => ‖f p‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨fun n => ?_, ?_⟩
    · haveI : Finite (β n) := Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · exact ((dedekindZeta_summable F hs).norm).congr fun n => (ideal_fiber_norm_sums F s n).symm
  have hinner (n : ℕ) : HasSum (fun a : β n => f ⟨n, a⟩)
      (LSeries.term (fun n => (normCoeff F n : ℂ)) s n) := by
    haveI : Finite (β n) := Ideal.finite_setOfPred_absNorm_eq n
    exact (ideal_fiber_sums F s n) ▸ Summable.of_finite.hasSum
  have hh : HasSum f (dedekindZeta F s) :=
    (dedekindZeta_summable F hs).hasSum.sigma_of_hasSum hinner hσ.of_norm
  apply (Equiv.sigmaFiberEquiv (Ideal.absNorm : α → ℕ)).hasSum_iff.mp
  refine hh.congr_fun fun p => ?_
  exact congrArg (LSeries.term (fun _ => 1) s) p.2.2

theorem ideal_nonzero_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 F))⁰ => (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ (-s))
      (dedekindZeta F s) := by
  have h := ideal_hasSum F hs
  have hz (I : Ideal (𝓞 F)) (hI : I ∉ (Ideal (𝓞 F))⁰) :
      LSeries.term (fun _ => 1) s (Ideal.absNorm I) = 0 := by
    rw [mem_nonZeroDivisors_iff_ne_zero, not_not] at hI
    rw [hI, map_zero, LSeries.term_zero]
  have hsub := h.summable.subtype ((Ideal (𝓞 F))⁰ : Set (Ideal (𝓞 F)))
  have hval := tsum_subtype_eq_of_support_subset (s := ((Ideal (𝓞 F))⁰ : Set (Ideal (𝓞 F))))
    (show Function.support (fun I : Ideal (𝓞 F) =>
      LSeries.term (fun _ => 1) s (Ideal.absNorm I)) ⊆ _ from fun I hI => by
        by_contra hn
        exact hI (hz I hn))
  rw [h.tsum_eq] at hval
  exact (hval ▸ hsub.hasSum).congr_fun fun I => by
    simp [LSeries.term_of_ne_zero (Ideal.absNorm_pos_of_nonZeroDivisors I).ne', Complex.cpow_neg]

end OMA.Mo275808.IdealCount


/-
Crux. For every number field K with [K : ℚ] = 4 that is CM and not Galois
over ℚ, there exists C ≥ 0 such that for every n : ℕ, the absolute
difference between the counts of degree-one prime ideals in K and in
its maximal real subfield over rational primes p ≤ n + 1 is at most
C * (n + 1) / (Real.log (n + 3))^2. A quantitative prime ideal theorem
for the two fields gives this estimate.
-/

open Filter NumberField OMA.S_mo_275808
open scoped BigOperators Topology

namespace OMA.Mo275808

private noncomputable abbrev primesAt (F : Type*) [Field F] [NumberField F] (p : ℕ) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)

private noncomputable def degreeOne (F : Type*) [Field F] [NumberField F] (p : ℕ) : ℕ :=
  if p.Prime then ((primesAt F p).filter fun P => Ideal.absNorm P = p).card else 0

private noncomputable def coefficient (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  (degreeOne K (n + 1) : ℂ) - (degreeOne (maximalRealSubfield K) (n + 1) : ℂ)

private noncomputable def runningSum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k

private theorem span_prime_nonzero (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

private theorem span_prime_isPrime (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime := by
  apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
  exact (Int.prime_iff_natAbs_prime (k := (p : ℤ))).2 (by simpa using hp)

private theorem mem_primesAt_iff (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 F)} :
    P ∈ primesAt F p ↔ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
  letI := span_prime_isPrime p hp
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Ideal.isMaximal_of_isPrime_of_ne_bot _ (span_prime_nonzero p hp)
  exact IsDedekindDomain.mem_primesOverFinset_iff (span_prime_nonzero p hp) (𝓞 F)

private theorem norm_eq_prime_power (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 F)} (hP : P ∈ primesAt F p) :
    ∃ d : ℕ, 0 < d ∧ p ^ d = Ideal.absNorm P := by
  let Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := ⟨P, (mem_primesAt_iff F hp).1 hP⟩
  letI : P.IsPrime := Q.2.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := Q.2.2
  exact ⟨P.inertiaDeg ℤ, Ideal.inertiaDeg_pos P ℤ, Ideal.pow_inertiaDeg p P⟩

private theorem primesAt_card_le (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : (primesAt F p).card ≤ Module.finrank ℤ (𝓞 F) := by
  classical
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : q.IsPrime := span_prime_isPrime p hp
  letI : Fintype (q.primesOver (𝓞 F)) :=
    Fintype.ofFinset (primesAt F p) (fun _ => mem_primesAt_iff F hp)
  rw [← Fintype.card_ofFinset (primesAt F p) (fun _ => mem_primesAt_iff F hp),
    ← Ideal.sum_ramification_inertia_eq_finrank q (𝓞 F)]
  rw [Fintype.card, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun Q _ => Nat.mul_pos
    (Ideal.ramificationIdx_pos Q.1 ℤ) (Ideal.inertiaDeg_pos Q.1 ℤ)

private def halfPlane : Set ℂ := {s | 1 ≤ s.re}

private noncomputable def weight (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ (-s)

private theorem weight_norm_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : s ∈ halfPlane) :
    ‖weight x s‖ ≤ x⁻¹ := by
  have hsr : 1 ≤ s.re := hs
  rw [weight, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re,
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

private theorem weight_continuous {x : ℝ} (hx : 0 < x) : Continuous (weight x) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact continuousAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hx.ne'))

private noncomputable def logFactor (F : Type*) [Field F] [NumberField F]
    (p : ℕ) (s : ℂ) : ℂ :=
  if p.Prime then ∑ P ∈ primesAt F p, -Complex.log (1 - weight (Ideal.absNorm P : ℝ) s)
  else 0

private noncomputable def remainder (F : Type*) [Field F] [NumberField F]
    (p : ℕ) (s : ℂ) : ℂ :=
  logFactor F p s - (degreeOne F p : ℂ) * weight (p : ℝ) s

private theorem norm_two_le (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 F)} (hP : P ∈ primesAt F p) : 2 ≤ Ideal.absNorm P := by
  obtain ⟨d, hd, hpow⟩ := norm_eq_prime_power F hp hP
  rw [← hpow]
  exact hp.two_le.trans (by simpa using pow_le_pow_right' hp.one_lt.le (show 1 ≤ d by omega))

private theorem one_sub_weight_re_pos {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : s ∈ halfPlane) :
    0 < (1 - weight x s).re := by
  have hhalf : x⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have h := (Complex.abs_re_le_norm (weight x s)).trans
    ((weight_norm_le (by linarith) hs).trans hhalf)
  simp only [Complex.sub_re, Complex.one_re]
  linarith [le_abs_self (weight x s).re]

private theorem logFactor_continuousOn (F : Type*) [Field F] [NumberField F] (p : ℕ) :
    ContinuousOn (logFactor F p) halfPlane := by
  classical
  unfold logFactor
  split_ifs with hp
  ·
    refine continuousOn_finset_sum _ fun P hP s hs => ?_
    have hn : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast norm_two_le F hp hP
    refine ((continuousAt_const.sub
      (weight_continuous (by linarith : 0 < (Ideal.absNorm P : ℝ))).continuousAt).clog ?_).neg.continuousWithinAt
    exact Or.inl (one_sub_weight_re_pos hn hs)
  · exact continuousOn_const

private theorem remainder_continuousOn (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ContinuousOn (remainder F (n + 1)) halfPlane :=
  (logFactor_continuousOn F _).sub
    (continuousOn_const.mul (weight_continuous (by positivity)).continuousOn)

private theorem norm_logLinearError {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z)
    (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg] at h
  have he : -Complex.log (1 - z) - z = -(Complex.log (1 - z) - -z) := by ring
  rw [he, norm_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  have hden : 0 < 1 - ‖z‖ := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hden]
  nlinarith [mul_nonneg (sq_nonneg ‖z‖) (show 0 ≤ 1 - 2 * ‖z‖ by linarith)]

private theorem local_remainder_bound (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 F)} (hP : P ∈ primesAt F p)
    {s : ℂ} (hs : s ∈ halfPlane) :
    ‖-Complex.log (1 - weight (Ideal.absNorm P : ℝ) s) -
      (if Ideal.absNorm P = p then weight (p : ℝ) s else 0)‖ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  let z := weight (Ideal.absNorm P : ℝ) s
  have hn : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast norm_two_le F hp hP
  have hz : ‖z‖ ≤ (Ideal.absNorm P : ℝ)⁻¹ := weight_norm_le (by linarith) hs
  have hhalf : ‖z‖ ≤ 1 / 2 := hz.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn)
  change ‖-Complex.log (1 - z) - _‖ ≤ _
  by_cases he : Ideal.absNorm P = p
  · have hzw : z = weight (p : ℝ) s := by simp [z, he]
    have hz' : ‖z‖ ≤ (p : ℝ)⁻¹ := by simpa [he] using hz
    rw [if_pos he, ← hzw]
    calc
      _ ≤ ‖z‖ ^ 2 := norm_logLinearError hhalf
      _ ≤ ((p : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz' _
      _ ≤ _ := by
        rw [inv_pow]
        nlinarith only [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
  · obtain ⟨d, hd, hpow⟩ := norm_eq_prime_power F hp hP
    have hd' : 2 ≤ d := by
      by_contra! h
      have : d = 1 := by omega
      exact he (by simpa [this] using hpow.symm)
    have hp2 : p ^ 2 ≤ Ideal.absNorm P := hpow ▸ pow_le_pow_right' hp.one_lt.le hd'
    have hp2' : (p : ℝ) ^ 2 ≤ Ideal.absNorm P := by exact_mod_cast hp2
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hz' := hz.trans (inv_anti₀ (by positivity : 0 < (p : ℝ) ^ 2) hp2')
    have h := Complex.norm_log_one_add_half_le_self (z := -z) (by simpa using hhalf)
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [if_neg he, sub_zero, norm_neg]
    linarith only [h, hz', inv_nonneg.mpr (sq_nonneg (p : ℝ))]

private theorem remainder_bound (F : Type*) [Field F] [NumberField F] (n : ℕ)
    {s : ℂ} (hs : s ∈ halfPlane) :
    ‖remainder F (n + 1) s‖ ≤
      (2 * (Module.finrank ℤ (𝓞 F) : ℝ)) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  classical
  let p := n + 1
  have hpcast : (p : ℝ) = (n : ℝ) + 1 := by simp [p]
  rw [← hpcast]
  by_cases hp : p.Prime
  · have hcount :
        (degreeOne F p : ℂ) * weight (p : ℝ) s =
          ∑ P ∈ primesAt F p, if Ideal.absNorm P = p then weight (p : ℝ) s else 0 := by
      rw [← Finset.sum_filter]
      simp [degreeOne, hp, nsmul_eq_mul]
    rw [remainder, logFactor, if_pos hp, hcount, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ P ∈ primesAt F p, ‖-Complex.log (1 - weight (Ideal.absNorm P : ℝ) s) -
          (if Ideal.absNorm P = p then weight (p : ℝ) s else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _P ∈ primesAt F p, 2 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun P hP => local_remainder_bound F hp hP hs
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((primesAt F p).card : ℝ) ≤ Module.finrank ℤ (𝓞 F) := by
          exact_mod_cast primesAt_card_le F hp
        calc
          _ ≤ (Module.finrank ℤ (𝓞 F) : ℝ) * (2 * ((p : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  · change ‖remainder F p s‖ ≤ _
    rw [remainder, logFactor, if_neg hp, degreeOne, if_neg hp]
    simp only [Nat.cast_zero, zero_mul, sub_zero, norm_zero]
    positivity

private theorem summable_square_inv_shift :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.2 (by decide : 1 < 2))

private theorem remainder_uniform (F : Type*) [Field F] [NumberField F] :
    TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, remainder F (n + 1) s)
      (fun s => ∑' n : ℕ, remainder F (n + 1) s) atTop halfPlane :=
  tendstoUniformlyOn_tsum_nat (summable_square_inv_shift.mul_left _)
    (fun n _ hs => remainder_bound F n hs)

private theorem weight_sub_norm_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ}
    (hs : s ∈ halfPlane) :
    ‖weight x s - weight (x + 1) s‖ ≤ ‖s‖ * (x ^ 2)⁻¹ := by
  have hsr : 1 ≤ s.re := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hsr
  have hd : ∀ y ∈ Set.Icc x (x + 1),
      HasDerivWithinAt (fun t : ℝ => weight t s)
        (-s * (y : ℂ) ^ (-s - 1)) (Set.Icc x (x + 1)) y := by
    intro y hy
    exact (hasDerivAt_ofReal_cpow_const
      (show y ≠ 0 by linarith [hy.1]) (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc x (x + 1),
      ‖-s * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (x ^ 2)⁻¹ := by
    intro y hy
    have hy1 : 1 ≤ y := hx.trans hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ y ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      _ ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num)
      _ = (x ^ 2)⁻¹ := by rw [Real.rpow_neg (by linarith)]; norm_cast
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (show x ∈ Set.Icc x (x + 1) from ⟨le_rfl, by linarith⟩)
    (show x + 1 ∈ Set.Icc x (x + 1) from ⟨by linarith, le_rfl⟩)
  simpa [norm_sub_rev, add_sub_cancel_left] using h

private noncomputable def summationTerm (a : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  (weight ((n : ℝ) + 1) s - weight ((n : ℝ) + 2) s) / s * runningSum a n

private theorem summationTerm_continuousOn (a : ℕ → ℂ) (n : ℕ) :
    ContinuousOn (summationTerm a n) halfPlane := by
  have h₁ : Continuous (weight ((n : ℝ) + 1)) := weight_continuous (by positivity)
  have h₂ : Continuous (weight ((n : ℝ) + 2)) := weight_continuous (by positivity)
  refine (((h₁.sub h₂).continuousOn.div continuousOn_id ?_).mul continuousOn_const)
  intro s hs
  change 1 ≤ s.re at hs
  rintro rfl
  norm_num at hs

private theorem summationTerm_bound (a : ℕ → ℂ) (n : ℕ) {s : ℂ} (hs : s ∈ halfPlane) :
    ‖summationTerm a n s‖ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ * ‖runningSum a n‖ := by
  have hsr : 1 ≤ s.re := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hsr
  rw [summationTerm, norm_mul, norm_div]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (norm_pos_iff.mpr hs0), mul_comm _ ‖s‖]
  have hcast : ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 := by ring
  simpa only [hcast] using
    weight_sub_norm_le (x := (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs

private noncomputable def linearLimit (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * ∑' n, summationTerm a n s

private theorem dirichlet_summation_of_summable (a : ℕ → ℂ)
    (hmajor : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * ‖runningSum a n‖))
    (htail : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ‖runningSum a n‖) atTop (𝓝 0)) :
    ContinuousOn (linearLimit a) halfPlane ∧
    ∀ s ∈ halfPlane, Tendsto (fun N => ∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) s * a n)
      atTop (𝓝 (linearLimit a s)) := by
  have hu : TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, summationTerm a n s)
      (fun s => ∑' n, summationTerm a n s) atTop halfPlane :=
    tendstoUniformlyOn_tsum_nat hmajor
      fun n s hs => summationTerm_bound a n hs
  refine ⟨continuousOn_id.mul (hu.continuousOn (Frequently.of_forall fun N =>
    continuousOn_finset_sum _ fun n _ => summationTerm_continuousOn a n)), ?_⟩
  intro s hs
  have hsr : 1 ≤ s.re := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hsr
  have hboundary : Tendsto (fun n : ℕ => weight ((n : ℝ) + 1) s * runningSum a n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => ?_) htail
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (weight_norm_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs) (norm_nonneg _)
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hboundary.add ((hu.tendsto_at hs).const_mul s)
  simp only [zero_add] at h
  refine h.congr fun N => ?_
  have hparts := Finset.sum_range_by_parts (fun n => weight ((n : ℝ) + 1) s) a (N + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hparts
  rw [hparts, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (weight ((N : ℝ) + 1) s * runningSum a N + ·)
  apply Finset.sum_congr rfl
  intro n _
  rw [summationTerm]
  have hcast : ((↑(n + 1) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast, ← mul_assoc, mul_div_cancel₀ _ hs0, ← neg_mul, neg_sub]
  simp [runningSum]


private theorem dirichlet_summation_of_power_bound (a : ℕ → ℂ) {A r : ℝ}
    (hr : r < 1) (hbound : ∀ n : ℕ, ‖runningSum a n‖ ≤ A * ((n : ℝ) + 1) ^ r) :
    ContinuousOn (linearLimit a) halfPlane ∧
    ∀ s ∈ halfPlane, Tendsto (fun N => ∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) s * a n)
      atTop (𝓝 (linearLimit a s)) := by
  have hprop (n : ℕ) (j : ℕ) :
      (((n : ℝ) + 1) ^ j)⁻¹ * ‖runningSum a n‖ ≤ A * ((n : ℝ) + 1) ^ (r - j) := by
    set x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    calc
      _ ≤ (x ^ j)⁻¹ * (A * x ^ r) := mul_le_mul_of_nonneg_left (hbound n) (by positivity)
      _ = A * (x ^ r * (x ^ j)⁻¹) := by ring
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, sub_eq_add_neg]
  apply dirichlet_summation_of_summable a
  · have hs : Summable (fun n : ℕ => (n : ℝ) ^ (r - (2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hs' : Summable (fun n : ℕ => A * ((n : ℝ) + 1) ^ (r - 2)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using (hs.comp_injective
        (show Function.Injective (fun n : ℕ => n + 1) from fun _ _ h => Nat.succ.inj h)).mul_left A
    exact hs'.of_nonneg_of_le (fun n => by positivity) (fun n => by simpa using hprop n 2)
  · have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (r - 1)) atTop (𝓝 0) := by
      rw [show r - 1 = -(1 - r) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp htop
    have hA : Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ (r - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp.const_mul A
    exact squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (Eventually.of_forall fun n => by simpa using hprop n 1) hA


private def rightHalfPlane : Set ℂ := {s : ℂ | 1 < s.re}

private noncomputable def idealError (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℂ :=
  (IdealCount.normCoeff F (n + 1) : ℂ) - (dedekindZeta_residue F : ℂ)

private theorem runningSum_idealError (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    runningSum (idealError F) n =
      ((IdealCount.count F ((n : ℝ) + 1) : ℝ) - dedekindZeta_residue F * ((n : ℝ) + 1) : ℝ) := by
  have hsum := IdealCount.sum_normCoeff F (n + 1)
  have hI : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range] at hsum
  have hh : n + 2 - 1 = n + 1 := by omega
  rw [hh] at hsum
  simp only [add_comm 1] at hsum
  simp only [runningSum, idealError, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, hsum,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  push_cast
  ring

private theorem idealError_bound (F : Type*) [Field F] [NumberField F] :
    ∃ A : ℝ, ∀ n : ℕ, ‖runningSum (idealError F) n‖ ≤
      A * ((n : ℝ) + 1) ^ (1 - (Module.finrank ℚ F : ℝ)⁻¹) := by
  obtain ⟨A, _, hA⟩ := IdealCount.count_sub_residue_bound F
  refine ⟨A, fun n => ?_⟩
  rw [runningSum_idealError, Complex.norm_real, Real.norm_eq_abs]
  exact hA _ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem dedekindZeta_sub_remainder (F : Type*) [Field F] [NumberField F] :
    ContinuousOn (linearLimit (idealError F)) halfPlane ∧
    ∀ s ∈ rightHalfPlane, dedekindZeta F s - (dedekindZeta_residue F : ℂ) * riemannZeta s =
      linearLimit (idealError F) s := by
  obtain ⟨A, hA⟩ := idealError_bound F
  have hpos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨hc, hlim⟩ := dirichlet_summation_of_power_bound (idealError F)
    (sub_lt_self 1 (inv_pos.mpr hpos)) hA
  refine ⟨hc, fun s hs => ?_⟩
  have hs' : 1 < s.re := hs
  have hζF : HasSum (fun n : ℕ => LSeries.term
      (fun m => (IdealCount.normCoeff F m : ℂ)) s (n + 1)) (dedekindZeta F s) := by
    apply (hasSum_nat_add_iff 1).2
    simp only [Finset.sum_range_one, LSeries.term_zero, add_zero]
    change HasSum _ (LSeries (fun n => (IdealCount.normCoeff F n : ℂ)) s)
    exact (IdealCount.dedekindZeta_summable F hs').hasSum
  have hζ : HasSum (fun n : ℕ => 1 / (n + 1 : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
    have hss := Complex.summable_one_div_nat_cpow.mpr hs'
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (hss.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
        fun _ _ h => Nat.succ.inj h)).hasSum
  have hcorrect := (hζF.sub (hζ.mul_left (dedekindZeta_residue F : ℂ))).tendsto_sum_nat
  have hh : s ∈ halfPlane := hs'.le
  have heq (N : ℕ) :
      (∑ n ∈ Finset.range N, (LSeries.term (fun m => (IdealCount.normCoeff F m : ℂ)) s (n + 1) -
        (dedekindZeta_residue F : ℂ) * (1 / (n + 1 : ℂ) ^ s))) =
      ∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) s * idealError F n := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [idealError, LSeries.term_of_ne_zero n.succ_ne_zero, weight,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one,
      Complex.cpow_neg, div_eq_mul_inv, one_mul]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm 1]
    ring
  exact tendsto_nhds_unique (hcorrect.congr heq) (hlim s hh)

private theorem dedekindZeta_right_residue (F : Type*) [Field F] [NumberField F] :
    Tendsto (fun s : ℂ => (s - 1) * dedekindZeta F s)
      (𝓝[rightHalfPlane] 1) (𝓝 (dedekindZeta_residue F : ℂ)) := by
  obtain ⟨hc, heq⟩ := dedekindZeta_sub_remainder F
  have hsub : rightHalfPlane ⊆ halfPlane := fun s hs => (show 1 < s.re from hs).le
  have h1 : (1 : ℂ) ∈ halfPlane := by simp [halfPlane]
  have hsmall : Tendsto (fun s : ℂ => (s - 1) * linearLimit (idealError F) s)
      (𝓝[rightHalfPlane] 1) (𝓝 0) := by
    have hi : Continuous (fun s : ℂ => s - 1) := continuous_id.sub continuous_const
    have h := (hi.continuousWithinAt (s := rightHalfPlane)
      (x := (1 : ℂ))).mul ((hc 1 h1).mono hsub)
    change Tendsto (fun s : ℂ => (s - 1) * linearLimit (idealError F) s) _
      (𝓝 ((1 - 1) * linearLimit (idealError F) 1)) at h
    simpa only [sub_self, zero_mul] using h
  have hz : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
      (𝓝[rightHalfPlane] 1) (𝓝 1) :=
    riemannZeta_residue_one.mono_left (nhdsWithin_mono _ (by
      intro s hs
      rintro rfl
      simpa [rightHalfPlane] using hs))
  have h := (hz.const_mul (dedekindZeta_residue F : ℂ)).add hsmall
  simp only [mul_one, sub_self, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := rightHalfPlane) (a := (1 : ℂ))] with s hs
  rw [← heq s hs]
  ring

private theorem dedekindZeta_quotient_limit (K F : Type*) [Field K] [NumberField K]
    [Field F] [NumberField F] :
    Tendsto (fun s : ℂ => dedekindZeta K s / dedekindZeta F s)
      (𝓝[rightHalfPlane] 1)
      (𝓝 ((dedekindZeta_residue K : ℂ) / (dedekindZeta_residue F : ℂ))) := by
  have hz : (dedekindZeta_residue F : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero F
  refine ((dedekindZeta_right_residue K).div (dedekindZeta_right_residue F) hz).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := rightHalfPlane) (a := (1 : ℂ))] with s hs
  have hs' : s ≠ 1 := by
    rintro rfl
    simpa [rightHalfPlane] using hs
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hs')


open scoped nonZeroDivisors
open IsDedekindDomain UniqueFactorizationMonoid

private noncomputable def primeBelow (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Finset (Ideal (𝓞 F)) := by
  classical
  exact ((Finset.range N).filter Nat.Prime).biUnion (primesAt F)

private theorem primeBelow_spec (F : Type*) [Field F] [NumberField F] {N : ℕ}
    {P : Ideal (𝓞 F)} :
    P ∈ primeBelow F N ↔ P.IsPrime ∧ P ≠ 0 ∧ Ideal.absNorm (Ideal.under ℤ P) < N := by
  classical
  simp only [primeBelow, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hpN, hp⟩, hP⟩
    obtain ⟨hprime, hover⟩ := (mem_primesAt_iff F hp).mp hP
    have he := hover.over
    refine ⟨hprime, ?_, ?_⟩
    · rintro rfl
      exact span_prime_nonzero p hp (by simpa using he)
    · simpa [← he] using hpN
  · rintro ⟨hp, hn, hN⟩
    letI : P.IsPrime := hp
    letI : NeZero P := ⟨hn⟩
    refine ⟨_, ⟨hN, Nat.absNorm_under_prime P⟩, (mem_primesAt_iff F
      (Nat.absNorm_under_prime P)).2 ⟨hp, ?_⟩⟩
    infer_instance

private theorem primeBelow_pairwise (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ((Finset.range N).filter Nat.Prime : Set ℕ).PairwiseDisjoint (primesAt F) := by
  classical
  intro p hp q hq hpq
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio] at hp hq
  refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
  have ep := ((mem_primesAt_iff F hp.2).mp hP).2.over
  have eq := ((mem_primesAt_iff F hq.2).mp hQ).2.over
  have h := congrArg Ideal.absNorm (ep.trans eq.symm)
  simpa using h

private theorem weight_mul {m n : ℕ} (s : ℂ) :
    weight ((m * n : ℕ) : ℝ) s = weight (m : ℝ) s * weight (n : ℝ) s := by
  simpa only [weight, Nat.cast_mul, Complex.ofReal_mul] using
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (Nat.cast_nonneg (α := ℝ) n) (-s)

private noncomputable def idealTerm (F : Type*) [Field F] [NumberField F] (s : ℂ)
    (I : (Ideal (𝓞 F))⁰) : ℂ := weight (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) s

private theorem idealTerm_mul (F : Type*) [Field F] [NumberField F] (s : ℂ)
    (I J : (Ideal (𝓞 F))⁰) :
    idealTerm F s (I * J) = idealTerm F s I * idealTerm F s J := by
  simp only [idealTerm, Submonoid.coe_mul, map_mul]
  exact weight_mul s

private theorem idealTerm_one (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    idealTerm F s 1 = 1 := by simp [idealTerm, weight]

private noncomputable def idealTermHom (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    (Ideal (𝓞 F))⁰ →* ℂ where
  toFun := idealTerm F s
  map_one' := idealTerm_one F s
  map_mul' := idealTerm_mul F s

private noncomputable def primeBelowMonoid (F : Type*) [Field F] [NumberField F] {N : ℕ}
    (P : primeBelow F N) : (Ideal (𝓞 F))⁰ :=
  ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 ((primeBelow_spec F).1 P.2).2.1⟩

private noncomputable def primePowersProduct (F : Type*) [Field F] [NumberField F] {N : ℕ}
    (a : primeBelow F N → ℕ) : (Ideal (𝓞 F))⁰ :=
  ∏ P : primeBelow F N, primeBelowMonoid F P ^ a P

private theorem primePowersProduct_coe (F : Type*) [Field F] [NumberField F] {N : ℕ}
    (a : primeBelow F N → ℕ) :
    (primePowersProduct F a : Ideal (𝓞 F)) = ∏ P : primeBelow F N, P.1 ^ a P := by
  change ((Ideal (𝓞 F))⁰).subtype (∏ P, primeBelowMonoid F P ^ a P) = _
  simp only [map_prod, map_pow]
  rfl

private theorem primePowersProduct_factorization (F : Type*) [Field F] [NumberField F]
    {N : ℕ} (a : primeBelow F N → ℕ) (P : primeBelow F N) :
    letI := Classical.decEq (Ideal (𝓞 F))
    factorization (primePowersProduct F a : Ideal (𝓞 F)) P = a P := by
  classical
  have hirr (Q : primeBelow F N) : Irreducible (Q.1 : Ideal (𝓞 F)) := by
    obtain ⟨hp, hn, _⟩ := (primeBelow_spec F).1 Q.2
    exact (Ideal.prime_of_isPrime hn hp).irreducible
  have hprod (S : Finset (primeBelow F N)) :
      factorization (∏ Q ∈ S, Q.1 ^ a Q) P =
        ∑ Q ∈ S, factorization (Q.1 ^ a Q) P := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, factorization_one, Finsupp.zero_apply, Finset.sum_empty]
    | insert Q S hQ ih =>
      rw [Finset.prod_insert hQ, Finset.sum_insert hQ,
        factorization_mul (pow_ne_zero _ (hirr Q).ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun R _ => pow_ne_zero _ (hirr R).ne_zero),
        Finsupp.add_apply, ih]
  rw [primePowersProduct_coe]
  calc
    _ = ∑ Q ∈ (Finset.univ : Finset (primeBelow F N)),
        (factorization ((Q : Ideal (𝓞 F)) ^ a Q)) (P : Ideal (𝓞 F)) := hprod Finset.univ
    _ = _ := ?_
  rw [Finset.sum_eq_single P]
  · rw [factorization_eq_count, Irreducible.normalizedFactors_pow (hirr P)]
    simp
  · intro Q hQ hQP
    have : (P : Ideal (𝓞 F)) ≠ Q := fun h => hQP (Subtype.ext h.symm)
    rw [factorization_eq_count, Irreducible.normalizedFactors_pow (hirr Q)]
    exact Multiset.count_eq_zero_of_notMem (fun h => this (by simpa only [normalize_eq] using (Multiset.mem_replicate.mp h).2))
  · simp

private theorem primePowersProduct_injective (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Function.Injective (primePowersProduct F (N := N)) := by
  classical
  intro a b h
  funext P
  rw [← primePowersProduct_factorization F a P, ← primePowersProduct_factorization F b P, h]

private theorem exists_primePowersProduct (F : Type*) [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ a : primeBelow F N → ℕ, primePowersProduct F a = I := by
  classical
  have hI : (I : Ideal (𝓞 F)) ≠ 0 := nonZeroDivisors.ne_zero I.2
  let S := (normalizedFactors (I : Ideal (𝓞 F))).toFinset
  refine ⟨S.sup (fun P => Ideal.absNorm (Ideal.under ℤ P)) + 1, fun N hN => ?_⟩
  have hsub : S ⊆ primeBelow F N := by
    intro P hP
    have hp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    exact (primeBelow_spec F).2 ⟨Ideal.isPrime_of_prime hp, hp.ne_zero,
      (Nat.lt_succ_of_le (Finset.le_sup hP)).trans_le hN⟩
  refine ⟨fun P => Multiset.count P.1 (normalizedFactors I.1), ?_⟩
  apply Subtype.ext
  rw [primePowersProduct_coe]
  rw [Finset.prod_coe_sort (f := fun P : Ideal (𝓞 F) =>
    P ^ Multiset.count P (normalizedFactors I.1))]
  rw [← Finset.prod_multiset_count_of_subset _ _ hsub, prod_normalizedFactors_eq hI, normalize_eq]

private theorem primeBelow_norm_two (F : Type*) [Field F] [NumberField F] {N : ℕ}
    (P : primeBelow F N) : 2 ≤ Ideal.absNorm P.1 := by
  obtain ⟨hp, hn, hlt⟩ := (primeBelow_spec F).1 P.2
  letI : P.1.IsPrime := hp
  letI : NeZero P.1 := ⟨hn⟩
  exact norm_two_le F (Nat.absNorm_under_prime P.1)
    ((mem_primesAt_iff F (Nat.absNorm_under_prime P.1)).2 ⟨hp, inferInstance⟩)

private noncomputable def idealBox (F : Type*) [Field F] [NumberField F] (N M : ℕ) :
    Finset ((Ideal (𝓞 F))⁰) := by
  classical
  exact (Fintype.piFinset fun _ : primeBelow F N => Finset.range M).map
    ⟨primePowersProduct F, primePowersProduct_injective F N⟩

private theorem idealBox_exhaust (F : Type*) [Field F] [NumberField F]
    (t : Finset ((Ideal (𝓞 F))⁰)) :
    ∀ᶠ N in atTop, ∀ᶠ M in atTop, t ⊆ idealBox F N M := by
  classical
  have h (I : (Ideal (𝓞 F))⁰) : ∀ᶠ N in atTop, ∃ a : primeBelow F N → ℕ,
      primePowersProduct F a = I := eventually_atTop.2 (exists_primePowersProduct F I)
  filter_upwards [(eventually_all_finset t).2 fun I _ => h I] with N hN
  apply (eventually_all_finset t).2
  intro I hI
  obtain ⟨a, rfl⟩ := hN I hI
  filter_upwards [eventually_gt_atTop (Finset.univ.sup a)] with M hM
  apply Finset.mem_map.2
  refine ⟨a, Fintype.mem_piFinset.2 fun P => Finset.mem_range.2 ?_, rfl⟩
  exact (Finset.le_sup (Finset.mem_univ P)).trans_lt hM

private theorem sum_idealBox (F : Type*) [Field F] [NumberField F] (s : ℂ) (N M : ℕ) :
    ∑ I ∈ idealBox F N M, idealTerm F s I =
      ∏ P : primeBelow F N, ∑ j ∈ Finset.range M, (weight (Ideal.absNorm P.1 : ℝ) s) ^ j := by
  classical
  rw [idealBox, Finset.sum_map, ← Finset.sum_prod_piFinset]
  apply Finset.sum_congr rfl
  intro a _
  change (idealTermHom F s) (primePowersProduct F a) = _
  rw [primePowersProduct, map_prod]
  simp only [map_pow]
  rfl

private theorem prod_primeBelow_limit (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : s ∈ halfPlane) {z : ℂ}
    (hz : HasSum (idealTerm F s) z) :
    Tendsto (fun N => ∏ P ∈ primeBelow F N, (1 - weight (Ideal.absNorm P : ℝ) s)⁻¹)
      atTop (𝓝 z) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨t, ht⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hz) (ε / 2) (by positivity))
  filter_upwards [idealBox_exhaust F t] with N hN
  have hlim : Tendsto (fun M => ∑ I ∈ idealBox F N M, idealTerm F s I) atTop
      (𝓝 (∏ P ∈ primeBelow F N, (1 - weight (Ideal.absNorm P : ℝ) s)⁻¹)) := by
    rw [← Finset.prod_coe_sort]
    have hg (P : primeBelow F N) :
        ‖weight (Ideal.absNorm P.1 : ℝ) s‖ < 1 := by
      have hn : (2 : ℝ) ≤ Ideal.absNorm P.1 := by exact_mod_cast primeBelow_norm_two F P
      refine (weight_norm_le (one_le_two.trans hn) hs).trans_lt ?_
      exact inv_lt_one_of_one_lt₀ (one_lt_two.trans_le hn)
    refine (tendsto_finsetProd _ fun P _ =>
      (hasSum_geometric_of_norm_lt_one (hg P)).tendsto_sum_nat).congr ?_
    intro M
    exact (sum_idealBox F s N M).symm
  have hclosed : IsClosed (Metric.closedBall z (ε / 2)) := Metric.isClosed_closedBall
  have hmem := hclosed.mem_of_tendsto hlim (hN.mono fun M hM =>
    Metric.mem_closedBall.2 (le_of_lt (ht _ hM)))
  exact (Metric.mem_closedBall.1 hmem).trans_lt (by linarith)

private theorem fieldProduct_eq (F : Type*) [Field F] [NumberField F] (s : ℂ) (N : ℕ) :
    (∏ p ∈ Finset.range N, if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      localEulerFactor F p s else 1) =
    ∏ P ∈ primeBelow F N, (1 - weight (Ideal.absNorm P : ℝ) s)⁻¹ := by
  classical
  rw [primeBelow, Finset.prod_biUnion (primeBelow_pairwise F N), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp, localEulerFactor, weight]
  · simp [hp]

private theorem partial_eq_div (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (s : ℂ) (N : ℕ) :
    partialEulerProduct K s N =
    (∏ P ∈ primeBelow K N, (1 - weight (Ideal.absNorm P : ℝ) s)⁻¹) /
    ∏ P ∈ primeBelow (maximalRealSubfield K) N, (1 - weight (Ideal.absNorm P : ℝ) s)⁻¹ := by
  classical
  rw [← fieldProduct_eq, ← fieldProduct_eq, ← Finset.prod_div_distrib, partialEulerProduct]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [hp]

private theorem exp_logFactor_eq (F : Type*) [Field F] [NumberField F] (p : ℕ)
    [hp : Fact p.Prime] {s : ℂ} (hs : s ∈ halfPlane) :
    Complex.exp (logFactor F p s) = localEulerFactor F p s := by
  rw [logFactor, if_pos hp.out, Complex.exp_sum, localEulerFactor]
  apply Finset.prod_congr rfl
  intro P hP
  have hn : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast norm_two_le F hp.out hP
  have hpos := one_sub_weight_re_pos hn hs
  have hne : 1 - weight (Ideal.absNorm P : ℝ) s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  rw [Complex.exp_neg, Complex.exp_log hne]
  simp [weight]

private theorem partial_eq_exp (K : Type*) [Field K] [NumberField K] (N : ℕ)
    {s : ℂ} (hs : s ∈ halfPlane) :
    partialEulerProduct K s (N + 1) =
      Complex.exp (∑ n ∈ Finset.range N,
        (logFactor K (n + 1) s - logFactor (maximalRealSubfield K) (n + 1) s)) := by
  classical
  rw [partialEulerProduct, Finset.prod_range_succ', Complex.exp_sum]
  simp only [Nat.not_prime_zero, dite_false, mul_one]
  refine Finset.prod_congr rfl fun n _ => ?_
  by_cases hp : (n + 1).Prime
  · letI : Fact (n + 1).Prime := ⟨hp⟩
    simp only [dif_pos hp, Complex.exp_sub, exp_logFactor_eq _ _ hs]
  · simp [hp, logFactor]

private theorem sum_logFactors (K : Type*) [Field K] [NumberField K] (N : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.range N, (logFactor K (n + 1) s -
        logFactor (maximalRealSubfield K) (n + 1) s)) =
    (∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) s * coefficient K n) +
      (∑ n ∈ Finset.range N, remainder K (n + 1) s) -
      ∑ n ∈ Finset.range N, remainder (maximalRealSubfield K) (n + 1) s := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [remainder, coefficient, Nat.cast_add, Nat.cast_one]
  ring

private theorem remainder_tsum_continuousOn (J : Type*) [Field J] [NumberField J] :
    ContinuousOn (fun s => ∑' n : ℕ, remainder J (n + 1) s) halfPlane :=
  (remainder_uniform J).continuousOn (Frequently.of_forall fun N =>
    continuousOn_finset_sum _ fun n _ => remainder_continuousOn J n)


private theorem degreeOne_bound (F : Type*) [Field F] [NumberField F] (p : ℕ) :
    degreeOne F p ≤ Module.finrank ℤ (𝓞 F) := by
  classical
  by_cases hp : p.Prime
  · unfold degreeOne
    rw [if_pos hp]
    exact (Finset.card_filter_le _ _).trans (primesAt_card_le F hp)
  · simp [degreeOne, hp]

private theorem degreeOne_summable (F : Type*) [Field F] [NumberField F] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n : ℕ => weight ((n : ℝ) + 1) s * (degreeOne F (n + 1) : ℂ)) := by
  have hr := Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)
  have hm : Summable (fun n : ℕ => (Module.finrank ℤ (𝓞 F) : ℝ) * ((n : ℝ) + 1) ^ (-s.re)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (hr.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
        fun _ _ h => Nat.succ.inj h)).mul_left (Module.finrank ℤ (𝓞 F) : ℝ)
  apply hm.of_norm_bounded
  intro n
  rw [norm_mul, weight, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast degreeOne_bound F (n + 1)) (by positivity)

private theorem fieldProduct_tendsto (F : Type*) [Field F] [NumberField F] {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto (fun N => ∏ p ∈ Finset.range N, if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      localEulerFactor F p s else 1) atTop (𝓝 (dedekindZeta F s)) := by
  refine (prod_primeBelow_limit F (s := s) hs.le ?_).congr
    (fun N => (fieldProduct_eq F s N).symm)
  exact (IdealCount.ideal_nonzero_hasSum F hs).congr_fun fun I => by
    simp only [idealTerm, weight, Complex.ofReal_natCast]

private theorem fieldProduct_ne_zero (F : Type*) [Field F] [NumberField F] {s : ℂ}
    (hs : 1 < s.re) : dedekindZeta F s ≠ 0 := by
  have ht : s ∈ halfPlane := hs.le
  have hlin := (degreeOne_summable F hs).hasSum.tendsto_sum_nat
  have h := hlin.add ((remainder_uniform F).tendsto_at ht)
  have hx := Complex.continuous_exp.continuousAt.tendsto.comp h
  have hprod := (tendsto_add_atTop_iff_nat 1).2 (fieldProduct_tendsto F hs)
  have heq (N : ℕ) :
      Complex.exp ((∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) s *
          (degreeOne F (n + 1) : ℂ)) +
        ∑ n ∈ Finset.range N, remainder F (n + 1) s) =
      ∏ p ∈ Finset.range (N + 1), if hp : p.Prime then
        letI : Fact p.Prime := ⟨hp⟩
        localEulerFactor F p s else 1 := by
    rw [← Finset.sum_add_distrib, Complex.exp_sum, Finset.prod_range_succ']
    simp only [Nat.not_prime_zero, dite_false, mul_one]
    apply Finset.prod_congr rfl
    intro n _
    have hlog : weight ((n : ℝ) + 1) s * (degreeOne F (n + 1) : ℂ) +
        remainder F (n + 1) s = logFactor F (n + 1) s := by
      simp only [remainder, Nat.cast_add, Nat.cast_one]
      ring
    rw [hlog]
    by_cases hp : (n + 1).Prime
    · letI : Fact (n + 1).Prime := ⟨hp⟩
      rw [dif_pos hp, exp_logFactor_eq _ _ ht]
    · simp [logFactor, hp]
  exact (tendsto_nhds_unique (hx.congr heq) hprod) ▸ Complex.exp_ne_zero _

private noncomputable def zetaQuotient (K : Type*) [Field K] [NumberField K] (s : ℂ) :=
  dedekindZeta K s / dedekindZeta (maximalRealSubfield K) s

private noncomputable def residueQuotient (K : Type*) [Field K] [NumberField K] : ℝ :=
  dedekindZeta_residue K / dedekindZeta_residue (maximalRealSubfield K)

private theorem residueQuotient_pos (K : Type*) [Field K] [NumberField K] :
    0 < residueQuotient K :=
  div_pos (dedekindZeta_residue_pos K) (dedekindZeta_residue_pos _)

private theorem zetaQuotient_tendsto (K : Type*) [Field K] [NumberField K] :
    Tendsto (zetaQuotient K) (𝓝[rightHalfPlane] 1) (𝓝 (residueQuotient K : ℂ)) := by
  unfold zetaQuotient
  simpa only [residueQuotient, Complex.ofReal_div] using
    dedekindZeta_quotient_limit K (maximalRealSubfield K)

private theorem partial_tendsto_quotient (K : Type*) [Field K] [NumberField K] [IsCMField K]
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (partialEulerProduct K s) atTop (𝓝 (zetaQuotient K s)) := by
  refine ((fieldProduct_tendsto K hs).div
    (fieldProduct_tendsto (maximalRealSubfield K) hs)
    (fieldProduct_ne_zero (maximalRealSubfield K) hs)).congr fun N => ?_
  rw [partial_eq_div, ← fieldProduct_eq, ← fieldProduct_eq]
  rfl

private noncomputable def linearSeries (K : Type*) [Field K] [NumberField K] (s : ℂ) :=
  ∑' n : ℕ, weight ((n : ℝ) + 1) s * coefficient K n

private noncomputable def remainderSeries (K : Type*) [Field K] [NumberField K] (s : ℂ) :=
  (∑' n : ℕ, remainder K (n + 1) s) - ∑' n : ℕ, remainder (maximalRealSubfield K) (n + 1) s

private theorem linearSeries_summable (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n : ℕ => weight ((n : ℝ) + 1) s * coefficient K n) := by
  simpa only [coefficient, mul_sub] using
    (degreeOne_summable K hs).sub (degreeOne_summable (maximalRealSubfield K) hs)

private theorem zetaQuotient_eq_exp (K : Type*) [Field K] [NumberField K] [IsCMField K]
    {s : ℂ} (hs : 1 < s.re) :
    zetaQuotient K s = Complex.exp (linearSeries K s + remainderSeries K s) := by
  have hh : s ∈ halfPlane := hs.le
  have h := ((linearSeries_summable K hs).hasSum.tendsto_sum_nat.add
    ((remainder_uniform K).tendsto_at hh)).sub
      ((remainder_uniform (maximalRealSubfield K)).tendsto_at hh)
  rw [add_sub_assoc] at h
  have hx := Complex.continuous_exp.continuousAt.tendsto.comp h
  have hz := (tendsto_add_atTop_iff_nat 1).2 (partial_tendsto_quotient K hs)
  refine tendsto_nhds_unique hz (hx.congr fun N => ?_)
  simp only [Function.comp_apply]
  rw [partial_eq_exp K N hh, sum_logFactors, add_sub_assoc]

private noncomputable def primeCoefficient (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  ((degreeOne K p : ℝ) - (degreeOne (maximalRealSubfield K) p : ℝ)) / p

private theorem linear_term_real (K : Type*) [Field K] [NumberField K] (n : ℕ) (t : ℝ) :
    weight ((n : ℝ) + 1) (1 + (t : ℂ)) * coefficient K n =
      (primeCoefficient K (n + 1) * ((n : ℝ) + 1) ^ (-t) : ℝ) := by
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hpow : (((n : ℝ) + 1) ^ (-(1 + t)) : ℝ) =
      (((n : ℝ) + 1) ^ (-t)) / ((n : ℝ) + 1) := by
    rw [show -(1 + t) = -t + (-1) by ring, Real.rpow_add hx,
      Real.rpow_neg_one, div_eq_mul_inv]
  rw [weight, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hx.le, hpow]
  simp only [coefficient, primeCoefficient, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  ring

private theorem primeCoefficient_abel (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    Tendsto (fun t : ℝ => ∑' p : ℕ, primeCoefficient K p * (p : ℝ) ^ (-t))
      (𝓝[>] 0)
      (𝓝 (Real.log (residueQuotient K) - (remainderSeries K 1).re)) := by
  have harg : Tendsto (fun t : ℝ => 1 + (t : ℂ)) (𝓝[>] 0) (𝓝[rightHalfPlane] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      simpa only [Complex.ofReal_zero, add_zero] using
        (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    · filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with t ht
      change 1 < (1 + (t : ℂ)).re
      simpa using ht
  have hrem : ContinuousOn (remainderSeries K) halfPlane :=
    (remainder_tsum_continuousOn K).sub (remainder_tsum_continuousOn _)
  have h1 : (1 : ℂ) ∈ halfPlane := by simp [halfPlane]
  have hsub : rightHalfPlane ⊆ halfPlane := fun s hs => (show 1 < s.re from hs).le
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (((hrem 1 h1).mono hsub).tendsto.comp harg)
  have hz := (zetaQuotient_tendsto K).comp harg
  have hnorm := hz.norm
  rw [Complex.norm_real, Real.norm_of_nonneg (residueQuotient_pos K).le] at hnorm
  refine (((Real.continuousAt_log (residueQuotient_pos K).ne').tendsto.comp hnorm).sub hr).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with t ht
  have hs : 1 < (1 + (t : ℂ)).re := by simpa using ht
  simp only [Function.comp_apply, zetaQuotient_eq_exp K hs, Complex.norm_exp, Real.log_exp,
    Complex.add_re, add_sub_cancel_right]
  have hsum : HasSum (fun n : ℕ => primeCoefficient K (n + 1) * ((n : ℝ) + 1) ^ (-t))
      ((linearSeries K (1 + (t : ℂ))).re) := by
    exact ((Complex.reCLM.hasSum (linearSeries_summable K hs).hasSum).congr_fun
      fun n => by simpa using (congrArg Complex.re (linear_term_real K n t)).symm)
  have hsum' : HasSum (fun p : ℕ => primeCoefficient K p * (p : ℝ) ^ (-t))
      ((linearSeries K (1 + (t : ℂ))).re) := by
    have h := (hasSum_nat_add_iff (f := fun p : ℕ => primeCoefficient K p * (p : ℝ) ^ (-t)) 1).1
      (by simpa only [Nat.cast_add, Nat.cast_one] using hsum)
    simpa [Finset.sum_range_one, primeCoefficient] using h
  exact hsum'.tsum_eq.symm


open MeasureTheory Set

private theorem prime_abel_upper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (-g x) x)
    (hc : ContinuousOn g (Icc a b)) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f p * Real.log p) ≤
      Real.log 4 * (f b * b + ∫ x in a..b, g x * x) := by
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
  have hθ (x : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, c p) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hder : IntegrableOn (deriv f) (Icc a b) := by
    refine hc.neg.integrableOn_Icc.congr_fun (fun x hx => (hd x hx).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c ha hab
    (fun x hx => (hd x hx).differentiableAt) hder
  simp only [hθ] at habel
  have heq : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f p * c p) =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f p * Real.log p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [c, h]
  have hgθ : IntegrableOn (fun x => g x * Chebyshev.theta x) (Ioc a b) := by
    simp only [← hθ]
    exact (integrableOn_mul_sum_Icc c ha hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hgu : IntegrableOn (fun x => Real.log 4 * (g x * x)) (Ioc a b) :=
    ((continuousOn_const.mul (hc.mul continuousOn_id)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hgθ hgu measurableSet_Ioc
    (fun x hx => by
      have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
      have h := mul_le_mul_of_nonneg_left
        (Chebyshev.theta_le_log4_mul_x (ha.trans hx'.1)) (hg x hx')
      calc
        _ ≤ g x * (Real.log 4 * x) := h
        _ = _ := by ring)
  have hrewrite : (∫ t in Ioc a b, deriv f t * Chebyshev.theta t) =
      -(∫ t in Ioc a b, g t * Chebyshev.theta t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t (Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [hrewrite, heq] at habel
  rw [integral_const_mul] at hmono
  rw [habel, intervalIntegral.integral_of_le hab]
  have hfa := mul_nonneg (hf a ⟨le_rfl, hab⟩) (Chebyshev.theta_nonneg a)
  have hfb := mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (ha.trans hab)) (hf b ⟨hab, le_rfl⟩)
  nlinarith

private theorem prime_band_upper {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      Real.log 4 * (1 + Real.log (b / a)) / Real.log a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hx (x : ℝ) (h : x ∈ Icc a b) : 0 < x := ha0.trans_le h.1
  have h := prime_abel_upper ha0.le hab (f := fun x => x⁻¹) (g := fun x => (x ^ 2)⁻¹)
    (fun x hx' => inv_nonneg.mpr (hx x hx').le) (fun x _ => by positivity)
    (fun x hx' => by simpa only [one_div] using (hasDerivAt_inv (hx x hx').ne'))
    (continuousOn_inv₀.comp (continuousOn_id.pow 2) (fun x hx' => pow_ne_zero _ (hx x hx').ne'))
  rw [inv_mul_cancel₀ hb0.ne'] at h
  have heq : (∫ x in a..b, (x ^ 2)⁻¹ * x) = Real.log (b / a) := by
    rw [← integral_inv_of_pos ha0 hb0]
    apply intervalIntegral.integral_congr
    intro x hx'
    rw [uIcc_of_le hab] at hx'
    dsimp only
    field_simp [(hx x hx').ne']
  rw [heq] at h
  apply (le_div_iff₀ (Real.log_pos ha)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun p hp => ?_).trans h
  have hpa : a < p := (Nat.floor_lt ha0.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hpa.le) (inv_nonneg.mpr hp0)

private theorem sum_prime_log_power {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ p ∈ Nat.primesBelow N, Real.log p * (p : ℝ) ^ (-(1 + t))) ≤
      Real.log 4 * (1 + (1 + t) / t) := by
  let b : ℝ := (N : ℝ) + 1
  have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hx (x : ℝ) (h : x ∈ Icc 1 b) : 0 < x := zero_lt_one.trans_le h.1
  have h := prime_abel_upper zero_le_one hb (f := fun x => x ^ (-(1 + t)))
    (g := fun x => (1 + t) * x ^ (-(1 + t) - 1))
    (fun x h => Real.rpow_nonneg (hx x h).le _)
    (fun x h => mul_nonneg (by linarith) (Real.rpow_nonneg (hx x h).le _))
    (fun x h => by simpa only [neg_mul] using
      (Real.hasDerivAt_rpow_const (p := -(1 + t)) (Or.inl (hx x h).ne')))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x h => Or.inl (hx x h).ne'))
  have hp (x : ℝ) (h : 0 < x) : x ^ (-(1 + t) - 1) * x = x ^ (-(1 + t)) := by
    rw [← Real.rpow_add_one h.ne']
    congr 1
    ring
  have hhead : b ^ (-(1 + t)) * b ≤ 1 := by
    rw [← Real.rpow_add_one (zero_lt_one.trans_le hb).ne',
      show -(1 + t) + 1 = -t by ring]
    exact Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
  have hint : (∫ x in (1 : ℝ)..b, (1 + t) * x ^ (-(1 + t) - 1) * x) ≤
      (1 + t) / t := by
    calc
      _ = ∫ x in (1 : ℝ)..b, (1 + t) * x ^ (-(1 + t)) := by
        apply intervalIntegral.integral_congr
        intro x hx'
        rw [uIcc_of_le hb] at hx'
        dsimp only
        rw [mul_assoc, hp x (hx x hx')]
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith,
          notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans_le hb)⟩)]
        simp only [show -(1 + t) + 1 = -t by ring, Real.one_rpow]
        have hnon := Real.rpow_nonneg (zero_le_one.trans hb) (-t)
        calc
          _ = (1 + t) / t * (1 - b ^ (-t)) := by field_simp; ring
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left (show 1 - b ^ (-t) ≤ 1 by linarith)
              (show 0 ≤ (1 + t) / t by positivity)
            simpa using this
  have hs : Nat.primesBelow N ⊆ (Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro p hp'
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesBelow.mp hp'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by simpa only [Nat.floor_one] using hpp.one_lt, ?_⟩, hpp⟩
    apply (Nat.le_floor_iff (zero_le_one.trans hb)).2
    dsimp [b]
    exact le_trans (Nat.cast_le.mpr hpn.le) (by linarith)
  calc
    _ = ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-(1 + t)) * Real.log p := by
      simp only [mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_natCast_nonneg _)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hhead hint) (by positivity))


open scoped Polynomial

private noncomputable def cutoffWeight (t : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-t)

private theorem cutoffWeight_mem {t : ℝ} (ht : 0 ≤ t) (p : ℕ) (hp : p.Prime) :
    cutoffWeight t p ∈ Set.Icc 0 1 :=
  ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (neg_nonpos.mpr ht)⟩

private theorem cutoffWeight_pow {t : ℝ} {p : ℕ} (hp : 0 < p) (k : ℕ) :
    cutoffWeight t p ^ k = cutoffWeight ((k : ℝ) * t) p := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [cutoffWeight, cutoffWeight, Real.rpow_def_of_pos hp', Real.rpow_def_of_pos hp',
    ← Real.exp_nat_mul]
  congr 1
  ring

private theorem cutoff_mass_upper {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (M : ℕ) :
    ∑ p ∈ Nat.primesBelow M, (p : ℝ)⁻¹ * (cutoffWeight t p * (1 - cutoffWeight t p)) ≤
      3 * Real.log 4 := by
  have hpoint (p : ℕ) (hp : p.Prime) :
      (p : ℝ)⁻¹ * (cutoffWeight t p * (1 - cutoffWeight t p)) ≤
        t * (Real.log p * (p : ℝ) ^ (-(1 + t))) := by
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hx : 1 - cutoffWeight t p ≤ t * Real.log p := by
      have h := Real.add_one_le_exp (Real.log p * (-t))
      rw [cutoffWeight, Real.rpow_def_of_pos hp0]
      linarith
    calc
      _ ≤ (p : ℝ)⁻¹ * (cutoffWeight t p * (t * Real.log p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx (cutoffWeight_mem ht.le p hp).1) (by positivity)
      _ = _ := by
        rw [cutoffWeight, show -(1 + t) = -1 + -t by ring,
          Real.rpow_add hp0, Real.rpow_neg_one]
        ring
  calc
    _ ≤ ∑ p ∈ Nat.primesBelow M, t * (Real.log p * (p : ℝ) ^ (-(1 + t))) :=
      Finset.sum_le_sum fun p hp => hpoint p (Nat.mem_primesBelow.mp hp).2
    _ ≤ t * (Real.log 4 * (1 + (1 + t) / t)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_prime_log_power ht M) ht.le
    _ = Real.log 4 * (1 + 2 * t) := by field_simp; ring
    _ ≤ _ := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

private noncomputable def ramp (a b x : ℝ) : ℝ :=
  min 1 (max 0 ((x - a) / (b - a)))

private theorem ramp_mem (a b x : ℝ) : ramp a b x ∈ Set.Icc 0 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr hab.le))]

private theorem ramp_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  have h : 1 ≤ (x - a) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
    linarith
  exact min_eq_left (h.trans (le_max_right _ _))

private theorem ramp_polynomial {a b η : ℝ} (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (hη : 0 < η) :
    ∃ Q : ℝ[X], ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |x + x * (1 - x) * Q.eval x - ramp a b x| ≤ η * (x * (1 - x)) := by
  let G : ℝ → ℝ := fun x => ramp a b x / max x a + (ramp a b x - 1) / max (1 - x) (1 - b)
  have hr : Continuous (ramp a b) := by
    unfold ramp
    fun_prop
  have hG : Continuous G := (hr.div (continuous_id.max continuous_const)
      (fun x => (ha.trans_le (le_max_right x a)).ne')).add
    ((hr.sub continuous_const).div ((continuous_const.sub continuous_id).max continuous_const)
      (fun x => ((sub_pos.mpr hb).trans_le (le_max_right (1 - x) (1 - b))).ne'))
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG.continuousOn η hη
  refine ⟨Q, fun x hx => ?_⟩
  have hleft : x * (ramp a b x / max x a) = ramp a b x := by
    by_cases h : x ≤ a
    · simp [ramp_zero hab h]
    · rw [max_eq_left (le_of_not_ge h)]
      have : x ≠ 0 := (ha.trans (lt_of_not_ge h)).ne'
      field_simp
  have hright : (1 - x) * ((ramp a b x - 1) / max (1 - x) (1 - b)) = ramp a b x - 1 := by
    by_cases h : b ≤ x
    · simp [ramp_one hab h]
    · have hxb : x < b := lt_of_not_ge h
      rw [max_eq_left (by linarith)]
      have : 1 - x ≠ 0 := (sub_pos.mpr (hxb.trans hb)).ne'
      field_simp
  have hidentity : x + x * (1 - x) * G x = ramp a b x := by
    dsimp [G]
    linear_combination (1 - x) * hleft + x * hright
  have heq : x + x * (1 - x) * Q.eval x - ramp a b x =
      x * (1 - x) * (Q.eval x - G x) := by rw [← hidentity]; ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)), mul_comm η]
  exact mul_le_mul_of_nonneg_left (hQ x hx).le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))

private theorem cutoff_summable (a : ℕ → ℝ) {C : ℝ}
    (hz : ∀ p, ¬ p.Prime → a p = 0) (ha : ∀ p, p.Prime → |a p| ≤ C / p)
    {t : ℝ} (ht : 0 < t) : Summable (fun p => a p * cutoffWeight t p) := by
  have hs := (Real.summable_nat_rpow.mpr (show -(1 + t) < -1 by linarith)).mul_left C
  refine hs.of_norm_bounded fun p => ?_
  by_cases hp : p.Prime
  · have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ cutoffWeight t p from Real.rpow_nonneg hpos.le _)]
    calc
      _ ≤ C / (p : ℝ) * cutoffWeight t p :=
        mul_le_mul_of_nonneg_right (ha p hp) (Real.rpow_nonneg hpos.le _)
      _ = _ := by
        rw [cutoffWeight, show -(1 + t) = -1 + -t by ring,
          Real.rpow_add hpos, Real.rpow_neg_one]
        ring
  · simp only [hz p hp, zero_mul, norm_zero]
    apply mul_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 := (abs_nonneg (a 2)).trans (ha 2 Nat.prime_two)
    norm_num at h2
    linarith

private noncomputable def cutoffTime (N : ℕ) : ℝ := (Real.log N)⁻¹

private theorem cutoffTime_atTop : Tendsto cutoffTime atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem cutoffTime_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cutoffTime N :=
  inv_pos.mpr (Real.log_pos (by exact_mod_cast hN))

private theorem cutoffTime_eventually_le_one : ∀ᶠ N in atTop, cutoffTime N ≤ 1 :=
  (tendsto_order.1 (cutoffTime_atTop.mono_right nhdsWithin_le_nhds)).2 1 zero_lt_one |>.mono
    (fun _ h => h.le)

private theorem scaled_cutoffTime_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N => (k : ℝ) * cutoffTime N) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using
      (cutoffTime_atTop.mono_right nhdsWithin_le_nhds).const_mul (k : ℝ)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact mul_pos (Nat.cast_pos.mpr hk) (cutoffTime_pos hN)

private theorem polynomial_correction (a : ℕ → ℝ) {C A : ℝ}
    (hz : ∀ p, ¬ p.Prime → a p = 0) (ha : ∀ p, p.Prime → |a p| ≤ C / p)
    (hAbel : Tendsto (fun t => ∑' p : ℕ, a p * cutoffWeight t p) (𝓝[>] 0) (𝓝 A))
    (Q : ℝ[X]) :
    (∀ t > 0, Summable (fun p => a p * (cutoffWeight t p * (1 - cutoffWeight t p)) *
      Q.eval (cutoffWeight t p))) ∧
    Tendsto (fun N => ∑' p : ℕ, a p * (cutoffWeight (cutoffTime N) p *
      (1 - cutoffWeight (cutoffTime N) p)) * Q.eval (cutoffWeight (cutoffTime N) p)) atTop (𝓝 0) := by
  have hs {t : ℝ} (ht : 0 < t) := cutoff_summable a hz ha ht
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hfun (t : ℝ) (p : ℕ) :
        a p * (cutoffWeight t p * (1 - cutoffWeight t p)) * (P + Q).eval (cutoffWeight t p) =
        a p * (cutoffWeight t p * (1 - cutoffWeight t p)) * P.eval (cutoffWeight t p) +
        a p * (cutoffWeight t p * (1 - cutoffWeight t p)) * Q.eval (cutoffWeight t p) := by
      rw [Polynomial.eval_add, mul_add]
    refine ⟨fun t ht => ((hP.1 t ht).add (hQ.1 t ht)).congr fun p => (hfun t p).symm, ?_⟩
    have hlim := hP.2.add hQ.2
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [hfun, (hP.1 _ (cutoffTime_pos hN)).tsum_add (hQ.1 _ (cutoffTime_pos hN))]
  | monomial k c =>
    have hfun (t : ℝ) (p : ℕ) :
        a p * (cutoffWeight t p * (1 - cutoffWeight t p)) *
            (Polynomial.monomial k c).eval (cutoffWeight t p) =
          c * (a p * cutoffWeight ((k + 1 : ℕ) * t) p -
            a p * cutoffWeight ((k + 2 : ℕ) * t) p) := by
      by_cases hp : p.Prime
      · rw [Polynomial.eval_monomial, ← cutoffWeight_pow hp.pos (k + 1),
          ← cutoffWeight_pow hp.pos (k + 2), pow_succ _ (k + 1), pow_succ _ k]
        ring
      · simp [hz p hp]
    have hs₁ (t : ℝ) (ht : 0 < t) : Summable (fun p : ℕ => a p *
        cutoffWeight ((k + 1 : ℕ) * t) p) := hs (by positivity)
    have hs₂ (t : ℝ) (ht : 0 < t) : Summable (fun p : ℕ => a p *
        cutoffWeight ((k + 2 : ℕ) * t) p) := hs (by positivity)
    refine ⟨fun t ht => (((hs₁ t ht).sub (hs₂ t ht)).mul_left c).congr
      fun p => (hfun t p).symm, ?_⟩
    have hlim := ((hAbel.comp (scaled_cutoffTime_atTop (k + 1) (by omega))).sub
      (hAbel.comp (scaled_cutoffTime_atTop (k + 2) (by omega)))).const_mul c
    simp only [sub_self, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_apply, hfun, tsum_mul_left,
      (hs₁ _ (cutoffTime_pos hN)).tsum_sub (hs₂ _ (cutoffTime_pos hN))]

private theorem cutoff_band {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (∑ p ∈ (Nat.primesBelow M).filter
      (fun p => N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 + δ)), (p : ℝ)⁻¹) ≤
      Real.log 4 * (cutoffTime N + δ) := by
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hb : (N : ℝ) ≤ (N : ℝ) ^ (1 + δ) := by
    calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have hsubset : (Nat.primesBelow M).filter
      (fun p => N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 + δ)) ⊆
      (Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) ^ (1 + δ)⌋₊).filter Nat.Prime := by
    intro p hp
    have hi := (Finset.mem_filter.mp hp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
      (Nat.mem_primesBelow.mp hi.1).2⟩
    · simpa only [Nat.floor_natCast] using hi.2.1
    · exact (Nat.le_floor_iff (hN0.le.trans hb)).mpr hi.2.2
  calc
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans (prime_band_upper hN1 hb)
    _ = _ := by
      rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' hN0.ne',
        Real.log_rpow hN0, cutoffTime]
      field_simp [(Real.log_pos hN1).ne']
      <;> ring

private theorem cutoff_ramp_error {δ : ℝ} (hδ : 0 < δ) {N p : ℕ}
    (hN : 2 ≤ N) (hp : p.Prime) :
    |(if p ≤ N then 1 else 0) -
        ramp (Real.exp (-(1 + δ))) (Real.exp (-1)) (cutoffWeight (cutoffTime N) p)| ≤
      if N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 + δ) then 1 else 0 := by
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hN1
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hab : Real.exp (-(1 + δ)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  have hx : cutoffWeight (cutoffTime N) p = Real.exp (-(Real.log p / Real.log N)) := by
    rw [cutoffWeight, cutoffTime, Real.rpow_def_of_pos hp0, div_eq_mul_inv]
    congr 1
    ring
  by_cases h : p ≤ N
  · have hw : Real.exp (-1) ≤ cutoffWeight (cutoffTime N) p := by
      rw [hx, Real.exp_le_exp]
      have hl := Real.log_le_log hp0 (by exact_mod_cast h : (p : ℝ) ≤ N)
      have hd : Real.log p / Real.log N ≤ 1 := (div_le_iff₀ hlog).mpr (by simpa using hl)
      linarith
    rw [if_pos h, if_neg (fun hh => (not_lt_of_ge h) hh.1), ramp_one hab hw, sub_self, abs_zero]
  · have hpn := Nat.lt_of_not_ge h
    by_cases hb : (p : ℝ) ≤ (N : ℝ) ^ (1 + δ)
    · have hr0 : 0 ≤ ramp (Real.exp (-(1 + δ))) (Real.exp (-1))
          (cutoffWeight (cutoffTime N) p) := le_min zero_le_one (le_max_left _ _)
      have hr1 : ramp (Real.exp (-(1 + δ))) (Real.exp (-1))
          (cutoffWeight (cutoffTime N) p) ≤ 1 := min_le_left _ _
      rwa [if_neg h, if_pos ⟨hpn, hb⟩, zero_sub, abs_neg, abs_of_nonneg hr0]
    · have hw : cutoffWeight (cutoffTime N) p ≤ Real.exp (-(1 + δ)) := by
        rw [hx, Real.exp_le_exp]
        have hN0 := zero_lt_one.trans hN1
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) (le_of_not_ge hb)
        rw [Real.log_rpow hN0] at hl
        have hd : 1 + δ ≤ Real.log p / Real.log N := (le_div_iff₀ hlog).mpr hl
        linarith
      rw [if_neg h, if_neg (fun hh => hb hh.2), ramp_zero hab hw, sub_self, abs_zero]

private theorem prime_abel_to_ordered (a : ℕ → ℝ) {C A : ℝ}
    (hC : 0 < C) (hz : ∀ p, ¬ p.Prime → a p = 0) (ha : ∀ p, p.Prime → |a p| ≤ C / p)
    (hAbel : Tendsto (fun t => ∑' p : ℕ, a p * cutoffWeight t p) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun N => ∑ p ∈ Finset.range (N + 1), a p) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ := ε / (16 * C * Real.log 4)
  let η := ε / (24 * C * Real.log 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hab : Real.exp (-(1 + δ)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨Q, hQ⟩ := ramp_polynomial (Real.exp_pos (-(1 + δ))) 
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)) hab hη
  let P (N p : ℕ) : ℝ :=
    let x := cutoffWeight (cutoffTime N) p
    x + x * (1 - x) * Q.eval x
  have hcorr := polynomial_correction a hz ha hAbel Q
  have hs (N : ℕ) (hN : 2 ≤ N) : Summable (fun p => a p * P N p) := by
    refine ((cutoff_summable a hz ha (cutoffTime_pos hN)).add
      (hcorr.1 _ (cutoffTime_pos hN))).congr fun p => ?_
    dsimp [P]
    ring
  have hP : Tendsto (fun N => ∑' p, a p * P N p) atTop (𝓝 A) := by
    have h := (hAbel.comp cutoffTime_atTop).add hcorr.2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_apply]
    rw [← (cutoff_summable a hz ha (cutoffTime_pos hN)).tsum_add (hcorr.1 _ (cutoffTime_pos hN))]
    congr 1
    funext p
    dsimp [P]
    ring
  have htδ : ∀ᶠ N in atTop, cutoffTime N < δ :=
    (tendsto_order.1 (cutoffTime_atTop.mono_right nhdsWithin_le_nhds)).2 δ hδ
  filter_upwards [eventually_ge_atTop 2, cutoffTime_eventually_le_one, htδ,
    (Metric.tendsto_nhds.mp hP) (ε / 2) (by positivity)] with N hN htone htδN hclose
  let H (p : ℕ) : ℝ := if p ≤ N then 1 else 0
  let B (p : ℕ) : ℝ := if N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 + δ) then 1 else 0
  let W (p : ℕ) : ℝ := cutoffWeight (cutoffTime N) p * (1 - cutoffWeight (cutoffTime N) p)
  have hx (p : ℕ) (hp : p.Prime) : cutoffWeight (cutoffTime N) p ∈ Icc (0 : ℝ) 1 :=
    cutoffWeight_mem (cutoffTime_pos hN).le p hp
  have hpoint (p : ℕ) (hp : p.Prime) :
      |a p * H p - a p * P N p| ≤ C * ((p : ℝ)⁻¹ * B p + η * ((p : ℝ)⁻¹ * W p)) := by
    have h := (abs_sub_le (H p) (ramp (Real.exp (-(1 + δ))) (Real.exp (-1))
      (cutoffWeight (cutoffTime N) p)) (P N p)).trans
      (add_le_add (cutoff_ramp_error hδ hN hp)
        (by simpa only [abs_sub_comm, P, W] using hQ _ (hx p hp)))
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ C / (p : ℝ) * (B p + η * W p) :=
        mul_le_mul (ha p hp) h (abs_nonneg _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hunif (M : ℕ) :
      |(∑ p ∈ Finset.range M, (a p * H p - a p * P N p))| ≤ ε / 2 := by
    have hfilter : (Finset.range M).filter Nat.Prime = Nat.primesBelow M := by
      ext p
      simp [Nat.mem_primesBelow]
    have heq : ∑ p ∈ Finset.range M, (if p.Prime then a p * H p - a p * P N p else 0) =
        ∑ p ∈ Finset.range M, (a p * H p - a p * P N p) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [hp, hz]
    rw [← heq, ← Finset.sum_filter, hfilter]
    have hband : ∑ p ∈ Nat.primesBelow M, (p : ℝ)⁻¹ * B p ≤
        Real.log 4 * (cutoffTime N + δ) := by
      simpa only [Finset.sum_filter, B, mul_ite, mul_one, mul_zero] using cutoff_band hδ.le hN M
    calc
      _ ≤ ∑ p ∈ Nat.primesBelow M, |a p * H p - a p * P N p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Nat.primesBelow M, C * ((p : ℝ)⁻¹ * B p + η * ((p : ℝ)⁻¹ * W p)) :=
        Finset.sum_le_sum (fun p hp => hpoint p (Nat.mem_primesBelow.mp hp).2)
      _ ≤ C * (Real.log 4 * (cutoffTime N + δ) + η * (3 * Real.log 4)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add hband
          (mul_le_mul_of_nonneg_left (cutoff_mass_upper (cutoffTime_pos hN) htone M) hη.le)) hC.le
      _ ≤ C * (Real.log 4 * (δ + δ) + η * (3 * Real.log 4)) := by gcongr
      _ ≤ ε / 2 := by
        dsimp [δ, η]
        field_simp
        nlinarith [mul_pos hC hlog]
  have hH : Tendsto (fun M => ∑ p ∈ Finset.range M, a p * H p) atTop
      (𝓝 (∑ p ∈ Finset.range (N + 1), a p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    have hfilter : (Finset.range M).filter (fun p => p ≤ N) = Finset.range (N + 1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [H, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter]
  have hd := (hH.sub (hs N hN).hasSum.tendsto_sum_nat).abs
  have hdist := le_of_tendsto hd (Filter.Eventually.of_forall fun M => by
    rw [← Finset.sum_sub_distrib]
    exact hunif M)
  rw [Real.dist_eq] at hclose ⊢
  exact (abs_sub_le _ (∑' p, a p * P N p) _).trans_lt (by linarith)

private theorem primeCoefficient_zero (K : Type*) [Field K] [NumberField K] (p : ℕ)
    (hp : ¬ p.Prime) : primeCoefficient K p = 0 := by
  simp [primeCoefficient, degreeOne, hp]

private theorem primeCoefficient_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ p, p.Prime → |primeCoefficient K p| ≤ C / p := by
  let C : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) +
    (Module.finrank ℤ (𝓞 (maximalRealSubfield K)) : ℝ) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p hp
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [primeCoefficient, abs_div, abs_of_pos hp0]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hp0.le
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  have h₁ : (degreeOne K p : ℝ) ≤ (Module.finrank ℤ (𝓞 K) : ℝ) :=
    by exact_mod_cast degreeOne_bound K p
  have h₂ : (degreeOne (maximalRealSubfield K) p : ℝ) ≤
      (Module.finrank ℤ (𝓞 (maximalRealSubfield K)) : ℝ) :=
    by exact_mod_cast degreeOne_bound (maximalRealSubfield K) p
  dsimp [C]
  linarith

private theorem weight_one (x : ℝ) : weight x 1 = (x⁻¹ : ℝ) := by
  rw [weight, Complex.cpow_neg, Complex.cpow_one, Complex.ofReal_inv]

private theorem remainder_one_im (F : Type*) [Field F] [NumberField F] (p : ℕ) :
    (remainder F p 1).im = 0 := by
  by_cases hp : p.Prime
  · have hlog (P : Ideal (𝓞 F)) (hP : P ∈ primesAt F p) :
        (-Complex.log (1 - weight (Ideal.absNorm P : ℝ) 1)).im = 0 := by
      rw [weight_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log]
      · simp
      · have hx : (2 : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast norm_two_le F hp hP
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    rw [remainder, Complex.sub_im, logFactor, if_pos hp, Complex.im_sum]
    have hmul : ((degreeOne F p : ℂ) * weight (p : ℝ) 1).im = 0 := by
      rw [weight_one]
      simp
    rw [hmul, sub_zero]
    exact Finset.sum_eq_zero hlog
  · simp [remainder, logFactor, degreeOne, hp]

private theorem remainder_tsum_one_im (F : Type*) [Field F] [NumberField F] :
    (∑' n : ℕ, remainder F (n + 1) 1).im = 0 := by
  have h1 : (1 : ℂ) ∈ halfPlane := by simp [halfPlane]
  have h := Complex.continuous_im.continuousAt.tendsto.comp ((remainder_uniform F).tendsto_at h1)
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr fun N => ?_
  simp only [Function.comp_apply, Complex.im_sum, remainder_one_im, Finset.sum_const_zero]

private theorem remainderSeries_one_im (K : Type*) [Field K] [NumberField K] :
    (remainderSeries K 1).im = 0 := by
  rw [remainderSeries, Complex.sub_im, remainder_tsum_one_im, remainder_tsum_one_im, sub_self]

private theorem endpoint_tendsto (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    Tendsto (partialEulerProduct K 1) atTop (𝓝 (residueQuotient K : ℂ)) := by
  obtain ⟨C, hC, ha⟩ := primeCoefficient_bound K
  have h := prime_abel_to_ordered (primeCoefficient K) hC (primeCoefficient_zero K) ha
    (primeCoefficient_abel K)
  have hlin : Tendsto (fun N => ∑ n ∈ Finset.range N, weight ((n : ℝ) + 1) 1 * coefficient K n)
      atTop (𝓝 ((Real.log (residueQuotient K) - (remainderSeries K 1).re : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr ?_
    intro N
    simp only [Function.comp_apply, Finset.sum_range_succ', primeCoefficient_zero K 0
      Nat.not_prime_zero, add_zero, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    simpa only [Complex.ofReal_zero, add_zero, neg_zero, Real.rpow_zero, mul_one] using
      (linear_term_real K n 0).symm
  have h1 : (1 : ℂ) ∈ halfPlane := by simp [halfPlane]
  have h := (hlin.add ((remainder_uniform K).tendsto_at h1)).sub
    ((remainder_uniform (maximalRealSubfield K)).tendsto_at h1)
  rw [add_sub_assoc] at h
  change Tendsto _ (atTop : Filter ℕ) (𝓝
    (((Real.log (residueQuotient K) - (remainderSeries K 1).re : ℝ) : ℂ) +
      remainderSeries K 1)) at h
  have heq : ((Real.log (residueQuotient K) - (remainderSeries K 1).re : ℝ) : ℂ) +
      remainderSeries K 1 = (Real.log (residueQuotient K) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [remainderSeries_one_im]
  rw [heq] at h
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp h
  rw [← Complex.ofReal_exp, Real.exp_log (residueQuotient_pos K)] at hexp
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hexp.congr ?_
  intro N
  rw [partial_eq_exp K N h1, sum_logFactors]
  rfl

end OMA.Mo275808

theorem OMA.solution : type_of% @OMA.S_mo_275808.main := by
  intro K _ _ _ _ _
  exact ⟨OMA.Mo275808.zetaQuotient K, (OMA.Mo275808.residueQuotient K : ℂ),
    OMA.Mo275808.endpoint_tendsto K, fun s hs => OMA.Mo275808.partial_tendsto_quotient K hs,
    OMA.Mo275808.zetaQuotient_tendsto K⟩
