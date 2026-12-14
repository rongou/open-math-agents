import OMAStatements.S_mo_314704
import Mathlib.Topology.Sheaves.Flasque

/-
Crux. For every universe u, every field k : Type u, every m : ℕ, every
Hausdorff second-countable space X : Type u charted on HalfSpaceModel (m + 1),
and every x in its boundary B, the following local comparison holds. Write
U = X ∖ B, i : U → X for the inclusion, F for the degree-(m + 1) orientation
sheaf of U, and Q for the quotient of the sheafified relative singular chain
complex of X by the sheafified relative singular chains supported in B.
The morphism H_(m+1)(Q) → i_* F induced by excision on the interior is an
isomorphism on the stalk at x. The higher-degree condition is that for every
q : ℕ with q > 0 the filtered colimit over open V containing x of H^q of the
sections on V ∩ U of an injective resolution of F is zero.
-/

universe u

open scoped BigOperators
open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def faceMean {ι : Type*} (v : ι → E) (s : Finset ι) : E :=
  (s.card : ℝ)⁻¹ • ∑ x ∈ s, v x

private lemma faceMean_mem_convexHull {ι : Type*} (v : ι → E) {s : Finset ι}
    (hs : s.Nonempty) : faceMean v s ∈ convexHull ℝ (range v) := by
  rw [faceMean, ← show s.centerMass (fun _ => (1 : ℝ)) v =
    (s.card : ℝ)⁻¹ • ∑ x ∈ s, v x by simp [Finset.centerMass]]
  apply Finset.centerMass_mem_convexHull
  · intro i hi
    exact zero_le_one
  · simpa using (show (0 : ℝ) < s.card by exact_mod_cast hs.card_pos)
  · exact fun i _ => mem_range_self i

private lemma faceMean_sdiff_sub {ι : Type*} [DecidableEq ι] (v : ι → E)
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t) (hu : (t \ s).Nonempty) :
    faceMean v t - faceMean v s =
      ((t \ s).card / (t.card : ℝ)) • (faceMean v (t \ s) - faceMean v s) := by
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast (hs.mono hst).card_ne_zero
  have hu' : ((t \ s).card : ℝ) ≠ 0 := by exact_mod_cast hu.card_ne_zero
  have hcard : ((t \ s).card : ℝ) + s.card = t.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have hcoeff : (t.card : ℝ)⁻¹ - (s.card : ℝ)⁻¹ =
      -((t \ s).card / (t.card : ℝ) * (s.card : ℝ)⁻¹) := by
    field_simp
    linarith
  have hcoeff' : ((t \ s).card / (t.card : ℝ)) * ((t \ s).card : ℝ)⁻¹ =
      (t.card : ℝ)⁻¹ := by field_simp
  simp only [faceMean, smul_sub, smul_smul, hcoeff']
  rw [← Finset.sum_sdiff hst (f := v), smul_add, add_sub_assoc, ← sub_smul, hcoeff, neg_smul]
  rw [← sub_eq_add_neg]

private lemma dist_faceMean_le {N : ℕ} (v : Fin (N + 1) → E) {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (v i) (v j) ≤ D) {s t : Finset (Fin (N + 1))}
    (hs : s.Nonempty) (hst : s ⊆ t) :
    dist (faceMean v s) (faceMean v t) ≤ (N / ((N : ℝ) + 1)) * D := by
  have hN : (0 : ℝ) ≤ N / ((N : ℝ) + 1) := by positivity
  by_cases heq : s = t
  · subst t
    simpa using mul_nonneg hN hD
  have hu : (t \ s).Nonempty := Finset.sdiff_nonempty.mpr fun hts =>
    heq (Finset.Subset.antisymm hst hts)
  have hd : dist (faceMean v (t \ s)) (faceMean v s) ≤ D := by
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := convexHull_exists_dist_ge2
      (faceMean_mem_convexHull v hu) (faceMean_mem_convexHull v hs)
    exact hij.trans (hdist i j)
  have hcoeff : ((t \ s).card / (t.card : ℝ)) ≤ N / ((N : ℝ) + 1) := by
    have ht : (0 : ℝ) < t.card := by exact_mod_cast (hs.mono hst).card_pos
    have htmax : (t.card : ℝ) ≤ N + 1 := by
      exact_mod_cast (show t.card ≤ N + 1 by simpa using Finset.card_le_univ t)
    have hsone : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have hc : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    apply (div_le_div_iff₀ ht (by positivity)).2
    nlinarith
  rw [dist_comm, dist_eq_norm_sub, faceMean_sdiff_sub v hs hst hu, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm_sub]
  exact mul_le_mul hcoeff hd dist_nonneg hN

private lemma barycentric_child_bound {N : ℕ} (v : Fin (N + 1) → E) {D : ℝ}
    (hD : 0 ≤ D) (hdist : ∀ i j, dist (v i) (v j) ≤ D)
    (s : Fin (N + 1) → Finset (Fin (N + 1))) (hs : ∀ i, (s i).Nonempty)
    (hmono : ∀ i j, s i ⊆ s j ∨ s j ⊆ s i) (i j : Fin (N + 1)) :
    dist (faceMean v (s i)) (faceMean v (s j)) ≤ (N / ((N : ℝ) + 1)) * D := by
  rcases hmono i j with h | h
  · exact dist_faceMean_le v hD hdist (hs i) h
  · rw [dist_comm]
    exact dist_faceMean_le v hD hdist (hs j) h

private inductive BarycentricRefinement {N : ℕ} (v : Fin (N + 1) → E) :
    ℕ → (Fin (N + 1) → E) → Prop
  | root : BarycentricRefinement v 0 v
  | child {m w} : BarycentricRefinement v m w →
      (s : Fin (N + 1) → Finset (Fin (N + 1))) →
      (∀ i, (s i).Nonempty) → (∀ i j, s i ⊆ s j ∨ s j ⊆ s i) →
      BarycentricRefinement v (m + 1) (fun i => faceMean w (s i))

private lemma refinement_bound {N m : ℕ} {v w : Fin (N + 1) → E}
    (h : BarycentricRefinement v m w) {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (v i) (v j) ≤ D) (i j : Fin (N + 1)) :
    dist (w i) (w j) ≤ (N / ((N : ℝ) + 1)) ^ m * D := by
  induction h generalizing i j with
  | root => simpa using hdist i j
  | @child m w h s hs hmono ih =>
    rw [pow_succ', mul_assoc]
    exact barycentric_child_bound w (by positivity) ih s hs hmono i j

private lemma refinement_convexHull_subset {N m : ℕ} {v w : Fin (N + 1) → E}
    (h : BarycentricRefinement v m w) :
    convexHull ℝ (range w) ⊆ convexHull ℝ (range v) := by
  induction h with
  | root => exact Subset.rfl
  | @child m w h s hs hmono ih =>
    refine (convexHull_min ?_ (convex_convexHull ℝ (range w))).trans ih
    rintro _ ⟨i, rfl⟩
    exact faceMean_mem_convexHull w (hs i)

private lemma refinement_subordinate {N : ℕ} (v : Fin (N + 1) → E)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hv : ∀ i, v i ∈ K)
    {ι : Type*} (W : ι → Set E) (hW : ∀ a, IsOpen (W a)) (hcover : K ⊆ ⋃ a, W a) :
    ∃ m, ∀ l ≥ m, ∀ w, BarycentricRefinement v l w →
      ∃ a, convexHull ℝ (range w) ⊆ W a := by
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric hK hW hcover
  let D := Metric.diam (range v)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdist (i j : Fin (N + 1)) : dist (v i) (v j) ≤ D :=
    Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded (mem_range_self i) (mem_range_self j)
  have hq : (N / ((N : ℝ) + 1)) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have ht : Filter.Tendsto (fun l : ℕ => (N / ((N : ℝ) + 1)) ^ l * D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const D
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨m, fun l hl w hw => ?_⟩
  have hw₀ : w 0 ∈ K :=
    ((refinement_convexHull_subset hw).trans (convexHull_min (range_subset_iff.mpr hv) hconv))
      (subset_convexHull ℝ (range w) (mem_range_self 0))
  obtain ⟨a, ha⟩ := hballs (w 0) hw₀
  refine ⟨a, fun x hx => ha ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := convexHull_exists_dist_ge hx (w 0)
  exact Metric.mem_ball.mpr ((hi.trans (refinement_bound hw hD hdist i 0)).trans_lt (hm l hl))


private lemma faceMean_map {ι κ : Type*} (v : κ → E) (f : ι ↪ κ) (s : Finset ι) :
    faceMean v (s.map f) = faceMean (v ∘ f) s := by
  simp [faceMean, Finset.sum_map]

private inductive SubdivisionTerm :
    ∀ n : ℕ, (Fin (n + 1) → E) → (Fin (n + 1) → E) → Prop
  | vertex (v : Fin 1 → E) : SubdivisionTerm 0 v v
  | cone {n : ℕ} (v : Fin (n + 2) → E) (i : Fin (n + 2)) {w : Fin (n + 1) → E}
      (h : SubdivisionTerm n (v ∘ i.succAbove) w) :
      SubdivisionTerm (n + 1) v (Fin.cons (faceMean v Finset.univ) w)

private lemma subdivisionTerm_nested {n : ℕ} {v w : Fin (n + 1) → E}
    (h : SubdivisionTerm n v w) :
    ∃ s : Fin (n + 1) → Finset (Fin (n + 1)),
      (∀ i, (s i).Nonempty) ∧ Antitone s ∧ w = fun i => faceMean v (s i) := by
  induction h with
  | vertex v =>
    refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
    · intro i j _
      have he : j = i := Fin.ext (by omega)
      rw [he]
    · funext i
      simp [faceMean]
  | @cone n v i w h ih =>
    obtain ⟨s, hs, hsmono, rfl⟩ := ih
    let f : Fin (n + 1) ↪ Fin (n + 2) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    let t : Fin (n + 2) → Finset (Fin (n + 2)) :=
      Fin.cons Finset.univ (fun j => (s j).map f)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact Finset.univ_nonempty
      · exact (hs k).map
    · intro j k
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun _ => Finset.subset_univ _
      · refine Fin.cases ?_ (fun k' => ?_) k
        · intro hle
          exact (not_le_of_gt (show (0 : Fin (n + 2)) < j'.succ by exact Nat.succ_pos _) hle).elim
        · intro hle
          exact Finset.map_subset_map.mpr (hsmono (Fin.succ_le_succ_iff.mp hle))
    · funext j
      refine Fin.cases rfl (fun k => ?_) j
      change faceMean (v ∘ i.succAbove) (s k) = faceMean v ((s k).map f)
      exact (faceMean_map v f (s k)).symm

end

open scoped Simplicial
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicTopology
open OMA.S_mo_314704

section

private abbrev tupleSSet (X : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → X
  map f := TypeCat.ofHom fun v i => v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma tupleSSet_δ (X : Type u) {n : ℕ} (i : Fin (n + 2))
    (v : Fin (n + 2) → X) :
    (tupleSSet X).δ i v = v ∘ i.succAbove := rfl

private def tupleSSetMap {X Y : Type u} (f : X → Y) : tupleSSet X ⟶ tupleSSet Y where
  app _ := TypeCat.ofHom fun v => f ∘ v
  naturality _ _ _ := rfl

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def affineEvaluation {ι : Type*} [Fintype ι] (v : ι → E)
    (x : stdSimplex ℝ ι) : E :=
  ∑ i, x i • v i

private lemma affineEvaluation_mem {ι : Type*} [Fintype ι] {v : ι → E}
    (x : stdSimplex ℝ ι) {K : Set E} (hK : Convex ℝ K) (hv : ∀ i, v i ∈ K) :
    affineEvaluation v x ∈ K :=
  hK.sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => hv i)

private lemma affineEvaluation_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (v : κ → E) (x : stdSimplex ℝ ι) :
    affineEvaluation v (stdSimplex.map f x) = affineEvaluation (v ∘ f) x := by
  classical
  simp only [affineEvaluation, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_smul, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => x i • v (f i))]
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

private noncomputable def affineSimplex {K : Set E} (hK : Convex ℝ K)
    {n : SimplexCategory} (v : Fin (n.len + 1) → K) :
    SimplexCategory.toTop.{u}.obj n ⟶ TopCat.of K :=
  TopCat.ofHom ⟨fun x => ⟨affineEvaluation (fun i => (v i : E)) x.down,
    affineEvaluation_mem _ hK (fun i => (v i).2)⟩, by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_uliftDown).smul
        continuous_const⟩

private lemma affineSimplex_map {K : Set E} (hK : Convex ℝ K)
    {m n : SimplexCategory} (f : m ⟶ n) (v : Fin (n.len + 1) → K) :
    SimplexCategory.toTop.map f ≫ affineSimplex hK v =
      affineSimplex hK (v ∘ f.toOrderHom) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact affineEvaluation_map f.toOrderHom _ x.down

private noncomputable def affineSingular {K : Set E} (hK : Convex ℝ K) :
    tupleSSet K ⟶ TopCat.toSSet.obj (TopCat.of K) where
  app n := TypeCat.ofHom fun v => ULift.up (affineSimplex hK (n := n.unop) v)
  naturality m n f := by
    ext v
    apply ULift.ext
    exact (affineSimplex_map hK f.unop v).symm

end

section

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C]

private noncomputable abbrev tupleChains (R : C) (X : Type u) :=
  (tupleSSet X).chainComplex R

private noncomputable def tupleCone (R : C) {X : Type u} (a : X) (n : ℕ) :
    (tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1) :=
  ((tupleSSet X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun v => (tupleSSet X).ιChainComplex (Fin.cons a v))

private lemma ι_tupleCone {R : C} {X : Type u} (a : X) {n : ℕ}
    (v : Fin (n + 1) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleCone R a n =
      (tupleSSet X).ιChainComplex (R := R) (Fin.cons a v) := by
  exact ((tupleSSet X).isColimitChainComplexXCofan R n).fac _ ⟨v⟩

private lemma ι_tuple_d {R : C} {X : Type u} {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex (R := R) v ≫ (tupleChains R X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (tupleSSet X).ιChainComplex (v ∘ i.succAbove) :=
  SSet.ιChainComplex_d (tupleSSet X) R v

private noncomputable def tupleAugmentation (R : C) (X : Type u) :
    (tupleChains R X).X 0 ⟶ R :=
  ((tupleSSet X).isColimitChainComplexXCofan R 0).desc (Cofan.mk _ fun _ => 𝟙 R)

private lemma ι_tupleAugmentation {R : C} {X : Type u} (v : Fin 1 → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleAugmentation R X = 𝟙 R :=
  ((tupleSSet X).isColimitChainComplexXCofan R 0).fac _ ⟨v⟩

private lemma tupleBoundaryAugmentation (R : C) (X : Type u) :
    (tupleChains R X).d 1 0 ≫ tupleAugmentation R X = 0 := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [← Category.assoc, ι_tuple_d (n := 0), Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, ι_tupleAugmentation]
  rw [Fin.sum_univ_two]
  norm_num

private lemma tupleCone_zero (R : C) {X : Type u} (a : X) :
    tupleCone R a 0 ≫ (tupleChains R X).d 1 0 =
      𝟙 _ - tupleAugmentation R X ≫ (tupleSSet X).ιChainComplex (fun _ => a) := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [← Category.assoc, ι_tupleCone, ι_tuple_d]
  have h₁ : Fin.cons a v ∘ (0 : Fin 2).succAbove = v := by
    funext i
    simp
  have h₂ : Fin.cons a v ∘ (1 : Fin 2).succAbove = fun _ => a := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two, h₁, h₂, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, ι_tupleAugmentation, Category.id_comp]
  norm_num [sub_eq_add_neg]

private lemma tupleCone_succ (R : C) {X : Type u} (a : X) (n : ℕ) :
    tupleCone R a (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) =
      𝟙 _ - (tupleChains R X).d (n + 1) n ≫ tupleCone R a n := by
  apply SSet.chainComplex_hom_ext
  intro v
  have h₁ : Fin.cons a v ∘ (0 : Fin (n + 3)).succAbove = v := by
    funext i
    simp
  rw [← Category.assoc, ι_tupleCone, ι_tuple_d, Fin.sum_univ_succ, h₁,
    Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ι_tuple_d]
  simp_rw [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_tupleCone]
  simp_rw [Fin.cons_comp_succ_succAbove]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ' (-1 : ℤ),
    neg_one_mul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl


private noncomputable def tupleSubdivisionF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) :
    (n : ℕ) → ((tupleChains R X).X n ⟶ (tupleChains R X).X n) :=
  Nat.rec (motive := fun n => (tupleChains R X).X n ⟶ (tupleChains R X).X n)
    (𝟙 _) (fun n sd =>
      ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).desc
        (Cofan.mk _ fun v =>
          (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d (n + 1) n ≫
          sd ≫ tupleCone R (b (n + 1) v) n))

private lemma ι_tupleSubdivisionF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleSubdivisionF R b (n + 1) =
      (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d (n + 1) n ≫
        tupleSubdivisionF R b n ≫ tupleCone R (b (n + 1) v) n :=
  ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).fac _ ⟨v⟩

private lemma tupleSubdivisionF_comm {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (n : ℕ) :
    tupleSubdivisionF R b (n + 1) ≫ (tupleChains R X).d (n + 1) n =
      (tupleChains R X).d (n + 1) n ≫ tupleSubdivisionF R b n := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF]
    have hzero : tupleSubdivisionF R b 0 = 𝟙 _ := rfl
    simp only [hzero, Category.id_comp, Category.comp_id, Category.assoc]
    change (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d 1 0 ≫
        tupleCone R (b 1 v) 0 ≫ (tupleChains R X).d 1 0 =
      (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d 1 0
    rw [tupleCone_zero, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      tupleBoundaryAugmentation, zero_comp, sub_zero]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF]
    simp only [Category.assoc, tupleCone_succ, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionF R b (n + 1)), ih]
    simp [Category.assoc, ← Category.assoc ((tupleChains R X).d (n + 2) (n + 1))]

private noncomputable def tupleSubdivision {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) :
    tupleChains R X ⟶ tupleChains R X where
  f := tupleSubdivisionF R b
  comm' i j h := by
    change j + 1 = i at h
    subst i
    exact tupleSubdivisionF_comm R b j

private noncomputable abbrev tupleMap (R : C) {X Y : Type u} (f : X → Y) :
    tupleChains R X ⟶ tupleChains R Y :=
  SSet.chainComplexMap (tupleSSetMap f) R

private lemma ι_tupleMap_f (R : C) {X Y : Type u} (f : X → Y) {n : ℕ}
    (v : Fin (n + 1) → X) :
    (tupleSSet X).ιChainComplex v ≫ (tupleMap R f).f n =
      (tupleSSet Y).ιChainComplex (f ∘ v) :=
  SSet.ι_chainComplexMap_f (tupleSSet X) (tupleSSet Y) (tupleSSetMap f) R v

private lemma tupleCone_natural (R : C) {X Y : Type u} (f : X → Y) (a : X) (n : ℕ) :
    tupleCone R a n ≫ (tupleMap R f).f (n + 1) =
      (tupleMap R f).f n ≫ tupleCone R (f a) n := by
  apply SSet.chainComplex_hom_ext
  intro v
  simp only [← Category.assoc, ι_tupleCone, ι_tupleMap_f, Fin.comp_cons]

private lemma tupleSubdivisionF_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionF R bX n ≫ (tupleMap R f).f n =
      (tupleMap R f).f n ≫ tupleSubdivisionF R bY n := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (tupleMap R f).f 0 = (tupleMap R f).f 0 ≫ 𝟙 _
    simp
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF, ← Category.assoc _ ((tupleMap R f).f _),
      ι_tupleMap_f, ι_tupleSubdivisionF]
    simp only [Category.assoc]
    rw [tupleCone_natural, hf, ← Category.assoc (tupleSubdivisionF R bX n), ih,
      Category.assoc ((tupleMap R f).f n),
      ← (tupleMap R f).comm_assoc, ← Category.assoc, ι_tupleMap_f]

private theorem tupleSubdivision_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v)) :
    tupleSubdivision R bX ≫ tupleMap R f = tupleMap R f ≫ tupleSubdivision R bY := by
  ext n : 1
  exact tupleSubdivisionF_natural R f bX bY hf n


private noncomputable def tupleNullHomF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X) :
    (n : ℕ) → ((tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1)) :=
  Nat.rec (motive := fun n => (tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1))
    0 (fun n h =>
      ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).desc
        (Cofan.mk _ fun v =>
          (tupleSSet X).ιChainComplex v ≫
            (e.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ h) ≫
              tupleCone R (b (n + 1) v) (n + 1)))

private lemma ι_tupleNullHomF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleNullHomF R b e (n + 1) =
      (tupleSSet X).ιChainComplex v ≫
        (e.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n) ≫
          tupleCone R (b (n + 1) v) (n + 1) :=
  ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).fac _ ⟨v⟩

private lemma tupleNullHomF_step {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (n : ℕ) (h : (tupleChains R X).d (n + 1) n ≫ e.f n =
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n ≫
        (tupleChains R X).d (n + 1) n) :
    tupleNullHomF R b e (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) +
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n = e.f (n + 1) := by
  let K := tupleChains R X
  let r := e.f (n + 1) - K.d (n + 1) n ≫ tupleNullHomF R b e n
  have hr : r ≫ K.d (n + 1) n = 0 := by
    dsimp only [r]
    rw [Preadditive.sub_comp, Category.assoc, e.comm, h, sub_self]
  have heq : tupleNullHomF R b e (n + 1) ≫ K.d (n + 2) (n + 1) = r := by
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleNullHomF]
    change ((tupleSSet X).ιChainComplex v ≫ r ≫ tupleCone R (b (n + 1) v) (n + 1)) ≫
      K.d (n + 2) (n + 1) = (tupleSSet X).ιChainComplex v ≫ r
    simp only [Category.assoc, K, tupleCone_succ, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc r, hr, zero_comp, comp_zero, sub_zero]
  rw [heq]
  exact sub_add_cancel _ _

private theorem tupleNullHomF_comm {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (h₀ : e.f 0 = 0) (n : ℕ) :
    tupleNullHomF R b e (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) +
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n = e.f (n + 1) := by
  induction n with
  | zero =>
    apply tupleNullHomF_step
    rw [h₀]
    change _ = _ ≫ 0 ≫ _
    simp
  | succ n ih =>
    apply tupleNullHomF_step
    rw [← ih, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp, add_zero]

private noncomputable def tupleNullHomotopy {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (h₀ : e.f 0 = 0) : Homotopy e 0 where
  hom i j := if h : j = i + 1 then tupleNullHomF R b e i ≫ eqToHom (congrArg _ h.symm) else 0
  zero i j h := dif_neg (fun eq => h eq.symm)
  comm i := by
    cases i with
    | zero =>
      rw [h₀, Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp
      change 0 = 0 ≫ _
      simp
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.zero_f, add_zero]
      exact ((add_comm _ _).trans (tupleNullHomF_comm R b e h₀ n)).symm

private noncomputable def tupleSubdivisionHomotopy {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) : Homotopy (𝟙 _) (tupleSubdivision R b) :=
  Homotopy.equivSubZero.symm (tupleNullHomotopy R b (𝟙 _ - tupleSubdivision R b) (by
    change 𝟙 _ - 𝟙 _ = 0
    exact sub_self _))

private lemma tupleNullHomF_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v))
    (eX : tupleChains R X ⟶ tupleChains R X) (eY : tupleChains R Y ⟶ tupleChains R Y)
    (he : eX ≫ tupleMap R f = tupleMap R f ≫ eY) (n : ℕ) :
    tupleNullHomF R bX eX n ≫ (tupleMap R f).f (n + 1) =
      (tupleMap R f).f n ≫ tupleNullHomF R bY eY n := by
  induction n with
  | zero =>
    change 0 ≫ _ = _ ≫ 0
    simp
  | succ n ih =>
    let g := tupleMap R f
    have hE : eX.f (n + 1) ≫ g.f (n + 1) = g.f (n + 1) ≫ eY.f (n + 1) :=
      congrArg (fun h => HomologicalComplex.Hom.f h (n + 1)) he
    have hR :
        (eX.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R bX eX n) ≫
          g.f (n + 1) =
        g.f (n + 1) ≫ (eY.f (n + 1) -
          (tupleChains R Y).d (n + 1) n ≫ tupleNullHomF R bY eY n) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hE, Category.assoc, ih,
        ← g.comm_assoc]
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleNullHomF, ← Category.assoc _ ((tupleMap R f).f _),
      ι_tupleMap_f, ι_tupleNullHomF]
    simp only [Category.assoc]
    rw [tupleCone_natural, hf]
    rw [← Category.assoc _ (g.f (n + 1)), hR]
    simp only [Category.assoc]
    change (tupleSSet X).ιChainComplex v ≫ (tupleMap R f).f (n + 1) ≫ _ = _
    rw [← Category.assoc, ι_tupleMap_f]

private noncomputable def uniformSimplex (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun _ => ((n + 1 : ℕ) : ℝ)⁻¹, fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)⟩

private noncomputable def simplexBlend (N : SimplexCategory) {n : ℕ}
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (w : stdSimplex ℝ (Fin (n + 1))) : SimplexCategory.toTop.{u}.obj N :=
  ULift.up ⟨affineEvaluation (fun i => (v i).down.val) w,
    affineEvaluation_mem w (convex_stdSimplex ℝ _) (fun i => (v i).down.property)⟩

private lemma simplexBlend_natural {M N : SimplexCategory} (f : M ⟶ N) {n : ℕ}
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj M)
    (w : stdSimplex ℝ (Fin (n + 1))) :
    SimplexCategory.toTop.map f (simplexBlend M v w) =
      simplexBlend N (SimplexCategory.toTop.map f ∘ v) w := by
  apply ULift.ext
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f.toOrderHom (affineEvaluation _ w) =
    affineEvaluation (fun i => FunOnFinite.linearMap ℝ ℝ f.toOrderHom (v i).down.val) w
  simp only [affineEvaluation, map_sum, map_smul]

private noncomputable def simplexMean (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) : SimplexCategory.toTop.{u}.obj N :=
  simplexBlend N v (uniformSimplex n)

private noncomputable def simplexVertices (N : SimplexCategory) :
    Fin (N.len + 1) → SimplexCategory.toTop.{u}.obj N :=
  fun i => ULift.up (stdSimplex.vertex i)

private lemma simplexVertices_natural {M N : SimplexCategory} (f : M ⟶ N) :
    (SimplexCategory.toTop.{u}.map f) ∘ simplexVertices M =
      simplexVertices N ∘ f.toOrderHom := by
  funext i
  apply ULift.ext
  exact stdSimplex.map_vertex _ _

private noncomputable def simplexAffine (N : SimplexCategory) :
    tupleSSet (SimplexCategory.toTop.{u}.obj N) ⟶
      TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N) where
  app L := TypeCat.ofHom fun v => ULift.up
    (TopCat.ofHom ⟨fun w => simplexBlend N v w.down, by
      apply continuous_uliftUp.comp
      apply Continuous.subtype_mk
      exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_uliftDown).smul
          continuous_const⟩)
  naturality M L f := by
    ext v
    apply ULift.ext
    apply TopCat.ext
    intro w
    apply ULift.ext
    apply Subtype.ext
    exact (affineEvaluation_map f.unop.toOrderHom (fun i => (v i).down.val) w.down).symm

private lemma simplexAffine_natural {M N : SimplexCategory} (f : M ⟶ N) :
    simplexAffine M ≫ TopCat.toSSet.map (SimplexCategory.toTop.{u}.map f) =
      tupleSSetMap (SimplexCategory.toTop.{u}.map f) ≫ simplexAffine N := by
  ext L v
  apply ULift.ext
  apply TopCat.ext
  intro w
  exact simplexBlend_natural f v w.down

private noncomputable abbrev singularChains (R : C) (X : TopCat.{u}) :=
  (TopCat.toSSet.obj X).chainComplex R

private noncomputable abbrev singularMap (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    singularChains R X ⟶ singularChains R Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) R

private noncomputable def simplexSubdivisionMap (R : C) (N : SimplexCategory) :
    tupleChains R (SimplexCategory.toTop.{u}.obj N) ⟶
      singularChains R (SimplexCategory.toTop.{u}.obj N) :=
  tupleSubdivision R (simplexMean N) ≫ SSet.chainComplexMap (simplexAffine N) R

private lemma simplexSubdivisionMap_natural (R : C) {M N : SimplexCategory} (f : M ⟶ N) :
    simplexSubdivisionMap R M ≫ singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ simplexSubdivisionMap R N := by
  let F := (SSet.chainComplexFunctor C).obj R
  have e : SSet.chainComplexMap (simplexAffine M) R ≫
      singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, simplexAffine_natural]
  unfold simplexSubdivisionMap
  rw [Category.assoc, e, ← Category.assoc, tupleSubdivision_natural]
  · rw [Category.assoc]
  · exact fun n v => simplexBlend_natural f v (uniformSimplex n)


private noncomputable def simplexSubdivisionGenerator (R : C) (n : ℕ) :
    R ⟶ (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X n :=
  (tupleSSet _).ιChainComplex (simplexVertices ⦋n⦌) ≫
    (simplexSubdivisionMap R ⦋n⦌).f n

private lemma simplexSubdivision_face (R : C) (n : ℕ) (i : Fin (n + 2)) :
    simplexSubdivisionGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n =
      (tupleSSet _).ιChainComplex ((simplexVertices ⦋n + 1⦌) ∘ i.succAbove) ≫
        (simplexSubdivisionMap R ⦋n + 1⦌).f n := by
  unfold simplexSubdivisionGenerator
  rw [Category.assoc]
  have hn := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (simplexSubdivisionMap_natural R (SimplexCategory.δ i))
  change (simplexSubdivisionMap R ⦋n⦌).f n ≫
      (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n =
    (tupleMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n ≫
      (simplexSubdivisionMap R ⦋n + 1⦌).f n at hn
  rw [hn, ← Category.assoc, ι_tupleMap_f, simplexVertices_natural]
  rfl

private lemma simplexSubdivision_boundary (R : C) (n : ℕ) :
    simplexSubdivisionGenerator R (n + 1) ≫
        (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (simplexSubdivisionGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n) := by
  simp_rw [simplexSubdivision_face]
  unfold simplexSubdivisionGenerator
  rw [Category.assoc, (simplexSubdivisionMap R ⦋n + 1⦌).comm, ← Category.assoc,
    ι_tuple_d, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp]

private noncomputable def singularSubdivisionF (R : C) (X : TopCat.{u}) (n : ℕ) :
    (singularChains R X).X n ⟶ (singularChains R X).X n :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun σ => simplexSubdivisionGenerator R n ≫ (singularMap R σ.down).f n)

private lemma ι_singularSubdivisionF (R : C) (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularSubdivisionF R X n =
      simplexSubdivisionGenerator R n ≫ (singularMap R σ.down).f n :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).fac _ ⟨σ⟩

private lemma singularSubdivisionF_comm (R : C) (X : TopCat.{u}) (n : ℕ) :
    singularSubdivisionF R X (n + 1) ≫ (singularChains R X).d (n + 1) n =
      (singularChains R X).d (n + 1) n ≫ singularSubdivisionF R X n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  let f : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌ ⟶ X := σ.down
  rw [← Category.assoc, ι_singularSubdivisionF]
  change (simplexSubdivisionGenerator R (n + 1) ≫ (singularMap R f).f (n + 1)) ≫ _ = _
  rw [Category.assoc, (singularMap R f).comm, ← Category.assoc, simplexSubdivision_boundary,
    Preadditive.sum_comp, ← Category.assoc _ ((singularChains R X).d _ _),
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_singularSubdivisionF]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc]
  congr 2
  let G := TopCat.toSSet ⋙ (SSet.chainComplexFunctor C).obj R
  exact (congrArg (fun g => HomologicalComplex.Hom.f g n)
    (G.map_comp (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) f)).symm


private noncomputable def singularSubdivision (R : C) (X : TopCat.{u}) :
    singularChains R X ⟶ singularChains R X where
  f := singularSubdivisionF R X
  comm' i j h := by
    change j + 1 = i at h
    subst i
    exact singularSubdivisionF_comm R X j


private lemma singularMap_comp (R : C) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularMap R (f ≫ g) = singularMap R f ≫ singularMap R g :=
  (TopCat.toSSet ⋙ (SSet.chainComplexFunctor C).obj R).map_comp f g

private lemma singularSubdivision_natural (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    singularSubdivision R X ≫ singularMap R f = singularMap R f ≫ singularSubdivision R Y := by
  ext n : 1
  change singularSubdivisionF R X n ≫ (singularMap R f).f n =
    (singularMap R f).f n ≫ singularSubdivisionF R Y n
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionF,
    ← Category.assoc _ ((singularMap R f).f n), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionF, Category.assoc]
  congr 1
  let σ' : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := σ.down
  exact (congrArg (fun g => HomologicalComplex.Hom.f g n) (singularMap_comp R σ' f)).symm

private noncomputable def simplexNullHomMap (R : C) (N : SimplexCategory) (n : ℕ) :
    (tupleChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶
      (singularChains R (SimplexCategory.toTop.{u}.obj N)).X (n + 1) :=
  tupleNullHomF R (simplexMean N) (𝟙 _ - tupleSubdivision R (simplexMean N)) n ≫
    (SSet.chainComplexMap (simplexAffine N) R).f (n + 1)

private lemma simplexNullHomMap_natural (R : C) {M N : SimplexCategory} (f : M ⟶ N)
    (n : ℕ) :
    simplexNullHomMap R M n ≫ (singularMap R (SimplexCategory.toTop.{u}.map f)).f (n + 1) =
      (tupleMap R (SimplexCategory.toTop.{u}.map f)).f n ≫ simplexNullHomMap R N n := by
  let F := (SSet.chainComplexFunctor C).obj R
  have e : SSet.chainComplexMap (simplexAffine M) R ≫
      singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, simplexAffine_natural]
  have en := congrArg (fun g => HomologicalComplex.Hom.f g (n + 1)) e
  have hf : ∀ n v, SimplexCategory.toTop.{u}.map f (simplexMean M n v) =
      simplexMean N n (SimplexCategory.toTop.{u}.map f ∘ v) :=
    fun n v => simplexBlend_natural f v (uniformSimplex n)
  unfold simplexNullHomMap
  rw [Category.assoc, show _ ≫ _ = _ ≫ _ from en, ← Category.assoc,
    tupleNullHomF_natural R _ _ _ hf, Category.assoc]
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    tupleSubdivision_natural R _ _ _ hf]

private noncomputable def simplexNullHomGenerator (R : C) (n : ℕ) :
    R ⟶ (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X (n + 1) :=
  (tupleSSet _).ιChainComplex (simplexVertices ⦋n⦌) ≫ simplexNullHomMap R ⦋n⦌ n

private lemma simplexNullHom_face (R : C) (n : ℕ) (i : Fin (n + 2)) :
    simplexNullHomGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1) =
      (tupleSSet _).ιChainComplex ((simplexVertices ⦋n + 1⦌) ∘ i.succAbove) ≫
        simplexNullHomMap R ⦋n + 1⦌ n := by
  unfold simplexNullHomGenerator
  rw [Category.assoc, simplexNullHomMap_natural, ← Category.assoc, ι_tupleMap_f,
    simplexVertices_natural]
  rfl

private noncomputable abbrev simplexIdentity (N : SimplexCategory) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)).obj (Opposite.op N) :=
  ULift.up (𝟙 (SimplexCategory.toTop.{u}.obj N))

private lemma simplexAffine_vertices (N : SimplexCategory) :
    (simplexAffine.{u} N).app (Opposite.op N) (simplexVertices N) = simplexIdentity.{u} N := by
  apply ULift.ext
  apply TopCat.ext
  intro x
  apply ULift.ext
  apply Subtype.ext
  funext i
  change (simplexBlend.{u} N (simplexVertices.{u} N) x.down).down.val i = x.down.val i
  unfold simplexBlend simplexVertices affineEvaluation
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp [stdSimplex.vertex, Pi.single_apply, smul_eq_mul]
  rfl

private lemma simplexNullHom_boundary (R : C) (n : ℕ) :
    simplexNullHomGenerator R (n + 1) ≫
        (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).d (n + 2) (n + 1) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (simplexNullHomGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1)) =
      (TopCat.toSSet.obj _).ιChainComplex (simplexIdentity.{u} ⦋n + 1⦌) -
        simplexSubdivisionGenerator R (n + 1) := by
  let N : SimplexCategory := ⦋n + 1⦌
  let A := SSet.chainComplexMap (simplexAffine N) R
  let T := tupleChains R (SimplexCategory.toTop.{u}.obj N)
  let K := singularChains R (SimplexCategory.toTop.{u}.obj N)
  let e : T ⟶ T := 𝟙 _ - tupleSubdivision R (simplexMean N)
  let H := tupleNullHomF R (simplexMean N) e
  let v := simplexVertices N
  let ι := (tupleSSet _).ιChainComplex (R := R) v
  have h₀ : e.f 0 = 0 := by
    change 𝟙 _ - 𝟙 _ = 0
    exact sub_self _
  have h := tupleNullHomF_comm R (simplexMean N) e h₀ n
  have h' := congrArg (fun m => ι ≫ m ≫ A.f (n + 1)) h
  rw [Preadditive.add_comp, Preadditive.comp_add] at h'
  simp only [Category.assoc] at h'
  change ι ≫ H (n + 1) ≫ T.d (n + 2) (n + 1) ≫ A.f (n + 1) +
    ι ≫ T.d (n + 1) n ≫ H n ≫ A.f (n + 1) = ι ≫ e.f (n + 1) ≫ A.f (n + 1) at h'
  rw [← A.comm] at h'
  have hd : ι ≫ T.d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (tupleSSet _).ιChainComplex (R := R) (v ∘ i.succAbove) :=
    ι_tuple_d (R := R) v
  rw [← Category.assoc ι (T.d (n + 1) n), hd, Preadditive.sum_comp] at h'
  simp only [Preadditive.zsmul_comp, Category.assoc] at h'
  simp_rw [simplexNullHom_face]
  have hr : ι ≫ e.f (n + 1) ≫ A.f (n + 1) =
      (TopCat.toSSet.obj _).ιChainComplex (simplexIdentity.{u} ⦋n + 1⦌) -
        simplexSubdivisionGenerator R (n + 1) := by
    change ι ≫ (𝟙 _ - (tupleSubdivision R (simplexMean N)).f (n + 1)) ≫ A.f (n + 1) = _
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
    change ((tupleSSet _).ιChainComplex v ≫ (SSet.chainComplexMap (simplexAffine N) R).f (n + 1)) - _ = _
    rw [SSet.ι_chainComplexMap_f, simplexAffine_vertices]
    rfl
  rw [hr] at h'
  simpa only [simplexNullHomGenerator, simplexNullHomMap, Category.assoc] using h'

private noncomputable def singularNullHomF (R : C) (X : TopCat.{u}) (n : ℕ) :
    (singularChains R X).X n ⟶ (singularChains R X).X (n + 1) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun σ => simplexNullHomGenerator R n ≫ (singularMap R σ.down).f (n + 1))

private lemma ι_singularNullHomF (R : C) (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularNullHomF R X n =
      simplexNullHomGenerator R n ≫ (singularMap R σ.down).f (n + 1) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).fac _ ⟨σ⟩

private lemma singularNullHomF_natural (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    singularNullHomF R X n ≫ (singularMap R f).f (n + 1) =
      (singularMap R f).f n ≫ singularNullHomF R Y n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularNullHomF,
    ← Category.assoc _ ((singularMap R f).f n), SSet.ι_chainComplexMap_f,
    ι_singularNullHomF, Category.assoc]
  congr 1
  let σ' : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := σ.down
  exact (congrArg (fun g => HomologicalComplex.Hom.f g (n + 1)) (singularMap_comp R σ' f)).symm

private lemma singularNullHomF_zero (R : C) (X : TopCat.{u}) : singularNullHomF R X 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularNullHomF, comp_zero]
  unfold simplexNullHomGenerator simplexNullHomMap
  rw [show tupleNullHomF R (simplexMean ⦋0⦌)
    (𝟙 _ - tupleSubdivision R (simplexMean ⦋0⦌)) 0 = 0 from rfl]
  simp

private lemma singularSubdivision_zero (R : C) (X : TopCat.{u}) :
    (singularSubdivision R X).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  change _ ≫ singularSubdivisionF R X 0 = _
  rw [ι_singularSubdivisionF, Category.comp_id]
  simp only [simplexSubdivisionGenerator, simplexSubdivisionMap, HomologicalComplex.comp_f]
  change (_ ≫ (𝟙 _ ≫ _)) ≫ _ = _
  rw [Category.id_comp, SSet.ι_chainComplexMap_f, simplexAffine_vertices, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj X).ιChainComplex (ULift.up (𝟙 _ ≫ σ.down)) = _
  rw [Category.id_comp]
  rfl

private lemma singularNullHomF_comm (R : C) (X : TopCat.{u}) (n : ℕ) :
    singularNullHomF R X (n + 1) ≫ (singularChains R X).d (n + 2) (n + 1) +
      (singularChains R X).d (n + 1) n ≫ singularNullHomF R X n =
      𝟙 _ - (singularSubdivision R X).f (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  let f : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌ ⟶ X := σ.down
  let F := singularMap R f
  have h := congrArg (fun m => m ≫ F.f (n + 1)) (simplexNullHom_boundary R n)
  rw [Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sub_comp] at h
  simp only [Preadditive.zsmul_comp, Category.assoc] at h
  rw [← F.comm, SSet.ι_chainComplexMap_f] at h
  have hσ : (TopCat.toSSet.map f).app _ (simplexIdentity ⦋n + 1⦌) = σ := by
    change ULift.up (𝟙 _ ≫ σ.down) = σ
    rw [Category.id_comp]
    rfl
  rw [hσ] at h
  rw [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc _ (singularNullHomF R X (n + 1)), ι_singularNullHomF,
    ← Category.assoc _ ((singularChains R X).d _ _), SSet.ιChainComplex_d,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_singularNullHomF]
  change _ = _ - _ ≫ singularSubdivisionF R X (n + 1)
  rw [ι_singularSubdivisionF]
  convert h using 2 <;> try simp only [Category.assoc] <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t => (-1 : ℤ) ^ i.val • t)
  have hf := congrArg (fun g => HomologicalComplex.Hom.f g (n + 1))
    (singularMap_comp R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) f)
  change (singularMap R (_ ≫ f)).f (n + 1) =
    (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1) ≫
      F.f (n + 1) at hf
  rw [← hf]
  rfl


private lemma simplexBlend_assoc (M N : SimplexCategory)
    (v : Fin (M.len + 1) → SimplexCategory.toTop.{u}.obj N) {n : ℕ}
    (a : Fin (n + 1) → SimplexCategory.toTop.{u}.obj M)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexBlend N v (simplexBlend M a x).down =
      simplexBlend N (fun j => simplexBlend N v (a j).down) x := by
  apply ULift.ext
  apply Subtype.ext
  funext i
  change (∑ j : Fin (M.len + 1),
      (∑ l : Fin (n + 1), x.val l • (a l).down.val) j • (v j).down.val :
        Fin (N.len + 1) → ℝ) i =
    (∑ l : Fin (n + 1), x.val l •
      (∑ j : Fin (M.len + 1), (a l).down.val j • (v j).down.val) :
        Fin (N.len + 1) → ℝ) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma simplexBlend_vertex (M N : SimplexCategory)
    (v : Fin (M.len + 1) → SimplexCategory.toTop.{u}.obj N) (i : Fin (M.len + 1)) :
    simplexBlend N v (stdSimplex.vertex i) = v i := by
  apply ULift.ext
  apply Subtype.ext
  funext j
  change ((∑ l, (stdSimplex.vertex i).val l • (v l).down.val) : Fin (N.len + 1) → ℝ) j =
    (v i).down.val j
  simp [Finset.sum_apply, stdSimplex.vertex, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
    ite_apply]

private lemma ι_affine_singularSubdivision (R : C) (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)).ιChainComplex
        ((simplexAffine N).app _ v) ≫ singularSubdivisionF R _ n =
      (tupleSSet _).ιChainComplex v ≫ (simplexSubdivisionMap R N).f n := by
  let M : SimplexCategory := ⦋n⦌
  let σ : (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)) _⦋n⦌ :=
    (simplexAffine N).app _ v
  let f : SimplexCategory.toTop.{u}.obj M ⟶ SimplexCategory.toTop.{u}.obj N := σ.down
  have hf (x : SimplexCategory.toTop.{u}.obj M) : f x = simplexBlend N v x.down := rfl
  have hblend (p : ℕ) (a : Fin (p + 1) → SimplexCategory.toTop.{u}.obj M)
      (x : stdSimplex ℝ (Fin (p + 1))) :
      f (simplexBlend M a x) = simplexBlend N (f ∘ a) x :=
    (hf _).trans (simplexBlend_assoc M N v a x)
  have ha : simplexAffine M ≫ TopCat.toSSet.map f = tupleSSetMap f ≫ simplexAffine N := by
    ext L a
    apply ULift.ext
    apply TopCat.ext
    intro x
    exact hblend L.unop.len a x.down
  let G := (SSet.chainComplexFunctor C).obj R
  have he : SSet.chainComplexMap (simplexAffine M) R ≫ singularMap R f =
      tupleMap R f ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp, ha]
  have hn : simplexSubdivisionMap R M ≫ singularMap R f =
      tupleMap R f ≫ simplexSubdivisionMap R N := by
    unfold simplexSubdivisionMap
    rw [Category.assoc, he, ← Category.assoc, tupleSubdivision_natural, Category.assoc]
    exact fun p a => hblend p a (uniformSimplex p)
  have hv : f ∘ simplexVertices M = v := by
    funext i
    exact (hf _).trans (simplexBlend_vertex M N v i)
  rw [ι_singularSubdivisionF]
  unfold simplexSubdivisionGenerator
  rw [Category.assoc]
  change _ ≫ (simplexSubdivisionMap R M ≫ singularMap R f).f n = _
  rw [hn]
  change _ ≫ (tupleMap R f).f n ≫ _ = _
  rw [← Category.assoc, ι_tupleMap_f, hv]

private abbrev simplexCoords (N : SimplexCategory) (x : SimplexCategory.toTop.{u}.obj N) :
    Fin (N.len + 1) → ℝ := x.down.val

private lemma simplexMean_coords (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) :
    simplexCoords N (simplexMean N n v) = faceMean (simplexCoords N ∘ v) Finset.univ := by
  change (∑ i, (((n + 1 : ℕ) : ℝ)⁻¹) • simplexCoords N (v i)) = _
  rw [faceMean, Finset.smul_sum]
  simp only [Finset.card_univ, Fintype.card_fin, Function.comp_apply]

private lemma subdivided_tuple_zero_of_terms (R : C) (N : SimplexCategory)
    (n : ℕ) (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) {Y : C}
    (g : (tupleChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶ Y)
    (h : ∀ w : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N,
      SubdivisionTerm n (simplexCoords N ∘ v) (simplexCoords N ∘ w) →
        (tupleSSet _).ιChainComplex (R := R) w ≫ g = 0) :
    (tupleSSet _).ιChainComplex (R := R) v ≫ tupleSubdivisionF R (simplexMean N) n ≫ g = 0 := by
  induction n with
  | zero =>
    change (tupleSSet _).ιChainComplex v ≫ (𝟙 _) ≫ g = 0
    rw [Category.id_comp]
    exact h v (.vertex _)
  | succ n ih =>
    rw [← Category.assoc, ι_tupleSubdivisionF]
    simp only [Category.assoc]
    rw [← Category.assoc _ ((tupleChains R _).d _ _), ι_tuple_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp]
    apply Finset.sum_eq_zero
    intro i _
    have hi := ih (v ∘ i.succAbove) (tupleCone R (simplexMean N (n + 1) v) n ≫ g) (by
      intro w hw
      rw [← Category.assoc, ι_tupleCone]
      apply h
      have hw' : SubdivisionTerm n ((simplexCoords N ∘ v) ∘ i.succAbove) (simplexCoords N ∘ w) :=
        hw
      convert SubdivisionTerm.cone (simplexCoords N ∘ v) i hw' using 1
      funext j
      refine Fin.cases (simplexMean_coords N (n + 1) v) (fun _ => rfl) j)
    rw [hi, smul_zero]

private lemma refinement_next_of_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {a v w : Fin (n + 1) → E} (hv : BarycentricRefinement a m v)
    (h : SubdivisionTerm n v w) : BarycentricRefinement a (m + 1) w := by
  obtain ⟨s, hs, hmono, rfl⟩ := subdivisionTerm_nested h
  refine BarycentricRefinement.child hv s hs ?_
  intro i j
  rcases le_total i j with h | h
  · exact Or.inr (hmono h)
  · exact Or.inl (hmono h)

private noncomputable def singularSubdivisionEnd (R : C) (X : TopCat.{u}) :
    End (singularChains R X) := singularSubdivision R X

private lemma iterated_subdivision_zero (R : C) (N : SimplexCategory) (n p : ℕ)
    (a : Fin (n + 1) → (Fin (N.len + 1) → ℝ)) {Y : C}
    (g : (singularChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶ Y)
    (l : ℕ) (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (hv : BarycentricRefinement a l (simplexCoords N ∘ v))
    (h : ∀ w : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N,
      BarycentricRefinement a (l + p) (simplexCoords N ∘ w) →
        (TopCat.toSSet.obj _).ιChainComplex ((simplexAffine N).app _ w) ≫ g = 0) :
    (TopCat.toSSet.obj _).ιChainComplex ((simplexAffine N).app _ v) ≫
      (singularSubdivisionEnd R (SimplexCategory.toTop.{u}.obj N) ^ p : End _).f n ≫ g = 0 := by
  induction p generalizing l v with
  | zero =>
    simpa only [pow_zero, End.one_def, HomologicalComplex.id_f, Category.id_comp] using h v hv
  | succ p ih =>
    let S := singularSubdivisionEnd R (SimplexCategory.toTop.{u}.obj N)
    rw [pow_succ, End.mul_def, HomologicalComplex.comp_f]
    change _ ≫ (singularSubdivisionF R _ n ≫ (S ^ p : End _).f n) ≫ g = 0
    rw [Category.assoc, ← Category.assoc _ (singularSubdivisionF R _ n),
      ι_affine_singularSubdivision]
    simp only [simplexSubdivisionMap, HomologicalComplex.comp_f, Category.assoc]
    change (tupleSSet _).ιChainComplex v ≫ tupleSubdivisionF R (simplexMean N) n ≫
      (SSet.chainComplexMap (simplexAffine N) R).f n ≫ (S ^ p : End _).f n ≫ g = 0
    apply subdivided_tuple_zero_of_terms
    intro w hw
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    apply ih (l + 1) w (refinement_next_of_term hv hw)
    intro t ht
    exact h t (by simpa only [Nat.add_assoc, Nat.add_comm 1 p] using ht)

private lemma simplex_affine_range_coords (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    simplexCoords N (simplexBlend N v x.down) ∈ convexHull ℝ (range (simplexCoords N ∘ v)) :=
  affineEvaluation_mem _ (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i))


end

section

open HomologicalComplex

private theorem acyclic_of_locally_nilpotent {k : Type u} [Field k]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) (s : End K)
    (hid : ∀ i : ℕ, homologyMap s i = 𝟙 _)
    (hnil : ∀ (i : ℕ) (x : K.X i), ∃ m : ℕ, (s ^ m : End K).f i x = 0) :
    K.Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  ext y
  change y = 0
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance y
  obtain ⟨m, hm⟩ := hnil i (K.iCycles i x)
  have hpow (m : ℕ) : homologyMap (s ^ m : End K) i = 𝟙 _ := by
    induction m with
    | zero => simp [End.one_def]
    | succ m ih => simp [pow_succ, End.mul_def, homologyMap_comp, ih, hid]
  have hx : cyclesMap (s ^ m : End K) i x = 0 := by
    apply (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
    rw [map_zero]
    change (cyclesMap (s ^ m : End K) i ≫ K.iCycles i) x = 0
    rw [cyclesMap_i, ModuleCat.comp_apply, hm]
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homologyπ_naturality (φ := (s ^ m : End K)) (i := i))) x
  change (K.homologyπ i ≫ homologyMap (s ^ m : End K) i) x =
    (cyclesMap (s ^ m : End K) i ≫ K.homologyπ i) x at hh
  rw [hpow, Category.comp_id, ModuleCat.comp_apply, hx, map_zero] at hh
  exact hh

private theorem acyclic_of_locally_nilpotent_homotopic {k : Type u} [Field k]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) (s : End K) (H : Homotopy s (𝟙 K))
    (hnil : ∀ (i : ℕ) (x : K.X i), ∃ m : ℕ, (s ^ m : End K).f i x = 0) :
    K.Acyclic :=
  acyclic_of_locally_nilpotent K s (fun i => (H.homologyMap_eq i).trans (homologyMap_id _ _)) hnil


private lemma locally_nilpotent_on_quotient_of_generators {k : Type u} [Field k]
    (S : SSet.{u}) (Q : ChainComplex (ModuleCat.{u} k) ℕ)
    (π : S.chainComplex (ModuleCat.of k k) ⟶ Q) (s : End Q) [∀ i, Epi (π.f i)]
    (hgen : ∀ (i : ℕ) (v : S _⦋i⦌), ∃ m : ℕ,
      S.ιChainComplex v ≫ π.f i ≫ (s ^ m : End Q).f i = 0) :
    ∀ (i : ℕ) (x : Q.X i), ∃ m : ℕ, (s ^ m : End Q).f i x = 0 := by
  intro i x
  let P := ModuleCat.finsuppCoconeIsColimit k k (S _⦋i⦌)
  let T := S.isColimitChainComplexXCofan (ModuleCat.of k k) i
  let e : ModuleCat.of k ((S _⦋i⦌) →₀ k) ≅ (S.chainComplex (ModuleCat.of k k)).X i :=
    P.coconePointUniqueUpToIso T
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (π.f i)).1 inferInstance x
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).1 inferInstance x
  have extend (x : Q.X i) (a b : ℕ) (hab : a ≤ b)
      (h : (s ^ a : End Q).f i x = 0) : (s ^ b : End Q).f i x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm a d, pow_add, End.mul_def]
    change ((s ^ a : End Q).f i ≫ (s ^ d : End Q).f i) x = 0
    rw [ModuleCat.comp_apply, h, map_zero]
  have he (v : S _⦋i⦌) (r : k) : e.hom (Finsupp.single v r) = (S.ιChainComplex (R := ModuleCat.of k k) v) r := by
    have heq := P.comp_coconePointUniqueUpToIso_hom T ⟨v⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom heq) r
  change ∃ m : ℕ, (s ^ m : End Q).f i (π.f i (e.hom w)) = 0
  induction w using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, ?_⟩
    change ((s ^ 0 : End Q).f i).hom ((π.f i).hom (e.hom.hom 0)) = 0
    rw [map_zero, map_zero, map_zero]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, ?_⟩
    change ((s ^ max a b : End Q).f i).hom ((π.f i).hom (e.hom.hom (p + q))) = 0
    simp only [map_add]
    rw [extend _ _ _ (le_max_left _ _) ha, extend _ _ _ (le_max_right _ _) hb, add_zero]
  | single v r =>
    obtain ⟨m, hm⟩ := hgen i v
    refine ⟨m, ?_⟩
    rw [he]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) r

private lemma quasiIso_of_acyclic_cokernel {C : Type*} [Category C] [Abelian C]
    {K L : ChainComplex C ℕ} (f : K ⟶ L) [Mono f]
    (h : (cokernel f).Acyclic) : QuasiIso f := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have he : Epi (homologyMap f n) :=
    (hs.homology_exact₂ n).epi_f_iff.mpr ((h n).isZero_homology.eq_of_tgt _ _)
  have hm : Mono (homologyMap f n) :=
    (hs.homology_exact₁ (n + 1) n (by rfl)).mono_g_iff.mpr
      ((h (n + 1)).isZero_homology.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private abbrev simplexHom {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) : SimplexCategory.toTop.{u}.obj n.unop ⟶ X :=
  σ.down

private def smallSingularSet (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) :
    (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, range (simplexHom σ) ⊆ V i}
  map f := by
    intro σ h
    have hsub : range (simplexHom ((TopCat.toSSet.obj X).map f σ)) ⊆ range (simplexHom σ) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨SimplexCategory.toTop.map f.unop x, rfl⟩
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hsub.trans hi⟩

private noncomputable abbrev smallChainIncl (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :=
  SSet.chainComplexMap (smallSingularSet X V).ι (ModuleCat.of k k)

private lemma smallChainIncl_mono (k : Type u) [Field k] (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) :
    Mono (smallChainIncl k X V) := by
  let A := smallSingularSet X V
  let P := sigmaConst.{u}.obj (ModuleCat.of k k)
  let G := alternatingFaceMapComplex (ModuleCat.{u} k)
  haveI : Mono (Functor.whiskerRight A.ι P) := inferInstance
  exact Functor.map_mono G (Functor.whiskerRight A.ι P)


private lemma smallGenerator_zero_in_quotient (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (hσ : ∃ i, range (simplexHom σ) ⊆ V i) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  let A := smallSingularSet X V
  let a : A.toSSet _⦋n⦌ := ⟨σ, hσ⟩
  have e :=
    SSet.ι_chainComplexMap_f A.toSSet (TopCat.toSSet.obj X) A.ι (ModuleCat.of k k) a
  change A.toSSet.ιChainComplex a ≫ (smallChainIncl k X V).f n =
    (TopCat.toSSet.obj X).ιChainComplex σ at e
  rw [← e, Category.assoc]
  have hz := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (cokernel.condition (smallChainIncl k X V))
  change (smallChainIncl k X V).f n ≫ (cokernel.π (smallChainIncl k X V)).f n = 0 at hz
  rw [hz, comp_zero]

private lemma singular_inclusion_zero_in_small_quotient (k : Type u) [Field k]
    (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) (T : Set X) (hT : ∃ i, T ⊆ V i) (n : ℕ) :
    (singularMap (ModuleCat.of k k)
      (TopCat.ofHom (X := TopCat.of T) (Y := X) ⟨Subtype.val, continuous_subtype_val⟩)).f n ≫
        (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  apply smallGenerator_zero_in_quotient
  have h : range (simplexHom (X := X) ((TopCat.toSSet.map
      (TopCat.ofHom (X := TopCat.of T) (Y := X)
        ⟨Subtype.val, continuous_subtype_val⟩)).app _ σ)) ⊆ T := by
    rintro _ ⟨x, rfl⟩
    exact (simplexHom (X := TopCat.of T) σ x).property
  obtain ⟨i, hi⟩ := hT
  exact ⟨i, h.trans hi⟩

private lemma small_chain_map_annihilates (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n m : ℕ)
    (L : ∀ Y : TopCat.{u}, (singularChains (ModuleCat.of k k) Y).X n ⟶
      (singularChains (ModuleCat.of k k) Y).X m)
    (hL : ∀ {Y Z : TopCat.{u}} (f : Y ⟶ Z),
      L Y ≫ (singularMap (ModuleCat.of k k) f).f m =
        (singularMap (ModuleCat.of k k) f).f n ≫ L Z) :
    (smallChainIncl k X V).f n ≫ L X ≫ (cokernel.π (smallChainIncl k X V)).f m = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  let A := smallSingularSet X V
  change A.toSSet _⦋n⦌ at σ
  change (TopCat.toSSet.obj X).ιChainComplex σ.val ≫ L X ≫ _ = 0
  have aux (T : Set X) (hT : ∃ i, T ⊆ V i)
      (hσ : range (simplexHom σ.val) ⊆ T) :
      (TopCat.toSSet.obj X).ιChainComplex σ.val ≫ L X ≫
        (cokernel.π (smallChainIncl k X V)).f m = 0 := by
    let f : TopCat.of T ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let g : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := simplexHom σ.val
    let τ : (TopCat.toSSet.obj (TopCat.of T)) _⦋n⦌ := ULift.up
      (TopCat.ofHom ⟨fun x => ⟨g x, hσ (mem_range_self x)⟩,
        Continuous.subtype_mk g.hom.continuous _⟩)
    have hτ : (TopCat.toSSet.map f).app _ τ = σ.val := by
      apply ULift.ext
      apply TopCat.ext
      intro x
      rfl
    rw [← hτ, ← SSet.ι_chainComplexMap_f, Category.assoc,
      ← Category.assoc ((singularMap (ModuleCat.of k k) f).f n), ← hL,
      Category.assoc, singular_inclusion_zero_in_small_quotient k X V T hT, comp_zero, comp_zero]
  obtain ⟨i, hi⟩ := σ.property
  exact aux (V i) ⟨i, Subset.rfl⟩ hi

private noncomputable def smallChainSubdivision (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) : End (cokernel (smallChainIncl k X V)) :=
  cokernel.desc _ (singularSubdivision (ModuleCat.of k k) X ≫ cokernel.π _) (by
    ext n : 1
    exact small_chain_map_annihilates k X V n n
      (fun Y => (singularSubdivision (ModuleCat.of k k) Y).f n)
      (fun f => congrArg (fun g => HomologicalComplex.Hom.f g n)
        (singularSubdivision_natural (ModuleCat.of k k) f)))

private lemma smallChainSubdivision_fac (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :
    cokernel.π (smallChainIncl k X V) ≫ smallChainSubdivision k X V =
      singularSubdivision (ModuleCat.of k k) X ≫ cokernel.π (smallChainIncl k X V) :=
  cokernel.π_desc _ _ _

private lemma smallChainSubdivision_pow_fac (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (p : ℕ) :
    cokernel.π (smallChainIncl k X V) ≫ (smallChainSubdivision k X V ^ p : End (cokernel (smallChainIncl k X V))) =
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _) ≫ cokernel.π (smallChainIncl k X V) := by
  induction p with
  | zero => simp [End.one_def]
  | succ p ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc,
      smallChainSubdivision_fac, Category.assoc, ih, Category.assoc]
    rfl

private noncomputable def smallChainNullHomData (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n : ℕ) :
    {H : (cokernel (smallChainIncl k X V)).X n ⟶
        (cokernel (smallChainIncl k X V)).X (n + 1) //
      (cokernel.π (smallChainIncl k X V)).f n ≫ H =
        singularNullHomF (ModuleCat.of k k) X n ≫ (cokernel.π (smallChainIncl k X V)).f (n + 1)} :=
  CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval _ _ n) (smallChainIncl k X V))
    _ (small_chain_map_annihilates k X V n (n + 1)
      (fun Y => singularNullHomF (ModuleCat.of k k) Y n)
      (fun f => singularNullHomF_natural (ModuleCat.of k k) f n))

private noncomputable def smallChainSubdivisionHomotopy (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :
    Homotopy (𝟙 (cokernel (smallChainIncl k X V))) (smallChainSubdivision k X V) := by
  let A := smallChainIncl k X V
  let Q := cokernel A
  let π := cokernel.π A
  let H n := (smallChainNullHomData k X V n).val
  let S := smallChainSubdivision k X V
  have hπ n : π.f n ≫ H n = singularNullHomF (ModuleCat.of k k) X n ≫ π.f (n + 1) :=
    (smallChainNullHomData k X V n).property
  have hs := smallChainSubdivision_fac k X V
  have hs' (n : ℕ) : π.f n ≫ S.f n = (singularSubdivision (ModuleCat.of k k) X).f n ≫ π.f n :=
    congrArg (fun g => HomologicalComplex.Hom.f g n) hs
  refine Homotopy.equivSubZero.symm ?_
  refine { hom := fun i j => if h : j = i + 1 then H i ≫ eqToHom (congrArg Q.X h.symm) else 0
           zero := fun i j h => dif_neg (fun e => h e.symm)
           comm := ?_ }
  intro i
  rw [← cancel_epi (π.f i)]
  cases i with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
    change π.f 0 ≫ (𝟙 _ - S.f 0) = π.f 0 ≫ (0 + (H 0 ≫ 𝟙 _) ≫ Q.d 1 0 + 0)
    rw [Category.comp_id, zero_add, add_zero, Preadditive.comp_sub, hs' 0,
      singularSubdivision_zero, Category.id_comp, Category.comp_id, sub_self,
      ← Category.assoc (π.f 0) (H 0), hπ 0, singularNullHomF_zero, zero_comp, zero_comp]
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.zero_f, add_zero]
    change π.f (n + 1) ≫ (𝟙 _ - S.f (n + 1)) =
      π.f (n + 1) ≫ (Q.d (n + 1) n ≫ H n + H (n + 1) ≫ Q.d (n + 2) (n + 1))
    rw [Preadditive.comp_sub, Category.comp_id, hs' (n + 1), Preadditive.comp_add,
      ← Category.assoc (π.f (n + 1)) (Q.d (n + 1) n), π.comm, Category.assoc, hπ n,
      ← Category.assoc (π.f (n + 1)) (H (n + 1)), hπ (n + 1), Category.assoc, π.comm]
    simp only [← Category.assoc, ← Preadditive.add_comp, add_comm
      ((singularChains (ModuleCat.of k k) X).d (n + 1) n ≫ singularNullHomF (ModuleCat.of k k) X n)]
    rw [singularNullHomF_comm (ModuleCat.of k k) X n, Preadditive.sub_comp, Category.id_comp]


private lemma singular_generator_eventually_small (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (hcover : (⋃ i, interior (V i)) = univ)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ p : ℕ, (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _).f n ≫
        (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  let R := ModuleCat.of k k
  let N : SimplexCategory := ⦋n⦌
  let Δ := SimplexCategory.toTop.{u}.obj N
  let K := stdSimplex ℝ (Fin (n + 1))
  let f : Δ ⟶ X := σ.down
  let F := singularMap R f
  let π := cokernel.π (smallChainIncl k X V)
  let O (i : ι) := interior (V i)
  have hpre (i : ι) : IsOpen ((fun x : K => f (ULift.up x)) ⁻¹' O i) :=
    isOpen_interior.preimage (f.hom.continuous.comp continuous_uliftUp)
  choose A hA hEq using fun i => isOpen_induced_iff.mp (hpre i)
  have hC : K ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover (f (ULift.up ⟨x, hx⟩))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change (⟨x, hx⟩ : K) ∈ Subtype.val ⁻¹' A i
    rw [hEq]
    exact hi
  let v := simplexVertices.{u} N
  let a := simplexCoords N ∘ v
  have hv (i : Fin (n + 1)) : a i ∈ K := (v i).down.property
  obtain ⟨p, hp⟩ := refinement_subordinate a (isCompact_stdSimplex ℝ _)
    (convex_stdSimplex ℝ _) hv A hA hC
  refine ⟨p, ?_⟩
  let SX := singularSubdivisionEnd R X
  let SΔ := singularSubdivisionEnd R Δ
  have hc : ∀ q : ℕ, (SΔ ^ q : End _) ≫ F = F ≫ (SX ^ q : End _) := by
    intro q
    induction q with
    | zero => simp [End.one_def]
    | succ q ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
        ← Category.assoc, show SΔ ≫ F = F ≫ SX from singularSubdivision_natural R f,
        Category.assoc]
  have hc' : (SΔ ^ p : End _).f n ≫ F.f n = F.f n ≫ (SX ^ p : End _).f n :=
    congrArg (fun m => HomologicalComplex.Hom.f m n) (hc p)
  have hf : (TopCat.toSSet.obj Δ).ιChainComplex (R := R) (simplexIdentity N) ≫ F.f n =
      (TopCat.toSSet.obj X).ιChainComplex (R := R) σ := by
    change _ ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n = _
    rw [SSet.ι_chainComplexMap_f]
    congr 1
  change _ ≫ (SX ^ p : End _).f n ≫ π.f n = _
  rw [← hf, Category.assoc, ← Category.assoc (F.f n), ← hc', Category.assoc]
  rw [← simplexAffine_vertices N]
  apply iterated_subdivision_zero R N n p a (F.f n ≫ π.f n) 0 v BarycentricRefinement.root
  intro w hw
  obtain ⟨b, hb⟩ := hp p le_rfl _ (by simpa only [Nat.zero_add] using hw)
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  apply smallGenerator_zero_in_quotient
  have ht : range (simplexHom (X := X)
      ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) ((simplexAffine N).app (Opposite.op ⦋n⦌) w))) ⊆ O b := by
    rintro y ⟨x, rfl⟩
    let z := simplexBlend N w x.down
    change f z ∈ O b
    change z.down ∈ (fun x : K => f (ULift.up x)) ⁻¹' O b
    rw [← hEq]
    exact hb (simplex_affine_range_coords N n w x)
  exact ⟨b, ht.trans interior_subset⟩

private theorem smallChainIncl_quasiIso (k : Type u) [Field k] (X : TopCat.{u}) {ι : Type*} (V : ι → Set X)
    (hcover : (⋃ i, interior (V i)) = univ) :
    QuasiIso (smallChainIncl k X V) := by
  let A := smallChainIncl k X V
  let Q := cokernel A
  let π := cokernel.π A
  let S := smallChainSubdivision k X V
  haveI : Mono A := smallChainIncl_mono k X V
  apply quasiIso_of_acyclic_cokernel
  apply acyclic_of_locally_nilpotent_homotopic Q S (smallChainSubdivisionHomotopy k X V).symm
  apply locally_nilpotent_on_quotient_of_generators (TopCat.toSSet.obj X) Q π S
  intro n σ
  obtain ⟨p, hp⟩ := singular_generator_eventually_small k X V hcover n σ
  refine ⟨p, ?_⟩
  rw [show π.f n ≫ (S ^ p : End Q).f n =
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _).f n ≫ π.f n from
    congrArg (fun m => HomologicalComplex.Hom.f m n) (smallChainSubdivision_pow_fac k X V p)]
  exact hp



private abbrev smallSingularPair (X : TopCat.{u}) (V W : Set X) :=
  smallSingularSet X (fun b : Bool => if b then V else W)

private theorem smallSingularPair_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (h : interior V ∪ interior W = univ) :
    QuasiIso (SSet.chainComplexMap (smallSingularPair X V W).ι (ModuleCat.of k k)) := by
  apply smallChainIncl_quasiIso
  apply iUnion_eq_univ_iff.mpr
  intro x
  have hx : x ∈ interior V ∪ interior W := h.symm ▸ mem_univ _
  rcases hx with hx | hx
  · exact ⟨true, hx⟩
  · exact ⟨false, hx⟩

private lemma smallSingularPair_mem (X : TopCat.{u}) (V W : Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (smallSingularPair X V W).obj n ↔ range (simplexHom σ) ⊆ V ∨ range (simplexHom σ) ⊆ W := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

private lemma chainComplex_preserves_pushouts {k : Type u} [Field k] :
    PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj
      (ModuleCat.of k k)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    (((evaluation _ _).obj (Opposite.op ⦋n⦌)) ⋙ sigmaConst.obj (ModuleCat.of k k))
  infer_instance

private lemma subcomplex_isPushout {S : SSet.{u}} (A B : S.Subcomplex) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  apply IsPushout.of_forall_isPushout_app
  intro n
  have eq : Lattice.BicartSq (A.obj n ⊓ B.obj n) (A.obj n) (B.obj n) (A.obj n ⊔ B.obj n) :=
    ⟨rfl, rfl⟩
  exact Types.isPushout_of_bicartSq eq

private theorem relative_subcomplex_excision (k : Type u) [Field k] {S : SSet.{u}}
    (A B : S.Subcomplex) (h : QuasiIso (SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k))) :
    QuasiIso (cokernel.map
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) (ModuleCat.of k k))
      (SSet.chainComplexMap B.ι (ModuleCat.of k k))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) (ModuleCat.of k k))
      (SSet.chainComplexMap A.ι (ModuleCat.of k k))
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) := by
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let c := SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)
  let d := SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)
  let e := (A ⊔ B).ι
  letI := chainComplex_preserves_pushouts (k := k)
  have hp : IsPushout (F.map a) (F.map b) (F.map c) (F.map d) :=
    (subcomplex_isPushout A B).map F
  let f := cokernel.map (F.map a) (F.map d) (F.map b) (F.map c) hp.w
  have hd : F.map d ≫ F.map e = F.map B.ι := by
    rw [← F.map_comp]
    rfl
  let g := cokernel.map (F.map d) (F.map B.ι) (𝟙 _) (F.map e) (by simpa only [Category.id_comp] using hd)
  haveI : IsIso f := isIso_cokernel_map_of_isPushout hp
  have mapMono {P Q : SSet.{u}} (t : P ⟶ Q) [Mono t] : Mono (F.map t) := by
    haveI : Mono (Functor.whiskerRight t (sigmaConst.obj R)) := inferInstance
    exact Functor.map_mono (AlgebraicTopology.alternatingFaceMapComplex _)
      (Functor.whiskerRight t (sigmaConst.obj R))
  haveI : Mono (F.map d) := mapMono d
  haveI : Mono (F.map B.ι) := mapMono B.ι
  let K₁ := ShortComplex.mk (F.map d) (cokernel.π (F.map d)) (cokernel.condition _)
  let K₂ := ShortComplex.mk (F.map B.ι) (cokernel.π (F.map B.ι)) (cokernel.condition _)
  have h₁ : K₁.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have h₂ : K₂.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let φ : K₁ ⟶ K₂ :=
    { τ₁ := 𝟙 _
      τ₂ := F.map e
      τ₃ := g
      comm₁₂ := by change 𝟙 _ ≫ F.map B.ι = F.map d ≫ F.map e; rw [Category.id_comp, hd]
      comm₂₃ := by change F.map e ≫ cokernel.π _ = cokernel.π _ ≫ g; simp [g] }
  haveI : QuasiIso g := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ h₁ h₂
    (inferInstanceAs (QuasiIso (𝟙 _))) h
  have hf : f ≫ g =
      cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
        (by rw [← F.map_comp, ← F.map_comp]; rfl) := by
    apply (cancel_epi (cokernel.π (F.map a))).1
    simp only [f, g, Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc]
    rw [← F.map_comp_assoc]
    rfl
  rw [← hf]
  infer_instance

private abbrev supportedSingularSet (X : TopCat.{u}) (V : Set X) :=
  smallSingularPair X V V

private lemma supportedSingularSet_inf (X : TopCat.{u}) (V W : Set X) :
    supportedSingularSet X V ⊓ supportedSingularSet X W = supportedSingularSet X (V ∩ W) := by
  ext n σ
  change (_ ∈ (smallSingularPair X V V).obj _) ∧ (_ ∈ (smallSingularPair X W W).obj _) ↔
    _ ∈ (smallSingularPair X (V ∩ W) (V ∩ W)).obj _
  simp only [smallSingularPair_mem, or_self, subset_inter_iff]

private lemma supportedSingularSet_sup (X : TopCat.{u}) (V W : Set X) :
    supportedSingularSet X V ⊔ supportedSingularSet X W = smallSingularPair X V W := by
  ext n σ
  change (_ ∈ (smallSingularPair X V V).obj _) ∨ (_ ∈ (smallSingularPair X W W).obj _) ↔
    _ ∈ (smallSingularPair X V W).obj _
  simp only [smallSingularPair_mem, or_self]

private noncomputable def supportedSingularIso (X : TopCat.{u}) (V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ≅ (supportedSingularSet X V).toSSet := by
  let i : TopCat.of V ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let S := supportedSingularSet X V
  haveI : Mono i := (TopCat.mono_iff_injective i).2 Subtype.val_injective
  let a := TopCat.toSSet.map i
  have m (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (TopCat.of V)).obj n) :
      a.app n σ ∈ S.obj n := (smallSingularPair_mem X V V _).2 <| Or.inl (by
    rintro _ ⟨x, rfl⟩
    exact (simplexHom (X := TopCat.of V) σ x).property)
  let b : TopCat.toSSet.obj (TopCat.of V) ⟶ S.toSSet :=
    { app := fun n => TypeCat.ofHom fun σ => ⟨a.app n σ, m n σ⟩
      naturality := fun n l f => by
        ext σ
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (a.naturality f) σ }
  haveI : ∀ n, IsIso (b.app n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro p q h
      have hm := (TopCat.mono_iff_injective i).1 (inferInstance : Mono i)
      apply ULift.ext
      apply TopCat.ext
      intro x
      apply hm
      exact ConcreteCategory.congr_hom (congrArg ULift.down (congrArg Subtype.val h)) x
    · intro ⟨σ, hσ⟩
      let g := simplexHom σ
      have hg : range g ⊆ V := ((smallSingularPair_mem X V V σ).1 hσ).elim id id
      let τ : (TopCat.toSSet.obj (TopCat.of V)).obj n :=
        ULift.up (TopCat.ofHom ⟨fun x => ⟨g x, hg (mem_range_self x)⟩,
          g.hom.continuous.subtype_mk _⟩)
      exact ⟨τ, rfl⟩
  exact @asIso _ _ _ _ b (NatIso.isIso_of_isIso_app b)

private abbrev subspaceIncl (X : TopCat.{u}) (V : Set X) : TopCat.of V ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev subspaceMap (X : TopCat.{u}) {V W : Set X} (h : V ⊆ W) :
    TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

private lemma supportedSingularIso_comp (X : TopCat.{u}) (V : Set X) :
    (supportedSingularIso X V).hom ≫ (supportedSingularSet X V).ι =
      TopCat.toSSet.map (subspaceIncl X V) := by
  unfold supportedSingularIso
  rfl

private lemma subspace_excision_square (X : TopCat.{u}) (V W : Set X) :
    subspaceMap X (inter_subset_left : V ∩ W ⊆ V) ≫ subspaceIncl X V =
      subspaceMap X (inter_subset_right : V ∩ W ⊆ W) ≫ subspaceIncl X W :=
  TopCat.ext fun _ => rfl

private noncomputable abbrev fieldChains (k : Type u) [Field k] :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (singularChainComplexFunctor _).obj (ModuleCat.of k k)

private theorem relative_excision_of_interior_cover (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (hcov : interior V ∪ interior W = univ) :
    QuasiIso (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ W ⊆ V)))
      ((fieldChains k).map (subspaceIncl X W))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ W ⊆ W)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V W))) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)
  let G := TopCat.toSSet
  let A := supportedSingularSet X V
  let B := supportedSingularSet X W
  let f := subspaceMap X (inter_subset_left : V ∩ W ⊆ V)
  let g := subspaceMap X (inter_subset_right : V ∩ W ⊆ W)
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let I := supportedSingularIso X V
  let J := supportedSingularIso X W
  let hEq : supportedSingularSet X (V ∩ W) = A ⊓ B := (supportedSingularSet_inf X V W).symm
  let L := supportedSingularIso X (V ∩ W) ≪≫
    eqToIso (congrArg (fun S : (TopCat.toSSet.obj X).Subcomplex => S.toSSet) hEq)
  have hL : L.hom ≫ (A ⊓ B).ι = G.map (subspaceIncl X (V ∩ W)) := by
    have e (S T : (G.obj X).Subcomplex) (h : S = T) :
        eqToHom (congrArg (fun P : (G.obj X).Subcomplex => P.toSSet) h) ≫ T.ι = S.ι := by
      subst T
      simp
    change (_ ≫ eqToHom (congrArg _ hEq)) ≫ (A ⊓ B).ι = _
    rw [Category.assoc, e _ _ hEq, supportedSingularIso_comp]
  have hfa : G.map f ≫ I.hom = L.hom ≫ a := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hgb : G.map g ≫ J.hom = L.hom ≫ b := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hI : I.hom ≫ A.ι = G.map (subspaceIncl X V) := supportedSingularIso_comp X V
  have hJ : J.hom ≫ B.ι = G.map (subspaceIncl X W) := supportedSingularIso_comp X W
  let e₀ := cokernel.mapIso (F.map (G.map f)) (F.map a) (F.mapIso L) (F.mapIso I)
    (by simp only [Functor.mapIso_hom, ← F.map_comp, hfa])
  let e₁ := cokernel.mapIso (F.map (G.map (subspaceIncl X W))) (F.map B.ι) (F.mapIso J)
    (Iso.refl _) (by simp only [Functor.mapIso_hom, Category.comp_id, Iso.refl_hom,
      ← F.map_comp, hJ])
  have hsmall : QuasiIso (SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k)) := by
    change QuasiIso (SSet.chainComplexMap (supportedSingularSet X V ⊔ supportedSingularSet X W).ι
      (ModuleCat.of k k))
    rw [supportedSingularSet_sup]
    exact smallSingularPair_quasiIso k X V W hcov
  let t := cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
    (by rw [← F.map_comp, ← F.map_comp]; rfl)
  haveI : QuasiIso t := relative_subcomplex_excision k A B hsmall
  have ht : cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V)))
      (by rw [← F.map_comp, ← F.map_comp, ← G.map_comp, ← G.map_comp]; rfl) =
        e₀.hom ≫ t ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).1
    apply (cancel_epi (cokernel.π (F.map (G.map f)))).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc, e₀, e₁, t,
      cokernel.mapIso_hom, Functor.mapIso_hom, Iso.refl_hom, cokernel.π_desc_assoc,
      Category.id_comp, ← F.map_comp_assoc, hI, cokernel.π_desc]
  change QuasiIso (cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V))) _)
  rw [ht]
  infer_instance

private theorem relative_excision (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W) (hcov : V ∪ W = univ) :
    QuasiIso (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ W ⊆ V)))
      ((fieldChains k).map (subspaceIncl X W))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ W ⊆ W)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V W))) :=
  relative_excision_of_interior_cover k X V W (by simpa only [hV.interior_eq, hW.interior_eq] using hcov)

private theorem local_puncture_excision (k : Type u) [Field k] (X : TopCat.{u}) [T1Space X]
    (x : X) (V : Set X) (hV : IsOpen V) (hx : x ∈ V) :
    QuasiIso (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ {x}ᶜ ⊆ V)))
      ((fieldChains k).map (subspaceIncl X ({x}ᶜ : Set X)))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ {x}ᶜ ⊆ {x}ᶜ)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V ({x}ᶜ : Set X)))) :=
  relative_excision k X V {x}ᶜ hV isClosed_singleton.isOpen_compl
    (eq_univ_iff_forall.mpr fun y => by
      by_cases h : y = x
      · subst y
        exact Or.inl hx
      · exact Or.inr h)


private noncomputable def isColimit_of_injective_jointly_surjective {J : Type u} [Category J]
    [IsFiltered J] {F : J ⥤ Type u} (s : Cocone F)
    (hinj : ∀ j, Function.Injective (s.ι.app j))
    (hsurj : ∀ y : s.pt, ∃ (j : J) (a : F.obj j), s.ι.app j a = y) : IsColimit s := by
  let d := colimit.desc F s
  haveI : IsIso d := (ConcreteCategory.isIso_iff_bijective d).2 (by
    constructor
    · intro x y h
      obtain ⟨i, a, rfl⟩ := Types.jointly_surjective' x
      obtain ⟨j, b, rfl⟩ := Types.jointly_surjective' y
      apply (Types.FilteredColimit.colimit_eq_iff F).2
      let l := IsFiltered.max i j
      let f : i ⟶ l := IsFiltered.leftToMax i j
      let g : j ⟶ l := IsFiltered.rightToMax i j
      refine ⟨l, f, g, hinj l ?_⟩
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, s.w, s.w]
      simpa only [d, ← ConcreteCategory.comp_apply, colimit.ι_desc] using h
    · intro y
      obtain ⟨j, a, rfl⟩ := hsurj y
      exact ⟨colimit.ι F j a, by rw [← ConcreteCategory.comp_apply, colimit.ι_desc]⟩)
  exact IsColimit.ofIsoColimit (colimit.isColimit F)
    (Cocone.ext (asIso d) (fun j => colimit.ι_desc s j))

private def complementsAt (X : TopCat.{u}) (x : X) : (OpenNhds x)ᵒᵖ ⥤ TopCat.{u} :=
  (OpenNhds.inclusion x).op ⋙ openComplement X

private def complementsAtToPuncture (X : TopCat.{u}) (x : X) :
    complementsAt X x ⟶ (Functor.const _).obj (TopCat.of ({x}ᶜ : Set X)) where
  app U := subspaceMap X (fun _ h hn => h (Set.mem_singleton_iff.mp hn ▸ U.unop.2))
  naturality U V f := TopCat.ext fun _ => rfl

private noncomputable def complementsAtSingularCocone (X : TopCat.{u}) (x : X) :
    Cocone (complementsAt X x ⋙ TopCat.toSSet) where
  pt := TopCat.toSSet.obj (TopCat.of ({x}ᶜ : Set X))
  ι := Functor.whiskerRight (complementsAtToPuncture X x) TopCat.toSSet

private noncomputable def complementsAtSingularIsColimit (X : TopCat.{u}) [T2Space X] (x : X) :
    IsColimit (complementsAtSingularCocone X x) := by
  apply evaluationJointlyReflectsColimits
  intro n
  apply isColimit_of_injective_jointly_surjective
  · intro U
    let f := (complementsAtToPuncture X x).app U
    haveI : Mono f := (TopCat.mono_iff_injective f).2 (fun a b h =>
      Subtype.ext (congrArg (fun z : ({x}ᶜ : Set X) => (z : X)) h))
    exact (mono_iff_injective _).1 (inferInstanceAs (Mono ((TopCat.toSSet.map f).app n)))
  · intro σ
    let g := simplexHom (X := TopCat.of ({x}ᶜ : Set X)) σ
    letI : CompactSpace (SimplexCategory.toTop.{u}.obj n.unop) :=
      inferInstanceAs (CompactSpace (ULift (stdSimplex ℝ (Fin (n.unop.len + 1)))))
    let K := range (fun t => (g t : X))
    have hK : IsClosed K := (isCompact_range (continuous_subtype_val.comp g.hom.continuous)).isClosed
    have hx : x ∈ Kᶜ := by
      rintro ⟨y, hy⟩
      exact (g y).2 (Set.mem_singleton_iff.mpr hy)
    let U : OpenNhds x := ⟨⟨Kᶜ, hK.isOpen_compl⟩, hx⟩
    let ψ : ((complementsAt X x ⋙ TopCat.toSSet).obj (op U)).obj n :=
      ULift.up (TopCat.ofHom ⟨fun t => ⟨(g t : X), fun ht => ht (mem_range_self t)⟩,
        (continuous_subtype_val.comp g.hom.continuous).subtype_mk _⟩)
    exact ⟨op U, ψ, rfl⟩

private lemma chainComplex_preserves_colimits_of_shape {k : Type u} [Field k]
    (J : Type u) [Category J] :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj
      (ModuleCat.of k k)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    (((evaluation _ _).obj (op ⦋n⦌)) ⋙ sigmaConst.obj (ModuleCat.of k k))
  infer_instance

private noncomputable def complementsAtChainsIsColimit (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (x : X) :
    IsColimit (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).mapCocone
      (complementsAtSingularCocone X x)) := by
  letI := chainComplex_preserves_colimits_of_shape (k := k) (OpenNhds x)ᵒᵖ
  exact isColimitOfPreserves _ (complementsAtSingularIsColimit X x)

private noncomputable def colimitCokernelIso {J C : Type*} [Category* J] [Category* C]
    [Abelian C] [HasColimitsOfShape J C] [IsConnected J]
    {D : J ⥤ C} {A : C} (a : D ⟶ (Functor.const J).obj A)
    {s : Cocone D} (hs : IsColimit s) {m : s.pt ⟶ A}
    (hm : ∀ j, s.ι.app j ≫ m = a.app j) :
    colimit (cokernel a) ≅ cokernel m := by
  let G := (colim : (J ⥤ C) ⥤ C)
  let e : colimit D ≅ s.pt := (colimit.isColimit D).coconePointUniqueUpToIso hs
  let f : colimit ((Functor.const J).obj A) ≅ A := (colimit.isColimit ((Functor.const J).obj A)).coconePointUniqueUpToIso
    (isColimitConstCocone J A)
  have h : G.map a ≫ f.hom = e.hom ≫ m := by
    apply colimit.hom_ext
    intro j
    have he : colimit.ι D j ≫ e.hom = s.ι.app j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
    have hf : colimit.ι ((Functor.const J).obj A) j ≫ f.hom = 𝟙 A :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
    rw [colimit.ι_map_assoc, hf, ← Category.assoc, he, hm]
    exact Category.comp_id _
  let hc := isColimitOfHasCokernelOfPreservesColimit G a
  exact (hc.coconePointUniqueUpToIso (cokernelIsCokernel (G.map a))) ≪≫
    cokernel.mapIso (G.map a) m e f h

private noncomputable abbrev relativePresheafChains (k : Type u) [Field k] (X : TopCat.{u}) :
    (Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (Functor.whiskerRight (complementInclusion X) (fieldChains k))

private noncomputable abbrev pointRelativeChains (k : Type u) [Field k] (X : TopCat.{u})
    (x : X) : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel ((fieldChains k).map (subspaceIncl X ({x}ᶜ : Set X)))

private noncomputable def relativePresheafChains_stalkIso (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (x : X) :
    TopCat.Presheaf.stalk (relativePresheafChains k X) x ≅ pointRelativeChains k X x := by
  let J := (OpenNhds x)ᵒᵖ
  let F := fieldChains k
  let P := (OpenNhds.inclusion x).op
  let a := Functor.whiskerRight (complementInclusion X) F
  let b₀ := Functor.whiskerLeft P a
  let I := Functor.isoWhiskerLeft P (Functor.constComp _ X F)
  let b := b₀ ≫ I.hom
  let G := (Functor.whiskeringLeft _ _ (ChainComplex (ModuleCat.{u} k) ℕ)).obj P
  let s := ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).mapCocone
    (complementsAtSingularCocone X x)
  let m := F.map (subspaceIncl X ({x}ᶜ : Set X))
  have hs : IsColimit s := complementsAtChainsIsColimit k X x
  have hm (j : J) : s.ι.app j ≫ m = b.app j := by
    change F.map ((complementsAtToPuncture X x).app j) ≫ m = F.map _ ≫ 𝟙 _
    rw [← F.map_comp, Category.comp_id]
    rfl
  let e : G.obj (cokernel a) ≅ cokernel b₀ :=
    (asIso (cokernelComparison a G)).symm
  let e' := cokernel.mapIso b₀ b (Iso.refl _) I (by simp [b])
  exact (colim.mapIso (e ≪≫ e')) ≪≫ colimitCokernelIso b hs hm

private noncomputable def filtered_colimit_homology_iso (k : Type u) [Field k]
    {J : Type u} [Category J] [IsFiltered J]
    (D : J ⥤ ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    colimit (D ⋙ homologyFunctor _ _ n) ≅ (colimit D).homology n := by
  let C := ModuleCat.{u} k
  let c := ComplexShape.down ℕ
  let i := c.prev n
  let j := c.next n
  let ev := HomologicalComplex.eval C c
  let d (a b : ℕ) : D ⋙ ev a ⟶ D ⋙ ev b :=
    { app := fun x => (D.obj x).d a b
      naturality := fun _ _ f => (D.map f).comm a b }
  let S := ShortComplex.mk (d i n) (d n j) (by
    apply NatTrans.ext
    funext x
    exact (D.obj x).d_comp_d i n j)
  let E := evaluation J C
  let H := HomologicalComplex.homologyFunctor C c n
  let e : D ⋙ H ≅ S.homology := NatIso.ofComponents
    (fun x => ((S.mapHomologyIso (E.obj x)) : (D.obj x).homology n ≅ _))
    (fun {x y} f => by
      let τ := E.map f
      change ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso (E.obj y)).hom =
        (S.mapHomologyIso (E.obj x)).hom ≫ τ.app S.homology
      rw [S.homologyMap_mapNatTrans τ]
      simp)
  let G := (colim : (J ⥤ C) ⥤ C)
  haveI : G.PreservesHomology := inferInstance
  let ec (a : ℕ) : colimit (D ⋙ ev a) ≅ (colimit D).X a :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitOfPreserves (ev a) (colimit.isColimit D))
  have hcomp (a b : ℕ) : (ec a).hom ≫ (colimit D).d a b =
      G.map (d a b) ≫ (ec b).hom := by
    apply colimit.hom_ext
    intro x
    have he (r : ℕ) : colimit.ι (D ⋙ ev r) x ≫ (ec r).hom = (colimit.ι D x).f r :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
    rw [← Category.assoc, he, colimit.ι_map_assoc, he]
    exact (colimit.ι D x).comm a b
  let esc : S.map G ≅ (colimit D).sc n :=
    ShortComplex.isoMk (ec i) (ec n) (ec j) (hcomp i n) (hcomp n j)
  exact (G.mapIso e) ≪≫ (S.mapHomologyIso G).symm ≪≫
    (ShortComplex.homologyFunctor C).mapIso esc

private noncomputable def orientationSheaf_stalkIso (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (x : X) (n : ℕ) :
    (TopCat.Presheaf.stalk (orientationSheaf k X n).1 x) ≅ (pointRelativeChains k X x).homology n := by
  let P := relativePresheafChains k X
  let G := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n
  let Q := P ⋙ G
  let E := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x
  let a := E.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) Q)
  haveI : IsIso a := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q
  exact (asIso a).symm ≪≫ filtered_colimit_homology_iso k ((OpenNhds.inclusion x).op ⋙ P) n ≪≫
    G.mapIso (relativePresheafChains_stalkIso k X x)


private theorem puncture_starConvex {E : Type u} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {x a : E} (hK : Convex ℝ K) (ha : a ∈ K) (ℓ : E →ₗ[ℝ] ℝ)
    (hmin : ∀ z ∈ K, ℓ x ≤ ℓ z) (hlt : ℓ x < ℓ a) :
    StarConvex ℝ a (K \ {x}) := by
  intro y hy t s ht hs hsum
  refine ⟨hK ha hy.1 ht hs hsum, ?_⟩
  intro hz
  have heq : t • a + s • y = x := Set.mem_singleton_iff.mp hz
  by_cases hzero : t = 0
  · have hsone : s = 1 := by linarith
    exact hy.2 (Set.mem_singleton_iff.mpr (by simpa [hzero, hsone] using heq))
  · have hw : t * ℓ x < t * ℓ a :=
      mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne ht (Ne.symm hzero))
    have hv : s * ℓ x ≤ s * ℓ y := mul_le_mul_of_nonneg_left (hmin y hy.1) hs
    have hvalue : t * ℓ a + s * ℓ y = ℓ x := by
      simpa [smul_eq_mul] using congrArg ℓ heq
    have hnormal : t * ℓ x + s * ℓ x = ℓ x := by rw [← add_mul, hsum, one_mul]
    linarith

private theorem homotopic_of_contractible_target {X Y : TopCat.{u}}
    [ContractibleSpace Y] (f g : X ⟶ Y) :
    Nonempty (TopCat.Homotopy f g) := by
  obtain ⟨p, h⟩ := id_nullhomotopic Y
  have hc (l : X ⟶ Y) : l.hom.Homotopic (ContinuousMap.const X p) := by
    simpa using h.comp (ContinuousMap.Homotopic.refl l.hom)
  exact (hc f).trans (hc g).symm

private theorem chain_quasiIso_of_contractible {C : Type*} [Category C] [Abelian C]
    [HasCoproducts.{u} C] (R : C) {X Y : TopCat.{u}}
    [ContractibleSpace X] [ContractibleSpace Y] (f : X ⟶ Y) :
    QuasiIso (((singularChainComplexFunctor C).obj R).map f) := by
  let F := (singularChainComplexFunctor C).obj R
  obtain ⟨a, _⟩ := id_nullhomotopic X
  let g : Y ⟶ X := TopCat.ofHom (ContinuousMap.const Y a)
  obtain ⟨p⟩ := homotopic_of_contractible_target (f ≫ g) (𝟙 X)
  obtain ⟨q⟩ := homotopic_of_contractible_target (g ≫ f) (𝟙 Y)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (HomologicalComplex.homologyMap (F.map f) n)
  refine ⟨⟨HomologicalComplex.homologyMap (F.map g) n, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← F.map_comp,
      p.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← F.map_comp,
      q.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, HomologicalComplex.homologyMap_id]

private theorem puncture_relative_acyclic {C : Type*} [Category C] [Abelian C]
    [HasCoproducts.{u} C] (R : C)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {x a : E}
    (hK : Convex ℝ K) (ha : a ∈ K) (ℓ : E →ₗ[ℝ] ℝ)
    (hmin : ∀ z ∈ K, ℓ x ≤ ℓ z) (hlt : ℓ x < ℓ a) :
    (cokernel (((singularChainComplexFunctor C).obj R).map
      (TopCat.ofHom ⟨Set.inclusion (Set.diff_subset : K \ {x} ⊆ K),
        continuous_inclusion _⟩))).Acyclic := by
  let f : TopCat.of ↥(K \ {x}) ⟶ TopCat.of K :=
    TopCat.ofHom ⟨Set.inclusion Set.diff_subset, continuous_inclusion _⟩
  letI : ContractibleSpace (TopCat.of K) := hK.contractibleSpace ⟨a, ha⟩
  have hap : a ∈ K \ {x} :=
    ⟨ha, fun h => (ne_of_gt hlt) (congrArg ℓ (Set.mem_singleton_iff.mp h))⟩
  letI : ContractibleSpace (TopCat.of ↥(K \ {x})) :=
    (puncture_starConvex hK ha ℓ hmin hlt).contractibleSpace ⟨a, hap⟩
  letI : Mono f := (TopCat.mono_iff_injective f).2 (Set.inclusion_injective (Set.diff_subset : K \ {x} ⊆ K))
  let m := ((singularChainComplexFunctor C).obj R).map f
  haveI : Mono m := Functor.map_mono _ _
  have hs : (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact :=
    { exact := ShortComplex.exact_cokernel m }
  exact hs.acyclic_X₃ (chain_quasiIso_of_contractible R f)

private theorem pointRelativeChains_acyclic_of_contractible_nhd
    (k : Type u) [Field k] (X : TopCat.{u}) [T1Space X]
    (x : X) (V : Set X) (hV : IsOpen V) (hx : x ∈ V)
    [ContractibleSpace V] [ContractibleSpace (V ∩ {x}ᶜ : Set X)] :
    (pointRelativeChains k X x).Acyclic := by
  let f := subspaceMap X (inter_subset_left : V ∩ {x}ᶜ ⊆ V)
  let a := (fieldChains k).map f
  letI : Mono f := (TopCat.mono_iff_injective f).2 (Set.inclusion_injective (inter_subset_left : V ∩ {x}ᶜ ⊆ V))
  letI : Mono a := Functor.map_mono _ _
  have hs : (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).ShortExact :=
    { exact := ShortComplex.exact_cokernel a }
  have ha : (cokernel a).Acyclic := hs.acyclic_X₃
    (chain_quasiIso_of_contractible (ModuleCat.of k k) f)
  let t : cokernel a ⟶ pointRelativeChains k X x := cokernel.map a
    ((fieldChains k).map (subspaceIncl X ({x}ᶜ : Set X)))
    ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ {x}ᶜ ⊆ {x}ᶜ)))
    ((fieldChains k).map (subspaceIncl X V))
    (by simpa only [a, f, ← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V ({x}ᶜ : Set X)))
  letI : QuasiIso t := local_puncture_excision k X x V hV hx
  intro q
  apply (exactAt_iff_isZero_homology _ _).2
  letI : IsIso (homologyMap t q) := (quasiIsoAt_iff_isIso_homologyMap t q).mp inferInstance
  exact (ha q).isZero_homology.of_iso (asIso (homologyMap t q)).symm

noncomputable local instance (m : ℕ) [NeZero m] : MetricSpace (EuclideanHalfSpace m) :=
  inferInstanceAs (MetricSpace {z : EuclideanSpace ℝ (Fin m) // 0 ≤ z 0})

private def halfBallHomeomorph (m : ℕ) [NeZero m] (p : EuclideanHalfSpace m)
    (r : ℝ) (s : Set (EuclideanSpace ℝ (Fin m))) :
    ↥(Metric.ball p r ∩ (Subtype.val : EuclideanHalfSpace m → _) ⁻¹' s) ≃ₜ
      ↥((Metric.ball p.val r ∩ {z | 0 ≤ z 0}) ∩ s) where
  toFun z := ⟨z.val.val, ⟨⟨z.property.1, z.val.property⟩, z.property.2⟩⟩
  invFun z := ⟨⟨z.val, z.property.1.2⟩, ⟨z.property.1.1, z.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem halfBall_contractible (m : ℕ) [NeZero m] (p : EuclideanHalfSpace m)
    (r : ℝ) (hr : 0 < r) : ContractibleSpace (Metric.ball p r) := by
  let H : Set (EuclideanSpace ℝ (Fin m)) := {z | 0 ≤ z 0}
  let K := Metric.ball p.val r ∩ H
  have hK : Convex ℝ K := (convex_ball _ _).inter (EuclideanHalfSpace.convex (n := m))
  letI : ContractibleSpace K := hK.contractibleSpace
    ⟨p.val, ⟨Metric.mem_ball_self hr, p.property⟩⟩
  let e : ↥(Metric.ball p r) ≃ₜ K :=
    (Homeomorph.setCongr (by rw [preimage_univ, inter_univ])).symm |>.trans
      (halfBallHomeomorph m p r univ) |>.trans (Homeomorph.setCongr (inter_univ K))
  exact e.contractibleSpace

private theorem halfBall_punctured_contractible (m : ℕ) [NeZero m]
    (p : EuclideanHalfSpace m) (hp : p.val 0 = 0) (r : ℝ) (hr : 0 < r) :
    ContractibleSpace (Metric.ball p r ∩ {p}ᶜ : Set (EuclideanHalfSpace m)) := by
  let H : Set (EuclideanSpace ℝ (Fin m)) := {z | 0 ≤ z 0}
  let K := Metric.ball p.val r ∩ H
  let a := p.val + (PiLp.single 2 (0 : Fin m) (r / 2) : EuclideanSpace ℝ (Fin m))
  let ℓ := EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin m)
  have hK : Convex ℝ K := (convex_ball _ _).inter (EuclideanHalfSpace.convex (n := m))
  have ha₀ : a 0 = r / 2 := by simp [a, PiLp.single_apply, hp]
  have ha : a ∈ K := by
    refine ⟨?_, ?_⟩
    · change ‖p.val + PiLp.single 2 (0 : Fin m) (r / 2) - p.val‖ < r
      rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 ≤ a 0
      rw [ha₀]
      linarith
  have hlt : ℓ p.val < ℓ a := by
    change p.val 0 < a 0
    rw [hp, ha₀]
    linarith
  have hap : a ∈ K ∩ {p.val}ᶜ :=
    ⟨ha, fun h => (ne_of_gt hlt) (congrArg ℓ (Set.mem_singleton_iff.mp h))⟩
  letI : ContractibleSpace (K ∩ {p.val}ᶜ : Set _) :=
    (puncture_starConvex hK ha ℓ (fun z hz => by change p.val 0 ≤ z 0; rw [hp]; exact hz.2)
      hlt).contractibleSpace ⟨a, hap⟩
  have hsets : {p}ᶜ = (Subtype.val : EuclideanHalfSpace m → _) ⁻¹' {p.val}ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_singleton_iff, mem_preimage]
    exact not_congr Subtype.ext_iff
  let e := (Homeomorph.setCongr (congrArg (Metric.ball p r ∩ ·) hsets)).trans
    (halfBallHomeomorph m p r {p.val}ᶜ)
  exact e.contractibleSpace

private theorem chart_zero_pointRelativeChains_acyclic
    (k : Type u) [Field k] (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [NeZero m] (e : OpenPartialHomeomorph X (EuclideanHalfSpace m))
    (x : X) (hx : x ∈ e.source) (hzero : (e x).val 0 = 0) :
    (pointRelativeChains k X x).Acyclic := by
  let p := e x
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp e.open_target p (e.map_source hx)
  let S := Metric.ball p r
  let V := e.symm '' S
  have hxV : x ∈ V := ⟨p, Metric.mem_ball_self hr, e.left_inv hx⟩
  let g := e.symm.homeomorphOfImageSubsetSource hs rfl
  letI := halfBall_contractible m p r hr
  letI : ContractibleSpace V := g.symm.contractibleSpace
  letI := halfBall_punctured_contractible m p hzero r hr
  have himage : e.symm '' (S ∩ {p}ᶜ) = V ∩ {x}ᶜ := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hy, ?_⟩
      intro h
      apply hyp
      rw [mem_singleton_iff]
      exact (e.right_inv (hs hy)).symm.trans (congrArg e (mem_singleton_iff.mp h))
    · rintro ⟨⟨y, hy, rfl⟩, hyx⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      intro h
      exact hyx (mem_singleton_iff.mpr
        ((congrArg e.symm (mem_singleton_iff.mp h)).trans (e.left_inv hx)))
  let g' := e.symm.homeomorphOfImageSubsetSource (inter_subset_left.trans hs) himage
  letI : ContractibleSpace (V ∩ {x}ᶜ : Set X) := g'.symm.contractibleSpace
  exact pointRelativeChains_acyclic_of_contractible_nhd k X x V
    (e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hs) hxV

private theorem orientation_stalk_isZero_at_boundary
    (k : Type u) [Field k] (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (x : X) (hx : x ∈ manifoldBoundary X (m + 1)) (q : ℕ) :
    IsZero (TopCat.Presheaf.stalk (orientationSheaf k X q).1 x) := by
  change (modelWithCornersEuclideanHalfSpace (m + 1)).IsBoundaryPoint x at hx
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at hx
  let e := chartAt (EuclideanHalfSpace (m + 1)) x
  have h₀ : (e x).val 0 = 0 := Eq.symm hx
  have ha := chart_zero_pointRelativeChains_acyclic k X (m + 1) e x (mem_chart_source _ _) h₀
  exact (ha q).isZero_homology.of_iso (orientationSheaf_stalkIso k X x q)


private theorem bounded_of_homology_zero {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : CochainComplex C ℤ) [K.IsGE 0] (F : C)
    (hpos : ∀ q : ℤ, 0 < q → IsZero (K.homology q))
    (h0 : Nonempty (K.homology 0 ≅ F)) : isBoundedDerivedIsomorphic K F := by
  have hK : K.IsLE 0 := by
    rw [CochainComplex.isLE_iff]
    intro q hq
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hpos q hq)
  let L := DerivedCategory.Q.obj K
  have hL : DerivedCategory.TStructure.t.bounded L :=
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  obtain ⟨a⟩ := h0
  let b : K.homology 0 ≅ Y :=
    ((DerivedCategory.homologyFunctorFactors C 0).app K).symm ≪≫
    (DerivedCategory.homologyFunctor C 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app Y
  refine ⟨hL, ⟨DerivedCategory.TStructure.t.bounded.fullyFaithfulι.preimageIso ?_⟩⟩
  exact e ≪≫ (DerivedCategory.singleFunctor C 0).mapIso (b.symm ≪≫ a)

private theorem stalkwise_bounded (k : Type u) [Field k] {D : TopCat.{u}}
    [HasDerivedCategory (D.Sheaf (ModuleCat.{u} k))]
    (K : CochainComplex (D.Sheaf (ModuleCat.{u} k)) ℤ) [K.IsGE 0]
    (F : D.Sheaf (ModuleCat.{u} k)) (f : K.homology 0 ⟶ F)
    (hpos : ∀ (q : ℤ), 0 < q → ∀ x : D,
      IsZero ((TopCat.Sheaf.forget (ModuleCat.{u} k) D ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj (K.homology q)))
    (h0 : ∀ x : D, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map f.1)) :
    isBoundedDerivedIsomorphic K F := by
  haveI := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso f).2 h0
  exact bounded_of_homology_zero K F
    (fun q hq => (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 (hpos q hq))
    ⟨asIso f⟩

private theorem bounded_of_empty (k : Type u) [Field k] {D : TopCat.{u}} [IsEmpty D]
    [HasDerivedCategory (D.Sheaf (ModuleCat.{u} k))]
    (K : CochainComplex (D.Sheaf (ModuleCat.{u} k)) ℤ) [K.IsGE 0]
    (F : D.Sheaf (ModuleCat.{u} k)) : isBoundedDerivedIsomorphic K F := by
  exact stalkwise_bounded k K F 0 (fun _ _ x => isEmptyElim x) (fun x => isEmptyElim x)

private theorem inverse_image_isGE (k : Type u) [Field k] {U X D : TopCat.{u}}
    (i : U ⟶ X) (j : D ⟶ X) (F : U.Sheaf (ModuleCat.{u} k)) :
    (inverseImageDerivedDirectImage k i j F).IsGE 0 := by
  unfold inverseImageDerivedDirectImage
  infer_instance

private theorem dimension_zero (k : Type u) [Field k] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (HalfSpaceModel 0) M] :
    let B := manifoldBoundary M 0
    let U := TopCat.of (Bᶜ : Set M)
    let D := TopCat.of B
    let X := TopCat.of M
    let i : U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let j : D ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    letI := HasDerivedCategory.standard (D.Sheaf (ModuleCat.{u} k))
    isBoundedDerivedIsomorphic
      (inverseImageDerivedDirectImage k i j (orientationSheaf k U 0))
      (orientationSheaf k D (0 - 1)) := by
  let B := manifoldBoundary M 0
  let D := TopCat.of B
  let U := TopCat.of (Bᶜ : Set M)
  let X := TopCat.of M
  let i : U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : D ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  letI : IsEmpty D := by
    change IsEmpty ((∅ : Set M) : Type u)
    infer_instance
  letI := HasDerivedCategory.standard (D.Sheaf (ModuleCat.{u} k))
  letI := inverse_image_isGE k i j (orientationSheaf k U 0)
  exact bounded_of_empty k (inverseImageDerivedDirectImage k i j (orientationSheaf k U 0))
    (orientationSheaf k D (0 - 1))


private noncomputable abbrev pairChains (k : Type u) [Field k] {A X : TopCat.{u}}
    (f : A ⟶ X) : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel ((fieldChains k).map f)

private noncomputable def pairChainMap (k : Type u) [Field k]
    {A X B Y : TopCat.{u}} {f : A ⟶ X} {g : B ⟶ Y}
    (a : A ⟶ B) (b : X ⟶ Y) (w : f ≫ b = a ≫ g) :
    pairChains k f ⟶ pairChains k g :=
  cokernel.map ((fieldChains k).map f) ((fieldChains k).map g)
    ((fieldChains k).map a) ((fieldChains k).map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])

private theorem pairChainMap_quasiIso (k : Type u) [Field k]
    {A X B Y : TopCat.{u}} {f : A ⟶ X} {g : B ⟶ Y} [Mono f] [Mono g]
    (a : A ⟶ B) (b : X ⟶ Y) (w : f ≫ b = a ≫ g)
    (ha : QuasiIso ((fieldChains k).map a)) (hb : QuasiIso ((fieldChains k).map b)) :
    QuasiIso (pairChainMap k a b w) := by
  let F := fieldChains k
  let S := ShortComplex.mk (F.map f) (cokernel.π (F.map f)) (cokernel.condition _)
  let T := ShortComplex.mk (F.map g) (cokernel.π (F.map g)) (cokernel.condition _)
  let φ : S ⟶ T :=
    { τ₁ := F.map a
      τ₂ := F.map b
      τ₃ := pairChainMap k a b w
      comm₁₂ := by
        change F.map a ≫ F.map g = F.map f ≫ F.map b
        rw [← F.map_comp, ← F.map_comp, w]
      comm₂₃ := by
        change F.map b ≫ cokernel.π _ = cokernel.π _ ≫ pairChainMap k a b w
        simp [pairChainMap, F] }
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS hT ha hb

private theorem chain_quasiIso_of_homotopyInverse (k : Type u) [Field k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (p : TopCat.Homotopy (f ≫ g) (𝟙 X)) (q : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso ((fieldChains k).map f) := by
  let F := fieldChains k
  let R := ModuleCat.of k k
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨homologyMap (F.map g) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, ← F.map_comp,
      p.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, homologyMap_id]
  · rw [← homologyMap_comp, ← F.map_comp,
      q.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, homologyMap_id]

private theorem tripleExact_shortExact {C : Type*} [Category* C] [Abelian C]
    {A B X : C} (f : A ⟶ B) (g : B ⟶ X) [Mono g] :
    ((kernelCokernelCompSequence_exact f g).sc 3).ShortExact := by
  have p : IsPullback f (𝟙 _) g (f ≫ g) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  refine { exact := (kernelCokernelCompSequence_exact f g).exact 3 (by decide)
           mono_f := ?_
           epi_g := ?_ }
  · exact Abelian.mono_cokernel_map_of_isPullback p
  · infer_instance

private noncomputable def relativeSuspension (k : Type u) [Field k]
    {A B X : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ X) [Mono g]
    (h : (pairChains k (f ≫ g)).Acyclic) (n : ℕ) :
    (pairChains k g).homology (n + 1) ≅ (pairChains k f).homology n := by
  let F := fieldChains k
  haveI : Mono (F.map g) := Functor.map_mono F g
  have e := tripleExact_shortExact (F.map f) (F.map g)
  change (cokernel (F.map (f ≫ g))).Acyclic at h
  rw [F.map_comp] at h
  exact e.δIso (n + 1) n (by rfl) (h (n + 1)).isZero_homology (h n).isZero_homology

private theorem pairChain_acyclic_of_contractible (k : Type u) [Field k]
    {X Y : TopCat.{u}} [ContractibleSpace X] [ContractibleSpace Y] (f : X ⟶ Y)
    [Mono f] : (pairChains k f).Acyclic := by
  let a := (fieldChains k).map f
  haveI : Mono a := Functor.map_mono _ _
  have hs : (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).ShortExact :=
    { exact := ShortComplex.exact_cokernel a }
  exact hs.acyclic_X₃ (chain_quasiIso_of_contractible (ModuleCat.of k k) f)

private def suspensionSide {E : Type u} [Zero E] (c : ℝ) : Set (E × ULift.{u} ℝ) :=
  {z | z.1 ≠ 0 ∨ 0 < c * z.2.down}

private theorem suspensionSide_open {E : Type u} [Zero E] [TopologicalSpace E] [T1Space E]
    (c : ℝ) : IsOpen (suspensionSide (E := E) c) := by
  have hd : Continuous (fun z : E × ULift.{u} ℝ => z.2.down) :=
    (Homeomorph.ulift (X := ℝ)).continuous.comp continuous_snd
  exact (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
    (isOpen_lt continuous_const (continuous_const.mul hd))

private theorem suspensionSide_contractible
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) : ContractibleSpace (suspensionSide (E := E) c) := by
  let a : E × ULift.{u} ℝ := (0, ULift.up c)
  have ha : a ∈ suspensionSide (E := E) c := Or.inr (by
    change 0 < c * c
    exact mul_self_pos.mpr hc)
  apply StarConvex.contractibleSpace (x := a) _ ⟨a, ha⟩
  intro z hz r s hr hs hrs
  have hfst : (r • a + s • z).1 = s • z.1 := by
    change r • (0 : E) + s • z.1 = s • z.1
    simp
  have hsnd : c * (r • a + s • z).2.down = r * (c * c) + s * (c * z.2.down) := by
    change c * (r * c + s * z.2.down) = _
    ring
  change (r • a + s • z).1 ≠ 0 ∨ 0 < c * (r • a + s • z).2.down
  by_cases hs0 : s = 0
  · have hr1 : r = 1 := by linarith
    exact Or.inr (by rw [hsnd, hr1, hs0]; simpa using mul_self_pos.mpr hc)
  · rcases hz with hz | hz
    · exact Or.inl (by rw [hfst]; exact smul_ne_zero hs0 hz)
    · right
      rw [hsnd]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hr (mul_self_nonneg c))
        (mul_pos (lt_of_le_of_ne hs (Ne.symm hs0)) hz)

private noncomputable def product_puncture_suspension (k : Type u) [Field k]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    (pointRelativeChains k (TopCat.of (E × ULift.{u} ℝ)) 0).homology (n + 1) ≅
      (pointRelativeChains k (TopCat.of E) 0).homology n := by
  let X := TopCat.of (E × ULift.{u} ℝ)
  let A : Set X := {0}ᶜ
  let Y := TopCat.of A
  let V₀ := suspensionSide (E := E) (-1)
  let W₀ := suspensionSide (E := E) 1
  have hside (c : ℝ) : suspensionSide (E := E) c ⊆ A := by
    intro z hz hz₀
    obtain rfl := mem_singleton_iff.mp hz₀
    simpa [suspensionSide] using hz
  let V : Set Y := Subtype.val ⁻¹' V₀
  let W : Set Y := Subtype.val ⁻¹' W₀
  have hV : IsOpen V := (suspensionSide_open (-1)).preimage continuous_subtype_val
  have hW : IsOpen W := (suspensionSide_open 1).preimage continuous_subtype_val
  have hcov : V ∪ W = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    by_cases h₁ : z.val.1 = 0
    · have h₂ : z.val.2.down ≠ 0 := by
        intro hz
        apply z.property
        exact mem_singleton_iff.mpr (Prod.ext h₁ (ULift.ext _ _ hz))
      rcases lt_or_gt_of_ne h₂ with h₂ | h₂
      · exact Or.inl (Or.inr (by simpa using h₂))
      · exact Or.inr (Or.inr (by simpa using h₂))
    · exact Or.inl (Or.inl h₁)
  let J : Set Y := W ∩ V
  have hInter (z : Y) : z ∈ J ↔ z.val.1 ≠ 0 := by
    change (z.val.1 ≠ 0 ∨ 0 < (1 : ℝ) * z.val.2.down) ∧
      (z.val.1 ≠ 0 ∨ 0 < (-1 : ℝ) * z.val.2.down) ↔ _
    rw [← or_and_left]
    exact or_iff_left (by rintro ⟨ha, hb⟩; linarith)
  let v := subspaceIncl Y V
  let w := subspaceIncl Y W
  let g := subspaceIncl X A
  let l := subspaceMap Y (inter_subset_left : J ⊆ W)
  letI : Mono v := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  letI : Mono g := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  letI : Mono l := (TopCat.mono_iff_injective _).2 (Set.inclusion_injective (inter_subset_left : J ⊆ W))
  let e (c : ℝ) : (Subtype.val ⁻¹' suspensionSide (E := E) c : Set Y) ≃ₜ
      (suspensionSide (E := E) c) :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, hside c z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  letI : ContractibleSpace V₀ := suspensionSide_contractible (-1) (by norm_num)
  letI : ContractibleSpace W₀ := suspensionSide_contractible 1 one_ne_zero
  letI : ContractibleSpace (TopCat.of V) := (e (-1)).contractibleSpace
  letI : ContractibleSpace (TopCat.of W) := (e 1).contractibleSpace
  letI : ContractibleSpace X := inferInstanceAs (ContractibleSpace (E × ULift.{u} ℝ))
  letI : ContractibleSpace (TopCat.of E) := inferInstanceAs (ContractibleSpace E)
  letI : Mono (v ≫ g) := inferInstance
  have hs := relativeSuspension k v g (pairChain_acyclic_of_contractible k (v ≫ g)) n
  let exc : pairChains k l ⟶ pairChains k v := pairChainMap k
    (subspaceMap Y (inter_subset_right : J ⊆ V)) w (subspace_excision_square Y W V)
  haveI : QuasiIso exc := relative_excision k Y W V hW hV (union_comm W V ▸ hcov)
  let P : Set E := {0}ᶜ
  let f := subspaceIncl (TopCat.of E) P
  haveI : Mono f := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  let ins (z : E) : Y := ⟨(z, ULift.up 1), hside 1 (Or.inr (by norm_num))⟩
  have hins : Continuous ins := (continuous_id.prodMk continuous_const).subtype_mk _
  let b : TopCat.of E ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun z => ⟨ins z, Or.inr (by norm_num)⟩, hins.subtype_mk _⟩
  let a : TopCat.of P ⟶ TopCat.of J :=
    TopCat.ofHom ⟨fun z => ⟨ins z.val, (hInter _).mpr z.property⟩,
      (hins.comp continuous_subtype_val).subtype_mk _⟩
  let a' : TopCat.of J ⟶ TopCat.of P :=
    TopCat.ofHom ⟨fun z => ⟨z.val.val.1, (hInter _).mp z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _⟩
  have p : TopCat.Homotopy (a ≫ a') (𝟙 _) := ContinuousMap.Homotopy.refl _
  have q : TopCat.Homotopy (a' ≫ a) (𝟙 _) := by
    let T := ↥J
    let val (x : unitInterval × T) : E × ULift.{u} ℝ :=
      (show A from x.2.val).val
    let z (x : unitInterval × T) : X :=
      ((val x).1, (1 - (x.1 : ℝ)) • (ULift.up 1 : ULift.{u} ℝ) + (x.1 : ℝ) • (val x).2)
    have hv : Continuous val :=
      (show Continuous (Subtype.val : A → X) from continuous_subtype_val).comp
        ((show Continuous (Subtype.val : T → Y) from continuous_subtype_val).comp continuous_snd)
    have ht : Continuous (fun x : unitInterval × T => (x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous z :=
      hv.fst.prodMk (((continuous_const.sub ht).smul continuous_const).add (ht.smul hv.snd))
    have hzA (x : unitInterval × T) : z x ∈ A := by
      intro hc
      exact ((hInter x.2.val).mp x.2.property) (congrArg Prod.fst (mem_singleton_iff.mp hc))
    refine
      { toContinuousMap := ⟨fun x => ⟨⟨z x, hzA x⟩, (hInter _).mpr
          ((hInter x.2.val).mp x.2.property)⟩, (hz.subtype_mk _).subtype_mk _⟩
        map_zero_left := ?_
        map_one_left := ?_ }
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (by
        change (z (0, x)).2 = (ULift.up 1 : ULift.{u} ℝ)
        simp [z])
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (by simp [z, val])
  let t := pairChainMap k a b (show f ≫ b = a ≫ l from TopCat.ext fun _ => rfl)
  haveI : QuasiIso t := pairChainMap_quasiIso k a b _
    (chain_quasiIso_of_homotopyInverse k a a' p q)
    (chain_quasiIso_of_contractible (ModuleCat.of k k) b)
  haveI : IsIso (homologyMap exc n) := (quasiIsoAt_iff_isIso_homologyMap exc n).mp inferInstance
  haveI : IsIso (homologyMap t n) := (quasiIsoAt_iff_isIso_homologyMap t n).mp inferInstance
  exact hs ≪≫ (asIso (homologyMap exc n)).symm ≪≫ (asIso (homologyMap t n)).symm

private noncomputable def pointRelativeHomology_homeomorph (k : Type u) [Field k]
    {X Y : TopCat.{u}} (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    (pointRelativeChains k X x).homology n ≅ (pointRelativeChains k Y (e x)).homology n := by
  let e' : ↥({x}ᶜ : Set X) ≃ₜ ↥({e x}ᶜ : Set Y) :=
    e.subtype (fun z => by
      simp only [mem_compl_iff, mem_singleton_iff, e.injective.eq_iff])
  let F := fieldChains k
  let K := homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n
  let f := subspaceIncl X ({x}ᶜ : Set X)
  let g := subspaceIncl Y ({e x}ᶜ : Set Y)
  let a := TopCat.isoOfHomeo (X := TopCat.of ({x}ᶜ : Set X))
    (Y := TopCat.of ({e x}ᶜ : Set Y)) e'
  let b := TopCat.isoOfHomeo e
  have w : f ≫ b.hom = a.hom ≫ g := TopCat.ext fun _ => rfl
  exact K.mapIso (cokernel.mapIso (F.map f) (F.map g) (F.mapIso a) (F.mapIso b)
    (by simp only [Functor.mapIso_hom, ← F.map_comp, w]))

private noncomputable def pointRelativeHomology_restrict (k : Type u) [Field k]
    (X : TopCat.{u}) [T1Space X] (V : Set X) (hV : IsOpen V) (x : X) (hx : x ∈ V) (n : ℕ) :
    (pointRelativeChains k (TopCat.of V) ⟨x, hx⟩).homology n ≅
      (pointRelativeChains k X x).homology n := by
  let y : V := ⟨x, hx⟩
  let P : Set V := {y}ᶜ
  let Q : Set X := V ∩ {x}ᶜ
  let e : P ≃ₜ Q :=
    { toFun := fun z => ⟨z.val.val, ⟨z.val.property, fun h =>
        z.property (mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp h)))⟩⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, fun h =>
        z.property.2 (mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp h)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let F := fieldChains k
  let K := homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n
  let a := TopCat.isoOfHomeo (X := TopCat.of P) (Y := TopCat.of Q) e
  let f := subspaceIncl (TopCat.of V) P
  let f' := subspaceMap X (inter_subset_left : Q ⊆ V)
  let g := subspaceIncl X ({x}ᶜ : Set X)
  have w : f = a.hom ≫ f' := TopCat.ext fun _ => rfl
  let I := cokernel.mapIso (F.map f) (F.map f') (F.mapIso a) (Iso.refl _)
    (by simp only [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← F.map_comp, w])
  let t := pairChainMap k (subspaceMap X (inter_subset_right : Q ⊆ {x}ᶜ))
    (subspaceIncl X V) (subspace_excision_square X V ({x}ᶜ : Set X))
  haveI : QuasiIso t := local_puncture_excision k X x V hV hx
  let H : IsIso (homologyMap t n) := (quasiIsoAt_iff_isIso_homologyMap t n).mp inferInstance
  let i := @asIso _ _ _ _ (homologyMap t n) H
  exact K.mapIso I ≪≫ i

set_option maxHeartbeats 800000 in
private noncomputable def pointRelativeHomology_openEmbedding (k : Type u) [Field k]
    {X Y : TopCat.{u}} [T1Space Y] (f : X → Y) (hf : Topology.IsOpenEmbedding f) (x : X)
    (n : ℕ) :
    (pointRelativeChains k X x).homology n ≅ (pointRelativeChains k Y (f x)).homology n := by
  let e : X ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let a := pointRelativeHomology_homeomorph k (X := X) (Y := TopCat.of (range f)) e x n
  let b := pointRelativeHomology_restrict k Y (range f) hf.isOpen_range (f x) ⟨x, rfl⟩ n
  exact a ≪≫ b

private theorem fieldChains_isZero_of_empty (k : Type u) [Field k] (X : TopCat.{u})
    [IsEmpty X] : IsZero ((fieldChains k).obj X) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  apply Sigma.hom_ext
  intro σ
  exact isEmptyElim (simplexHom σ (ULift.up (uniformSimplex n)))

private noncomputable def pointRelativeHomology_fin_zero (k : Type u) [Field k] :
    (pointRelativeChains k (TopCat.of (Fin 0 → ULift.{u} ℝ)) 0).homology 0 ≅
      ModuleCat.of k k := by
  let X := TopCat.of (Fin 0 → ULift.{u} ℝ)
  haveI : Subsingleton X := ⟨fun f g => funext fun i => Fin.elim0 i⟩
  haveI : Unique X := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  haveI : PathConnectedSpace X := inferInstance
  let P : Set X := {0}ᶜ
  letI : IsEmpty P := ⟨fun y => y.property (mem_singleton_iff.mpr (Subsingleton.elim _ _))⟩
  let f := subspaceIncl X P
  let F := fieldChains k
  have hf : F.map f = 0 := (fieldChains_isZero_of_empty k (TopCat.of P)).eq_of_src _ _
  haveI : IsIso (cokernel.π (F.map f)) := by rw [hf]; infer_instance
  let K := homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) 0
  letI : Unique (ZerothHomotopy X) :=
    ⟨⟨ZerothHomotopy.mk (0 : X)⟩, fun _ => Subsingleton.elim _ _⟩
  exact (K.mapIso (asIso (cokernel.π (F.map f)))).symm ≪≫
    TopCat.singularHomology₀Iso X (ModuleCat.of k k) ≪≫
    coproductUniqueIso (fun _ : ZerothHomotopy X => ModuleCat.of k k)

private noncomputable def pointRelativeHomology_fin_origin (k : Type u) [Field k] (n : ℕ) :
    (pointRelativeChains k (TopCat.of (Fin n → ULift.{u} ℝ)) 0).homology n ≅
      ModuleCat.of k k := by
  induction n with
  | zero => exact pointRelativeHomology_fin_zero k
  | succ n ih =>
    let E := Fin n → ULift.{u} ℝ
    let e : (E × ULift.{u} ℝ) ≃ₜ (Fin (n + 1) → ULift.{u} ℝ) :=
      (Homeomorph.prodCongr (Homeomorph.refl E) (Homeomorph.funUnique (Fin 1) _).symm).trans
        (Fin.appendHomeomorph n 1)
    have he : e 0 = 0 := by
      ext i
      change (Fin.append (0 : Fin n → ULift.{u} ℝ) (fun _ : Fin 1 => 0) i).down = 0
      simp [Fin.append, Fin.addCases]
    let I := pointRelativeHomology_homeomorph k
      (X := TopCat.of (E × ULift.{u} ℝ)) (Y := TopCat.of (Fin (n + 1) → ULift.{u} ℝ))
      e 0 (n + 1)
    rw [he] at I
    exact I.symm ≪≫ product_puncture_suspension k E n ≪≫ ih

private noncomputable def pointRelativeHomology_fin (k : Type u) [Field k] (n : ℕ)
    (x : Fin n → ULift.{u} ℝ) :
    (pointRelativeChains k (TopCat.of (Fin n → ULift.{u} ℝ)) x).homology n ≅
      ModuleCat.of k k := by
  let X := TopCat.of (Fin n → ULift.{u} ℝ)
  let e : X ≃ₜ X := Homeomorph.addRight (-x)
  have he : e x = 0 := add_neg_cancel x
  let I := pointRelativeHomology_homeomorph k e x n
  rw [he] at I
  exact I ≪≫ pointRelativeHomology_fin_origin k n

private noncomputable def chart_positive_pointRelativeHomology
    (k : Type u) [Field k] (X : TopCat.{u}) [T1Space X]
    (m : ℕ) [NeZero m] (e : OpenPartialHomeomorph X (EuclideanHalfSpace m))
    (x : X) (hx : x ∈ e.source) (hpos : 0 < (e x).val 0) :
    (pointRelativeChains k X x).homology m ≅ ModuleCat.of k k := by
  let E := EuclideanSpace ℝ (Fin m)
  let H : Set E := {z | 0 < z 0}
  let P : Set (EuclideanHalfSpace m) := Subtype.val ⁻¹' H
  have hH : IsOpen H := isOpen_lt continuous_const
    ((continuous_apply 0).comp (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).continuous)
  have hP : IsOpen P := hH.preimage continuous_subtype_val
  let c := (e.symm.restrOpen P hP).symm
  have hcx : e x ∈ c.target := ⟨e.map_source hx, hpos⟩
  have hxc : x ∈ c.source := by
    rw [← e.left_inv hx]
    exact c.symm.map_source hcx
  let eH : P ≃ₜ H :=
    { toFun := fun p => ⟨p.val.val, p.property⟩
      invFun := fun p => ⟨⟨p.val, le_of_lt p.property⟩, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let S : Set P := Subtype.val ⁻¹' e.target
  let eS : c.target ≃ₜ S :=
    { toFun := fun p => ⟨⟨p.val, p.property.2⟩, p.property.1⟩
      invFun := fun p => ⟨p.val.val, ⟨p.property, p.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hS : IsOpen S := e.open_target.preimage continuous_subtype_val
  let g := (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).trans
    (Homeomorph.piCongrRight (fun _ => (Homeomorph.ulift.{u} (X := ℝ)).symm))
  let t := g ∘ (Subtype.val : H → E) ∘ eH ∘ (Subtype.val : S → P) ∘ eS ∘
    c.toHomeomorphSourceTarget
  have ht : Topology.IsOpenEmbedding t := g.isOpenEmbedding.comp
    (hH.isOpenEmbedding_subtypeVal.comp (eH.isOpenEmbedding.comp
      (hS.isOpenEmbedding_subtypeVal.comp
        (eS.isOpenEmbedding.comp c.toHomeomorphSourceTarget.isOpenEmbedding))))
  exact (pointRelativeHomology_restrict k X c.source c.open_source x hxc m).symm ≪≫
    pointRelativeHomology_openEmbedding k (X := TopCat.of c.source)
      (Y := TopCat.of (Fin m → ULift.{u} ℝ)) t ht ⟨x, hxc⟩ m ≪≫
    pointRelativeHomology_fin k m (t ⟨x, hxc⟩)

private theorem chart_boundary_iff (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [NeZero m] (e e' : OpenPartialHomeomorph X (EuclideanHalfSpace m))
    (x : X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (e x).val 0 = 0 ↔ (e' x).val 0 = 0 := by
  let k := ULift.{u} ℚ
  have nonzero : ¬ IsZero (ModuleCat.of k k) := by
    intro h
    have h₁ := ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).mp h) (1 : k)
    exact one_ne_zero h₁
  have go (a b : OpenPartialHomeomorph X (EuclideanHalfSpace m))
      (ha : x ∈ a.source) (hb : x ∈ b.source) (hzero : (a x).val 0 = 0) :
      (b x).val 0 = 0 := by
    by_contra hne
    have hpos : 0 < (b x).val 0 :=
      lt_of_le_of_ne (b x).property (Ne.symm hne)
    have hacyc := chart_zero_pointRelativeChains_acyclic k X m a x ha hzero
    let I := chart_positive_pointRelativeHomology k X m b x hb hpos
    exact nonzero ((hacyc m).isZero_homology.of_iso I.symm)
  exact ⟨go e e' hx hx', go e' e hx' hx⟩

private theorem manifoldBoundary_mem_chart (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)))
    (x : X) (hx : x ∈ e.source) :
    x ∈ manifoldBoundary X (m + 1) ↔ (e x).val 0 = 0 := by
  change (modelWithCornersEuclideanHalfSpace (m + 1)).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 = ((chartAt (EuclideanHalfSpace (m + 1)) x) x).val 0) ↔ _
  rw [eq_comm (a := 0)]
  exact chart_boundary_iff X (m + 1) _ e x (mem_chart_source _ _) hx

private theorem manifoldBoundary_isClosed (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X] :
    IsClosed (manifoldBoundary X (m + 1)) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let e := chartAt (EuclideanHalfSpace (m + 1)) x
  let P : Set (EuclideanHalfSpace (m + 1)) := {z | 0 < z.val 0}
  have hs : x ∈ e.source := mem_chart_source _ _
  have hP : IsOpen P := isOpen_lt continuous_const
    (((continuous_apply 0).comp (PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).continuous).comp
      continuous_subtype_val)
  refine ⟨e.source ∩ e ⁻¹' P, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hP, hs, ?_⟩
  · intro y hy hyB
    exact ne_of_gt hy.2 ((manifoldBoundary_mem_chart X m e y hy.1).mp hyB)
  · exact lt_of_le_of_ne (e x).property
      (Ne.symm (fun h => hx ((manifoldBoundary_mem_chart X m e x hs).mpr h)))


private noncomputable abbrev sheafStalk (k : Type u) [Field k] {X : TopCat.{u}} (x : X) :
    X.Sheaf (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x

private noncomputable def presheafPullbackStalkIso (k : Type u) [Field k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) (f x) ≅
      TopCat.Presheaf.pullback (ModuleCat.{u} k) f ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x := by
  let C := ModuleCat.{u} k
  refine NatIso.ofComponents (fun F => TopCat.Presheaf.stalkPullbackIso C f F x) ?_
  intro F G a
  change _ ≫ TopCat.Presheaf.stalkPullbackHom C f G x =
    TopCat.Presheaf.stalkPullbackHom C f F x ≫ _
  apply TopCat.Presheaf.stalk_hom_ext F
  intro V hV
  change F.germ V (f x) hV ≫ (TopCat.Presheaf.stalkFunctor C (f x)).map a ≫
    TopCat.Presheaf.stalkPullbackHom C f G x =
    F.germ V (f x) hV ≫ TopCat.Presheaf.stalkPullbackHom C f F x ≫
      (TopCat.Presheaf.stalkFunctor C x).map ((TopCat.Presheaf.pullback C f).map a)
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc V (f x) hV a,
    TopCat.Presheaf.germ_stalkPullbackHom C f G x V hV,
    TopCat.Presheaf.germ_stalkPullbackHom_assoc C f F x V hV,
    TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj V) x hV
      ((TopCat.Presheaf.pullback C f).map a)]
  have h := NatTrans.congr_app ((TopCat.Presheaf.pullbackPushforwardAdjunction C f).unit.naturality a)
    (op V)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun b => b ≫ ((TopCat.Presheaf.pullback C f).obj G).germ ((Opens.map f).obj V) x hV) h)
      |>.trans (Category.assoc _ _ _)

private noncomputable def sheafPullbackStalkIso (k : Type u) [Field k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    sheafStalk k (f x) ≅ TopCat.Sheaf.pullback (ModuleCat.{u} k) f ⋙ sheafStalk k x := by
  let C := ModuleCat.{u} k
  let P := TopCat.Presheaf.pullback C f
  let Fx := TopCat.Sheaf.forget C X
  let Fy := TopCat.Sheaf.forget C Y
  let S := presheafToSheaf (Opens.grothendieckTopology X) C
  let H := TopCat.Presheaf.stalkFunctor C x
  let η : 𝟭 (X.Presheaf C) ⟶ S ⋙ Fx := (sheafificationAdjunction _ _).unit
  let a := Functor.whiskerRight η H
  haveI : ∀ F, IsIso (a.app F) := fun F =>
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C F
  haveI : IsIso a := NatIso.isIso_of_isIso_app a
  exact Functor.isoWhiskerLeft Fy (presheafPullbackStalkIso k f x) ≪≫
    Functor.isoWhiskerLeft (Fy ⋙ P) (asIso a) ≪≫
    Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIso C f).symm (Fx ⋙ H)

private lemma sheafPullback_preservesFiniteLimits (k : Type u) [Field k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{u} k) f) where
  preservesFiniteLimits J _ _ := by
    let P := TopCat.Sheaf.pullback (ModuleCat.{u} k) f
    refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    let t := P.mapCone c
    let l := limit.isLimit (K ⋙ P)
    haveI : IsIso (l.lift t) := by
      rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
      intro x
      let G := sheafStalk k x
      haveI : PreservesFiniteLimits (P ⋙ G) :=
        preservesFiniteLimits_of_natIso (sheafPullbackStalkIso k f x)
      let e := isLimitOfPreserves (P ⋙ G) hc
      let r := isLimitOfPreserves G l
      have h : G.map (l.lift t) = r.lift ((P ⋙ G).mapCone c) := by
        apply r.hom_ext
        intro j
        change G.map (l.lift t) ≫ G.map ((limit.cone (K ⋙ P)).π.app j) = _
        rw [← G.map_comp, l.fac t j]
        exact (r.fac ((P ⋙ G).mapCone c) j).symm
      change IsIso (G.map (l.lift t))
      rw [h]
      exact (e.conePointUniqueUpToIso r).isIso_hom
    exact l.ofPointIso

private noncomputable def inverseImageDerivedDirectImage_homologyZero
    (k : Type u) [Field k] {U X D : TopCat.{u}} (i : U ⟶ X) (j : D ⟶ X)
    (F : U.Sheaf (ModuleCat.{u} k)) :
    (inverseImageDerivedDirectImage k i j F).homology 0 ≅
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) j).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).obj F) := by
  let push := TopCat.Sheaf.pushforward (ModuleCat.{u} k) i
  let pull := TopCat.Sheaf.pullback (ModuleCat.{u} k) j
  letI : push.Additive := push.additive_of_preserves_binary_products
  letI : PreservesBinaryBiproducts pull :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts pull
  letI : pull.Additive := pull.additive_of_preservesBinaryBiproducts
  letI : PreservesFiniteLimits pull := sheafPullback_preservesFiniteLimits k j
  letI : PreservesFiniteLimits (push ⋙ pull) := comp_preservesFiniteLimits push pull
  let I := injectiveResolution F
  let K := ((push ⋙ pull).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  exact K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl ≪≫
    (CochainComplex.isoHomologyπ₀ K).symm ≪≫ (asIso (I.toRightDerivedZero' (push ⋙ pull))).symm


private noncomputable def sectionsOnNeighborhoods (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X) :
    U.Sheaf (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) U ⋙
    (Functor.whiskeringLeft _ _ _).obj
      ((OpenNhds.inclusion x).op ⋙ (Opens.map i).op) ⋙ colim

private lemma sectionsOnNeighborhoods_additive (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X) : (sectionsOnNeighborhoods k i x).Additive := by
  let push := TopCat.Sheaf.pushforward (ModuleCat.{u} k) i
  letI : push.Additive := push.additive_of_preserves_binary_products
  exact inferInstanceAs ((push ⋙ sheafStalk k x).Additive)

private noncomputable def inverseImageDerivedDirectImage_stalkHomology
    (k : Type u) [Field k] {U X D : TopCat.{u}} (i : U ⟶ X) (j : D ⟶ X)
    (F : U.Sheaf (ModuleCat.{u} k)) (x : D) (q : ℕ) :
    letI := sectionsOnNeighborhoods_additive k i (j x)
    (sheafStalk k x).obj ((inverseImageDerivedDirectImage k i j F).homology (q : ℤ)) ≅
      (((sectionsOnNeighborhoods k i (j x)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution F).cocomplex).homology q := by
  let C := ModuleCat.{u} k
  let push := TopCat.Sheaf.pushforward C i
  let pull := TopCat.Sheaf.pullback C j
  let G := sheafStalk k x
  let H := sectionsOnNeighborhoods k i (j x)
  letI : push.Additive := push.additive_of_preserves_binary_products
  letI : PreservesBinaryBiproducts pull :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts pull
  letI : pull.Additive := pull.additive_of_preservesBinaryBiproducts
  letI : H.Additive := sectionsOnNeighborhoods_additive k i (j x)
  let S := ComplexShape.up ℕ
  let I := (injectiveResolution F).cocomplex
  let K := ((push ⋙ pull).mapHomologicalComplex S).obj I
  let e : (push ⋙ pull) ⋙ G ≅ H :=
    Functor.associator push pull G ≪≫
      Functor.isoWhiskerLeft push (sheafPullbackStalkIso k j x).symm
  exact G.mapIso (K.extendHomologyIso ComplexShape.embeddingUpNat
      (j := q) (j' := (q : ℤ)) rfl) ≪≫
    (ShortComplex.mapHomologyIso (K.sc q) G).symm ≪≫
    (HomologicalComplex.homologyFunctor C S q).mapIso
      ((Functor.mapHomologicalComplexCompIso e S).app I)


private theorem positiveHalfBall_contractible (m : ℕ) [NeZero m] (p : EuclideanHalfSpace m)
    (hp : p.val 0 = 0) (r : ℝ) (hr : 0 < r) :
    ContractibleSpace (Metric.ball p r ∩ ((Subtype.val : EuclideanHalfSpace m → _) ⁻¹' {z | 0 < z 0}) : Set _) := by
  let E := EuclideanSpace ℝ (Fin m)
  let H : Set E := {z | 0 ≤ z 0}
  let P : Set E := {z | 0 < z 0}
  let K := Metric.ball p.val r ∩ P
  let ℓ := EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin m)
  have hP : Convex ℝ P := convex_halfSpace_gt ℓ.isLinear 0
  have hK : Convex ℝ K := (convex_ball _ _).inter hP
  let a := p.val + (PiLp.single 2 (0 : Fin m) (r / 2) : E)
  have ha : a ∈ K := by
    constructor
    · change ‖p.val + PiLp.single 2 (0 : Fin m) (r / 2) - p.val‖ < r
      rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · have ha₀ : a 0 = r / 2 := by simp [a, PiLp.single_apply, hp]
      change 0 < a 0
      rw [ha₀]
      linarith
  letI : ContractibleSpace K := hK.contractibleSpace ⟨a, ha⟩
  have hEq : (Metric.ball p.val r ∩ H) ∩ P = K := by
    ext z
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      have hpos : 0 < z 0 := h.2
      exact ⟨⟨h.1, show 0 ≤ z 0 from le_of_lt hpos⟩, h.2⟩
  exact ((halfBallHomeomorph m p r P).trans (Homeomorph.setCongr hEq)).contractibleSpace

private theorem boundary_contractible_interior_nhd (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (x : X) (hx : x ∈ manifoldBoundary X (m + 1))
    (V : Set X) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ContractibleSpace (W ∩ (manifoldBoundary X (m + 1))ᶜ : Set X) := by
  let B := manifoldBoundary X (m + 1)
  let e := (chartAt (EuclideanHalfSpace (m + 1)) x).restrOpen V hV
  have he : x ∈ e.source := ⟨mem_chart_source _ _, hxV⟩
  let p := e x
  have hp : p.val 0 = 0 := (manifoldBoundary_mem_chart X m e x he).mp hx
  obtain ⟨r, hr, hS⟩ := Metric.isOpen_iff.mp e.open_target p (e.map_source he)
  let S := Metric.ball p r
  let W := e.symm '' S
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hS
  have hxW : x ∈ W := ⟨p, Metric.mem_ball_self hr, e.left_inv he⟩
  have hWV : W ⊆ V := by
    rintro z ⟨y, hy, rfl⟩
    exact (e.map_target (hS hy)).2
  let P : Set (EuclideanHalfSpace (m + 1)) := {z | 0 < z.val 0}
  have himage : e.symm '' (S ∩ P) = W ∩ Bᶜ := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hy, fun h => ?_⟩
      have hz := (manifoldBoundary_mem_chart X m e (e.symm y) (e.map_target (hS hy))).mp h
      rw [e.right_inv (hS hy)] at hz
      exact (ne_of_gt hpos) hz
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, lt_of_le_of_ne y.property ?_⟩, rfl⟩
      intro hy₀
      apply hz
      refine (manifoldBoundary_mem_chart X m e (e.symm y) (e.map_target (hS hy))).mpr ?_
      rwa [e.right_inv (hS hy), eq_comm]
  let g := e.symm.homeomorphOfImageSubsetSource (inter_subset_left.trans hS) himage
  letI : ContractibleSpace (S ∩ P : Set (EuclideanHalfSpace (m + 1))) :=
    positiveHalfBall_contractible (m + 1) p hp r hr
  exact ⟨W, hW, hxW, hWV, g.symm.contractibleSpace⟩

private noncomputable def pullbackSheafifyIso (k : Type u) [Field k]
    {D X : TopCat.{u}} (j : D ⟶ X) :
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} k) j ≅
    TopCat.Presheaf.pullback (ModuleCat.{u} k) j ⋙
      presheafToSheaf (Opens.grothendieckTopology D) (ModuleCat.{u} k) := by
  let C := ModuleCat.{u} k
  exact Adjunction.leftAdjointUniq
    ((sheafificationAdjunction (Opens.grothendieckTopology X) C).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction C j))
    ((TopCat.Presheaf.pullbackPushforwardAdjunction C j).comp
      (sheafificationAdjunction (Opens.grothendieckTopology D) C))

private lemma sheafify_isIso_of_stalkwise_iso (k : Type u) [Field k]
    {X : TopCat.{u}} {F G : X.Presheaf (ModuleCat.{u} k)} (a : F ⟶ G)
    (ha : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map a)) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map a) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
  intro x
  let C := ModuleCat.{u} k
  let S := presheafToSheaf (Opens.grothendieckTopology X) C
  let R := TopCat.Sheaf.forget C X
  let H := TopCat.Presheaf.stalkFunctor C x
  let η : 𝟭 (X.Presheaf C) ⟶ S ⋙ R := (sheafificationAdjunction _ _).unit
  letI : IsIso (H.map (η.app F)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C F
  letI : IsIso (H.map (η.app G)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C G
  letI : IsIso (H.map a) := ha x
  have h : H.map (η.app F) ≫ H.map (R.map (S.map a)) =
      H.map a ≫ H.map (η.app G) := by
    simp only [← H.map_comp]
    exact H.congr_map (η.naturality a).symm
  haveI : IsIso (H.map (η.app F) ≫ H.map (R.map (S.map a))) := h ▸
    (inferInstance : IsIso (H.map a ≫ H.map (η.app G)))
  exact IsIso.of_isIso_comp_left (H.map (η.app F)) (H.map (R.map (S.map a)))

private lemma pullbackPresheaf_counit_stalk_isIso (k : Type u) [Field k]
    {D X : TopCat.{u}} (j : D ⟶ X) (hj : Topology.IsInducing j)
    (F : D.Presheaf (ModuleCat.{u} k)) (x : D) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      ((TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) j).counit.app F)) := by
  let C := ModuleCat.{u} k
  let H := TopCat.Presheaf.stalkFunctor C x
  let P := TopCat.Presheaf.pullback C j
  let Q := TopCat.Presheaf.pushforward C j
  let A := TopCat.Presheaf.pullbackPushforwardAdjunction C j
  let a := TopCat.Presheaf.stalkPullbackIso C j (Q.obj F) x
  letI : IsIso (F.stalkPushforward C j x) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing C hj F x
  have h : a.hom ≫ H.map (A.counit.app F) = F.stalkPushforward C j x := by
    apply TopCat.Presheaf.stalk_hom_ext (Q.obj F)
    intro V hV
    change (Q.obj F).germ V (j x) hV ≫ TopCat.Presheaf.stalkPullbackHom C j (Q.obj F) x ≫
        H.map (A.counit.app F) =
      (Q.obj F).germ V (j x) hV ≫ F.stalkPushforward C j x
    erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc C j (Q.obj F) x V hV,
      TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map j).obj V) x hV (A.counit.app F),
      TopCat.Presheaf.stalkPushforward_germ C j F V x hV, ← Category.assoc]
    have hV' := NatTrans.congr_app (A.right_triangle_components F) (op V)
    change (A.unit.app (Q.obj F)).app (op V) ≫
      (A.counit.app F).app (op ((Opens.map j).obj V)) = 𝟙 _ at hV'
    erw [hV', Category.id_comp] <;> rfl
  haveI : IsIso (a.hom ≫ H.map (A.counit.app F)) := h ▸
    (inferInstance : IsIso (F.stalkPushforward C j x))
  exact IsIso.of_isIso_comp_left a.hom (H.map (A.counit.app F))

private noncomputable def pullbackSheafifyPushforwardIso (k : Type u) [Field k]
    {D X : TopCat.{u}} (j : D ⟶ X) (hj : Topology.IsInducing j)
    (F : D.Presheaf (ModuleCat.{u} k)) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) j).obj
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
        ((TopCat.Presheaf.pushforward (ModuleCat.{u} k) j).obj F)) ≅
    (presheafToSheaf (Opens.grothendieckTopology D) (ModuleCat.{u} k)).obj F := by
  let C := ModuleCat.{u} k
  let a := (TopCat.Presheaf.pullbackPushforwardAdjunction C j).counit.app F
  let S := presheafToSheaf (Opens.grothendieckTopology D) C
  letI : IsIso (S.map a) := sheafify_isIso_of_stalkwise_iso k a
    (pullbackPresheaf_counit_stalk_isIso k j hj F)
  let e := asIso (S.map a)
  exact (pullbackSheafifyIso k j).app ((TopCat.Presheaf.pushforward C j).obj F) ≪≫ e
private theorem relative_subcomplex_mono (k : Type u) [Field k] {S : SSet.{u}}
    (A B : S.Subcomplex) :
    Mono (cokernel.map
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) (ModuleCat.of k k))
      (SSet.chainComplexMap B.ι (ModuleCat.of k k))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) (ModuleCat.of k k))
      (SSet.chainComplexMap A.ι (ModuleCat.of k k))
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) := by
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let c := SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)
  let d := SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)
  let e := (A ⊔ B).ι
  letI := chainComplex_preserves_pushouts (k := k)
  have hp : IsPushout (F.map a) (F.map b) (F.map c) (F.map d) :=
    (subcomplex_isPushout A B).map F
  let f := cokernel.map (F.map a) (F.map d) (F.map b) (F.map c) hp.w
  have hd : F.map d ≫ F.map e = F.map B.ι := by
    rw [← F.map_comp]
    rfl
  let g := cokernel.map (F.map d) (F.map B.ι) (𝟙 _) (F.map e) (by simpa only [Category.id_comp] using hd)
  haveI : IsIso f := isIso_cokernel_map_of_isPushout hp
  have mapMono {P Q : SSet.{u}} (t : P ⟶ Q) [Mono t] : Mono (F.map t) := by
    haveI : Mono (Functor.whiskerRight t (sigmaConst.obj R)) := inferInstance
    exact Functor.map_mono (AlgebraicTopology.alternatingFaceMapComplex _)
      (Functor.whiskerRight t (sigmaConst.obj R))
  haveI : Mono (F.map e) := mapMono e
  have hpb : IsPullback (F.map d) (𝟙 _) (F.map e) (F.map B.ι) :=
    IsPullback.of_vert_isIso_mono ⟨by simpa only [Category.id_comp] using hd⟩
  haveI : Mono g := Abelian.mono_cokernel_map_of_isPullback hpb
  have hf : f ≫ g =
      cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
        (by rw [← F.map_comp, ← F.map_comp]; rfl) := by
    apply (cancel_epi (cokernel.π (F.map a))).1
    simp only [f, g, Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc]
    rw [← F.map_comp_assoc]
    rfl
  rw [← hf]
  infer_instance

private theorem relative_mono (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) :
    Mono (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ W ⊆ V)))
      ((fieldChains k).map (subspaceIncl X W))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ W ⊆ W)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V W))) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)
  let G := TopCat.toSSet
  let A := supportedSingularSet X V
  let B := supportedSingularSet X W
  let f := subspaceMap X (inter_subset_left : V ∩ W ⊆ V)
  let g := subspaceMap X (inter_subset_right : V ∩ W ⊆ W)
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let I := supportedSingularIso X V
  let J := supportedSingularIso X W
  let hEq : supportedSingularSet X (V ∩ W) = A ⊓ B := (supportedSingularSet_inf X V W).symm
  let L := supportedSingularIso X (V ∩ W) ≪≫
    eqToIso (congrArg (fun S : (TopCat.toSSet.obj X).Subcomplex => S.toSSet) hEq)
  have hL : L.hom ≫ (A ⊓ B).ι = G.map (subspaceIncl X (V ∩ W)) := by
    have e (S T : (G.obj X).Subcomplex) (h : S = T) :
        eqToHom (congrArg (fun P : (G.obj X).Subcomplex => P.toSSet) h) ≫ T.ι = S.ι := by
      subst T
      simp
    change (_ ≫ eqToHom (congrArg _ hEq)) ≫ (A ⊓ B).ι = _
    rw [Category.assoc, e _ _ hEq, supportedSingularIso_comp]
  have hfa : G.map f ≫ I.hom = L.hom ≫ a := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hgb : G.map g ≫ J.hom = L.hom ≫ b := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hI : I.hom ≫ A.ι = G.map (subspaceIncl X V) := supportedSingularIso_comp X V
  have hJ : J.hom ≫ B.ι = G.map (subspaceIncl X W) := supportedSingularIso_comp X W
  let e₀ := cokernel.mapIso (F.map (G.map f)) (F.map a) (F.mapIso L) (F.mapIso I)
    (by simp only [Functor.mapIso_hom, ← F.map_comp, hfa])
  let e₁ := cokernel.mapIso (F.map (G.map (subspaceIncl X W))) (F.map B.ι) (F.mapIso J)
    (Iso.refl _) (by simp only [Functor.mapIso_hom, Category.comp_id, Iso.refl_hom,
      ← F.map_comp, hJ])
  let t := cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
    (by rw [← F.map_comp, ← F.map_comp]; rfl)
  haveI : Mono t := relative_subcomplex_mono k A B
  have ht : cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V)))
      (by rw [← F.map_comp, ← F.map_comp, ← G.map_comp, ← G.map_comp]; rfl) =
        e₀.hom ≫ t ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).1
    apply (cancel_epi (cokernel.π (F.map (G.map f)))).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc, e₀, e₁, t,
      cokernel.mapIso_hom, Functor.mapIso_hom, Iso.refl_hom, cokernel.π_desc_assoc,
      Category.id_comp, ← F.map_comp_assoc, hI, cokernel.π_desc]
  change Mono (cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V))) _)
  rw [ht]
  infer_instance


private def subspaceOpenComplement (X : TopCat.{u}) (V : Set X) :
    (Opens X)ᵒᵖ ⥤ TopCat.{u} where
  obj O := TopCat.of ↥(V ∩ ((unop O : Opens X) : Set X)ᶜ)
  map h := subspaceMap X (inter_subset_inter_right V
    (compl_subset_compl.mpr (leOfHom h.unop)))
  map_id _ := TopCat.ext fun _ => rfl
  map_comp _ _ := TopCat.ext fun _ => rfl

private def subspaceComplementInclusion (X : TopCat.{u}) (V : Set X) :
    subspaceOpenComplement X V ⟶ (Functor.const (Opens X)ᵒᵖ).obj (TopCat.of V) where
  app _ := subspaceMap X inter_subset_left
  naturality _ _ _ := TopCat.ext fun _ => rfl

private def subspaceComplementMap (X : TopCat.{u}) (V : Set X) :
    subspaceOpenComplement X V ⟶ openComplement X where
  app _ := subspaceMap X inter_subset_right
  naturality _ _ _ := TopCat.ext fun _ => rfl

private noncomputable abbrev subspaceRelativePresheafChains (k : Type u) [Field k]
    (X : TopCat.{u}) (V : Set X) : (Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (Functor.whiskerRight (subspaceComplementInclusion X V) (fieldChains k))

private theorem subspaceComplement_square (k : Type u) [Field k] (X : TopCat.{u})
    (V : Set X) :
    Functor.whiskerRight (subspaceComplementInclusion X V) (fieldChains k) ≫
      Functor.whiskerRight ((Functor.const (Opens X)ᵒᵖ).map (subspaceIncl X V)) (fieldChains k) =
    Functor.whiskerRight (subspaceComplementMap X V) (fieldChains k) ≫
      Functor.whiskerRight (complementInclusion X) (fieldChains k) := by
  apply NatTrans.ext
  funext O
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ← Functor.map_comp]
  congr 1

private noncomputable def subspaceRelativePresheafMap (k : Type u) [Field k] (X : TopCat.{u})
    (V : Set X) : subspaceRelativePresheafChains k X V ⟶ relativePresheafChains k X :=
  cokernel.map
    (Functor.whiskerRight (subspaceComplementInclusion X V) (fieldChains k))
    (Functor.whiskerRight (complementInclusion X) (fieldChains k))
    (Functor.whiskerRight (subspaceComplementMap X V) (fieldChains k))
    (Functor.whiskerRight ((Functor.const (Opens X)ᵒᵖ).map (subspaceIncl X V)) (fieldChains k))
    (subspaceComplement_square k X V)


set_option maxHeartbeats 1100000 in
private theorem mono_cokernel_map_of_app {J C : Type*} [Category J] [Category C]
    [Abelian C] {A B P Q : J ⥤ C} (a : A ⟶ B) (b : P ⟶ Q)
    (c : A ⟶ P) (d : B ⟶ Q) (h : a ≫ d = c ≫ b)
    (hm : ∀ j : J, Mono (cokernel.map (a.app j) (b.app j) (c.app j) (d.app j)
      (NatTrans.congr_app h j))) :
    Mono (cokernel.map a b c d h) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro j
  let E := (evaluation J C).obj j
  let f := cokernel.map (a.app j) (b.app j) (c.app j) (d.app j) (NatTrans.congr_app h j)
  letI : Mono f := hm j
  have hcomp : f ≫ cokernelComparison b E =
      cokernelComparison a E ≫ (cokernel.map a b c d h).app j :=
    cokernel_map_comp_cokernelComparison a E b c d h
  haveI : Mono (cokernelComparison a E ≫ (cokernel.map a b c d h).app j) := by
    exact hcomp ▸ (inferInstance : Mono (f ≫ cokernelComparison b E))
  let e := asIso (cokernelComparison a E)
  have him : Mono (e.inv ≫ (cokernelComparison a E ≫ (cokernel.map a b c d h).app j)) :=
    inferInstance
  simpa only [← Category.assoc, show e.inv ≫ cokernelComparison a E = 𝟙 _ from e.inv_hom_id,
    Category.id_comp] using him

set_option maxHeartbeats 800000 in
private theorem subspaceRelativePresheafMap_mono (k : Type u) [Field k] (X : TopCat.{u})
    (V : Set X) : Mono (subspaceRelativePresheafMap k X V) := by
  unfold subspaceRelativePresheafMap
  apply mono_cokernel_map_of_app
  intro O
  exact relative_mono k X V (((unop O : Opens X) : Set X)ᶜ)

private noncomputable def flipChains {J C : Type*} [Category* J] [Category* C] [Preadditive C] :
    (J ⥤ ChainComplex C ℕ) ⥤ ChainComplex (J ⥤ C) ℕ where
  obj P :=
    { X := fun n => P ⋙ eval C (ComplexShape.down ℕ) n
      d := fun n m =>
        { app := fun j => (P.obj j).d n m
          naturality := fun _ _ f => (P.map f).comm n m }
      shape := fun n m h => by
        ext j
        exact (P.obj j).shape n m h
      d_comp_d' := fun n m l _ _ => by
        ext j
        exact (P.obj j).d_comp_d n m l }
  map τ :=
    { f := fun n => Functor.whiskerRight τ (eval C (ComplexShape.down ℕ) n)
      comm' := fun n m _ => by
        ext j
        exact (τ.app j).comm n m }
  map_id P := by ext; rfl
  map_comp a b := by ext; rfl

private noncomputable def flipChainsHomologyIso {J C : Type*}
    [Category* J] [Category* C] [Abelian C] (P : J ⥤ ChainComplex C ℕ) (n : ℕ) :
    P ⋙ homologyFunctor C (ComplexShape.down ℕ) n ≅
      (flipChains.obj P).homology n := by
  let S := (flipChains.obj P).sc n
  let E := evaluation J C
  exact NatIso.ofComponents (fun x => S.mapHomologyIso (E.obj x)) (fun {x y} f => by
    let τ := E.map f
    change ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso (E.obj y)).hom =
      (S.mapHomologyIso (E.obj x)).hom ≫ τ.app S.homology
    rw [S.homologyMap_mapNatTrans τ]
    simp)

private noncomputable def sheafifyChains (k : Type u) [Field k] (X : TopCat.{u}) :
    ((Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℕ) ⥤
      ChainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ :=
  flipChains ⋙ (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex _

private noncomputable def sheafifyChains_homologyIso (k : Type u) [Field k] (X : TopCat.{u})
    (P : (Opens X)ᵒᵖ ⥤ ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    ((sheafifyChains k X).obj P).homology n ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
          (P ⋙ homologyFunctor _ _ n) := by
  let G := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  exact ((flipChains.obj P).sc n).mapHomologyIso G ≪≫ G.mapIso (flipChainsHomologyIso P n).symm

private theorem flipChains_mono {J C : Type*} [Category* J] [Category* C] [Abelian C]
    {P Q : J ⥤ ChainComplex C ℕ} (f : P ⟶ Q)
    (hf : ∀ j, Mono (f.app j)) : Mono (flipChains.map f) := by
  apply mono_of_mono_f
  intro n
  haveI : ∀ j, Mono (((flipChains.map f).f n).app j) := fun j => by
    haveI := hf j
    exact Functor.map_mono (eval C (ComplexShape.down ℕ) n) (f.app j)
  exact NatTrans.mono_of_mono_app _

private noncomputable def subspaceSheafChainsMap (k : Type u) [Field k] (X : TopCat.{u}) (V : Set X) :
    (sheafifyChains k X).obj (subspaceRelativePresheafChains k X V) ⟶
      (sheafifyChains k X).obj (relativePresheafChains k X) :=
  (sheafifyChains k X).map (subspaceRelativePresheafMap k X V)

private theorem subspaceSheafChainsMap_mono (k : Type u) [Field k] (X : TopCat.{u}) (V : Set X) :
    Mono (subspaceSheafChainsMap k X V) := by
  let f := subspaceRelativePresheafMap k X V
  letI : Mono f := subspaceRelativePresheafMap_mono k X V
  haveI : Mono (flipChains.map f) :=
    flipChains_mono f (fun j => Functor.map_mono ((evaluation _ _).obj j) f)
  exact Functor.map_mono
    ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex _)
    (flipChains.map f)

private noncomputable def subspaceSheafChainsSeq (k : Type u) [Field k] (X : TopCat.{u}) (V : Set X) :
    ShortComplex (ChainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ) :=
  ShortComplex.mk (subspaceSheafChainsMap k X V) (cokernel.π _) (cokernel.condition _)

private theorem subspaceSheafChainsSeq_exact (k : Type u) [Field k] (X : TopCat.{u}) (V : Set X) :
    (subspaceSheafChainsSeq k X V).ShortExact := by
  letI : Mono (subspaceSheafChainsSeq k X V).f := subspaceSheafChainsMap_mono k X V
  letI : Epi (subspaceSheafChainsSeq k X V).g :=
    coequalizer.π_epi (f := subspaceSheafChainsMap k X V) (g := 0)
  exact { exact := ShortComplex.exact_cokernel (subspaceSheafChainsMap k X V) }

private noncomputable def subspacePresheafChainsPushforwardIso
    (k : Type u) [Field k] (X : TopCat.{u}) (V : Set X) :
    subspaceRelativePresheafChains k X V ≅
      (Opens.map (subspaceIncl X V)).op ⋙ relativePresheafChains k (TopCat.of V) := by
  let D := TopCat.of V
  let F := fieldChains k
  let C := ChainComplex (ModuleCat.{u} k) ℕ
  let J := (Opens X)ᵒᵖ
  let P := (Opens.map (subspaceIncl X V)).op
  let e (O : J) :
      ↥(V ∩ ((unop O : Opens X) : Set X)ᶜ) ≃ₜ
        ↥((((Opens.map (subspaceIncl X V)).obj (unop O) : Opens D) : Set D)ᶜ) :=
    { toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      invFun := fun z => ⟨z.val.val, ⟨z.val.property, z.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let a : subspaceOpenComplement X V ≅ P ⋙ openComplement D :=
    NatIso.ofComponents
      (fun O => TopCat.isoOfHomeo (X := (subspaceOpenComplement X V).obj O)
        (Y := (P ⋙ openComplement D).obj O) (e O))
      (fun _ => TopCat.ext fun _ => rfl)
  let b : (Functor.const J).obj D ≅ P ⋙ (Functor.const (Opens D)ᵒᵖ).obj D := Iso.refl _
  let t := Functor.whiskerRight (complementInclusion D) F
  let G := (Functor.whiskeringLeft _ _ C).obj P
  let s := Functor.whiskerRight (subspaceComplementInclusion X V) F
  have h : s ≫ (Functor.isoWhiskerRight b F).hom =
      (Functor.isoWhiskerRight a F).hom ≫ G.map t := by
    apply NatTrans.ext
    funext O
    simp only [s, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      G, Functor.whiskeringLeft_obj_map, t,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, ← F.map_comp]
    congr 1
  exact cokernel.mapIso s (G.map t) (Functor.isoWhiskerRight a F) (Functor.isoWhiskerRight b F) h ≪≫
    asIso (cokernelComparison t G)

private noncomputable abbrev boundaryChainsQuotient (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X] :=
  (subspaceSheafChainsSeq k X (manifoldBoundary X (m + 1))).X₃

private noncomputable def boundaryQuotient_homologyIso (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X] :
    let B := manifoldBoundary X (m + 1)
    let pull := TopCat.Sheaf.pullback (ModuleCat.{u} k) (subspaceIncl X B)
    pull.obj ((boundaryChainsQuotient k X m).homology (m + 1)) ≅
      pull.obj (((sheafifyChains k X).obj (subspaceRelativePresheafChains k X B)).homology m) := by
  let B := manifoldBoundary X (m + 1)
  let j := subspaceIncl X B
  let pull := TopCat.Sheaf.pullback (ModuleCat.{u} k) j
  letI : PreservesBinaryBiproducts pull :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts pull
  letI : pull.Additive := pull.additive_of_preservesBinaryBiproducts
  letI : PreservesFiniteLimits pull := sheafPullback_preservesFiniteLimits k j
  let P := pull.mapHomologicalComplex (ComplexShape.down ℕ)
  let S := subspaceSheafChainsSeq k X B
  let T := S.map P
  have hT : T.ShortExact := (subspaceSheafChainsSeq_exact k X B).map_of_exact P
  have hz (q : ℕ) : IsZero (T.X₂.homology q) := by
    let e : T.X₂.homology q ≅ pull.obj (orientationSheaf k X q) :=
      (S.X₂.sc q).mapHomologyIso pull ≪≫
        pull.mapIso (sheafifyChains_homologyIso k X (relativePresheafChains k X) q)
    apply IsZero.of_iso _ e
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
    intro x
    exact (orientation_stalk_isZero_at_boundary k X m (j x) x.property q).of_iso
      ((sheafPullbackStalkIso k j x).app (orientationSheaf k X q)).symm
  exact ((S.X₃.sc (m + 1)).mapHomologyIso pull).symm ≪≫
    hT.δIso (m + 1) m rfl (hz (m + 1)) (hz m) ≪≫
    (S.X₁.sc m).mapHomologyIso pull

private noncomputable def boundaryQuotient_orientationIso (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X] :
    let B := manifoldBoundary X (m + 1)
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) (subspaceIncl X B)).obj
      ((boundaryChainsQuotient k X m).homology (m + 1)) ≅
    orientationSheaf k (TopCat.of B) m := by
  let B := manifoldBoundary X (m + 1)
  let D := TopCat.of B
  let j := subspaceIncl X B
  let C := ModuleCat.{u} k
  let pull := TopCat.Sheaf.pullback C j
  let G := presheafToSheaf (Opens.grothendieckTopology X) C
  let H := homologyFunctor C (ComplexShape.down ℕ) m
  let P := subspaceRelativePresheafChains k X B
  let R := relativePresheafChains k D ⋙ H
  let e : P ⋙ H ≅ (TopCat.Presheaf.pushforward C j).obj R :=
    Functor.isoWhiskerRight (subspacePresheafChainsPushforwardIso k X B) H
  exact boundaryQuotient_homologyIso k X m ≪≫
    pull.mapIso (sheafifyChains_homologyIso k X P m) ≪≫
    pull.mapIso (G.mapIso e) ≪≫
    pullbackSheafifyPushforwardIso k j Topology.IsInducing.subtypeVal R

private noncomputable abbrev neighborhoodSections (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X) :
    U.Sheaf (ModuleCat.{u} k) ⥤ (OpenNhds x)ᵒᵖ ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) U ⋙
    (Functor.whiskeringLeft _ _ _).obj ((OpenNhds.inclusion x).op ⋙ (Opens.map i).op)

private lemma neighborhoodSections_additive (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X) : (neighborhoodSections k i x).Additive where
  map_add := by
    intros
    apply NatTrans.ext
    funext V
    rfl

private lemma isZero_colimit_of_eventual_zero {J C : Type*} [Category J] [Category C]
    [HasZeroMorphisms C] {F : J ⥤ C} [HasColimit F]
    (h : ∀ a : J, ∃ (b : J) (f : a ⟶ b), F.map f = 0) :
    IsZero (colimit F) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply colimit.hom_ext
  intro a
  obtain ⟨b, f, hf⟩ := h a
  rw [Category.comp_id, comp_zero, ← colimit.w F f, hf, zero_comp]

private theorem sectionsOnNeighborhoods_homology_isZero (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X)
    (K : CochainComplex (U.Sheaf (ModuleCat.{u} k)) ℕ) (q : ℕ)
    (h : letI := neighborhoodSections_additive k i x
      ∀ V : (OpenNhds x)ᵒᵖ, ∃ (W : (OpenNhds x)ᵒᵖ) (_ : V ⟶ W),
      IsZero ((((neighborhoodSections k i x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        K).homology q |>.obj W)) :
    letI := sectionsOnNeighborhoods_additive k i x
    IsZero ((((sectionsOnNeighborhoods k i x).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology q) := by
  letI := sectionsOnNeighborhoods_additive k i x
  let J := (OpenNhds x)ᵒᵖ
  let C := ModuleCat.{u} k
  let A := neighborhoodSections k i x
  letI : A.Additive := neighborhoodSections_additive k i x
  let S := (((A.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).sc q)
  let G := (colim : (J ⥤ C) ⥤ C)
  haveI : G.PreservesHomology := inferInstance
  have hz : IsZero (colimit S.homology) := by
    apply isZero_colimit_of_eventual_zero
    intro V
    obtain ⟨W, f, hf⟩ := h V
    exact ⟨W, f, hf.eq_of_tgt _ _⟩
  exact hz.of_iso (S.mapHomologyIso G)

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open scoped Topology

noncomputable section

private def probeSections (k : Type u) [Field k] (X : TopCat.{u}) {A : Type u}
    (S : A → Set X) : X.Presheaf (ModuleCat.{u} k) where
  obj V := ModuleCat.of k ({a : A // S a ⊆ V.unop} → k)
  map f := ModuleCat.ofHom
    { toFun := fun g a => g ⟨a.val, a.property.trans (leOfHom f.unop)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem probeSections_patch {X : TopCat.{u}} [RegularSpace X]
    {A : Type u} (S : A → Set X) (anchor : A → X) (ha : ∀ a, anchor a ∈ S a)
    (V : Opens X) [ParacompactSpace V] {k : Type u} [Field k]
    (F : X.Sheaf (ModuleCat.{u} k)) (η : probeSections k X S ⟶ F.obj)
    (t : F.obj.obj (op V))
    (hlift : ∀ x : V, ∃ (W : Opens X) (h : W ≤ V) (_ : x.val ∈ W)
      (s : (probeSections k X S).obj (op W)),
      η.app (op W) s = F.obj.map (homOfLE h).op t)
    (hinj : ∀ x : X, Function.Injective ((TopCat.Presheaf.stalkFunctor _ x).map η)) :
    ∃ s : (probeSections k X S).obj (op V), η.app (op V) s = t := by
  classical
  let P := probeSections k X S
  choose W hWV hxW s hs using hlift
  let W' (x : V) : Set V := Subtype.val ⁻¹' (W x : Set X)
  have hW'o (x : V) : IsOpen (W' x) := (W x).2.preimage continuous_subtype_val
  have hW'x (x : V) : W' x ∈ 𝓝 x := (hW'o x).mem_nhds (hxW x)
  have hn (x : V) : ∃ L : Set V, IsOpen L ∧ x ∈ L ∧ closure L ⊆ W' x := by
    obtain ⟨C, hC, hCc, hCW⟩ := exists_mem_nhds_isClosed_subset (hW'x x)
    obtain ⟨L, hLC, hLo, hxL⟩ := mem_nhds_iff.mp hC
    exact ⟨L, hLo, hxL, (closure_minimal hLC hCc).trans hCW⟩
  choose L hLo hxL hLW using hn
  have hLc : ⋃ x, L x = univ :=
    iUnion_eq_univ_iff.mpr fun x => ⟨x, hxL x⟩
  obtain ⟨R, hRo, hRc, hRf, hRL⟩ := precise_refinement L hLo hLc
  have hRW (i : V) : closure (R i) ⊆ W' i := (closure_mono (hRL i)).trans (hLW i)
  have hc (y : V) : ∃ i, y ∈ closure (R i) := by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hRc y
    exact ⟨i, subset_closure hi⟩
  let pick (a : {a : A // S a ⊆ (V : Set X)}) :=
    (hc ⟨anchor a.val, a.property (ha a.val)⟩).choose
  have hp (a : {a : A // S a ⊆ (V : Set X)}) :
      (⟨anchor a.val, a.property (ha a.val)⟩ : V) ∈ closure (R (pick a)) :=
    (hc _).choose_spec
  let b : P.obj (op V) := fun a =>
    if h : S a.val ⊆ (W (pick a) : Set X) then s (pick a) ⟨a.val, h⟩ else 0
  refine ⟨b, ?_⟩
  apply TopCat.Presheaf.section_ext F V
  intro x hx
  let x' : V := ⟨x, hx⟩
  have hlocal (i : V) (hi : x' ∈ closure (R i)) :
      ∃ (N : Opens X) (_ : x ∈ N) (a : N ⟶ W i) (c : N ⟶ W x'),
        P.map a.op (s i) = P.map c.op (s x') := by
    have hxi : x ∈ W i := hRW i hi
    apply P.germ_eq x hxi (hxW x')
    apply hinj x
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply, hs i, hs x',
      TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  let I := {i : V // x' ∈ closure (R i)}
  haveI : Finite I := (hRf.closure.point_finite x').to_subtype
  choose N hxN a c heq using fun i : I => hlocal i i.property
  have hN : ∀ᶠ y in 𝓝 x', ∀ i : I, y.val ∈ N i := by
    rw [Filter.eventually_all]
    exact fun i => ((N i).2.preimage continuous_subtype_val).mem_nhds (hxN i)
  have hnear : ∀ᶠ y in 𝓝 x', (∀ i : I, y.val ∈ N i) ∧
      ∀ i : V, y ∈ closure (R i) → x' ∈ closure (R i) :=
    hN.and (hRf.closure.eventually_subset (fun _ => isClosed_closure) x')
  obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.mp hnear
  let Z : Opens X := ⟨Subtype.val '' T, V.2.isOpenEmbedding_subtypeVal.isOpenMap _ hTo⟩
  have hxZ : x ∈ Z := ⟨x', hxT, rfl⟩
  have hZV : Z ≤ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact y.property
  have hZX : Z ≤ W x' := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hc x'
    exact (c ⟨i, hi⟩).le ((hT hy).1 ⟨i, hi⟩)
  have hres : P.map (homOfLE hZV).op b =
      P.map (homOfLE hZX).op (s x') := by
    funext g
    let gV : {a : A // S a ⊆ (V : Set X)} := ⟨g.val, g.property.trans hZV⟩
    have hgz : anchor g.val ∈ Z := g.property (ha g.val)
    obtain ⟨y, hy, hgy⟩ := hgz
    have hy' : (⟨anchor g.val, gV.property (ha g.val)⟩ : V) = y :=
      Subtype.ext hgy.symm
    have hi : x' ∈ closure (R (pick gV)) := (hT hy).2 _ (hy' ▸ hp gV)
    let i : I := ⟨pick gV, hi⟩
    have hZN : Z ≤ N i := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hT hz).1 i
    let gN : {a : A // S a ⊆ (N i : Set X)} := ⟨g.val, g.property.trans hZN⟩
    have hgood : S gV.val ⊆ (W (pick gV) : Set X) :=
      gN.property.trans (a i).le
    change b gV = s x' ⟨g.val, g.property.trans hZX⟩
    dsimp only [b]
    rw [dif_pos hgood]
    exact congrFun (heq i) gN
  rw [← F.presheaf.germ_res_apply (homOfLE hZV) x hxZ (η.app (op V) b),
    ← F.presheaf.germ_res_apply (homOfLE hZV) x hxZ t]
  have hη (U U' : Opens X) (h : U ≤ U') (z : P.obj (op U')) :
      F.obj.map (homOfLE h).op (η.app (op U') z) =
        η.app (op U) (P.map (homOfLE h).op z) :=
    ConcreteCategory.congr_hom (η.naturality (homOfLE h).op).symm z
  rw [hη _ _ hZV, hres, ← hη _ _ hZX, hs x']
  congr 1
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

private theorem probeSections_sheafify_surjective {X : TopCat.{u}} [RegularSpace X]
    {A : Type u} (S : A → Set X) (anchor : A → X) (ha : ∀ a, anchor a ∈ S a)
    (V : Opens X) [ParacompactSpace V] (k : Type u) [Field k] :
    Function.Surjective (((sheafificationAdjunction (Opens.grothendieckTopology X)
      (ModuleCat.{u} k)).unit.app (probeSections k X S)).app (op V)) := by
  let C := ModuleCat.{u} k
  let P := probeSections k X S
  let J := Opens.grothendieckTopology X
  let F := (presheafToSheaf J C).obj P
  let η := (sheafificationAdjunction J C).unit.app P
  have hbij (x : X) : Function.Bijective ((TopCat.Presheaf.stalkFunctor C x).map η) := by
    haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hloc := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks η).2
    (fun x => (hbij x).2)
  intro t
  apply probeSections_patch S anchor ha V F η t _ (fun x => (hbij x).1)
  intro x
  obtain ⟨W, h, ⟨z, hz⟩, hx⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff η).1 hloc V t x.val x.property
  exact ⟨W, h, hx, z, hz⟩

private theorem probeSections_sheafify_isFlasque {X : TopCat.{u}} [RegularSpace X]
    (hpar : ∀ V : Opens X, ParacompactSpace V)
    {A : Type u} (S : A → Set X) (anchor : A → X) (ha : ∀ a, anchor a ∈ S a)
    (k : Type u) [Field k] :
    TopCat.Sheaf.IsFlasque ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
      (probeSections k X S)) where
  epi {U V} f := by
    classical
    let P := probeSections k X S
    let J := Opens.grothendieckTopology X
    let F := (presheafToSheaf J (ModuleCat.{u} k)).obj P
    let η := (sheafificationAdjunction J (ModuleCat.{u} k)).unit.app P
    letI := hpar V.unop
    apply (ModuleCat.epi_iff_surjective (F.obj.map f)).2
    intro t
    obtain ⟨s, rfl⟩ := probeSections_sheafify_surjective S anchor ha V.unop k t
    let g : P.obj U := fun a =>
      if h : S a.val ⊆ (V.unop : Set X) then s ⟨a.val, h⟩ else 0
    refine ⟨η.app U g, ?_⟩
    change F.obj.map f (η.app U g) = η.app V s
    have he := ConcreteCategory.congr_hom (η.naturality f).symm g
    change F.obj.map f (η.app U g) = η.app V (P.map f g) at he
    rw [he]
    congr 1
    funext a
    change g ⟨a.val, a.property.trans f.unop.le⟩ = s a
    exact dif_pos a.property

end


private def inclusionPreimageHomeomorph (X : TopCat.{u}) (S : Set X) (V : Opens X) :
    ↥((Opens.map (subspaceIncl X S)).obj V) ≃ₜ ↥((V : Set X) ∩ S) where
  toFun z := ⟨z.val.val, ⟨z.property, z.val.property⟩⟩
  invFun z := ⟨⟨z.val, z.property.2⟩, z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem boundary_resolution_stalk_isZero_of_contractible (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (x : X) (hx : x ∈ manifoldBoundary X (m + 1))
    (K : CochainComplex
      ((TopCat.of ((manifoldBoundary X (m + 1))ᶜ : Set X)).Sheaf (ModuleCat.{u} k)) ℕ)
    (q : ℕ) :
    let U := (manifoldBoundary X (m + 1))ᶜ
    let i := subspaceIncl X U
    letI := neighborhoodSections_additive k i x
    letI := sectionsOnNeighborhoods_additive k i x
    (∀ W : (OpenNhds x)ᵒᵖ,
      ContractibleSpace ↥((Opens.map i).obj W.unop.1) →
        IsZero ((((neighborhoodSections k i x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          K).homology q |>.obj W)) →
    IsZero ((((sectionsOnNeighborhoods k i x).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology q) := by
  dsimp only
  intro h
  apply sectionsOnNeighborhoods_homology_isZero
  intro V
  let B := manifoldBoundary X (m + 1)
  obtain ⟨W, hW, hxW, hWV, hcon⟩ :=
    boundary_contractible_interior_nhd X m x hx V.unop.1 V.unop.1.2 V.unop.2
  let W' : OpenNhds x := ⟨⟨W, hW⟩, hxW⟩
  refine ⟨op W', (homOfLE (show W' ≤ V.unop from hWV)).op, h (op W') ?_⟩
  letI : ContractibleSpace (W ∩ Bᶜ : Set X) := hcon
  exact (inclusionPreimageHomeomorph X (Bᶜ : Set X) W'.1).contractibleSpace

noncomputable section

private abbrev fieldDual (k : Type u) [Field k] :
    (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k :=
  (linearYoneda k (ModuleCat.{u} k)).obj (ModuleCat.of k k)

private abbrev chainDual (k : Type u) [Field k] :
    (ChainComplex (ModuleCat.{u} k) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} k) ℕ :=
  HomologicalComplex.opFunctor _ (ComplexShape.down ℕ) ⋙
    (fieldDual k).mapHomologicalComplex (ComplexShape.up ℕ)

private abbrev openSubspaces (X : TopCat.{u}) : Opens X ⥤ TopCat.{u} where
  obj V := TopCat.of (V : Set X)
  map f := subspaceMap X (leOfHom f)

private abbrev singularCochainPresheaf (k : Type u) [Field k] (X : TopCat.{u}) :
    X.Presheaf (CochainComplex (ModuleCat.{u} k) ℕ) :=
  (openSubspaces X ⋙ fieldChains k).op ⋙ chainDual k

private abbrev singularCochainPresheafAt (k : Type u) [Field k] (X : TopCat.{u}) (n : ℕ) :
    X.Presheaf (ModuleCat.{u} k) :=
  singularCochainPresheaf k X ⋙ HomologicalComplex.eval _ _ n

private abbrev simplexSupport {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :=
  range (simplexHom σ)

private def simplexAnchor {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) : X :=
  simplexHom σ (simplexVertices ⦋n⦌ (0 : Fin (n + 1)))

private theorem simplexAnchor_mem {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexAnchor σ ∈ simplexSupport σ :=
  mem_range_self _

private def localSimplex {X : TopCat.{u}} (V : Set X) (n : ℕ)
    (σ : {σ : (TopCat.toSSet.obj X) _⦋n⦌ // simplexSupport σ ⊆ V}) :
    (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x => ⟨simplexHom σ.val x, σ.property (mem_range_self x)⟩,
    (simplexHom σ.val).hom.continuous.subtype_mk _⟩)

private def ambientSimplex {X : TopCat.{u}} (V : Set X) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) :
    {σ : (TopCat.toSSet.obj X) _⦋n⦌ // simplexSupport σ ⊆ V} :=
  ⟨(TopCat.toSSet.map (subspaceIncl X V)).app _ σ, by
    rintro y ⟨s, rfl⟩
    exact (simplexHom σ s).property⟩

@[simp] private theorem localSimplex_ambient {X : TopCat.{u}} (V : Set X) (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) :
    localSimplex V n (ambientSimplex V n σ) = σ := by
  apply ULift.ext
  apply TopCat.ext
  intro x
  rfl

@[simp] private theorem ambientSimplex_local {X : TopCat.{u}} (V : Set X) (n : ℕ)
    (σ : {σ : (TopCat.toSSet.obj X) _⦋n⦌ // simplexSupport σ ⊆ V}) :
    ambientSimplex V n (localSimplex V n σ) = σ := by
  apply Subtype.ext
  apply ULift.ext
  apply TopCat.ext
  intro x
  rfl

private def simplexCochainIso (k : Type u) [Field k] (S : SSet.{u}) (n : ℕ) :
    (fieldDual k).obj (op ((S.chainComplex (ModuleCat.of k k)).X n)) ≅
      ModuleCat.of k (S _⦋n⦌ → k) := by
  let R := ModuleCat.of k k
  let c := S.isColimitChainComplexXCofan (R := R) n
  let g (a : S _⦋n⦌ → k) (s : S _⦋n⦌) : R ⟶ R :=
    ModuleCat.ofHom (LinearMap.id.smulRight (a s))
  let l (a : S _⦋n⦌ → k) : (S.chainComplex R).X n ⟶ R := c.desc (Cofan.mk R (g a))
  have hl (a : S _⦋n⦌ → k) (s : S _⦋n⦌) :
      S.ιChainComplex (R := R) s ≫ l a = g a s := c.fac _ ⟨s⟩
  refine
    { hom := ModuleCat.ofHom
        { toFun := fun f s => f ((S.ιChainComplex (R := R) s) 1)
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      inv := ModuleCat.ofHom
        { toFun := l
          map_add' := ?_
          map_smul' := ?_ }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · intro a b
    apply Cofan.IsColimit.hom_ext c
    intro s
    change S.ιChainComplex s ≫ l (a + b) = S.ιChainComplex s ≫ (l a + l b)
    rw [Preadditive.comp_add, hl, hl, hl]
    apply ConcreteCategory.hom_ext
    intro x
    exact mul_add x (a s) (b s)
  · intro a b
    apply Cofan.IsColimit.hom_ext c
    intro s
    change S.ιChainComplex s ≫ l (a • b) = S.ιChainComplex s ≫ (a • l b)
    rw [Linear.comp_smul, hl, hl]
    apply ConcreteCategory.hom_ext
    intro x
    change x * (a * b s) = a * (x * b s)
    ring
  · apply ConcreteCategory.hom_ext
    intro f
    change (S.chainComplex R).X n ⟶ R at f
    change l (fun s => f (S.ιChainComplex (R := R) s 1)) = f
    apply Cofan.IsColimit.hom_ext c
    intro s
    change S.ιChainComplex s ≫ l (fun s => f (S.ιChainComplex (R := R) s 1)) = _
    rw [hl]
    apply ConcreteCategory.hom_ext
    intro x
    change x • f (S.ιChainComplex (R := R) s 1) = (S.ιChainComplex s ≫ f) x
    rw [← map_smul, ← map_smul]
    simp
  · apply ConcreteCategory.hom_ext
    intro a
    funext s
    change (S.ιChainComplex s ≫ l a) 1 = a s
    rw [hl]
    exact one_mul _

private def singularCochainPresheafAtIso (k : Type u) [Field k] (X : TopCat.{u}) (n : ℕ) :
    singularCochainPresheafAt k X n ≅ probeSections k X (simplexSupport (X := X) (n := n)) := by
  refine NatIso.ofComponents (fun V => simplexCochainIso k _ n ≪≫ ?_) ?_
  · exact (LinearEquiv.ofLinear
      { toFun := fun a σ => a (localSimplex (V.unop : Set X) n σ)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      { toFun := fun a σ => a (ambientSimplex (V.unop : Set X) n σ)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      (by
        ext a σ
        exact congrArg a (ambientSimplex_local _ _ _))
      (by
        ext a σ
        exact congrArg a (localSimplex_ambient _ _ _))).toModuleIso
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro a
    change (((TopCat.toSSet.obj ((openSubspaces X).obj U.unop)).chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k k) at a
    funext σ
    change ((SSet.chainComplexMap (TopCat.toSSet.map ((openSubspaces X).map f.unop))
      (ModuleCat.of k k)).f n ≫ a)
      ((TopCat.toSSet.obj (TopCat.of (V.unop : Set X))).ιChainComplex (R := ModuleCat.of k k) (localSimplex _ _ σ) 1) = _
    rw [show ((SSet.chainComplexMap (TopCat.toSSet.map ((openSubspaces X).map f.unop))
        (ModuleCat.of k k)).f n ≫ a)
        ((TopCat.toSSet.obj (TopCat.of (V.unop : Set X))).ιChainComplex (R := ModuleCat.of k k)
          (localSimplex _ _ σ) 1) =
        (((TopCat.toSSet.obj (TopCat.of (V.unop : Set X))).ιChainComplex (R := ModuleCat.of k k)
          (localSimplex _ _ σ) ≫ (SSet.chainComplexMap
            (TopCat.toSSet.map ((openSubspaces X).map f.unop)) (ModuleCat.of k k)).f n) ≫ a) 1
        from rfl, SSet.ι_chainComplexMap_f]
    rfl

private theorem field_injective (k : Type u) [Field k] (J : ModuleCat.{u} k) : Injective J where
  factors {X Y} f g hg := by
    letI := hg
    obtain ⟨r, hr⟩ := g.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective g).mp hg))
    refine ⟨ModuleCat.ofHom (f.hom.comp r), ?_⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun h : X →ₗ[k] X => f (h x)) hr

private theorem fieldDual_preservesHomology (k : Type u) [Field k] : (fieldDual k).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply (ShortComplex.moduleCat_exact_iff _).2
  let T := S.unop
  intro b hb
  change T.X₂ ⟶ ModuleCat.of k k at b
  have hT := (ShortComplex.exact_unop_iff S).2 hS
  haveI := hT.mono_cokernelDesc
  letI := field_injective k (ModuleCat.of k k)
  have hb' : T.f ≫ b = 0 := hb
  let d := cokernel.desc T.f b hb'
  let c := Injective.factorThru d (cokernel.desc T.f T.g T.zero)
  refine ⟨c, ?_⟩
  change T.g ≫ c = b
  rw [← cokernel.π_desc T.f T.g T.zero, Category.assoc,
    Injective.comp_factorThru, cokernel.π_desc]

private theorem chainDual_quasiIso (k : Type u) [Field k]
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) [QuasiIso f] :
    QuasiIso ((chainDual k).map f.op) := by
  letI := fieldDual_preservesHomology k
  change QuasiIso ((fieldDual k).mapHomologicalComplex _ |>.map
    ((HomologicalComplex.opFunctor _ _).map f.op))
  infer_instance

private def pointChainsIso (k : Type u) [Field k] (X : TopCat.{u}) [Unique X] :
    (fieldChains k).obj X ≅ ChainComplex.alternatingConst.obj (ModuleCat.of k k) := by
  let R := ModuleCat.of k k
  let S := TopCat.toSSet.obj X
  let D : SimplicialObject (ModuleCat.{u} k) := S ⋙ sigmaConst.obj R
  let T : SimplicialObject (ModuleCat.{u} k) := (Functor.const _).obj R
  let σ (n : SimplexCategoryᵒᵖ) : S.obj n :=
    ULift.up (TopCat.ofHom (ContinuousMap.const _ default))
  have he (n : SimplexCategoryᵒᵖ) (a b : S.obj n) : a = b := by
    apply ULift.ext
    exact TopCat.ext fun _ => Subsingleton.elim _ _
  let τ : T ⟶ D :=
    { app := fun n => Sigma.ι (fun _ : S.obj n => R) (σ n)
      naturality := fun n m f => by
        simp only [T, Functor.const_obj_map, Category.id_comp]
        change Sigma.ι (fun _ : S.obj m => R) (σ m) = Sigma.ι (fun _ : S.obj n => R) (σ n) ≫ Sigma.map' (S.map f) (fun _ => 𝟙 R)
        simp only [Sigma.map', Sigma.ι_desc, Category.id_comp]
        exact congrArg (Sigma.ι (fun _ : S.obj m => R)) (he m (σ m) (S.map f (σ n))) }
  have hτ (n) : IsIso (τ.app n) := by
    let r : D.obj n ⟶ R := Sigma.desc (fun _ => 𝟙 R)
    have h₁ : τ.app n ≫ r = 𝟙 R := Sigma.ι_desc _ _
    have h₂ : r ≫ τ.app n = 𝟙 (D.obj n) := by
      apply Sigma.hom_ext
      intro a
      change Sigma.ι _ a ≫ Sigma.desc _ ≫ τ.app n = Sigma.ι _ a ≫ 𝟙 _
      rw [Sigma.ι_desc_assoc, Category.id_comp, Category.comp_id]
      exact congrArg (Sigma.ι _) (he n _ _)
    exact ⟨⟨r, h₁, h₂⟩⟩
  let iso : T ≅ D := NatIso.ofComponents (fun n => letI := hτ n; asIso (τ.app n))
    (fun f => τ.naturality f)
  exact (AlgebraicTopology.alternatingFaceMapComplex _).mapIso iso.symm ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app R

private theorem contractible_chains_exact (k : Type u) [Field k] (X : TopCat.{u})
    [ContractibleSpace X] (q : ℕ) (hq : q ≠ 0) :
    ((fieldChains k).obj X).ExactAt q := by
  let P := TopCat.of (PUnit.{u + 1})
  let f : X ⟶ P := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  haveI : QuasiIso ((fieldChains k).map f) :=
    chain_quasiIso_of_contractible (ModuleCat.of k k) f
  rw [exactAt_iff_of_quasiIsoAt ((fieldChains k).map f)]
  rw [exactAt_iff_of_quasiIsoAt (pointChainsIso k P).hom]
  exact ChainComplex.alternatingConst_exactAt _ _ hq

private def presheafCochains (k : Type u) [Field k] (X : TopCat.{u}) :
    CochainComplex (X.Presheaf (ModuleCat.{u} k)) ℕ where
  X := singularCochainPresheafAt k X
  d a b :=
    { app := fun V => ((singularCochainPresheaf k X).obj V).d a b
      naturality := fun _ _ f => ((singularCochainPresheaf k X).map f).comm a b }
  shape a b h := by
    apply NatTrans.ext
    funext V
    exact ((singularCochainPresheaf k X).obj V).shape a b h
  d_comp_d' a b c _ _ := by
    apply NatTrans.ext
    funext V
    exact ((singularCochainPresheaf k X).obj V).d_comp_d a b c

private abbrev sheafCochains (k : Type u) [Field k] (X : TopCat.{u}) :
    CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (presheafCochains k X)

private abbrev sheafEvaluation (k : Type u) [Field k] (X : TopCat.{u}) (V : Opens X) :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙
    (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op V)

private instance sheafEvaluation_additive (k : Type u) [Field k] (X : TopCat.{u}) (V : Opens X) :
    (sheafEvaluation k X V).Additive where
  map_add := rfl

private theorem singularCochain_sheafify_surjective {X : TopCat.{u}} [RegularSpace X]
    (V : Opens X) [ParacompactSpace V] (k : Type u) [Field k] (n : ℕ) :
    Function.Surjective ((toSheafify (Opens.grothendieckTopology X)
      (singularCochainPresheafAt k X n)).app (op V)) := by
  let P := singularCochainPresheafAt k X n
  let A := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  let e := singularCochainPresheafAtIso k X n
  let e' := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapIso e
  let g := (A.unit.app P).app (op V)
  have hcomm := NatTrans.congr_app (A.unit.naturality e.hom) (op V)
  change e.hom.app (op V) ≫ (A.unit.app _).app (op V) = g ≫ e'.hom.hom.app (op V) at hcomm
  intro a
  obtain ⟨b, hb⟩ := probeSections_sheafify_surjective (simplexSupport (n := n)) simplexAnchor
    simplexAnchor_mem V k (e'.hom.hom.app (op V) a)
  refine ⟨e.inv.app (op V) b, ?_⟩
  have hid := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op V)) b
  apply (ConcreteCategory.isIso_iff_bijective (e'.hom.hom.app (op V))).1 inferInstance |>.1
  have he := ConcreteCategory.congr_hom hcomm (e.inv.app (op V) b)
  change e.hom.app (op V) (e.inv.app (op V) b) = b at hid
  change (A.unit.app _).app (op V) (e.hom.app (op V) (e.inv.app (op V) b)) =
    e'.hom.hom.app (op V) (g (e.inv.app (op V) b)) at he
  rw [hid] at he
  exact he.symm.trans hb

private theorem sheafCochains_flasque {X : TopCat.{u}} [RegularSpace X]
    (hpar : ∀ V : Opens X, ParacompactSpace V) (k : Type u) [Field k] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((sheafCochains k X).X n) := by
  let e := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapIso
    (singularCochainPresheafAtIso k X n)
  letI := probeSections_sheafify_isFlasque hpar (simplexSupport (n := n)) simplexAnchor simplexAnchor_mem k
  constructor
  intro U V f
  have h := e.inv.hom.naturality f
  haveI : Epi (e.inv.hom.app U) := inferInstance
  haveI : Epi (((e.inv.hom.app U) ≫ ((sheafCochains k X).X n).obj.map f)) := by
    change Epi (e.inv.hom.app U ≫ ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (singularCochainPresheafAt k X n)).obj.map f)
    rw [← h]
    exact epi_comp _ _
  exact epi_of_epi (e.inv.hom.app U) _

end

noncomputable section

private theorem sheafification_eq_zero_locally {X : TopCat.{u}} {k : Type u} [Field k]
    (P : X.Presheaf (ModuleCat.{u} k)) (V : Opens X) (s : P.obj (op V))
    (hs : (toSheafify (Opens.grothendieckTopology X) P).app (op V) s = 0) (x : V) :
    ∃ (W : Opens X) (h : W ⟶ V) (_ : x.val ∈ W), P.map h.op s = 0 := by
  let η := toSheafify (Opens.grothendieckTopology X) P
  let E := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x.val
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x.val (ModuleCat.{u} k) P
  have h : P.germ V x.val x.property s = P.germ V x.val x.property 0 := by
    apply (ConcreteCategory.isIso_iff_bijective (E.map η)).1 inferInstance |>.1
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      hs]
    simp [η] <;> rfl
  obtain ⟨W, hx, a, b, hab⟩ := P.germ_eq x.val x.property x.property s 0 h
  exact ⟨W, a, hx, hab.trans (map_zero _)⟩

private theorem sheafification_eq_of_locally_eq {X : TopCat.{u}} {k : Type u} [Field k]
    (P : X.Presheaf (ModuleCat.{u} k)) (V : Opens X) (s t : P.obj (op V))
    (h : ∀ x : V, ∃ (W : Opens X) (a : W ⟶ V) (_ : x.val ∈ W),
      P.map a.op s = P.map a.op t) :
    (toSheafify (Opens.grothendieckTopology X) P).app (op V) s =
      (toSheafify (Opens.grothendieckTopology X) P).app (op V) t := by
  let η := toSheafify (Opens.grothendieckTopology X) P
  let F := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj P
  apply TopCat.Presheaf.section_ext F V
  intro x hx
  obtain ⟨W, a, hW, hst⟩ := h ⟨x, hx⟩
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
      ← TopCat.Presheaf.stalkFunctor_map_germ_apply]
  congr 1
  rw [← P.germ_res_apply a x hW s, ← P.germ_res_apply a x hW t, hst]

private theorem smallChain_eq_of_cover (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (q : ℕ)
    {a b : ((fieldChains k).obj X).X q ⟶ ModuleCat.of k k}
    (h : ∀ i, ((fieldChains k).map (subspaceIncl X (V i))).f q ≫ a =
      ((fieldChains k).map (subspaceIncl X (V i))).f q ≫ b) :
    (smallChainIncl k X V).f q ≫ a = (smallChainIncl k X V).f q ≫ b := by
  change (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X q ⟶ ModuleCat.of k k) at a b
  apply SSet.chainComplex_hom_ext
  intro σ
  change SSet.ιChainComplex _ σ ≫ (smallChainIncl k X V).f q ≫ a =
    SSet.ιChainComplex _ σ ≫ (smallChainIncl k X V).f q ≫ b
  change _ ≫ (SSet.chainComplexMap _ _).f q ≫ a =
    _ ≫ (SSet.chainComplexMap _ _).f q ≫ b
  rw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
  obtain ⟨i, hi⟩ := σ.property
  let τ := localSimplex (V i) q ⟨σ.val, hi⟩
  have ht : (TopCat.toSSet.map (subspaceIncl X (V i))).app _ τ = σ.val :=
    congrArg (fun t : {τ : (TopCat.toSSet.obj X) _⦋q⦌ // simplexSupport τ ⊆ V i} => t.val) (ambientSimplex_local (V i) q ⟨σ.val, hi⟩)
  have h' := congrArg (fun f => (TopCat.toSSet.obj (TopCat.of (V i))).ιChainComplex τ ≫ f) (h i)
  change _ ≫ (SSet.chainComplexMap _ _).f q ≫ a =
    _ ≫ (SSet.chainComplexMap _ _).f q ≫ b at h'
  rwa [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc, ht] at h'

set_option maxHeartbeats 2500000 in
private theorem singular_coboundary_of_cover (k : Type u) [Field k] (X : TopCat.{u})
    [ContractibleSpace X] {ι : Type*} (U : ι → Set X)
    (hcover : (⋃ x, interior (U x)) = univ) (n : ℕ)
    (c : ((fieldChains k).obj X).X (n + 1) ⟶ ModuleCat.of k k)
    (hlocal : ∀ x, ((fieldChains k).map (subspaceIncl X (U x))).f (n + 2) ≫
        ((fieldChains k).obj X).d (n + 2) (n + 1) ≫ c = 0) :
    ∃ b' : ((fieldChains k).obj X).X n ⟶ ModuleCat.of k k,
      ∀ x, ((fieldChains k).map (subspaceIncl X (U x))).f (n + 1) ≫
        ((fieldChains k).obj X).d (n + 1) n ≫ b' =
          ((fieldChains k).map (subspaceIncl X (U x))).f (n + 1) ≫ c := by
  let K := (fieldChains k).obj X
  let R := ModuleCat.of k k
  let B := (smallSingularSet X U).toSSet.chainComplex R
  let I : B ⟶ K := smallChainIncl k X U
  haveI : QuasiIso I := smallChainIncl_quasiIso k X U hcover
  have hK : K.ExactAt (n + 1) := contractible_chains_exact k _ _ (by omega)
  have hB : B.ExactAt (n + 1) := (exactAt_iff_of_quasiIsoAt I _).2 hK
  have hcoc : B.d (n + 2) (n + 1) ≫ I.f (n + 1) ≫ c = 0 := by
    rw [← Category.assoc, ← I.comm, Category.assoc]
    calc
      I.f (n + 2) ≫ K.d (n + 2) (n + 1) ≫ c =
          I.f (n + 2) ≫ (0 : K.X (n + 2) ⟶ R) := by
        apply smallChain_eq_of_cover k X U
        intro x
        simpa only [Category.assoc, comp_zero] using hlocal x
      _ = 0 := comp_zero
  letI := fieldDual_preservesHomology k
  let D := (chainDual k).obj (op B)
  have hB' := (B.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).mp hB
  have hBop := (ShortComplex.exact_op_iff _).2 hB'
  have hD : (D.sc' n (n + 1) (n + 2)).Exact := hBop.map (fieldDual k)
  rw [ShortComplex.moduleCat_exact_iff] at hD
  obtain ⟨b, hb⟩ := hD (I.f (n + 1) ≫ c) hcoc
  letI : Mono (I.f n) := by
    haveI : Mono I := smallChainIncl_mono k X U
    exact Functor.map_mono (HomologicalComplex.eval _ _ n) I
  letI := field_injective k R
  change B.X n ⟶ R at b
  let b' : K.X n ⟶ R := Injective.factorThru b (I.f n)
  refine ⟨b', fun x => ?_⟩
  have hr : I.f (n + 1) ≫ K.d (n + 1) n ≫ b' = I.f (n + 1) ≫ c := by
    rw [← Category.assoc, I.comm, Category.assoc]
    have hfac : I.f n ≫ b' = b := Injective.comp_factorThru b (I.f n)
    rw [hfac]
    exact hb
  let T := TopCat.toSSet.obj (TopCat.of (U x))
  let G := TopCat.toSSet.map (subspaceIncl X (U x))
  let l : T ⟶ (smallSingularSet X U).toSSet :=
    { app := fun m => TypeCat.ofHom fun s => ⟨G.app m s, ⟨x, by
        rintro y ⟨t, rfl⟩
        exact (simplexHom (X := TopCat.of (U x)) s t).property⟩⟩
      naturality := fun _ _ f => by
        ext s
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (G.naturality f) s }
  have hli : SSet.chainComplexMap l R ≫ I =
      (fieldChains k).map (subspaceIncl X (U x)) := by
    change _ ≫ SSet.chainComplexMap _ R = _
    rw [← Functor.map_comp]
    rfl
  have hrl := congrArg (fun f => (SSet.chainComplexMap l R).f (n + 1) ≫ f) hr
  simp only [← Category.assoc, ← HomologicalComplex.comp_f, hli] at hrl
  exact hrl

set_option maxHeartbeats 1000000 in
private theorem sheafCochains_sections_exact {X : TopCat.{u}} [RegularSpace X]
    (V : Opens X) [ParacompactSpace V] [ContractibleSpace V]
    (k : Type u) [Field k] (n : ℕ) :
    (((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (sheafCochains k X)).ExactAt (n + 1) := by
  classical
  let A := ModuleCat.{u} k
  let R := ModuleCat.of k k
  let J := Opens.grothendieckTopology X
  let P := presheafCochains k X
  let K := (fieldChains k).obj ((openSubspaces X).obj V)
  let E := sheafEvaluation k X V
  let S := ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafCochains k X))
  let η (m : ℕ) := (toSheafify J (P.X m)).app (op V)
  have hδ (a b : ℕ) (v : K.X a ⟶ R) :
      η b (K.d b a ≫ v) = S.d a b (η a v) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafificationAdjunction J A).unit.naturality (P.d a b)) (op V)) v
  rw [HomologicalComplex.exactAt_iff' S n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨c, hc⟩ := singularCochain_sheafify_surjective V k (n + 1) z
  change K.X (n + 1) ⟶ R at c
  change η (n + 1) c = z at hc
  have hdc : η (n + 2) (K.d (n + 2) (n + 1) ≫ c) = 0 := by
    exact (hδ (n + 1) (n + 2) c).trans ((congrArg (fun t => S.d (n + 1) (n + 2) t) hc).trans hz)
  choose W a hx hW using fun x : V =>
    sheafification_eq_zero_locally (P.X (n + 2)) V (K.d (n + 2) (n + 1) ≫ c) hdc x
  let U (x : V) : Set V := (Subtype.val : V → X) ⁻¹' (W x : Set X)
  let g (x : V) : TopCat.of (W x : Set X) ⟶ TopCat.of (U x) :=
    TopCat.ofHom ⟨fun z => ⟨⟨z.val, (leOfHom (a x)) z.property⟩, z.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let e (x : V) : TopCat.of (U x) ⟶ TopCat.of (W x : Set X) :=
    TopCat.ofHom ⟨fun z => ⟨z.val.val, z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hl (x : V) : e x ≫ (openSubspaces X).map (a x) =
      subspaceIncl ((openSubspaces X).obj V) (U x) := rfl
  have hg (x : V) : g x ≫ subspaceIncl ((openSubspaces X).obj V) (U x) =
      (openSubspaces X).map (a x) := rfl
  have hcover : (⋃ x, interior (U x)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    exact ⟨x, ((W x).2.preimage continuous_subtype_val).interior_eq.symm ▸ hx x⟩
  have hlocal (x : V) :
      ((fieldChains k).map (subspaceIncl ((openSubspaces X).obj V) (U x))).f (n + 2) ≫
        K.d (n + 2) (n + 1) ≫ c = 0 := by
    have hx' : ((fieldChains k).map ((openSubspaces X).map (a x))).f (n + 2) ≫
        K.d (n + 2) (n + 1) ≫ c = 0 := hW x
    rw [← hl, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc, hx', comp_zero]
  obtain ⟨b', hb'⟩ := singular_coboundary_of_cover k ((openSubspaces X).obj V) U hcover n c hlocal
  refine ⟨η n b', ?_⟩
  change S.d n (n + 1) (η n b') = z
  rw [← hδ n (n + 1) b', ← hc]
  apply sheafification_eq_of_locally_eq (P.X (n + 1))
  intro x
  refine ⟨W x, a x, hx x, ?_⟩
  change ((fieldChains k).map ((openSubspaces X).map (a x))).f (n + 1) ≫
      K.d (n + 1) n ≫ b' =
    ((fieldChains k).map ((openSubspaces X).map (a x))).f (n + 1) ≫ c
  rw [← hg, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]
  exact congrArg (fun f => ((fieldChains k).map (g x)).f (n + 1) ≫ f) (hb' x)

private abbrev sheafSectionsCochain {k : Type u} [Field k] {X : TopCat.{u}}
    (K : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ) (V : Opens X) :=
  ((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℕ)).obj K

private def neighborhoodSections_homology_evalIso (k : Type u) [Field k]
    {U X : TopCat.{u}} (i : U ⟶ X) (x : X)
    (K : CochainComplex (U.Sheaf (ModuleCat.{u} k)) ℕ) (q : ℕ)
    (W : (OpenNhds x)ᵒᵖ) :
    letI := neighborhoodSections_additive k i x
    ((((neighborhoodSections k i x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        K).homology q).obj W ≅
      (sheafSectionsCochain K ((Opens.map i).obj W.unop.1)).homology q := by
  letI := neighborhoodSections_additive k i x
  let E := (evaluation (OpenNhds x)ᵒᵖ (ModuleCat.{u} k)).obj W
  let S := (((neighborhoodSections k i x).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).sc q
  exact (S.mapHomologyIso E).symm

private theorem boundary_resolution_stalk_isZero_of_evaluation (k : Type u) [Field k]
    (X : TopCat.{u}) [T2Space X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (x : X) (hx : x ∈ manifoldBoundary X (m + 1))
    (K : CochainComplex
      ((TopCat.of ((manifoldBoundary X (m + 1))ᶜ : Set X)).Sheaf (ModuleCat.{u} k)) ℕ)
    (q : ℕ) :
    let U := TopCat.of ((manifoldBoundary X (m + 1))ᶜ : Set X)
    let i := subspaceIncl X ((manifoldBoundary X (m + 1))ᶜ : Set X)
    letI := sectionsOnNeighborhoods_additive k i x
    (∀ (V : Opens U), ContractibleSpace V →
      (sheafSectionsCochain K V).ExactAt q) →
    IsZero ((((sectionsOnNeighborhoods k i x).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).homology q) := by
  dsimp only
  intro h
  apply boundary_resolution_stalk_isZero_of_contractible k X m x hx K q
  intro W hW
  exact ((h _ hW).isZero_homology).of_iso (neighborhoodSections_homology_evalIso k _ x K q W)

private abbrev moduleSheafForget (k : Type u) [Field k] (X : TopCat.{u}) :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

private instance moduleSheafForget_additive (k : Type u) [Field k] (X : TopCat.{u}) :
    (moduleSheafForget k X).Additive where
  map_add := rfl

private instance (k : Type u) [Field k] (X : TopCat.{u}) (V : Opens X) :
    PreservesFiniteLimits (sheafEvaluation k X V) := by
  change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ _)
  infer_instance

private theorem moduleSheafForget_preservesFiniteLimits (k : Type u) [Field k] (X : TopCat.{u}) :
    PreservesFiniteLimits (moduleSheafForget k X) := by
  let G := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  haveI : PreservesFiniteLimits (moduleSheafForget k X ⋙ G) := by
    change PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (moduleSheafForget k X) G

private theorem moduleSheafForget_shortExact {k : Type u} [Field k] {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))} (h : S.ShortExact) :
    (S.map (moduleSheafForget k X)).ShortExact := by
  let F := moduleSheafForget k X
  letI : F.Additive := moduleSheafForget_additive k X
  letI : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  letI : PreservesFiniteLimits F := moduleSheafForget_preservesFiniteLimits k X
  haveI : Mono S.f := h.mono_f
  let T := S.map F
  haveI hmono : Mono T.f := by
    change Mono (F.map S.f)
    exact F.map_mono S.f
  have hkernel : IsLimit (KernelFork.ofι T.f T.zero) :=
    by
      change IsLimit (KernelFork.ofι (F.map S.f) _)
      exact isLimitForkMapOfIsLimit' F S.zero h.exact.fIsKernel
  have hepi : Epi T.g := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi T.g).1
    have := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 h.epi_g
    apply (TopCat.Presheaf.isLocallySurjective_iff T.g.hom).2
    intro U t x hx
    change ToType (S.X₃.obj.obj (op U)) at t
    obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1 this U t x hx
    exact ⟨V, hVU, ⟨s, hs⟩, hxV⟩
  exact { exact := ShortComplex.exact_of_f_is_kernel T hkernel, mono_f := hmono, epi_g := hepi }

private theorem moduleSheafForget_isFlasque_iff {k : Type u} [Field k] {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) :
    TopCat.Sheaf.IsFlasque ((moduleSheafForget k X).obj F) ↔ TopCat.Sheaf.IsFlasque F := by
  constructor
  · intro h
    constructor
    intro U V f
    exact (ModuleCat.epi_iff_surjective _).2 ((AddCommGrpCat.epi_iff_surjective _).1 (h.epi f))
  · intro h
    constructor
    intro U V f
    exact (AddCommGrpCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective _).1 (h.epi f))

private theorem moduleSheaf_sections_epi_of_shortExact {k : Type u} [Field k] {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))} (h : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (V : Opens X) :
    Epi ((sheafEvaluation k X V).map S.g) := by
  let F := moduleSheafForget k X
  letI : TopCat.Sheaf.IsFlasque (S.map (moduleSheafForget k X)).X₁ := (moduleSheafForget_isFlasque_iff S.X₁).2 inferInstance
  exact (ModuleCat.epi_iff_surjective _).2 ((AddCommGrpCat.epi_iff_surjective _).1
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := V) (moduleSheafForget_shortExact h)))

private theorem moduleSheaf_isFlasque₃_of_shortExact {k : Type u} [Field k] {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))} (h : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] [TopCat.Sheaf.IsFlasque S.X₂] :
    TopCat.Sheaf.IsFlasque S.X₃ := by
  let F := moduleSheafForget k X
  letI : TopCat.Sheaf.IsFlasque (S.map (moduleSheafForget k X)).X₁ := (moduleSheafForget_isFlasque_iff S.X₁).2 inferInstance
  letI : TopCat.Sheaf.IsFlasque (S.map (moduleSheafForget k X)).X₂ := (moduleSheafForget_isFlasque_iff S.X₂).2 inferInstance
  exact (moduleSheafForget_isFlasque_iff S.X₃).1
    (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (moduleSheafForget_shortExact h))

private def freeOpenInclusion (k : Type u) [Field k] {X : TopCat.{u}}
    {U V : Opens X} (i : U ⟶ V) :
    Presheaf.freeYoneda U (ModuleCat.of k k) ⟶
      Presheaf.freeYoneda V (ModuleCat.of k k) :=
  Presheaf.freeYonedaHomEquiv.symm (Sigma.ι (fun (_ : U ⟶ V) => ModuleCat.of k k) i)

private theorem freeOpenInclusion_app (k : Type u) [Field k] {X : TopCat.{u}}
    {U V : Opens X} (i : U ⟶ V) (W : (Opens X)ᵒᵖ) (b : W.unop ⟶ U) :
    Sigma.ι (fun (_ : W.unop ⟶ U) => ModuleCat.of k k) b ≫ (freeOpenInclusion k i).app W =
      Sigma.ι (fun (_ : W.unop ⟶ V) => ModuleCat.of k k) (b ≫ i) := by
  let R := ModuleCat.of k k
  change Sigma.ι (fun (_ : W.unop ⟶ U) => R) b ≫
    Sigma.desc (fun (c : W.unop ⟶ U) => Sigma.ι (fun (_ : U ⟶ V) => R) i ≫
      Sigma.map' (f := fun (_ : U ⟶ V) => R) (g := fun (_ : W.unop ⟶ V) => R)
        (fun g => c ≫ g) (fun _ => 𝟙 R)) = _
  rw [Sigma.ι_desc, Sigma.ι_comp_map', Category.id_comp]

private theorem freeOpenInclusion_mono (k : Type u) [Field k] {X : TopCat.{u}}
    {U V : Opens X} (i : U ⟶ V) : Mono (freeOpenInclusion k i) := by
  classical
  let R := ModuleCat.of k k
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro W
  by_cases h : Nonempty (W.unop ⟶ U)
  · let a := h.some
    let r : (Presheaf.freeYoneda V R).obj W ⟶ (Presheaf.freeYoneda U R).obj W :=
      Sigma.desc (fun _ => Sigma.ι (fun (_ : W.unop ⟶ U) => R) a)
    have hsplit : (freeOpenInclusion k i).app W ≫ r = 𝟙 _ := by
      apply Sigma.hom_ext
      intro b
      let T := ∐ (fun (_ : W.unop ⟶ U) => R)
      let Q := ∐ (fun (_ : W.unop ⟶ V) => R)
      let t : T ⟶ Q := (freeOpenInclusion k i).app W
      let r' : Q ⟶ T := r
      change Sigma.ι (fun (_ : W.unop ⟶ U) => R) b ≫ t ≫ r' =
        Sigma.ι (fun (_ : W.unop ⟶ U) => R) b ≫ 𝟙 T
      have ht : Sigma.ι (fun (_ : W.unop ⟶ U) => R) b ≫ t =
          Sigma.ι (fun (_ : W.unop ⟶ V) => R) (b ≫ i) := freeOpenInclusion_app k i W b
      rw [← Category.assoc, ht, Category.comp_id]
      change Sigma.ι (fun (_ : W.unop ⟶ V) => R) (b ≫ i) ≫
        Sigma.desc (fun (_ : W.unop ⟶ V) => Sigma.ι (fun (_ : W.unop ⟶ U) => R) a) = _
      rw [Sigma.ι_desc, Subsingleton.elim a b]
    exact mono_of_mono_fac hsplit
  · letI : IsEmpty (W.unop ⟶ U) := not_nonempty_iff.mp h
    let r : (Presheaf.freeYoneda V R).obj W ⟶ (Presheaf.freeYoneda U R).obj W := 0
    have hsplit : (freeOpenInclusion k i).app W ≫ r = 𝟙 _ := by
      apply Sigma.hom_ext
      intro b
      exact isEmptyElim b
    exact mono_of_mono_fac hsplit

private theorem injective_isFlasque (k : Type u) [Field k] {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) [hF : Injective F] : TopCat.Sheaf.IsFlasque F := by
  constructor
  intro V U a
  let C := ModuleCat.{u} k
  let R := ModuleCat.of k k
  let J := Opens.grothendieckTopology X
  let L := presheafToSheaf J C
  let H := sheafificationAdjunction J C
  let f := freeOpenInclusion k a.unop
  haveI : Mono f := freeOpenInclusion_mono k a.unop
  haveI : Mono (L.map f) := L.map_mono f
  apply (ModuleCat.epi_iff_surjective _).2
  intro s
  let t : R ⟶ F.1.obj U := ModuleCat.ofHom (LinearMap.id.smulRight s)
  let g : Presheaf.freeYoneda U.unop R ⟶ F.1 :=
    Presheaf.freeYonedaHomEquiv.symm t
  let G : L.obj (Presheaf.freeYoneda U.unop R) ⟶ F := (H.homEquiv _ F).symm g
  let G' : L.obj (Presheaf.freeYoneda V.unop R) ⟶ F := Injective.factorThru G (L.map f)
  let g' : Presheaf.freeYoneda V.unop R ⟶ F.1 := H.homEquiv _ F G'
  have hg : f ≫ g' = g := by
    have w := H.homEquiv_naturality_left f G'
    have hcomp : L.map f ≫ G' = G := Injective.comp_factorThru G (L.map f)
    calc
      f ≫ g' = H.homEquiv _ F (L.map f ≫ G') := w.symm
      _ = H.homEquiv _ F G := congrArg (H.homEquiv _ F) hcomp
      _ = g := (H.homEquiv _ F).apply_symm_apply g
  let t' : R ⟶ F.1.obj V := Presheaf.freeYonedaHomEquiv g'
  refine ⟨t' 1, ?_⟩
  have hh : t' ≫ F.1.map a = t := by
    have w := (g'.naturality a)
    have w' := congrArg (fun b => Sigma.ι (fun (_ : V.unop ⟶ V.unop) => R) (𝟙 _) ≫ b) w
    let bU : (∐ (fun (_ : U.unop ⟶ V.unop) => R)) ⟶ F.1.obj U := g'.app U
    let bV : (∐ (fun (_ : V.unop ⟶ V.unop) => R)) ⟶ F.1.obj V := g'.app V
    change (Sigma.ι (fun (_ : V.unop ⟶ V.unop) => R) (𝟙 V.unop) ≫
      Sigma.map' (f := fun (_ : V.unop ⟶ V.unop) => R) (g := fun (_ : U.unop ⟶ V.unop) => R)
        (fun b => a.unop ≫ b) (fun _ => 𝟙 R) ≫ bU) =
      Sigma.ι (fun (_ : V.unop ⟶ V.unop) => R) (𝟙 V.unop) ≫ bV ≫ F.1.map a at w'
    rw [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, ← Category.assoc] at w'
    have w'' := congrArg
      (fun b : Presheaf.freeYoneda U.unop R ⟶ F.1 =>
        Sigma.ι (fun (_ : U.unop ⟶ U.unop) => R) (𝟙 _) ≫ b.app U) hg
    let c : (∐ (fun (_ : U.unop ⟶ U.unop) => R)) ⟶ (∐ (fun (_ : U.unop ⟶ V.unop) => R)) := f.app U
    change Sigma.ι (fun (_ : U.unop ⟶ U.unop) => R) (𝟙 U.unop) ≫ c ≫ bU =
      Presheaf.freeYonedaHomEquiv g at w''
    have hc : Sigma.ι (fun (_ : U.unop ⟶ U.unop) => R) (𝟙 U.unop) ≫ c =
        Sigma.ι (fun (_ : U.unop ⟶ V.unop) => R) a.unop :=
      (freeOpenInclusion_app k a.unop U (𝟙 U.unop)).trans (by rw [Category.id_comp])
    rw [← Category.assoc, hc] at w''
    change _ = Presheaf.freeYonedaHomEquiv (Presheaf.freeYonedaHomEquiv.symm t) at w''
    rw [Equiv.apply_symm_apply] at w''
    exact w'.symm.trans w''
  exact (ConcreteCategory.congr_hom hh 1).trans (one_smul k s)

open Metric in
private theorem ray_outside_ball {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {p q : E} (hp : ‖p‖ < r) (hq : r ≤ ‖q‖)
    {a : ℝ} (ha : 1 ≤ a) : r ≤ ‖a • (q - p) + p‖ := by
  by_contra! h
  have ha' : 0 < a := by linarith
  have ha₁ : 0 ≤ 1 - a⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)
  have he : (1 - a⁻¹) • p + a⁻¹ • (a • (q - p) + p) = q := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul, sub_smul, one_smul]
    abel
  have ht := (convex_ball (0 : E) r) (show p ∈ ball 0 r by simpa [mem_ball, dist_zero_right])
    (show a • (q - p) + p ∈ ball 0 r by simpa [mem_ball, dist_zero_right])
    ha₁ (inv_nonneg.mpr ha'.le) (sub_add_cancel _ _)
  rw [he, mem_ball, dist_zero_right] at ht
  exact not_lt_of_ge hq ht

open Metric in
private theorem exteriorBall_to_puncture_quasiIso (k : Type u) [Field k]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {r : ℝ} (hp : ‖p‖ < r) :
    let T : Set E := {q | r ≤ ‖q‖}
    let P : Set E := {p}ᶜ
    let hTP : T ⊆ P := fun q hq he => (not_lt_of_ge hq) ((mem_singleton_iff.mp he).symm ▸ hp)
    QuasiIso ((fieldChains k).map (subspaceMap (TopCat.of E) hTP)) := by
  dsimp only
  let T : Set E := {q | r ≤ ‖q‖}
  let P : Set E := {p}ᶜ
  let hTP : T ⊆ P := fun q hq he => (not_lt_of_ge hq) ((mem_singleton_iff.mp he).symm ▸ hp)
  let f := subspaceMap (TopCat.of E) hTP
  have hr : 0 < r := (norm_nonneg p).trans_lt hp
  let a (q : E) := (r + ‖p‖) / ‖q - p‖
  have ha (q : E) : 0 ≤ a q := div_nonneg (by positivity) (norm_nonneg _)
  have hcont : Continuous (fun q : P => a q.val) := by
    apply continuous_const.div ((continuous_subtype_val.sub continuous_const).norm)
    intro q hz
    have he := sub_eq_zero.mp (norm_eq_zero.mp hz)
    exact q.property (mem_singleton_iff.mpr he)
  let w (s : unitInterval) (q : E) := (1 + (1 - (s : ℝ)) * a q) • (q - p) + p
  have hw (s : unitInterval) (q : E) : 1 ≤ 1 + (1 - (s : ℝ)) * a q :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.property.2) (ha q))
  have hwP (s : unitInterval) (q : P) : w s q ∈ P := by
    intro h
    have hq : q.val ≠ p := fun hq => q.property (mem_singleton_iff.mpr hq)
    have h₁ : (1 + (1 - (s : ℝ)) * a q.val) ≠ 0 := by linarith [hw s q.val]
    have h₂ : q.val - p ≠ 0 := sub_ne_zero.mpr hq
    apply smul_ne_zero h₁ h₂
    exact add_right_cancel (show w s q = 0 + p by simpa only [zero_add] using mem_singleton_iff.mp h)
  have hwT (s : unitInterval) (q : T) : w s q ∈ T :=
    ray_outside_ball hp q.property (hw s q.val)
  have hw₀ (q : P) : w 0 q ∈ T := by
    change r ≤ ‖(1 + (1 - (0 : ℝ)) * a q.val) • (q.val - p) + p‖
    have hd : 0 < ‖q.val - p‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr fun h => q.property (mem_singleton_iff.mpr h))
    have h := norm_sub_le ((1 + a q.val) • (q.val - p) + p) p
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by linarith [ha q.val])] at h
    have he : (1 + a q.val) * ‖q.val - p‖ = ‖q.val - p‖ + (r + ‖p‖) := by
      rw [add_mul, one_mul]
      congr 1
      exact div_mul_cancel₀ _ hd.ne'
    rw [he] at h
    simp only [sub_zero, one_mul]
    linarith
  have hcontw : Continuous (fun s : unitInterval × P => w s.1 s.2.val) := by
    have ht : Continuous (fun s : unitInterval × P => (s.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun s : unitInterval × P => s.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.add ((continuous_const.sub ht).mul (hcont.comp continuous_snd))).smul
      (hq.sub continuous_const)).add continuous_const
  have hw₁ (q : E) : w 1 q = q := by
    change (1 + (1 - (1 : ℝ)) * a q) • (q - p) + p = q
    simp
  let g : TopCat.of P ⟶ TopCat.of T :=
    TopCat.ofHom ⟨fun q => ⟨w 0 q, hw₀ q⟩,
      (hcontw.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  apply chain_quasiIso_of_homotopyInverse k f g
  · exact
      { toContinuousMap := ⟨fun z => ⟨w z.1 z.2, hwT z.1 z.2⟩,
          (hcontw.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))).subtype_mk _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun q => Subtype.ext (hw₁ q.val) }
  · exact
      { toContinuousMap := ⟨fun z => ⟨w z.1 z.2, hwP z.1 z.2⟩, hcontw.subtype_mk _⟩
        map_zero_left := fun _ => rfl
        map_one_left := fun q => Subtype.ext (hw₁ q.val) }


section

open scoped ZeroObject
open CategoryTheory.Pretriangulated

private abbrev cyclesShortComplex {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1)) (by
    rw [← cancel_mono (K.iCycles (n + 1)), Category.assoc, toCycles_i, iCycles_d, zero_comp])

private def cyclesShortComplex_kernel {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℤ) :
    IsLimit (KernelFork.ofι (cyclesShortComplex K n).f (cyclesShortComplex K n).zero) := by
  refine KernelFork.IsLimit.ofι' (K.iCycles n) (cyclesShortComplex K n).zero
    (fun {A} f hf => ?_)
  change f ≫ K.toCycles n (n + 1) = 0 at hf
  have hfd : f ≫ K.d n (n + 1) = 0 := by
    rw [← toCycles_i, ← Category.assoc, show f ≫ K.toCycles n (n + 1) = 0 from hf, zero_comp]
  exact ⟨K.liftCycles f (n + 1) (by simp) hfd, K.liftCycles_i _ _ _ _⟩

private theorem cyclesShortComplex_shortExact {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℤ) (h : K.ExactAt (n + 1)) :
    (cyclesShortComplex K n).ShortExact := by
  haveI : Mono (cyclesShortComplex K n).f := inferInstanceAs (Mono (K.iCycles n))
  haveI : Epi (cyclesShortComplex K n).g := by
    have hp : (ComplexShape.up ℤ).prev (n + 1) = n := by simp
    let T := K.sc (n + 1)
    have hT : T.Exact := h
    haveI := hT.epi_toCycles
    have he : K.toCycles ((ComplexShape.up ℤ).prev (n + 1)) (n + 1) = T.toCycles := by
      apply (cancel_mono (K.iCycles (n + 1))).1
      rw [K.toCycles_i]
      exact T.toCycles_i.symm
    have hpE : Epi (K.toCycles ((ComplexShape.up ℤ).prev (n + 1)) (n + 1)) := by
      rw [he]
      exact hT.epi_toCycles
    change Epi (K.toCycles n (n + 1))
    exact (congrArg (fun p => Epi (K.toCycles p (n + 1))) hp) ▸ hpE
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (cyclesShortComplex_kernel K n) }

private theorem sheafEvaluation_exactAt_of_flasque_cycles {k : Type u} [Field k] {X : TopCat.{u}}
    (K : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℤ) (n : ℤ) (h : K.ExactAt (n + 1))
    [TopCat.Sheaf.IsFlasque (K.cycles n)] (V : Opens X) :
    (((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt (n + 1) := by
  let E := sheafEvaluation k X V
  let T := cyclesShortComplex K n
  let W := cyclesShortComplex K (n + 1)
  haveI : T.X₁.IsFlasque := ‹(K.cycles n).IsFlasque›
  let I := (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  haveI : Epi (E.map T.g) := moduleSheaf_sections_epi_of_shortExact (cyclesShortComplex_shortExact K n h) V
  have hw : IsLimit (KernelFork.ofι (E.map W.f) (by rw [← E.map_comp, W.zero, E.map_zero])) :=
    isLimitForkMapOfIsLimit' E W.zero (cyclesShortComplex_kernel K (n + 1))
  rw [I.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  let r : E.obj W.X₂ ⟶ E.obj (K.X (n + 1 + 1)) := E.map (K.d (n + 1) (n + 1 + 1))
  let t : E.obj T.X₂ ⟶ E.obj W.X₂ := E.map (K.d n (n + 1))
  let R := ShortComplex.mk t r (by
    change E.map (K.d n (n + 1)) ≫ E.map (K.d (n + 1) (n + 1 + 1)) = 0
    rw [← E.map_comp, d_comp_d, E.map_zero])
  change R.Exact
  have hfac : E.map W.g ≫ E.map (K.iCycles (n + 1 + 1)) = r := by
    rw [← E.map_comp, show W.g ≫ K.iCycles (n + 1 + 1) = K.d (n + 1) (n + 1 + 1) from K.toCycles_i _ _]

  have w : E.map W.f ≫ r = 0 := by
    rw [← hfac, ← Category.assoc, ← E.map_comp, W.zero, E.map_zero, zero_comp]
  have hk : IsLimit (KernelFork.ofι (E.map W.f) w) := by
    refine KernelFork.IsLimit.ofι' _ _ (fun {A} g hg => ?_)
    have hg' : g ≫ E.map W.g = 0 := by
      apply (cancel_mono (E.map (K.iCycles (n + 1 + 1)))).1
      rw [Category.assoc, hfac, zero_comp]
      exact hg
    exact ⟨hw.lift (KernelFork.ofι g hg'), hw.fac (KernelFork.ofι g hg') WalkingParallelPair.zero⟩
  have ht : E.map T.g ≫ E.map W.f = R.f := by
    rw [← E.map_comp]
    exact congrArg E.map (K.toCycles_i n (n + 1))
  have hl : hk.lift (KernelFork.ofι R.f R.zero) = E.map T.g := by
    apply (cancel_mono (E.map W.f)).1
    exact (hk.fac (KernelFork.ofι R.f R.zero) WalkingParallelPair.zero).trans ht.symm
  let L : R.LeftHomologyData :=
    { K := E.obj W.X₁
      H := (0 : ModuleCat.{u} k)
      i := E.map W.f
      π := 0
      wi := w
      hi := hk
      wπ := comp_zero
      hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _ ((congrArg Epi hl).mpr (inferInstanceAs (Epi (E.map T.g))))
        (isZero_zero _) }
  exact L.exact_iff.2 (Limits.isZero_zero (ModuleCat.{u} k))

private theorem exists_quasiIso_to_injectiveResolution {C : Type*} [Category* C] [Abelian C]
    {F : C} {A : CochainComplex C ℕ} (a : (CochainComplex.single₀ C).obj F ⟶ A)
    [QuasiIso a] (I : InjectiveResolution F) :
    ∃ f : A ⟶ I.cocomplex, a ≫ f = I.ι ∧ QuasiIso f := by
  have haa : ShortComplex.QuasiIso ((shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map a) :=
    (quasiIsoAt_iff' a 0 0 1 (by simp) (by simp)).1 inferInstance
  have ha₀ := (ShortComplex.quasiIso_iff_of_zeros
    ((shortComplexFunctor' C (ComplexShape.up ℕ) 0 0 1).map a)
    (by exact ((CochainComplex.single₀ C).obj F).shape 0 0 (by simp))
    (by change ((CochainComplex.single₀ C).obj F).d 0 1 = 0; simp <;> rfl)
    (by exact A.shape 0 0 (by simp))).1 haa
  have haex : (ShortComplex.mk (a.f 0) (A.d 0 1) (by
      have w := a.comm 0 1
      change a.f 0 ≫ A.d 0 1 = 0 ≫ a.f 1 at w
      exact w.trans zero_comp)).Exact :=
    ha₀.1
  haveI : Mono (a.f 0) := ha₀.2
  let f₀ : A.X 0 ⟶ I.cocomplex.X 0 := Injective.factorThru (I.ι.f 0) (a.f 0)
  have hf₀ : a.f 0 ≫ f₀ = I.ι.f 0 := Injective.comp_factorThru _ _
  have hw : a.f 0 ≫ (f₀ ≫ I.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, hf₀, I.ι_f_zero_comp_complex_d]
  let f₁ : A.X 1 ⟶ I.cocomplex.X 1 := haex.descToInjective _ hw
  have hf₁ : A.d 0 1 ≫ f₁ = f₀ ≫ I.cocomplex.d 0 1 := haex.comp_descToInjective _ _
  let f : A ⟶ I.cocomplex := CochainComplex.mkHom _ _ f₀ f₁ hf₁.symm fun n ⟨g, g', w⟩ => by
    have hAn : A.ExactAt (n + 1) := by
      exact (exactAt_iff_of_quasiIsoAt a _).1 (ExactAt.of_isZero
        (isZero_single_obj_X (ComplexShape.up ℕ) 0 F (n + 1) (by omega)))
    have hx : (A.sc' n (n + 1) (n + 2)).Exact :=
      (A.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).1 hAn
    have hh : (A.sc' n (n + 1) (n + 2)).f ≫ (g' ≫ I.cocomplex.d (n + 1) (n + 2)) = 0 := by
      change A.d n (n + 1) ≫ (g' ≫ I.cocomplex.d (n + 1) (n + 2)) = 0
      rw [← Category.assoc, ← w, Category.assoc, d_comp_d, comp_zero]
    exact ⟨hx.descToInjective _ hh, (hx.comp_descToInjective _ hh).symm⟩
  have h : a ≫ f = I.ι := by
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero => exact hf₀
    | succ q =>
      apply IsZero.eq_of_src
      exact isZero_single_obj_X (ComplexShape.up ℕ) 0 F (q + 1) (by omega)
  refine ⟨f, h, ?_⟩
  haveI : QuasiIso (a ≫ f) := h.symm ▸ inferInstanceAs (QuasiIso I.ι)
  exact quasiIso_of_comp_left a f


private theorem mappingCone_acyclic_iff {C : Type*} [Category* C] [Abelian C]
    {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (CochainComplex.mappingCone f).Acyclic ↔ QuasiIso f := by
  letI := HasDerivedCategory.standard C
  let K := CochainComplex.mappingCone f
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
  have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  change HomologicalComplex.Acyclic K ↔ QuasiIso f
  refine Iff.trans ?_ (Iff.trans (T.isZero₃_iff_isIso₁ hT) (DerivedCategory.isIso_Q_map_iff_quasiIso C f))
  change K.Acyclic ↔ IsZero (Q.obj K)
  constructor
  · intro h
    have hf : QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ K) := by
      rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hs := (homologyFunctor C (.up ℤ) i).map_isZero (isZero_zero (CochainComplex C ℤ))
      have ht := (h i).isZero_homology
      rw [hs.eq_of_src (homologyMap (0 : (0 : CochainComplex C ℤ) ⟶ K) i) (hs.iso ht).hom]
      exact (hs.iso ht).isIso_hom
    letI : IsIso (Q.map (0 : (0 : CochainComplex C ℤ) ⟶ K)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 hf
    exact (Q.map_isZero (isZero_zero _)).of_iso (asIso (Q.map (0 : (0 : CochainComplex C ℤ) ⟶ K))).symm
  · intro h i
    rw [exactAt_iff_isZero_homology]
    exact ((DerivedCategory.homologyFunctor C i).map_isZero h).of_iso
      ((DerivedCategory.homologyFunctorFactors C i).app K).symm

private theorem isFlasque_of_iso {k : Type u} [Field k] {X : TopCat.{u}}
    {A B : X.Sheaf (ModuleCat.{u} k)} (e : A ≅ B) (h : A.IsFlasque) : B.IsFlasque := by
  constructor
  intro V W f
  apply (ModuleCat.epi_iff_surjective _).2
  intro b
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).1 (h.epi f) (e.inv.hom.app W b)
  refine ⟨e.hom.hom.app V a, ?_⟩
  have w := ConcreteCategory.congr_hom (e.hom.hom.naturality f) a
  change e.hom.hom.app W (A.obj.map f a) = B.obj.map f (e.hom.hom.app V a) at w
  refine w.symm.trans ?_
  rw [ha]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app W) e.inv_hom_id) b

private theorem isFlasque_of_isZero {k : Type u} [Field k] {X : TopCat.{u}}
    {A : X.Sheaf (ModuleCat.{u} k)} (h : IsZero A) : A.IsFlasque := by
  constructor
  intro V W f
  exact (Functor.map_isZero (sheafEvaluation k X W.unop) h).epi _

private theorem isFlasque_biprod {k : Type u} [Field k] {X : TopCat.{u}}
    (A B : X.Sheaf (ModuleCat.{u} k)) (hA : A.IsFlasque) (hB : B.IsFlasque) :
    (A ⊞ B).IsFlasque := by
  constructor
  intro U V f
  let EV := sheafEvaluation k X V.unop
  let EU := sheafEvaluation k X U.unop
  let α : EU ⟶ EV :=
    { app F := F.obj.map f
      naturality _ _ g := (g.hom.naturality f).symm }
  haveI : Epi (α.app A) := hA.epi f
  haveI : Epi (α.app B) := hB.epi f
  haveI : EU.Additive := ⟨fun {A B} a b => rfl⟩
  haveI : EV.Additive := ⟨fun {A B} a b => rfl⟩
  haveI : PreservesBinaryBiproducts EU := preservesBinaryBiproducts_of_preservesBinaryProducts EU
  haveI : PreservesBinaryBiproducts EV := preservesBinaryBiproducts_of_preservesBinaryProducts EV
  let eU := (EU.mapBiprod A B).hom
  let eV := (EV.mapBiprod A B).hom
  haveI : IsIso eU := (EU.mapBiprod A B).isIso_hom
  haveI : IsIso eV := (EV.mapBiprod A B).isIso_hom
  have w : α.app (A ⊞ B) ≫ eV = eU ≫ biprod.map (α.app A) (α.app B) := by
    apply biprod.hom_ext
    · simp only [Category.assoc, eU, eV, Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_fst_assoc, biprod.map_fst]
      exact (α.naturality biprod.fst).symm
    · simp only [Category.assoc, eU, eV, Functor.mapBiprod_hom, biprod.lift_snd, biprod.lift_snd_assoc, biprod.map_snd]
      exact (α.naturality biprod.snd).symm
  haveI : Epi (α.app (A ⊞ B) ≫ eV) := by
    rw [w]
    infer_instance
  exact (epi_comp_iff_of_isIso (α.app (A ⊞ B)) eV).1 inferInstance

private theorem acyclic_flasque_sections_exact {k : Type u} [Field k] {X : TopCat.{u}}
    (K : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℤ) (hK : K.Acyclic)
    (hKf : ∀ q, (K.X q).IsFlasque) (b : ℤ) (hb : ∀ q < b, IsZero (K.X q))
    (V : Opens X) :
    (((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have hc (n : ℕ) : (K.cycles (b - 1 + (n : ℤ))).IsFlasque := by
    induction n with
    | zero =>
      apply isFlasque_of_isZero
      apply IsZero.of_mono (K.iCycles _)
      exact hb _ (by omega)
    | succ n ih =>
      have he : b - 1 + ((n + 1 : ℕ) : ℤ) = b - 1 + (n : ℤ) + 1 := by omega
      rw [he]
      let a := b - 1 + (n : ℤ)
      let S := cyclesShortComplex K a
      haveI : S.X₁.IsFlasque := ih
      haveI : S.X₂.IsFlasque := hKf a
      exact moduleSheaf_isFlasque₃_of_shortExact (cyclesShortComplex_shortExact K a (hK (a + 1)))
  intro q
  let E := sheafEvaluation k X V
  let I := (E.mapHomologicalComplex (.up ℤ)).obj K
  change I.ExactAt q
  by_cases hq : q < b
  · exact ExactAt.of_isZero (E.map_isZero (hb q hq))
  · have hqp : b - 1 + ((q - b).toNat : ℤ) = q - 1 := by omega
    haveI : (K.cycles (q - 1)).IsFlasque := hqp ▸ hc (q - b).toNat
    have he : q - 1 + 1 = q := by omega
    have hq' : K.ExactAt (q - 1 + 1) := hK _
    exact he ▸ sheafEvaluation_exactAt_of_flasque_cycles K (q - 1) hq' V

private theorem flasque_quasiIso_sections {k : Type u} [Field k] {X : TopCat.{u}}
    {A B : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℤ} (f : A ⟶ B)
    (hf : QuasiIso f)
    (hA : ∀ n, (A.X n).IsFlasque) (hB : ∀ n, (B.X n).IsFlasque)
    (b : ℤ) (hAz : ∀ n < b, IsZero (A.X n)) (hBz : ∀ n < b, IsZero (B.X n))
    (V : Opens X) :
    QuasiIso (((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let K := CochainComplex.mappingCone f
  have hK : K.Acyclic := (mappingCone_acyclic_iff f).2 hf
  have hKf (n : ℤ) : (K.X n).IsFlasque :=
    isFlasque_of_iso (homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm
      (isFlasque_biprod _ _ (hA _) (hB _))
  have hKz (n : ℤ) (hn : n < b - 1) : IsZero (K.X n) :=
    (CochainComplex.mappingCone.isZero_X_iff f n).2 ⟨hAz _ (by omega), hBz _ (by omega)⟩
  let E := sheafEvaluation k X V
  let F := E.mapHomologicalComplex (ComplexShape.up ℤ)
  have h := acyclic_flasque_sections_exact K hK hKf (b - 1) hKz V
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso f E
  apply (mappingCone_acyclic_iff (F.map f)).1
  intro n
  exact (h n).of_iso e


private abbrev natUp := ComplexShape.embeddingUpNat

private def extendMapComplexXIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.Additive] (K : CochainComplex C ℕ) (q : ℤ) :
    E.obj ((K.extend natUp).X q) ≅
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend natUp).X q := by
  let L := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  by_cases h : ∃ i : ℕ, natUp.f i = q
  · exact E.mapIso (K.extendXIso natUp h.choose_spec) ≪≫ (L.extendXIso natUp h.choose_spec).symm
  · exact (E.map_isZero (K.isZero_extend_X natUp q (fun i hi => h ⟨i, hi⟩))).iso
      (L.isZero_extend_X natUp q (fun i hi => h ⟨i, hi⟩))

private lemma extendMapComplexXIso_eq {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.Additive] (K : CochainComplex C ℕ) {i : ℕ} {q : ℤ} (h : natUp.f i = q) :
    extendMapComplexXIso E K q = E.mapIso (K.extendXIso natUp h) ≪≫
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso natUp h).symm := by
  let hh : ∃ j, natUp.f j = q := ⟨i, h⟩
  unfold extendMapComplexXIso
  dsimp only
  split
  next hh =>
    let B := {j : ℕ // natUp.f j = q}
    let one : B := ⟨hh.choose, hh.choose_spec⟩
    let two : B := ⟨i, h⟩
    have w : one = two := Subtype.ext (natUp.injective_f (hh.choose_spec.trans h.symm))
    exact congrArg (fun z : B => E.mapIso (K.extendXIso natUp z.property) ≪≫
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso natUp z.property).symm) w
  next h' => exact False.elim (h' hh)

private def extendMapComplexIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.Additive] (K : CochainComplex C ℕ) :
    (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend natUp) ≅
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend natUp := by
  let L := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  refine HomologicalComplex.Hom.isoOfComponents (extendMapComplexXIso E K) (fun p q _ => ?_)
  by_cases hp : ∃ i : ℕ, natUp.f i = p
  · by_cases hq : ∃ j : ℕ, natUp.f j = q
    · obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      change (extendMapComplexXIso E K p).hom ≫ (L.extend natUp).d p q =
        E.map ((K.extend natUp).d p q) ≫ (extendMapComplexXIso E K q).hom
      rw [extendMapComplexXIso_eq E K hi, extendMapComplexXIso_eq E K hj,
        K.extend_d_eq natUp hi hj, L.extend_d_eq natUp hi hj]
      let a := K.extendXIso natUp hi
      let b := K.extendXIso natUp hj
      let c : (L.extend natUp).X p ≅ E.obj (K.X i) := L.extendXIso natUp hi
      let d : (L.extend natUp).X q ≅ E.obj (K.X j) := L.extendXIso natUp hj
      change (E.map a.hom ≫ c.inv) ≫ c.hom ≫ E.map (K.d i j) ≫ d.inv =
        E.map (a.hom ≫ K.d i j ≫ b.inv) ≫ E.map b.hom ≫ d.inv
      simp only [E.map_comp, Category.assoc, c.inv_hom_id_assoc]
      rw [← E.map_comp_assoc b.inv b.hom, b.inv_hom_id, E.map_id, Category.id_comp]
    · exact (L.isZero_extend_X natUp q (fun j hj => hq ⟨j, hj⟩)).eq_of_tgt _ _
  · exact (E.map_isZero (K.isZero_extend_X natUp p (fun i hi => hp ⟨i, hi⟩))).eq_of_src _ _

private theorem extendMapComplexIso_naturality {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.Additive] {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    (E.mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap f natUp) ≫
      (extendMapComplexIso E L).hom =
      (extendMapComplexIso E K).hom ≫
        extendMap ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f) natUp := by
  ext q
  by_cases hq : ∃ i : ℕ, natUp.f i = q
  · obtain ⟨i, hi⟩ := hq
    let F := E.mapHomologicalComplex (ComplexShape.up ℕ)
    change E.map ((extendMap f natUp).f q) ≫ (extendMapComplexXIso E L q).hom =
      (extendMapComplexXIso E K q).hom ≫ (extendMap (F.map f) natUp).f q
    rw [extendMap_f f natUp hi, extendMap_f (F.map f) natUp hi,
      extendMapComplexXIso_eq E K hi, extendMapComplexXIso_eq E L hi]
    let a := K.extendXIso natUp hi
    let b := L.extendXIso natUp hi
    let c : ((F.obj K).extend natUp).X q ≅ E.obj (K.X i) := (F.obj K).extendXIso natUp hi
    let d : ((F.obj L).extend natUp).X q ≅ E.obj (L.X i) := (F.obj L).extendXIso natUp hi
    change E.map (a.hom ≫ f.f i ≫ b.inv) ≫ E.map b.hom ≫ d.inv =
      (E.map a.hom ≫ c.inv) ≫ c.hom ≫ E.map (f.f i) ≫ d.inv
    simp only [E.map_comp, Category.assoc, c.inv_hom_id_assoc]
    rw [← E.map_comp_assoc b.inv b.hom, b.inv_hom_id, E.map_id, Category.id_comp]
  · exact (E.map_isZero (K.isZero_extend_X natUp q (fun i hi => hq ⟨i, hi⟩))).eq_of_src _ _

private theorem extend_isFlasque {k : Type u} [Field k] {X : TopCat.{u}}
    (K : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ)
    (h : ∀ n, (K.X n).IsFlasque) (q : ℤ) : ((K.extend natUp).X q).IsFlasque := by
  by_cases hq : ∃ n : ℕ, natUp.f n = q
  · obtain ⟨n, hn⟩ := hq
    exact isFlasque_of_iso (K.extendXIso natUp hn).symm (h n)
  · exact isFlasque_of_isZero (K.isZero_extend_X natUp q (fun n hn => hq ⟨n, hn⟩))

private theorem flasque_quasiIso_sections_nat {k : Type u} [Field k] {X : TopCat.{u}}
    {A B : CochainComplex (X.Sheaf (ModuleCat.{u} k)) ℕ} (f : A ⟶ B)
    (hf : QuasiIso f)
    (hA : ∀ n, (A.X n).IsFlasque) (hB : ∀ n, (B.X n).IsFlasque)
    (V : Opens X) : QuasiIso ((sheafEvaluation k X V).mapHomologicalComplex (ComplexShape.up ℕ) |>.map f) := by
  let E := sheafEvaluation k X V
  let F := E.mapHomologicalComplex (ComplexShape.up ℕ)
  let G := E.mapHomologicalComplex (ComplexShape.up ℤ)
  have hA₀ (q : ℤ) (hq : q < 0) : IsZero ((A.extend natUp).X q) :=
    A.isZero_extend_X natUp q (fun i hi => by change (i : ℤ) = q at hi; omega)
  have hB₀ (q : ℤ) (hq : q < 0) : IsZero ((B.extend natUp).X q) :=
    B.isZero_extend_X natUp q (fun i hi => by change (i : ℤ) = q at hi; omega)
  letI : E.Additive := ⟨fun {A B} a b => rfl⟩
  haveI : QuasiIso (G.map (extendMap f natUp)) :=
    flasque_quasiIso_sections (extendMap f natUp) ((quasiIso_extendMap_iff f natUp).2 hf)
      (extend_isFlasque A hA) (extend_isFlasque B hB) 0 hA₀ hB₀ V
  have h : QuasiIso (G.map (extendMap f natUp) ≫ (extendMapComplexIso E B).hom) := inferInstance
  rw [extendMapComplexIso_naturality E f] at h
  have h' : QuasiIso (extendMap (F.map f) natUp) :=
    (quasiIso_iff_comp_left (extendMapComplexIso E A).hom (extendMap (F.map f) natUp)).1 h
  exact (quasiIso_extendMap_iff (F.map f) natUp).1 h'


private theorem stalk_isIso_of_cofinal_isIso {k : Type u} [Field k] {X : TopCat.{u}}
    {F G : X.Presheaf (ModuleCat.{u} k)} (f : F ⟶ G) (x : X)
    (h : ∀ (V : Opens X), x ∈ V → ∃ (W : Opens X), W ≤ V ∧ x ∈ W ∧ IsIso (f.app (op W))) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨V, hxV, a, rfl⟩ := F.exists_germ_eq a
    obtain ⟨W, hxW, b, rfl⟩ := F.exists_germ_eq b
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨T, hxT, v, w, he⟩ := G.germ_eq x hxV hxW _ _ hab
    obtain ⟨S, hST, hxS, hIso⟩ := h T hxT
    let s : S ⟶ T := homOfLE hST
    let v' : S ⟶ V := s ≫ v
    let w' : S ⟶ W := s ≫ w
    have h' : f.app (op S) (F.map v'.op a) = f.app (op S) (F.map w'.op b) := by
      have hv := ConcreteCategory.congr_hom (f.naturality v'.op) a
      have hw := ConcreteCategory.congr_hom (f.naturality w'.op) b
      change f.app (op S) (F.map v'.op a) = G.map v'.op (f.app (op V) a) at hv
      change f.app (op S) (F.map w'.op b) = G.map w'.op (f.app (op W) b) at hw
      have hv' : G.map v'.op (f.app (op V) a) =
          G.map s.op (G.map v.op (f.app (op V) a)) := by
        have hmap : G.map v'.op = G.map v.op ≫ G.map s.op := G.map_comp _ _
        exact ConcreteCategory.congr_hom hmap _
      have hw' : G.map w'.op (f.app (op W) b) =
          G.map s.op (G.map w.op (f.app (op W) b)) := by
        have hmap : G.map w'.op = G.map w.op ≫ G.map s.op := G.map_comp _ _
        exact ConcreteCategory.congr_hom hmap _
      exact hv.trans (hv'.trans ((congrArg (G.map s.op) he).trans (hw'.symm.trans hw.symm)))
    have he' := (ConcreteCategory.isIso_iff_bijective _).1 hIso |>.1 h'
    rw [← F.germ_res_apply v' x hxS, ← F.germ_res_apply w' x hxS, he']
  · intro a
    obtain ⟨V, hxV, a, rfl⟩ := G.exists_germ_eq a
    obtain ⟨W, hWV, hxW, hIso⟩ := h V hxV
    let w : W ⟶ V := homOfLE hWV
    obtain ⟨b, hb⟩ := (ConcreteCategory.isIso_iff_bijective _).1 hIso |>.2 (G.map w.op a)
    exact ⟨F.germ W x hxW b, by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hb, G.germ_res_apply]⟩


private abbrev halfCoord (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :=
  if i = 0 then max 0 (x i) else x i

private def halfFold (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨WithLp.toLp 2 (halfCoord n x), by simp [halfCoord]⟩

private theorem halfFold_continuous (n : ℕ) [NeZero n] : Continuous (halfFold n) := by
  refine ((PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.continuous.comp ?_).subtype_mk _
  apply continuous_pi
  intro i
  change Continuous (fun x : EuclideanSpace ℝ (Fin n) => halfCoord n x i)
  have h : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
  by_cases hi : i = 0
  · simpa only [halfCoord, if_pos hi] using continuous_const.max h
  · simpa only [halfCoord, if_neg hi] using h

private theorem halfFold_of_nonneg (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 ≤ x 0) : (halfFold n x).val = x := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [halfFold, halfCoord, max_eq_right hx]
  · simp [halfFold, halfCoord, hi]

private theorem halfFold_coord_zero (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx : x 0 ≤ 0) : (halfFold n x).val 0 = 0 := by
  simp [halfFold, halfCoord, max_eq_left hx]

private theorem halfFold_inj_of_positive (n : ℕ) [NeZero n] (x y : EuclideanSpace ℝ (Fin n))
    (hy : 0 < y 0) (h : halfFold n x = halfFold n y) : x = y := by
  have hx : 0 < x 0 := by
    by_contra! hxp
    have he := congrArg (fun z : EuclideanHalfSpace n => z.val 0) h
    rw [halfFold_coord_zero n x hxp, halfFold_of_nonneg n y hy.le] at he
    exact hy.ne' he.symm
  simpa only [halfFold_of_nonneg n x hx.le, halfFold_of_nonneg n y hy.le] using
    congrArg Subtype.val h

private theorem halfFold_dist_le (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanHalfSpace n) (hp : p.val 0 = 0) :
    dist (halfFold n x).val p.val ≤ dist x p.val := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply]
  by_cases hi : i = 0
  · subst i
    rw [hp, sub_zero, sub_zero]
    rcases le_total 0 (x 0) with h | h
    · rw [halfFold_of_nonneg n x h]
    · rw [halfFold_coord_zero n x h]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (x 0)
  · change (halfCoord n x i - p.val i) ^ 2 ≤ (x i - p.val i) ^ 2
    simp only [halfCoord, if_neg hi, le_refl]



private def halfBoundaryHomeomorph (m : ℕ) :
    {z : EuclideanHalfSpace (m + 1) // z.val 0 = 0} ≃ₜ (Fin m → ULift.{u} ℝ) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let H := EuclideanHalfSpace (m + 1)
  let T := {z : H // z.val 0 = 0}
  let f : T → Fin m → ℝ := fun z i => z.val.val i.succ
  let g (a : Fin m → ℝ) : E := WithLp.toLp 2 (Fin.cons 0 a)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) i.succ).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hg : Continuous g := by
    refine ((PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).symm.continuous.comp ?_)
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
    · simpa only [Fin.cons_succ] using (continuous_apply j : Continuous (fun a : Fin m → ℝ => a j))
  have hg0 (a : Fin m → ℝ) : g a 0 = 0 := by simp [g]
  let gz (a : Fin m → ℝ) : H := ⟨g a, (hg0 a).ge⟩
  let e : T ≃ₜ (Fin m → ℝ) :=
    { toFun := f
      invFun := fun a => ⟨gz a, hg0 a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact z.property.symm
        · rfl
      right_inv := fun _ => rfl
      continuous_toFun := hf
      continuous_invFun := (hg.subtype_mk (fun a => (hg0 a).ge)).subtype_mk (fun a => hg0 a) }
  exact e.trans (Homeomorph.piCongrRight (fun _ => (Homeomorph.ulift.{u} (X := ℝ)).symm))

private def boundaryChartHomeomorph (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) :
    let B := manifoldBoundary X (m + 1)
    let T := {z : EuclideanHalfSpace (m + 1) // z.val 0 = 0}
    ↥((Subtype.val : B → X) ⁻¹' e.source) ≃ₜ ↥((Subtype.val : T → _) ⁻¹' e.target) := by
  let B := manifoldBoundary X (m + 1)
  let T := {z : EuclideanHalfSpace (m + 1) // z.val 0 = 0}
  let V : Set B := Subtype.val ⁻¹' e.source
  let W : Set T := Subtype.val ⁻¹' e.target
  let h : e.source ≃ₜ e.target := e.toHomeomorphSourceTarget
  let V' : Set e.source := Subtype.val ⁻¹' B
  let W' : Set e.target := {z | z.val.val 0 = 0}
  let a : V ≃ₜ V' :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val (p := (· ∈ B))).comp
        (continuous_subtype_val (p := (· ∈ V)))).subtype_mk _).subtype_mk _
      continuous_invFun := (((continuous_subtype_val (p := (· ∈ e.source))).comp
        (continuous_subtype_val (p := (· ∈ V')))).subtype_mk _).subtype_mk _ }
  let b : W' ≃ₜ W :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val (p := (· ∈ e.target))).comp
        (continuous_subtype_val (p := (· ∈ W')))).subtype_mk _).subtype_mk _
      continuous_invFun := (((continuous_subtype_val (p := fun z : EuclideanHalfSpace (m + 1) =>
        z.val 0 = 0)).comp (continuous_subtype_val (p := (· ∈ W)))).subtype_mk _).subtype_mk _ }
  exact a.trans ((h.subtype (fun z => manifoldBoundary_mem_chart X m e z.val z.property)).trans b)

private def boundaryPointRelativeHomology (k : Type u) [Field k] (X : TopCat.{u}) [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X] (x : manifoldBoundary X (m + 1)) :
    (pointRelativeChains k (TopCat.of (manifoldBoundary X (m + 1))) x).homology m ≅
      ModuleCat.of k k := by
  let B := manifoldBoundary X (m + 1)
  let D := TopCat.of B
  let T := {z : EuclideanHalfSpace (m + 1) // z.val 0 = 0}
  let E := TopCat.of (Fin m → ULift.{u} ℝ)
  let e := chartAt (EuclideanHalfSpace (m + 1)) x.val
  let V : Set D := Subtype.val ⁻¹' e.source
  let W : Set T := Subtype.val ⁻¹' e.target
  let a : V ≃ₜ W := boundaryChartHomeomorph X m e
  let h := halfBoundaryHomeomorph.{u} m
  let f : V → E := h ∘ Subtype.val ∘ a
  have hV : IsOpen V := e.open_source.preimage continuous_subtype_val
  have hW : IsOpen W := e.open_target.preimage continuous_subtype_val
  have hf : Topology.IsOpenEmbedding f :=
    h.isOpenEmbedding.comp (hW.isOpenEmbedding_subtypeVal.comp a.isOpenEmbedding)
  have hx : x ∈ V := mem_chart_source _ _
  exact (pointRelativeHomology_restrict k D V hV x hx m).symm ≪≫
    pointRelativeHomology_openEmbedding k (X := TopCat.of V) (Y := E) f hf ⟨x, hx⟩ m ≪≫
    pointRelativeHomology_fin k m (f ⟨x, hx⟩)


private def constantSectionMap {k : Type u} [Field k] {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} k)) (s : F.obj (op ⊤)) (V : (Opens X)ᵒᵖ) :
    ModuleCat.of k k ⟶ F.obj V :=
  ModuleCat.ofHom (LinearMap.id.smulRight (F.map (homOfLE (le_top : V.unop ≤ ⊤)).op s))

private def constantPresheaf_of_section {k : Type u} [Field k] {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} k)) (s : F.obj (op ⊤)) :
    (Functor.const _).obj (ModuleCat.of k k) ⟶ F where
  app V := constantSectionMap F s V
  naturality V W f := by
    change 𝟙 _ ≫ constantSectionMap F s W = constantSectionMap F s V ≫ F.map f
    rw [Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let iV : V.unop ⟶ (⊤ : Opens X) := homOfLE le_top
    let iW : W.unop ⟶ (⊤ : Opens X) := homOfLE le_top
    have w : iV.op ≫ f = iW.op := Subsingleton.elim _ _
    change a • F.map iW.op s = F.map f (a • F.map iV.op s)
    rw [map_smul, ← ModuleCat.comp_apply, ← F.map_comp, w]

private lemma constantPresheaf_of_section_germ {k : Type u} [Field k] {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} k)) (s : F.obj (op ⊤))
    (x : X) (V : Opens X) (hx : x ∈ V) (a : k) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map (constantPresheaf_of_section F s)
      (TopCat.Presheaf.germ ((Functor.const _).obj (ModuleCat.of k k) : X.Presheaf _) V x hx a) =
      a • F.germ ⊤ x (by simp) s := by
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  let i : V ⟶ (⊤ : Opens X) := homOfLE le_top
  change F.germ V x hx (a • F.map i.op s) = _
  rw [map_smul, F.germ_res_apply]

private theorem constantPresheaf_of_section_stalk_isIso {k : Type u} [Field k] {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} k)) (s : F.obj (op ⊤)) (x : X)
    (hs : Function.Bijective (fun a : k => a • F.germ ⊤ x (by simp) s)) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      (constantPresheaf_of_section F s)) := by
  let P : X.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj (ModuleCat.of k k)
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro t u h
    obtain ⟨V, hV, a, rfl⟩ := P.exists_germ_eq t
    obtain ⟨W, hW, b, rfl⟩ := P.exists_germ_eq u
    change k at a b
    have hab : a = b := hs.1 ((constantPresheaf_of_section_germ F s x V hV a).symm.trans
      (h.trans (constantPresheaf_of_section_germ F s x W hW b)))
    subst b
    let Z := V ⊓ W
    have hx : x ∈ Z := ⟨hV, hW⟩
    let i : Z ⟶ V := homOfLE inf_le_left
    let j : Z ⟶ W := homOfLE inf_le_right
    exact (P.germ_res_apply i x hx a).symm.trans (P.germ_res_apply j x hx a)
  · intro t
    obtain ⟨a, rfl⟩ := hs.2 t
    exact ⟨P.germ ⊤ x (by simp) a, constantPresheaf_of_section_germ F s x ⊤ (by simp) a⟩

private def constantSheafIso_of_section {k : Type u} [Field k] {X : TopCat.{u}}
    (F : X.Sheaf (ModuleCat.{u} k)) (s : F.obj.obj (op ⊤))
    (hs : ∀ x : X, Function.Bijective (fun a : k => a • TopCat.Presheaf.germ F.obj ⊤ x (by simp) s)) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅ F := by
  let S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  let α : (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k) ⟶ F.obj := constantPresheaf_of_section F.obj s
  have hα : IsIso (S.map α) := sheafify_isIso_of_stalkwise_iso k α
    (fun x => constantPresheaf_of_section_stalk_isIso F.obj s x (hs x))
  let e := (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).preimageIso
    (isoSheafify (Opens.grothendieckTopology X) F.property).symm
  exact @asIso _ _ _ _ (S.map α) hα ≪≫ e


private theorem kill_supported_chains (k : Type u) [Field k] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (V : Set X) (W : Set Y) (h : MapsTo f V W)
    {K : ChainComplex (ModuleCat.{u} k) ℕ} (g : (fieldChains k).obj Y ⟶ K)
    (hg : (fieldChains k).map (subspaceIncl Y W) ≫ g = 0) :
    SSet.chainComplexMap (supportedSingularSet X V).ι (ModuleCat.of k k) ≫
      (fieldChains k).map f ≫ g = 0 := by
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let e : (fieldChains k).obj (TopCat.of V) ≅ F.obj (supportedSingularSet X V).toSSet :=
    F.mapIso (supportedSingularIso X V)
  let t : TopCat.of V ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun t => ⟨f t, h t.property⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have w : subspaceIncl X V ≫ f = t ≫ subspaceIncl Y W := TopCat.ext fun _ => rfl
  apply (cancel_epi e.hom).1
  change F.map (supportedSingularIso X V).hom ≫ F.map (supportedSingularSet X V).ι ≫
    (fieldChains k).map f ≫ g = _ ≫ 0
  rw [← F.map_comp_assoc, supportedSingularIso_comp]
  change (fieldChains k).map (subspaceIncl X V) ≫ (fieldChains k).map f ≫ g = _ ≫ 0
  rw [← Functor.map_comp_assoc, w, Functor.map_comp, Category.assoc, hg, comp_zero, comp_zero]

private theorem kill_small_chains_cover (k : Type u) [Field k] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (A B : Set X) (C D : Set Y)
    (ha : MapsTo f A C) (hb : MapsTo f B D)
    {K : ChainComplex (ModuleCat.{u} k) ℕ} (g : (fieldChains k).obj Y ⟶ K)
    (hc : (fieldChains k).map (subspaceIncl Y C) ≫ g = 0)
    (hd : (fieldChains k).map (subspaceIncl Y D) ≫ g = 0) :
    SSet.chainComplexMap (smallSingularPair X A B).ι (ModuleCat.of k k) ≫
      (fieldChains k).map f ≫ g = 0 := by
  rw [← supportedSingularSet_sup]
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let S := supportedSingularSet X A
  let T := supportedSingularSet X B
  letI := chainComplex_preserves_pushouts (k := k)
  let P := (subcomplex_isPushout S T).map F
  apply P.hom_ext
  · change F.map (SSet.Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ T)) ≫
      F.map (S ⊔ T).ι ≫ (fieldChains k).map f ≫ g = _ ≫ 0
    rw [← F.map_comp_assoc, comp_zero]
    exact kill_supported_chains k f A C ha g hc
  · change F.map (SSet.Subcomplex.homOfLE (le_sup_right : T ≤ S ⊔ T)) ≫
      F.map (S ⊔ T).ι ≫ (fieldChains k).map f ≫ g = _ ≫ 0
    rw [← F.map_comp_assoc, comp_zero]
    exact kill_supported_chains k f B D hb g hd

private def smallPairInclusion (k : Type u) [Field k] (X : TopCat.{u}) (A B : Set X) :
    ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).obj
      (smallSingularPair X A B).toSSet ⟶ (fieldChains k).obj X :=
  SSet.chainComplexMap (smallSingularPair X A B).ι (ModuleCat.of k k)

private abbrev smallPairAlong (k : Type u) [Field k] {X : TopCat.{u}} (V : Set X)
    (A B : Set V) :=
  smallPairInclusion k (TopCat.of V) A B ≫
    (fieldChains k).map (subspaceIncl X V)

private def smallPairComparison (k : Type u) [Field k] {X : TopCat.{u}} (V : Set X)
    (A B : Set V) :
    cokernel (smallPairAlong k V A B) ⟶ pairChains k (subspaceIncl X V) :=
  cokernel.desc _ (cokernel.π _) (by
    dsimp only [smallPairAlong]
    rw [Category.assoc, cokernel.condition, comp_zero])

set_option maxHeartbeats 900000 in
private theorem smallPairComparison_quasiIso (k : Type u) [Field k] {X : TopCat.{u}} (V : Set X)
    (A B : Set V) (h : interior A ∪ interior B = univ) :
    QuasiIso (smallPairComparison k V A B) := by
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := (smallSingularPair (TopCat.of V) A B).ι
  let f := smallPairInclusion k (TopCat.of V) A B
  let i := (fieldChains k).map (subspaceIncl X V)
  haveI : Mono (subspaceIncl X V) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  haveI : Mono i := Functor.map_mono (fieldChains k) (subspaceIncl X V)
  haveI : Mono f := by
    change Mono (F.map a)
    haveI : Mono (Functor.whiskerRight a (sigmaConst.obj R)) := inferInstance
    exact Functor.map_mono (AlgebraicTopology.alternatingFaceMapComplex _)
      (Functor.whiskerRight a (sigmaConst.obj R))
  let P := ShortComplex.mk (f ≫ i) (cokernel.π (f ≫ i)) (cokernel.condition _)
  let Q := ShortComplex.mk i (cokernel.π i) (cokernel.condition _)
  haveI : Mono P.f := inferInstanceAs (Mono (f ≫ i))
  haveI : Mono Q.f := inferInstanceAs (Mono i)
  have hP : P.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hQ : Q.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let g : P ⟶ Q :=
    { τ₁ := f
      τ₂ := 𝟙 _
      τ₃ := smallPairComparison k V A B
      comm₁₂ := (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm }
  have hf : QuasiIso f := smallSingularPair_quasiIso k (TopCat.of V) A B h
  have hg : QuasiIso g.τ₃ := HomologicalComplex.HomologySequence.quasiIso_τ₃ g hP hQ
    hf (inferInstanceAs (QuasiIso (𝟙 P.X₂)))
  exact hg

set_option maxHeartbeats 800000 in
private def smallPairDesc (k : Type u) [Field k] {X Y : TopCat.{u}} (V : Set X)
    (A B : Set V) (C D : Set Y) (f : X ⟶ Y)
    (ha : MapsTo (subspaceIncl X V ≫ f : TopCat.of V ⟶ Y) A C)
    (hb : MapsTo (subspaceIncl X V ≫ f : TopCat.of V ⟶ Y) B D)
    {K : ChainComplex (ModuleCat.{u} k) ℕ} (g : (fieldChains k).obj Y ⟶ K)
    (hc : (fieldChains k).map (subspaceIncl Y C) ≫ g = 0)
    (hd : (fieldChains k).map (subspaceIncl Y D) ≫ g = 0) :
    cokernel (smallPairAlong k V A B) ⟶ K :=
  cokernel.desc _ ((fieldChains k).map f ≫ g) (by
    dsimp only [smallPairAlong]
    rw [Category.assoc]
    rw [← Functor.map_comp_assoc]
    have h := kill_small_chains_cover k (subspaceIncl X V ≫ f) A B C D ha hb g hc hd
    exact h)


section

open Function Metric
open scoped Simplicial Topology

private def subspaceAlong {X Y : TopCat.{u}} (f : X ⟶ Y) {S : Set X} {T : Set Y}
    (h : MapsTo f S T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨fun x => ⟨f x, h x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def relativeAlong (k : Type u) [Field k] {X Y : TopCat.{u}}
    {S : Set X} {T : Set Y} (f : X ⟶ Y) (h : MapsTo f S T) :
    pairChains k (subspaceIncl X S) ⟶ pairChains k (subspaceIncl Y T) :=
  pairChainMap k (subspaceAlong f h) f (TopCat.ext fun _ => rfl)

private theorem relativeAlong_comp (k : Type u) [Field k] {X Y Z : TopCat.{u}}
    {S : Set X} {T : Set Y} {W : Set Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : MapsTo f S T) (j : MapsTo g T W) :
    relativeAlong k f h ≫ relativeAlong k g j =
      relativeAlong k (f ≫ g) (fun _ hx => j (h hx)) := by
  apply (cancel_epi (cokernel.π ((fieldChains k).map (subspaceIncl X S)))).1
  simp only [relativeAlong, pairChainMap, Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc, ← Functor.map_comp_assoc]

private theorem relativeAlong_quasiIso_of_isIso (k : Type u) [Field k] {X Y : TopCat.{u}}
    {S : Set X} {T : Set Y} (f : X ⟶ Y) (h : MapsTo f S T)
    [IsIso f] [IsIso (subspaceAlong f h)] : QuasiIso (relativeAlong k f h) := by
  letI : Mono (subspaceIncl X S) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  letI : Mono (subspaceIncl Y T) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  exact pairChainMap_quasiIso k _ _ _ (by infer_instance) (by infer_instance)

private def punctureAlong (k : Type u) [Field k] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (x : X) (h : ∀ z, f z = f x → z = x) :
    pointRelativeChains k X x ⟶ pointRelativeChains k Y (f x) :=
  relativeAlong k f (fun z hz w => hz (mem_singleton_iff.mpr (h z (mem_singleton_iff.mp w))))

private theorem punctureAlong_π (k : Type u) [Field k] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (x : X) (h : ∀ z, f z = f x → z = x) :
    cokernel.π ((fieldChains k).map (subspaceIncl X ({x}ᶜ : Set X))) ≫
        punctureAlong k f x h =
      (fieldChains k).map f ≫
        cokernel.π ((fieldChains k).map (subspaceIncl Y ({f x}ᶜ : Set Y))) := by
  exact cokernel.π_desc _ _ _

private theorem punctureAlong_subspace_quasiIso (k : Type u) [Field k] (X : TopCat.{u}) [T1Space X]
    (V : Set X) (hV : IsOpen V) (x : V) :
    QuasiIso (punctureAlong k (subspaceIncl X V) x (fun _ h => Subtype.ext h)) := by
  let P : Set V := {x}ᶜ
  let Q : Set X := V ∩ {x.val}ᶜ
  let e : P ≃ₜ Q :=
    { toFun := fun z => ⟨z.val.val, z.val.property, fun h =>
        z.property (mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp h)))⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, fun h =>
        z.property.2 (mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp h)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let F := fieldChains k
  let a := TopCat.isoOfHomeo (X := TopCat.of P) (Y := TopCat.of Q) e
  let f := subspaceIncl (TopCat.of V) P
  let f' := subspaceMap X (inter_subset_left : Q ⊆ V)
  let g := subspaceIncl X ({x.val}ᶜ : Set X)
  have w : f = a.hom ≫ f' := TopCat.ext fun _ => rfl
  let I := cokernel.mapIso (F.map f) (F.map f') (F.mapIso a) (Iso.refl _)
    (by simp only [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← F.map_comp, w])
  let t := pairChainMap k (subspaceMap X (inter_subset_right : Q ⊆ {x.val}ᶜ))
    (subspaceIncl X V) (subspace_excision_square X V ({x.val}ᶜ : Set X))
  haveI : QuasiIso t := local_puncture_excision k X x V hV x.property
  have he : punctureAlong k (subspaceIncl X V) x (fun _ h => Subtype.ext h) = I.hom ≫ t := by
    apply (cancel_epi (cokernel.π (F.map f))).1
    simp only [punctureAlong, relativeAlong, pairChainMap, I, t, F, cokernel.mapIso_hom,
      cokernel.π_desc_assoc, cokernel.π_desc, Iso.refl_hom, Functor.mapIso_hom, Category.id_comp]
    change cokernel.π (F.map f) ≫
      cokernel.desc (F.map f) (F.map (subspaceIncl X V) ≫ cokernel.π (F.map g)) _ =
      cokernel.π (F.map f') ≫
        cokernel.desc (F.map f') (F.map (subspaceIncl X V) ≫ cokernel.π (F.map g)) _
    rw [cokernel.π_desc, cokernel.π_desc]
  rw [he]
  infer_instance

private theorem punctureAlong_homeomorph_quasiIso (k : Type u) [Field k] {X Y : TopCat.{u}}
    (e : X ≃ₜ Y) (x : X) :
    QuasiIso (punctureAlong k (TopCat.isoOfHomeo e).hom x (fun _ h => e.injective h)) := by
  let f := (TopCat.isoOfHomeo e).hom
  let h : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) :=
    fun z hz w => hz (mem_singleton_iff.mpr (e.injective (mem_singleton_iff.mp w)))
  let t : ↥({x}ᶜ : Set X) ≃ₜ ↥({f x}ᶜ : Set Y) :=
    e.subtype (fun z => by
      change (z ≠ x) ↔ (e z ≠ e x)
      simp only [e.injective.ne_iff])
  haveI : IsIso (subspaceAlong f h) :=
    inferInstanceAs (IsIso ((TopCat.isoOfHomeo (X := TopCat.of ({x}ᶜ : Set X))
      (Y := TopCat.of ({f x}ᶜ : Set Y)) t).hom))
  exact relativeAlong_quasiIso_of_isIso k f h

private theorem punctureAlong_comp (k : Type u) [Field k] {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (hf : ∀ z, f z = f x → z = x)
    (hg : ∀ z, g z = g (f x) → z = f x) :
    punctureAlong k f x hf ≫ punctureAlong k g (f x) hg =
      punctureAlong k (f ≫ g) x (fun z h => hf z (hg (f z) h)) :=
  relativeAlong_comp k _ _

private theorem punctureAlong_quasiIso_of_comp_eq (k : Type u) [Field k] {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z) (ht : f ≫ g = t)
    (x : X) (hf : ∀ z, f z = f x → z = x)
    (hg : ∀ z, g z = g (f x) → z = f x)
    (hu : ∀ z, t z = t x → z = x)
    (h₁ : QuasiIso (punctureAlong k f x hf))
    (h₂ : QuasiIso (punctureAlong k g (f x) hg)) :
    QuasiIso (punctureAlong k t x hu) := by
  subst t
  rw [← punctureAlong_comp k f g x hf hg]
  letI := h₁
  letI := h₂
  infer_instance

set_option maxHeartbeats 1800000 in
private theorem punctureAlong_openEmbedding_quasiIso (k : Type u) [Field k]
    {X Y : TopCat.{u}} [T1Space Y] (f : X ⟶ Y) (hf : Topology.IsOpenEmbedding f) (x : X) :
    QuasiIso (punctureAlong k f x (fun _ h => hf.injective h)) := by
  let e : X ≃ₜ (range (fun z : X => f z)) := hf.isEmbedding.toHomeomorph
  let Z : TopCat.{u} := TopCat.of (range (fun z : X => f z))
  let g : X ⟶ Z := (TopCat.isoOfHomeo (X := X) (Y := Z) e).hom
  let i : Z ⟶ Y := subspaceIncl Y (range (fun z : X => f z))
  have h₁ : ∀ z : X, g z = g x → z = x := fun z h => e.injective h
  have h₂ : ∀ z : Z, i z = i (g x) → z = g x := fun _ h => Subtype.ext h
  have hg : QuasiIso (punctureAlong k g x h₁) :=
    punctureAlong_homeomorph_quasiIso k (X := X) (Y := Z) e x
  have hi : QuasiIso (punctureAlong k i (g x) h₂) :=
    punctureAlong_subspace_quasiIso k Y (range (fun z : X => f z)) hf.isOpen_range (g x)
  have hcomp : g ≫ i = f := by
    apply TopCat.ext
    intro z
    rfl
  exact punctureAlong_quasiIso_of_comp_eq k g i f hcomp x h₁ h₂
    (fun _ h => hf.injective h) hg hi


private theorem punctureAlong_quasiIso_of_open_restriction (k : Type u) [Field k]
    {X Y : TopCat.{u}} [T1Space X] [T1Space Y] (f : X ⟶ Y)
    (V : Set X) (hV : IsOpen V) (x : V)
    (hf : ∀ z, f z = f x.val → z = x.val)
    (he : Topology.IsOpenEmbedding (subspaceIncl X V ≫ f : TopCat.of V ⟶ Y)) :
    QuasiIso (punctureAlong k f x.val hf) := by
  let i := subspaceIncl X V
  let a := punctureAlong k i x (fun _ h => Subtype.ext h)
  let b := punctureAlong k f x.val hf
  haveI : QuasiIso a := punctureAlong_subspace_quasiIso k X V hV x
  have hab : a ≫ b = punctureAlong k (i ≫ f) x (fun z hz => Subtype.ext (hf z.val hz)) :=
    relativeAlong_comp k _ _
  apply (quasiIso_iff_comp_left a b).1
  rw [hab]
  exact punctureAlong_openEmbedding_quasiIso k (i ≫ f) he x

private theorem flipChains_preservesColimits {J C A : Type*} [Category* J] [Category* C]
    [Category* A] [Abelian C] [HasColimitsOfShape A C] :
    PreservesColimitsOfShape A (flipChains (J := J) (C := C)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  apply preservesColimitsOfShape_of_evaluation
  intro O
  change PreservesColimitsOfShape A
    (((evaluation J (ChainComplex C ℕ)).obj O) ⋙ HomologicalComplex.eval C (.down ℕ) n)
  infer_instance

private abbrev quotientPresheafChains (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) :=
  cokernel (subspaceRelativePresheafMap k X B)

private def sheafifyQuotientChainsIso (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) :
    (subspaceSheafChainsSeq k X B).X₃ ≅
      (sheafifyChains k X).obj (quotientPresheafChains k X B) := by
  let F := sheafifyChains k X
  let P := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  letI : PreservesColimitsOfShape WalkingParallelPair
      (flipChains (J := (Opens X)ᵒᵖ) (C := ModuleCat.{u} k)) := flipChains_preservesColimits
  letI : PreservesColimitsOfShape WalkingParallelPair F := by
    letI : PreservesFiniteColimits P := by dsimp [P]; infer_instance
    change PreservesColimitsOfShape WalkingParallelPair
      (flipChains ⋙ P.mapHomologicalComplex (ComplexShape.down ℕ))
    infer_instance
  letI : F.PreservesZeroMorphisms := by
    constructor
    intro A B
    apply HomologicalComplex.Hom.ext
    funext n
    change P.map (0 : (flipChains.obj A).X n ⟶ (flipChains.obj B).X n) = 0
    exact P.map_zero _ _
  let a := subspaceRelativePresheafMap k X B
  letI : PreservesColimit (parallelPair a 0) F :=
    PreservesColimitsOfShape.preservesColimit
  exact (PreservesCokernel.iso F a).symm

private def ambientToQuotientPresheaf (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) :
    ((Functor.const (Opens X)ᵒᵖ).obj X ⋙ fieldChains k) ⟶ quotientPresheafChains k X B :=
  cokernel.π (Functor.whiskerRight (complementInclusion X) (fieldChains k)) ≫
    cokernel.π (subspaceRelativePresheafMap k X B)

private lemma ambientToQuotientPresheaf_kills_compl (k : Type u) [Field k] (X : TopCat.{u})
    (B : Set X) (V : Opens X) :
    (fieldChains k).map (subspaceIncl X ((V : Set X)ᶜ)) ≫
      (ambientToQuotientPresheaf k X B).app (op V) = 0 := by
  let a := Functor.whiskerRight (complementInclusion X) (fieldChains k)
  let b := subspaceRelativePresheafMap k X B
  have h := NatTrans.congr_app (cokernel.condition a) (op V)
  change (fieldChains k).map (subspaceIncl X ((V : Set X)ᶜ)) ≫
    (cokernel.π a).app (op V) = 0 at h
  change (fieldChains k).map (subspaceIncl X ((V : Set X)ᶜ)) ≫
    (cokernel.π a).app (op V) ≫ (cokernel.π b).app (op V) = 0
  rw [← Category.assoc, h, zero_comp]

private lemma ambientToQuotientPresheaf_kills_boundary (k : Type u) [Field k] (X : TopCat.{u})
    (B : Set X) (V : Opens X) :
    (fieldChains k).map (subspaceIncl X B) ≫
      (ambientToQuotientPresheaf k X B).app (op V) = 0 := by
  let a := Functor.whiskerRight (subspaceComplementInclusion X B) (fieldChains k)
  let b := Functor.whiskerRight (complementInclusion X) (fieldChains k)
  let c := Functor.whiskerRight (subspaceComplementMap X B) (fieldChains k)
  let d := Functor.whiskerRight ((Functor.const (Opens X)ᵒᵖ).map (subspaceIncl X B)) (fieldChains k)
  let f := subspaceRelativePresheafMap k X B
  have w : cokernel.π a ≫ f = d ≫ cokernel.π b :=
    cokernel.π_desc a _ _
  have z : f ≫ cokernel.π f = 0 := cokernel.condition _
  have hz : d ≫ ambientToQuotientPresheaf k X B = 0 := by
    change d ≫ cokernel.π b ≫ cokernel.π f = 0
    rw [← Category.assoc, ← w, Category.assoc, z, comp_zero]
  exact NatTrans.congr_app hz (op V)

private theorem contractibleBasis_of_openEmbedding {X : Type u} [TopologicalSpace X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (hf : Topology.IsOpenEmbedding f)
    (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W := by
  obtain ⟨r, hr, hsub⟩ :=
    Metric.isOpen_iff.mp (hf.isOpenMap (V : Set X) V.isOpen) (f x) (mem_image_of_mem f hx)
  let W := f ⁻¹' ball (f x) r
  have hW : IsOpen W := isOpen_ball.preimage hf.continuous
  have hw : x ∈ W := mem_ball_self hr
  have hWV : W ⊆ V := by
    intro y hy
    obtain ⟨z, hz, he⟩ := hsub hy
    exact hf.injective he ▸ hz
  let g : W → ball (f x) r := fun z => ⟨f z.val, z.property⟩
  have hg : Topology.IsEmbedding g := by
    apply (Topology.IsEmbedding.of_comp_iff (f := g) Topology.IsEmbedding.subtypeVal).mp
    exact hf.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨y, _, hy⟩ := hsub z.property
    exact ⟨⟨y, show f y ∈ ball (f x) r from hy.symm ▸ z.property⟩, Subtype.ext hy⟩
  let e : W ≃ₜ ball (f x) r := hg.toHomeomorph.trans (Homeomorph.setCongr (range_eq_univ.mpr hgs)) |>.trans
    (Homeomorph.Set.univ _)
  letI : ContractibleSpace (ball (f x) r) :=
    (convex_ball _ _).contractibleSpace ⟨f x, mem_ball_self hr⟩
  exact ⟨⟨W, hW⟩, hWV, hw, e.contractibleSpace⟩

private abbrev centeredBall (m : ℕ) (R : ℝ) :=
  ball (0 : ULift.{u} (EuclideanSpace ℝ (Fin (m + 1)))) R

private def uncenter (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1))
    (z : centeredBall.{u} m R) : EuclideanSpace ℝ (Fin (m + 1)) :=
  z.val.down + p.val

private theorem uncenter_dist (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1))
    (z : centeredBall.{u} m R) : dist (uncenter m p z) p.val = ‖z.val‖ := by
  change ‖z.val.down + p.val - p.val‖ = ‖z.val‖
  rw [add_sub_cancel_right]
  rfl

private theorem uncenter_continuous (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1)) :
    Continuous (uncenter.{u} m (R := R) p) :=
  ((Homeomorph.ulift.continuous).comp continuous_subtype_val).add continuous_const

private theorem foldChart_mapsTo {X : TopCat.{u}} (m : ℕ)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target)
    (z : centeredBall.{u} m R) : halfFold (m + 1) (uncenter m p z) ∈ e.target := by
  apply hR
  apply lt_of_le_of_lt (halfFold_dist_le (m + 1) _ p hp)
  rw [uncenter_dist]
  exact mem_ball_zero_iff.mp z.property

private def foldChart {X : TopCat.{u}} (m : ℕ)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target) :
    TopCat.of (centeredBall.{u} m R) ⟶ X :=
  TopCat.ofHom ⟨fun z => e.symm (halfFold (m + 1) (uncenter m p z)),
    e.continuousOn_invFun.comp_continuous
      ((halfFold_continuous _).comp (uncenter_continuous _ _)) (foldChart_mapsTo m e p hp hR)⟩

private abbrev foldChartAnnulus (m : ℕ) {R : ℝ} (s : ℝ) : Set (centeredBall.{u} m R) :=
  {z | s ≤ ‖z.val‖}

private def foldChartLeft (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1)) (s : ℝ) :
    Set (foldChartAnnulus.{u} m (R := R) s) := {z | (uncenter m p z.val) 0 < 0}

private def foldChartRight (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1)) (r s : ℝ) :
    Set (foldChartAnnulus.{u} m (R := R) s) :=
  {z | r < dist (halfFold (m + 1) (uncenter m p z.val)) p}

private theorem foldChartAnnulus_cover (m : ℕ) {R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) {r s : ℝ} (hrs : r < s) :
    interior (foldChartLeft.{u} m (R := R) p s) ∪
      interior (foldChartRight.{u} m (R := R) p r s) = univ := by
  have ha : IsOpen (foldChartLeft.{u} m (R := R) p s) :=
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).comp
      ((uncenter_continuous m p).comp continuous_subtype_val)) continuous_const
  have hb : IsOpen (foldChartRight.{u} m (R := R) p r s) :=
    isOpen_lt continuous_const (((halfFold_continuous (m + 1)).comp
      ((uncenter_continuous m p).comp continuous_subtype_val)).dist continuous_const)
  rw [ha.interior_eq, hb.interior_eq]
  apply eq_univ_of_forall
  intro z
  by_cases h : (uncenter m p z.val) 0 < 0
  · exact Or.inl h
  · right
    change r < dist (halfFold (m + 1) (uncenter m p z.val)).val p.val
    rw [halfFold_of_nonneg _ _ (le_of_not_gt h), uncenter_dist]
    exact hrs.trans_le z.property

private theorem foldChart_maps_boundary {X : TopCat.{u}} [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target) (s : ℝ) :
    MapsTo (fun z : foldChartAnnulus.{u} m (R := R) s => foldChart m e p hp hR z.val)
      (foldChartLeft m p s) (manifoldBoundary X (m + 1)) := by
  intro z hz
  let q := halfFold (m + 1) (uncenter m p z.val)
  have hq : q ∈ e.target := foldChart_mapsTo m e p hp hR z.val
  change e.symm q ∈ manifoldBoundary X (m + 1)
  apply (manifoldBoundary_mem_chart X m e (e.symm q) (e.map_target hq)).2
  rw [e.right_inv hq]
  exact halfFold_coord_zero _ _ (le_of_lt hz)

private theorem foldChart_maps_complement {X : TopCat.{u}} (m : ℕ)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {r s R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target)
    (hrR : r < R) :
    MapsTo (fun z : foldChartAnnulus.{u} m (R := R) s => foldChart m e p hp hR z.val)
      (foldChartRight m p r s) (e.symm '' ball p r)ᶜ := by
  intro z hz hW
  let q := halfFold (m + 1) (uncenter m p z.val)
  have hq : q ∈ e.target := foldChart_mapsTo m e p hp hR z.val
  obtain ⟨y, hy, he⟩ := hW
  have hy' : y ∈ e.target := hR (ball_subset_ball hrR.le hy)
  have hyq : y = q := e.symm.injOn hy' hq he
  exact (not_lt_of_ge (le_of_lt (show r < dist q p from hz))) (mem_ball.mp (hyq ▸ hy))

private theorem foldChart_unique_positive {X : TopCat.{u}} (m : ℕ)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {r R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target)
    (hrR : r < R) (y : EuclideanHalfSpace (m + 1)) (hy : y ∈ ball p r) (hypos : 0 < y.val 0) :
    ∃ z : centeredBall.{u} m R, ‖z.val‖ < r ∧ 0 < (uncenter m p z) 0 ∧
      foldChart m e p hp hR z = e.symm y ∧
      ∀ w : centeredBall.{u} m R, foldChart m e p hp hR w = foldChart m e p hp hR z → w = z := by
  let a : ULift.{u} (EuclideanSpace ℝ (Fin (m + 1))) := ULift.up (y.val - p.val)
  have ha : ‖a‖ < r := hy
  let z : centeredBall.{u} m R := ⟨a, mem_ball_zero_iff.mpr (ha.trans hrR)⟩
  have hzy : uncenter m p z = y.val := sub_add_cancel y.val p.val
  have hzpos : 0 < (uncenter m p z) 0 := hzy ▸ hypos
  have hzfold : halfFold (m + 1) (uncenter m p z) = y :=
    Subtype.ext ((halfFold_of_nonneg _ _ hzpos.le).trans hzy)
  refine ⟨z, ha, hzpos, congrArg e.symm hzfold, ?_⟩
  intro w hw
  have hh := e.symm.injOn (foldChart_mapsTo m e p hp hR w)
    (foldChart_mapsTo m e p hp hR z) (show e.symm _ = e.symm _ from hw)
  have h := halfFold_inj_of_positive (m + 1) _ _ hzpos hh
  apply Subtype.ext
  apply ULift.ext
  exact add_right_cancel h

private def foldChartPositive (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1)) :
    Set (centeredBall.{u} m R) := {z | 0 < (uncenter m p z) 0}

private theorem foldChartPositive_isOpen (m : ℕ) {R : ℝ} (p : EuclideanHalfSpace (m + 1)) :
    IsOpen (foldChartPositive.{u} m (R := R) p) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).comp
      (uncenter_continuous _ _))

set_option maxHeartbeats 650000 in
private theorem foldChartPositive_openEmbedding {X : TopCat.{u}} (m : ℕ)
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1))) {R : ℝ}
    (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0) (hR : ball p R ⊆ e.target) :
    Topology.IsOpenEmbedding
      (fun z : foldChartPositive.{u} m (R := R) p => foldChart m e p hp hR z.val) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let O := centeredBall.{u} m R
  let S := foldChartPositive.{u} m (R := R) p
  let P : Set (EuclideanHalfSpace (m + 1)) := {y | 0 < y.val 0}
  let T := ball p R ∩ P
  let f : S → T := fun z => ⟨⟨uncenter m p z.val, le_of_lt z.property⟩, by
    refine ⟨?_, z.property⟩
    change dist (uncenter m p z.val) p.val < R
    rw [uncenter_dist]
    exact mem_ball_zero_iff.mp z.val.property⟩
  let g : T → S := fun y =>
    let a : ULift.{u} E := ULift.up (y.val.val - p.val)
    ⟨⟨a, mem_ball_zero_iff.mpr y.property.1⟩, by
      change 0 < (y.val.val - p.val + p.val) 0
      rw [sub_add_cancel]
      exact y.property.2⟩
  let t : S ≃ₜ T :=
    { toFun := f
      invFun := g
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        apply ULift.ext
        exact add_sub_cancel_right z.val.val.down p.val
      right_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        exact sub_add_cancel y.val.val p.val
      continuous_toFun := ((uncenter_continuous m p).comp continuous_subtype_val
        |>.subtype_mk _).subtype_mk _
      continuous_invFun := (((Homeomorph.ulift.{u}).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
          ).subtype_mk _).subtype_mk _ }
  have hP : IsOpen P := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).comp continuous_subtype_val)
  have hT : IsOpen T := isOpen_ball.inter hP
  have hsub : T ⊆ e.target := inter_subset_left.trans hR
  let a := e.symm.homeomorphOfImageSubsetSource hsub rfl
  have ha : IsOpen (e.symm '' T) := e.symm.isOpen_image_of_subset_source hT hsub
  have h := ha.isOpenEmbedding_subtypeVal.comp (a.isOpenEmbedding.comp t.isOpenEmbedding)
  have heq : ((Subtype.val : (e.symm '' T : Set X) → X) ∘ a ∘ t) =
      (fun z : S => foldChart m e p hp hR z.val) := by
    funext z
    change e.symm ((f z).val) = e.symm (halfFold (m + 1) (uncenter m p z.val))
    congr 1
    apply Subtype.ext
    exact (halfFold_of_nonneg _ _ (le_of_lt z.property)).symm
  exact heq ▸ h

end

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter Metric
open AlgebraicTopology HomologicalComplex
open scoped Simplicial Topology

noncomputable section

private theorem relativeAlong_excision (k : Type u) [Field k] (X : TopCat.{u})
    (V T : Set X) (h : interior V ∪ interior T = univ) :
    QuasiIso (relativeAlong k (subspaceIncl X V)
      (S := (subspaceIncl X V ⁻¹' T)) (T := T) (fun _ h => h)) := by
  let P : Set V := (Subtype.val : V → X) ⁻¹' T
  let Q : Set X := V ∩ T
  let e : P ≃ₜ Q :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let F := fieldChains k
  let a := TopCat.isoOfHomeo (X := TopCat.of P) (Y := TopCat.of Q) e
  let f := subspaceIncl (TopCat.of V) P
  let f' := subspaceMap X (inter_subset_left : Q ⊆ V)
  let g := subspaceIncl X T
  have w : f = a.hom ≫ f' := TopCat.ext fun _ => rfl
  let I := cokernel.mapIso (F.map f) (F.map f') (F.mapIso a) (Iso.refl _)
    (by simp only [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← F.map_comp, w])
  let t := pairChainMap k (subspaceMap X (inter_subset_right : Q ⊆ T))
    (subspaceIncl X V) (subspace_excision_square X V T)
  haveI : QuasiIso t := relative_excision_of_interior_cover k X V T h
  have he : relativeAlong k (subspaceIncl X V) (S := P) (T := T) (fun _ h => h) = I.hom ≫ t := by
    apply (cancel_epi (cokernel.π (F.map f))).1
    simp only [relativeAlong, pairChainMap, I, t, F, cokernel.mapIso_hom,
      cokernel.π_desc_assoc, Iso.refl_hom, Functor.mapIso_hom, Category.id_comp]
    change cokernel.π (F.map f) ≫
      cokernel.desc (F.map f) (F.map (subspaceIncl X V) ≫ cokernel.π (F.map g)) _ =
      cokernel.π (F.map f') ≫
        cokernel.desc (F.map f') (F.map (subspaceIncl X V) ≫ cokernel.π (F.map g)) _
    rw [cokernel.π_desc, cokernel.π_desc]
  rw [he]
  infer_instance

private theorem annulus_subset_puncture {E : Type u} [NormedAddCommGroup E]
    {r R : ℝ} (p : ball (0 : E) R) (hp : ‖p.val‖ < r) :
    ({z | r ≤ ‖z.val‖} : Set ↥(ball (0 : E) R)) ⊆ ({p}ᶜ : Set ↥(ball (0 : E) R)) := by
  intro z hz he
  have eq : z = p := mem_singleton_iff.mp he
  exact (not_lt_of_ge hz) (eq.symm ▸ hp)

set_option maxHeartbeats 550000 in
private theorem annulusToLocalPuncture_quasiIso (k : Type u) [Field k]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hrR : r < R) (p : ball (0 : E) R) (hp : ‖p.val‖ < r) :
    let T : Set (ball (0 : E) R) := {z | r ≤ ‖z.val‖}
    QuasiIso (relativeAlong k (𝟙 (TopCat.of (ball (0 : E) R))) (S := T) (T := ({p}ᶜ : Set ↥(ball (0 : E) R)))
      (fun _ hz => annulus_subset_puncture p hp hz)) := by
  dsimp only
  let O : Set E := ball 0 R
  let A : Set E := {z | r ≤ ‖z‖}
  let T : Set O := (Subtype.val : O → E) ⁻¹' A
  let X := TopCat.of O
  let Y := TopCat.of E
  let i := subspaceIncl Y O
  let hT : MapsTo (𝟙 X : X ⟶ X) T ({p}ᶜ : Set X) :=
    fun _ hz => annulus_subset_puncture p hp hz
  let hA : MapsTo (𝟙 Y : Y ⟶ Y) A ({p.val}ᶜ : Set Y) := fun z hz he =>
    (not_lt_of_ge hz) ((mem_singleton_iff.mp he).symm ▸ hp)
  have hcov : interior O ∪ interior A = univ := by
    rw [isOpen_ball.interior_eq]
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ O
    · exact Or.inl hz
    · have hn : R ≤ ‖z‖ := le_of_not_gt (by simpa [O, mem_ball, dist_zero_right] using hz)
      let G : Set E := {w | r < ‖w‖}
      have hG : IsOpen G := isOpen_lt continuous_const continuous_norm
      have hGA : G ⊆ A := fun w hw => show r ≤ ‖w‖ from le_of_lt (show r < ‖w‖ from hw)
      exact Or.inr (mem_interior.mpr ⟨G, hGA, hG, hrR.trans_le hn⟩)
  let a := relativeAlong k i (S := T) (T := A) (fun _ h => h)
  let b := relativeAlong k (𝟙 Y) hA
  let c := relativeAlong k (𝟙 X) hT
  let d := punctureAlong k i p (fun _ h => Subtype.ext h)
  haveI : QuasiIso a := relativeAlong_excision k Y O A hcov
  haveI : QuasiIso b := by
    have hb : QuasiIso ((fieldChains k).map (subspaceAlong (𝟙 Y) hA)) :=
      exteriorBall_to_puncture_quasiIso k hp
    haveI : Mono (subspaceIncl Y A) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
    haveI : Mono (subspaceIncl Y ({p.val}ᶜ : Set Y)) :=
      (TopCat.mono_iff_injective _).2 Subtype.val_injective
    apply pairChainMap_quasiIso k _ _ _ hb
    let F := fieldChains k
    change QuasiIso (F.map (𝟙 Y))
    rw [F.map_id]
    infer_instance
  haveI : QuasiIso d := punctureAlong_subspace_quasiIso k Y O isOpen_ball p
  let F := fieldChains k
  let π₀ := cokernel.π (F.map (subspaceIncl X T))
  let π₁ := cokernel.π (F.map (subspaceIncl X ({p}ᶜ : Set X)))
  let π₂ := cokernel.π (F.map (subspaceIncl Y A))
  let π₃ := cokernel.π (F.map (subspaceIncl Y ({p.val}ᶜ : Set Y)))
  have h₀ : π₀ ≫ c = F.map (𝟙 X) ≫ π₁ := cokernel.π_desc _ _ _
  have h₁ : π₁ ≫ d = F.map i ≫ π₃ := punctureAlong_π k i p _
  have h₂ : π₀ ≫ a = F.map i ≫ π₂ := cokernel.π_desc _ _ _
  have h₃ : π₂ ≫ b = F.map (𝟙 Y) ≫ π₃ := cokernel.π_desc _ _ _
  have he : c ≫ d = a ≫ b := by
    apply (cancel_epi π₀).1
    rw [← Category.assoc, ← Category.assoc, h₀, h₂, Category.assoc,
      Category.assoc, h₁, h₃, F.map_id, F.map_id, Category.id_comp,
      Category.id_comp]
  haveI : QuasiIso (c ≫ d) := he ▸ (inferInstance : QuasiIso (a ≫ b))
  exact (quasiIso_iff_comp_right c d).1 inferInstance

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704

noncomputable section

private abbrev quotientAmbientEvaluation (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X) :=
  (ambientToQuotientPresheaf k X B).app (op W)

private theorem quotientAmbientEvaluation_epi (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X) : Epi (quotientAmbientEvaluation k B W) := by
  let f := Functor.whiskerRight (complementInclusion X) (fieldChains k)
  let g := subspaceRelativePresheafMap k X B
  let E := (evaluation (Opens X)ᵒᵖ (ChainComplex (ModuleCat.{u} k) ℕ)).obj (op W)
  have h : Epi (E.map (cokernel.π f ≫ cokernel.π g)) :=
    Functor.map_epi E _
  exact h

set_option maxHeartbeats 850000 in
private theorem quotientAmbientEvaluation_desc (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X)
    {K : ChainComplex (ModuleCat.{u} k) ℕ} (g : (fieldChains k).obj X ⟶ K)
    (hB : (fieldChains k).map (subspaceIncl X B) ≫ g = 0)
    (hW : (fieldChains k).map (subspaceIncl X ((W : Set X)ᶜ)) ≫ g = 0) :
    ∃ d : (quotientPresheafChains k X B).obj (op W) ⟶ K,
      quotientAmbientEvaluation k B W ≫ d = g := by
  let F := fieldChains k
  let E := (evaluation (Opens X)ᵒᵖ (ChainComplex (ModuleCat.{u} k) ℕ)).obj (op W)
  let a := Functor.whiskerRight (complementInclusion X) F
  let b := subspaceRelativePresheafMap k X B
  let t := cokernelComparison a E
  let s := cokernelComparison b E
  have ha : E.map a ≫ g = 0 := hW
  let d₀ := inv t ≫ cokernel.desc (E.map a) g ha
  have hd₀ : (cokernel.π a).app (op W) ≫ d₀ = g := by
    change E.map (cokernel.π a) ≫ d₀ = g
    rw [← π_comp_cokernelComparison a E]
    change (cokernel.π (E.map a) ≫ t) ≫ inv t ≫
      cokernel.desc (E.map a) g ha = g
    rw [Category.assoc, IsIso.hom_inv_id_assoc, cokernel.π_desc]
  let c := Functor.whiskerRight (subspaceComplementInclusion X B) F
  have hc : Epi ((cokernel.π c).app (op W)) := Functor.map_epi E (cokernel.π c)
  have hb : b.app (op W) ≫ d₀ = 0 := by
    apply (cancel_epi ((cokernel.π c).app (op W))).mp
    rw [comp_zero, ← Category.assoc]
    let g₀ := Functor.whiskerRight ((Functor.const (Opens X)ᵒᵖ).map (subspaceIncl X B)) F
    have he : cokernel.π c ≫ b = g₀ ≫ cokernel.π a := cokernel.π_desc c _ _
    have hh : (cokernel.π c).app (op W) ≫ b.app (op W) =
        F.map (subspaceIncl X B) ≫ (cokernel.π a).app (op W) :=
      NatTrans.congr_app he (op W)
    rw [hh, Category.assoc, hd₀]
    exact hB
  refine ⟨inv s ≫ cokernel.desc (b.app (op W)) d₀ hb, ?_⟩
  change (cokernel.π a).app (op W) ≫ (cokernel.π b).app (op W) ≫
    inv s ≫ cokernel.desc (b.app (op W)) d₀ hb = g
  have hs : (cokernel.π b).app (op W) = cokernel.π (b.app (op W)) ≫ s :=
    (π_comp_cokernelComparison b E).symm
  rw [hs]
  simpa [s] using hd₀

set_option maxHeartbeats 650000 in
private theorem quotientPointEvaluation_exists (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X) (y : X) (hyW : y ∈ W) (hyB : y ∉ B) :
    ∃ d : (quotientPresheafChains k X B).obj (op W) ⟶ pointRelativeChains k X y,
      quotientAmbientEvaluation k B W ≫ d =
        cokernel.π ((fieldChains k).map (subspaceIncl X ({y}ᶜ : Set X))) := by
  have hB : B ⊆ ({y}ᶜ : Set X) := by
    intro z hz h
    exact hyB ((mem_singleton_iff.mp h) ▸ hz)
  have hW : ((W : Set X)ᶜ) ⊆ ({y}ᶜ : Set X) := by
    intro z hz h
    exact hz ((mem_singleton_iff.mp h).symm ▸ hyW)
  have hzero (S : Set X) (hS : S ⊆ ({y}ᶜ : Set X)) :
      (fieldChains k).map (subspaceIncl X S) ≫
        cokernel.π ((fieldChains k).map (subspaceIncl X ({y}ᶜ : Set X))) = 0 := by
    let F := fieldChains k
    have hcomp : subspaceMap X hS ≫ subspaceIncl X ({y}ᶜ : Set X) = subspaceIncl X S :=
      TopCat.ext fun _ => rfl
    change F.map (subspaceIncl X S) ≫ cokernel.π (F.map (subspaceIncl X ({y}ᶜ : Set X))) = 0
    rw [← hcomp, F.map_comp, Category.assoc, cokernel.condition, comp_zero]
  exact quotientAmbientEvaluation_desc k B W _ (hzero B hB) (hzero _ hW)

private def quotientPointEvaluation (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X) (y : X) (hyW : y ∈ W) (hyB : y ∉ B) :=
  Classical.choose (quotientPointEvaluation_exists k B W y hyW hyB)

private theorem quotientPointEvaluation_ambient (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (W : Opens X) (y : X) (hyW : y ∈ W) (hyB : y ∉ B) :
    quotientAmbientEvaluation k B W ≫ quotientPointEvaluation k B W y hyW hyB =
      cokernel.π ((fieldChains k).map (subspaceIncl X ({y}ᶜ : Set X))) :=
  Classical.choose_spec (quotientPointEvaluation_exists k B W y hyW hyB)

private theorem quotientPointEvaluation_natural (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) {V W : Opens X} (a : V ⟶ W) (y : X) (hyV : y ∈ V) (hyB : y ∉ B) :
    (quotientPresheafChains k X B).map a.op ≫ quotientPointEvaluation k B V y hyV hyB =
      quotientPointEvaluation k B W y (leOfHom a hyV) hyB := by
  letI := quotientAmbientEvaluation_epi k B W
  apply (cancel_epi (quotientAmbientEvaluation k B W)).1
  rw [← Category.assoc, quotientPointEvaluation_ambient]
  let F := fieldChains k
  let β := ambientToQuotientPresheaf k X B
  have h : F.map (𝟙 X) ≫ β.app (op V) = β.app (op W) ≫
      (quotientPresheafChains k X B).map a.op := β.naturality a.op
  have h₁ : quotientAmbientEvaluation k B V =
      quotientAmbientEvaluation k B W ≫ (quotientPresheafChains k X B).map a.op := by
    calc
      _ = F.map (𝟙 X) ≫ β.app (op V) := by rw [F.map_id, Category.id_comp]
      _ = _ := h
  rw [← h₁, quotientPointEvaluation_ambient]

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Topology
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704

noncomputable section

set_option maxHeartbeats 600000 in
private theorem subspaceRelative_eval_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (U : Set X) (W : Opens X) (h : interior U ∪ interior ((W : Set X)ᶜ) = univ) :
    QuasiIso ((subspaceRelativePresheafMap k X U).app (op W)) := by
  let E := (evaluation (Opens X)ᵒᵖ (ChainComplex (ModuleCat.{u} k) ℕ)).obj (op W)
  let a := Functor.whiskerRight (subspaceComplementInclusion X U) (fieldChains k)
  let b := Functor.whiskerRight (complementInclusion X) (fieldChains k)
  let c := Functor.whiskerRight (subspaceComplementMap X U) (fieldChains k)
  let d := Functor.whiskerRight ((Functor.const (Opens X)ᵒᵖ).map (subspaceIncl X U)) (fieldChains k)
  let w := subspaceComplement_square k X U
  let f := cokernel.map a b c d w
  let g := cokernel.map (a.app (op W)) (b.app (op W)) (c.app (op W)) (d.app (op W))
    (NatTrans.congr_app w (op W))
  haveI : QuasiIso g := relative_excision_of_interior_cover k X U ((W : Set X)ᶜ) h
  have hcomp : g ≫ cokernelComparison b E = cokernelComparison a E ≫ f.app (op W) :=
    cokernel_map_comp_cokernelComparison a E b c d w
  haveI : QuasiIso (cokernelComparison a E ≫ f.app (op W)) :=
    hcomp ▸ (inferInstance : QuasiIso (g ≫ cokernelComparison b E))
  exact (quasiIso_iff_comp_left (cokernelComparison a E) (f.app (op W))).1 inferInstance

set_option maxHeartbeats 600000 in
private theorem subspaceRelative_eval_isZero (k : Type u) [Field k] (X : TopCat.{u})
    (B : Set X) (W : Opens X) (hB : B ⊆ ((W : Set X)ᶜ)) :
    IsZero ((subspaceRelativePresheafChains k X B).obj (op W)) := by
  let E := (evaluation (Opens X)ᵒᵖ (ChainComplex (ModuleCat.{u} k) ℕ)).obj (op W)
  let a := Functor.whiskerRight (subspaceComplementInclusion X B) (fieldChains k)
  let A := B ∩ ((W : Set X)ᶜ)
  let e : A ≃ₜ B := Homeomorph.setCongr (inter_eq_left.mpr hB)
  haveI : IsIso (a.app (op W)) :=
    inferInstanceAs (IsIso ((fieldChains k).map ((TopCat.isoOfHomeo
      (X := TopCat.of A) (Y := TopCat.of B) e).hom)))
  have z : IsZero (cokernel (a.app (op W))) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_epi (cokernel.π (a.app (op W)))).1
    rw [Category.comp_id, comp_zero]
    exact (cancel_epi (a.app (op W))).1 (by rw [cokernel.condition, comp_zero])
  exact z.of_iso (asIso (cokernelComparison a E)).symm

private def interiorQuotientPresheafMap (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) :
    subspaceRelativePresheafChains k X Bᶜ ⟶ quotientPresheafChains k X B :=
  subspaceRelativePresheafMap k X Bᶜ ≫ cokernel.π (subspaceRelativePresheafMap k X B)

set_option maxHeartbeats 600000 in
private theorem interiorQuotientPresheafMap_eval_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (B : Set X) (hB : IsClosed B) (W : Opens X) (hW : closure (W : Set X) ⊆ Bᶜ) :
    QuasiIso ((interiorQuotientPresheafMap k X B).app (op W)) := by
  let E := (evaluation (Opens X)ᵒᵖ (ChainComplex (ModuleCat.{u} k) ℕ)).obj (op W)
  let f := subspaceRelativePresheafMap k X B
  have hBW : B ⊆ ((W : Set X)ᶜ) := fun x hxB hxW => hW (subset_closure hxW) hxB
  have hz : IsZero ((subspaceRelativePresheafChains k X B).obj (op W)) :=
    subspaceRelative_eval_isZero k X B W hBW
  let c := CokernelCofork.ofπ (cokernel.π (f.app (op W))) (cokernel.condition (f.app (op W)))
  haveI : IsIso (cokernel.π (f.app (op W))) := by
    have H : IsIso c.π := CokernelCofork.IsColimit.isIso_π c
      (cokernelIsCokernel (f.app (op W))) (hz.eq_of_src _ _)
    exact H
  have hπ : cokernel.π (f.app (op W)) ≫ cokernelComparison f E = (cokernel.π f).app (op W) :=
    π_comp_cokernelComparison f E
  haveI : IsIso ((cokernel.π f).app (op W)) :=
    hπ ▸ (inferInstance : IsIso (cokernel.π (f.app (op W)) ≫ cokernelComparison f E))
  have hcover : interior (Bᶜ : Set X) ∪ interior ((W : Set X)ᶜ) = univ := by
    rw [hB.isOpen_compl.interior_eq, interior_compl]
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ closure (W : Set X)
    · exact Or.inl (hW hx)
    · exact Or.inr hx
  haveI : QuasiIso ((subspaceRelativePresheafMap k X Bᶜ).app (op W)) :=
    subspaceRelative_eval_quasiIso k X _ W hcover
  exact inferInstanceAs (QuasiIso ((subspaceRelativePresheafMap k X Bᶜ).app (op W) ≫
    (cokernel.π f).app (op W)))

private theorem interiorQuotientPresheafMap_stalk_isIso (k : Type u) [Field k]
    (X : TopCat.{u}) [RegularSpace X] (B : Set X) (hB : IsClosed B)
    (n : ℕ) (x : X) (hx : x ∈ Bᶜ) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      (Functor.whiskerRight (interiorQuotientPresheafMap k X B) (homologyFunctor _ _ n))) := by
  apply stalk_isIso_of_cofinal_isIso
  intro V hxV
  have hxN : (V : Set X) ∩ Bᶜ ∈ 𝓝 x :=
    (V.isOpen.inter hB.isOpen_compl).mem_nhds ⟨hxV, hx⟩
  obtain ⟨C, hxC, hC, hCV⟩ := exists_mem_nhds_isClosed_subset hxN
  let W := interior C
  have hWO : IsOpen W := isOpen_interior
  have hxW : x ∈ W := mem_interior_iff_mem_nhds.mpr hxC
  have hcl : closure W ⊆ (V : Set X) ∩ Bᶜ := (closure_minimal interior_subset hC).trans hCV
  refine ⟨⟨W, hWO⟩, subset_closure.trans (hcl.trans inter_subset_left), hxW, ?_⟩
  haveI := interiorQuotientPresheafMap_eval_quasiIso k X B hB ⟨W, hWO⟩
    (hcl.trans inter_subset_right)
  exact inferInstanceAs (IsIso (homologyMap ((interiorQuotientPresheafMap k X B).app (op ⟨W, hWO⟩)) n))

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open AlgebraicTopology HomologicalComplex
open scoped Simplicial Topology

noncomputable section

private abbrev pointSpace := TopCat.of (PUnit.{u+1})

private abbrev pointCochains (k : Type u) [Field k] :=
  (chainDual k).obj (op ((fieldChains k).obj (pointSpace.{u})))

private abbrev pointProjection (X : TopCat.{u}) : X ⟶ pointSpace.{u} :=
  TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

private abbrev constantCochains (k : Type u) [Field k] (X : TopCat.{u}) :=
  ((Functor.const (Opens X)ᵒᵖ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (pointCochains k)

private def pointCochainsToPresheaf (k : Type u) [Field k] (X : TopCat.{u}) :
    constantCochains k X ⟶ presheafCochains k X where
  f n :=
    { app := fun V => ((chainDual k).map
          ((fieldChains k).map (pointProjection ((openSubspaces X).obj V.unop))).op).f n
      naturality := by
        intro V W f
        let C := ModuleCat.{u} k
        let F := fieldChains k
        let G := chainDual k
        let g := (openSubspaces X).map f.unop
        let p := pointProjection ((openSubspaces X).obj V.unop)
        let q := pointProjection ((openSubspaces X).obj W.unop)
        change 𝟙 ((pointCochains k).X n) ≫ (G.map (F.map q).op).f n =
          (G.map (F.map p).op).f n ≫ (G.map (F.map g).op).f n
        rw [Category.id_comp, ← HomologicalComplex.comp_f, ← G.map_comp,
          ← op_comp, ← F.map_comp]
        rfl }
  comm' n m _ := by
    apply NatTrans.ext
    funext V
    exact ((chainDual k).map
      ((fieldChains k).map (pointProjection ((openSubspaces X).obj V.unop))).op).comm n m

private def pointCochainsToSheaves (k : Type u) [Field k] (X : TopCat.{u}) :
    (((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (pointCochains k)) ⟶ sheafCochains k X :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (pointCochainsToPresheaf k X)

private def pointCochainsComparison (k : Type u) [Field k] :
    (CochainComplex.single₀ (ModuleCat.{u} k)).obj ((pointCochains k).X 0) ⟶
      pointCochains k := by
  let P := (fieldChains k).obj (pointSpace.{u})
  let R := ModuleCat.of k k
  let L := ChainComplex.alternatingConst.obj R
  let e := pointChainsIso k pointSpace.{u}
  have hd : P.d 1 0 = 0 := by
    apply (cancel_mono (e.hom.f 0)).1
    rw [← e.hom.comm 1 0, show L.d 1 0 = 0 from rfl, comp_zero, zero_comp]
  refine (CochainComplex.fromSingle₀Equiv (pointCochains k) ((pointCochains k).X 0)).symm
    ⟨𝟙 _, ?_⟩
  rw [Category.id_comp]
  change (fieldDual k).map (P.d 1 0).op = 0
  rw [hd, op_zero, Functor.map_zero]

private theorem pointCochainsComparison_quasiIso (k : Type u) [Field k] :
    QuasiIso (pointCochainsComparison k) := by
  let P := (fieldChains k).obj (pointSpace.{u})
  let A := pointCochains k
  let f := pointCochainsComparison k
  let R := (CochainComplex.single₀ (ModuleCat.{u} k)).obj (A.X 0)
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    have he : IsIso (f.f 0) := by
      change IsIso ((pointCochainsComparison k).f 0)
      unfold pointCochainsComparison
      rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      exact (Iso.refl ((pointCochains k).X 0)).isIso_hom
    have h0 : R.d 0 1 = 0 := by simp [R] <;> rfl
    have hd : A.d 0 1 = 0 := by
      apply (cancel_epi (f.f 0)).1
      rw [f.comm, h0, zero_comp, comp_zero]
    rw [quasiIsoAt_iff' f 0 0 1 (by simp) (by simp)]
    let S := shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.up ℕ) 0 0 1
    refine (ShortComplex.quasiIso_iff_of_zeros (S.map f)
      (R.shape 0 0 (by simp)) h0 (A.shape 0 0 (by simp))).2 ⟨?_, ?_⟩
    · apply (ShortComplex.exact_iff_epi _ hd).2
      change Epi (f.f 0)
      infer_instance
    · exact inferInstanceAs (Mono (f.f 0))
  | succ n =>
    have h := (P.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).mp
      (contractible_chains_exact k pointSpace (n + 1) (by omega))
    have h' := (ShortComplex.exact_op_iff _).2 h
    letI := fieldDual_preservesHomology k
    have hA : A.ExactAt (n + 1) :=
      (A.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).mpr (h'.map (fieldDual k))
    have hR : R.ExactAt (n + 1) :=
      ExactAt.of_isZero (isZero_single_obj_X (ComplexShape.up ℕ) 0 _ (n + 1) (by omega))
    exact (quasiIsoAt_iff_exactAt f (n + 1) hR).2 hA

private theorem pointCochainsToPresheaf_eval_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (V : Opens X) [ContractibleSpace V] :
    QuasiIso ((((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (pointCochainsToPresheaf k X)) := by
  let f := pointProjection ((openSubspaces X).obj V)
  haveI : QuasiIso ((fieldChains k).map f) :=
    chain_quasiIso_of_contractible (ModuleCat.of k k) f
  exact chainDual_quasiIso k ((fieldChains k).map f)

private theorem pointCochainsToSheaves_quasiIso_aux (k : Type u) [Field k] (X : TopCat.{u})
    (h : ∀ x : X, ∀ q : ℕ,
      IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        (homologyMap (pointCochainsToPresheaf k X) q))) :
    QuasiIso (pointCochainsToSheaves k X) := by
  let E := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  haveI : PreservesFiniteLimits E := by dsimp [E]; infer_instance
  haveI : E.PreservesHomology := by dsimp [E]; infer_instance
  let f := pointCochainsToPresheaf k X
  change QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f)
  rw [quasiIso_iff]
  intro q
  have H : IsIso (E.map (homologyMap f q)) := sheafify_isIso_of_stalkwise_iso k _ (fun x => h x q)
  let S := shortComplexFunctor (X.Presheaf (ModuleCat.{u} k)) (ComplexShape.up ℕ) q
  let a := S.map f
  rw [quasiIsoAt_iff]
  change ShortComplex.QuasiIso (E.mapShortComplex.map a)
  let e := (S.obj (constantCochains k X)).mapHomologyIso E
  let e' := (S.obj (presheafCochains k X)).mapHomologyIso E
  let a' : (S.obj (constantCochains k X)).map E ⟶ (S.obj (presheafCochains k X)).map E :=
    E.mapShortComplex.map a
  let g := ShortComplex.homologyMap a'
  have w : g ≫ e'.hom = e.hom ≫ E.map (homologyMap f q) :=
    ShortComplex.mapHomologyIso_hom_naturality a E
  let v := e ≪≫ @asIso _ _ _ _ (E.map (homologyMap f q)) H
  let t := v ≪≫ e'.symm
  have ht : g = t.hom := by
    change g = (e.hom ≫ E.map (homologyMap f q)) ≫ e'.inv
    exact (Iso.eq_comp_inv _).2 w
  have hg : IsIso g := ht.symm ▸ t.isIso_hom
  change ShortComplex.QuasiIso a'
  exact ⟨hg⟩

private abbrev constantPointSheaf (k : Type u) [Field k] (X : TopCat.{u}) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj ((pointCochains k).X 0)

private def constantPointAugmentation (k : Type u) [Field k] (X : TopCat.{u}) :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat.{u} k))).obj (constantPointSheaf k X) ⟶
      sheafCochains k X := by
  let E := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  let a := pointCochainsComparison k
  let R := (pointCochains k).X 0
  exact ((singleMapHomologicalComplex E (ComplexShape.up ℕ) 0).app R).inv ≫
    (E.mapHomologicalComplex (ComplexShape.up ℕ)).map a ≫ pointCochainsToSheaves k X

private theorem constantPointAugmentation_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (h : QuasiIso (pointCochainsToSheaves k X)) :
    QuasiIso (constantPointAugmentation k X) := by
  let C := ModuleCat.{u} k
  let E := constantSheaf (Opens.grothendieckTopology X) C
  let a := pointCochainsComparison k
  let R := (pointCochains k).X 0
  haveI : QuasiIso a := pointCochainsComparison_quasiIso k
  haveI : E.PreservesHomology := by
    let T := (Functor.const (Opens X)ᵒᵖ : C ⥤ (Opens X)ᵒᵖ ⥤ C)
    haveI : PreservesFiniteLimits T := ⟨fun J _ _ => preservesLimitsOfShape_of_evaluation T J (fun V => by
      let e := Functor.constCompEvaluationObj C V
      exact preservesLimitsOfShape_of_natIso e.symm)⟩
    haveI : PreservesFiniteColimits T := ⟨fun J _ _ => preservesColimitsOfShape_of_evaluation T J (fun V => by
      let e := Functor.constCompEvaluationObj C V
      exact preservesColimitsOfShape_of_natIso e.symm)⟩
    let S := presheafToSheaf (Opens.grothendieckTopology X) C
    letI : PreservesFiniteLimits S := by dsimp [S]; infer_instance
    letI : PreservesFiniteColimits S := by dsimp [S]; infer_instance
    letI : PreservesFiniteLimits (T ⋙ S) := comp_preservesFiniteLimits _ _
    letI : PreservesFiniteColimits (T ⋙ S) := comp_preservesFiniteColimits _ _
    change (T ⋙ S).PreservesHomology
    infer_instance
  haveI : QuasiIso (pointCochainsToSheaves k X) := h
  change QuasiIso (((singleMapHomologicalComplex E (ComplexShape.up ℕ) 0).app R).inv ≫
    (E.mapHomologicalComplex (ComplexShape.up ℕ)).map a ≫ pointCochainsToSheaves k X)
  infer_instance

private def pointCochainsZeroIso (k : Type u) [Field k] :
    (pointCochains k).X 0 ≅ ModuleCat.of k k := by
  let P := (fieldChains k).obj (pointSpace.{u})
  let R := ModuleCat.of k k
  let e := pointChainsIso k pointSpace.{u}
  let e₀ : P.X 0 ≅ R := (HomologicalComplex.eval _ _ 0).mapIso e
  change (fieldDual k).obj (op (P.X 0)) ≅ R
  refine (fieldDual k).mapIso e₀.op.symm ≪≫ ?_
  let f : (R ⟶ R) ≃ₗ[k] k :=
    { toFun := fun g => g 1
      invFun := fun a => ModuleCat.ofHom (LinearMap.id.smulRight a)
      left_inv := fun g => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change a • g 1 = g a
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun a => one_smul k a
      map_add' := fun g h => rfl
      map_smul' := fun a g => rfl }
  exact f.toModuleIso

private theorem pointCochainsToSheaves_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W) :
    QuasiIso (pointCochainsToSheaves k X) := by
  apply pointCochainsToSheaves_quasiIso_aux
  intro x q
  apply stalk_isIso_of_cofinal_isIso
  intro V hx
  obtain ⟨W, hWV, hxW, hW⟩ := hX x V hx
  refine ⟨W, hWV, hxW, ?_⟩
  let E := (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op W)
  letI : E.Additive := ⟨fun {A B} a b => rfl⟩
  letI : PreservesFiniteLimits E := by dsimp [E]; infer_instance
  letI : PreservesFiniteColimits E := by dsimp [E]; infer_instance
  letI : E.PreservesHomology := inferInstance
  let f := pointCochainsToPresheaf k X
  let S := shortComplexFunctor (X.Presheaf (ModuleCat.{u} k)) (ComplexShape.up ℕ) q
  let a := S.map f
  let e := (S.obj (constantCochains k X)).mapHomologyIso E
  let e' := (S.obj (presheafCochains k X)).mapHomologyIso E
  let a' : (S.obj (constantCochains k X)).map E ⟶ (S.obj (presheafCochains k X)).map E :=
    E.mapShortComplex.map a
  let g := ShortComplex.homologyMap a'
  letI : ContractibleSpace W := hW
  haveI : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f) :=
    pointCochainsToPresheaf_eval_quasiIso k X W
  have hg : IsIso g := by
    change IsIso (homologyMap ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map f) q)
    infer_instance
  have eqn : g ≫ e'.hom = e.hom ≫ E.map (homologyMap f q) :=
    ShortComplex.mapHomologyIso_hom_naturality a E
  let v := (@asIso _ _ _ _ g hg) ≪≫ e'
  letI : IsIso e.hom := e.isIso_hom
  letI : IsIso (e.hom ≫ E.map (homologyMap f q)) := eqn.symm ▸ v.isIso_hom
  exact IsIso.of_isIso_comp_left e.hom (E.map (homologyMap f q))

private def constantSingularCochainsAugmentation (k : Type u) [Field k] (X : TopCat.{u})
    (F : X.Sheaf (ModuleCat.{u} k))
    (e : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅ F) :
    (CochainComplex.single₀ _).obj F ⟶ sheafCochains k X :=
  ((CochainComplex.single₀ _).mapIso
    (((constantSheaf _ _).mapIso (pointCochainsZeroIso k)) ≪≫ e)).inv ≫
    constantPointAugmentation k X

private theorem constantSingularCochainsAugmentation_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (F : X.Sheaf (ModuleCat.{u} k))
    (e : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅ F)
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W) :
    QuasiIso (constantSingularCochainsAugmentation k X F e) := by
  haveI : QuasiIso (constantPointAugmentation k X) := constantPointAugmentation_quasiIso k X (pointCochainsToSheaves_quasiIso k X hX)
  let t := ((CochainComplex.single₀ (X.Sheaf (ModuleCat.{u} k))).mapIso
    (((constantSheaf _ _).mapIso (pointCochainsZeroIso k)) ≪≫ e))
  haveI : IsIso t.inv := t.isIso_inv
  exact quasiIso_comp t.inv (constantPointAugmentation k X)

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open AlgebraicTopology HomologicalComplex

noncomputable section
private theorem openSubsetEmbedding {X : TopCat.{u}} (V : Opens X) :
    Topology.IsOpenEmbedding (subspaceIncl X (V : Set X)) :=
  V.isOpen.isOpenEmbedding_subtypeVal

private abbrev restrictModuleSheaf (k : Type u) [Field k] {X : TopCat.{u}} (V : Opens X) :=
  (openSubsetEmbedding V).sheafPullback (ModuleCat.{u} k)

private theorem restrictModuleSheaf_isFlasque (k : Type u) [Field k] {X : TopCat.{u}}
    (V : Opens X) (F : X.Sheaf (ModuleCat.{u} k)) (hF : F.IsFlasque) :
    ((restrictModuleSheaf k V).obj F).IsFlasque := by
  constructor
  intro W U f
  exact hF.epi _

private def restrictModuleSheaf_evalTop (k : Type u) [Field k] {X : TopCat.{u}} (V : Opens X) :
    restrictModuleSheaf k V ⋙ sheafEvaluation k (TopCat.of (V : Set X)) ⊤ ≅
      sheafEvaluation k X V := by
  let e : (openSubsetEmbedding V).functor.obj ⊤ = V := by
    ext x
    change x ∈ (Subtype.val : V → X) '' (Set.univ : Set V) ↔ x ∈ V
    rw [image_univ, Subtype.range_val]
    rfl
  refine NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (congrArg op e))) ?_
  intro F G a
  exact (a.hom.naturality (eqToHom (congrArg op e))).symm

private theorem restrictedResolution_exact (k : Type u) [Field k] {X : TopCat.{u}}
    (V : Opens X) (F : X.Sheaf (ModuleCat.{u} k)) (I : InjectiveResolution F)
    [RegularSpace V] [ContractibleSpace V]
    (hpar : ∀ W : Opens V, ParacompactSpace W)
    (hV : ∀ (x : V) (W : Opens V), x ∈ W →
      ∃ A : Opens V, A ≤ W ∧ x ∈ A ∧ ContractibleSpace A)
    (e : (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅
      (restrictModuleSheaf k V).obj F)
    (q : ℕ) (hq : 0 < q) :
    (sheafSectionsCochain I.cocomplex V).ExactAt q := by
  let Y := TopCat.of (V : Set X)
  let C := ModuleCat.{u} k
  let L := restrictModuleSheaf k V
  let P := TopCat.Sheaf.pullback C (subspaceIncl X (V : Set X))
  let t : P ≅ L := (openSubsetEmbedding V).sheafPullbackIso C
  letI : PreservesFiniteLimits P := sheafPullback_preservesFiniteLimits k _
  letI : PreservesFiniteLimits L := preservesFiniteLimits_of_natIso t
  letI : PreservesFiniteColimits L := preservesFiniteColimits_of_natIso t
  haveI : L.PreservesHomology := inferInstance
  letI : L.Additive := ⟨fun {A B} f g => rfl⟩
  let S := ComplexShape.up ℕ
  let A := (L.mapHomologicalComplex S).obj I.cocomplex
  let a : (CochainComplex.single₀ _).obj (L.obj F) ⟶ A :=
    ((singleMapHomologicalComplex L S 0).app F).inv ≫
      (L.mapHomologicalComplex S).map I.ι
  haveI : QuasiIso a := by dsimp [a]; infer_instance
  let J := injectiveResolution (L.obj F)
  obtain ⟨f, _, hf⟩ := exists_quasiIso_to_injectiveResolution a J
  have hAf : ∀ n, (A.X n).IsFlasque := fun n => by
    exact restrictModuleSheaf_isFlasque k V (I.cocomplex.X n)
      (@injective_isFlasque k _ X (I.cocomplex.X n) (I.injective n))
  have hJf : ∀ n, (J.cocomplex.X n).IsFlasque := fun n => by
    exact @injective_isFlasque k _ Y (J.cocomplex.X n) (J.injective n)
  let b := constantSingularCochainsAugmentation k Y (L.obj F) e
  haveI : QuasiIso b := constantSingularCochainsAugmentation_quasiIso k Y (L.obj F) e hV
  obtain ⟨g, _, hg⟩ := exists_quasiIso_to_injectiveResolution b J
  let T := sheafEvaluation k Y ⊤
  letI : T.Additive := ⟨fun {A B} f g => rfl⟩
  let E := T.mapHomologicalComplex S
  haveI : QuasiIso (E.map f) := flasque_quasiIso_sections_nat f hf hAf hJf ⊤
  haveI : QuasiIso (E.map g) := flasque_quasiIso_sections_nat g hg
    (sheafCochains_flasque hpar k) hJf ⊤
  haveI : ParacompactSpace (⊤ : Opens Y) := hpar ⊤
  let htop : (⊤ : Opens Y) ≃ₜ Y := Homeomorph.Set.univ Y
  letI : ContractibleSpace (⊤ : Opens Y) := htop.contractibleSpace
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hG : (E.obj (sheafCochains k Y)).ExactAt (n + 1) :=
    sheafCochains_sections_exact ⊤ k n
  have hJ := (exactAt_iff_of_quasiIsoAt (E.map g) _).1 hG
  have hA := (exactAt_iff_of_quasiIsoAt (E.map f) _).2 hJ
  let R := sheafEvaluation k X V
  letI : R.Additive := ⟨fun {A B} f g => rfl⟩
  let r := restrictModuleSheaf_evalTop k V
  let c := (Functor.mapHomologicalComplexCompIso r S).app I.cocomplex
  exact hA.of_iso c

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open AlgebraicTopology HomologicalComplex

noncomputable section

private theorem smul_section_bijective_of_germs (k : Type u) [Field k] {X : TopCat.{u}}
    (F : X.Sheaf (ModuleCat.{u} k)) (V : Opens X) [ConnectedSpace V]
    (P : X.Presheaf (ModuleCat.{u} k)) (e : P = F.obj)
    (s : P.obj (op V))
    (hs : ∀ y : V, Function.Bijective (fun a : k => a • P.germ V y.val y.property s)) :
    Function.Bijective (fun a : k => a • s) := by
  subst P
  let P : X.Presheaf (ModuleCat.{u} k) := F.obj
  change Function.Bijective (fun a : k => a • s)
  classical
  let y₀ : V := Classical.choice inferInstance
  constructor
  · intro a b h
    apply (hs y₀).injective
    simpa only [map_smul] using congrArg (P.germ V y₀.val y₀.property) h
  · intro t
    choose a ha using fun y : V => (hs y).surjective (P.germ V y.val y.property t)
    have hloc : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_exists_open a).2
      intro y
      have hyt : P.germ V y.val y.property (a y • s) =
          P.germ V y.val y.property t := (map_smul _ _ _).trans (ha y)
      obtain ⟨W, hyW, i, j, he⟩ := P.germ_eq y.val y.property y.property (a y • s) t hyt
      have hij : j = i := Subsingleton.elim _ _
      subst j
      refine ⟨Subtype.val ⁻¹' (W : Set X), W.isOpen.preimage continuous_subtype_val, hyW, ?_⟩
      intro z hz
      have he' := congrArg (P.germ W z.val hz) he
      rw [P.germ_res_apply, P.germ_res_apply, map_smul] at he'
      exact (hs z).injective ((ha z).trans he'.symm)
    refine ⟨a y₀, ?_⟩
    apply TopCat.Presheaf.section_ext F V
    intro y hy
    let z : V := ⟨y, hy⟩
    have hz : a y₀ = a z := hloc.apply_eq_of_preconnectedSpace _ _
    rw [map_smul]
    exact hz.symm ▸ ha z

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open AlgebraicGeometry AlgebraicTopology HomologicalComplex OMA.S_mo_314704

noncomputable section

private theorem smul_bijective_of_rank_one (k : Type u) [Field k] {N : ModuleCat.{u} k}
    (e : N ≅ ModuleCat.of k k) (s : N) (hs : s ≠ 0) :
    Function.Bijective (fun a : k => a • s) := by
  have he : Function.Bijective e.hom := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hne : e.hom s ≠ 0 := fun h => hs (he.injective (h.trans (map_zero _).symm))
  constructor
  · intro a b h
    apply mul_right_cancel₀ hne
    simpa only [map_smul, smul_eq_mul] using congrArg (fun t : N => e.hom t) h
  · intro t
    refine ⟨e.hom t / e.hom s, he.injective ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

private theorem pushforward_germ_ne_zero (k : Type u) [Field k] {U X : TopCat.{u}}
    (i : U ⟶ X) (hi : Topology.IsInducing i) (F : U.Presheaf (ModuleCat.{u} k))
    (W : Opens X) (y : U) (hy : i y ∈ W) (s : F.obj (op ((Opens.map i).obj W)))
    (hs : ((TopCat.Presheaf.pushforward (ModuleCat.{u} k) i).obj F).germ W (i y) hy s ≠ 0) :
    F.germ ((Opens.map i).obj W) y hy s ≠ 0 := by
  let g := TopCat.Presheaf.stalkPushforward (ModuleCat.{u} k) i F y
  haveI : IsIso g := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _ hi F y
  have hinj := (ConcreteCategory.isIso_iff_bijective g).1 inferInstance |>.1
  intro h
  apply hs
  apply hinj
  rw [map_zero]
  exact (ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{u} k) i F W y hy) s).trans h

private theorem restrict_open_top_germ_bijective (k : Type u) [Field k] {X : TopCat.{u}}
    (F : X.Presheaf (ModuleCat.{u} k)) (V : Opens X) (s : F.obj (op V)) (y : V)
    (h : Function.Bijective (fun a : k => a • F.germ V y.val y.property s)) :
    let i := subspaceIncl X (V : Set X)
    let hi : Topology.IsOpenEmbedding i := V.isOpen.isOpenEmbedding_subtypeVal
    let G := hi.functor.op ⋙ F
    let eq : hi.functor.obj ⊤ = V := by
      ext x
      change x ∈ (Subtype.val : V → X) '' (univ : Set V) ↔ x ∈ V
      rw [image_univ, Subtype.range_val]
      rfl
    Function.Bijective (fun a : k => a • TopCat.Presheaf.germ G ⊤ y (by simp)
      (F.map (eqToHom (congrArg op eq.symm)) s)) := by
  dsimp only
  let i := subspaceIncl X (V : Set X)
  let hi : Topology.IsOpenEmbedding i := V.isOpen.isOpenEmbedding_subtypeVal
  let Y : PresheafedSpace (ModuleCat.{u} k) := ⟨X, F⟩
  let e := PresheafedSpace.restrictStalkIso Y hi y
  let P : (TopCat.of (V : Set X)).Presheaf (ModuleCat.{u} k) := hi.functor.op ⋙ F
  let eq : hi.functor.obj ⊤ = V := by
    ext x
    change x ∈ (Subtype.val : V → X) '' (univ : Set V) ↔ x ∈ V
    rw [image_univ, Subtype.range_val]
    rfl
  let g := F.map (eqToHom (congrArg op eq.symm))
  let t := P.germ ⊤ y (by simp) (g s)
  change Function.Bijective (fun a : k => a • t)
  let j : hi.functor.obj ⊤ ⟶ V := eqToHom eq
  have hj : g = F.map j.op := by
    exact F.congr_map (Subsingleton.elim _ _)
  have ht : e.hom t = F.germ V y.val y.property s := by
    have w := ConcreteCategory.congr_hom
      (PresheafedSpace.restrictStalkIso_hom_eq_germ Y hi ⊤ y (by simp)) (g s)
    change e.hom t = F.germ (hi.functor.obj ⊤) y.val _ (g s) at w
    exact w.trans ((congrArg (fun g' => F.germ (hi.functor.obj ⊤) y.val _ (g' s)) hj).trans
      (F.germ_res_apply j y.val (show y.val ∈ hi.functor.obj ⊤ from ⟨y, by simp, rfl⟩) s))
  have he : Function.Bijective e.hom := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  apply (Function.Bijective.of_comp_iff' he _).1
  change Function.Bijective (fun a : k => e.hom (a • t))
  have hv (a : k) : e.hom (a • t) = a • F.germ V y.val y.property s :=
    (e.hom.hom.map_smul a t).trans (congrArg (fun u => a • u) ht)
  simpa only [hv] using h

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704

noncomputable section

private abbrev quotientHomologyPresheaf (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) (n : ℕ) :=
  quotientPresheafChains k X B ⋙ homologyFunctor _ _ n

private abbrev quotientHomologySheaf (k : Type u) [Field k] (X : TopCat.{u}) (B : Set X) (n : ℕ) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
    (quotientHomologyPresheaf k X B n)

private def quotientPointCocone (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (n : ℕ) (y : X) (hy : y ∉ B) :
    Cocone ((OpenNhds.inclusion y).op ⋙ quotientHomologyPresheaf k X B n) where
  pt := (pointRelativeChains k X y).homology n
  ι :=
    { app := fun W => homologyMap (quotientPointEvaluation k B W.unop.1 y W.unop.2 hy) n
      naturality := by
        intro A D f
        let d : D.unop.1 ⟶ A.unop.1 := (OpenNhds.inclusion y).map f.unop
        change homologyMap ((quotientPresheafChains k X B).map d.op) n ≫
          homologyMap (quotientPointEvaluation k B D.unop.1 y D.unop.2 hy) n =
          homologyMap (quotientPointEvaluation k B A.unop.1 y A.unop.2 hy) n ≫ 𝟙 _
        rw [Category.comp_id, ← homologyMap_comp, quotientPointEvaluation_natural] }

private def quotientPointDetection (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (n : ℕ) (y : X) (hy : y ∉ B) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).obj
        (quotientHomologyPresheaf k X B n) ⟶ (pointRelativeChains k X y).homology n :=
  colimit.desc _ (quotientPointCocone k B n y hy)

private theorem quotientPointDetection_germ (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (n : ℕ) (W : Opens X) (y : X) (hyW : y ∈ W) (hyB : y ∉ B) :
    TopCat.Presheaf.germ (quotientHomologyPresheaf k X B n) W y hyW ≫ quotientPointDetection k B n y hyB =
      homologyMap (quotientPointEvaluation k B W y hyW hyB) n :=
  colimit.ι_desc (quotientPointCocone k B n y hyB) (op ⟨W, hyW⟩)

private theorem quotient_germ_ne_zero (k : Type u) [Field k] {X : TopCat.{u}}
    (B : Set X) (n : ℕ) (W : Opens X) (y : X) (hyW : y ∈ W) (hyB : y ∉ B)
    (s : (quotientHomologyPresheaf k X B n).obj (op W))
    (hs : homologyMap (quotientPointEvaluation k B W y hyW hyB) n s ≠ 0) :
    TopCat.Presheaf.germ (quotientHomologySheaf k X B n).obj W y hyW
      ((toSheafify (Opens.grothendieckTopology X)
        (quotientHomologyPresheaf k X B n)).app (op W) s) ≠ 0 := by
  let P : X.Presheaf (ModuleCat.{u} k) := quotientHomologyPresheaf k X B n
  let η := toSheafify (Opens.grothendieckTopology X) P
  let T := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y
  haveI : IsIso (T.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y _ P
  intro h
  apply hs
  have hz : T.map η (P.germ W y hyW s) = 0 := by
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact h
  have h0 := ((ConcreteCategory.isIso_iff_bijective (T.map η)).1 inferInstance).injective (hz.trans (map_zero _).symm)
  have he := ConcreteCategory.congr_hom (quotientPointDetection_germ k B n W y hyW hyB) s
  refine he.symm.trans ?_
  change quotientPointDetection k B n y hyB (P.germ W y hyW s) = 0
  rw [h0, map_zero]

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704

noncomputable section

set_option maxHeartbeats 750000 in
private def interiorQuotientRestrictionIso (k : Type u) [Field k] (X : TopCat.{u}) [RegularSpace X]
    (B : Set X) (hB : IsClosed B) (n : ℕ) :
    let C := ModuleCat.{u} k
    let P := TopCat.Sheaf.pullback C (subspaceIncl X Bᶜ)
    P.obj ((presheafToSheaf (Opens.grothendieckTopology X) C).obj
      (quotientPresheafChains k X B ⋙ homologyFunctor _ _ n)) ≅
      orientationSheaf k (TopCat.of (Bᶜ : Set X)) n := by
  let C := ModuleCat.{u} k
  let U := TopCat.of (Bᶜ : Set X)
  let i := subspaceIncl X Bᶜ
  let P := TopCat.Sheaf.pullback C i
  let S := presheafToSheaf (Opens.grothendieckTopology X) C
  let H := homologyFunctor C (ComplexShape.down ℕ) n
  let a := Functor.whiskerRight (interiorQuotientPresheafMap k X B) H
  let e : subspaceRelativePresheafChains k X Bᶜ ⋙ H ≅
    (TopCat.Presheaf.pushforward C i).obj (relativePresheafChains k U ⋙ H) :=
    Functor.isoWhiskerRight (subspacePresheafChainsPushforwardIso k X Bᶜ) H
  haveI : IsIso (P.map (S.map a)) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
    intro x
    let A := sheafStalk k (i x)
    let F := TopCat.Presheaf.stalkFunctor C (i x)
    let R := TopCat.Sheaf.forget C X
    let η := (sheafificationAdjunction (Opens.grothendieckTopology X) C).unit
    let t := Functor.whiskerRight η F
    haveI : ∀ K, IsIso (t.app K) := fun K =>
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (i x) C K
    haveI : IsIso t := NatIso.isIso_of_isIso_app t
    have ht : IsIso ((S ⋙ A).map a) := by
      apply (NatIso.isIso_map_iff (asIso t) a).1
      exact interiorQuotientPresheafMap_stalk_isIso k X B hB n x.val x.property
    exact (NatIso.isIso_map_iff (sheafPullbackStalkIso k i x) (S.map a)).1 ht
  exact (asIso (P.map (S.map a))).symm ≪≫ P.mapIso (S.mapIso e) ≪≫
    pullbackSheafifyPushforwardIso k i Topology.IsInducing.subtypeVal _

private def interiorQuotientToPushforward (k : Type u) [Field k] (X : TopCat.{u}) [RegularSpace X]
    (B : Set X) (hB : IsClosed B) (n : ℕ) :
    let C := ModuleCat.{u} k
    (presheafToSheaf (Opens.grothendieckTopology X) C).obj
      (quotientPresheafChains k X B ⋙ homologyFunctor _ _ n) ⟶
      (TopCat.Sheaf.pushforward C (subspaceIncl X Bᶜ)).obj
        (orientationSheaf k (TopCat.of (Bᶜ : Set X)) n) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction _ (subspaceIncl X Bᶜ)).homEquiv _ _
    (interiorQuotientRestrictionIso k X B hB n).hom

set_option maxHeartbeats 2200000 in
private theorem interiorQuotientToPushforward_stalk_isIso
    (k : Type u) [Field k] (X : TopCat.{u}) [RegularSpace X]
    (B : Set X) (hB : IsClosed B) (n : ℕ) (x : TopCat.of (Bᶜ : Set X)) :
    IsIso ((sheafStalk k x.val).map (interiorQuotientToPushforward k X B hB n)) := by
  let C := ModuleCat.{u} k
  let U := TopCat.of (Bᶜ : Set X)
  let i := subspaceIncl X Bᶜ
  let P := TopCat.Sheaf.pullback C i
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction C i
  let F := orientationSheaf k U n
  let e := interiorQuotientRestrictionIso k X B hB n
  let t := interiorQuotientToPushforward k X B hB n
  have ht : P.map t ≫ A.counit.app F = e.hom := by
    have h := A.homEquiv_counit (g := t)
    rw [← h]
    exact (A.homEquiv _ _).symm_apply_apply e.hom
  letI : IsIso (P.map t ≫ A.counit.app F) := ht.symm ▸ e.isIso_hom
  haveI : IsIso (P.map t) := by
    let J := Opens.grothendieckTopology X
    let K := Opens.grothendieckTopology U
    letI : (Opens.map i).IsContinuous J K := Functor.isContinuous_of_coverPreserving
      (compatiblePreserving_opens_map i)
      (coverPreserving_opens_map i)
    let L := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map i) C J K
    let R : U.Presheaf C := F.obj
    let S := presheafToSheaf K C
    let ε := (TopCat.Presheaf.pullbackPushforwardAdjunction C i).counit.app R
    haveI : IsIso (S.map ε) := sheafify_isIso_of_stalkwise_iso k ε
      (pullbackPresheaf_counit_stalk_isIso k i Topology.IsInducing.subtypeVal R)
    have hL : L.counit.app F = S.map ε ≫ (sheafificationAdjunction K C).counit.app F := by
      let A₀ := ((Opens.map i).op.lanAdjunction C).comp (sheafificationAdjunction K C)
      have hh := A₀.map_restrictFullyFaithful_counit_app
        (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map i) C J K)
        (R := (Opens.map i).sheafPushforwardContinuous C J K)
        (fullyFaithfulSheafToPresheaf J C) (Functor.FullyFaithful.id (Sheaf K C))
        (Iso.refl _) (Iso.refl _) (show Sheaf K C from F)
      let M := (Opens.map i).op.lan ⋙ S
      let F₁ := (TopCat.Presheaf.pushforward C i).obj R
      change L.counit.app F =
        𝟙 (M.obj F₁) ≫ M.map (𝟙 F₁) ≫ A₀.counit.app F at hh
      rw [M.map_id, Category.id_comp, Category.id_comp] at hh
      exact hh.trans (show A₀.counit.app F = S.map ε ≫
        (sheafificationAdjunction K C).counit.app F from rfl)
    letI : IsIso (sheafificationAdjunction K C).counit :=
      Adjunction.counit_isIso_of_R_fully_faithful (sheafificationAdjunction K C)
    have hSε : IsIso (S.map ε) := inferInstance
    have hε : IsIso ((sheafificationAdjunction K C).counit.app F) :=
      NatIso.isIso_app_of_isIso (sheafificationAdjunction K C).counit (show Sheaf K C from F)
    have hLε : IsIso (L.counit.app F) := hL.symm ▸ IsIso.comp_isIso' hSε hε
    let eAL := Adjunction.leftAdjointUniq A L
    let LF := ((Opens.map i).sheafPushforwardContinuous C J K).obj F
    have hAL : IsIso (eAL.hom.app LF) := NatIso.hom_app_isIso eAL LF
    haveI : IsIso (A.counit.app F) :=
      Adjunction.leftAdjointUniq_hom_app_counit A L F ▸ IsIso.comp_isIso' hAL hLε
    exact IsIso.of_isIso_comp_right (P.map t) (A.counit.app F)
  apply (NatIso.isIso_map_iff (sheafPullbackStalkIso k i x) t).2
  exact (sheafStalk k x).map_isIso (P.map t)

end

end

section

open Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter Metric
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704
open scoped Simplicial Topology

noncomputable section

set_option maxHeartbeats 950000 in
private theorem smallPairDesc_eval_quasiIso (k : Type u) [Field k]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r R : ℝ}
    (hrR : r < R) (p : ball (0 : E) R) (hp : ‖p.val‖ < r)
    {Y : TopCat.{u}} (f : TopCat.of (ball (0 : E) R) ⟶ Y)
    (hf : ∀ z, f z = f p → z = p)
    (hq : QuasiIso (punctureAlong k f p hf))
    (A B : ↥({z | r ≤ ‖z.val‖} : Set ↥(ball (0 : E) R)) → Prop)
    (hcov : interior {z | A z} ∪ interior {z | B z} = univ)
    (d : cokernel (smallPairAlong k (X := TopCat.of (ball (0 : E) R))
      ({z | r ≤ ‖z.val‖} : Set ↥(ball (0 : E) R))
      {z | A z} {z | B z}) ⟶ pointRelativeChains k Y (f p))
    (hd : cokernel.π _ ≫ d = (fieldChains k).map f ≫
      cokernel.π ((fieldChains k).map (subspaceIncl Y ({f p}ᶜ : Set Y)))) :
    QuasiIso d := by
  let X := TopCat.of (ball (0 : E) R)
  let T : Set X := {z | r ≤ ‖z.val‖}
  let a := smallPairComparison k (X := X) T {z | A z} {z | B z}
  let b := relativeAlong k (𝟙 X) (S := T) (T := ({p}ᶜ : Set X))
    (fun _ hz => annulus_subset_puncture p hp hz)
  let c := punctureAlong k f p hf
  let F := fieldChains k
  let π := cokernel.π (smallPairAlong k T {z | A z} {z | B z})
  let i := F.map (subspaceIncl X T)
  let j := F.map (subspaceIncl X ({p}ᶜ : Set X))
  have ha : π ≫ a = cokernel.π i := cokernel.π_desc _ _ _
  have hb : cokernel.π i ≫ b = cokernel.π j := by
    have h : cokernel.π i ≫ b = F.map (𝟙 X) ≫ cokernel.π j :=
      cokernel.π_desc _ _ _
    rw [F.map_id, Category.id_comp] at h
    exact h
  have he : d = a ≫ b ≫ c := by
    apply (cancel_epi π).1
    rw [← Category.assoc, ha, ← Category.assoc, hb]
    exact hd.trans (punctureAlong_π k f p hf).symm
  letI : QuasiIso a := smallPairComparison_quasiIso k T _ _ hcov
  letI : QuasiIso b := annulusToLocalPuncture_quasiIso k hrR p hp
  rw [he, ← Category.assoc]
  letI : QuasiIso c := hq
  exact quasiIso_comp _ _

noncomputable local instance (m : ℕ) [NeZero m] : MetricSpace (EuclideanHalfSpace m) :=
  inferInstanceAs (MetricSpace {x : EuclideanSpace ℝ (Fin m) // 0 ≤ x 0})

set_option maxHeartbeats 2600000 in
private theorem folded_nonzero_section (k : Type u) [Field k] {X : TopCat.{u}} [T2Space X]
    (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)))
    {R r s : ℝ} (p : EuclideanHalfSpace (m + 1)) (hp : p.val 0 = 0)
    (hR : ball p R ⊆ e.target) (hr : 0 < r) (hrs : r < s) (hsR : s < R) :
    let B := manifoldBoundary X (m + 1)
    let W : Opens X := ⟨e.symm '' ball p r,
      e.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball (hrs.trans hsR).le).trans hR)⟩
    ∃ a : (quotientHomologySheaf k X B (m + 1)).obj.obj (op W),
      ∀ y (hy : y ∈ W), y ∉ B →
        TopCat.Presheaf.germ (quotientHomologySheaf k X B (m + 1)).obj W y hy a ≠ 0 := by
  dsimp only
  let B := manifoldBoundary X (m + 1)
  let Z := TopCat.of (centeredBall.{u} m R)
  let T : Set Z := foldChartAnnulus m (R := R) s
  let A : Set T := foldChartLeft m p s
  let C : Set T := foldChartRight m p r s
  let f := foldChart (X := X) m e p hp hR
  let W : Opens X := ⟨e.symm '' ball p r,
    e.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_ball (hrs.trans hsR).le).trans hR)⟩
  let P := quotientHomologyPresheaf k X B (m + 1)
  let η := toSheafify (Opens.grothendieckTopology X) P
  let g := quotientAmbientEvaluation k B W
  let d := smallPairDesc k T A C B ((W : Set X)ᶜ) f
    (foldChart_maps_boundary m e p hp hR s)
    (foldChart_maps_complement m e p hp hR (hrs.trans hsR))
    g (ambientToQuotientPresheaf_kills_boundary k X B W)
    (ambientToQuotientPresheaf_kills_compl k X B W)
  let L := cokernel (smallPairAlong k T A C)
  have hπ : cokernel.π (smallPairAlong k T A C) ≫ d = (fieldChains k).map f ≫ g :=
    cokernel.π_desc _ _ _
  have hq (y : X) (hyW : y ∈ W) (hyB : y ∉ B) :
      QuasiIso (d ≫ quotientPointEvaluation k B W y hyW hyB) := by
    obtain ⟨q, hq, hqy⟩ := (show y ∈ e.symm '' ball p r from hyW)
    have hqt : q ∈ e.target := hR (ball_subset_ball (hrs.trans hsR).le hq)
    have hpos : 0 < q.val 0 := by
      apply lt_of_le_of_ne q.property
      intro h
      apply hyB
      rw [← hqy]
      apply (manifoldBoundary_mem_chart X m e (e.symm q) (e.map_target hqt)).2
      rw [e.right_inv hqt]
      exact h.symm
    obtain ⟨z, hz, hzpos, hfold, hunique⟩ :=
      foldChart_unique_positive m e p hp hR (hrs.trans hsR) q hq hpos
    have hposOpen : IsOpen (foldChartPositive.{u} m (R := R) p) :=
      foldChartPositive_isOpen m p
    let z' : foldChartPositive.{u} m (R := R) p := ⟨z, hzpos⟩
    have hopen : Topology.IsOpenEmbedding
        (subspaceIncl Z (foldChartPositive m p) ≫ f :
          TopCat.of (foldChartPositive.{u} m (R := R) p) ⟶ X) :=
      foldChartPositive_openEmbedding m e p hp hR
    have hqi : QuasiIso (punctureAlong k f z hunique) :=
      punctureAlong_quasiIso_of_open_restriction k f (foldChartPositive m p) hposOpen z'
        hunique hopen
    change f z = e.symm q at hfold
    have haux (w : X) (hwW : w ∈ W) (hwB : w ∉ B) (he : w = f z) :
        QuasiIso (d ≫ quotientPointEvaluation k B W w hwW hwB) := by
      subst w
      have hd : cokernel.π (smallPairAlong k T A C) ≫
          (d ≫ quotientPointEvaluation k B W (f z) hwW hwB) =
          (fieldChains k).map f ≫
            cokernel.π ((fieldChains k).map (subspaceIncl X ({f z}ᶜ : Set X))) := by
        rw [← Category.assoc, hπ, Category.assoc, quotientPointEvaluation_ambient]
      exact smallPairDesc_eval_quasiIso k hsR z (hz.trans hrs) f hunique hqi
        (fun a => a ∈ A) (fun a => a ∈ C) (foldChartAnnulus_cover m p hrs) _ hd
    exact haux y hyW hyB (hqy.symm.trans hfold.symm)
  let H := homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) (m + 1)
  let Ppos : Set (EuclideanHalfSpace (m + 1)) := {z | 0 < z.val 0}
  haveI : ContractibleSpace (ball p r ∩ Ppos : Set (EuclideanHalfSpace (m + 1))) :=
    positiveHalfBall_contractible (m + 1) p hp r hr
  obtain ⟨q⟩ := (inferInstance : Nonempty ↥(ball p r ∩ Ppos))
  let y := e.symm q.val
  have hyW : y ∈ W := ⟨q.val, q.property.1, rfl⟩
  have hqt : q.val ∈ e.target := hR (ball_subset_ball (hrs.trans hsR).le q.property.1)
  have hyc : y ∈ e.source := e.map_target hqt
  have hypos : 0 < (e y).val 0 := by
    change 0 < (e (e.symm q.val)).val 0
    rw [e.right_inv hqt]
    exact q.property.2
  have hyB : y ∉ B := fun h => (ne_of_gt hypos)
    ((manifoldBoundary_mem_chart X m e y hyc).mp h)
  let h := d ≫ quotientPointEvaluation k B W y hyW hyB
  haveI : QuasiIso h := hq y hyW hyB
  let e₁ : L.homology (m + 1) ≅ ModuleCat.of k k :=
    isoOfQuasiIsoAt h (m + 1) ≪≫ chart_positive_pointRelativeHomology k X (m + 1) e y hyc hypos
  let b : L.homology (m + 1) := e₁.inv 1
  have hb : b ≠ 0 := by
    intro he
    have he₁ : Function.Injective e₁.inv := (ConcreteCategory.isIso_iff_bijective e₁.inv).1 inferInstance |>.1
    exact one_ne_zero (he₁ (he.trans (e₁.inv.hom.map_zero).symm))
  refine ⟨η.app (op W) (H.map d b), ?_⟩
  intro z hzW hzB
  apply quotient_germ_ne_zero k B (m + 1) W z hzW hzB
  let h' := d ≫ quotientPointEvaluation k B W z hzW hzB
  haveI : QuasiIso h' := hq z hzW hzB
  let e' := isoOfQuasiIsoAt h' (m + 1)
  have hi : Function.Injective (H.map h') :=
    (ConcreteCategory.isIso_iff_bijective e'.hom).1 inferInstance |>.1
  intro hz
  apply hb
  apply hi
  have he := ConcreteCategory.congr_hom (H.map_comp d (quotientPointEvaluation k B W z hzW hzB)) b
  exact he.trans (hz.trans (map_zero _).symm)

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter Metric
open AlgebraicTopology HomologicalComplex OMA.S_mo_314704
open scoped Topology

noncomputable section

noncomputable local instance (m : ℕ) [NeZero m] : MetricSpace (EuclideanHalfSpace m) :=
  inferInstanceAs (MetricSpace {x : EuclideanSpace ℝ (Fin m) // 0 ≤ x 0})

private theorem boundary_neighborhood_generating_section (k : Type u) [Field k] (X : TopCat.{u})
    [T2Space X] [RegularSpace X] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) X]
    (x : X) (hx : x ∈ manifoldBoundary X (m + 1)) (V : Opens X) (hxV : x ∈ V) :
    let B := manifoldBoundary X (m + 1)
    let U := TopCat.of (Bᶜ : Set X)
    let i := subspaceIncl X Bᶜ
    let F := orientationSheaf k U (m + 1)
    let P : U.Presheaf (ModuleCat.{u} k) := F.obj
    let Q := quotientHomologySheaf k X B (m + 1)
    let t := interiorQuotientToPushforward k X B (manifoldBoundary_isClosed X m) (m + 1)
    ∃ (W : Opens X) (_ : W ≤ V) (_ : x ∈ W),
      let N := (Opens.map i).obj W
      ContractibleSpace N ∧
      (∃ f : N → EuclideanSpace ℝ (Fin (m + 1)), Topology.IsOpenEmbedding f) ∧
      ∃ a : Q.obj.obj (op W), ∀ y : N,
        Function.Bijective
          (fun c : k => c • P.germ N y.val y.property (t.hom.app (op W) a)) := by
  dsimp only
  let B := manifoldBoundary X (m + 1)
  let U := TopCat.of (Bᶜ : Set X)
  let i := subspaceIncl X Bᶜ
  let F := orientationSheaf k U (m + 1)
  let P : U.Presheaf (ModuleCat.{u} k) := F.obj
  let Q := quotientHomologySheaf k X B (m + 1)
  let t := interiorQuotientToPushforward k X B (manifoldBoundary_isClosed X m) (m + 1)
  let e := (chartAt (EuclideanHalfSpace (m + 1)) x).restrOpen (V : Set X) V.isOpen
  have he : x ∈ e.source := ⟨mem_chart_source _ _, hxV⟩
  let p := e x
  have hp : p.val 0 = 0 := (manifoldBoundary_mem_chart X m e x he).mp hx
  obtain ⟨R, hR, htarget⟩ := Metric.isOpen_iff.mp e.open_target p (e.map_source he)
  let r := R / 3
  let s := 2 * R / 3
  have hr : 0 < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r, s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  let S := Metric.ball p r
  have hS : S ⊆ e.target := (ball_subset_ball (hrs.trans hsR).le).trans htarget
  let W : Opens X := ⟨e.symm '' S, e.symm.isOpen_image_of_subset_source isOpen_ball hS⟩
  have hxW : x ∈ W := ⟨p, Metric.mem_ball_self hr, e.left_inv he⟩
  have hWV : W ≤ V := by
    rintro z ⟨y, hy, rfl⟩
    exact (e.map_target (hS hy)).2
  let N := (Opens.map i).obj W
  let T : Set (EuclideanHalfSpace (m + 1)) := {z | 0 < z.val 0}
  have himage : e.symm '' (S ∩ T) = (W : Set X) ∩ Bᶜ := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hy, fun h => ?_⟩
      have hz := (manifoldBoundary_mem_chart X m e (e.symm y) (e.map_target (hS hy))).mp h
      rw [e.right_inv (hS hy)] at hz
      exact (ne_of_gt hpos) hz
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, lt_of_le_of_ne y.property ?_⟩, rfl⟩
      intro hy₀
      apply hz
      refine (manifoldBoundary_mem_chart X m e (e.symm y) (e.map_target (hS hy))).mpr ?_
      rwa [e.right_inv (hS hy), eq_comm]
  let g := e.symm.homeomorphOfImageSubsetSource (inter_subset_left.trans hS) himage
  let h : N ≃ₜ ↥(S ∩ T) := (inclusionPreimageHomeomorph X (Bᶜ : Set X) W).trans g.symm
  letI : ContractibleSpace ↥(S ∩ T) := positiveHalfBall_contractible (m + 1) p hp r hr
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let A : Set E := {z | 0 < z 0}
  let H : Set E := {z | 0 ≤ z 0}
  let J := Metric.ball p.val r ∩ A
  have hEq : (Metric.ball p.val r ∩ H) ∩ A = J := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, (show z ∈ H from (le_of_lt (show 0 < z 0 from hz.2)))⟩, hz.2⟩⟩
  have hA : IsOpen A := isOpen_lt continuous_const
    ((continuous_apply 0).comp (PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).continuous)
  let l : N ≃ₜ J := h.trans ((halfBallHomeomorph (m + 1) p r A).trans (Homeomorph.setCongr hEq))
  let f : N → E := Subtype.val ∘ l
  have hf : Topology.IsOpenEmbedding f :=
    (isOpen_ball.inter hA).isOpenEmbedding_subtypeVal.comp l.isOpenEmbedding
  obtain ⟨a, ha⟩ := folded_nonzero_section k m e p hp htarget hr hrs hsR
  refine ⟨W, hWV, hxW, h.contractibleSpace, ⟨f, hf⟩, a, ?_⟩
  intro y
  let z := i y.val
  have hzW : z ∈ W := y.property
  have hzB : z ∉ B := y.val.property
  have hQa : TopCat.Presheaf.germ Q.obj W z hzW a ≠ 0 := ha z hzW hzB
  haveI : IsIso ((sheafStalk k z).map t) :=
    interiorQuotientToPushforward_stalk_isIso k X B (manifoldBoundary_isClosed X m) (m + 1) y.val
  have ht := (ConcreteCategory.isIso_iff_bijective ((sheafStalk k z).map t)).1 inferInstance |>.1
  have hta : TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).obj F).obj
      W z hzW (t.hom.app (op W) a) ≠ 0 := by
    intro hzero
    apply hQa
    apply ht
    let g := (sheafStalk k z).map t
    have he : g (TopCat.Presheaf.germ Q.obj W z hzW a) =
        TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).obj F).obj
          W z hzW (t.hom.app (op W) a) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW t.hom a
    exact he.trans (hzero.trans g.hom.map_zero.symm)
  have hnonzero := pushforward_germ_ne_zero k i Topology.IsInducing.subtypeVal P W y.val hzW
    (t.hom.app (op W) a) hta
  obtain ⟨q, hq, hqz⟩ := (show z ∈ e.symm '' S from hzW)
  have hez : z ∈ e.source := hqz ▸ e.map_target (hS hq)
  have hpz : 0 < (e z).val 0 := lt_of_le_of_ne (e z).property (fun h =>
    hzB ((manifoldBoundary_mem_chart X m e z hez).2 h.symm))
  let e' := orientationSheaf_stalkIso k U y.val (m + 1) ≪≫
    pointRelativeHomology_openEmbedding k (X := U) (Y := X) i
      (manifoldBoundary_isClosed X m).isOpen_compl.isOpenEmbedding_subtypeVal y.val (m + 1) ≪≫
    chart_positive_pointRelativeHomology k X (m + 1) e z hez hpz
  exact smul_bijective_of_rank_one k e' _ hnonzero

end

end

section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open AlgebraicTopology HomologicalComplex

noncomputable section

private theorem germ_ne_zero_of_restrictions (k : Type u) [Field k] {X : TopCat.{u}}
    (G : X.Presheaf (ModuleCat.{u} k)) (x : X) (V : Opens X) (hxV : x ∈ V)
    (s : G.obj (op V))
    (h : ∀ (W : Opens X) (a : W ⟶ V), x ∈ W → G.map a.op s ≠ 0) :
    G.germ V x hxV s ≠ 0 := by
  intro h0
  have he : G.germ V x hxV s = G.germ V x hxV 0 := h0.trans (map_zero _).symm
  obtain ⟨W, hxW, a, b, hab⟩ := G.germ_eq x hxV hxV s 0 he
  exact h W a hxW (hab.trans (map_zero _))

private theorem stalk_isIso_of_generated_sections (k : Type u) [Field k] {X : TopCat.{u}}
    {F G : X.Presheaf (ModuleCat.{u} k)} (f : F ⟶ G) (x : X)
    (e : F.stalk x ≅ ModuleCat.of k k)
    (h : ∀ (V : Opens X), x ∈ V →
      ∃ (W : Opens X) (_ : W ≤ V) (hxW : x ∈ W) (s : F.obj (op W)),
        (∀ b : G.obj (op W), ∃ a : k, a • f.app (op W) s = b) ∧
        G.germ W x hxW (f.app (op W) s) ≠ 0) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map f) := by
  let g := (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map f
  apply (ConcreteCategory.isIso_iff_bijective g).2
  constructor
  · obtain ⟨W, _, hxW, s, _, hne⟩ := h ⊤ (by simp)
    have hne' : g (F.germ W x hxW s) ≠ 0 := by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact hne
    have he := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
    let v : F.stalk x := e.inv 1
    have hv : e.hom v = 1 := ConcreteCategory.congr_hom e.inv_hom_id (1 : k)
    have hex (a : F.stalk x) : a = e.hom a • v := by
      apply he.injective
      exact ((e.hom.hom.map_smul (e.hom a : k) v).trans (by rw [hv, smul_eq_mul, mul_one])).symm
    have hgv : g v ≠ 0 := by
      intro hz
      apply hne'
      calc
        g (F.germ W x hxW s) = g (e.hom (F.germ W x hxW s) • v) :=
          congrArg (fun t : F.stalk x => g t) (hex _)
        _ = 0 := (g.hom.map_smul _ _).trans (by rw [hz, smul_zero])
    intro a b hab
    apply he.injective
    apply smul_left_injective k hgv
    calc
      e.hom a • g v = g (e.hom a • v) := (g.hom.map_smul _ _).symm
      _ = g a := congrArg (fun t : F.stalk x => g t) (hex a).symm
      _ = g b := hab
      _ = g (e.hom b • v) := congrArg (fun t : F.stalk x => g t) (hex b)
      _ = e.hom b • g v := g.hom.map_smul _ _
  · intro a
    obtain ⟨V, hxV, b, rfl⟩ := G.exists_germ_eq a
    obtain ⟨W, hWV, hxW, s, hs, _⟩ := h V hxV
    let l : W ⟶ V := homOfLE hWV
    obtain ⟨c, hc⟩ := hs (G.map l.op b)
    refine ⟨c • F.germ W x hxW s, ?_⟩
    have hgs : g (F.germ W x hxW s) = G.germ W x hxW (f.app (op W) s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f s
    have h1 : g (c • F.germ W x hxW s) = c • g (F.germ W x hxW s) :=
      g.hom.map_smul c _
    have h2 := congrArg (fun z : G.stalk x => c • z) hgs
    have h3 : c • G.germ W x hxW (f.app (op W) s) =
        G.germ W x hxW (c • f.app (op W) s) :=
      ((G.germ W x hxW).hom.map_smul c (f.app (op W) s)).symm
    have h4 := congrArg (fun z : G.obj (op W) => G.germ W x hxW z) hc
    exact h1.trans (h2.trans (h3.trans (h4.trans (G.germ_res_apply l x hxW b))))

end

end

set_option maxHeartbeats 1600000 in
private theorem positive_dimension_reduction (k : Type u) [Field k]
    (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (m : ℕ) [ChartedSpace (HalfSpaceModel (m + 1)) M] :
    let B := manifoldBoundary M (m + 1)
    let U := TopCat.of (Bᶜ : Set M)
    let D := TopCat.of B
    let X := TopCat.of M
    let i : U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let j : D ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    letI := HasDerivedCategory.standard (D.Sheaf (ModuleCat.{u} k))
    isBoundedDerivedIsomorphic
      (inverseImageDerivedDirectImage k i j (orientationSheaf k U (m + 1)))
      (orientationSheaf k D m) := by
  let X : TopCat.{u} := TopCat.of M
  let B : Set X := manifoldBoundary X (m + 1)
  let U : TopCat.{u} := TopCat.of (Bᶜ : Set X)
  let D : TopCat.{u} := TopCat.of B
  let i := subspaceIncl X Bᶜ
  let j := subspaceIncl X B
  let C := ModuleCat.{u} k
  let F := orientationSheaf k U (m + 1)
  let G := orientationSheaf k D m
  let pull := TopCat.Sheaf.pullback C j
  let push := TopCat.Sheaf.pushforward C i
  let K := inverseImageDerivedDirectImage k i j F
  letI := HasDerivedCategory.standard (D.Sheaf C)
  letI : K.IsGE 0 := inverse_image_isGE k i j F
  change isBoundedDerivedIsomorphic K G
  by_cases hB : B = ∅
  · letI : IsEmpty D := ⟨fun x => by simpa [hB] using x.property⟩
    exact bounded_of_empty k K G
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hc : IsClosed (setOf (fun z : E => 0 ≤ z 0)) :=
    isClosed_le continuous_const
      ((continuous_apply 0).comp (PiLp.homeomorph 2 (fun _ : Fin (m + 1) => ℝ)).continuous)
  letI : LocallyCompactSpace (EuclideanHalfSpace (m + 1)) := hc.locallyCompactSpace
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + 1)) X
  letI : RegularSpace X := inferInstance
  let H := quotientHomologySheaf k X B (m + 1)
  let t : H ⟶ push.obj F :=
    interiorQuotientToPushforward k X B (manifoldBoundary_isClosed X m) (m + 1)
  let eQ : (boundaryChainsQuotient k X m).homology (m + 1) ≅ H :=
    (homologyFunctor _ _ (m + 1)).mapIso (sheafifyQuotientChainsIso k X B) ≪≫
      sheafifyChains_homologyIso k X (quotientPresheafChains k X B) (m + 1)
  have hT : ∀ x : D, IsIso ((sheafStalk k x.val).map t) := by
    intro x
    have er : (sheafStalk k x.val).obj H ≅ ModuleCat.of k k :=
      (sheafPullbackStalkIso k j x).app H ≪≫
        (sheafStalk k x).mapIso (pull.mapIso eQ.symm ≪≫ boundaryQuotient_orientationIso k X m) ≪≫
        orientationSheaf_stalkIso k D x m ≪≫ boundaryPointRelativeHomology k X m x
    apply stalk_isIso_of_generated_sections k t.hom x.val er
    intro V hxV
    obtain ⟨W, hWV, hxW, hcon, _, a, ha⟩ :=
      boundary_neighborhood_generating_section k X m x.val x.property V hxV
    let N := (Opens.map i).obj W
    letI : ContractibleSpace N := hcon
    let P : U.Presheaf C := F.obj
    let G : X.Presheaf C := (push.obj F).obj
    let b : P.obj (op N) := t.hom.app (op W) a
    refine ⟨W, hWV, hxW, a,
      (smul_section_bijective_of_germs k F N P rfl b ha).surjective, ?_⟩
    apply germ_ne_zero_of_restrictions k G x.val W hxW b
    intro W' l hxW'
    obtain ⟨W'', hW''W', _, hcon', _, _, _⟩ :=
      boundary_neighborhood_generating_section k X m x.val x.property W' hxW'
    let N' := (Opens.map i).obj W'
    let N'' := (Opens.map i).obj W''
    letI : ContractibleSpace N'' := hcon'
    let y₀ : N'' := Classical.choice inferInstance
    have hy' : y₀.val ∈ N' := hW''W' y₀.property
    let l' : N' ⟶ N := (Opens.map i).map l
    let y : N := ⟨y₀.val, leOfHom l' hy'⟩
    intro hz
    have hz' : P.map l'.op b = 0 := hz
    have hg : P.germ N y.val y.property b = 0 := by
      rw [← P.germ_res_apply l' y.val hy' b, hz', map_zero]
    exact one_ne_zero ((ha y).injective (by rw [hg, smul_zero, smul_zero] : (1 : k) •
      P.germ N y.val y.property b = (0 : k) • P.germ N y.val y.property b))
  haveI : IsIso (pull.map t) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
    intro x
    exact (NatIso.isIso_map_iff (sheafPullbackStalkIso k j x) t).1 (hT x)
  apply bounded_of_homology_zero K G
  · intro q hq
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, q = (p : ℤ) := ⟨q.toNat, by omega⟩
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
    intro x
    let I := injectiveResolution F
    letI := sectionsOnNeighborhoods_additive k i (j x)
    have hz : IsZero ((((sectionsOnNeighborhoods k i (j x)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p) := by
      apply sectionsOnNeighborhoods_homology_isZero
      intro V
      obtain ⟨W, hWV, hxW, hcon, ⟨f, hf⟩, a, ha⟩ :=
        boundary_neighborhood_generating_section k X m (j x) x.property V.unop.1 V.unop.2
      let N := (Opens.map i).obj W
      let W' : OpenNhds (j x) := ⟨W, hxW⟩
      letI : ContractibleSpace N := hcon
      let L := restrictModuleSheaf k N
      let P : U.Presheaf C := F.obj
      let b : P.obj (op N) := t.hom.app (op W) a
      let r := (restrictModuleSheaf_evalTop k N).app F
      have htriv : Nonempty ((constantSheaf (Opens.grothendieckTopology N) C).obj
          (ModuleCat.of k k) ≅ L.obj F) := by
        refine ⟨constantSheafIso_of_section (L.obj F) (r.inv b) (fun y => ?_)⟩
        exact restrict_open_top_germ_bijective k P N b y (ha y)
      obtain ⟨e⟩ := htriv
      have hpar (V' : Opens N) : ParacompactSpace V' := by
        let g : V' → EuclideanSpace ℝ (Fin (m + 1)) := f ∘ Subtype.val
        have hg : Topology.IsEmbedding g :=
          hf.isEmbedding.comp Topology.IsEmbedding.subtypeVal
        exact hg.toHomeomorph.paracompactSpace_iff.mpr inferInstance
      have hex := restrictedResolution_exact k N F I hpar
        (contractibleBasis_of_openEmbedding f hf) e p (by exact_mod_cast hq)
      refine ⟨op W', (homOfLE (show W' ≤ V.unop from hWV)).op, ?_⟩
      exact hex.isZero_homology.of_iso (neighborhoodSections_homology_evalIso k i (j x)
        I.cocomplex p (op W'))
    exact hz.of_iso (inverseImageDerivedDirectImage_stalkHomology k i j F x p)
  · exact ⟨inverseImageDerivedDirectImage_homologyZero k i j F ≪≫
      (asIso (pull.map t)).symm ≪≫ pull.mapIso eQ.symm ≪≫
        boundaryQuotient_orientationIso k X m⟩


theorem OMA.solution : type_of% @OMA.S_mo_314704.main := by
  intro k _ n M _ _ _ _
  cases n with
  | zero => exact dimension_zero k M
  | succ m => exact positive_dimension_reduction k M m
