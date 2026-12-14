import OMAStatements.S_mo_97522
import Mathlib

-- Reduction mo-97522.R1 of Taladris's 2012 MathOverflow Open Problem (Constructible fans):
-- Is the simplicial face complex of every complete simplicial fan in R^d constructible?
-- Credit: @minimumnz
--
-- Mathematical overview:
-- A complete simplicial fan in R^d (Fin d -> R) with ray generators rays : Fin r -> (Fin d -> R)
-- and nonempty face complex K : AbstractSimplicialComplex (Fin r) requires linear independence
-- of ray generators on every face, exact intersection of cones along shared ray labels, and
-- full coverage of R^d by the face cones.
--
-- In this reduction we prove unconditionally:
-- 1. General d-dimensional polyhedral and simplicial fan theory:
--    - Explicit nonnegative linear combination characterization of faceCone membership
--      (empty cone = {0}, ray cone, and pair cone),
--    - Upper bound face.card <= d for all faces, nonvanishing of all ray generators
--      (rays i != 0), and strict separation rays i notin faceCone rays face whenever i notin face,
--    - Linear-equivalence (GL_d(R)) invariance of faceCone and IsCompleteSimplicialFan,
--    - Finite subspace avoidance over R (R^d is never covered by finitely many proper
--      linear subspaces), establishing unconditionally in ALL dimensions d >= 0 that every
--      complete simplicial fan possesses at least one full-dimensional facet of cardinality d
--      (and hence d <= r).
-- 2. General constructibility algebra on PreAbstractSimplicialComplex:
--    - Congruence invariance of Constructible under face-set equality,
--    - Explicit constructibility of the empty complex (rank 0), singleton vertices (rank 1),
--      pairs of disjoint vertices S^0 (rank 1), edges (rank 2), simple paths of arbitrary
--      length m >= 1 (rank 2), and cyclic polygons / r-cycles for all r >= 3 (rank 2).
-- 3. Complete unconditional resolution of dimensions d = 0, d = 1, and d = 2:
--    - d = 0: K has empty face set (Constructible 0),
--    - d = 1: K consists of two opposite ray vertices S^0 (Constructible 1),
--    - d = 2: Trigonometry-free classification of 2D complete simplicial fans via 2x2
--      determinants and Cramer cone coordinates, closedness of 0/1/2-dimensional cones,
--      existence and uniqueness of positive-side and negative-side angular neighbors
--      forming a fixed-point-free, involution-free permutation sigma : Perm (Fin r) (r >= 3),
--      connectedness of [0, 1] forcing sigma to act transitively as a single r-cycle,
--      and Constructible 2 via cyclic polygon gluing.
-- 4. Clean dimensional split of d >= 3 into:
--    - H1: Complete simplicial fans in R^3 (simplicial 2-spheres, constructible/shellable
--      by Steinitz / Danaraj-Klee),
--    - H2: Complete simplicial fans in R^d for d >= 4 (the open core of mo-97522, where
--      non-shellable star-shaped simplicial spheres first appear).

namespace OMA.R_mo_97522_R1

open scoped BigOperators
open Classical

def H1 : Prop :=
  ∀ (r : ℕ) (rays : Fin r → (Fin 3 → ℝ)) (K : AbstractSimplicialComplex (Fin r)),
    OMA.S_mo_97522.IsCompleteSimplicialFan rays K →
      OMA.S_mo_97522.Constructible 3 K.toPreAbstractSimplicialComplex

def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (r : ℕ) (rays : Fin r → (Fin d → ℝ)) (K : AbstractSimplicialComplex (Fin r)),
      OMA.S_mo_97522.IsCompleteSimplicialFan rays K →
        OMA.S_mo_97522.Constructible d K.toPreAbstractSimplicialComplex

-- Part 1: General polyhedral and simplicial fan theory in R^d

lemma mem_faceCone_iff {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    (face : Finset (Fin r)) (x : Fin d → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone rays face ↔
      ∃ c : Fin r → ℝ, (∀ i ∈ face, 0 ≤ c i) ∧ (∑ i ∈ face, c i • rays i) = x := by
  unfold OMA.S_mo_97522.faceCone PointedCone.hull
  rw [Submodule.mem_span_image_finset_iff_exists_fun { t : ℝ // 0 ≤ t }]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => if hj : j ∈ face then (c ⟨j, hj⟩).1 else 0, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [dif_pos hj]
      exact (c ⟨j, hj⟩).2
    · rw [← hc, ← Finset.sum_attach face]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp only
      rw [dif_pos u.2]
      rfl
  · rintro ⟨c, hnonneg, hsum⟩
    refine ⟨fun u => ⟨c u.1, hnonneg u.1 u.2⟩, ?_⟩
    rw [← hsum, ← Finset.sum_attach face]
    rfl

lemma mem_faceCone_empty {d r : ℕ} (rays : Fin r → (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone rays ∅ ↔ x = 0 := by
  rw [mem_faceCone_iff]
  constructor
  · rintro ⟨c, _, hsum⟩
    simpa using hsum.symm
  · rintro rfl
    exact ⟨fun _ => 0, by simp, by simp⟩

lemma mem_faceCone_singleton {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    (i : Fin r) (x : Fin d → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone rays {i} ↔ ∃ t : ℝ, 0 ≤ t ∧ t • rays i = x := by
  rw [mem_faceCone_iff]
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨c i, hc i (Finset.mem_singleton_self i), ?_⟩
    simpa using hsum
  · rintro ⟨t, ht, htx⟩
    refine ⟨fun _ => t, fun j hj => ?_, by simpa using htx⟩
    exact ht

lemma mem_faceCone_pair {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    {i j : Fin r} (hij : i ≠ j) (x : Fin d → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone rays {i, j} ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s • rays i + t • rays j = x := by
  rw [mem_faceCone_iff]
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨c i, c j, hc i (by simp), hc j (by simp), ?_⟩
    rwa [Finset.sum_pair hij] at hsum
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨fun k => if k = i then s else t, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [hs]
      · simp [hij.symm, ht]
    · rw [Finset.sum_pair hij]
      simpa [hij.symm] using hst

lemma ray_mem_faceCone {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    {i : Fin r} {face : Finset (Fin r)} (hi : i ∈ face) :
    rays i ∈ OMA.S_mo_97522.faceCone rays face := by
  rw [mem_faceCone_iff]
  refine ⟨fun k => if k = i then 1 else 0, ?_, ?_⟩
  · intro k _
    by_cases hki : k = i <;> simp [hki]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hnot
      exact False.elim (hnot hi)

lemma fan_face_nonempty {r : ℕ} (K : AbstractSimplicialComplex (Fin r))
    {face : Finset (Fin r)} (hface : face ∈ K.faces) :
    face.Nonempty :=
  (K.isRelLowerSet_faces hface).1

lemma fan_face_card_le {d r : ℕ} {rays : Fin r → (Fin d → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K)
    {face : Finset (Fin r)} (hface : face ∈ insert ∅ K.faces) :
    face.card ≤ d := by
  have hli := hfan.1 face hface
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun] at hcard
  exact hcard

lemma fan_ray_ne_zero {d r : ℕ} {rays : Fin r → (Fin d → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) (i : Fin r) :
    rays i ≠ 0 := by
  have hi_mem : ({i} : Finset (Fin r)) ∈ insert ∅ K.faces :=
    Set.mem_insert_of_mem ∅ (K.singleton_mem i)
  have hli := hfan.1 {i} hi_mem
  exact hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩

lemma fan_ray_notMem_other_cone {d r : ℕ} {rays : Fin r → (Fin d → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K)
    (i : Fin r) {face : Finset (Fin r)}
    (hface : face ∈ insert ∅ K.faces) (hi : i ∉ face) :
    rays i ∉ OMA.S_mo_97522.faceCone rays face := by
  intro hmem
  have hsing : ({i} : Finset (Fin r)) ∈ insert ∅ K.faces :=
    Set.mem_insert_of_mem ∅ (K.singleton_mem i)
  have hmem_sing : rays i ∈ OMA.S_mo_97522.faceCone rays {i} :=
    ray_mem_faceCone rays (Finset.mem_singleton_self i)
  have hinf : rays i ∈ OMA.S_mo_97522.faceCone rays {i} ⊓ OMA.S_mo_97522.faceCone rays face :=
    ⟨hmem_sing, hmem⟩
  rw [hfan.2.1 {i} hsing face hface] at hinf
  have hinter : ({i} : Finset (Fin r)) ∩ face = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact hi
  rw [hinter, mem_faceCone_empty] at hinf
  exact fan_ray_ne_zero hfan i hinf

lemma mem_faceCone_comp_linearEquiv {d r : ℕ} (rays : Fin r → (Fin d → ℝ))
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (face : Finset (Fin r)) (x : Fin d → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone (fun i => e (rays i)) face ↔
      e.symm x ∈ OMA.S_mo_97522.faceCone rays face := by
  rw [mem_faceCone_iff, mem_faceCone_iff]
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨c, hc, ?_⟩
    have hmap := congr_arg e.symm hsum
    rw [map_sum] at hmap
    convert hmap using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, e.symm_apply_apply]
  · rintro ⟨c, hc, hsum⟩
    refine ⟨c, hc, ?_⟩
    have hmap := congr_arg e hsum
    rw [map_sum, e.apply_symm_apply] at hmap
    convert hmap using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]

lemma isCompleteSimplicialFan_comp_linearEquiv {d r : ℕ}
    {rays : Fin r → (Fin d → ℝ)} {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    OMA.S_mo_97522.IsCompleteSimplicialFan (fun i => e (rays i)) K := by
  refine ⟨?_, ?_, ?_⟩
  · intro face hface
    have hli := hfan.1 face hface
    exact (LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)).mpr hli
  · intro face hface other hother
    ext x
    change (x ∈ OMA.S_mo_97522.faceCone (fun i => e (rays i)) face ∧
        x ∈ OMA.S_mo_97522.faceCone (fun i => e (rays i)) other) ↔
      x ∈ OMA.S_mo_97522.faceCone (fun i => e (rays i)) (face ∩ other)
    rw [mem_faceCone_comp_linearEquiv, mem_faceCone_comp_linearEquiv,
      mem_faceCone_comp_linearEquiv]
    have hinter := hfan.2.1 face hface other hother
    change (e.symm x ∈ OMA.S_mo_97522.faceCone rays face ⊓ OMA.S_mo_97522.faceCone rays other) ↔ _
    rw [hinter]
  · intro x
    obtain ⟨face, hface, hmem⟩ := hfan.2.2 (e.symm x)
    exact ⟨face, hface, (mem_faceCone_comp_linearEquiv rays e face x).mpr hmem⟩

lemma exists_notMem_finset_proper_subspaces {d : ℕ}
    (S : Finset (Submodule ℝ (Fin d → ℝ))) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ x : Fin d → ℝ, ∀ W ∈ S, x ∉ W := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert W₀ S hW₀_notMem ih =>
    have hS' : ∀ W ∈ S, W ≠ ⊤ := fun W hW => hS W (Finset.mem_insert_of_mem hW)
    obtain ⟨x, hx⟩ := ih hS'
    have hW₀_ne_top : W₀ ≠ ⊤ := hS W₀ (Finset.mem_insert_self W₀ S)
    have hex_y : ∃ y : Fin d → ℝ, y ∉ W₀ := by
      by_contra hall
      push Not at hall
      apply hW₀_ne_top
      rw [eq_top_iff]
      intro z _
      exact hall z
    obtain ⟨y, hy⟩ := hex_y
    let T : Finset ℕ := Finset.range (S.card + 2)
    let hitSet : Submodule ℝ (Fin d → ℝ) → Finset ℕ :=
      fun W => T.filter (fun n => x + (n : ℝ) • y ∈ W)
    have hhit_le_one : ∀ W : Submodule ℝ (Fin d → ℝ),
        (x ∉ W ∨ y ∉ W) → (hitSet W).card ≤ 1 := by
      intro W hxy
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      rw [Finset.mem_filter] at ha hb
      have hdiff : ((a : ℝ) - (b : ℝ)) • y ∈ W := by
        have hsub := W.sub_mem ha.2 hb.2
        have heq : (x + (a : ℝ) • y) - (x + (b : ℝ) • y) = ((a : ℝ) - (b : ℝ)) • y := by
          rw [sub_smul]
          abel
        rwa [heq] at hsub
      have hne_real : (a : ℝ) - (b : ℝ) ≠ 0 := by
        intro hzero
        exact hab (Nat.cast_injective (sub_eq_zero.mp hzero))
      have hy_mem : y ∈ W := by
        have hsmul := W.smul_mem ((a : ℝ) - (b : ℝ))⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ hne_real, one_smul] at hsmul
      rcases hxy with hxW | hyW
      · have hx_mem : x ∈ W := by
          have hsub := W.sub_mem ha.2 (W.smul_mem (a : ℝ) hy_mem)
          simpa using hsub
        exact hxW hx_mem
      · exact hyW hy_mem
    let AllW : Finset (Submodule ℝ (Fin d → ℝ)) := insert W₀ S
    have hcard_union : (AllW.biUnion hitSet).card < T.card := by
      calc (AllW.biUnion hitSet).card
          ≤ ∑ W ∈ AllW, (hitSet W).card := Finset.card_biUnion_le
        _ ≤ ∑ _W ∈ AllW, 1 := by
            refine Finset.sum_le_sum (fun W hW => hhit_le_one W ?_)
            rw [Finset.mem_insert] at hW
            rcases hW with rfl | hWS
            · exact Or.inr hy
            · exact Or.inl (hx W hWS)
        _ = AllW.card := by simp
        _ = S.card + 1 := Finset.card_insert_of_notMem hW₀_notMem
        _ < S.card + 2 := by omega
        _ = T.card := (Finset.card_range _).symm
    have hsub_T : AllW.biUnion hitSet ⊆ T := by
      intro n hn
      rw [Finset.mem_biUnion] at hn
      rcases hn with ⟨W, _, hnW⟩
      exact (Finset.mem_filter.mp hnW).1
    obtain ⟨n₀, hn₀_T, hn₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
    refine ⟨x + (n₀ : ℝ) • y, fun W hW hmem => hn₀_not ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨W, hW, Finset.mem_filter.mpr ⟨hn₀_T, hmem⟩⟩

lemma fan_exists_facet_card_eq {d r : ℕ} {rays : Fin r → (Fin d → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) :
    ∃ face ∈ insert ∅ K.faces, face.card = d := by
  by_contra hno
  push Not at hno
  let F : Finset (Finset (Fin r)) :=
    Finset.univ.powerset.filter (fun face => face ∈ insert (∅ : Finset (Fin r)) K.faces)
  let S : Finset (Submodule ℝ (Fin d → ℝ)) :=
    F.image (fun face : Finset (Fin r) => Submodule.span ℝ (rays '' (face : Set (Fin r))))
  have hS_proper : ∀ W ∈ S, W ≠ ⊤ := by
    intro W hW htop
    rw [Finset.mem_image] at hW
    rcases hW with ⟨face, hface_F, rfl⟩
    have hface : face ∈ insert (∅ : Finset (Fin r)) K.faces := (Finset.mem_filter.mp hface_F).2
    have hlt : face.card < d :=
      lt_of_le_of_ne (fan_face_card_le hfan hface) (hno face hface)
    have hle_rank : Module.finrank ℝ (Submodule.span ℝ (rays '' (face : Set (Fin r)))) ≤ face.card := by
      have hrange : rays '' (face : Set (Fin r)) = Set.range (fun i : ↥face => rays i.1) := by
        ext z; simp
      rw [hrange, finrank_span_eq_card (hfan.1 face hface), Fintype.card_coe]
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle_rank
    omega
  obtain ⟨x, hx⟩ := exists_notMem_finset_proper_subspaces S hS_proper
  obtain ⟨face, hface, hmem⟩ := hfan.2.2 x
  have hface_F : face ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ face), hface⟩
  have hW_S : Submodule.span ℝ (rays '' (face : Set (Fin r))) ∈ S :=
    Finset.mem_image_of_mem (fun f : Finset (Fin r) => Submodule.span ℝ (rays '' (f : Set (Fin r)))) hface_F
  apply hx _ hW_S
  rw [mem_faceCone_iff] at hmem
  rcases hmem with ⟨c, _, rfl⟩
  refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ (c i) ?_)
  exact Submodule.subset_span ⟨i, hi, rfl⟩

-- Part 2: General constructibility algebra on PreAbstractSimplicialComplex

lemma constructible_congr {ι : Type*} {k₁ k₂ : ℕ}
    {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hk : k₁ = k₂) (hfaces : K₁.faces = K₂.faces)
    (h : OMA.S_mo_97522.Constructible k₁ K₁) :
    OMA.S_mo_97522.Constructible k₂ K₂ := by
  have hK : K₁ = K₂ := PreAbstractSimplicialComplex.ext hfaces
  rw [← hk, ← hK]
  exact h

lemma exists_simplex_complex {ι : Type*} (s : Finset ι) :
    ∃ K : PreAbstractSimplicialComplex ι,
      K.faces = {face | face.Nonempty ∧ face ⊆ s} ∧
      OMA.S_mo_97522.Constructible s.card K := by
  let K : PreAbstractSimplicialComplex ι :=
    { faces := {face | face.Nonempty ∧ face ⊆ s}
      isRelLowerSet_faces := fun a ha =>
        ⟨ha.1, fun b hba hb => ⟨hb, Finset.Subset.trans hba ha.2⟩⟩ }
  exact ⟨K, rfl, OMA.S_mo_97522.Constructible.simplex s K rfl⟩

lemma constructible_empty {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    (hfaces : K.faces = ∅) :
    OMA.S_mo_97522.Constructible 0 K := by
  obtain ⟨S₀, hS₀_faces, hS₀_c⟩ := exists_simplex_complex (∅ : Finset ι)
  refine constructible_congr (Finset.card_empty) ?_ hS₀_c
  rw [hS₀_faces, hfaces]
  ext f
  simp only [Set.mem_ofPred, Finset.subset_empty, Set.mem_empty_iff_false, iff_false, not_and]
  intro hne hf0
  rw [hf0] at hne
  exact Finset.not_nonempty_empty hne

lemma constructible_singleton {ι : Type*} (v : ι) (K : PreAbstractSimplicialComplex ι)
    (hfaces : K.faces = {({v} : Finset ι)}) :
    OMA.S_mo_97522.Constructible 1 K := by
  obtain ⟨Sv, hSv_faces, hSv_c⟩ := exists_simplex_complex ({v} : Finset ι)
  refine constructible_congr (Finset.card_singleton v) ?_ hSv_c
  rw [hSv_faces, hfaces]
  ext f
  simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, hsub⟩
    ext y
    simp only [Finset.mem_singleton]
    constructor
    · intro hy
      exact Finset.mem_singleton.mp (hsub hy)
    · intro hyv
      rw [hyv]
      have hxv : x = v := Finset.mem_singleton.mp (hsub hx)
      rwa [← hxv]
  · rintro rfl
    exact ⟨Finset.singleton_nonempty v, Finset.Subset.refl _⟩

lemma constructible_two_vertices {ι : Type*} [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    (K : PreAbstractSimplicialComplex ι)
    (hfaces : K.faces = {({u} : Finset ι), ({v} : Finset ι)}) :
    OMA.S_mo_97522.Constructible 1 K := by
  obtain ⟨Ku, hKu_f, hKu_c⟩ := exists_simplex_complex ({u} : Finset ι)
  obtain ⟨Kv, hKv_f, hKv_c⟩ := exists_simplex_complex ({v} : Finset ι)
  have hKu1 : OMA.S_mo_97522.Constructible 1 Ku :=
    constructible_congr (Finset.card_singleton u) rfl hKu_c
  have hKv1 : OMA.S_mo_97522.Constructible 1 Kv :=
    constructible_congr (Finset.card_singleton v) rfl hKv_c
  have hKu_eq : Ku.faces = {({u} : Finset ι)} := by
    rw [hKu_f]
    ext f
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, hsub⟩
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => Finset.mem_singleton.mp (hsub hy),
        fun hy => by rw [hy, ← Finset.mem_singleton.mp (hsub hx)]; exact hx⟩
    · rintro rfl
      exact ⟨Finset.singleton_nonempty u, Finset.Subset.refl _⟩
  have hKv_eq : Kv.faces = {({v} : Finset ι)} := by
    rw [hKv_f]
    ext f
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, hsub⟩
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => Finset.mem_singleton.mp (hsub hy),
        fun hy => by rw [hy, ← Finset.mem_singleton.mp (hsub hx)]; exact hx⟩
    · rintro rfl
      exact ⟨Finset.singleton_nonempty v, Finset.Subset.refl _⟩
  have hinf : (Ku ⊓ Kv).faces = ∅ := by
    change Ku.faces ∩ Kv.faces = ∅
    rw [hKu_eq, hKv_eq]
    ext f
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl heq
    have hu : u ∈ ({v} : Finset ι) := by
      rw [← heq]
      exact Finset.mem_singleton_self u
    exact huv (Finset.mem_singleton.mp hu)
  have hunion := OMA.S_mo_97522.Constructible.union hKu1 hKv1 (constructible_empty (Ku ⊓ Kv) hinf)
  refine constructible_congr rfl ?_ hunion
  change Ku.faces ∪ Kv.faces = K.faces
  rw [hKu_eq, hKv_eq, hfaces]
  rfl

lemma subset_pair_nonempty_iff {ι : Type*} [DecidableEq ι] {u v : ι} (f : Finset ι) :
    (f.Nonempty ∧ f ⊆ ({u, v} : Finset ι)) ↔
      (f = {u} ∨ f = {v} ∨ f = {u, v}) := by
  constructor
  · rintro ⟨⟨x, hx⟩, hsub⟩
    by_cases hu : u ∈ f
    · by_cases hv : v ∈ f
      · right; right
        apply Finset.Subset.antisymm hsub
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · left
        ext z
        simp only [Finset.mem_singleton]
        refine ⟨fun hz => ?_, fun hz => by rw [hz]; exact hu⟩
        have hz' := hsub hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · rfl
        · exact False.elim (hv hz)
    · right; left
      have hv : v ∈ f := by
        have hx' := hsub hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact False.elim (hu hx)
        · exact hx
      ext z
      simp only [Finset.mem_singleton]
      refine ⟨fun hz => ?_, fun hz => by rw [hz]; exact hv⟩
      have hz' := hsub hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact False.elim (hu hz)
      · rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨Finset.singleton_nonempty u, by intro z hz; simp [ Finset.mem_singleton.mp hz ]⟩
    · exact ⟨Finset.singleton_nonempty v, by intro z hz; simp [ Finset.mem_singleton.mp hz ]⟩
    · exact ⟨⟨u, by simp⟩, Finset.Subset.refl _⟩

lemma constructible_edge {ι : Type*} [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    (K : PreAbstractSimplicialComplex ι)
    (hfaces : K.faces = {f | f = {u} ∨ f = {v} ∨ f = {u, v}}) :
    OMA.S_mo_97522.Constructible 2 K := by
  obtain ⟨Ke, hKe_f, hKe_c⟩ := exists_simplex_complex ({u, v} : Finset ι)
  refine constructible_congr (Finset.card_pair huv) ?_ hKe_c
  rw [hKe_f, hfaces]
  ext f
  exact subset_pair_nonempty_iff f

lemma exists_constructible_path {ι : Type*} [DecidableEq ι]
    (p : ℕ → ι) (m : ℕ) (hm : 1 ≤ m)
    (hinj : ∀ a ≤ m, ∀ b ≤ m, p a = p b → a = b) :
    ∃ K : PreAbstractSimplicialComplex ι,
      K.faces = {f : Finset ι | (∃ i ≤ m, f = {p i}) ∨ (∃ i < m, f = {p i, p (i + 1)})} ∧
      OMA.S_mo_97522.Constructible 2 K := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hne01 : p 0 ≠ p 1 := fun h => by
        have := hinj 0 (by omega) 1 (by omega) h
        omega
      obtain ⟨Ke, hKe_f, hKe_c⟩ := exists_simplex_complex ({p 0, p 1} : Finset ι)
      have hfaces_eq : Ke.faces =
          {f : Finset ι | (∃ i ≤ 1, f = {p i}) ∨ (∃ i < 1, f = {p i, p (i + 1)})} := by
        rw [hKe_f]
        ext f
        simp only [Set.mem_ofPred, subset_pair_nonempty_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨0, by omega, rfl⟩
          · exact Or.inl ⟨1, by omega, rfl⟩
          · exact Or.inr ⟨0, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · interval_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · have hi0 : i = 0 := by omega
            rw [hi0]
            exact Or.inr (Or.inr rfl)
      exact ⟨Ke, hfaces_eq, constructible_congr (Finset.card_pair hne01) rfl hKe_c⟩
    · have hk1 : 1 ≤ k := by omega
      have hinj_k : ∀ a ≤ k, ∀ b ≤ k, p a = p b → a = b :=
        fun a ha b hb h => hinj a (by omega) b (by omega) h
      obtain ⟨Kp, hKp_f, hKp_c⟩ := ih hk1 hinj_k
      have hne_end : p k ≠ p (k + 1) := fun h => by
        have := hinj k (by omega) (k + 1) (by omega) h
        omega
      obtain ⟨Ke, hKe_f, hKe_c⟩ := exists_simplex_complex ({p k, p (k + 1)} : Finset ι)
      have hKe_c2 : OMA.S_mo_97522.Constructible 2 Ke :=
        constructible_congr (Finset.card_pair hne_end) rfl hKe_c
      have hKe_f' : Ke.faces = {f | f = {p k} ∨ f = {p (k + 1)} ∨ f = {p k, p (k + 1)}} := by
        rw [hKe_f]
        ext f
        exact subset_pair_nonempty_iff f
      have hnot_prev : ∀ i ≤ k, p (k + 1) ≠ p i := fun i hi h => by
        have := hinj (k + 1) (by omega) i (by omega) h
        omega
      have hinf_f : (Kp ⊓ Ke).faces = {({p k} : Finset ι)} := by
        change Kp.faces ∩ Ke.faces = _
        rw [hKp_f, hKe_f']
        ext f
        simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, (rfl | rfl | rfl)⟩
          · rfl
          · exfalso
            rcases h1 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
            · have hmem : p (k + 1) ∈ ({p i} : Finset ι) := by
                rw [← heq]; exact Finset.mem_singleton_self _
              exact hnot_prev i hi (Finset.mem_singleton.mp hmem)
            · have hcard := congr_arg Finset.card heq
              have hne_i : p i ≠ p (i + 1) := fun h => by
                have := hinj i (by omega) (i + 1) (by omega) h
                omega
              rw [Finset.card_singleton, Finset.card_pair hne_i] at hcard
              omega
          · exfalso
            rcases h1 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
            · have hcard := congr_arg Finset.card heq
              rw [Finset.card_pair hne_end, Finset.card_singleton] at hcard
              omega
            · have hmem : p (k + 1) ∈ ({p i, p (i + 1)} : Finset ι) := by
                rw [← heq]; simp
              rw [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h
              · exact hnot_prev i (by omega) h
              · exact hnot_prev (i + 1) (by omega) h
        · rintro rfl
          exact ⟨Or.inl ⟨k, le_rfl, rfl⟩, Or.inl rfl⟩
      have hsup_f : (Kp ⊔ Ke).faces =
          {f : Finset ι | (∃ i ≤ k + 1, f = {p i}) ∨ (∃ i < k + 1, f = {p i, p (i + 1)})} := by
        change Kp.faces ∪ Ke.faces = _
        rw [hKp_f, hKe_f']
        ext f
        simp only [Set.mem_union, Set.mem_ofPred]
        constructor
        · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl))
          · exact Or.inl ⟨i, by omega, rfl⟩
          · exact Or.inr ⟨i, by omega, rfl⟩
          · exact Or.inl ⟨k, by omega, rfl⟩
          · exact Or.inl ⟨k + 1, by omega, rfl⟩
          · exact Or.inr ⟨k, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · by_cases hik : i ≤ k
            · exact Or.inl (Or.inl ⟨i, hik, rfl⟩)
            · have hik' : i = k + 1 := by omega
              rw [hik']
              exact Or.inr (Or.inr (Or.inl rfl))
          · by_cases hik : i < k
            · exact Or.inl (Or.inr ⟨i, hik, rfl⟩)
            · have hik' : i = k := by omega
              rw [hik']
              exact Or.inr (Or.inr (Or.inr rfl))
      have hinf_c : OMA.S_mo_97522.Constructible 1 (Kp ⊓ Ke) :=
        constructible_singleton (p k) (Kp ⊓ Ke) hinf_f
      exact ⟨Kp ⊔ Ke, hsup_f, OMA.S_mo_97522.Constructible.union hKp_c hKe_c2 hinf_c⟩

lemma constructible_cycle {r : ℕ} (hr : 3 ≤ r)
    (σ : Equiv.Perm (Fin r)) (p : ℕ → Fin r)
    (hp_step : ∀ k : ℕ, p (k + 1) = σ (p k))
    (hp_period : p r = p 0)
    (hp_inj : ∀ a < r, ∀ b < r, p a = p b → a = b)
    (hp_surj : ∀ v : Fin r, ∃ i < r, p i = v)
    (K : PreAbstractSimplicialComplex (Fin r))
    (hK_faces : K.faces =
      {f : Finset (Fin r) | (∃ v : Fin r, f = {v}) ∨ (∃ v : Fin r, f = {v, σ v})}) :
    OMA.S_mo_97522.Constructible 2 K := by
  have hm1 : 1 ≤ r - 1 := by omega
  have hinj_m : ∀ a ≤ r - 1, ∀ b ≤ r - 1, p a = p b → a = b :=
    fun a ha b hb h => hp_inj a (by omega) b (by omega) h
  obtain ⟨Kp, hKp_f, hKp_c⟩ := exists_constructible_path p (r - 1) hm1 hinj_m
  have hne_close : p (r - 1) ≠ p 0 := fun h => by
    have := hp_inj (r - 1) (by omega) 0 (by omega) h
    omega
  obtain ⟨Ke, hKe_f, hKe_c⟩ := exists_simplex_complex ({p (r - 1), p 0} : Finset (Fin r))
  have hKe_c2 : OMA.S_mo_97522.Constructible 2 Ke :=
    constructible_congr (Finset.card_pair hne_close) rfl hKe_c
  have hKe_f' : Ke.faces =
      {f | f = {p (r - 1)} ∨ f = {p 0} ∨ f = {p (r - 1), p 0}} := by
    rw [hKe_f]
    ext f
    exact subset_pair_nonempty_iff f
  have hinf_f : (Kp ⊓ Ke).faces = {({p (r - 1)} : Finset (Fin r)), ({p 0} : Finset (Fin r))} := by
    change Kp.faces ∩ Ke.faces = _
    rw [hKp_f, hKe_f']
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, (rfl | rfl | rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rcases h1 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
        · have hcard := congr_arg Finset.card heq
          rw [Finset.card_pair hne_close, Finset.card_singleton] at hcard
          omega
        · have hp0_mem : p 0 ∈ ({p i, p (i + 1)} : Finset (Fin r)) := by
            rw [← heq]; simp
          have hpr_mem : p (r - 1) ∈ ({p i, p (i + 1)} : Finset (Fin r)) := by
            rw [← heq]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at hp0_mem hpr_mem
          have hi0 : i = 0 := by
            rcases hp0_mem with h | h
            · exact (hp_inj 0 (by omega) i (by omega) h).symm
            · have := hp_inj 0 (by omega) (i + 1) (by omega) h
              omega
          rw [hi0] at hpr_mem
          rcases hpr_mem with h | h
          · have := hp_inj (r - 1) (by omega) 0 (by omega) h
            omega
          · have := hp_inj (r - 1) (by omega) 1 (by omega) h
            omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨r - 1, le_rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨Or.inl ⟨0, by omega, rfl⟩, Or.inr (Or.inl rfl)⟩
  have hinf_c : OMA.S_mo_97522.Constructible 1 (Kp ⊓ Ke) :=
    constructible_two_vertices hne_close (Kp ⊓ Ke) hinf_f
  have hunion_c := OMA.S_mo_97522.Constructible.union hKp_c hKe_c2 hinf_c
  refine constructible_congr rfl ?_ hunion_c
  change Kp.faces ∪ Ke.faces = K.faces
  rw [hKp_f, hKe_f', hK_faces]
  ext f
  simp only [Set.mem_union, Set.mem_ofPred]
  constructor
  · rintro ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | (rfl | rfl | rfl))
    · exact Or.inl ⟨p i, rfl⟩
    · rw [hp_step i]
      exact Or.inr ⟨p i, rfl⟩
    · exact Or.inl ⟨p (r - 1), rfl⟩
    · exact Or.inl ⟨p 0, rfl⟩
    · have hclose : p 0 = σ (p (r - 1)) := by
        have hstep := hp_step (r - 1)
        have hr_eq : r - 1 + 1 = r := by omega
        rw [hr_eq, hp_period] at hstep
        exact hstep
      rw [hclose]
      exact Or.inr ⟨p (r - 1), rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := hp_surj v
      exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := hp_surj v
      by_cases hir : i < r - 1
      · rw [← hp_step i]
        exact Or.inl (Or.inr ⟨i, hir, rfl⟩)
      · have hir_eq : i = r - 1 := by omega
        rw [hir_eq, ← hp_step (r - 1)]
        have hr_eq : r - 1 + 1 = r := by omega
        rw [hr_eq, hp_period]
        exact Or.inr (Or.inr (Or.inr rfl))

-- Part 3: Unconditional Proofs of Dimensions d = 0, d = 1, and d = 2

lemma case_d_eq_zero (r : ℕ) (rays : Fin r → (Fin 0 → ℝ))
    (K : AbstractSimplicialComplex (Fin r))
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) :
    OMA.S_mo_97522.Constructible 0 K.toPreAbstractSimplicialComplex := by
  apply constructible_empty
  ext face
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hface
  have hne := fan_face_nonempty K hface
  have hle := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hface)
  have hpos := Finset.card_pos.mpr hne
  omega

lemma case_d_eq_one (r : ℕ) (rays : Fin r → (Fin 1 → ℝ))
    (K : AbstractSimplicialComplex (Fin r))
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) :
    OMA.S_mo_97522.Constructible 1 K.toPreAbstractSimplicialComplex := by
  have hface_sing : ∀ face ∈ K.faces, ∃ i : Fin r, face = {i} := by
    intro face hface
    have hpos := Finset.card_pos.mpr (fan_face_nonempty K hface)
    have hle := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hface)
    exact Finset.card_eq_one.mp (by omega)
  have hex_pos : ∃ iPos : Fin r, 0 < rays iPos 0 := by
    let ePos : Fin 1 → ℝ := fun _ => 1
    obtain ⟨face, hface, hmem⟩ := hfan.2.2 ePos
    rw [Set.mem_insert_iff] at hface
    rcases hface with rfl | hfaceK
    · rw [mem_faceCone_empty] at hmem
      have h1 : (1 : ℝ) = 0 := congr_fun hmem 0
      linarith
    · obtain ⟨i, rfl⟩ := hface_sing face hfaceK
      rw [mem_faceCone_singleton] at hmem
      rcases hmem with ⟨t, ht, htx⟩
      have h1 : t * rays i 0 = 1 := congr_fun htx 0
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp at h1
        · exact hpos
      exact ⟨i, by nlinarith⟩
  have hex_neg : ∃ iNeg : Fin r, rays iNeg 0 < 0 := by
    let eNeg : Fin 1 → ℝ := fun _ => -1
    obtain ⟨face, hface, hmem⟩ := hfan.2.2 eNeg
    rw [Set.mem_insert_iff] at hface
    rcases hface with rfl | hfaceK
    · rw [mem_faceCone_empty] at hmem
      have h1 : (-1 : ℝ) = 0 := congr_fun hmem 0
      linarith
    · obtain ⟨i, rfl⟩ := hface_sing face hfaceK
      rw [mem_faceCone_singleton] at hmem
      rcases hmem with ⟨t, ht, htx⟩
      have h1 : t * rays i 0 = -1 := congr_fun htx 0
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp at h1
        · exact hpos
      exact ⟨i, by nlinarith⟩
  obtain ⟨iPos, hiPos⟩ := hex_pos
  obtain ⟨iNeg, hiNeg⟩ := hex_neg
  have hne_pn : iPos ≠ iNeg := fun h => by
    rw [h] at hiPos
    linarith
  have hall_rays : ∀ j : Fin r, j = iPos ∨ j = iNeg := by
    intro j
    have hj_ne : rays j 0 ≠ 0 := by
      intro h0
      apply fan_ray_ne_zero hfan j
      ext k
      fin_cases k
      exact h0
    rcases lt_trichotomy (rays j 0) 0 with hj_neg | hj_zero | hj_pos
    · right
      by_contra hj_ne_neg
      apply fan_ray_notMem_other_cone hfan j
        (Set.mem_insert_of_mem ∅ (K.singleton_mem iNeg))
        (by simp [hj_ne_neg])
      rw [mem_faceCone_singleton]
      refine ⟨rays j 0 / rays iNeg 0, div_nonneg_of_nonpos (le_of_lt hj_neg) (le_of_lt hiNeg), ?_⟩
      ext k
      fin_cases k
      simp [Pi.smul_apply, div_mul_cancel₀ _ (ne_of_lt hiNeg)]
    · exact False.elim (hj_ne hj_zero)
    · left
      by_contra hj_ne_pos
      apply fan_ray_notMem_other_cone hfan j
        (Set.mem_insert_of_mem ∅ (K.singleton_mem iPos))
        (by simp [hj_ne_pos])
      rw [mem_faceCone_singleton]
      refine ⟨rays j 0 / rays iPos 0, div_nonneg (le_of_lt hj_pos) (le_of_lt hiPos), ?_⟩
      ext k
      fin_cases k
      simp [Pi.smul_apply, div_mul_cancel₀ _ (ne_of_gt hiPos)]
  refine constructible_two_vertices hne_pn K.toPreAbstractSimplicialComplex ?_
  ext face
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hface
    obtain ⟨j, rfl⟩ := hface_sing face hface
    rcases hall_rays j with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact K.singleton_mem iPos
    · exact K.singleton_mem iNeg

-- 2D determinant & closedness helpers for d = 2

lemma normSq_pos_2d {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  ext k
  fin_cases k
  · exact h0
  · exact h1

lemma det2_ne_zero_of_linIndep {r : ℕ} {rays : Fin r → (Fin 2 → ℝ)}
    {i j : Fin r} (hij : i ≠ j)
    (hli : LinearIndependent ℝ (fun k : ↥({i, j} : Finset (Fin r)) => rays k.1)) :
    rays i 0 * rays j 1 - rays i 1 * rays j 0 ≠ 0 := by
  intro hdet
  have hvi_ne : rays i ≠ 0 :=
    hli.ne_zero ⟨i, by simp⟩
  let u : ↥({i, j} : Finset (Fin r)) := ⟨i, by simp⟩
  let w : ↥({i, j} : Finset (Fin r)) := ⟨j, by simp⟩
  have huw : u ≠ w := fun h => hij (congr_arg Subtype.val h)
  by_cases hi0 : rays i 0 ≠ 0
  · have hrel : rays i 0 • rays j + (-rays j 0) • rays i = 0 := by
      ext k
      fin_cases k
      · simp; ring
      · simp
        linarith
    have hf := (Fintype.linearIndependent_iff.mp hli)
      (fun z => if z = u then -rays j 0 else rays i 0)
      (by
        rw [Fintype.sum_eq_add u w huw (fun z ⟨hzu, hzw⟩ => by
          rcases z with ⟨zval, hzmem⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hzmem
          rcases hzmem with rfl | rfl
          · exact False.elim (hzu rfl)
          · exact False.elim (hzw rfl))]
        simp only [↓reduceIte, if_neg huw.symm]
        rw [add_comm]
        exact hrel)
      w
    simp only [if_neg huw.symm] at hf
    exact hi0 hf
  · push Not at hi0
    have hi1 : rays i 1 ≠ 0 := by
      intro hi1
      apply hvi_ne
      ext k
      fin_cases k
      · exact hi0
      · exact hi1
    have hj0 : rays j 0 = 0 := by
      have : -rays i 1 * rays j 0 = 0 := by
        rw [← hdet, hi0]
        ring
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hi1)
    have hrel : rays i 1 • rays j + (-rays j 1) • rays i = 0 := by
      ext k
      fin_cases k
      · simp [hi0, hj0]
      · simp; ring
    have hf := (Fintype.linearIndependent_iff.mp hli)
      (fun z => if z = u then -rays j 1 else rays i 1)
      (by
        rw [Fintype.sum_eq_add u w huw (fun z ⟨hzu, hzw⟩ => by
          rcases z with ⟨zval, hzmem⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hzmem
          rcases hzmem with rfl | rfl
          · exact False.elim (hzu rfl)
          · exact False.elim (hzw rfl))]
        simp only [↓reduceIte, if_neg huw.symm]
        rw [add_comm]
        exact hrel)
      w
    simp only [if_neg huw.symm] at hf
    exact hi1 hf

lemma mem_faceCone_pair_cramer {r : ℕ} (rays : Fin r → (Fin 2 → ℝ))
    {i j : Fin r} (hij : i ≠ j)
    (hdet : rays i 0 * rays j 1 - rays i 1 * rays j 0 ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ OMA.S_mo_97522.faceCone rays {i, j} ↔
      0 ≤ (x 0 * rays j 1 - x 1 * rays j 0) / (rays i 0 * rays j 1 - rays i 1 * rays j 0) ∧
      0 ≤ (rays i 0 * x 1 - rays i 1 * x 0) / (rays i 0 * rays j 1 - rays i 1 * rays j 0) := by
  rw [mem_faceCone_pair rays hij]
  set Δ := rays i 0 * rays j 1 - rays i 1 * rays j 0
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    have hs_eq : ((s • rays i + t • rays j) 0 * rays j 1 -
        (s • rays i + t • rays j) 1 * rays j 0) = s * Δ := by
      simp [Δ]; ring
    have ht_eq : (rays i 0 * (s • rays i + t • rays j) 1 -
        rays i 1 * (s • rays i + t • rays j) 0) = t * Δ := by
      simp [Δ]; ring
    rw [hs_eq, ht_eq, mul_div_cancel_right₀ s hdet, mul_div_cancel_right₀ t hdet]
    exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    refine ⟨(x 0 * rays j 1 - x 1 * rays j 0) / Δ,
      (rays i 0 * x 1 - rays i 1 * x 0) / Δ, hs, ht, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ((x 0 * rays j 1 - x 1 * rays j 0) / Δ) * rays i 0 +
            ((rays i 0 * x 1 - rays i 1 * x 0) / Δ) * rays j 0
        _ = (x 0 * Δ) / Δ := by dsimp only [Δ]; ring
        _ = x 0 := mul_div_cancel_right₀ (x 0) hdet
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ((x 0 * rays j 1 - x 1 * rays j 0) / Δ) * rays i 1 +
            ((rays i 0 * x 1 - rays i 1 * x 0) / Δ) * rays j 1
        _ = (x 1 * Δ) / Δ := by dsimp only [Δ]; ring
        _ = x 1 := mul_div_cancel_right₀ (x 1) hdet

lemma isClosed_faceCone_2d {r : ℕ} {rays : Fin r → (Fin 2 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K)
    {face : Finset (Fin r)} (hface : face ∈ insert ∅ K.faces) :
    IsClosed (OMA.S_mo_97522.faceCone rays face : Set (Fin 2 → ℝ)) := by
  have hle : face.card ≤ 2 := fan_face_card_le hfan hface
  have hcases : face.card = 0 ∨ face.card = 1 ∨ face.card = 2 := by omega
  rcases hcases with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero.mp hc0]
    have heq : (OMA.S_mo_97522.faceCone rays ∅ : Set (Fin 2 → ℝ)) = {0} := by
      ext x
      exact mem_faceCone_empty rays x
    rw [heq]
    exact isClosed_singleton
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    have hnorm := normSq_pos_2d (fan_ray_ne_zero hfan i)
    have heq : (OMA.S_mo_97522.faceCone rays {i} : Set (Fin 2 → ℝ)) =
        {x | 0 ≤ x 0 * rays i 0 + x 1 * rays i 1} ∩
        {x | x = ((x 0 * rays i 0 + x 1 * rays i 1) / (rays i 0 ^ 2 + rays i 1 ^ 2)) • rays i} := by
      ext x
      change x ∈ OMA.S_mo_97522.faceCone rays {i} ↔ _
      rw [mem_faceCone_singleton, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hdot : (t • rays i) 0 * rays i 0 + (t • rays i) 1 * rays i 1 =
            t * (rays i 0 ^ 2 + rays i 1 ^ 2) := by
          simp; ring
        rw [hdot, mul_div_cancel_right₀ t (ne_of_gt hnorm)]
        exact ⟨mul_nonneg ht (le_of_lt hnorm), rfl⟩
      · rintro ⟨hdot_nn, hx_eq⟩
        exact ⟨(x 0 * rays i 0 + x 1 * rays i 1) / (rays i 0 ^ 2 + rays i 1 ^ 2),
          div_nonneg hdot_nn (le_of_lt hnorm), hx_eq.symm⟩
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq continuous_id (by fun_prop)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
    have hdet := det2_ne_zero_of_linIndep hij (hfan.1 {i, j} hface)
    have heq : (OMA.S_mo_97522.faceCone rays {i, j} : Set (Fin 2 → ℝ)) =
        {x | 0 ≤ (x 0 * rays j 1 - x 1 * rays j 0) /
          (rays i 0 * rays j 1 - rays i 1 * rays j 0)} ∩
        {x | 0 ≤ (rays i 0 * x 1 - rays i 1 * x 0) /
          (rays i 0 * rays j 1 - rays i 1 * rays j 0)} := by
      ext x
      change x ∈ OMA.S_mo_97522.faceCone rays {i, j} ↔ _
      rw [mem_faceCone_pair_cramer rays hij hdet, Set.mem_inter_iff,
        Set.mem_ofPred, Set.mem_ofPred]
    rw [heq]
    exact IsClosed.inter
      (isClosed_le continuous_const (by fun_prop))
      (isClosed_le continuous_const (by fun_prop))

lemma exists_unique_pos_neighbor_2d {r : ℕ} {rays : Fin r → (Fin 2 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) (i : Fin r) :
    ∃! j : Fin r, ({i, j} : Finset (Fin r)) ∈ K.faces ∧
      0 < rays i 0 * rays j 1 - rays i 1 * rays j 0 := by
  let nVec : Fin 2 → ℝ := fun k => if k = 0 then -rays i 1 else rays i 0
  have hnorm : 0 < rays i 0 ^ 2 + rays i 1 ^ 2 := normSq_pos_2d (fan_ray_ne_zero hfan i)
  have hdet_n : rays i 0 * nVec 1 - rays i 1 * nVec 0 = rays i 0 ^ 2 + rays i 1 ^ 2 := by
    simp [nVec]; ring
  let BadFaces : Finset (Finset (Fin r)) :=
    Finset.univ.powerset.filter (fun f => f ∈ insert ∅ K.faces ∧ i ∉ f)
  let BadSet : Set (Fin 2 → ℝ) :=
    ⋃ f ∈ BadFaces, (OMA.S_mo_97522.faceCone rays f : Set (Fin 2 → ℝ))
  have hBad_closed : IsClosed BadSet := by
    refine isClosed_biUnion_finset (fun f hf => ?_)
    exact isClosed_faceCone_2d hfan (Finset.mem_filter.mp hf).2.1
  have hi_not_Bad : rays i ∉ BadSet := by
    simp only [BadSet, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    exact fan_ray_notMem_other_cone hfan i hf'.1 hf'.2
  let γ : ℝ → (Fin 2 → ℝ) := fun t => rays i + t • nVec
  have hγ_cont : Continuous γ := by fun_prop
  have hopen_pre : IsOpen (γ ⁻¹' BadSetᶜ) := hBad_closed.isOpen_compl.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' BadSetᶜ := by
    simpa [γ] using hi_not_Bad
  rw [Metric.isOpen_iff] at hopen_pre
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hopen_pre 0 h0_mem
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_not_Bad : γ t₀ ∉ BadSet := by
    have hdist : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp only [t₀]
      linarith
    exact hδ_ball hdist
  obtain ⟨f₀, hf₀_faces, hmem₀⟩ := hfan.2.2 (γ t₀)
  have hi_in_f₀ : i ∈ f₀ := by
    by_contra hi_not
    have hf₀_Bad : f₀ ∈ BadFaces :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f₀), hf₀_faces, hi_not⟩
    exact ht₀_not_Bad (Set.mem_biUnion hf₀_Bad hmem₀)
  have hf₀_K : f₀ ∈ K.faces := by
    rw [Set.mem_insert_iff] at hf₀_faces
    rcases hf₀_faces with rfl | hK
    · exact False.elim (Finset.notMem_empty i hi_in_f₀)
    · exact hK
  have hdet_γ : ∀ t : ℝ,
      rays i 0 * (γ t) 1 - rays i 1 * (γ t) 0 = t * (rays i 0 ^ 2 + rays i 1 ^ 2) := by
    intro t
    simp [γ, nVec]
    ring
  have hf₀_ne_sing : f₀ ≠ {i} := by
    rintro rfl
    rw [mem_faceCone_singleton] at hmem₀
    rcases hmem₀ with ⟨s, _, hsx⟩
    have h1 := hdet_γ t₀
    rw [← hsx] at h1
    have h0 : rays i 0 * (s • rays i) 1 - rays i 1 * (s • rays i) 0 = 0 := by
      simp; ring
    rw [h0] at h1
    nlinarith
  have hf₀_card : f₀.card = 2 := by
    have hle := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hf₀_K)
    have hgt : 1 < f₀.card := by
      by_contra hle1
      have hle1' : f₀.card ≤ 1 := not_lt.mp hle1
      have hpos : 1 ≤ f₀.card := Finset.card_pos.mpr ⟨i, hi_in_f₀⟩
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1' hpos)
      rw [Finset.mem_singleton] at hi_in_f₀
      subst hi_in_f₀
      exact hf₀_ne_sing rfl
    omega
  obtain ⟨u, w, huw, hf₀_eq⟩ := Finset.card_eq_two.mp hf₀_card
  have hex_j : ∃ j : Fin r, j ≠ i ∧ f₀ = {i, j} := by
    rw [hf₀_eq, Finset.mem_insert, Finset.mem_singleton] at hi_in_f₀
    rcases hi_in_f₀ with rfl | rfl
    · exact ⟨w, huw.symm, hf₀_eq⟩
    · exact ⟨u, huw, by rw [hf₀_eq, Finset.pair_comm]⟩
  obtain ⟨j₀, hj₀_ne, rfl⟩ := hex_j
  have hdet₀_ne := det2_ne_zero_of_linIndep hj₀_ne.symm
    (hfan.1 {i, j₀} (Set.mem_insert_of_mem ∅ hf₀_K))
  have hdet₀_pos : 0 < rays i 0 * rays j₀ 1 - rays i 1 * rays j₀ 0 := by
    have hcram := (mem_faceCone_pair_cramer rays hj₀_ne.symm hdet₀_ne (γ t₀)).mp hmem₀
    have h2 := hcram.2
    rw [hdet_γ t₀] at h2
    have hnum_pos : 0 < t₀ * (rays i 0 ^ 2 + rays i 1 ^ 2) := mul_pos ht₀_pos hnorm
    by_contra hle
    push Not at hle
    have hlt : rays i 0 * rays j₀ 1 - rays i 1 * rays j₀ 0 < 0 :=
      lt_of_le_of_ne hle hdet₀_ne
    have hneg : t₀ * (rays i 0 ^ 2 + rays i 1 ^ 2) /
        (rays i 0 * rays j₀ 1 - rays i 1 * rays j₀ 0) < 0 :=
      div_neg_of_pos_of_neg hnum_pos hlt
    linarith
  refine ⟨j₀, ⟨hf₀_K, hdet₀_pos⟩, ?_⟩
  rintro j₁ ⟨hf₁_K, hdet₁_pos⟩
  by_contra hj₁_ne_j₀
  have hj₁_ne_i : j₁ ≠ i := by
    intro heq
    rw [heq] at hdet₁_pos
    linarith
  set Δ₀ := rays i 0 * rays j₀ 1 - rays i 1 * rays j₀ 0
  set Δ₁ := rays i 0 * rays j₁ 1 - rays i 1 * rays j₁ 0
  let a₀ : ℝ := (nVec 0 * rays j₀ 1 - nVec 1 * rays j₀ 0) / Δ₀
  let a₁ : ℝ := (nVec 0 * rays j₁ 1 - nVec 1 * rays j₁ 0) / Δ₁
  let t₁ : ℝ := 1 / (2 * (|a₀| + |a₁| + 1))
  have hdenom_pos : 0 < 2 * (|a₀| + |a₁| + 1) := by positivity
  have ht₁_pos : 0 < t₁ := div_pos one_pos hdenom_pos
  have ht₁_a₀ : 0 ≤ 1 + t₁ * a₀ := by
    have hle : |t₁ * a₀| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht₁_pos]
      dsimp [t₁]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hdenom_pos two_pos]
      linarith [abs_nonneg a₀, abs_nonneg a₁]
    linarith [(abs_le.mp hle).1]
  have ht₁_a₁ : 0 ≤ 1 + t₁ * a₁ := by
    have hle : |t₁ * a₁| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht₁_pos]
      dsimp [t₁]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hdenom_pos two_pos]
      linarith [abs_nonneg a₀, abs_nonneg a₁]
    linarith [(abs_le.mp hle).1]
  have hmem_c₀ : γ t₁ ∈ OMA.S_mo_97522.faceCone rays {i, j₀} := by
    rw [mem_faceCone_pair_cramer rays hj₀_ne.symm (ne_of_gt hdet₀_pos)]
    refine ⟨?_, ?_⟩
    · have hnum : ((γ t₁) 0 * rays j₀ 1 - (γ t₁) 1 * rays j₀ 0) / Δ₀ = 1 + t₁ * a₀ := by
        have hlin : (rays i 0 + t₁ * nVec 0) * rays j₀ 1 -
            (rays i 1 + t₁ * nVec 1) * rays j₀ 0 =
            Δ₀ + t₁ * (nVec 0 * rays j₀ 1 - nVec 1 * rays j₀ 0) := by
          dsimp [Δ₀]; ring
        change ((rays i 0 + t₁ * nVec 0) * rays j₀ 1 -
            (rays i 1 + t₁ * nVec 1) * rays j₀ 0) / Δ₀ = 1 + t₁ * a₀
        dsimp only [a₀]
        rw [hlin, add_div, div_self (ne_of_gt hdet₀_pos), mul_div_assoc]
      rwa [hnum]
    · rw [hdet_γ t₁]
      exact div_nonneg (le_of_lt (mul_pos ht₁_pos hnorm)) (le_of_lt hdet₀_pos)
  have hmem_c₁ : γ t₁ ∈ OMA.S_mo_97522.faceCone rays {i, j₁} := by
    rw [mem_faceCone_pair_cramer rays hj₁_ne_i.symm (ne_of_gt hdet₁_pos)]
    refine ⟨?_, ?_⟩
    · have hnum : ((γ t₁) 0 * rays j₁ 1 - (γ t₁) 1 * rays j₁ 0) / Δ₁ = 1 + t₁ * a₁ := by
        have hlin : (rays i 0 + t₁ * nVec 0) * rays j₁ 1 -
            (rays i 1 + t₁ * nVec 1) * rays j₁ 0 =
            Δ₁ + t₁ * (nVec 0 * rays j₁ 1 - nVec 1 * rays j₁ 0) := by
          dsimp [Δ₁]; ring
        change ((rays i 0 + t₁ * nVec 0) * rays j₁ 1 -
            (rays i 1 + t₁ * nVec 1) * rays j₁ 0) / Δ₁ = 1 + t₁ * a₁
        dsimp only [a₁]
        rw [hlin, add_div, div_self (ne_of_gt hdet₁_pos), mul_div_assoc]
      rwa [hnum]
    · rw [hdet_γ t₁]
      exact div_nonneg (le_of_lt (mul_pos ht₁_pos hnorm)) (le_of_lt hdet₁_pos)
  have hinf : γ t₁ ∈ OMA.S_mo_97522.faceCone rays {i, j₀} ⊓
      OMA.S_mo_97522.faceCone rays {i, j₁} := ⟨hmem_c₀, hmem_c₁⟩
  rw [hfan.2.1 {i, j₀} (Set.mem_insert_of_mem ∅ hf₀_K)
    {i, j₁} (Set.mem_insert_of_mem ∅ hf₁_K)] at hinf
  have hinter : ({i, j₀} : Finset (Fin r)) ∩ {i, j₁} = {i} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz1, hz2⟩
      rcases hz1 with hzi | hzj0
      · exact hzi
      · rcases hz2 with hzi | hzj1
        · exact hzi
        · exfalso
          apply hj₁_ne_j₀
          rw [← hzj1, hzj0]
    · intro hzi
      rw [hzi]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hinter, mem_faceCone_singleton] at hinf
  rcases hinf with ⟨s, _, hsx⟩
  have h1 := hdet_γ t₁
  rw [← hsx] at h1
  have h0 : rays i 0 * (s • rays i) 1 - rays i 1 * (s • rays i) 0 = 0 := by
    simp; ring
  rw [h0] at h1
  nlinarith

lemma exists_unique_neg_neighbor_2d {r : ℕ} {rays : Fin r → (Fin 2 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) (i : Fin r) :
    ∃! j : Fin r, ({i, j} : Finset (Fin r)) ∈ K.faces ∧
      rays i 0 * rays j 1 - rays i 1 * rays j 0 < 0 := by
  let refl : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v k => if k = 0 then v 0 else -v 1
      map_add' := fun u w => by
        ext k; fin_cases k
        · simp
        · simp; ring
      map_smul' := fun c u => by
        ext k; fin_cases k
        · simp
        · simp
      invFun := fun v k => if k = 0 then v 0 else -v 1
      left_inv := fun v => by
        ext k; fin_cases k <;> simp
      right_inv := fun v => by
        ext k; fin_cases k <;> simp }
  have hfan' := isCompleteSimplicialFan_comp_linearEquiv hfan refl
  obtain ⟨j₀, ⟨hf₀, hpos₀⟩, hunique⟩ := exists_unique_pos_neighbor_2d hfan' i
  have hdet_refl : ∀ j : Fin r,
      (refl (rays i)) 0 * (refl (rays j)) 1 - (refl (rays i)) 1 * (refl (rays j)) 0 =
        -(rays i 0 * rays j 1 - rays i 1 * rays j 0) := by
    intro j
    simp [refl]
    ring
  rw [hdet_refl j₀] at hpos₀
  refine ⟨j₀, ⟨hf₀, by linarith⟩, fun j₁ ⟨hf₁, hneg₁⟩ => ?_⟩
  apply hunique j₁
  refine ⟨hf₁, ?_⟩
  rw [hdet_refl j₁]
  linarith

lemma no_closed_partition_Icc {A B : Set ℝ}
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (h0 : (0 : ℝ) ∈ A) (h1 : (1 : ℝ) ∈ B)
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A ∨ t ∈ B)
    (hdisj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (t ∈ A ∧ t ∈ B)) :
    False := by
  let S : Set ℝ := A ∩ Set.Icc 0 1
  have hS_closed : IsClosed S := hA_closed.inter isClosed_Icc
  have hS_ne : S.Nonempty := ⟨0, h0, by simp⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.2.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne_one : t₀ ≠ 1 := fun h => by
    have h1A : (1 : ℝ) ∈ A := by
      have := ht₀_mem.1
      rwa [h] at this
    exact hdisj 1 (by simp) ⟨h1A, h1⟩
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2.2 ht₀_ne_one
  have ht₀_not_B : t₀ ∉ B := fun hB => hdisj t₀ ht₀_mem.2 ⟨ht₀_mem.1, hB⟩
  have hopen := hB_closed.isOpen_compl
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε_pos, hball⟩ := hopen t₀ ht₀_not_B
  let t₁ : ℝ := min 1 (t₀ + ε / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_one (by linarith)
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans ht₀_mem.2.1 (le_of_lt ht₀_lt_t₁), min_le_left 1 _⟩
  have ht₁_not_B : t₁ ∉ B := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
    have hle : t₁ - t₀ ≤ ε / 2 := by
      have : t₁ ≤ t₀ + ε / 2 := min_le_right 1 _
      linarith
    linarith
  have ht₁_A : t₁ ∈ A := (hcov t₁ ht₁_Icc).resolve_right ht₁_not_B
  have ht₁_le_t₀ : t₁ ≤ t₀ := le_csSup hS_bdd ⟨ht₁_A, ht₁_Icc⟩
  linarith

lemma case_d_eq_two (r : ℕ) (rays : Fin r → (Fin 2 → ℝ))
    (K : AbstractSimplicialComplex (Fin r))
    (hfan : OMA.S_mo_97522.IsCompleteSimplicialFan rays K) :
    OMA.S_mo_97522.Constructible 2 K.toPreAbstractSimplicialComplex := by
  -- 1. Build the cyclic angular neighbor permutation sigma : Perm (Fin r)
  let σFun : Fin r → Fin r := fun i => (exists_unique_pos_neighbor_2d hfan i).choose
  have hσ_spec : ∀ i : Fin r,
      ({i, σFun i} : Finset (Fin r)) ∈ K.faces ∧
      0 < rays i 0 * rays (σFun i) 1 - rays i 1 * rays (σFun i) 0 :=
    fun i => (exists_unique_pos_neighbor_2d hfan i).choose_spec.1
  have hσ_uniq : ∀ (i j : Fin r),
      ({i, j} : Finset (Fin r)) ∈ K.faces →
      0 < rays i 0 * rays j 1 - rays i 1 * rays j 0 → j = σFun i :=
    fun i j h1 h2 => (exists_unique_pos_neighbor_2d hfan i).choose_spec.2 j ⟨h1, h2⟩
  let τFun : Fin r → Fin r := fun i => (exists_unique_neg_neighbor_2d hfan i).choose
  have hτ_spec : ∀ i : Fin r,
      ({i, τFun i} : Finset (Fin r)) ∈ K.faces ∧
      rays i 0 * rays (τFun i) 1 - rays i 1 * rays (τFun i) 0 < 0 :=
    fun i => (exists_unique_neg_neighbor_2d hfan i).choose_spec.1
  have hτ_uniq : ∀ (i j : Fin r),
      ({i, j} : Finset (Fin r)) ∈ K.faces →
      rays i 0 * rays j 1 - rays i 1 * rays j 0 < 0 → j = τFun i :=
    fun i j h1 h2 => (exists_unique_neg_neighbor_2d hfan i).choose_spec.2 j ⟨h1, h2⟩
  have hτ_σ : ∀ i : Fin r, τFun (σFun i) = i := by
    intro i
    symm
    apply hτ_uniq (σFun i) i
    · rw [Finset.pair_comm]
      exact (hσ_spec i).1
    · have h := (hσ_spec i).2
      linarith
  have hσ_τ : ∀ i : Fin r, σFun (τFun i) = i := by
    intro i
    symm
    apply hσ_uniq (τFun i) i
    · rw [Finset.pair_comm]
      exact (hτ_spec i).1
    · have h := (hτ_spec i).2
      linarith
  let σ : Equiv.Perm (Fin r) :=
    { toFun := σFun
      invFun := τFun
      left_inv := hτ_σ
      right_inv := hσ_τ }
  -- 2. Characterize all faces of K: singletons {v} and directed edges {v, sigma v}
  have hK_faces : K.faces =
      {f : Finset (Fin r) | (∃ v : Fin r, f = {v}) ∨ (∃ v : Fin r, f = {v, σ v})} := by
    ext f
    simp only [Set.mem_ofPred]
    constructor
    · intro hf
      have hpos := Finset.card_pos.mpr (fan_face_nonempty K hf)
      have hle := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hf)
      have h12 : f.card = 1 ∨ f.card = 2 := by omega
      rcases h12 with hc1 | hc2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        exact Or.inl ⟨v, rfl⟩
      · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc2
        have hdet := det2_ne_zero_of_linIndep huw
          (hfan.1 {u, w} (Set.mem_insert_of_mem ∅ hf))
        rcases lt_or_gt_of_ne hdet with hneg | hpos_det
        · have hu : u = σ w := hσ_uniq w u (by rwa [Finset.pair_comm]) (by linarith)
          rw [hu, Finset.pair_comm]
          exact Or.inr ⟨w, rfl⟩
        · have hw : w = σ u := hσ_uniq u w hf hpos_det
          rw [hw]
          exact Or.inr ⟨u, rfl⟩
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · exact K.singleton_mem v
      · exact (hσ_spec v).1
  -- 3. Prove Fin r is nonempty and r >= 3
  obtain ⟨f_max, hf_max_in, hf_max_card⟩ := fan_exists_facet_card_eq hfan
  obtain ⟨u₀, w₀, huw₀, hf_max_eq⟩ := Finset.card_eq_two.mp hf_max_card
  have hi₀_ne_σ : ∀ i : Fin r, σ i ≠ i := by
    intro i heq
    have h := (hσ_spec i).2
    change 0 < rays i 0 * rays (σ i) 1 - rays i 1 * rays (σ i) 0 at h
    rw [heq] at h
    linarith
  have hi₀_ne_σ2 : ∀ i : Fin r, σ (σ i) ≠ i := by
    intro i heq
    have h1 := (hσ_spec i).2
    have h2 := (hσ_spec (σ i)).2
    change 0 < rays i 0 * rays (σ i) 1 - rays i 1 * rays (σ i) 0 at h1
    change 0 < rays (σ i) 0 * rays (σ (σ i)) 1 - rays (σ i) 1 * rays (σ (σ i)) 0 at h2
    rw [heq] at h2
    linarith
  have hr3 : 3 ≤ r := by
    let T3 : Finset (Fin r) := {u₀, σ u₀, σ (σ u₀)}
    have h1 : u₀ ∉ ({σ u₀, σ (σ u₀)} : Finset (Fin r)) := by
      simp [(hi₀_ne_σ u₀).symm, (hi₀_ne_σ2 u₀).symm]
    have h2 : σ u₀ ∉ ({σ (σ u₀)} : Finset (Fin r)) := by
      simp [(hi₀_ne_σ (σ u₀)).symm]
    have hcard3 : T3.card = 3 := by
      dsimp [T3]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hle_r : T3.card ≤ r := (Finset.card_le_univ T3).trans (by simp)
    omega
  -- 4. Prove sigma acts transitively on Fin r via connectedness of [0, 1]
  let Orb : Finset (Fin r) := Finset.univ.filter (fun v => ∃ k : ℕ, (σ^[k]) u₀ = v)
  have hu₀_Orb : u₀ ∈ Orb := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, 0, rfl⟩
  have hOrb_σ : ∀ v ∈ Orb, σ v ∈ Orb := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    rcases hv.2 with ⟨k, rfl⟩
    exact ⟨Finset.mem_univ _, k + 1, Function.iterate_succ_apply' σ k u₀⟩
  have hOrb_inv : ∀ v : Fin r, σ v ∈ Orb → v ∈ Orb := by
    intro v hσv
    rw [Finset.mem_filter] at hσv ⊢
    rcases hσv.2 with ⟨k, hk⟩
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (r + 1) => (σ^[t.1]) v) (by simp)
    have hper_v : ∃ d : ℕ, 0 < d ∧ (σ^[d]) v = v := by
      by_cases hlt : a.1 < b.1
      · refine ⟨b.1 - a.1, by omega, σ.injective.iterate a.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hab_eq.symm
      · have hlt' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hlt)
          (fun h => hab_ne (Fin.ext h.symm))
        refine ⟨a.1 - b.1, by omega, σ.injective.iterate b.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt')]
        exact hab_eq
    obtain ⟨d, hd_pos, hd_eq⟩ := hper_v
    refine ⟨Finset.mem_univ _, (d - 1) + k, ?_⟩
    rw [Function.iterate_add_apply, hk, ← Function.iterate_succ_apply (σ : Fin r → Fin r) (d - 1) v]
    change ((σ : Fin r → Fin r)^[(d - 1) + 1]) v = v
    rw [Nat.sub_add_cancel hd_pos, hd_eq]
  have hface_split : ∀ f ∈ insert ∅ K.faces, f ⊆ Orb ∨ Disjoint f Orb := by
    intro f hf
    rw [Set.mem_insert_iff] at hf
    rcases hf with rfl | hfK
    · exact Or.inl (Finset.empty_subset Orb)
    · rw [hK_faces, Set.mem_ofPred] at hfK
      rcases hfK with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · by_cases hv : v ∈ Orb
        · exact Or.inl (Finset.singleton_subset_iff.mpr hv)
        · exact Or.inr (Finset.disjoint_singleton_left.mpr hv)
      · by_cases hv : v ∈ Orb
        · left
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hv
          · exact hOrb_σ v hv
        · right
          rw [Finset.disjoint_left]
          intro z hz hz_Orb
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hv hz_Orb
          · exact hv (hOrb_inv v hz_Orb)
  have hOrb_univ : ∀ v : Fin r, v ∈ Orb := by
    intro v₀
    by_contra hv₀_not
    let FacesS : Finset (Finset (Fin r)) :=
      Finset.univ.powerset.filter (fun f => f ∈ insert ∅ K.faces ∧ f ⊆ Orb)
    let FacesC : Finset (Finset (Fin r)) :=
      Finset.univ.powerset.filter (fun f => f ∈ insert ∅ K.faces ∧ Disjoint f Orb)
    let US : Set (Fin 2 → ℝ) :=
      ⋃ f ∈ FacesS, (OMA.S_mo_97522.faceCone rays f : Set (Fin 2 → ℝ))
    let UC : Set (Fin 2 → ℝ) :=
      ⋃ f ∈ FacesC, (OMA.S_mo_97522.faceCone rays f : Set (Fin 2 → ℝ))
    have hUS_closed : IsClosed US :=
      isClosed_biUnion_finset (fun f hf => isClosed_faceCone_2d hfan (Finset.mem_filter.mp hf).2.1)
    have hUC_closed : IsClosed UC :=
      isClosed_biUnion_finset (fun f hf => isClosed_faceCone_2d hfan (Finset.mem_filter.mp hf).2.1)
    have hcov_U : ∀ x : Fin 2 → ℝ, x ∈ US ∨ x ∈ UC := by
      intro x
      obtain ⟨f, hf, hmem⟩ := hfan.2.2 x
      rcases hface_split f hf with hsub | hdisj
      · left
        have hfS : f ∈ FacesS :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hf, hsub⟩
        exact Set.mem_biUnion hfS hmem
      · right
        have hfC : f ∈ FacesC :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hf, hdisj⟩
        exact Set.mem_biUnion hfC hmem
    have hinter_U : ∀ x : Fin 2 → ℝ, x ∈ US → x ∈ UC → x = 0 := by
      intro x hxS hxC
      simp only [US, UC, Set.mem_iUnion, exists_prop] at hxS hxC
      rcases hxS with ⟨f₁, hf₁, hm₁⟩
      rcases hxC with ⟨f₂, hf₂, hm₂⟩
      have hf₁' := (Finset.mem_filter.mp hf₁).2
      have hf₂' := (Finset.mem_filter.mp hf₂).2
      have hinf : x ∈ OMA.S_mo_97522.faceCone rays f₁ ⊓ OMA.S_mo_97522.faceCone rays f₂ :=
        ⟨hm₁, hm₂⟩
      rw [hfan.2.1 f₁ hf₁'.1 f₂ hf₂'.1] at hinf
      have hempty : f₁ ∩ f₂ = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact Finset.disjoint_of_subset_left hf₁'.2 hf₂'.2.symm
      rw [hempty, mem_faceCone_empty] at hinf
      exact hinf
    have hu₀_US : rays u₀ ∈ US := by
      have hfS : ({u₀} : Finset (Fin r)) ∈ FacesS :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Set.mem_insert_of_mem ∅ (K.singleton_mem u₀),
          Finset.singleton_subset_iff.mpr hu₀_Orb⟩
      exact Set.mem_biUnion hfS (ray_mem_faceCone rays (Finset.mem_singleton_self u₀))
    have hv₀_UC : rays v₀ ∈ UC := by
      have hfC : ({v₀} : Finset (Fin r)) ∈ FacesC :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Set.mem_insert_of_mem ∅ (K.singleton_mem v₀),
          Finset.disjoint_singleton_left.mpr hv₀_not⟩
      exact Set.mem_biUnion hfC (ray_mem_faceCone rays (Finset.mem_singleton_self v₀))
    -- Find non-collinear p in US and q in UC
    have hex_pq : ∃ (p q : Fin 2 → ℝ), p ∈ US ∧ q ∈ UC ∧ p 0 * q 1 - p 1 * q 0 ≠ 0 := by
      by_cases hdet_uv : rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0 ≠ 0
      · exact ⟨rays u₀, rays v₀, hu₀_US, hv₀_UC, hdet_uv⟩
      · push Not at hdet_uv
        let nU : Fin 2 → ℝ := fun k => if k = 0 then -rays u₀ 1 else rays u₀ 0
        have hnorm_u := normSq_pos_2d (fan_ray_ne_zero hfan u₀)
        have hdet_un : rays u₀ 0 * nU 1 - rays u₀ 1 * nU 0 = rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2 := by
          simp [nU]; ring
        rcases hcov_U nU with hn_US | hn_UC
        · refine ⟨nU, rays v₀, hn_US, hv₀_UC, ?_⟩
          intro hdet_nv
          have hv_ne := fan_ray_ne_zero hfan v₀
          have hdet_nv' : -rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0 = 0 := by
            simpa [nU] using hdet_nv
          have h1 : (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 0 = 0 := by
            calc (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 0
              _ = -rays u₀ 0 * (-rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0) -
                  rays u₀ 1 * (rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0) := by ring
              _ = 0 := by rw [hdet_nv', hdet_uv]; ring
          have h2 : (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 1 = 0 := by
            calc (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 1
              _ = rays u₀ 0 * (rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0) -
                  rays u₀ 1 * (-rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0) := by ring
              _ = 0 := by rw [hdet_uv, hdet_nv']; ring
          have hv0 : rays v₀ 0 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hnorm_u)
          have hv1 : rays v₀ 1 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hnorm_u)
          apply hv_ne
          ext k; fin_cases k
          · exact hv0
          · exact hv1
        · exact ⟨rays u₀, nU, hu₀_US, hn_UC, by rw [hdet_un]; exact ne_of_gt hnorm_u⟩
    obtain ⟨p, q, hp_US, hq_UC, hdet_pq⟩ := hex_pq
    let seg : ℝ → (Fin 2 → ℝ) := fun t => (1 - t) • p + t • q
    have hseg_cont : Continuous seg := by fun_prop
    have hseg_ne_zero : ∀ t : ℝ, seg t ≠ 0 := by
      intro t h0
      have h00 : (1 - t) * p 0 + t * q 0 = 0 := by
        simpa [seg] using congr_fun h0 0
      have h01 : (1 - t) * p 1 + t * q 1 = 0 := by
        simpa [seg] using congr_fun h0 1
      have h1t : (1 - t) * (p 0 * q 1 - p 1 * q 0) = 0 := by
        calc (1 - t) * (p 0 * q 1 - p 1 * q 0)
          _ = ((1 - t) * p 0 + t * q 0) * q 1 - ((1 - t) * p 1 + t * q 1) * q 0 := by ring
          _ = 0 := by rw [h00, h01]; ring
      have ht : t * (p 0 * q 1 - p 1 * q 0) = 0 := by
        calc t * (p 0 * q 1 - p 1 * q 0)
          _ = p 0 * ((1 - t) * p 1 + t * q 1) - p 1 * ((1 - t) * p 0 + t * q 0) := by ring
          _ = 0 := by rw [h00, h01]; ring
      have h1t_0 : 1 - t = 0 := (mul_eq_zero.mp h1t).resolve_right hdet_pq
      have ht_0 : t = 0 := (mul_eq_zero.mp ht).resolve_right hdet_pq
      linarith
    refine no_closed_partition_Icc
      (hUS_closed.preimage hseg_cont)
      (hUC_closed.preimage hseg_cont)
      (by simpa [seg] using hp_US)
      (by simpa [seg] using hq_UC)
      (fun t _ => hcov_U (seg t))
      (fun t _ ⟨hA, hB⟩ => hseg_ne_zero t (hinter_U (seg t) hA hB))
  -- 5. Extract minimal period m = r of sigma at u₀ and apply constructible_cycle
  let p : ℕ → Fin r := fun k => (σ^[k]) u₀
  have hex_period : ∃ m : ℕ, 0 < m ∧ p m = u₀ := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (r + 1) => p k.1) (by simp)
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hlt)
        (fun h => hab_ne (Fin.ext h.symm)))
    refine ⟨b.1 - a.1, by omega, ?_⟩
    have hsplit : b.1 = a.1 + (b.1 - a.1) := by omega
    have heq' : (σ^[a.1]) ((σ^[b.1 - a.1]) u₀) = (σ^[a.1]) u₀ := by
      rw [← Function.iterate_add_apply, ← hsplit]
      exact hab_eq.symm
    exact σ.injective.iterate a.1 heq'
  let m₀ : ℕ := Nat.find hex_period
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hex_period).1
  have hm₀_per : p m₀ = u₀ := (Nat.find_spec hex_period).2
  have hm₀_min : ∀ k : ℕ, 0 < k → k < m₀ → p k ≠ u₀ := by
    intro k hk_pos hk_lt hpk
    exact Nat.find_min hex_period hk_lt ⟨hk_pos, hpk⟩
  have hp_inj_m₀ : ∀ a < m₀, ∀ b < m₀, p a = p b → a = b := by
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsplit : b = a + (b - a) := by omega
    have heq' : (σ^[a]) (p (b - a)) = (σ^[a]) u₀ := by
      dsimp [p]
      rw [← Function.iterate_add_apply, ← hsplit]
      exact hab.symm
    have hper_ba : p (b - a) = u₀ := σ.injective.iterate a heq'
    exact hm₀_min (b - a) (by omega) (by omega) hper_ba
  have hp_mod : ∀ k : ℕ, p k = p (k % m₀) := by
    intro k
    have hdiv : k = m₀ * (k / m₀) + k % m₀ := (Nat.div_add_mod k m₀).symm
    conv_lhs => rw [hdiv, add_comm]
    dsimp [p]
    rw [Function.iterate_add_apply]
    have hmult : ∀ q : ℕ, (σ^[m₀ * q]) u₀ = u₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
        exact hm₀_per
    rw [hmult (k / m₀)]
  have hp_surj_m₀ : ∀ v : Fin r, ∃ i < m₀, p i = v := by
    intro v
    have hv := hOrb_univ v
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨k, rfl⟩
    exact ⟨k % m₀, Nat.mod_lt k hm₀_pos, (hp_mod k).symm⟩
  have hm₀_eq_r : m₀ = r := by
    have himg : (Finset.range m₀).image p = Finset.univ := by
      ext v
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      exact hp_surj_m₀ v
    have hinj_range : Set.InjOn p (Finset.range m₀ : Set ℕ) :=
      fun a ha b hb h => hp_inj_m₀ a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h
    have hcard := congr_arg Finset.card himg
    rw [Finset.card_image_of_injOn hinj_range, Finset.card_range, Finset.card_univ,
      Fintype.card_fin] at hcard
    exact hcard
  rw [hm₀_eq_r] at hm₀_per hp_inj_m₀ hp_surj_m₀
  exact constructible_cycle hr3 σ p
    (fun k => Function.iterate_succ_apply' σ k u₀)
    hm₀_per hp_inj_m₀ hp_surj_m₀
    K.toPreAbstractSimplicialComplex hK_faces

-- Part 4: Main Reduction Theorem

theorem main : H1 → H2 → type_of% @OMA.S_mo_97522.main := by
  intro hH1 hH2 d r rays K hfan
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | hd4
  · exact case_d_eq_zero r rays K hfan
  · exact case_d_eq_one r rays K hfan
  · exact case_d_eq_two r rays K hfan
  · exact hH1 r rays K hfan
  · exact hH2 d hd4 r rays K hfan

end OMA.R_mo_97522_R1
