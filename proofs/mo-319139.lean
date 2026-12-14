import OMAStatements.S_mo_319139
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
# Symmetry group and irreducible representation

The commutant criterion follows from invariant eigenspaces and orthogonal projections.
For a polytope, transitivity on incident vertex–facet pairs forces the dual of each
commuting operator to act by one scalar on all facet functionals. The final example is the
rectangle with side lengths two and four.
-/
namespace OMA.Symmetry319139

open OMA.S_mo_319139 Set
open scoped InnerProductSpace

variable {n : ℕ}

private lemma parts_ext {z w : V n} (h : realPart z = realPart w)
    (k : imagPart z = imagPart w) : z = w := by
  ext i
  exact Complex.ext (congrArg (fun x : E n => x i) h) (congrArg (fun x : E n => x i) k)

private lemma assemble_parts (z : V n) : assemble (realPart z) (imagPart z) = z := rfl
private lemma re_assemble (x y : E n) : realPart (assemble x y) = x := rfl
private lemma im_assemble (x y : E n) : imagPart (assemble x y) = y := rfl
private lemma parts_add (z w : V n) : realPart (z+w) = realPart z + realPart w ∧
    imagPart (z+w) = imagPart z + imagPart w := ⟨rfl,rfl⟩

private lemma parts_smul (a : ℂ) (z : V n) :
    realPart (a • z) = a.re • realPart z - a.im • imagPart z ∧
    imagPart (a • z) = a.re • imagPart z + a.im • realPart z := ⟨rfl,rfl⟩

private lemma complexify (T : E n →ₗ[ℝ] E n) : ∃ C : V n →ₗ[ℂ] V n,
    ∀ z, C z = assemble (T (realPart z)) (T (imagPart z)) := by
  refine ⟨{ toFun := fun z => assemble (T (realPart z)) (T (imagPart z))
            map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro z w
    apply parts_ext <;> simp only [re_assemble, im_assemble, (parts_add _ _).1,
      (parts_add _ _).2, map_add]
  · intro a z
    apply parts_ext <;> simp only [re_assemble, im_assemble, (parts_smul _ _).1,
      (parts_smul _ _).2, map_sub, map_add, map_smul, RingHom.id_apply]

private lemma norm_parts (z : V n) :
    ‖z‖ ^ 2 = ‖realPart z‖ ^ 2 + ‖imagPart z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖z i‖ ^ 2 = (z i).re ^ 2 + (z i).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma action_isometry (g : E n ≃ₗᵢ[ℝ] E n) :
    ∃ U : V n →ₗᵢ[ℂ] V n, ∀ z, U z = complexAction g z := by
  obtain ⟨C, hC⟩ := complexify g.toLinearEquiv.toLinearMap
  refine ⟨⟨C, fun z => ?_⟩, hC⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_parts (C z), norm_parts z, hC z, re_assemble, im_assemble]
  simp

private lemma scalar_of_irreducible {S : Set (E n)} (h : IrreducibleAction S) : ScalarCommutant S := by
  let _ : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  intro T hT
  obtain ⟨C, hC⟩ := complexify T
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue C
  have hinv : ∀ g, Preserves S g → ∀ z ∈ Module.End.eigenspace C a,
      complexAction g z ∈ Module.End.eigenspace C a := by
    intro g hg z hz
    obtain ⟨U, hU⟩ := action_isometry g
    have hcomm : C (U z) = U (C z) := by
      simp only [hC, hU, complexAction, re_assemble, im_assemble, hT g hg]
    rw [Module.End.mem_eigenspace_iff] at hz ⊢
    rw [← hU, hcomm, hz, map_smul]
  have hall := (h.2 (Module.End.eigenspace C a) hinv).resolve_left ha
  refine ⟨a.re, fun x => ?_⟩
  have hx : assemble x 0 ∈ Module.End.eigenspace C a := by rw [hall]; trivial
  have he := congrArg realPart (Module.End.mem_eigenspace_iff.mp hx)
  simpa only [hC, re_assemble, (parts_smul _ _).1, im_assemble, smul_zero, sub_zero] using he

private lemma real_blocks (P : V n →ₗ[ℂ] V n) : ∃ A B : E n →ₗ[ℝ] E n,
    ∀ x, A x = realPart (P (assemble x 0)) ∧ B x = imagPart (P (assemble x 0)) := by
  let iR : E n →ₗ[ℝ] V n :=
    { toFun := fun x => assemble x 0
      map_add' := fun _ _ => by apply parts_ext <;> simp only [(parts_add _ _).1,
        (parts_add _ _).2, re_assemble, im_assemble, add_zero]
      map_smul' := fun a x => by
        ext j
        change (⟨a * x j, 0⟩ : ℂ) = a • (⟨x j, 0⟩ : ℂ)
        apply Complex.ext <;> simp }
  let reL : V n →ₗ[ℝ] E n :=
    { toFun := realPart, map_add' := fun _ _ => rfl, map_smul' := fun a z => by
        ext i; exact Complex.smul_re a (z i) }
  let imL : V n →ₗ[ℝ] E n :=
    { toFun := imagPart, map_add' := fun _ _ => rfl, map_smul' := fun a z => by
        ext i; exact Complex.smul_im a (z i) }
  exact ⟨reL.comp ((P.restrictScalars ℝ).comp iR), imL.comp ((P.restrictScalars ℝ).comp iR),
    fun _ => ⟨rfl,rfl⟩⟩

private lemma scalar_extension {P : V n →ₗ[ℂ] V n} (r s : ℝ)
    (hr : ∀ x : E n, realPart (P (assemble x 0)) = r • x)
    (hs : ∀ x : E n, imagPart (P (assemble x 0)) = s • x) :
    ∀ z, P z = (⟨r,s⟩ : ℂ) • z := by
  have hreal (x : E n) : P (assemble x 0) = (⟨r,s⟩ : ℂ) • assemble x 0 := by
    apply parts_ext <;> simp only [hr, hs, (parts_smul _ _).1, (parts_smul _ _).2,
      re_assemble, im_assemble, smul_zero, sub_zero, zero_add]
  intro z
  have hz : z = assemble (realPart z) 0 + Complex.I • assemble (imagPart z) 0 := by
    apply parts_ext <;> simp [(parts_add _ _).1, (parts_add _ _).2, (parts_smul _ _).1,
      (parts_smul _ _).2, re_assemble, im_assemble]
  conv_lhs => rw [hz, map_add, map_smul, hreal, hreal, smul_comm Complex.I, ← smul_add, ← hz]

private lemma irreducible_of_scalar {S : Set (E n)} (hn : 0 < n) (hs : ScalarCommutant S) :
    IrreducibleAction S := by
  refine ⟨hn, fun W hw => ?_⟩
  let P := W.starProjection.toLinearMap
  have comm (g : E n ≃ₗᵢ[ℝ] E n) (hg : Preserves S g) (z : V n) :
      P (complexAction g z) = complexAction g (P z) := by
    obtain ⟨U, hU⟩ := action_isometry g
    have hmap : W.map U.toLinearMap = W := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨x, hx, rfl⟩; exact hU x ▸ hw g hg x hx
      · exact (W.equivMapOfInjective U.toLinearMap U.injective).finrank_eq.le
    change W.starProjection (complexAction g z) = complexAction g (W.starProjection z)
    simpa only [hmap, hU] using (U.map_starProjection W z).symm
  obtain ⟨A, B, hab⟩ := real_blocks P
  have lift_g (g : E n ≃ₗᵢ[ℝ] E n) (x : E n) :
      complexAction g (assemble x 0) = assemble (g x) 0 := by
    simp [complexAction, re_assemble, im_assemble]
  obtain ⟨r, hr⟩ := hs A (by
    intro g hg x
    rw [(hab _).1, (hab _).1, ← lift_g g x, comm g hg]
    rfl)
  obtain ⟨s, hi⟩ := hs B (by
    intro g hg x
    rw [(hab _).2, (hab _).2, ← lift_g g x, comm g hg]
    rfl)
  have hP := scalar_extension r s (fun x => (hab x).1.symm.trans (hr x))
    (fun x => (hab x).2.symm.trans (hi x))
  by_cases hzero : W = ⊥
  · exact Or.inl hzero
  · right
    obtain ⟨w, hwW, hnw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
    have hfix : P w = w := W.starProjection_eq_self_iff.mpr hwW
    have hone : (⟨r,s⟩ : ℂ) = 1 := smul_left_injective ℂ hnw
      ((hP w).symm.trans (hfix.trans (one_smul ℂ w).symm))
    apply top_unique
    intro z _
    have hz : P z = z := by rw [hP, hone, one_smul]
    exact W.starProjection_eq_self_iff.mp hz

/-- The complexified action has scalar real commutant exactly when it is
irreducible in positive dimension. No finiteness assumption on the group is needed. -/
theorem commutant_criterion (S : Set (E n)) :
    IrreducibleAction S ↔ 0 < n ∧ ScalarCommutant S :=
  ⟨fun h => ⟨h.1, scalar_of_irreducible h⟩, fun h => irreducible_of_scalar h.1 h.2⟩

private lemma exits_bounded (S : Set (E n)) (hb : Bornology.IsBounded S)
    (x v : E n) (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ x + t • v ∉ S := by
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  let t := (|B| + ‖x‖ + 1) / ‖v‖
  have hv' := norm_pos_iff.mpr hv
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t, ht, fun hx => ?_⟩
  have h := norm_sub_le (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  have heq : t * ‖v‖ = |B| + ‖x‖ + 1 := div_mul_cancel₀ _ hv'.ne'
  linarith [hB _ hx, le_abs_self B]

private lemma exists_positive_support {S : Set (E n)} (hn : 0 < n)
    (hb : Bornology.IsBounded S) (hs : Submodule.span ℝ S = ⊤) (hP : FullPolytope S) :
    ∃ u b, SupportingFacet S u b ∧ 0 < b := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x,hx,hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
    by_contra! h
    have hle : Submodule.span ℝ S ≤ ⊥ := Submodule.span_le.mpr h
    rw [hs] at hle
    exact top_ne_bot (le_bot_iff.mp hle)
  obtain ⟨t,ht,he⟩ := exits_bounded S hb x x hx0
  rw [hP.2.2] at he
  change ¬ ∀ u b, SupportingFacet S u b → ⟪u, x + t • x⟫_ℝ ≤ b at he
  push Not at he
  obtain ⟨u,b,hu,hout⟩ := he
  refine ⟨u,b,hu,?_⟩
  rw [inner_add_right, real_inner_smul_right] at hout
  by_contra! h
  have hux := hu.2.1 x hx
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (hux.trans h)]

private lemma normals_separate {S : Set (E n)} (hb : Bornology.IsBounded S) (hP : FullPolytope S)
    {v : E n} (h : ∀ u b, SupportingFacet S u b → ⟪u,v⟫_ℝ = 0) : v = 0 := by
  by_contra hv
  obtain ⟨x,hx⟩ := hP.2.1.mono interior_subset
  obtain ⟨t,_,ht⟩ := exits_bounded S hb x v hv
  apply ht
  rw [hP.2.2]
  intro u b hu
  simpa only [inner_add_right, real_inner_smul_right, h u b hu, mul_zero, add_zero]
    using hu.2.1 x hx

private lemma scalar_on_hyperplane {S : Set (E n)} {u : E n} {b c : ℝ}
    (hu : SupportingFacet S u b) (f : E n →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ S, ⟪u,x⟫_ℝ = b → f x = c) :
    ∃ r : ℝ, (∀ x, f x = r * ⟪u,x⟫_ℝ) ∧ c = r*b := by
  have level (x : E n) (hx : ⟪u,x⟫_ℝ = b) : f x = c := by
    have hm : x ∈ affineSpan ℝ {z ∈ S | ⟪u,z⟫_ℝ = b} := by
      change x ∈ (↑(affineSpan ℝ {z ∈ S | ⟪u,z⟫_ℝ = b}) : Set (E n))
      rw [hu.2.2]; exact hx
    refine affineSpan_induction (p := fun z => f z = c) hm (fun z hz => hf z hz.1 hz.2) ?_
    intro a x y z hx hy hz
    change f (a • (x-y) + z) = c
    simp [hx, hy, hz]
  let w := (⟪u,u⟫_ℝ)⁻¹ • u
  have huu : ⟪u,u⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hu.1).ne'
  have hw : ⟪u,w⟫_ℝ = 1 := by rw [show w = _ from rfl, real_inner_smul_right, inv_mul_cancel₀ huu]
  have hb := level (b • w) (by simp [real_inner_smul_right,hw])
  simp only [map_smul, smul_eq_mul] at hb
  refine ⟨f w, fun x => ?_, by linarith⟩
  have hl := level (x + (b - ⟪u,x⟫_ℝ) • w) (by simp [inner_add_right, real_inner_smul_right,hw])
  simp only [map_add, map_smul, smul_eq_mul] at hl
  linarith

private lemma facet_properties {S : Set (E n)} (hP : FullPolytope S)
    {u : E n} {b : ℝ} (hu : SupportingFacet S u b) :
    let F := {x ∈ S | ⟪u,x⟫_ℝ = b}
    IsCompact F ∧ Convex ℝ F ∧ (F.extremePoints ℝ).Nonempty := by
  intro F
  obtain ⟨A, hA⟩ := hP.1
  have hc : IsCompact S := hA ▸ A.finite_toSet.isCompact_convexHull ℝ
  have hv : Convex ℝ S := hA ▸ convex_convexHull ℝ _
  let f := innerSL ℝ u
  have hcl : IsClosed {x : E n | f x = b} := isClosed_eq f.continuous continuous_const
  have hfc : IsCompact F := hc.inter_right hcl
  refine ⟨hfc, hv.inter (convex_hyperplane f.toLinearMap.isLinear b), hfc.extremePoints_nonempty ?_⟩
  by_contra! he
  have hz : (↑(affineSpan ℝ F) : Set (E n)) = ∅ := by simp [he]
  rw [hu.2.2] at hz
  have hm : (b / ⟪u,u⟫_ℝ) • u ∈ {x : E n | ⟪u,x⟫_ℝ = b} := by
    change ⟪u, (b / ⟪u,u⟫_ℝ) • u⟫_ℝ = b
    rw [real_inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.mpr hu.1).ne']
  rw [hz] at hm; exact hm

/-- Start with a facet whose supporting hyperplane misses the origin. Its stabilizer
is transitive on its vertices, so the facet functional composed with a commuting
map is constant there. Transport its scalar to every facet, whose normals separate points. -/
private lemma incident_commutant {S : Set (E n)} (hn : 0 < n) (hb : Bornology.IsBounded S)
    (hspan : Submodule.span ℝ S = ⊤) (hP : FullPolytope S) (hI : VertexFacetTransitive S) :
    ScalarCommutant S := by
  intro T hT
  obtain ⟨u,b,hu,hbpos⟩ := exists_positive_support hn hb hspan hP
  let F := {x ∈ S | ⟪u,x⟫_ℝ = b}
  have hF : IsFacet S F := ⟨u,b,hu,rfl⟩
  obtain ⟨hcomp,hconv,x₀,hx₀⟩ := facet_properties hP hu
  let f := (innerSL ℝ u).toLinearMap.comp T
  have transport (g : E n ≃ₗᵢ[ℝ] E n) (v : E n) (d : ℝ)
      (hgF : g '' F = {y ∈ S | ⟪v,y⟫_ℝ = d}) :
      ∃ a : ℝ, (∀ z, ⟪v,g z⟫_ℝ = a * ⟪u,z⟫_ℝ) ∧ d = a*b := by
    apply scalar_on_hyperplane hu ((innerSL ℝ v).toLinearMap.comp g.toLinearEquiv.toLinearMap)
    intro x hx heq
    have hm : g x ∈ g '' F := ⟨x, ⟨hx, heq⟩, rfl⟩
    rw [hgF] at hm
    exact hm.2
  have hvertices : F.extremePoints ℝ ⊆ {x | f x = f x₀} := by
    intro x hx
    obtain ⟨g,hg,hgF,hgx⟩ := hI F F hF hF x₀ hx₀ x hx
    obtain ⟨a,ha,hb'⟩ := transport g u b hgF
    have ha1 : a = 1 := by nlinarith [hbpos]
    change ⟪u,T x⟫_ℝ = ⟪u,T x₀⟫_ℝ
    rw [← hgx, hT g hg, ha, ha1, one_mul]
  have hface : F ⊆ {x | f x = f x₀} := by
    rw [← closure_convexHull_extremePoints (s := F) hcomp hconv]
    exact closure_minimal (convexHull_min hvertices (convex_hyperplane f.isLinear _))
      (isClosed_eq f.continuous_of_finiteDimensional continuous_const)
  obtain ⟨r,hr,_⟩ := scalar_on_hyperplane hu f (fun x hx hx' => hface ⟨hx,hx'⟩)
  refine ⟨r, fun y => sub_eq_zero.mp (normals_separate hb hP ?_)⟩
  intro v d hv
  let H := {x ∈ S | ⟪v,x⟫_ℝ = d}
  obtain ⟨_,_,w,hw⟩ := facet_properties hP hv
  obtain ⟨g,hg,hgF,_⟩ := hI F H hF ⟨v,d,hv,rfl⟩ x₀ hx₀ w hw
  obtain ⟨a,ha,_⟩ := transport g v d hgF
  obtain ⟨z,rfl⟩ := g.surjective y
  change ⟪v,T (g z) - r • g z⟫_ℝ = 0
  have htz : ⟪u,T z⟫_ℝ = r * ⟪u,z⟫_ℝ := hr z
  rw [inner_sub_right, real_inner_smul_right, hT g hg, ha, ha, htz]; ring

private lemma extend_face_chain {S : Set (E n)} {C : Set (Set (E n))}
    (hc : C ⊆ {F | Convex ℝ F ∧ IsExtreme ℝ S F}) (hC : IsChain (· ⊆ ·) C) :
    ∃ D, IsFlag S D ∧ C ⊆ D := by
  let A := {D : Set (Set (E n)) | C ⊆ D ∧ D ⊆ {F | Convex ℝ F ∧ IsExtreme ℝ S F} ∧
    IsChain (· ⊆ ·) D}
  obtain ⟨D,hCD,hD⟩ := zorn_subset_nonempty A (by
    intro X hX chain hnon
    obtain ⟨Y,hY⟩ := hnon
    refine ⟨⋃₀ X, ⟨(hX hY).1.trans (subset_sUnion_of_mem hY), ?_, ?_⟩,
      fun Y hY => subset_sUnion_of_mem hY⟩
    · rintro F ⟨Z,hZ,hF⟩; exact (hX hZ).2.1 hF
    · rintro F ⟨Y,hY,hF⟩ G ⟨Z,hZ,hG⟩ hne
      rcases chain.total hY hZ with h | h
      · exact (hX hZ).2.2 (h hF) hG hne
      · exact (hX hY).2.2 hF (h hG) hne) C (show C ∈ A from ⟨Subset.rfl, hc, hC⟩)
  refine ⟨D, ⟨hD.prop.2.1, hD.prop.2.2, ?_⟩, hCD⟩
  intro F hF hch hDF
  exact (hD.eq_of_subset ⟨hCD.trans hDF,hF,hch⟩ hDF).ge

private lemma flag_through {S F : Set (E n)} (hP : FullPolytope S) (hF : IsFacet S F)
    {x : E n} (hx : x ∈ F.extremePoints ℝ) : ∃ C, IsFlag S C ∧ {x} ∈ C ∧ F ∈ C := by
  obtain ⟨u,b,hu,rfl⟩ := hF
  let F := {y ∈ S | ⟪u,y⟫_ℝ = b}
  have hEx : IsExposed ℝ S F := by
    rintro ⟨w, hw⟩
    refine ⟨innerSL ℝ u, ?_⟩
    ext y
    constructor
    · rintro ⟨hy,hyb⟩; exact ⟨hy, fun z hz => (hu.2.1 z hz).trans_eq hyb.symm⟩
    · rintro ⟨hy, hm⟩; exact ⟨hy, le_antisymm (hu.2.1 y hy) (hw.2.symm.trans_le (hm w hw.1))⟩
  have hxF : x ∈ F := extremePoints_subset hx
  have H : ∀ G ∈ ({ {x}, F } : Set (Set (E n))), Convex ℝ G ∧ IsExtreme ℝ S G := by
    intro G hG
    rcases (show G = {x} ∨ G = F by simpa using hG) with rfl | rfl
    · exact ⟨convex_singleton _, hEx.isExtreme.trans (isExtreme_singleton.mpr hx)⟩
    · exact ⟨(facet_properties hP hu).2.1, hEx.isExtreme⟩
  have chain : IsChain (· ⊆ ·) ({ {x}, F } : Set (Set (E n))) := by
    intro U hU V hV _
    simp only [mem_insert_iff, mem_singleton_iff] at hU hV
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> simp [hxF]
  obtain ⟨C, hC, hi⟩ := extend_face_chain H chain
  exact ⟨C, hC, hi (Set.mem_insert _ _), hi (Set.mem_insert_of_mem _ (Set.mem_singleton F))⟩

private lemma same_facet_image_of_subset {S F H : Set (E n)}
    (hF : IsFacet S F) (hH : IsFacet S H) (g : E n ≃ₗᵢ[ℝ] E n)
    (hg : Preserves S g) (hle : g '' F ⊆ H) : g '' F = H := by
  obtain ⟨u,b,hu,rfl⟩ := hF
  obtain ⟨v,d,hv,rfl⟩ := hH
  obtain ⟨a,ha,hd⟩ := scalar_on_hyperplane hu ((innerSL ℝ v).toLinearMap.comp g.toLinearEquiv.toLinearMap)
    (fun x hx he => (hle ⟨x,⟨hx,he⟩,rfl⟩).2)
  change ∀ z, ⟪v,g z⟫_ℝ = a * ⟪u,z⟫_ℝ at ha
  have hne : a ≠ 0 := by
    intro hz
    have h := ha (g.symm v)
    rw [g.apply_symm_apply, hz, zero_mul] at h
    exact (real_inner_self_pos.mpr hv.1).ne' h
  refine Subset.antisymm hle ?_
  rintro y ⟨hy, hyd⟩
  have him : y ∈ g '' S := hg.symm ▸ hy
  obtain ⟨x,hx,rfl⟩ := him
  exact ⟨x, ⟨hx, mul_left_cancel₀ hne ((ha x).symm.trans (hyd.trans hd))⟩,rfl⟩

private lemma incident_of_flags {S : Set (E n)} (hP : FullPolytope S) (hfix : FixesOrigin S)
    (hflag : FlagTransitive S) : VertexFacetTransitive S := by
  intro F H hF hH x hx y hy
  obtain ⟨C, hC, hcx, hcF⟩ := flag_through hP hF hx
  obtain ⟨D, hD, hdy, hdH⟩ := flag_through hP hH hy
  obtain ⟨g, hg, hflags⟩ := hflag C D hC hD
  let l := g.linearIsometryEquiv
  have heq : (⇑l : E n → E n) = g := by
    funext z
    simpa [l, hfix g hg] using g.map_vsub z 0
  have hl : Preserves S l := by simpa only [Preserves, heq] using hg
  have transfer {U : Set (E n)} (hU : U ∈ C) : l '' U ∈ D := by
    rw [heq, ← hflags]; exact ⟨U,hU,rfl⟩
  have hpt : {l x} ∈ D := by simpa only [image_singleton] using transfer hcx
  have hxy : l x = y := by
    rcases hD.2.1.total hpt hdy with h | h
    · simpa using h
    · symm; simpa using h
  refine ⟨l, hl, ?_, hxy⟩
  rcases hD.2.1.total (transfer hcF) hdH with h | h
  · exact same_facet_image_of_subset hF hH l hl h
  · have inv (Y : Set (E n)) : l.symm '' (l '' Y) = Y := l.toEquiv.symm_image_image Y
    have hs : Preserves S l.symm := by
      change l.symm '' S = S; conv_lhs => rw [← hl]; exact inv S
    have he := same_facet_image_of_subset hH hF l.symm hs
      ((image_mono h).trans (inv F).le)
    rw [← he]; exact l.toEquiv.image_symm_image H

end OMA.Symmetry319139

namespace OMA.Rectangle319139

open OMA.S_mo_319139 Set
open scoped InnerProductSpace

variable {n : ℕ}

private lemma endpoint_extreme (a b : E n) : a ∈ (segment ℝ a b).extremePoints ℝ := by
  by_cases hab : a = b
  · subst b; simp
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [← convexHull_pair]; exact ((finite_singleton b).insert a).isCompact_convexHull ℝ
  have hsub : (segment ℝ a b).extremePoints ℝ ⊆ {a,b} := by
    rw [← convexHull_pair]; exact extremePoints_convexHull_subset
  by_contra ha
  have hsb : (segment ℝ a b).extremePoints ℝ ⊆ {b} := by
    intro x hx
    rcases hsub hx with rfl | h
    · exact (ha hx).elim
    · exact h
  have hseg : segment ℝ a b ⊆ {b} := by
    rw [← closure_convexHull_extremePoints hcomp (convex_segment a b)]
    exact closure_minimal (convexHull_min hsb (convex_singleton _)) (isClosed_singleton : IsClosed {b})
  exact hab (hseg (left_mem_segment ℝ a b))

private lemma segment_face_options (a b : E n) (F : Set (E n)) (hc : Convex ℝ F)
    (he : IsExtreme ℝ (segment ℝ a b) F) : F = ∅ ∨ F = {a} ∨ F = {b} ∨ F = segment ℝ a b := by
  by_cases hf : F = segment ℝ a b
  · exact Or.inr (Or.inr (Or.inr hf))
  have hnot : ¬ (a ∈ F ∧ b ∈ F) := fun h => hf (he.1.antisymm (hc.segment_subset h.1 h.2))
  have hsub {z : E n} (hz : z ∈ F) : z = a ∨ z = b := by
    by_contra! h
    have hop := mem_openSegment_of_ne_left_right h.1.symm h.2.symm (he.1 hz)
    have h₁ := left_mem_segment ℝ a b
    have h₂ := right_mem_segment ℝ a b
    exact hnot ⟨he.left_mem_of_mem_openSegment h₁ h₂ hz hop, he.right_mem_of_mem_openSegment h₁ h₂ hz hop⟩
  rcases F.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact Or.inl h
  · rcases hsub hx with rfl | rfl
    · exact Or.inr (Or.inl (Subset.antisymm (fun z hz => (hsub hz).resolve_right
        (fun h => hnot ⟨hx, h ▸ hz⟩)) (singleton_subset_iff.mpr hx)))
    · exact Or.inr (Or.inr (Or.inl (Subset.antisymm (fun z hz => (hsub hz).resolve_left
        (fun h => hnot ⟨h ▸ hz, hx⟩)) (singleton_subset_iff.mpr hx))))

private lemma segment_flags (a b : E n) (C : Set (Set (E n))) (hC : IsFlag (segment ℝ a b) C) :
    ∃ x ∈ ({a,b} : Set (E n)), C = {∅,{x},segment ℝ a b} := by
  classical
  let x := if {b} ∈ C then b else a
  have hchoice : x = a ∨ x = b := by dsimp [x]; split <;> simp
  have hx : x ∈ (segment ℝ a b).extremePoints ℝ := by
    rcases hchoice with h | h
    · rw [h]; exact endpoint_extreme a b
    · rw [h, segment_symm]; exact endpoint_extreme b a
  let K : Set (Set (E n)) := {∅,{x},segment ℝ a b}
  have hCK : C ⊆ K := by
    intro F hF
    rcases segment_face_options a b F (hC.1 hF).1 (hC.1 hF).2 with h | h | h | h
    · simp [K,h]
    · by_cases hbc : {b} ∈ C
      · have hac : {a} ∈ C := h ▸ hF
        have heq : a = b := by
          rcases hC.2.1.total hac hbc with h | h
          · simpa using h
          · symm; simpa using h
        simp [K, x, h, hbc, heq]
      · simp [K, x, h, hbc]
    · have hbc : {b} ∈ C := h ▸ hF
      simp [K, x, h, hbc]
    · simp [K,h]
  refine ⟨x, by simpa using hchoice, hCK.antisymm (hC.2.2 K ?_ ?_ hCK)⟩
  · intro F hF
    rcases (show F = ∅ ∨ F = {x} ∨ F = segment ℝ a b by simpa [K] using hF) with rfl | rfl | rfl
    · exact ⟨convex_empty, ⟨empty_subset _, by simp⟩⟩
    · exact ⟨convex_singleton _, isExtreme_singleton.mpr hx⟩
    · exact ⟨convex_segment a b, IsExtreme.rfl⟩
  · intro F hF G hG _
    simp only [K, mem_insert_iff,mem_singleton_iff] at hF hG
    have hs : x ∈ segment ℝ a b := extremePoints_subset hx
    rcases hF with rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl <;> simp [hs]

theorem segment_transitive (a b : E n) : FlagTransitive (segment ℝ a b) := by
  intro C D hC hD
  obtain ⟨x,hx,rfl⟩ := segment_flags a b C hC
  obtain ⟨y,hy,rfl⟩ := segment_flags a b D hD
  by_cases he : x = y
  · subst y
    exact ⟨AffineIsometryEquiv.refl ℝ _, by simp, by simp⟩
  · let g := AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ a b)
    have hga : g a = b := AffineEquiv.pointReflection_midpoint_left a b
    have hgb : g b = a := AffineEquiv.pointReflection_midpoint_right a b
    have hg : g '' segment ℝ a b = segment ℝ a b := by
      change g.toAffineEquiv.toAffineMap '' _ = _
      rw [image_segment]; change segment ℝ (g a) (g b) = _
      rw [hga,hgb,segment_symm]
    have hxy : g x = y := by
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | assumption | contradiction
    refine ⟨g, hg, ?_⟩
    simp only [Set.image_insert_eq, Set.image_singleton, Set.image_empty, hg, hxy]

private lemma segment_from_coordinate {F : Set (E 2)} (hc : IsCompact F) (hv : Convex ℝ F)
    (hne : F.Nonempty) (i : Fin 2) (hi : F.InjOn (fun x => x i)) : ∃ a b, F = segment ℝ a b := by
  let f : E 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn hne f.continuous.continuousOn
  obtain ⟨b,hb,hh⟩ := hc.exists_isMaxOn hne f.continuous.continuousOn
  refine ⟨a,b, Subset.antisymm ?_ (hv.segment_subset ha hb)⟩
  intro z hz
  have hm : f z ∈ segment ℝ (f a) (f b) := by
    rw [segment_eq_Icc (hl hb)]; exact ⟨hl hz,hh hz⟩
  have he : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
    image_segment ℝ f.toLinearMap.toAffineMap a b
  rw [← he] at hm
  obtain ⟨y,hy,hfy⟩ := hm
  exact hi (hv.segment_subset ha hb hy) hz hfy ▸ hy

private lemma inner_two (u x : E 2) : ⟪u,x⟫_ℝ = u 0*x 0 + u 1*x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem planar_facet_regular {S F : Set (E 2)} (hF : IsFacet S F) (hc : IsCompact F)
    (hv : Convex ℝ F) (hne : F.Nonempty) : FlagTransitive F := by
  obtain ⟨u,b,hu,hdef⟩ := hF
  have heq {x : E 2} (hx : x ∈ F) : u 0*x 0 + u 1*x 1 = b := by
    rw [hdef] at hx; exact (inner_two u x).symm.trans hx.2
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, F.InjOn fun z => z i := by
    by_cases h : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu.1; ext j; fin_cases j <;> assumption
      refine ⟨0, fun x hx y hy hxy => ?_⟩
      change x 0 = y 0 at hxy
      have eqn := (heq hx).trans (heq hy).symm
      rw [hxy] at eqn
      have he : x 1 = y 1 := mul_left_cancel₀ h1 (by linarith)
      ext j; fin_cases j <;> assumption
    · refine ⟨1, fun x hx y hy hxy => ?_⟩
      change x 1 = y 1 at hxy
      have eqn := (heq hx).trans (heq hy).symm
      rw [hxy] at eqn
      have he : x 0 = y 0 := mul_left_cancel₀ h (by linarith)
      ext j; fin_cases j <;> assumption
  obtain ⟨a,b,rfl⟩ := segment_from_coordinate hc hv hne i hi
  exact segment_transitive a b

private def point (a b : ℝ) : E 2 := !₂[a,b]

private def coords : E 2 ≃ₗ[ℝ] ℝ × ℝ where
  toFun z := (z 0,z 1)
  invFun z := point z.1 z.2
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def box : Set (E 2) := {z | z 0 ∈ Icc (-1) 1 ∧ z 1 ∈ Icc (-2) 2}

private def corners : Set (E 2) := coords.symm '' (({-1,1} : Set ℝ) ×ˢ ({-2,2} : Set ℝ))

private lemma box_image : box = coords.symm '' (Icc (-1:ℝ) 1 ×ˢ Icc (-2:ℝ) 2) := by
  ext z
  constructor
  · exact fun h => ⟨coords z,h,coords.symm_apply_apply z⟩
  · rintro ⟨⟨a,b⟩,h,rfl⟩; exact h

private lemma box_hull : convexHull ℝ corners = box := by
  rw [box_image, corners]
  change convexHull ℝ (coords.symm.toLinearMap '' _) = _
  rw [← coords.symm.toLinearMap.isLinear.image_convexHull,
    convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc (by norm_num : (-1:ℝ) ≤ 1),
    segment_eq_Icc (by norm_num : (-2:ℝ) ≤ 2)]
  rfl

private lemma box_vertices : box.extremePoints ℝ = corners := by
  rw [box_image, ← image_extremePoints, extremePoints_prod,
    extremePoints_Icc (by norm_num : (-1:ℝ) ≤ 1), extremePoints_Icc (by norm_num : (-2:ℝ) ≤ 2)]
  rfl

private lemma corner_iff (z : E 2) : z ∈ corners ↔
    (z 0 = -1 ∨ z 0 = 1) ∧ (z 1 = -2 ∨ z 1 = 2) := by
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩; exact h
  · exact fun h => ⟨coords z,h,coords.symm_apply_apply z⟩

private lemma finite_corners : corners.Finite :=
  (((finite_singleton (1:ℝ)).insert (-1)).prod ((finite_singleton (2:ℝ)).insert (-2))).image _

private lemma box_bounded : Bornology.IsBounded box := by
  rw [← box_hull]; exact (finite_corners.isCompact_convexHull ℝ).isBounded

private lemma box_neg {x : E 2} (hx : x ∈ box) : -x ∈ box := by
  obtain ⟨⟨a,b⟩,c,d⟩ := hx
  change (-1 ≤ -(x 0) ∧ -(x 0) ≤ 1) ∧ -2 ≤ -(x 1) ∧ -(x 1) ≤ 2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma box_fixes : FixesOrigin box := by
  intro g hg
  have cent (x : E 2) : g (-x) + g x = g 0 + g 0 := by
    have eqn (z : E 2) : g z = g.linearIsometryEquiv z + g 0 := by
      simpa only [vadd_eq_add,add_zero] using g.map_vadd 0 z
    rw [eqn (-x), eqn x, map_neg]; abel
  have both {a b : ℝ} (hc : point a b ∈ box) :
      2*(g 0) 0 - a ∈ Icc (-1) 1 ∧ 2*(g 0) 1 - b ∈ Icc (-2) 2 := by
    obtain ⟨x,hx,hgx⟩ : point a b ∈ g '' box := hg.symm ▸ hc
    have hm : g (-x) ∈ box := hg ▸ mem_image_of_mem g (box_neg hx)
    have h₀ := congrArg (fun z : E 2 => z 0) (cent x)
    have h₁ := congrArg (fun z : E 2 => z 1) (cent x)
    rw [hgx] at h₀ h₁
    change g (-x) 0 + a = g 0 0 + g 0 0 at h₀
    change g (-x) 1 + b = g 0 1 + g 0 1 at h₁
    rw [show 2*(g 0) 0 - a = g (-x) 0 by linarith,
      show 2*(g 0) 1 - b = g (-x) 1 by linarith]; exact hm
  obtain ⟨⟨h₀,_⟩,h₁,_⟩ := both (a:=1) (b:=2) (by norm_num [box,point])
  obtain ⟨⟨_,k₀⟩,_,k₁⟩ := both (a:=-1) (b:=-2) (by norm_num [box,point])
  ext i; fin_cases i
  · change (g 0) 0 = 0; linarith
  · change (g 0) 1 = 0; linarith

private lemma box_span : Submodule.span ℝ box = ⊤ := by
  apply top_unique
  intro x _
  have e₀ : point 1 0 ∈ Submodule.span ℝ box := Submodule.subset_span (by norm_num [box,point])
  have e₁ : point 0 1 ∈ Submodule.span ℝ box := Submodule.subset_span (by norm_num [box,point])
  have h := (Submodule.span ℝ box).add_mem ((Submodule.span ℝ box).smul_mem (x 0) e₀)
    ((Submodule.span ℝ box).smul_mem (x 1) e₁)
  convert h using 1
  ext i; fin_cases i <;> simp [point]

private def width : Fin 2 → ℝ := ![1,2]

private lemma mem_box (z : E 2) : z ∈ box ↔ ∀ i, -(width i) ≤ z i ∧ z i ≤ width i := by
  constructor
  · intro h i; fin_cases i; exact h.1; exact h.2
  · intro h; exact ⟨h 0,h 1⟩

private def sidePoint (i : Fin 2) (c t : ℝ) : E 2 := WithLp.toLp 2 (fun j => if j=i then c else t)

private lemma axis_support (i : Fin 2) (s : ℝ) (hs : s=1 ∨ s = -1) :
    SupportingFacet box (EuclideanSpace.single i s) (width i) := by
  let c := s * width i
  have hwi (j : Fin 2) : 1 ≤ width j := by fin_cases j <;> norm_num [width]
  have hv (z : E 2) : ⟪EuclideanSpace.single i s,z⟫_ℝ = s * z i := by
    simp [EuclideanSpace.inner_single_left]
  have onface (z : E 2) : ⟪EuclideanSpace.single i s,z⟫_ℝ = width i ↔ z i = c := by
    rcases hs with rfl | rfl
    · simp [hv,c]
    · simp only [hv,c,neg_one_mul]
      constructor <;> intro h <;> linarith
  have base (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) : sidePoint i c t ∈ box := by
    rw [mem_box]; intro j
    change -width j ≤ (if j=i then c else t) ∧ (if j=i then c else t) ≤ width j
    by_cases h : j=i
    · subst j; simp only [if_true]; rcases hs with rfl | rfl <;> dsimp [c] <;> constructor <;> linarith [hwi i, ht.1, ht.2]
    · simp only [if_neg h]; constructor <;> linarith [hwi j,ht.1,ht.2]
  refine ⟨?_, ?_, ?_⟩
  · intro h; have he := congrArg (fun z : E 2 => z i) h
    simp at he; rcases hs with rfl | rfl <;> norm_num at he
  · intro z hz; rw [hv]; rcases hs with rfl | rfl <;> linarith [((mem_box z).mp hz i).1, ((mem_box z).mp hz i).2]
  · let K := affineSpan ℝ {x ∈ box | ⟪EuclideanSpace.single i s,x⟫_ℝ = width i}
    ext z
    change z ∈ K ↔ ⟪EuclideanSpace.single i s,z⟫_ℝ = width i
    rw [onface]
    constructor
    · intro hz
      refine affineSpan_induction (p:=fun z : E 2 => z i = c) hz (fun y hy => (onface y).mp hy.2) ?_
      intro r x y w hx hy hw
      change r*(x i-y i)+w i=c; rw [hx,hy,hw]; ring
    · intro hz
      have hb (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) : sidePoint i c t ∈ K :=
        subset_affineSpan ℝ _ ⟨base t ht,(onface _).mpr (by simp [sidePoint])⟩
      have h := K.smul_vsub_vadd_mem (z i.rev) (hb 1 (by norm_num))
        (hb 0 (by norm_num)) (hb 0 (by norm_num))
      convert h using 1
      ext j; fin_cases i <;> fin_cases j <;> simp_all [sidePoint,Fin.rev]

private lemma box_full : FullPolytope box := by
  classical
  refine ⟨⟨finite_corners.toFinset, by simpa using box_hull.symm⟩, ⟨0, ?_⟩, ?_⟩
  · let U := {z : E 2 | z 0 ∈ Ioo (-1) 1 ∧ z 1 ∈ Ioo (-2) 2}
    have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous)
    exact interior_maximal (fun z (hz : z ∈ U) => ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.1.le,hz.2.2.le⟩ : U ⊆ box)
      hU (by norm_num [U])
  · ext z
    constructor
    · exact fun hz u b hu => hu.2.1 z hz
    · intro h; rw [mem_box]; intro i
      have hp := h _ _ (axis_support i 1 (Or.inl rfl))
      have hn := h _ _ (axis_support i (-1) (Or.inr rfl))
      simp [EuclideanSpace.inner_single_left] at hp hn
      exact ⟨by linarith, hp⟩

private lemma sign_symmetry (x y : E 2) (hx : x ∈ corners) (hy : y ∈ corners) :
    ∃ g : E 2 ≃ₗᵢ[ℝ] E 2, Preserves box g ∧ g x = y := by
  classical
  let e (i : Fin 2) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if x i = y i then .refl ℝ ℝ else .neg ℝ
  let g : E 2 ≃ₗᵢ[ℝ] E 2 := LinearIsometryEquiv.piLpCongrRight 2 e
  have act (z : E 2) (i : Fin 2) : g z i = if x i = y i then z i else -(z i) := by
    change e i (z i) = _
    dsimp only [e]; split <;> rfl
  have self (z : E 2) : g (g z) = z := by
    ext i; rw [act,act]; split <;> simp
  have maps {z : E 2} (hz : z ∈ box) : g z ∈ box := by
    rw [mem_box]; intro i
    obtain ⟨a,b⟩ := (mem_box z).mp hz i
    rw [act]; split
    · exact ⟨a,b⟩
    · constructor <;> linarith
  refine ⟨g, Subset.antisymm (image_subset_iff.mpr (fun _ hz => maps hz))
    (fun z hz => ⟨g z, maps hz, self z⟩), ?_⟩
  ext i; rw [act]; split
  · assumption
  · rename_i h
    obtain ⟨x₀,x₁⟩ := (corner_iff x).mp hx
    obtain ⟨y₀,y₁⟩ := (corner_iff y).mp hy
    fin_cases i
    · change -(x 0) = y 0
      change x 0 ≠ y 0 at h
      rcases x₀ with h₁ | h₁ <;> rcases y₀ with h₂ | h₂ <;> simp_all
    · change -(x 1) = y 1
      change x 1 ≠ y 1 at h
      rcases x₁ with h₁ | h₁ <;> rcases y₁ with h₂ | h₂ <;> simp_all

private lemma box_nontrivial : NontrivialSymmetry box := by
  let a := point 1 2
  let b := point (-1) 2
  obtain ⟨g,hg,hab⟩ := sign_symmetry a b
    ((corner_iff _).mpr (by norm_num [a,point])) ((corner_iff _).mpr (by norm_num [b,point]))
  refine ⟨g,hg,?_⟩
  intro h; rw [h] at hab
  have he := congrArg (fun z : E 2 => z 0) hab
  norm_num [a,b,point] at he

/-- The endpoints of a short edge stay two units apart. Corners at different
heights are at least four units apart, so the image edge is horizontal. -/
private lemma horizontal_invariant {g : E 2 ≃ₗᵢ[ℝ] E 2} (hg : Preserves box g)
    {z : E 2} (hz : z 1 = 0) : g z 1 = 0 := by
  let a := point 1 2
  let b := point (-1) 2
  have transport : g '' corners = corners := by
    rw [← box_vertices]
    change g.toLinearEquiv '' box.extremePoints ℝ = _
    rw [image_extremePoints]
    change (g '' box).extremePoints ℝ = _
    rw [hg]
  have second (v : E 2) (hv : v ∈ corners) : g v 1 = -2 ∨ g v 1 = 2 :=
    ((corner_iff _).mp (transport ▸ mem_image_of_mem g hv)).2
  have ha := second a ((corner_iff _).mpr (by norm_num [a,point]))
  have hb := second b ((corner_iff _).mpr (by norm_num [b,point]))
  have hn : ‖g a - g b‖ ^ 2 = 4 := by
    rw [← g.map_sub,g.norm_map,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    norm_num [a,b,point]
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at hn
  change (g a 0 - g b 0)^2 + (g a 1 - g b 1)^2 = 4 at hn
  have he : g a 1 = g b 1 := by
    rcases ha with h | h <;> rcases hb with k | k <;>
      rw [h,k] at hn ⊢ <;> nlinarith [sq_nonneg (g a 0 - g b 0)]
  have hrepr : z = (z 0 / 2) • (a-b) := by
    ext i; fin_cases i
    · simp [a,b,point]; ring
    · simp [a,b,point,hz]
  calc
    g z 1 = g ((z 0 / 2) • (a-b)) 1 := congrArg (fun v : E 2 => g v 1) hrepr
    _ = (z 0 / 2) * (g a 1 - g b 1) := by rw [g.map_smul,g.map_sub]; rfl
    _ = 0 := by rw [he]; ring

private lemma box_reducible : ¬ IrreducibleAction box := by
  intro hir
  let W : Submodule ℂ (V 2) := (EuclideanSpace.proj (𝕜:=ℂ) (1:Fin 2)).toLinearMap.ker
  have hinv : ∀ g, Preserves box g → ∀ z ∈ W, complexAction g z ∈ W := by
    intro g hg z hz
    change z 1 = 0 at hz
    change (⟨g (realPart z) 1,g (imagPart z) 1⟩ : ℂ) = 0
    apply Complex.ext
    · exact horizontal_invariant hg (by change (z 1).re = 0; rw [hz]; rfl)
    · exact horizontal_invariant hg (by change (z 1).im = 0; rw [hz]; rfl)
  rcases hir.2 W hinv with h | h
  · let z : V 2 := !₂[1,0]
    have hz : z ∈ W := by change (0:ℂ) = 0; rfl
    rw [h,Submodule.mem_bot] at hz
    have := congrArg (fun v : V 2 => v 0) hz
    norm_num [z] at this
  · let z : V 2 := !₂[0,1]
    have hz : z ∈ W := h ▸ Submodule.mem_top
    change (1:ℂ) = 0 at hz
    exact one_ne_zero hz

end OMA.Rectangle319139

open OMA.S_mo_319139 OMA.Symmetry319139 OMA.Rectangle319139 Set

theorem OMA.solution : type_of% @OMA.S_mo_319139.main := by
  refine ⟨fun n S _ _ => commutant_criterion S, ?_, ?_⟩
  · intro n S hn hb hfix _ hspan hP
    have hh (hI : VertexFacetTransitive S) : IrreducibleAction S :=
      (commutant_criterion S).mpr ⟨by omega, incident_commutant (by omega) hb hspan hP hI⟩
    exact ⟨fun hflag => hh (incident_of_flags hP hfix hflag), hh⟩
  · refine ⟨2, box, by decide, box_bounded, box_fixes, box_nontrivial,
      box_span, box_full, ⟨?_, ?_⟩, box_reducible⟩
    · intro x hx y hy
      obtain ⟨g,hg,hxy⟩ := sign_symmetry x y (box_vertices ▸ hx) (box_vertices ▸ hy)
      exact ⟨g.toAffineIsometryEquiv, hg, hxy⟩
    · intro F hF
      obtain ⟨u,b,hu,rfl⟩ := hF
      obtain ⟨hc,hv,he⟩ := facet_properties box_full hu
      exact planar_facet_regular ⟨u,b,hu,rfl⟩ hc hv (he.mono extremePoints_subset)
