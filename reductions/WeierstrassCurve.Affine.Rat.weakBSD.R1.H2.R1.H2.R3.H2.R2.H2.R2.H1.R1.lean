import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2.H1
-- Credit: @Eloitor

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H1_R1

/-
## Two explicit square-class tests for quartic twists

Write E for y² = x³ + wx and T for (0,0). At each depth n we use a
locally principal cocycle valued in E[2^(n+1)]. Only its image after
multiplication by 2^n enters the test. The witnesses at different depths
need not be compatible. Both tests concern a single rational square class
at a time, and neither mentions the Tate-Shafarevich group.

* In the quotient of E[2] by T, detect the class with the radical
  (x²-w)/(2y) on a half of a rational point. Above T use x instead.
* Subtract its global coboundary. This leaves an actual {0,T}-valued
  representative at the bottom. Now use the partner y² = x³ - 4wx.
  A point (u,v) on the partner gives the explicit preimage with
  x = (u+v/√u)/2 and y = x√u for u nonzero. Changing the sign of √u translates it by T.

For B = w or B = -4w the remaining problem is to find a rational point
on v² = d k⁴ + B/d with k nonzero. We prove that only signed squarefree
divisors d of B need testing. Real solubility restricts the sign and
2-adic solubility gives a test modulo 32 in two affine charts. We remove
both the trivial class and the class of B before asking for a quartic point.

For w = -p² with p prime and p ≡ 3 mod 8 the first test has explicit
rational solutions and the second has no surviving candidates. Thus
prime_square_two_primary rules out every nonzero class of two-power order.
-/

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen le_normalClosure
  finiteDimensional_adjoin fixingSubgroupEquiv normalClosure fixedField mem_bot)
open Units (val_pow_eq_pow_val)
open scoped Classical

section
variable (A B : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L282-L283 (via LTS Wiki)
lemma curve_bc : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ) = (⟨0, 0, 0, (A : (AlgebraicClosure ℚ)), (B : (AlgebraicClosure ℚ))⟩ : Affine (AlgebraicClosure ℚ)) := by
  ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L285-L287 (via LTS Wiki)
lemma eq_short (x y : (AlgebraicClosure ℚ)) :
    ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Equation x y ↔ y ^ 2 = x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ)) := by
  rw [equation_iff, curve_bc]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L289-L289 (via LTS Wiki)
lemma negY_short (x y : (AlgebraicClosure ℚ)) : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).negY x y = -y := by rw [negY, curve_bc]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L291-L294 (via LTS Wiki)
lemma curve_Δ_ne (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Δ ≠ 0 := by
  rw [curve_bc]; simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  have hcast : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hΔ
  convert mul_ne_zero (by norm_num : (-16 : (AlgebraicClosure ℚ)) ≠ 0) hcast using 1; push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L296-L298 (via LTS Wiki)
lemma ns_short (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (x y : (AlgebraicClosure ℚ)) :
    ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y ↔ y ^ 2 = x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ)) := by
  rw [← eq_short]; exact (equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne A B hΔ)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L300-L303 (via LTS Wiki)
lemma exists_root_deg {p : Polynomial (AlgebraicClosure ℚ)} {n : ℕ} (hp : p.natDegree = n) (hn : n ≠ 0 := by decide) :
    ∃ x, p.eval x = 0 :=
  IsAlgClosed.exists_root p <| by
    rw [degree_eq_natDegree (fun h => hn (by rw [h, natDegree_zero] at hp; exact hp.symm)), hp]; exact_mod_cast hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L328-L362 (via LTS Wiki)
lemma surj_two (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Function.Surjective (fun P : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point => (2 : ℕ) • P) := by
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, by change (2 : ℕ) • (0 : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point) = 0; rw [two_nsmul, zero_add]⟩
  · let f : Polynomial (AlgebraicClosure ℚ) := X ^ 4 - C (4 * x₀) * X ^ 3 - C (2 * (A : (AlgebraicClosure ℚ))) * X ^ 2 -
      C (8 * (B : (AlgebraicClosure ℚ)) + 4 * (A : (AlgebraicClosure ℚ)) * x₀) * X + C ((A : (AlgebraicClosure ℚ)) ^ 2 - 4 * (B : (AlgebraicClosure ℚ)) * x₀)
    obtain ⟨x, hx⟩ := exists_root_deg (p := f) (n := 4) (by dsimp [f]; compute_degree!)
    have hfx : x ^ 4 - 4 * x₀ * x ^ 3 - 2 * (A : (AlgebraicClosure ℚ)) * x ^ 2 -
        (8 * (B : (AlgebraicClosure ℚ)) + 4 * (A : (AlgebraicClosure ℚ)) * x₀) * x + ((A : (AlgebraicClosure ℚ)) ^ 2 - 4 * (B : (AlgebraicClosure ℚ)) * x₀) = 0 := by
      simpa [f] using hx
    obtain ⟨y, hy⟩ := exists_root_deg (p := X ^ 2 - C (x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ)))) (n := 2) (by compute_degree!)
    have hy2 : y ^ 2 = x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ)) := by
      have : y ^ 2 - (x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ))) = 0 := by simpa using hy
      linear_combination this
    have hns : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y := (ns_short A B hΔ x y).mpr hy2
    have hy0 : y ≠ 0 := fun h0 => (by exact_mod_cast hΔ : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : (AlgebraicClosure ℚ)) ≠ 0) <| by
      have hx3 : x ^ 3 + (A : (AlgebraicClosure ℚ)) * x + (B : (AlgebraicClosure ℚ)) = 0 := by rw [← hy2, h0]; ring
      have h3x2 : 3 * x ^ 2 + (A : (AlgebraicClosure ℚ)) = 0 := sq_eq_zero_iff.mp <| by
        linear_combination hfx + (8 * x + 4 * x₀) * hx3
      push_cast; linear_combination (27 * (B : (AlgebraicClosure ℚ)) - 27 * x ^ 3 - 27 * (A : (AlgebraicClosure ℚ)) * x) * hx3 +
        (9 * x ^ 4 + 15 * (A : (AlgebraicClosure ℚ)) * x ^ 2 + 4 * (A : (AlgebraicClosure ℚ)) ^ 2) * h3x2
    have hy_ne : y ≠ ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).negY x y := fun e => hy0 <| by
      rw [negY_short] at e; exact (mul_eq_zero.mp (show (2 : (AlgebraicClosure ℚ)) * y = 0 by linear_combination e)).resolve_left (by norm_num)
    let P : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point := .some x y hns
    have h2P : (2 : ℕ) • P = .some _ _ (nonsingular_add hns hns fun h => hy_ne h.2) := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
    have haddX : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).addX x x (((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).slope x x y y) = x₀ := by
      rw [addX, slope_of_Y_ne rfl hy_ne, negY_short, curve_bc]
      simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
      rw [show y + y = 2 * y by ring]; field_simp [mul_ne_zero (by norm_num : (2 : (AlgebraicClosure ℚ)) ≠ 0) hy0]
      linear_combination hfx - (8 * x + 4 * x₀) * hy2
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := (2 : ℕ) • P) (Q := .some x₀ y₀ h₀) (by
        rw [h2P, Point.xRep_some, Point.xRep_some, haddX]) with e | e
    · exact ⟨P, e⟩
    · exact ⟨-P, by dsimp; rw [two_nsmul, ← neg_add, ← two_nsmul, e, neg_neg]⟩

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L517-L539 (via LTS Wiki)
lemma homology1_api (A : TopRep.{0} ℤ G) :
    (∀ x : continuousCohomology 1 A, ∃ z : cocycles A 1, (π A 1).hom z = x) ∧
    (∀ z : cocycles A 1, (π A 1).hom z = 0 ↔
      ∃ f : (homogeneousCochains A).X 0, ((homogeneousCochains A).toCycles 0 1).hom f = z) ∧
    Function.Injective ((homogeneousCochains A).iCycles 1).hom := by
  let K := homogeneousCochains A; let φ := K.toCycles 0 1
  let h₁ := K.homologyIsCokernel 0 1 (by simp); let h₂ := TopModuleCat.isColimitCoker φ
  let iso := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have hπ : CategoryStruct.comp (K.homologyπ 1) iso.hom = TopModuleCat.cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  let isoK := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 1 2 (by simp)) (TopModuleCat.isLimitKer (K.d 1 2))
  have hiK : CategoryStruct.comp isoK.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨fun x => ?_, fun z => ?_, fun z₁ z₂ h => ?_⟩
  · obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective φ (iso.hom x)
    exact ⟨z, (bijective_of_isIso iso.hom).1 <| (congr_hom hπ z).trans hz⟩
  · refine ⟨fun h0 => (Submodule.Quotient.mk_eq_zero (LinearMap.range φ.hom.toLinearMap)).mp ?_,
      fun ⟨f, hf⟩ => hf ▸ congr_hom (K.toCycles_comp_homologyπ 0 1) f⟩
    change TopModuleCat.cokerπ φ z = 0
    rw [← congr_hom hπ, ConcreteCategory.comp_apply]; change iso.hom ((π A 1).hom z) = 0; rw [h0, map_zero]
  · apply (bijective_of_isIso isoK.hom).1; apply Subtype.ext
    have h1 := congr_hom hiK z₁; have h2 := congr_hom hiK z₂; simp only [ConcreteCategory.comp_apply] at h1 h2
    exact h1.trans (h.trans h2.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L541-L555 (via LTS Wiki)
lemma cocycle1_apply_mul (A : TopRep.{0} ℤ G) (z : cocycles A 1) (σ τ : G) :
    let c := ((homogeneousCochains A).iCycles 1).hom z
    c.1 1 (σ * τ) = c.1 1 σ + A.ρ σ (c.1 1 τ) := by
  intro c
  have hc : ((homogeneousCochains A).d 1 2).hom c = 0 := by
    have := congr_hom ((homogeneousCochains A).iCycles_d 1 2) z; simp only [ConcreteCategory.comp_apply] at this; exact this
  have hd : ((d A 2).hom c.1) 1 σ (σ * τ) = 0 := by
    have h0 := congrArg Subtype.val hc; rw [homogeneousCochains.d_apply] at h0
    exact DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (DFunLike.ext_iff.1 h0 1) σ) (σ * τ)
  simp only [d_succ, d_zero, hom_sub, hom_ofHom, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.sub_apply] at hd
  have hinv : A.ρ σ (c.1 1 τ) = c.1 σ (σ * τ) := by
    simpa [mul_inv_cancel_left] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 σ) σ) (σ * τ)
  rw [hinv]; exact eq_add_of_sub_eq' (sub_eq_zero.mp hd).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L557-L563 (via LTS Wiki)
lemma coboundary1_apply (A : TopRep.{0} ℤ G) (f : (homogeneousCochains A).X 0) (σ : G) :
    (((homogeneousCochains A).iCycles 1).hom (((homogeneousCochains A).toCycles 0 1).hom f)).1 1 σ =
      A.ρ σ (f.1 1) - f.1 1 := by
  have hd := congr_hom ((homogeneousCochains A).toCycles_i 0 1) f; simp only [ConcreteCategory.comp_apply] at hd
  rw [hd, homogeneousCochains.d_apply]
  have hinv : A.ρ σ (f.1 1) = f.1 σ := by simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (f.2 σ) σ
  rw [hinv]; simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L565-L587 (via LTS Wiki)
lemma cont_orbit (E : Affine ℚ) (Q : E.galoisRepresentation) :
    Continuous (fun σ : (Field.absoluteGaloisGroup ℚ) => E.galoisRepresentation.ρ σ Q) := by
  let X := E.galoisRepresentation
  let : DiscreteTopology X := ⟨X.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  rw [continuous_discrete_rng]; intro R; rw [isOpen_iff_mem_nhds]; intro σ hσ
  cases Q with
  | zero =>
    filter_upwards with τ
    have h0 (g : (Field.absoluteGaloisGroup ℚ)) : X.ρ g (0 : X) = 0 := map_zero _
    change X.ρ τ (0 : X) ∈ ({R} : Set _); rw [h0 τ]; exact h0 σ ▸ hσ
  | some x y h =>
    let F : IntermediateField ℚ (AlgebraicClosure ℚ) := adjoin ℚ ({x, y} : Set _)
    have : FiniteDimensional ℚ F := finiteDimensional_adjoin fun z _ => ((isAlgebraic ℚ).isAlgebraic z).isIntegral
    let σ' : ((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) := σ
    refine Filter.mem_of_superset (((fixingSubgroup_isOpen F).leftCoset σ').mem_nhds
      ⟨1, F.fixingSubgroup.one_mem, mul_one σ'⟩) ?_
    rintro τ ⟨g, hg, rfl⟩; let g' : (Field.absoluteGaloisGroup ℚ) := g
    have hgx : g x = x := hg ⟨x, subset_adjoin _ _ (Set.mem_insert _ _)⟩
    have hgy : g y = y := hg ⟨y, subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
    have hs : X.ρ g' (Point.some x y h) = Point.some x y h := by change Point.some (g x) (g y) _ = _; congr 1
    change X.ρ (σ * g') (Point.some x y h) ∈ ({R} : Set _)
    rw [map_mul]; change X.ρ σ (X.ρ g' (Point.some x y h)) ∈ ({R} : Set _); rw [hs]; exact hσ


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L650-L713 (via LTS Wiki)
lemma quadratic_kummer (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    (ψ : K.fixingSubgroup →* ℤˣ) (hψ_open : IsOpen {τ : K.fixingSubgroup | ψ τ = 1}) :
    ∃ (α : Kˣ) (s : (AlgebraicClosure ℚ)ˣ), (s : (AlgebraicClosure ℚ)) ^ 2 = (α : (AlgebraicClosure ℚ)) ∧
      ∀ τ : K.fixingSubgroup, τ.1 (s : (AlgebraicClosure ℚ)) = ((ψ τ : ℤ) : (AlgebraicClosure ℚ)) * (s : (AlgebraicClosure ℚ)) := by
  let H := K.fixingSubgroup
  have hmem : {τ : H | ψ τ = 1} ∈ nhds (1 : H) := hψ_open.mem_nhds (by simp)
  rw [nhds_induced] at hmem; obtain ⟨U, hU, hUsub⟩ := hmem
  rw [OneMemClass.coe_one, (galGroupBasis ℚ (AlgebraicClosure ℚ)).nhds_one_hasBasis.mem_iff] at hU
  obtain ⟨_, ⟨_, ⟨F, hF : FiniteDimensional ℚ F, rfl⟩, rfl⟩, hFsub⟩ := hU
  let L := K ⊔ F; have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K F
  let M := normalClosure ℚ L (AlgebraicClosure ℚ); have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ L (AlgebraicClosure ℚ)
  have hMker : ∀ τ : H, τ.1 ∈ M.fixingSubgroup → ψ τ = 1 := fun τ hτ =>
    hUsub (hFsub (IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_normalClosure L)) hτ))
  let : Algebra K M := (IntermediateField.inclusion (le_sup_left.trans (le_normalClosure L))).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨isAlgClosed ℚ, isAlgebraic ℚ⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  have : Normal K (AlgebraicClosure ℚ) := Normal.tower_top_of_normal ℚ K (AlgebraicClosure ℚ)
  have : Normal ℚ M := normalClosure.normal ℚ L (AlgebraicClosure ℚ)
  have : Normal K M := Normal.tower_top_of_normal ℚ K M
  have : IsGalois K M := {}
  let G := M ≃ₐ[K] M
  let resM : H →* G := (AlgEquiv.restrictNormalHom M).comp (fixingSubgroupEquiv K).toMonoidHom
  have hresM : ∀ (τ : H) (x : M), (resM τ x : (AlgebraicClosure ℚ)) = τ.1 (x : (AlgebraicClosure ℚ)) := fun τ x =>
    AlgEquiv.restrictNormal_commutes (fixingSubgroupEquiv K τ) M x
  have hsurj : Function.Surjective resM := fun σ =>
    ⟨(fixingSubgroupEquiv K).symm (σ.liftNormal (AlgebraicClosure ℚ)),
      AlgEquiv.ext fun x => Subtype.ext <| (hresM _ x).trans (σ.liftNormal_commutes (AlgebraicClosure ℚ) x)⟩
  let liftM := fun σ => choose (hsurj σ); have hliftM : ∀ σ, resM (liftM σ) = σ := fun σ => choose_spec (hsurj σ)
  let ψbar : G → ℤˣ := fun σ => ψ (liftM σ)
  have hψbar : ∀ τ : H, ψ τ = ψbar (resM τ) := fun τ => by
    have h1 := hMker (τ⁻¹ * liftM (resM τ)) fun x => by
      change τ.1⁻¹ ((liftM (resM τ)).1 x.1) = x.1; rw [← hresM, hliftM, hresM]; exact τ.1.symm_apply_apply x.1
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  have hψbar_one : ψbar 1 = 1 := by have := hψbar 1; rw [map_one, map_one] at this; exact this.symm
  have hψbar_mul : ∀ σ₁ σ₂ : G, ψbar (σ₁ * σ₂) = ψbar σ₁ * ψbar σ₂ := fun σ₁ σ₂ => by
    have h := hψbar (liftM σ₁ * liftM σ₂); rw [map_mul, map_mul, hliftM, hliftM] at h; exact h.symm
  let c : G → M := fun σ => ((ψbar σ : ℤ) : M)
  have hlin : LinearIndependent M (fun σ : G => (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) :=
    (linearIndependent_algHom_toLinearMap K M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hne : (∑ σ : G, c σ • (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) ≠ 0 := fun h0 => by
    have h1 := linearIndependent_iff'.mp hlin Finset.univ c h0 1 (Finset.mem_univ 1)
    dsimp [c] at h1; rw [hψbar_one] at h1; simp at h1
  obtain ⟨a, ha⟩ : ∃ a : M, (∑ σ : G, c σ * σ a) ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext fun a => by simpa [LinearMap.sum_apply] using hall a)
  let s₀ : M := ∑ σ : G, c σ * σ a
  have hs₀_act : ∀ ρ : G, ρ s₀ = c ρ * s₀ := fun ρ => by
    have h1 : ρ s₀ = ∑ σ : G, c σ * (ρ * σ) a := by simp only [s₀, c, map_sum, map_mul, map_intCast]; rfl
    rw [h1, Fintype.sum_equiv (Equiv.mulLeft ρ) _ (fun σ => c (ρ⁻¹ * σ) * σ a) (fun σ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : ψbar ρ⁻¹ = ψbar ρ := mul_right_cancel <| by rw [← hψbar_mul, inv_mul_cancel, hψbar_one, Int.units_mul_self]
    dsimp [c]; rw [hψbar_mul, hinv]; push_cast; ring
  have hs₀_sq : s₀ ^ 2 ∈ fixedField (⊤ : Subgroup G) := fun ⟨ρ, _⟩ => by
    change ρ (s₀ ^ 2) = s₀ ^ 2; rw [map_pow, hs₀_act ρ, mul_pow]
    have hsq : c ρ ^ 2 = 1 := by dsimp [c]; exact_mod_cast (show ((ψbar ρ : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
    rw [hsq, one_mul]
  rw [IsGalois.fixedField_top, mem_bot] at hs₀_sq
  obtain ⟨α₀, hα₀⟩ := hs₀_sq
  refine ⟨Units.mk0 α₀ fun h0 => ha (sq_eq_zero_iff.mp (by rw [h0, map_zero] at hα₀; exact hα₀.symm)),
    Units.mk0 (s₀ : (AlgebraicClosure ℚ)) (by exact_mod_cast ha), (congrArg (fun x : M => (x : (AlgebraicClosure ℚ))) hα₀).symm, fun τ => ?_⟩
  change τ.1 (s₀ : (AlgebraicClosure ℚ)) = ((ψ τ : ℤ) : (AlgebraicClosure ℚ)) * (s₀ : (AlgebraicClosure ℚ))
  rw [← hresM τ s₀, hs₀_act (resM τ)]; dsimp [c]; rw [hψbar τ]

end


section
variable (E : Affine ℚ)

/-- A geometric point gives a continuous homogeneous zero-cochain. -/
lemma orbit_cochain (Q : E.galoisRepresentation) :
    ∃ b : (homogeneousCochains E.galoisRepresentation).X 0, b.1 1 = Q := by
  let X := E.galoisRepresentation
  refine ⟨⟨⟨fun σ => X.ρ σ Q, cont_orbit E Q⟩, fun g => ?_⟩, ?_⟩
  · ext σ
    change X.ρ g (X.ρ (g⁻¹ * σ) Q) = X.ρ σ Q
    rw [← show X.ρ (g * (g⁻¹ * σ)) Q = X.ρ g (X.ρ (g⁻¹ * σ) Q) by rw [map_mul]; rfl,
      mul_inv_cancel_left]
  · change X.ρ 1 Q = Q
    rw [map_one]; rfl

lemma exact_at_one (z : cocycles E.galoisRepresentation 1)
    (Q : E.galoisRepresentation)
    (h : ∀ σ, (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom z).1 1 σ =
        E.galoisRepresentation.ρ σ Q - Q) :
    (π E.galoisRepresentation 1).hom z = 0 := by
  let X := E.galoisRepresentation
  let K := homogeneousCochains X
  obtain ⟨b, hb⟩ := orbit_cochain E Q
  apply ((homology1_api X).2.1 z).mpr
  refine ⟨b, (homology1_api X).2.2 ?_⟩
  apply Subtype.ext
  ext g₁ g₂
  have heq (c : K.X 1) : X.ρ g₁ (c.1 1 (g₁⁻¹ * g₂)) = c.1 g₁ g₂ := by
    simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g₁) g₁) g₂
  rw [← heq, ← heq, coboundary1_apply, hb, h]

lemma divide_zero_cochain (hd : Function.Surjective (fun P : E.galoisRepresentation => (2 : ℕ) • P))
    (m : ℕ) (b : (homogeneousCochains E.galoisRepresentation).X 0) :
    ∃ c : (homogeneousCochains E.galoisRepresentation).X 0, (2^m : ℕ) • c = b := by
  induction m generalizing b with
  | zero => exact ⟨b, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨P, hP⟩ := hd (a.1 1)
    obtain ⟨c, hc⟩ := orbit_cochain E P
    have hca : (2 : ℕ) • c = a := by
      apply Subtype.ext
      ext σ
      have hh (f : (homogeneousCochains E.galoisRepresentation).X 0) :
          E.galoisRepresentation.ρ σ (f.1 1) = f.1 σ := by
        simpa [inv_mul_cancel] using DFunLike.congr_fun (f.2 σ) σ
      change (2 : ℕ) • c.1 σ = a.1 σ
      rw [← hh c, hc, ← map_nsmul, show (2 : ℕ) • P = a.1 1 from hP, hh]
    exact ⟨c, by rw [pow_succ, mul_smul, hca, ha]⟩

/-- Prescribe the bottom representative, not just its cohomology class. -/
lemma lift_at_depth (hd : Function.Surjective (fun P : E.galoisRepresentation => (2 : ℕ) • P))
    (n : ℕ) (z : cocycles E.galoisRepresentation 1)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : (2^n : ℕ) • x = (π E.galoisRepresentation 1).hom z) :
    ∃ c : cocycles E.galoisRepresentation 1,
      (π E.galoisRepresentation 1).hom c = x ∧ (2^n : ℕ) • c = z := by
  let X := E.galoisRepresentation
  let K := homogeneousCochains X
  obtain ⟨sur, ker, _⟩ := homology1_api X
  obtain ⟨c, hc⟩ := sur x
  obtain ⟨a, ha⟩ := (ker ((2^n : ℕ) • c - z)).mp (by rw [map_sub, map_nsmul, hc, hx, sub_self])
  obtain ⟨b, hb⟩ := divide_zero_cochain E hd n a
  refine ⟨c - (K.toCycles 0 1).hom b, ?_, ?_⟩
  · rw [map_sub, hc, (ker _).mpr ⟨b, rfl⟩, sub_zero]
  · rw [smul_sub, ← map_nsmul, hb, ha, sub_sub_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L628-L642 (via LTS Wiki)
lemma local_split {V : Type} (L : V → Type) [∀ v, Field (L v)] [∀ v, Algebra ℚ (L v)]
    (z : cocycles E.galoisRepresentation 1)
    (hz : (π E.galoisRepresentation 1).hom z ∈
      ContinuousCohomology.tateShafarevich L E.galoisRepresentation 1)
    (v : V) :
    ∃ P : E.galoisRepresentation, ∀ τ : Field.absoluteGaloisGroup (L v),
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (L v)) τ
      (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom z).1 1 g =
        E.galoisRepresentation.ρ g P - P := by
  let X := E.galoisRepresentation
  let K := homogeneousCochains X
  let φv := Field.absoluteGaloisGroup.map (algebraMap ℚ (L v))
  let Xv := TopRep.res (φv : Field.absoluteGaloisGroup (L v) →* (Field.absoluteGaloisGroup ℚ)) X
  have hresπ : (π Xv 1).hom ((cocyclesMap φv (𝟙 Xv) 1).hom z) = 0 := by
    have hnat := congr_hom (π_map φv (𝟙 Xv) 1) z
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [← hnat]
    exact (mem_tateShafarevich _ _ _ _).mp hz v
  obtain ⟨fv, hfv⟩ := (homology1_api Xv).2.1 _ |>.mp hresπ
  refine ⟨fv.1 1, fun τ => ?_⟩
  have hpt := congrArg (fun z : cocycles Xv 1 => (((homogeneousCochains Xv).iCycles 1).hom z).1 1 τ) hfv
  rw [coboundary1_apply Xv fv τ] at hpt
  have hcomm := congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φv (𝟙 Xv)) 1) z
  simp only [ConcreteCategory.comp_apply] at hcomm
  have hres := congrArg (fun c : (homogeneousCochains Xv).X 1 => c.1 1 τ) hcomm
  have hres2 : (((cochainsMap φv (𝟙 Xv)).f 1).hom ((K.iCycles 1).hom z)).1 1 τ =
      ((K.iCycles 1).hom z).1 1 (φv τ) := by
    change ((K.iCycles 1).hom z).1 (φv 1) (φv τ) = _
    rw [map_one]
  exact (hpt.trans (hres.trans hres2)).symm

end

section
variable (w : ℤ)

lemma model_ns (hw : w ≠ 0) (x y : (AlgebraicClosure ℚ)) :
    ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y ↔ y ^ 2 = x ^ 3 + (w : (AlgebraicClosure ℚ)) * x := by
  simpa using ns_short w 0 (by simp [hw]) x y

lemma divide_geom (hw : w ≠ 0) :
    Function.Surjective (fun P : (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) => (2 : ℕ) • P) := by
  have h := surj_two w 0 (by simp [hw])
  rw [Int.cast_zero] at h
  exact h

lemma two_coordinates (hw : w ≠ 0) {x y : (AlgebraicClosure ℚ)} (h : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : (2 : ℕ) • Point.some x y h = 0) :
    y = 0 ∧ (x = 0 ∨ x^2 = -(w : (AlgebraicClosure ℚ))) := by
  have he : Point.some x y h = -Point.some x y h :=
    eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using ht)
  have hneg := negY_short w 0 x y
  rw [Int.cast_zero] at hneg
  rw [Point.neg_some, Point.some.injEq, hneg] at he
  have hy : y = 0 := (mul_eq_zero.mp (show (2 : (AlgebraicClosure ℚ)) * y = 0 by linear_combination he.2)).resolve_left (by norm_num)
  have heq := (model_ns w hw x y).mp h
  rw [hy, zero_pow two_ne_zero] at heq
  exact ⟨hy, (mul_eq_zero.mp (show x * (x^2 + w) = 0 by linear_combination -heq)).imp_right eq_neg_of_add_eq_zero_left⟩

lemma horizontal (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0) :
    (2 : ℕ) • Point.some 0 0 ht = 0 ∧
    ∀ g : (Field.absoluteGaloisGroup ℚ), (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)).ρ g (Point.some 0 0 ht) = Point.some 0 0 ht := by
  constructor
  · rw [two_nsmul]
    apply Point.add_of_Y_eq rfl
    have h := negY_short w 0 0 0
    rw [Int.cast_zero, neg_zero] at h
    exact h.symm
  · intro g
    change Point.map g.toAlgHom (.some 0 0 ht) = .some 0 0 ht
    rw [Point.map_some]
    simp

lemma away_sum (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (P Q : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point) (hp : (2 : ℕ) • P = 0) (hq : (2 : ℕ) • Q = 0)
    (hp' : ¬ (P = 0 ∨ P = .some 0 0 ht)) (hq' : ¬ (Q = 0 ∨ Q = .some 0 0 ht)) :
    P + Q = 0 ∨ P + Q = .some 0 0 ht := by
  cases P with
  | zero => exact (hp' (.inl rfl)).elim
  | some a u ha =>
    cases Q with
    | zero => exact (hq' (.inl rfl)).elim
    | some b v hb =>
      obtain ⟨rfl, h₁⟩ := two_coordinates w hw ha hp
      obtain ⟨rfl, h₂⟩ := two_coordinates w hw hb hq
      have ha2 := h₁.resolve_left fun h => hp' (.inr (by subst a; rfl))
      have hb2 := h₂.resolve_left fun h => hq' (.inr (by subst b; rfl))
      by_cases hab : a = b
      · subst b
        exact .inl (by rw [two_nsmul] at hp; exact hp)
      have hs := (sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hb2.symm)).resolve_left hab
      right
      rw [Point.add_some (fun h => hab h.1), Point.some.injEq]
      have hsl : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).slope a b 0 0 = 0 := by rw [slope_of_X_ne hab]; simp
      have hc := curve_bc w 0
      simp only [Int.cast_zero] at hc
      constructor
      · rw [addX, hsl, hc]
        simp [hs]
      · rw [addY, negAddY, hsl, negY, hc]
        simp

end

section
variable (w : ℤ)

/-- The coordinate law for translation by an affine point of order two. -/
lemma translate_coords (hw : w ≠ 0) {x y a X Y : (AlgebraicClosure ℚ)}
    (h : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y) (ha : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular a 0)
    (h' : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular X Y)
    (hne : x ≠ a)
    (he : Point.some x y h + Point.some a 0 ha = Point.some X Y h') :
    X = (a*x + 2*a^2 + w)/(x-a) ∧ Y = -(3*a^2+w)*y/(x-a)^2 := by
  have hc := curve_bc w 0
  simp only [Int.cast_zero] at hc
  have hy := (model_ns w hw x y).mp h
  have hb := (model_ns w hw a 0).mp ha
  have hsl : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).slope x a y 0 = y/(x-a) := by rw [slope_of_X_ne hne, sub_zero]
  rw [Point.add_some (fun h => hne h.1), Point.some.injEq] at he
  have hx : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).addX x a (((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).slope x a y 0) =
      (a*x + 2*a^2 + w)/(x-a) := by
    rw [addX, hsl, hc]
    simp only [zero_mul, add_zero, sub_zero]
    field_simp [sub_ne_zero.mpr hne]
    linear_combination hy - hb
  refine ⟨he.1.symm.trans hx, he.2.symm.trans ?_⟩
  rw [addY, negAddY, hx, hsl, negY, hc]
  simp only [zero_mul, sub_zero]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- A square root of the descent coordinate on the doubled point. -/
lemma half_formula (hw : w ≠ 0) {x y u v : (AlgebraicClosure ℚ)}
    (h : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y) (hp : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular u v)
    (he : (2 : ℕ) • Point.some x y h = Point.some u v hp) :
    y ≠ 0 ∧ ((x^2-w)/(2*y))^2 = u := by
  have hc := curve_bc w 0
  have hn := negY_short w 0 x y
  simp only [Int.cast_zero] at hc hn
  have hy : y ≠ 0 := fun h0 => Point.some_ne_zero _ <|
    he.symm.trans (by rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [hn, h0, neg_zero]))
  have hne : y ≠ ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).negY x y := by
    rw [hn]; intro e
    exact hy ((mul_eq_zero.mp (show (2 : (AlgebraicClosure ℚ))*y = 0 by linear_combination e)).resolve_left (by norm_num))
  rw [two_nsmul, Point.add_some (fun h => hne h.2), Point.some.injEq] at he
  refine ⟨hy, ?_⟩
  rw [← he.1, addX, slope_of_Y_ne rfl hne, hn, hc]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
  rw [show y+y = 2*y by ring]
  field_simp [hy]
  linear_combination 8 * x * (model_ns w hw x y).mp h

end

/-- A continuous binary character, specified by its kernel, cuts out a rational square class. -/
lemma square_class (D : (Field.absoluteGaloisGroup ℚ) → Prop) (ho : IsOpen {g | D g})
    (hm : ∀ g h, D (g*h) ↔ (D g ↔ D h)) :
    ∃ (d : ℚ) (s : (AlgebraicClosure ℚ)), s ≠ 0 ∧ s^2 = d ∧ ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s ↔ D g := by
  let χ : (Field.absoluteGaloisGroup ℚ) →* ℤˣ := {
    toFun := fun g => if D g then 1 else -1
    map_one' := if_pos (by simpa using (hm 1 1).mpr Iff.rfl)
    map_mul' := fun g h => by
      by_cases hg : D g <;> by_cases hh : D h <;> simp [hm, hg, hh] }
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := ⊥
  let ψ := χ.comp K.fixingSubgroup.subtype
  have hχ (g : (Field.absoluteGaloisGroup ℚ)) : χ g = 1 ↔ D g := by simp [χ]
  have hopen : IsOpen {g : K.fixingSubgroup | ψ g = 1} := by
    change IsOpen {g : K.fixingSubgroup | χ g.1 = 1}
    have e : {g : K.fixingSubgroup | χ g.1 = 1} =
        (fun g : K.fixingSubgroup => (g.1 : (Field.absoluteGaloisGroup ℚ))) ⁻¹' {g | D g} := Set.ext fun g => hχ g.1
    rw [e]
    exact ho.preimage (show Continuous (fun g : K.fixingSubgroup => (g.1 : (Field.absoluteGaloisGroup ℚ))) from continuous_subtype_val)
  obtain ⟨a,s,hs,hact⟩ := quadratic_kummer K ψ hopen
  obtain ⟨d,hd⟩ := IntermediateField.mem_bot.mp (show (a.val : (AlgebraicClosure ℚ)) ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) from a.val.2)
  refine ⟨d,s,s.ne_zero,hs.trans (by simpa using hd.symm), fun g => ?_⟩
  have hg : g ∈ K.fixingSubgroup := by rw [show K = ⊥ from rfl, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top _
  have he : g.toAlgHom (s : (AlgebraicClosure ℚ)) = ((χ g : ℤ) : (AlgebraicClosure ℚ)) * (s : (AlgebraicClosure ℚ)) := hact ⟨g,hg⟩
  rw [he, mul_eq_right₀ s.ne_zero, ← hχ]
  constructor
  · intro h
    apply Units.ext
    change (χ g : ℤ) = 1
    exact_mod_cast h
  · intro h
    simp [h]

lemma binary_sum {A : Type*} [AddCommGroup A] (T P Q : A)
    (ht : (2 : ℕ) • T = 0)
    (h : ¬ (P = 0 ∨ P = T) → ¬ (Q = 0 ∨ Q = T) → P + Q = 0 ∨ P + Q = T) :
    (P + Q = 0 ∨ P + Q = T) ↔ ((P = 0 ∨ P = T) ↔ (Q = 0 ∨ Q = T)) := by
  have hn : -T = T := (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using ht)).symm
  by_cases hp : P = 0 ∨ P = T
  · rw [iff_true_intro hp, true_iff]
    rcases hp with rfl | rfl
    · simp
    · rw [add_eq_zero_iff_neg_eq, hn, add_eq_left, eq_comm (a := P), or_comm]
  by_cases hq : Q = 0 ∨ Q = T
  · rw [iff_true_intro hq, iff_true]
    rcases hq with rfl | rfl
    · simp
    · rw [add_eq_zero_iff_eq_neg, hn, add_eq_right, or_comm]
  exact iff_of_true (h hp hq) (iff_of_false hp hq)

section
variable (w : ℤ)

/-- This sign detects the quotient of the two-torsion by the rational kernel.
At the exceptional point with abscissa zero use x itself. -/
lemma sign_on_half (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    {x y u : (AlgebraicClosure ℚ)} (h : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular x y)
    (hy : y ≠ 0) (hu : ((x^2-w)/(2*y))^2 = u)
    (g : (Field.absoluteGaloisGroup ℚ)) (P : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point) (hp : (2 : ℕ) • P = 0)
    (he : Point.some x y h + P = Point.map g.toAlgHom (Point.some x y h)) :
    let r := if u = 0 then x else (x^2-w)/(2*y)
    g.toAlgHom r = r ↔ P = 0 ∨ P = .some 0 0 ht := by
  intro r
  have hw' : (w : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hw
  have hx : x ≠ 0 := fun h0 => hy (sq_eq_zero_iff.mp (by rw [(model_ns w hw x y).mp h,h0]; ring))
  have hz (h0 : u = 0) : x^2 = (w : (AlgebraicClosure ℚ)) :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp (hu.trans h0))).resolve_right (mul_ne_zero (by norm_num) hy))
  rw [Point.map_some] at he
  cases P with
  | zero =>
    refine iff_of_true ?_ (.inl rfl)
    rw [show (Point.zero : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point) = 0 from rfl, add_zero, Point.some.injEq] at he
    simp only [r, apply_ite g.toAlgHom, map_div₀, map_sub, map_pow, map_intCast, map_mul, map_ofNat,
      ← he.1, ← he.2]
  | some a b ha =>
    obtain ⟨rfl, hb⟩ := two_coordinates w hw ha hp
    have hne : x ≠ a := by
      intro hx'
      apply hy
      apply sq_eq_zero_iff.mp
      rw [(model_ns w hw x y).mp h, hx', ← (model_ns w hw a 0).mp ha]
      norm_num
    obtain ⟨hX, hY⟩ := translate_coords w hw h ha _ hne he
    by_cases ha0 : a = 0
    · subst a
      refine iff_of_true ?_ (.inr rfl)
      simp only [zero_mul, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero] at hX hY
      by_cases h0 : u = 0
      · simp only [r, if_pos h0, hX]
        exact (div_eq_iff hx).mpr (by rw [← hz h0]; ring)
      · simp only [r, if_neg h0, map_div₀, map_sub, map_pow, map_intCast, map_mul, map_ofNat, hX, hY]
        field_simp
        ring
    · have hwa : (w : (AlgebraicClosure ℚ)) = -a^2 := by linear_combination hb.resolve_left ha0
      have hX' : g.toAlgHom x = a*(x+a)/(x-a) := by rw [hX, hwa]; ring
      have hY' : g.toAlgHom y = -(2*a^2)*y/(x-a)^2 := by rw [hY, hwa]; ring
      have hsign : g.toAlgHom r = -r := by
        by_cases h0 : u = 0
        · simp only [r, if_pos h0, hX']
          field_simp [sub_ne_zero.mpr hne]
          linear_combination hz h0 + hwa
        · simp only [r, if_neg h0, map_div₀, map_sub, map_pow, map_intCast, map_mul, map_ofNat, hX', hY']
          rw [hwa]
          field_simp [sub_ne_zero.mpr hne]
          ring
      have hr : r ≠ 0 := by
        dsimp [r]; split
        · exact hx
        · intro e; rw [e] at hu; simp_all
      refine iff_of_false (fun e => hr ?_) ?_
      · exact (mul_eq_zero.mp (show (2 : (AlgebraicClosure ℚ))*r = 0 by linear_combination hsign - e)).resolve_left (by norm_num)
      · rintro (e|e)
        · exact Point.some_ne_zero _ e
        · exact ha0 (Point.some.inj e).1

lemma same_radical {s t : (AlgebraicClosure ℚ)} (h : s^2 = t^2) (g : (Field.absoluteGaloisGroup ℚ)) :
    g.toAlgHom s = s ↔ g.toAlgHom t = t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rfl
  · simp

lemma projected_half (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (s : (AlgebraicClosure ℚ)) (u v : ℚ) (hp : v^2 = u^3 + w*u)
    (hs : s^2 = if u = 0 then (w : (AlgebraicClosure ℚ)) else (u : (AlgebraicClosure ℚ))) :
    let A := (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ))
    ∃ Q : A, (∀ g : (Field.absoluteGaloisGroup ℚ), (2 : ℕ) • (A.ρ g Q - Q) = 0) ∧
      ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s ↔ A.ρ g Q - Q = 0 ∨ A.ρ g Q - Q = Point.some 0 0 ht := by
  intro A
  have hn := (model_ns w hw u v).mpr (by exact_mod_cast hp)
  obtain ⟨Q,hQ⟩ := divide_geom w hw (Point.some _ _ hn)
  change (2 : ℕ) • Q = Point.some _ _ hn at hQ
  have h2 (g : (Field.absoluteGaloisGroup ℚ)) : (2 : ℕ) • (A.ρ g Q - Q) = 0 := by
    rw [smul_sub, ← map_nsmul, hQ]
    apply sub_eq_zero.mpr
    change Point.map g.toAlgHom (Point.some _ _ hn) = Point.some _ _ hn
    rw [Point.map_some, Point.some.injEq]; simp
  refine ⟨Q,h2,fun g => ?_⟩
  cases Q with
  | zero => exact (Point.some_ne_zero hn (hQ.symm.trans (nsmul_zero 2))).elim
  | some x y h =>
    obtain ⟨hy,hu⟩ := half_formula w hw h hn hQ
    have H := sign_on_half w hw ht h hy hu g _ (h2 g) (by
      have aux (P R : A) : P + (R - P) = R := by rw [add_comm, sub_add_cancel]
      exact aux (Point.some x y h) (A.ρ g (Point.some x y h)))
    refine Iff.trans (same_radical ?_ g) H
    rw [hs]
    by_cases hz : u = 0
    · subst u
      rw [Rat.cast_zero] at hu
      simp only [Rat.cast_zero, if_true]
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hu)).resolve_right
        (mul_ne_zero (by norm_num) hy))).symm
    · rw [if_neg hz, if_neg (by exact_mod_cast hz : (u : (AlgebraicClosure ℚ)) ≠ 0), hu]

end

section
variable (w : ℤ)

/-- Construct a preimage on the original curve from a rational point on the
partner. The involution above it is translation by the rational two-torsion. -/
lemma dual_coords (hw : w ≠ 0) (u : ℚ) (s : (AlgebraicClosure ℚ)) (hs : s ≠ 0) (hu : s^2 = u)
    (hp : u = -4 * (w : ℚ) ∨ ∃ v : ℚ, v^2 = u^3 - 4*w*u) :
    ∃ x y : (AlgebraicClosure ℚ), x ≠ 0 ∧ y^2 = x^3 + w*x ∧
      (∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s → g.toAlgHom x = x ∧ g.toAlgHom y = y) ∧
      (∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s ≠ s →
        g.toAlgHom x = w/x ∧ g.toAlgHom y = -(w : (AlgebraicClosure ℚ))*y/x^2) := by
  have neg (g : (Field.absoluteGaloisGroup ℚ)) (hg : g.toAlgHom s ≠ s) : g.toAlgHom s = -s :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hu, map_ratCast])).resolve_left hg
  rcases hp with hp | ⟨v,hv⟩
  · have hs2 : s^2 = -4*(w : (AlgebraicClosure ℚ)) := by rw [hu,hp]; push_cast; rfl
    refine ⟨s/2, 0, div_ne_zero hs (by norm_num), ?_, ?_, ?_⟩
    · linear_combination -(s/8)*hs2
    · intro g hg; simp [hg, map_ofNat]
    · intro g hg
      rw [map_div₀, neg g hg, map_ofNat, map_zero]
      constructor
      · field_simp
        linear_combination -hs2
      · simp
  · let x := ((u : (AlgebraicClosure ℚ)) + v/s)/2
    have hv' : (v : (AlgebraicClosure ℚ))^2 = (u : (AlgebraicClosure ℚ))^3 - 4*w*u := by exact_mod_cast hv
    have hx : x * (u-x) = (w : (AlgebraicClosure ℚ)) := by
      dsimp [x]
      field_simp
      linear_combination ((u : (AlgebraicClosure ℚ))^2 - 4*w)*hu - hv'
    have hx0 : x ≠ 0 := left_ne_zero_of_mul (hx.symm ▸ (by exact_mod_cast hw : (w : (AlgebraicClosure ℚ)) ≠ 0))
    refine ⟨x, s*x, hx0, ?_, ?_, ?_⟩
    · rw [mul_pow, hu, ← hx]; ring
    · intro g hg; simp [x, hg, map_ofNat]
    · intro g hg
      have gx : g.toAlgHom x = w/x := by
        rw [eq_div_iff hx0, ← hx]
        simp only [x, map_div₀, map_add, map_ratCast, map_ofNat, neg g hg]
        ring
      rw [map_mul, gx, neg g hg]
      exact ⟨rfl, by field_simp⟩

lemma dual_principal (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (u : ℚ) (s : (AlgebraicClosure ℚ)) (hs : s ≠ 0) (hu : s^2 = u)
    (hp : u = -4 * (w : ℚ) ∨ ∃ v : ℚ, v^2 = u^3 - 4*w*u)
    (z : (Field.absoluteGaloisGroup ℚ) → ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point)
    (hz : ∀ g, z g = 0 ∨ z g = Point.some 0 0 ht)
    (he : ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s ↔ z g = 0) :
    ∃ P : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point, ∀ g, z g = Point.map g.toAlgHom P - P := by
  obtain ⟨x,y,hx,hy,hpos,hneg⟩ := dual_coords w hw u s hs hu hp
  have h := (model_ns w hw x y).mpr hy
  refine ⟨Point.some x y h, fun g => ?_⟩
  change (z g : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point) = Point.map g.toAlgHom (Point.some x y h) - Point.some x y h
  rw [eq_sub_iff_add_eq, add_comm]
  change Point.some x y h + z g = Point.map g.toAlgHom (Point.some x y h)
  rw [Point.map_some]
  by_cases hg : g.toAlgHom s = s
  · rw [(he g).mp hg, add_zero, Point.some.injEq]
    exact ⟨(hpos g hg).1.symm, (hpos g hg).2.symm⟩
  · have hT := (hz g).resolve_left (mt (he g).mpr hg)
    rw [hT, Point.add_some (fun e => hx e.1)]
    have hc := translate_coords w hw h ht _ hx (Point.add_some (fun e => hx e.1))
    simp only [zero_mul, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero] at hc
    rw [Point.some.injEq]
    exact ⟨hc.1.trans (hneg g hg).1.symm, hc.2.trans (hneg g hg).2.symm⟩

end

lemma finite_levels (E : Affine ℚ)
    (hd : Function.Surjective (fun P : E.galoisRepresentation => (2 : ℕ) • P))
    (x : E.tateShafarevich) (ht : ∀ n : ℕ, ∃ y : E.tateShafarevich, (2^n : ℕ) • y = x)
    (z : cocycles E.galoisRepresentation 1)
    (hz : (π E.galoisRepresentation 1).hom z = x.1)
    (h2 : (2 : ℕ) • z = 0) (n : ℕ) :
    let A := E.galoisRepresentation
    ∃ c : (Field.absoluteGaloisGroup ℚ) → A, Continuous c ∧
        (∀ g h, c (g*h) = c g + A.ρ g (c h)) ∧
        (∀ g, (2^(n+1) : ℕ) • c g = 0) ∧
        (∀ v : InfinitePlace ℚ, ∃ P : A, ∀ t : Field.absoluteGaloisGroup v.Completion,
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion) t
          c g = A.ρ g P - P) ∧
        (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : A, ∀ t : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) t
          c g = A.ρ g P - P) ∧
        ∀ g, (2^n : ℕ) • c g = (((homogeneousCochains A).iCycles 1).hom z).1 1 g := by
  intro A
  obtain ⟨y,hy⟩ := ht n
  obtain ⟨b,hb,hbz⟩ := lift_at_depth E hd n z y.1 (by rw [hz]; exact congrArg Subtype.val hy)
  let K := homogeneousCochains A
  refine ⟨((K.iCycles 1).hom b).1 1, (((K.iCycles 1).hom b).1 1).continuous,
    cocycle1_apply_mul A b, ?_, ?_, ?_, ?_⟩
  · intro g
    have e : (2^(n+1) : ℕ) • b = 0 := by rw [pow_succ', mul_smul, hbz, h2]
    have h := congrArg (fun z => ((K.iCycles 1).hom z).1 1 g) e
    rw [map_nsmul, map_zero] at h
    exact h
  · exact local_split E (fun v : InfinitePlace ℚ => v.Completion) b (by rw [hb]; exact y.2.1)
  · exact local_split E (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) b
      (by rw [hb]; exact y.2.2)
  · intro g
    have h := congrArg (fun z => ((K.iCycles 1).hom z).1 1 g) hbz
    rw [map_nsmul] at h
    exact h

lemma rescale_radical (d k : ℚ) (s : (AlgebraicClosure ℚ)) (hs : s ≠ 0) (hd : s^2 = d) (hk : k ≠ 0) :
    s*k ≠ 0 ∧ (s*(k : (AlgebraicClosure ℚ)))^2 = ((d*k^2 : ℚ) : (AlgebraicClosure ℚ)) ∧
      ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom (s*k) = s*k ↔ g.toAlgHom s = s := by
  have hn : (k : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hk
  exact ⟨mul_ne_zero hs hn, by rw [mul_pow, hd]; push_cast; rfl,
    fun g => by rw [map_mul, map_ratCast, mul_left_inj' hn]⟩

lemma binary_invariant (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup ℚ)) (T : A) (hT : ∀ g, A.ρ g T = T)
    (g : (Field.absoluteGaloisGroup ℚ)) (P : A) : (A.ρ g P = 0 ∨ A.ρ g P = T) ↔ P = 0 ∨ P = T := by
  have inv (Q : A) : A.ρ g⁻¹ (A.ρ g Q) = Q := by
    rw [← show A.ρ (g⁻¹ * g) Q = A.ρ g⁻¹ (A.ρ g Q) by rw [map_mul]; rfl, inv_mul_cancel, map_one]
    rfl
  constructor
  · intro h
    rw [← inv P]
    rcases h with h | h
    · exact .inl (by rw [h,map_zero])
    · exact .inr (by rw [h,hT])
  · rintro (rfl|rfl)
    · exact .inl (map_zero _)
    · exact .inr (hT _)

lemma binary_kernel {A : Type*} [AddCommGroup A] (T P Q : A)
    (ht : (2 : ℕ) • T = 0) (hp : P = 0 ∨ P = T) (hq : Q = 0 ∨ Q = T) :
    P + Q = 0 ↔ (P = 0 ↔ Q = 0) := by
  have h : T + T = 0 := by simpa [two_nsmul] using ht
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

lemma change_representative (E : Affine ℚ) (z : cocycles E.galoisRepresentation 1)
    (Q : E.galoisRepresentation) :
    let A := E.galoisRepresentation
    let K := homogeneousCochains A
    ∃ b : cocycles A 1, (π A 1).hom b = (π A 1).hom z ∧
      ∀ g, ((K.iCycles 1).hom b).1 1 g =
        ((K.iCycles 1).hom z).1 1 g - (A.ρ g Q - Q) := by
  intro A K
  obtain ⟨f,hf⟩ := orbit_cochain E Q
  refine ⟨z - (K.toCycles 0 1).hom f, ?_, fun g => ?_⟩
  · rw [map_sub, ((homology1_api A).2.1 _).mpr ⟨f,rfl⟩, sub_zero]
  · rw [map_sub, ← hf, ← coboundary1_apply A f]
    rfl

lemma two_of_values (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup ℚ)) (z : cocycles A 1)
    (h : ∀ g, (2 : ℕ) • (((homogeneousCochains A).iCycles 1).hom z).1 1 g = 0) :
    (2 : ℕ) • z = 0 := by
  let K := homogeneousCochains A
  apply (homology1_api A).2.2
  rw [map_zero]
  apply Subtype.ext
  ext g t
  have heq (c : K.X 1) : A.ρ g (c.1 1 (g⁻¹ * t)) = c.1 g t := by
    simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g) g) t
  rw [← heq, map_nsmul]
  change A.ρ g ((2 : ℕ) • ((K.iCycles 1).hom z).1 1 (g⁻¹ * t)) = 0
  rw [h, map_zero]

lemma global_projection (w : ℤ) (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (u : ℚ) (s : (AlgebraicClosure ℚ)) (hs : s ≠ 0) (hu : s^2 = u)
    (hp : u = w ∨ ∃ v : ℚ, v^2 = u^3 + w*u) :
    let A := (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ))
    ∃ Q : A, (∀ g : (Field.absoluteGaloisGroup ℚ), (2 : ℕ) • (A.ρ g Q - Q) = 0) ∧
      ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s ↔ A.ρ g Q - Q = 0 ∨ A.ρ g Q - Q = Point.some 0 0 ht := by
  rcases hp with hp | ⟨v,hv⟩
  · exact projected_half w hw ht s 0 0 (by ring) (by rw [hu,hp,if_pos rfl]; push_cast; rfl)
  · have hn : u ≠ 0 := by
      intro h
      rw [h, Rat.cast_zero] at hu
      exact hs (sq_eq_zero_iff.mp hu)
    exact projected_half w hw ht s u v hv (by rw [if_neg hn,hu])

lemma squarefree_radical (D : (Field.absoluteGaloisGroup ℚ) → Prop) (ho : IsOpen {g | D g})
    (hm : ∀ g h, D (g*h) ↔ (D g ↔ D h)) :
    ∃ (d : ℤ) (s : (AlgebraicClosure ℚ)), Squarefree d.natAbs ∧ s ≠ 0 ∧ s^2 = d ∧
      ∀ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s = s ↔ D g := by
  obtain ⟨q,t,ht,hq,hg⟩ := square_class D ho hm
  have hn : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero] at hq
    exact ht (sq_eq_zero_iff.mp hq)
  let z : ℤ := q.num * q.den
  have hz : z ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hn) (by exact_mod_cast q.den_ne_zero)
  obtain ⟨a,b,he,ha⟩ := Nat.sq_mul_squarefree z.natAbs
  have hb : b ≠ 0 := by
    intro e
    rw [e] at he
    exact (Int.natAbs_ne_zero.mpr hz) (by simpa using he.symm)
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℤ, d.natAbs = a ∧ (b : ℤ)^2*d = z := by
    have eq : (b : ℤ)^2 * a = (z.natAbs : ℤ) := by exact_mod_cast he
    rw [Int.natCast_natAbs] at eq
    rcases le_total 0 z with h|h
    · exact ⟨a, by simp, eq.trans (abs_of_nonneg h)⟩
    · exact ⟨-(a : ℤ), by simp, by rw [mul_neg,eq,abs_of_nonpos h,neg_neg]⟩
  let k := (q.den : ℚ)/b
  have hk : k ≠ 0 := div_ne_zero (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast hb)
  obtain ⟨h0,h1,h2⟩ := rescale_radical q k t ht hq hk
  have heq : q*k^2 = (d : ℚ) := by
    have h : (b : ℚ)^2*d = (q.num : ℚ)*q.den := by exact_mod_cast hd'
    have hq' := q.num_div_den
    have hn' : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    dsimp [k]
    nth_rw 1 [← hq']
    field_simp
    linear_combination -h
  rw [heq, Rat.cast_intCast] at h1
  exact ⟨d,t*k,hd.symm ▸ ha,h0,h1,fun g => (h2 g).trans (hg g)⟩

section
variable {p : ℕ} [Fact p.Prime]

lemma val_sum (a b : ℚ_[p]) (ha : a ≠ 0) (_hb : b ≠ 0)
    (hlt : a.valuation < b.valuation) : a+b ≠ 0 ∧ (a+b).valuation = a.valuation := by
  have hneg (z : ℚ_[p]) : (-z).valuation = z.valuation := by
    have h := congrArg Padic.valuation (neg_sq z)
    rw [Padic.valuation_pow, Padic.valuation_pow] at h
    omega
  have hs : a+b ≠ 0 := by
    intro h
    have e : a = -b := eq_neg_of_add_eq_zero_left h
    rw [e, hneg] at hlt
    omega
  have h₁ := Padic.le_valuation_add hs
  have h₂ := Padic.le_valuation_add (show (a+b)+(-b) ≠ 0 by simpa using ha)
  rw [hneg, add_neg_cancel_right] at h₂
  exact ⟨hs, by omega⟩

lemma even_abscissa {x y b : ℚ_[p]} (hx : x ≠ 0) (hb : b ≠ 0) (hv : b.valuation = 0)
    (he : y^2 = x^3+b*x) : Even x.valuation := by
  have eq : y^2 = x*(x^2+b) := by rw [he]; ring
  have aux (hn : x^2+b ≠ 0) :
      2*y.valuation = x.valuation + (x^2+b).valuation := by
    have h := congrArg Padic.valuation eq
    rw [Padic.valuation_pow,Padic.valuation_mul hx hn] at h
    simpa using h
  rcases lt_trichotomy x.valuation 0 with h|h|h
  · obtain ⟨hn,hs⟩ := val_sum (x^2) b (pow_ne_zero _ hx) hb (by rw [Padic.valuation_pow]; omega)
    have H := aux hn
    rw [hs, Padic.valuation_pow] at H
    exact ⟨y.valuation - x.valuation, by omega⟩
  · rw [h]; exact ⟨0, by simp⟩
  · obtain ⟨hn,hs⟩ := val_sum b (x^2) hb (pow_ne_zero _ hx) (by rw [Padic.valuation_pow]; omega)
    rw [add_comm b] at hn hs
    have H := aux hn
    rw [hs] at H
    exact ⟨y.valuation, by omega⟩

end

lemma squarefree_support (b d : ℤ) (hb : b ≠ 0) (hd : Squarefree d.natAbs)
    (hl : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let F := v.adicCompletion ℚ
      ∃ k : F, k ≠ 0 ∧ let u := (d : F)*k^2; u = 1 ∨ u = b ∨ ∃ y : F, y^2 = u^3 + b*u) :
    d.natAbs ∣ b.natAbs := by
  have hb' := Int.natAbs_ne_zero.mpr hb
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hb']
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hb'⟩
  by_contra hnd
  let : Fact p.Prime := ⟨hpr⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,hpr⟩
  let j : v.adicCompletion ℚ ≃A[ℚ] ℚ_[p] := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p,hpr⟩).symm
  obtain ⟨k,hk,h⟩ := hl v
  have hD : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp hd.ne_zero
  have hB : (b : ℚ_[p]) ≠ 0 := by exact_mod_cast hb
  have hK : j k ≠ 0 := (map_ne_zero_iff j j.injective).mpr hk
  have hv : (b : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_intCast,padicValInt,padicValNat.eq_zero_of_not_dvd hnd]; rfl
  have h1 : (d : ℚ_[p]).valuation = 1 := by
    rw [Padic.valuation_intCast,padicValInt,← Nat.factorization_def _ hpr,
      Nat.factorization_eq_one_of_squarefree hd hpr hpd]; rfl
  let x := j ((d : v.adicCompletion ℚ)*k^2)
  have he : x = (d : ℚ_[p])*(j k)^2 := by simp [x]
  have hx : x ≠ 0 := by rw [he]; exact mul_ne_zero hD (pow_ne_zero _ hK)
  have hev : Even x.valuation := by
    dsimp only at h
    rcases h with h | h | ⟨y,h⟩
    · have h' : x = 1 := by unfold x; rw [h, map_one]
      rw [h',Padic.valuation_one]; exact ⟨0, by simp⟩
    · have h' : x = b := by unfold x; rw [h, map_intCast]
      rw [h',hv]; exact ⟨0, by simp⟩
    · apply even_abscissa (y := j y) hx hB hv
      rw [← map_pow,h,map_add,map_pow j _ 3,map_mul j (b : v.adicCompletion ℚ),map_intCast]
  rw [he,Padic.valuation_mul hD (pow_ne_zero _ hK),h1,Padic.valuation_pow] at hev
  obtain ⟨a,ha⟩ := hev
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L721-L734 (via LTS Wiki)
lemma fixed_by_galois_mem_base (F : Type) [Field F] [CharZero F] (x : AlgebraicClosure F)
    (hx : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, τ x = x) : ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
  let L : IntermediateField F (AlgebraicClosure F) := adjoin F ({x} : Set _)
  have : FiniteDimensional F L := finiteDimensional_adjoin fun z _ => (isAlgebraic F).isIntegral.isIntegral z
  let M := normalClosure F L (AlgebraicClosure F); have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AlgebraicClosure F)
  have : IsAlgClosure F (AlgebraicClosure F) := ⟨isAlgClosed F, isAlgebraic F⟩
  have : Normal F (AlgebraicClosure F) := IsAlgClosure.normal F (AlgebraicClosure F); have : Normal F M := normalClosure.normal F L (AlgebraicClosure F)
  have : IsGalois F M := {}
  have hxM : x ∈ M := le_normalClosure L (subset_adjoin F _ (by simp))
  have hfix : (⟨x, hxM⟩ : M) ∈ fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := fun ⟨σ, _⟩ => Subtype.ext <| by
    change (σ ⟨x, hxM⟩ : AlgebraicClosure F) = x
    rw [← show (σ.liftNormal (AlgebraicClosure F)) x = (σ ⟨x, hxM⟩ : AlgebraicClosure F) from σ.liftNormal_commutes (AlgebraicClosure F) ⟨x, hxM⟩]; exact hx _
  rw [IsGalois.fixedField_top, mem_bot] at hfix
  obtain ⟨a, ha⟩ := hfix; exact ⟨a, congrArg (fun y : M => (y : AlgebraicClosure F)) ha⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H2.lean#L839-L846 (via LTS Wiki)
lemma exists_ringHom_comm_galMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) :
    ∃ g : AlgebraicClosure F₁ →+* AlgebraicClosure F₂,
      (∀ a : F₁, g (algebraMap F₁ (AlgebraicClosure F₁) a) = algebraMap F₂ (AlgebraicClosure F₂) (f a)) ∧
      (∀ (τ : Field.absoluteGaloisGroup F₂) (y : AlgebraicClosure F₁), g ((Field.absoluteGaloisGroup.map f τ).toAlgHom y) = τ.toAlgHom (g y)) := by
  let : Algebra F₁ F₂ := f.toAlgebra; let g : AlgebraicClosure F₁ →ₐ[F₁] AlgebraicClosure F₂ := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure F₁) (AlgebraicClosure F₂) := g.toAlgebra
  have : IsScalarTower F₁ (AlgebraicClosure F₁) (AlgebraicClosure F₂) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  exact ⟨g.toRingHom, fun a => g.commutes a, fun τ y => (τ.restrictScalarsHom F₁).restrictNormal_commutes (AlgebraicClosure F₁) y⟩

lemma fixed_ratio (d : ℤ) (s r : (AlgebraicClosure ℚ)) (_hs : s ≠ 0) (hd : s^2 = d)
    (g : (Field.absoluteGaloisGroup ℚ)) (hr : g.toAlgHom (r^2) = r^2) (he : g.toAlgHom s = s ↔ g.toAlgHom r = r) :
    g.toAlgHom (r/s) = r/s := by
  rw [map_div₀]
  by_cases h : g.toAlgHom s = s
  · rw [h, he.mp h]
  · have hs' : g.toAlgHom s = -s :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hd, map_intCast])).resolve_left h
    have hr' : g.toAlgHom r = -r :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hr])).resolve_left (mt he.mpr h)
    rw [hs',hr',neg_div_neg_eq]

lemma local_descent (F : Type) [Field F] [CharZero F] [Algebra ℚ F]
    (b d : ℤ) (s : (AlgebraicClosure ℚ)) (hs : s ≠ 0) (hd : s^2 = d)
    (r : (AlgebraicClosure ℚ)) (hr : r ≠ 0)
    (he : ∀ τ : Field.absoluteGaloisGroup F,
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ F) τ
      g.toAlgHom s = s ↔ g.toAlgHom r = r)
    (hp : r^2 = 1 ∨ r^2 = b ∨
      ∃ v : (AlgebraicClosure ℚ), v^2 = (r^2)^3 + b*r^2 ∧
        ∀ τ : Field.absoluteGaloisGroup F,
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ F) τ
          g.toAlgHom (r^2) = r^2 ∧ g.toAlgHom v = v) :
    ∃ k : F, k ≠ 0 ∧ let u := (d : F)*k^2; u = 1 ∨ u = b ∨ ∃ v : F, v^2 = u^3 + b*u := by
  let G := Field.absoluteGaloisGroup.map (algebraMap ℚ F)
  obtain ⟨ι,_,hi⟩ := exists_ringHom_comm_galMap (algebraMap ℚ F)
  let j := algebraMap F (AlgebraicClosure F)
  have fixed (x : (AlgebraicClosure ℚ)) (hx : ∀ τ, (G τ).toAlgHom x = x) : ∃ a : F, j a = ι x := by
    apply fixed_by_galois_mem_base
    intro τ
    exact (hi τ x).symm.trans (congrArg ι (hx τ))
  have hr2 (τ) : (G τ).toAlgHom (r^2) = r^2 := by
    rcases hp with h|h|⟨v,hv,h⟩
    · rw [h,map_one]
    · rw [h,map_intCast]
    · exact (h τ).1
  obtain ⟨k,hk⟩ := fixed (r/s) (fun τ => fixed_ratio d s r hs hd _ (hr2 τ) (he τ))
  have hu : j (d*k^2) = ι (r^2) := by
    rw [map_mul,map_intCast,map_pow,hk,← map_pow,← map_intCast ι d,← map_mul,← hd]
    congr 1
    field_simp
  refine ⟨k,fun h => (div_ne_zero hr hs) (ι.injective (by rw [← hk,h,map_zero,map_zero])),?_⟩
  dsimp only
  rcases hp with h|h|⟨v,hv,h⟩
  · left; apply j.injective; rw [hu,h,map_one,map_one]
  · right; left; apply j.injective; rw [hu,h,map_intCast,map_intCast]
  · obtain ⟨v',hv'⟩ := fixed v (fun τ => (h τ).2)
    right; right
    refine ⟨v',j.injective ?_⟩
    rw [map_pow,hv',← map_pow,hv,map_add,map_add,map_mul,map_mul,map_pow ι,map_pow j,hu,
      map_intCast,map_intCast]

section
variable (F : Type) [Field F] [CharZero F] [Algebra ℚ F]
  (w : ℤ) (d : ℤ) (s : (AlgebraicClosure ℚ))

lemma local_projection (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hs : s ≠ 0) (hd : s^2 = d)
    (Q : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point)
    (hl : ∀ τ : Field.absoluteGaloisGroup F,
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ F) τ
      let P := Point.map g.toAlgHom Q - Q
      (2 : ℕ) • P = 0 ∧ (g.toAlgHom s = s ↔ P = 0 ∨ P = Point.some 0 0 ht)) :
    ∃ k : F, k ≠ 0 ∧ let u := (d : F)*k^2; u = 1 ∨ u = w ∨ ∃ v : F, v^2 = u^3 + w*u := by
  let G := Field.absoluteGaloisGroup.map (algebraMap ℚ F)
  have hfix (τ) : Point.map (G τ).toAlgHom ((2 : ℕ) • Q) = (2 : ℕ) • Q := by
    rw [map_nsmul]
    exact sub_eq_zero.mp ((smul_sub (2 : ℕ) _ _).symm.trans (hl τ).1)
  cases he : (2 : ℕ) • Q with
  | zero =>
    apply local_descent F w d s hs hd 1 one_ne_zero _ (.inl (one_pow _))
    intro τ
    let g := G τ
    have hQ : (2 : ℕ) • Q = 0 := he
    have hg : (2 : ℕ) • Point.map g.toAlgHom Q = 0 := by rw [← map_nsmul,hQ,map_zero]
    have hn : -Q = Q := (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hQ)).symm
    have hh := binary_invariant (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) (Point.some 0 0 ht) (horizontal w ht).2 g Q
    have e := (binary_sum _ _ _ (horizontal w ht).1 (away_sum w hw ht _ _ hg hQ)).mpr hh
    exact iff_of_true ((hl τ).2.mpr (by rw [sub_eq_add_neg,hn]; exact e)) (map_one _)
  | some u v hp =>
    have hcoord (τ) : (G τ).toAlgHom u = u ∧ (G τ).toAlgHom v = v := by
      have h := hfix τ
      rw [he,Point.map_some,Point.some.injEq] at h
      exact h
    cases Q with
    | zero => exact (Point.some_ne_zero hp (he.symm.trans (nsmul_zero 2))).elim
    | some x y h =>
      obtain ⟨hy,hu⟩ := half_formula w hw h hp he
      let r := if u = 0 then x else (x^2-w)/(2*y)
      have hr : r ≠ 0 := by
        dsimp [r]; split
        · intro hx; exact hy (sq_eq_zero_iff.mp (by rw [(model_ns w hw x y).mp h,hx]; ring))
        · intro e; rw [e] at hu; simp_all
      refine local_descent F w d s hs hd r hr (fun τ => ?_) ?_
      · exact (hl τ).2.trans (sign_on_half w hw ht h hy hu (G τ) _ (hl τ).1
          (by rw [add_comm, sub_add_cancel])).symm
      · right
        by_cases h0 : u = 0
        · left
          simp only [r,if_pos h0]
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp (hu.trans h0))).resolve_right
            (mul_ne_zero (by norm_num) hy))
        · right
          have hr2 : r^2 = u := by simpa only [r,if_neg h0] using hu
          rw [hr2]
          exact ⟨v,(model_ns w hw u v).mp hp,hcoord⟩

end

lemma local_dual (F : Type) [Field F] [CharZero F] [Algebra ℚ F]
    (w d : ℤ) (s : (AlgebraicClosure ℚ))
    (hw : w ≠ 0) (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hs : s ≠ 0) (hd : s^2 = d)
    (Q : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Point)
    (hl : ∀ τ : Field.absoluteGaloisGroup F,
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ F) τ
      let P := Point.map g.toAlgHom Q - Q
      (P = 0 ∨ P = Point.some 0 0 ht) ∧ (g.toAlgHom s = s ↔ P = 0)) :
    ∃ k : F, k ≠ 0 ∧ let u := (d : F)*k^2; u = 1 ∨ u = ((-4*w : ℤ) : F) ∨
      ∃ v : F, v^2 = u^3 + ((-4*w : ℤ) : F)*u := by
  let G := Field.absoluteGaloisGroup.map (algebraMap ℚ F)
  by_cases hn : ∃ τ, (G τ).toAlgHom s ≠ s
  case neg =>
    refine local_descent F (-4*w) d s hs hd 1 one_ne_zero (fun τ => ?_) (.inl (one_pow _))
    exact iff_of_true (not_not.mp (fun h => hn ⟨τ,h⟩)) (map_one _)
  have he (τ) : (G τ).toAlgHom s = s ↔ Point.map (G τ).toAlgHom Q = Q :=
    (hl τ).2.trans sub_eq_zero
  have htau (τ) (hτ : (G τ).toAlgHom s ≠ s) :
      Q + Point.some 0 0 ht = Point.map (G τ).toAlgHom Q := by
    have e := (hl τ).1.resolve_left (mt (hl τ).2.mpr hτ)
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp e).symm
  obtain ⟨τ₀,hτ₀⟩ := hn
  cases Q with
  | zero => exact (hτ₀ ((he τ₀).mpr (map_zero _))).elim
  | some x y h =>
    have hy := (model_ns w hw x y).mp h
    have hx : x ≠ 0 := by
      intro hx
      have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [hy,hx]; ring)
      subst x y
      exact hτ₀ ((he τ₀).mpr (by rw [Point.map_some, Point.some.injEq]; simp))
    have fix (τ) (hτ : (G τ).toAlgHom s = s) :
        (G τ).toAlgHom x = x ∧ (G τ).toAlgHom y = y := by
      have h' := (he τ).mp hτ
      rwa [Point.map_some,Point.some.injEq] at h'
    have flip (τ) (hτ : (G τ).toAlgHom s ≠ s) :
        (G τ).toAlgHom x = w/x ∧ (G τ).toAlgHom y = -(w : (AlgebraicClosure ℚ))*y/x^2 := by
      have h' := htau τ hτ
      rw [Point.map_some] at h'
      simpa only [zero_mul,zero_pow two_ne_zero,mul_zero,zero_add,sub_zero] using
        translate_coords w hw h ht _ hx h'
    by_cases h0 : y = 0
    · have hxx : x^2 = -(w : (AlgebraicClosure ℚ)) := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (show x * (x^2+w) = 0 by rw [← show x^3+w*x = x*(x^2+w) by ring, ← hy,h0]; ring)).resolve_left hx)
      refine local_descent F (-4*w) d s hs hd (2*x) (mul_ne_zero (by norm_num) hx)
        (fun τ => ?_) (.inr (.inl (by push_cast; rw [mul_pow,hxx]; ring)))
      change (G τ).toAlgHom s = s ↔ (G τ).toAlgHom (2*x) = 2*x
      rw [map_mul,map_ofNat,mul_right_inj' (by norm_num : (2 : (AlgebraicClosure ℚ)) ≠ 0)]
      refine ⟨fun hs => (fix τ hs).1,fun hx' => (he τ).mpr ?_⟩
      rw [Point.map_some,Point.some.injEq]
      exact ⟨hx',by rw [h0,map_zero]⟩
    · let r := y/x
      have hr : r ≠ 0 := div_ne_zero h0 hx
      have hr2 : r^2 = x + w/x := by
        dsimp [r]; rw [div_pow,hy]; field_simp
      have flipr (τ) (hτ : (G τ).toAlgHom s ≠ s) : (G τ).toAlgHom r = -r := by
        have hw' : (w : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hw
        dsimp [r]; rw [map_div₀,(flip τ hτ).1,(flip τ hτ).2]; field_simp
      have fixr (τ) (hτ : (G τ).toAlgHom s = s) : (G τ).toAlgHom r = r := by
        dsimp [r]; rw [map_div₀,(fix τ hτ).1,(fix τ hτ).2]
      refine local_descent F (-4*w) d s hs hd r hr (fun τ => ?_)
        (.inr (.inr ⟨(2*x-r^2)*r,?_,fun τ => ?_⟩))
      · refine ⟨fixr τ,fun heq => ?_⟩
        by_contra hτ
        exact hr ((mul_eq_zero.mp (show (2 : (AlgebraicClosure ℚ))*r = 0 by
          linear_combination flipr τ hτ - heq)).resolve_left (by norm_num))
      · push_cast
        rw [mul_pow,hr2]; field_simp; ring
      · change (G τ).toAlgHom (r^2) = r^2 ∧ (G τ).toAlgHom ((2*x-r^2)*r) = (2*x-r^2)*r
        rw [map_mul,map_sub,map_mul,map_ofNat,map_pow]
        by_cases hτ : (G τ).toAlgHom s = s
        · rw [fixr τ hτ,(fix τ hτ).1]; exact ⟨rfl,rfl⟩
        · rw [flipr τ hτ,neg_sq,(flip τ hτ).1,hr2]
          exact ⟨rfl,by ring⟩

lemma real_support (b d : ℤ) (hb : 0 < b)
    (hl : let F := Rat.infinitePlace.Completion
          ∃ k : F, k ≠ 0 ∧ let u := (d : F)*k^2; u = 1 ∨ u = b ∨ ∃ y : F, y^2 = u^3 + b*u)
    (hd : d ≠ 0) : 0 < d := by
  let j := InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  obtain ⟨k,hk,h⟩ := hl
  have hK : j k ≠ 0 := (map_ne_zero_iff j j.injective).mpr hk
  by_contra hn
  have hD : (d : ℝ) < 0 := by exact_mod_cast (show d < 0 by omega)
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  let x := j ((d : Rat.infinitePlace.Completion)*k^2)
  have hx : x < 0 := by
    dsimp [x]
    rw [map_mul,map_intCast,map_pow]
    exact mul_neg_of_neg_of_pos hD (sq_pos_of_ne_zero hK)
  dsimp only at h
  rcases h with h | h | ⟨y,h⟩
  · have h' : x = 1 := by unfold x; rw [h,map_one]
    linarith
  · have h' : x = b := by unfold x; rw [h,map_intCast]
    linarith
  · have hy : (j y)^2 = x^3 + b*x := by
      rw [← map_pow,h,map_add,map_pow j _ 3,map_mul j (b : Rat.infinitePlace.Completion),map_intCast]
    have hneg : x*(x^2+b) < 0 := mul_neg_of_neg_of_pos hx (by positivity)
    nlinarith [sq_nonneg (j y)]

lemma quartic_point (b d : ℤ) (hd : d ≠ 0) (k v : ℚ)
    (h : v^2 = d*k^4 + (b : ℚ)/d) :
    let u := (d : ℚ)*k^2
    ∃ y : ℚ, y^2 = u^3 + b*u := by
  intro u
  refine ⟨d*k*v, ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [mul_pow, h]
  dsimp [u]
  field_simp

lemma mod32_integral (a b : ℤ) (x y : ℚ_[2]) (hx : ‖x‖ ≤ 1) (he : y^2 = a*x^4 + b) :
    ∃ t z : ZMod 32, z^2 = a*t^4+b := by
  have hy : ‖y‖ ≤ 1 := by
    have H : ‖y^2‖ ≤ 1 := by
      rw [he]
      apply (Padic.nonarchimedean _ _).trans
      refine max_le ?_ (Padic.norm_int_le_one b)
      rw [norm_mul,norm_pow]
      exact mul_le_one₀ (Padic.norm_int_le_one a) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
    rw [norm_pow] at H
    nlinarith
  let X : ℤ_[2] := ⟨x,hx⟩
  let Y : ℤ_[2] := ⟨y,hy⟩
  have h : Y^2 = a*X^4 + b := Subtype.ext he
  let j : ℤ_[2] →+* ZMod 32 := PadicInt.toZModPow 5
  exact ⟨j X,j Y,by rw [← map_pow,h,map_add,map_mul,map_intCast,map_pow,map_intCast]⟩

lemma quartic_mod32 (a b : ℤ) (ha : a ≠ 0)
    (hl : let F := ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2,Nat.prime_two⟩).adicCompletion ℚ
          ∃ k : F, k ≠ 0 ∧ let u := (a : F)*k^2; u = 1 ∨ u = ((a*b : ℤ) : F) ∨
            ∃ v : F, v^2 = u^3 + ((a*b : ℤ) : F)*u) :
    (∃ t z : ZMod 32, z^2 = a*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+a) := by
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2,Nat.prime_two⟩
  let j : v.adicCompletion ℚ ≃A[ℚ] ℚ_[2] := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨2,Nat.prime_two⟩).symm
  obtain ⟨k,hk,h⟩ := hl
  have hK : j k ≠ 0 := (map_ne_zero_iff j j.injective).mpr hk
  have hA : (a : ℚ_[2]) ≠ 0 := by exact_mod_cast ha
  dsimp only at h
  rcases h with h | h | ⟨y,h⟩
  · have H := congrArg j h
    rw [map_mul,map_intCast,map_pow,map_one] at H
    right
    apply mod32_integral b a 0 (j k)⁻¹ (by simp)
    rw [inv_pow, zero_pow (by decide : 4 ≠ 0),mul_zero,zero_add]
    exact (inv_eq_of_mul_eq_one_left H)
  · have H := congrArg j h
    rw [map_mul,map_intCast,map_pow,map_intCast,Int.cast_mul] at H
    left
    apply mod32_integral a b 0 (j k) (by simp)
    simpa using mul_left_cancel₀ hA H
  · have H : (j y)^2 = ((a : ℚ_[2])*(j k)^2)^3 + (a*b : ℚ_[2])*(a*(j k)^2) := by
      rw [← map_pow,h]; simp
    let r := j y / (a * j k)
    have hr : r^2 = a*(j k)^4+b := by
      dsimp [r]
      rw [div_pow,H]; field_simp
    rcases le_or_gt ‖j k‖ 1 with hle | hlt
    · exact .inl (mod32_integral a b (j k) r hle hr)
    · right
      apply mod32_integral b a (j k)⁻¹ (r/(j k)^2) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hlt.le)
      rw [div_pow, hr]; field_simp; ring

/- For primes in this residue class, a primitive quartic solution would
have one of these five shapes after dehomogenizing at a 2-adic unit. -/
set_option maxHeartbeats 4000000 in
lemma residue_obstruction : ∀ p : ZMod 32, p.val % 8 = 3 → ∀ x y : ZMod 32,
    y^2 ≠ 2*x^4 + 2*p^2 ∧ y^2 ≠ 2*p^2*x^4 + 2 ∧
    y^2 ≠ p*x^4 + 4*p ∧ y^2 ≠ 4*p*x^4 + p ∧ y^2 ≠ (2*p)*x^4 + 2*p := by
  decide +kernel

lemma four_choices {p n : ℕ} (hp : p.Prime) (hd : n ∣ 2*p) :
    n = 1 ∨ n = 2 ∨ n = p ∨ n = 2*p := by
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have hm : m ∣ p := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
    rcases (Nat.dvd_prime hp).mp hm with rfl|rfl <;> simp
  · have hm := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd
    rcases (Nat.dvd_prime hp).mp hm with h|h <;> simp [h]

lemma negative_prime_square (p : ℕ) (hp : p.Prime) (d : ℤ)
    (hs : Squarefree d.natAbs) (hd : d.natAbs ∣ (-(p : ℤ)^2).natAbs)
    (hn : d ≠ 1) (he : ¬ ∃ k : ℚ, d*k^2 = ((-(p : ℤ)^2 : ℤ) : ℚ)) :
    ∃ k v : ℚ, k ≠ 0 ∧ v^2 = d*k^4 + ((-(p : ℤ)^2 : ℤ) : ℚ)/d := by
  rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] at hd
  have hn' : d ≠ -1 := fun e => he ⟨p,by rw [e]; push_cast; ring⟩
  have h : d.natAbs = p := ((Nat.dvd_prime hp).mp
    ((hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd)).resolve_left (by omega)
  have heq : -(p : ℤ)^2 = -d^2 := by rw [← h, Int.natCast_natAbs, sq_abs]
  have h0 : (d : ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp hs.ne_zero
  refine ⟨1,0,one_ne_zero,?_⟩
  rw [heq]
  push_cast
  field_simp
  ring

lemma positive_four_prime_square (p : ℕ) (hp : p.Prime) (hc : p % 8 = 3)
    (d : ℤ) (hs : Squarefree d.natAbs) (hd : d.natAbs ∣ (-4 * (-(p : ℤ)^2)).natAbs)
    (hsg : 0 < -4 * (-(p : ℤ)^2) → 0 < d) (hn : d ≠ 1)
    (hm : ∀ b : ℤ, -4 * (-(p : ℤ)^2) = d*b →
      (∃ t z : ZMod 32, z^2 = d*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+d)) : False := by
  have hp0 := hp.pos
  have hd0 := hsg (by rw [neg_mul_neg]; positivity)
  have h4 : -4 * (-(p : ℤ)^2) = ((2*p : ℕ) : ℤ)^2 := by push_cast; ring
  rw [h4,Int.natAbs_pow,Int.natAbs_natCast] at hd
  have hres := residue_obstruction (p : ZMod 32) (by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd p (by decide : 8 ∣ 32)]; exact hc)
  rcases four_choices hp ((hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd) with e|e|e|e
  · omega
  · have ed : d = 2 := by omega
    subst d
    have H := hm (2*(p : ℤ)^2) (by ring)
    push_cast at H
    rcases H with ⟨x,y,h⟩ | ⟨x,y,h⟩
    · exact (hres x y).1 h
    · exact (hres x y).2.1 h
  · have ed : d = (p : ℤ) := by omega
    subst d
    have H := hm (4*p) (by ring)
    push_cast at H
    rcases H with ⟨x,y,h⟩ | ⟨x,y,h⟩
    · exact (hres x y).2.2.1 h
    · exact (hres x y).2.2.2.1 h
  · have ed : d = 2*(p : ℤ) := by omega
    subst d
    have H := hm (2*p) (by ring)
    push_cast at H
    rcases H with ⟨x,y,h⟩ | ⟨x,y,h⟩ <;> exact (hres x y).2.2.2.2 h

/-- A square class surviving at every finite level in the quotient by (0,0)
is represented on the original curve. -/
def H1 : Prop :=
  ∀ w : ℤ, w ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) →
    ¬ (4 : ℤ) ∣ w →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) →
    let E : Affine ℚ := (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)
    let A := E.galoisRepresentation
    ∀ ht : (E⁄(AlgebraicClosure ℚ)).Nonsingular 0 0,
    let T : A := Point.some 0 0 ht
    let B : ℤ := w
    ∀ (d : ℤ) (s : (AlgebraicClosure ℚ)), Squarefree d.natAbs → d.natAbs ∣ B.natAbs →
      (0 < B → 0 < d) → d ≠ 1 → s ≠ 0 → s^2 = d →
      (¬ ∃ k : ℚ, d*k^2 = B) →
      (∀ b : ℤ, B = d*b →
        (∃ t z : ZMod 32, z^2 = d*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+d)) →
      (∀ n : ℕ, ∃ c : (Field.absoluteGaloisGroup ℚ) → A, Continuous c ∧
        (∀ g h, c (g*h) = c g + A.ρ g (c h)) ∧
        (∀ g, (2^(n+1) : ℕ) • c g = 0) ∧
        (∀ v : InfinitePlace ℚ, ∃ P : A, ∀ t : Field.absoluteGaloisGroup v.Completion,
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion) t
          c g = A.ρ g P - P) ∧
        (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : A, ∀ t : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) t
          c g = A.ρ g P - P) ∧
        ∀ g : (Field.absoluteGaloisGroup ℚ), let P := (2^n : ℕ) • c g; (g.toAlgHom s = s ↔ P = 0 ∨ P = T)) →
      ∃ k v : ℚ, k ≠ 0 ∧ v^2 = d*k^4 + (B : ℚ)/d

/-- A square class surviving at every finite level in the subgroup generated
by (0,0) is represented on the partner curve. -/
def H2 : Prop :=
  ∀ w : ℤ, w ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) →
    (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) →
    ¬ (4 : ℤ) ∣ w →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) →
    let E : Affine ℚ := (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)
    let A := E.galoisRepresentation
    ∀ ht : (E⁄(AlgebraicClosure ℚ)).Nonsingular 0 0,
    let T : A := Point.some 0 0 ht
    let B : ℤ := -4*w
    ∀ (d : ℤ) (s : (AlgebraicClosure ℚ)), Squarefree d.natAbs → d.natAbs ∣ B.natAbs →
      (0 < B → 0 < d) → d ≠ 1 → s ≠ 0 → s^2 = d →
      (¬ ∃ k : ℚ, d*k^2 = B) →
      (∀ b : ℤ, B = d*b →
        (∃ t z : ZMod 32, z^2 = d*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+d)) →
      (∀ n : ℕ, ∃ c : (Field.absoluteGaloisGroup ℚ) → A, Continuous c ∧
        (∀ g h, c (g*h) = c g + A.ρ g (c h)) ∧
        (∀ g, (2^(n+1) : ℕ) • c g = 0) ∧
        (∀ v : InfinitePlace ℚ, ∃ P : A, ∀ t : Field.absoluteGaloisGroup v.Completion,
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion) t
          c g = A.ρ g P - P) ∧
        (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : A, ∀ t : Field.absoluteGaloisGroup (v.adicCompletion ℚ),
          let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) t
          c g = A.ρ g P - P) ∧
        ∀ g : (Field.absoluteGaloisGroup ℚ), let P := (2^n : ℕ) • c g; (P = 0 ∨ P = T) ∧ (g.toAlgHom s = s ↔ P = 0)) →
      ∃ k v : ℚ, k ≠ 0 ∧ v^2 = d*k^4 + (B : ℚ)/d

lemma project_to_kernel (w : ℤ) (hw : w ≠ 0)
  (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (h₁ : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) → H1 ∧
      (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) ∧
      (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) ∧ ¬ (4 : ℤ) ∣ w)
    (x : (WeierstrassCurve.Affine.tateShafarevich (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)))
    (hx : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) →
      ∀ n : ℕ, ∃ y : (WeierstrassCurve.Affine.tateShafarevich (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)), (2^n : ℕ) • y = x)
    (z : cocycles (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) 1)
    (hz : (π (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) 1).hom z = x.1)
    (h2 : (2 : ℕ) • z = 0) :
    let A := (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ))
    let T : A := Point.some 0 0 ht
    ∃ b : cocycles A 1, (π A 1).hom b = x.1 ∧
      ∀ g, let P := (((homogeneousCochains A).iCycles 1).hom b).1 1 g
           P = 0 ∨ P = T := by
  intro A T
  let E : Affine ℚ := (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)
  let K := homogeneousCochains A
  let c : (Field.absoluteGaloisGroup ℚ) → A := ((K.iCycles 1).hom z).1 1
  let D := fun g => c g = 0 ∨ c g = T
  have hT : (2 : ℕ) • T = 0 := (horizontal w ht).1
  have hi : ∀ g, A.ρ g T = T := (horizontal w ht).2
  have hc (g) : (2 : ℕ) • c g = 0 := by
    have H := congrArg (fun z => ((K.iCycles 1).hom z).1 1 g) h2
    rw [map_nsmul, map_zero] at H
    exact H
  have hadd (P Q : A) (hp : (2 : ℕ) • P = 0) (hq : (2 : ℕ) • Q = 0) :
      (P+Q = 0 ∨ P+Q = T) ↔ ((P = 0 ∨ P = T) ↔ (Q = 0 ∨ Q = T)) :=
    binary_sum T P Q hT (away_sum w hw ht P Q hp hq)
  have hopen : IsOpen {g | D g} := by
    let : DiscreteTopology A := ⟨A.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
    exact (isOpen_discrete {P : A | P = 0 ∨ P = T}).preimage (((K.iCycles 1).hom z).1 1).continuous
  have hmul (g t) : D (g*t) ↔ (D g ↔ D t) := by
    have eq : c (g*t) = c g + A.ρ g (c t) := cocycle1_apply_mul A z g t
    have hk : (2 : ℕ) • A.ρ g (c t) = 0 := by rw [← map_nsmul, hc, map_zero]
    dsimp only [D]
    rw [eq, hadd _ _ (hc g) hk, binary_invariant A T hi g]
  obtain ⟨d,s,hsq,hs,hd,hsD⟩ := squarefree_radical D hopen hmul
  by_cases hn : ∃ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s ≠ s
  · let B : ℤ := w
    have hB : B ≠ 0 := by simp [B,hw]
    have hd0 : d ≠ 0 := Int.natAbs_ne_zero.mp hsq.ne_zero
    have dn : d ≠ 1 := by
      intro e
      obtain ⟨g,hg⟩ := hn
      have h : s^2 = (1 : (AlgebraicClosure ℚ))^2 := by rw [hd,e]; simp
      exact hg ((same_radical h g).mpr (map_one _))
    have hloc {V : Type} (L : V → Type) [∀ v, Field (L v)]
        [∀ v, Algebra ℚ (L v)]
        (hmem : (π A 1).hom z ∈ ContinuousCohomology.tateShafarevich L A 1)
        (v : V) :
        ∃ k : L v, k ≠ 0 ∧ let u := (d : L v)*k^2; u = 1 ∨ u = B ∨ ∃ y : L v, y^2 = u^3 + B*u := by
      let : CharZero (L v) := charZero_of_injective_algebraMap (algebraMap ℚ (L v)).injective
      obtain ⟨Q,hQ⟩ := local_split E L z hmem v
      refine local_projection (L v) w d s hw ht hs hd Q (fun τ => ?_)
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (L v)) τ
      have h : (2 : ℕ) • c g = 0 ∧ (g.toAlgHom s = s ↔ c g = 0 ∨ c g = T) := ⟨hc g, hsD g⟩
      have e : c g = A.ρ g Q - Q := hQ τ
      rw [e] at h
      exact h
    have hdiv : d.natAbs ∣ B.natAbs := squarefree_support B d hB hsq
      (hloc (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (by rw [hz]; exact x.2.2))
    have hsgn (hpos : 0 < B) : 0 < d := real_support B d hpos
      (hloc (fun v : InfinitePlace ℚ => v.Completion) (by rw [hz]; exact x.2.1) Rat.infinitePlace) hd0
    have hm : (∀ b : ℤ, B = d*b →
        (∃ t z : ZMod 32, z^2 = d*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+d)) := by
      intro b hb
      apply quartic_mod32 d b hd0
      rw [← hb]
      exact hloc (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
        (by rw [hz]; exact x.2.2) _
    have hsol : ∃ k : ℚ, k ≠ 0 ∧ let u := (d : ℚ)*k^2; u = B ∨ ∃ v : ℚ, v^2 = u^3 + B*u := by
      by_cases hspecial : ∃ k : ℚ, d*k^2 = B
      · obtain ⟨k,hk⟩ := hspecial
        exact ⟨k,fun h => hB (by subst k; simpa using hk.symm),.inl hk⟩
      obtain ⟨k,v,hk,hv⟩ : ∃ k v : ℚ, k ≠ 0 ∧ v^2 = d*k^4 + (B : ℚ)/d := by
        by_cases hn' : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2)
        case neg =>
          obtain ⟨p,hp,hc,hw'⟩ := not_not.mp hn'
          have htst := negative_prime_square p hp d hsq (by simpa only [B,hw'] using hdiv)
            dn (by simpa only [B,hw'] using hspecial)
          simpa only [B,hw'] using htst
        obtain ⟨H,hf,he,h4⟩ := h₁ hn'
        apply H w hw hf he h4 hn' ht d s hsq hdiv hsgn dn hs hd hspecial hm
        intro n
        obtain ⟨b,hb,hcoc,hpow,hi,hf,hbot⟩ := finite_levels E (divide_geom w hw) x (hx hn') z hz h2 n
        refine ⟨b,hb,hcoc,hpow,hi,hf,fun g => ?_⟩
        dsimp only
        rw [hbot]
        exact hsD g
      exact ⟨k,hk,.inr (quartic_point B d hd0 k v hv)⟩
    obtain ⟨k,hk,hp⟩ := hsol
    have hdq : s^2 = ((d : ℚ) : (AlgebraicClosure ℚ)) := by simpa using hd
    obtain ⟨hs',hu,hg⟩ := rescale_radical d k s hs hdq hk
    obtain ⟨Q,hQ,hQ'⟩ := global_projection w hw ht ((d : ℚ)*k^2) (s*k) hs' hu hp
    obtain ⟨b,hb,hbc⟩ := change_representative E z Q
    refine ⟨b,hb.trans hz,fun g => ?_⟩
    let R : A := A.ρ g Q - Q
    have hR : (2 : ℕ) • R = 0 := hQ g
    have hneg : -R = R := (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hR)).symm
    dsimp only
    rw [hbc]
    change c g - R = 0 ∨ c g - R = T
    rw [sub_eq_add_neg, hneg]
    exact (hadd _ _ (hc g) hR).mpr (((hg g).trans (hsD g)).symm.trans (hQ' g))
  · exact ⟨z,hz,fun g => (hsD g).mp (not_not.mp fun h => hn ⟨g,h⟩)⟩

lemma kernel_is_principal (w : ℤ) (hw : w ≠ 0)
  (ht : ((⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0)
    (h₂ : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) → H2 ∧
      (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) ∧
      (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) ∧ ¬ (4 : ℤ) ∣ w)
    (x : (WeierstrassCurve.Affine.tateShafarevich (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)))
    (hx : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) →
      ∀ n : ℕ, ∃ y : (WeierstrassCurve.Affine.tateShafarevich (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)), (2^n : ℕ) • y = x)
    (z : cocycles (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) 1)
    (hz : (π (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) 1).hom z = x.1)
    (hk : ∀ g, let P := (((homogeneousCochains (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ))).iCycles 1).hom z).1 1 g
               P = 0 ∨ P = Point.some 0 0 ht) :
    (π (WeierstrassCurve.Affine.galoisRepresentation (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)) 1).hom z = 0 := by
  let E : Affine ℚ := (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)
  let A := E.galoisRepresentation
  let T : A := Point.some 0 0 ht
  let K := homogeneousCochains A
  let c : (Field.absoluteGaloisGroup ℚ) → A := ((K.iCycles 1).hom z).1 1
  have hT : (2 : ℕ) • T = 0 := (horizontal w ht).1
  have hi : ∀ g, A.ρ g T = T := (horizontal w ht).2
  have hc (g) : c g = 0 ∨ c g = T := hk g
  have h2 : (2 : ℕ) • z = 0 := by
    apply two_of_values A z
    intro g
    change (2 : ℕ) • c g = 0
    rcases hc g with e|e
    · rw [e, nsmul_zero]
    · rw [e,hT]
  let D := fun g => c g = 0
  have hopen : IsOpen {g | D g} := by
    let : DiscreteTopology A := ⟨A.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
    exact (isOpen_discrete {P : A | P = 0}).preimage (((K.iCycles 1).hom z).1 1).continuous
  have hmul (g t) : D (g*t) ↔ (D g ↔ D t) := by
    have eq : c (g*t) = c g + A.ρ g (c t) := cocycle1_apply_mul A z g t
    have heq : A.ρ g (c t) = c t := by
      rcases hc t with h|h
      · rw [h,map_zero]
      · rw [h,hi]
    dsimp only [D]
    rw [eq,heq]
    exact binary_kernel T _ _ hT (hc g) (hc t)
  obtain ⟨d,s,hsq,hs,hd,hsD⟩ := squarefree_radical D hopen hmul
  by_cases hn : ∃ g : (Field.absoluteGaloisGroup ℚ), g.toAlgHom s ≠ s
  · let B : ℤ := -4*w
    have hB : B ≠ 0 := by simp [B,hw]
    have hd0 : d ≠ 0 := Int.natAbs_ne_zero.mp hsq.ne_zero
    have dn : d ≠ 1 := by
      intro e
      obtain ⟨g,hg⟩ := hn
      have h : s^2 = (1 : (AlgebraicClosure ℚ))^2 := by rw [hd,e]; simp
      exact hg ((same_radical h g).mpr (map_one _))
    have hloc {V : Type} (L : V → Type) [∀ v, Field (L v)]
        [∀ v, Algebra ℚ (L v)]
        (hmem : (π A 1).hom z ∈ ContinuousCohomology.tateShafarevich L A 1)
        (v : V) :
        ∃ k : L v, k ≠ 0 ∧ let u := (d : L v)*k^2; u = 1 ∨ u = B ∨ ∃ y : L v, y^2 = u^3 + B*u := by
      let : CharZero (L v) := charZero_of_injective_algebraMap (algebraMap ℚ (L v)).injective
      obtain ⟨Q,hQ⟩ := local_split E L z hmem v
      refine local_dual (L v) w d s hw ht hs hd Q (fun τ => ?_)
      let g := Field.absoluteGaloisGroup.map (algebraMap ℚ (L v)) τ
      have h : (c g = 0 ∨ c g = T) ∧ (g.toAlgHom s = s ↔ c g = 0) := ⟨hc g, hsD g⟩
      have e : c g = A.ρ g Q - Q := hQ τ
      rw [e] at h
      exact h
    have hdiv : d.natAbs ∣ B.natAbs := squarefree_support B d hB hsq
      (hloc (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (by rw [hz]; exact x.2.2))
    have hsgn (hpos : 0 < B) : 0 < d := real_support B d hpos
      (hloc (fun v : InfinitePlace ℚ => v.Completion) (by rw [hz]; exact x.2.1) Rat.infinitePlace) hd0
    have hm : (∀ b : ℤ, B = d*b →
        (∃ t z : ZMod 32, z^2 = d*t^4+b) ∨ (∃ t z : ZMod 32, z^2 = b*t^4+d)) := by
      intro b hb
      apply quartic_mod32 d b hd0
      rw [← hb]
      exact hloc (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
        (by rw [hz]; exact x.2.2) _
    have hsol : ∃ k : ℚ, k ≠ 0 ∧ let u := (d : ℚ)*k^2; u = B ∨ ∃ v : ℚ, v^2 = u^3 + B*u := by
      by_cases hspecial : ∃ k : ℚ, d*k^2 = B
      · obtain ⟨k,hk⟩ := hspecial
        exact ⟨k,fun h => hB (by subst k; simpa using hk.symm),.inl hk⟩
      obtain ⟨k,v,hk,hv⟩ : ∃ k v : ℚ, k ≠ 0 ∧ v^2 = d*k^4 + (B : ℚ)/d := by
        by_cases hn' : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2)
        case neg =>
          obtain ⟨p,hp,hc,hw'⟩ := not_not.mp hn'
          exact (positive_four_prime_square p hp hc d hsq (by simpa only [B,hw'] using hdiv)
            (by simpa only [B,hw'] using hsgn) dn (by simpa only [B,hw'] using hm)).elim
        obtain ⟨H,hf,he,h4⟩ := h₂ hn'
        apply H w hw hf he h4 hn' ht d s hsq hdiv hsgn dn hs hd hspecial hm
        intro n
        obtain ⟨b,hb,hcoc,hpow,hi,hf,hbot⟩ := finite_levels E (divide_geom w hw) x (hx hn') z hz h2 n
        refine ⟨b,hb,hcoc,hpow,hi,hf,fun g => ?_⟩
        dsimp only
        rw [hbot]
        exact ⟨hc g, hsD g⟩
      exact ⟨k,hk,.inr (quartic_point B d hd0 k v hv)⟩
    obtain ⟨k,hk,hp⟩ := hsol
    have hdq : s^2 = ((d : ℚ) : (AlgebraicClosure ℚ)) := by simpa using hd
    dsimp only [B] at hp
    push_cast at hp
    have hp' : (d : ℚ)*k^2 = -4 * (w : ℚ) ∨ ∃ v : ℚ,
        v^2 = ((d : ℚ)*k^2)^3 - 4*w*((d : ℚ)*k^2) := by
      simpa only [sub_eq_add_neg, neg_mul] using hp
    obtain ⟨hs',hu,hg⟩ := rescale_radical d k s hs hdq hk
    obtain ⟨Q,hQ⟩ := dual_principal w hw ht ((d : ℚ)*k^2) (s*k) hs' hu hp' c hc
      (fun g => (hg g).trans (hsD g))
    exact exact_at_one E z Q hQ
  · apply exact_at_one E z 0
    intro g
    rw [map_zero, sub_zero]
    exact (hsD g).mp (not_not.mp fun h => hn ⟨g,h⟩)

lemma bottom_zero (w : ℤ) (hw : w ≠ 0)
    (other : (¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) → H1 ∧ H2 ∧
      (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) ∧
      (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) ∧ ¬ (4 : ℤ) ∣ w) :
    let E : Affine ℚ := (⟨0, 0, 0, (w : ℚ), 0⟩ : Affine ℚ)
    ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
      ((¬ ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ w = -(p : ℤ)^2) →
        ∀ n : ℕ, ∃ y : E.tateShafarevich, (2^n : ℕ) • y = x) → x = 0 := by
  intro E x h2 hx
  have h₁ := fun h => And.intro (other h).1 (other h).2.2
  have h₂ := fun h => (other h).2
  have hd : Function.Surjective (fun P : E.galoisRepresentation => (2 : ℕ) • P) := divide_geom w hw
  obtain ⟨z,hz,hz2⟩ := lift_at_depth E hd 1 0 x.1 (by
    rw [pow_one, map_zero]
    exact congrArg Subtype.val h2)
  rw [pow_one] at hz2
  have ht := (model_ns w hw 0 0).mpr (by ring)
  obtain ⟨b,hb,hk⟩ := project_to_kernel w hw ht h₁ x hx z hz hz2
  exact Subtype.ext (hb.symm.trans (kernel_is_principal w hw ht h₂ x hx b hb hk))

/-- On the congruent-number curves for primes congruent to three modulo
eight the complete two-primary subgroup vanishes. No compatibility or
divisibility assumption on its elements is necessary. -/
theorem prime_square_two_primary (p : ℕ) (hp : p.Prime) (hc : p % 8 = 3) :
    let E : Affine ℚ := ⟨0,0,0,((-(p : ℤ)^2 : ℤ) : ℚ),0⟩
    ∀ n : ℕ, ∀ x : E.tateShafarevich, (2^n : ℕ) • x = 0 → x = 0 := by
  intro E n
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ, mul_smul] at hx
    exact bottom_zero (-(p : ℤ)^2) (by simp [hp.ne_zero])
      (fun h => (h ⟨p,hp,hc,rfl⟩).elim) x (ih _ hx)
      (fun h => (h ⟨p,hp,hc,rfl⟩).elim)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro h₁ h₂ w hw hf he h4 E
  rintro ⟨x,h0,h2,hx⟩
  apply h0
  apply bottom_zero w hw (fun _ => ⟨h₁,h₂,hf,he,h4⟩) (x 0) h2
  intro _ n
  refine ⟨x n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hx, ih]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2_H1_R1
