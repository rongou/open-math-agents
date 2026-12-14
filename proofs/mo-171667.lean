import OMAStatements.S_mo_171667
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Proof of MathOverflow 171667: C*-algebras and bounded relations (Loring Lemma 1.1.1)

We prove that `C₀((0, 1], ℂ)` with its coordinate generator `h₀(t) = t` is the universal
C*-algebra for the relation `0 ≤ h ≤ 1` (positive contractions in complex non-unital
C*-algebras). The proof establishes an isometric `*`-isomorphism between `C₀((0, 1], ℂ)` and
`C(s01, ℂ)₀` where `s01 = ((↑) : ℝ → ℂ) '' [0, 1]`, constructs the universal `*`-homomorphism
via the non-unital continuous functional calculus `cfcₙHomSuperset`, and establishes strict
uniqueness using automatic continuity of C*-algebra `*`-homomorphisms together with
`ContinuousMapZero.UniqueHom`.
-/

namespace OMA.S_mo_171667.Proof

open scoped ZeroAtInfty ComplexOrder ContinuousMapZero NonUnitalContinuousFunctionalCalculus
open scoped CStarAlgebra

/-- The closed interval `[0, 1]` embedded in `ℂ`. -/
private abbrev s01 : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1

private instance : Fact ((0 : ℂ) ∈ s01) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩

private lemma isCompact_s01 : IsCompact s01 :=
  isCompact_Icc.image Complex.continuous_ofReal

private instance : CompactSpace s01 :=
  isCompact_iff_compactSpace.mp isCompact_s01

private lemma mem_s01_iff {z : ℂ} : z ∈ s01 ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    exact ⟨by simp, by simpa using hr0, by simpa using hr1⟩
  · rintro ⟨him, h0, h1⟩
    refine ⟨z.re, ⟨h0, h1⟩, ?_⟩
    exact Complex.ext rfl (by simp [him])

private lemma s01_eq_ofReal (z : s01) : (z : ℂ) = ((z : ℂ).re : ℂ) := by
  have hz := mem_s01_iff.mp z.2
  exact Complex.ext (Complex.ofReal_re _).symm (by simp [hz.1])

private lemma s01_norm_eq_re (z : s01) : ‖(z : ℂ)‖ = (z : ℂ).re := by
  have hz := mem_s01_iff.mp z.2
  calc ‖(z : ℂ)‖ = ‖((z : ℂ).re : ℂ)‖ := by rw [← s01_eq_ofReal z]
    _ = |(z : ℂ).re| := Complex.norm_real _
    _ = (z : ℂ).re := abs_of_nonneg hz.2.1

/-- Restriction of a function in `C(s01, ℂ)₀` to `(0, 1]` vanishes at infinity. -/
private lemma tendsto_zero_of_continuousMapZero (g : C(s01, ℂ)₀) :
    Filter.Tendsto
      (fun t : Set.Ioc (0 : ℝ) 1 =>
        g ⟨(t.1 : ℂ), ⟨t.1, ⟨t.2.1.le, t.2.2⟩, rfl⟩⟩)
      (Filter.cocompact (Set.Ioc (0 : ℝ) 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt g 0 := g.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ_ball⟩ := hcont ε hε
  have hK : IsCompact {t : Set.Ioc (0 : ℝ) 1 | δ ≤ t.1} := by
    have hsub : Set.Icc δ 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx => ⟨lt_of_lt_of_le hδ hx.1, hx.2⟩
    have heq : {t : Set.Ioc (0 : ℝ) 1 | δ ≤ t.1} = Subtype.val ⁻¹' Set.Icc δ 1 := by
      ext ⟨x, hx⟩
      simp [hx.2]
    rw [heq]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      (by rwa [Subtype.range_coe])
  have hmem : {t : Set.Ioc (0 : ℝ) 1 | δ ≤ t.1}ᶜ ∈ Filter.cocompact (Set.Ioc (0 : ℝ) 1) :=
    Filter.mem_cocompact.mpr ⟨{t : Set.Ioc (0 : ℝ) 1 | δ ≤ t.1}, hK, Set.Subset.rfl⟩
  filter_upwards [hmem] with t ht
  have ht_lt : t.1 < δ := not_le.mp ht
  have hdist : dist (⟨(t.1 : ℂ), ⟨t.1, ⟨t.2.1.le, t.2.2⟩, rfl⟩⟩ : s01) 0 < δ := by
    change dist (t.1 : ℂ) (0 : ℂ) < δ
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg t.2.1.le]
    exact ht_lt
  have := hδ_ball hdist
  simpa only [map_zero] using this

/-- The natural `*`-homomorphism `C(s01, ℂ)₀ →⋆ₙₐ[ℂ] C₀((0, 1], ℂ)` by restriction. -/
private noncomputable def fromZeroMap : C(s01, ℂ)₀ →⋆ₙₐ[ℂ] C₀(Set.Ioc (0 : ℝ) 1, ℂ) where
  toFun g :=
    { toFun := fun t => g ⟨(t.1 : ℂ), ⟨t.1, ⟨t.2.1.le, t.2.2⟩, rfl⟩⟩
      continuous_toFun := g.continuous.comp <|
        (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
      zero_at_infty' := tendsto_zero_of_continuousMapZero g }
  map_add' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

private lemma norm_fromZeroMap_le (g : C(s01, ℂ)₀) : ‖fromZeroMap g‖ ≤ ‖g‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg g)]
  intro t
  change ‖g ⟨(t.1 : ℂ), _⟩‖ ≤ ‖(g : C(s01, ℂ))‖
  exact ContinuousMap.norm_coe_le_norm (g : C(s01, ℂ)) _

private lemma continuous_fromZeroMap : Continuous fromZeroMap :=
  AddMonoidHomClass.continuous_of_bound fromZeroMap 1 fun g => by
    simpa only [one_mul] using norm_fromZeroMap_le g

/-- Extension of `f : C₀((0, 1], ℂ)` by `0` at `0 ∈ s01`. -/
private noncomputable def extendByZero (f : C₀(Set.Ioc (0 : ℝ) 1, ℂ)) (z : s01) : ℂ :=
  if h : 0 < (z : ℂ).re then
    f ⟨(z : ℂ).re, h, (mem_s01_iff.mp z.2).2.2⟩
  else
    0

private lemma continuous_extendByZero (f : C₀(Set.Ioc (0 : ℝ) 1, ℂ)) :
    Continuous (extendByZero f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : 0 < (z : ℂ).re
  · have hopen : IsOpen {w : s01 | 0 < (w : ℂ).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    have hcont_sub :
        Continuous (Set.domRestrict {w : s01 | 0 < (w : ℂ).re} (extendByZero f)) := by
      have heq : Set.domRestrict {w : s01 | 0 < (w : ℂ).re} (extendByZero f) =
          fun u : {w : s01 | 0 < (w : ℂ).re} =>
            f ⟨(u.1 : ℂ).re, u.2, (mem_s01_iff.mp u.1.2).2.2⟩ := by
        funext u
        exact dif_pos u.2
      rw [heq]
      exact f.continuous.comp <|
        ((Complex.continuous_re.comp continuous_subtype_val).comp
          continuous_subtype_val).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt (hopen.mem_nhds hz)
  · have hz0 : (z : ℂ).re = 0 := le_antisymm (not_lt.mp hz) (mem_s01_iff.mp z.2).2.1
    have hfz : extendByZero f z = 0 := by simp [extendByZero, hz]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hinf := Metric.tendsto_nhds.mp f.zero_at_infty' ε hε
    rw [Filter.eventually_iff, Filter.mem_cocompact] at hinf
    obtain ⟨K, hK, hKsub⟩ := hinf
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, δ ≤ t.1 := by
      by_cases hKne : K.Nonempty
      · have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
        obtain ⟨δ, hδ_mem, hδ_min⟩ := hK'.exists_isMinOn (hKne.image _) continuousOn_id
        rcases hδ_mem with ⟨t₀, ht₀, rfl⟩
        exact ⟨t₀.1, t₀.2.1, fun t ht => hδ_min ⟨t, ht, rfl⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, zero_lt_one, by simp [hKne]⟩
    obtain ⟨δ, hδ, hKδ⟩ := hδ_ex
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [hfz, dist_zero_right]
    by_cases hwpos : 0 < (w : ℂ).re
    · have hwlt : (w : ℂ).re < δ := by
        have hdist : dist (w : ℂ) (z : ℂ) < δ := hw
        have hz_eq : (z : ℂ) = 0 := by rw [s01_eq_ofReal z, hz0]; simp
        rw [hz_eq, dist_zero_right, s01_norm_eq_re w] at hdist
        exact hdist
      have hnotK : (⟨(w : ℂ).re, hwpos, (mem_s01_iff.mp w.2).2.2⟩ : Set.Ioc (0 : ℝ) 1) ∉ K :=
        fun hmem => not_le_of_gt hwlt (hKδ _ hmem)
      have := hKsub hnotK
      simpa [extendByZero, hwpos, dist_zero_right] using this
    · simpa [extendByZero, hwpos] using hε

private lemma coe_zero_s01 : ((0 : s01) : ℂ) = 0 := rfl

/-- The inverse `*`-homomorphism `C₀((0, 1], ℂ) →⋆ₙₐ[ℂ] C(s01, ℂ)₀` by extending by `0`. -/
private noncomputable def toZeroMap : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] C(s01, ℂ)₀ where
  toFun f :=
    { toFun := extendByZero f
      continuous_toFun := continuous_extendByZero f
      map_zero' := by
        change extendByZero f 0 = 0
        simp [extendByZero, coe_zero_s01] }
  map_add' f g := by
    ext z
    change extendByZero (f + g) z = extendByZero f z + extendByZero g z
    by_cases hz : 0 < (z : ℂ).re <;> simp [extendByZero, hz]
  map_zero' := by
    ext z
    change extendByZero 0 z = 0
    by_cases hz : 0 < (z : ℂ).re <;> simp [extendByZero, hz]
  map_mul' f g := by
    ext z
    change extendByZero (f * g) z = extendByZero f z * extendByZero g z
    by_cases hz : 0 < (z : ℂ).re <;> simp [extendByZero, hz]
  map_smul' c f := by
    ext z
    change extendByZero (c • f) z = c • extendByZero f z
    by_cases hz : 0 < (z : ℂ).re <;> simp [extendByZero, hz]
  map_star' f := by
    ext z
    change extendByZero (star f) z = star (extendByZero f z)
    by_cases hz : 0 < (z : ℂ).re <;> simp [extendByZero, hz]

private lemma fromZeroMap_toZeroMap (f : C₀(Set.Ioc (0 : ℝ) 1, ℂ)) :
    fromZeroMap (toZeroMap f) = f := by
  ext t
  change extendByZero f ⟨(t.1 : ℂ), _⟩ = f t
  simp [extendByZero, t.2.1]

private lemma toZeroMap_fromZeroMap (g : C(s01, ℂ)₀) :
    toZeroMap (fromZeroMap g) = g := by
  ext z
  change extendByZero (fromZeroMap g) z = g z
  by_cases hz : 0 < (z : ℂ).re
  · simp only [extendByZero, hz, ↓reduceDIte]
    change g ⟨((z : ℂ).re : ℂ), _⟩ = g z
    congr 1
    exact Subtype.ext (s01_eq_ofReal z).symm
  · have hz0 : z = 0 := by
      apply Subtype.ext
      rw [s01_eq_ofReal z, coe_zero_s01]
      have hre : (z : ℂ).re = 0 := le_antisymm (not_lt.mp hz) (mem_s01_iff.mp z.2).2.1
      simp [hre]
    subst hz0
    simp [extendByZero, coe_zero_s01]

/-- The canonical coordinate generator `h₀(t) = t` in `C₀((0, 1], ℂ)`. -/
private noncomputable def h0 : C₀(Set.Ioc (0 : ℝ) 1, ℂ) :=
  fromZeroMap (ContinuousMapZero.id s01)

private lemma h0_apply (t : Set.Ioc (0 : ℝ) 1) : h0 t = (t : ℂ) := rfl

private lemma toZeroMap_h0 : toZeroMap h0 = ContinuousMapZero.id s01 :=
  toZeroMap_fromZeroMap (ContinuousMapZero.id s01)

/-- The square root function `g₀(t) = √t` in `C₀((0, 1], ℂ)`. -/
private noncomputable def sqrtZero : C(s01, ℂ)₀ where
  toFun z := (Real.sqrt (z : ℂ).re : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp <|
      Real.continuous_sqrt.comp <| Complex.continuous_re.comp continuous_subtype_val
  map_zero' := by simp [coe_zero_s01]

private noncomputable def g0 : C₀(Set.Ioc (0 : ℝ) 1, ℂ) :=
  fromZeroMap sqrtZero

private lemma h0_eq_star_mul : h0 = star g0 * g0 := by
  ext t
  change (t.1 : ℂ) = star (Real.sqrt t.1 : ℂ) * (Real.sqrt t.1 : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt t.2.1.le]

private lemma norm_h0 : ‖h0‖ = 1 := by
  apply le_antisymm
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro t
    change ‖(t.1 : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg t.2.1.le]
    exact t.2.2
  · have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hle : ‖h0.toBCF ⟨1, h1⟩‖ ≤ ‖h0.toBCF‖ :=
      BoundedContinuousFunction.norm_coe_le_norm h0.toBCF ⟨1, h1⟩
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at hle
    simpa [h0_apply] using hle

/-- Every positive contraction in a complex non-unital C*-algebra has complex quasispectrum
contained in `s01 = ((↑) : ℝ → ℂ) '' [0, 1]`. -/
private lemma quasispectrum_subset_s01 {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {b : B} (hb : IsPosContraction b) :
    quasispectrum ℂ b ⊆ s01 := by
  have hsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb.1
  intro z hz
  have hrestr : QuasispectrumRestricts b Complex.reCLM := hsa.quasispectrumRestricts
  have hz_eq : ((z.re : ℝ) : ℂ) = z := hrestr.rightInvOn hz
  have hre_mem : z.re ∈ quasispectrum ℝ b :=
    (quasispectrum.algebraMap_mem_iff ℂ).mp (by simpa [hz_eq] using hz)
  have hre_nonneg : 0 ≤ z.re := quasispectrum_nonneg_of_nonneg b hb.1 z.re hre_mem
  have hnorm_le : ‖z‖ ≤ ‖b‖ := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le b hz hsa.isStarNormal
  have hre_le : z.re ≤ 1 := by
    have hnorm_eq : ‖z‖ = z.re := by
      calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [hz_eq]
        _ = |z.re| := Complex.norm_real z.re
        _ = z.re := abs_of_nonneg hre_nonneg
    linarith [hb.2]
  exact ⟨z.re, ⟨hre_nonneg, hre_le⟩, hz_eq⟩

/-- Universal property of `(C₀((0, 1], ℂ), h₀)` for all complex non-unital C*-algebras. -/
private lemma universal_property {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (b : B) (hb : IsPosContraction b) :
    ∃! π : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] B,
      π h0 = b ∧ ∀ f, ‖π f‖ ≤ ‖f‖ := by
  have hsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb.1
  have hnorm : IsStarNormal b := hsa.isStarNormal
  have hs : quasispectrum ℂ b ⊆ s01 := quasispectrum_subset_s01 hb
  let π : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] B :=
    (cfcₙHomSuperset (R := ℂ) (a := b) hnorm hs).comp toZeroMap
  refine ⟨π, ⟨?_, fun f => NonUnitalStarAlgHom.norm_apply_le π f⟩, ?_⟩
  · change cfcₙHomSuperset (R := ℂ) (a := b) hnorm hs (toZeroMap h0) = b
    rw [toZeroMap_h0]
    exact cfcₙHomSuperset_id hnorm hs
  · rintro π' ⟨hπ'_h0, -⟩
    have hπ_h0 : π h0 = b := by
      change cfcₙHomSuperset (R := ℂ) (a := b) hnorm hs (toZeroMap h0) = b
      rw [toZeroMap_h0]
      exact cfcₙHomSuperset_id hnorm hs
    have hU : ContinuousMapZero.UniqueHom ℂ B := inferInstance
    have hcomp : π'.comp fromZeroMap = π.comp fromZeroMap := by
      refine hU.eq_of_continuous_of_map_id s01
        (π'.comp fromZeroMap) (π.comp fromZeroMap) ?_ ?_ ?_
      · exact (map_continuous π').comp continuous_fromZeroMap
      · exact (map_continuous π).comp continuous_fromZeroMap
      · change π' h0 = π h0
        rw [hπ'_h0, hπ_h0]
    ext f
    have := DFunLike.congr_fun hcomp (toZeroMap f)
    simpa [fromZeroMap_toZeroMap] using this

/-- Point evaluation at `t ∈ (0, 1]` as a non-unital `*`-homomorphism. -/
private noncomputable def evalHom (t : Set.Ioc (0 : ℝ) 1) : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] ℂ where
  toFun f := f t
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

end OMA.S_mo_171667.Proof

open scoped ZeroAtInfty ComplexOrder CStarAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_171667.main := by
  open OMA.S_mo_171667.Proof in
  refine ⟨h0, h0_apply, ⟨g0, h0_eq_star_mul⟩, norm_h0, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨Complex.zero_le_real.mpr ht.1, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2
  · intro t ht π hπ
    have hpos : OMA.S_mo_171667.IsPosContraction (t : ℂ) := by
      refine ⟨Complex.zero_le_real.mpr ht.1, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
    obtain ⟨π₀, -, huniq⟩ := universal_property (B := ℂ) (t : ℂ) hpos
    have hπ_eq : π = π₀ :=
      huniq π ⟨hπ, fun f => NonUnitalStarAlgHom.norm_apply_le π f⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h0_eq : (0 : C₀(Set.Ioc (0 : ℝ) 1, ℂ) →⋆ₙₐ[ℂ] ℂ) = π₀ :=
        huniq 0 ⟨by simp, fun f => by simp⟩
      intro f
      rw [hπ_eq, ← h0_eq]
      rfl
    · intro ht_ioc f
      have hev_eq : evalHom ⟨t, ht_ioc⟩ = π₀ :=
        huniq (evalHom ⟨t, ht_ioc⟩)
          ⟨rfl, fun g => NonUnitalStarAlgHom.norm_apply_le (evalHom ⟨t, ht_ioc⟩) g⟩
      rw [hπ_eq, ← hev_eq]
      rfl
  · intro f
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_eq_iSup_norm]
    rfl
  · intro B _ _ _ b hb
    exact universal_property b hb
