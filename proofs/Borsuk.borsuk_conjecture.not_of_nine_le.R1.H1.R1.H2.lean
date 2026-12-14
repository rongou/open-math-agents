import OMAReductions.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1
import Mathlib

namespace OMA_BorsukH2
noncomputable section
open Set MeasureTheory Metric Filter Finset
open scoped Classical RealInnerProductSpace ContDiff Manifold ENNReal Pointwise Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators Topology
abbrev þ := @DecidableEq
abbrev Ā := @Fintype
abbrev ć := @Nonempty
abbrev ħ := @NormedAddCommGroup
abbrev Ľ := @InnerProductSpace
abbrev 𝓅 := @TopologicalSpace
abbrev 𝖛 := @FiniteDimensional
abbrev İ := @LinearMap.comp_apply
abbrev ś := @LinearMap.comp_assoc
abbrev Ż := @LinearMap.congr_fun
abbrev 𝕨 := @LinearMap.zero_apply
abbrev Ĉ := @continuous_const
abbrev ı := @continuous_subtype_val
abbrev Ŝ := @continuous_id
abbrev Ķ := @continuous_snd
abbrev Δ := @continuous_fst
abbrev Ć := @congrArg
abbrev Œ := @real_inner_self_eq_norm_sq
abbrev ġ := @smul_eq_mul
abbrev Ę := @map_smul
abbrev Ď := @map_zero
abbrev Ŵ := @map_add
abbrev Μ := @map_sub
abbrev Ū := @map_neg
abbrev Ţ := @map_sum
abbrev Ĵ := @one_smul
abbrev ŀ := @zero_smul
abbrev ũ := @smul_zero
abbrev ľ := @add_zero
abbrev 𝒴 := @zero_add
abbrev ζ := @sub_zero
abbrev š := @zero_le_one
abbrev ĥ := @ne_of_gt
abbrev Ň := @le_antisymm
abbrev 𝖜 := @lt_irrefl
abbrev 𝒳 := @abs_of_nonneg
abbrev ő := @abs_of_pos
abbrev ĳ := @Finset.mem_image
abbrev į := @Finset.sum_congr
abbrev ņ := @Finset.erase_subset
abbrev ų := @Finset.card_image_iff
abbrev Ũ := @Finset.mul_sum
abbrev Γ := @Finset.subset_univ
abbrev 𝓴 := @Finset.card_erase_of_mem
abbrev Ω := @Finset.mem_univ
abbrev Λ := @Finset.mem_filter
abbrev 𝓰 := @Finset.mem_sdiff
abbrev 𝓁 := @Finset.mem_insert
abbrev Ψ := @Finset.mem_erase
abbrev 𝖘 := @Finset.card_insert_of_notMem
abbrev 𝓀 := @Finset.sum_eq_single
abbrev 𝓙 := @Finset.sum_add_distrib
abbrev 𝔍 := @Finset.mem_powersetCard
abbrev 𝖗 := @Finset.mem_product
abbrev 𝔲 := @Finset.card_sdiff_of_subset
abbrev 𝒿 := @Finset.card_compl
abbrev ὄ := @Finsupp.lhom_ext
abbrev 𝔱 := @Finsupp.support_add
abbrev ź := @CFC.posPart_nonneg
abbrev Θ := @CFC.negPart_nonneg
abbrev 𝓯 := @CFC.posPart_sub_negPart
abbrev 𝕠 := @CFC.sqrt_nonneg
abbrev Χ := @WithLp.toLp_injective
abbrev ὃ := @WithLp.toLp_neg
abbrev ὂ := @WithLp.toLp_ofLp
abbrev 𝓗 := @PiLp.continuous_apply
abbrev υ := @PiLp.smul_apply
abbrev 𝔊 := @PiLp.continuous_toLp
abbrev 𝕧 := @PiLp.inner_apply
abbrev 𝕦 := @PiLp.zero_apply
abbrev Ų := @norm_ne_zero_iff
abbrev Κ := @norm_pos_iff
abbrev 𝓃 := @norm_nonneg
abbrev 𝔳 := @norm_zero
abbrev Ś := @norm_smul
abbrev ű := @inner_smul_right
abbrev 𝕥 := @inner_zero_left
abbrev 𝕤 := @inner_zero_right
abbrev Ὀ := @inner_add_left
abbrev 𝕣 := @inner_add_right
abbrev 𝓳 := @ContinuousLinearMap.star_eq_adjoint
abbrev 𝕢 := @ContinuousLinearMap.adjoint_inner_right
abbrev 𝖚 := @ContinuousLinearMap.adjoint_inner_left
abbrev 𝖙 := @ContinuousLinearMap.isUnit_iff_bijective
abbrev 𝕡 := @continuousOn_iff_continuous_domRestrict
abbrev 𝓂 := @LinearIsometryEquiv.piLpCongrLeft
abbrev ὅ := @LinearIsometryEquiv.symm_apply_apply
abbrev Β := @Set.disjoint_left
abbrev 𝓚 := @Set.mem_iUnion
abbrev 𝓲 := @Set.mem_ofPred_eq
abbrev Ι := @Real.norm_eq_abs
abbrev 𝓱 := @Real.sqrt_nonneg
abbrev 𝔰 := @Submodule.zero_mem
abbrev 𝓮 := @Submodule.smul_mem
abbrev 𝕟 := @Submodule.span_le
abbrev 𝒾 := @Matrix.trace_smul
abbrev 𝓖 := @Matrix.nonneg_iff_posSemidef
abbrev 𝔯 := @Matrix.mul_assoc
abbrev 𝔉 := @mem_sphere_zero_iff_norm
abbrev 𝓕 := @Function.Injective
abbrev 𝕞 := @HasCompactSupport.of_compactSpace
abbrev 𝒽 := @Fintype.card_fin
abbrev Ź := @mul_nonneg
abbrev ř := @mul_pos
abbrev 𝒱 := @div_pos
abbrev 𝔄 := @sq_nonneg
abbrev 𝔫 := @sub_eq_zero
abbrev 𝓪 := @mul_comm
abbrev 𝔃 := @mul_assoc

abbrev Ĺ := @dif_pos
abbrev 𝒰 := @min_le_right
abbrev 𝔂 := @min_le_left
abbrev Ű := @le_of_not_gt
abbrev Į := @mul_one
abbrev 𝔪 := @one_mul
abbrev ὁ := @lt_of_le_of_lt
abbrev 𝖔 := @dist_eq_norm
abbrev 𝔩 := @inv_pos
abbrev 𝒯 := @inv_nonneg
abbrev ᾏ := @sq_pos_of_pos
abbrev 𝓩 := @mul_inv_cancel₀
abbrev ὀ := @div_eq_mul_inv
abbrev ů := @smul_smul
abbrev 𝓨 := @zero_lt_one
abbrev Ń := @le_rfl
abbrev 𝔮 := @real_inner_comm
abbrev 𝖖 := @inner_neg_right
abbrev 𝕝 := @inner_sub_right
abbrev 𝓭 := @sub_self
abbrev 𝓔 := @one_ne_zero
abbrev 𝔈 := @continuous_norm
abbrev σ := @isOpen_lt
abbrev 𝔭 := @mul_le_mul_of_nonneg_left
abbrev 𝖕 := @mul_le_mul_of_nonneg_right
abbrev 𝒻 := @Subtype.ext
abbrev 𝕛 := @Function.comp_apply
abbrev 𝕚 := @Set.domRestrict_apply
abbrev 𝒲 := @NeZero.pos
abbrev Α := @Pi.smul_apply
abbrev 𝕙 := @Pi.add_apply
abbrev 𝔬 := @Pi.sub_apply
abbrev ᾐ := @Pi.zero_apply
abbrev 𝓬 := @ContinuousLinearMap.ext
abbrev 𝔇 := @Finset.strongInductionOn
abbrev 𝓓 := @Finset.sum_const
abbrev 𝓫 := @Finset.erase_ssubset
abbrev 𝔅 := @Finset.mem_of_mem_erase
abbrev ž := @Finset.mem_compl
abbrev 𝓒 := @Finset.mem_union
abbrev 𝒹 := @Finset.card_le_card
abbrev 𝔁 := @Finset.mem_singleton
abbrev ᾎ := @Finset.sdiff_subset
abbrev 𝕘 := @Finset.subset_union_left
abbrev Ἷ := @Finset.subset_union_right
abbrev 𝔀 := @Finset.card_pos
abbrev ᾍ := @Finset.erase_right_comm
abbrev ᾌ := @Finset.card_erase_lt_of_mem
abbrev 𝖓 := @Finset.sum_image
abbrev Ἶ := @Finset.sum_sub_distrib
abbrev 𝕕 := @Finset.sum_eq_zero
abbrev 𝖈 := @Submodule.reflection_sub
abbrev Ἳ := @Submodule.subset_span
abbrev Ἲ := @Matrix.toEuclideanCLM_toLp
abbrev Ἱ := @Matrix.toEuclideanLin_conjTranspose_eq_adjoint
abbrev 𝖇 := @Matrix.trace_add
abbrev 𝕔 := @LinearMap.ext
abbrev 𝕓 := @LinearMap.id_comp
abbrev 𝓾 := @LinearMap.comp_id
abbrev Ἰ := @Finsupp.mem_support_iff
abbrev 𝖆 := @CharTwo.add_self_eq_zero
abbrev ᾉ := @Nat.lt_succ_of_le
abbrev ἷ := @Nat.sub_add_cancel
abbrev ἶ := @Equiv.sum_comp
abbrev 𝖅 := @integral_finsetSum
abbrev 𝖄 := @CFC.abs_nonneg
abbrev ἵ := @CFC.abs_mul_abs
abbrev 𝕒 := @CFC.sqrt_mul_sqrt_self
abbrev Φ := @Equiv.neg
abbrev 𝓑 := @Prod.fst
abbrev 𝓐 := @Finset.sum_subset
abbrev 𝓧 := @Subtype.val
abbrev 𝔢 := @Finsupp.lapply
abbrev 𝔨 := @Prod.snd
abbrev 𝓿 := @Finset.mem_image_of_mem
abbrev 𝔧 := @Finset.card_eq_one
abbrev 𝔦 := @Finset.card_univ
abbrev 𝔥 := @PiLp.ext
abbrev 𝔤 := @Finset.image_image
abbrev 𝔣 := @Finset.image_subset_image
abbrev ᾋ := @Function.support
abbrev 𝕗 := @Fintype.card_pos
abbrev 𝕖 := @Finset.card_powersetCard
abbrev ᾊ := @CFC.posPart_mul_negPart
abbrev 𝖑 := @CFC.posPart_add_negPart
abbrev 𝖐 := @CFC.continuous_abs
abbrev 𝖏 := @Matrix.star_eq_conjTranspose
abbrev Ἵ := @Matrix.conjTranspose_apply
abbrev 𝖎 := @LinearMap.mem_range_self
abbrev 𝖍 := @Finset.filter_ne
abbrev 𝖌 := @LinearMap.comp_add
abbrev Ἴ := @LinearMap.add_comp
abbrev 𝖋 := @Finset.sum_coe_sort
abbrev 𝖊 := @Fintype.card_coe
abbrev 𝖉 := @PiLp.add_apply
abbrev 𝓽 := @Finset.eq_of_subset_of_card_le
abbrev ἴ := @Finset.insert_subset
abbrev ἳ := @Matrix.conjTranspose_mul
abbrev 𝖃 := @Set.mem_iInter
abbrev ἲ := @Finsupp.zero_apply
abbrev ἱ := @Finset.singleton_nonempty
abbrev ἰ := @Subtype.ext_iff
abbrev Ἧ := @Finsupp.finsetSum_apply
abbrev Ἦ := @Finset.insert_nonempty
abbrev ᾈ := @Finset.image_congr
abbrev Ἥ := @Finset.mem_range
abbrev Ἤ := @Finset.sum_le_sum
abbrev Ἣ := @Finset.univ_nonempty
abbrev Ἢ := @Submodule.mem_orthogonal_singleton_iff_inner_right
abbrev Ĳ {ι : Type*} [Ā ι] [þ ι] := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
abbrev ς {E F : Type*} [ħ E] [Ľ ℝ E] [ħ F] [Ľ ℝ F] [CompleteSpace E] [CompleteSpace F] (e : E →ₗᵢ[ℝ] F) := e.toContinuousLinearMap.adjoint
abbrev Ἡ {E F : Type*} [ħ E] [NormedSpace ℝ E] [𝖛 ℝ E] [ħ F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) := f.continuous_of_finiteDimensional
abbrev ą := @Matrix.trace
abbrev ė := @IsSelfAdjoint
abbrev Đ := @ContinuousOn
abbrev Ē := @Continuous
abbrev Ċ := @Fintype.card
abbrev Ĥ := @Matrix.toEuclideanLin
abbrev Ř := @LinearMap.range
abbrev 𝔟 := @LinearMap.ker
abbrev 𝒷 := @Finsupp.single
abbrev Ġ := @WithLp.toLp
abbrev 𝓼 := @Function.Involutive
abbrev 𝒶 := @Fintype.equivFin
abbrev 𝓣 := @CompleteSpace
abbrev 𝔞 := @NormedSpace
abbrev Η := @IsCompact
abbrev Ō := @IsOpen
abbrev 𝕎 := @IsClosed
abbrev π := @Disjoint
abbrev 𝓦 := @Pairwise
abbrev Ò := @Finset
abbrev 𝔡 := @Finsupp.linearCombination
abbrev 𝔠 := @EuclideanSpace.single
abbrev 𝓥 := @Submodule.span
abbrev Υ := @Finset.univ
abbrev ŏ := @interior
abbrev 𝒮 := @Real.sqrt
abbrev Š := @CFC.sqrt
abbrev 𝒬 := @lt_of_le_of_ne
abbrev 𝓏 := @le_of_not_ge
abbrev 𝓤 := @norm_smul_inv_norm
abbrev 𝖂 := @dist_zero_right
abbrev 𝕐 := @EuclideanSpace.real_norm_sq_eq
abbrev 𝕏 := @Filter.Eventually.filter_mono
abbrev 𝒸 := @interior_subset
abbrev Ů := @one_pow
abbrev ŧ := @PreAbstractSimplicialComplex.isRelLowerSet_faces
abbrev 𝒪 := @Finset.eq_empty_or_nonempty
/-!
Adapted from OpenAI, A nine-dimensional counterexample to Borsuk's covering assertion.
Source: github.com/openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a,
lean/OAI/Geometry/Borsuk, used under Apache-2.0.

The original development passes from a small Ŀ cover to a sa partition of
unity, then proves purity and incidence of its supports. This port selects the
declarations needed by those arguments and adapts them to the squared-distance cover.
-/

abbrev Æ (ι : Type*) := EuclideanSpace ℝ ι
abbrev Ð (n : ℕ) := Æ (Fin n)
abbrev Ĕ : Set ℝ := Icc 0 1
abbrev ü (ι : Type*) := Matrix ι ι ℝ
abbrev ÿ (ι : Type*) := PreAbstractSimplicialComplex ι
abbrev ú (ι : Type*) [Ā ι] [þ ι] := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
lemma 𝖒 {ι : Type*} [Ā ι] [þ ι] : Continuous (ú ι) := (ú ι).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

abbrev À := @inv_mul_cancel₀
abbrev Á := @smul_apply
abbrev Â := @if_pos
abbrev Ã := @if_neg
abbrev Ä := @Finsupp.mem_supported'
abbrev Å := @isClosed_eq
abbrev Ç := @mul_zero
abbrev È := @continuous_apply
abbrev É := @Classical.arbitrary
abbrev Ê := @LinearIsometryEquiv.apply_symm_apply
abbrev Ë := @nhdsWithin_le_nhds
abbrev Ì := @Finset.Subset.refl
abbrev Í := @map_mul
abbrev Î := @nsmul_eq_mul
abbrev Ï := @isOpen_iInter_of_finite
abbrev Ñ := @sub_apply
abbrev Ó := @map_star
abbrev Ô := @real_inner_smul_right
abbrev Õ := @star_trivial
abbrev Ö := @ContinuousLinearMap.id_apply
abbrev Ø := @RCLike.inner_apply
abbrev Ù := @Finset.mem_subtype
abbrev Ú := @ContinuousOn.comp'
abbrev Û := @isClosed_le
abbrev Ü := @Finsupp.ext
abbrev Þ := @Set.InjOn
abbrev ß := @continuous_pi
abbrev à := @IsSelfAdjoint.all
abbrev á := @Finset.union_subset_union
abbrev â := @isCompact_sphere
abbrev ã := @conj_trivial
abbrev ä := @Fin.ext
abbrev å := @zero_sub
abbrev æ := @finCongr
abbrev ç := @Function.update
abbrev è := @ContinuousLinearMap.id
abbrev é := @add_apply
abbrev ê := @smul_nonneg
abbrev ë := @mul_pos_of_neg_of_neg
abbrev ì := @Matrix.toEuclideanCLM
abbrev í := @isUnit_map_iff
abbrev î := @isCompact_univ
abbrev ï := @Fin.cases_succ
abbrev ð := @real_inner_smul_left
abbrev ñ := @continuous_finsetSum
abbrev ò := @Submodule.reflection
abbrev ó := @Matrix.toLpLin_apply
abbrev ô := @stdOrthonormalBasis
abbrev õ := @continuousAt_const
abbrev ö := @LinearMap.id
abbrev ø := @mul_apply_eq_comp
abbrev ù := @Matrix.one_mulVec
section
variable (V : Type*) [ħ V] [Ľ ℝ V]
  [𝖛 ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
abbrev ļ := sphere (0 : V) 1
def ŝ : Measure (ļ V) :=
  ((volume : Measure V).toSphere Set.univ)⁻¹ • volume.toSphere
instance rA : NeZero ((volume : Measure V).toSphere) := by
  constructor
  exact (Measure.toSphere_eq_zero_iff_finrank volume).not.mpr
    (ĥ (Module.finrank_pos (R := ℝ) (M := V)))
instance qQ : IsProbabilityMeasure (ŝ V) := by
  unfold ŝ
  infer_instance
instance rt : (ŝ V).IsOpenPosMeasure := by
  unfold ŝ
  exact Measure.isOpenPosMeasure_smul volume.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
variable {V}
end
lemma kH {ι : Type*} [Ā ι] [ć ι] (A : ü ι) :
    (∫ x : ļ (Æ ι), (x : Æ ι).ofLp ⬝ᵥ A *ᵥ (x : Æ ι).ofLp ∂ŝ (Æ ι)) = ą A * (Ċ ι : ℝ)⁻¹ := by
  have l (e : Æ ι ≃ₗᵢ[ℝ] Æ ι) (g : ļ (Æ ι) → ℝ) :
      (∫ x, g ⟨e (x : Æ ι), 𝔉.mpr (by rw [e.norm_map]; exact 𝔉.mp x.2)⟩ ∂ŝ (Æ ι)) = ∫ x, g x ∂ŝ (Æ ι) := by
    let d : ļ (Æ ι) ≃ₜ ļ (Æ ι) := e.toHomeomorph.subtype fun x => by simp only [𝔉, LinearIsometryEquiv.coe_toHomeomorph, e.norm_map]
    have m : MeasurePreserving d volume.toSphere volume.toSphere := ⟨d.measurable, Measure.ext fun s c => by
      rw [Measure.map_apply d.measurable c, Measure.toSphere_apply' _ (d.measurable c), Measure.toSphere_apply' _ c]
      congr 1
      have a : Ioo (0 : ℝ) 1 • (𝓧 '' (d ⁻¹' s)) = e ⁻¹' (Ioo (0 : ℝ) 1 • (𝓧 '' s)) := Set.ext fun x =>
        ⟨fun ⟨r, b, _, ⟨u, t, rfl⟩, hx⟩ => ⟨r, b, e u, ⟨d u, t, rfl⟩, by simp [← hx]⟩,
         fun ⟨r, b, _, ⟨u, t, rfl⟩, f⟩ => ⟨r, b, e.symm u, ⟨d.symm u, by simpa using t, rfl⟩, e.injective (by simpa using f)⟩⟩
      rw [a]
      have h := e.toMeasurableEquiv.measurableEmbedding.map_apply volume (Ioo (0 : ℝ) 1 • (𝓧 '' s))
      simp only [LinearIsometryEquiv.coe_toMeasurableEquiv] at h; rw [e.measurePreserving.map_eq] at h; exact h.symm⟩
    exact (m.smul_measure _).integral_comp d.measurableEmbedding g
  have n (i j : ι) : Integrable (fun x : ļ (Æ ι) => (x : Æ ι) i * (x : Æ ι) j) (ŝ (Æ ι)) :=
    (((𝓗 2 _ i).comp ı).mul ((𝓗 2 _ j).comp ı)).integrable_of_hasCompactSupport (𝕞 _)
  have p {i j : ι} (a : i ≠ j) : (∫ x : ļ (Æ ι), (x : Æ ι) i * (x : Æ ι) j ∂ŝ (Æ ι)) = 0 := by
    let e : Æ ι ≃ₗᵢ[ℝ] Æ ι := LinearIsometryEquiv.piLpCongrRight 2 fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    have c := l e fun x => (x : Æ ι) i * (x : Æ ι) j
    have b : (fun x : ļ (Æ ι) => (e (x : Æ ι)) i * (e (x : Æ ι)) j) = fun x : ļ (Æ ι) => -((x : Æ ι) i * (x : Æ ι) j) :=
      funext fun x => by simp [e, a.symm]
    change (∫ x : ļ (Æ ι), (e (x : Æ ι)) i * (e (x : Æ ι)) j ∂ŝ (Æ ι)) = _ at c
    rw [b, integral_neg] at c; linarith
  have o (i : ι) : (∫ x : ļ (Æ ι), (x : Æ ι) i * (x : Æ ι) i ∂ŝ (Æ ι)) = (Ċ ι : ℝ)⁻¹ := by
    have q (j : ι) : (∫ x : ļ (Æ ι), (x : Æ ι) j * (x : Æ ι) j ∂ŝ (Æ ι)) = ∫ x : ļ (Æ ι), (x : Æ ι) i * (x : Æ ι) i ∂ŝ (Æ ι) := by
      let e : Æ ι ≃ₗᵢ[ℝ] Æ ι := 𝓂 2 ℝ ℝ (Equiv.swap j i)
      convert l e (fun x => (x : Æ ι) i * (x : Æ ι) i) using 1
      congr 1; ext x; simp [e, Equiv.piCongrLeft']
    have c : (∑ j, ∫ x : ļ (Æ ι), (x : Æ ι) j * (x : Æ ι) j ∂ŝ (Æ ι)) = 1 := by
      rw [← 𝖅 _ fun j _ => n j j, show (fun x : ļ (Æ ι) => ∑ j, (x : Æ ι) j * (x : Æ ι) j) = fun _ => (1 : ℝ) from
        funext fun x => by have b := 𝕐 (x : Æ ι); rw [𝔉.mp x.2] at b; simpa only [Ů, pow_two, 𝔪] using b.symm]; simp
    exact eq_inv_of_mul_eq_one_right (by rw [← c, į rfl fun j _ => q j]; simp)
  have b (i j : ι) : Integrable (fun x : ļ (Æ ι) => A i j * ((x : Æ ι) i * (x : Æ ι) j)) (ŝ (Æ ι)) := (n i j).const_mul _
  have c : (fun x : ļ (Æ ι) => (x : Æ ι).ofLp ⬝ᵥ A *ᵥ (x : Æ ι).ofLp) =
      fun x : ļ (Æ ι) => ∑ i, ∑ j, A i j * ((x : Æ ι) i * (x : Æ ι) j) := funext fun x => by
    simp only [dotProduct, Matrix.mulVec, Ũ]; exact į rfl fun i _ => į rfl fun j _ => by ring
  rw [c, 𝖅 _ fun i _ => integrable_finsetSum _ fun j _ => b i j]
  simp_rw [𝖅 _ fun j _ => b _ j, integral_const_mul]
  rw [į rfl fun i _ => by rw [𝓀 i (fun j _ a => by rw [p a.symm, Ç]) (by simp), o], ← sum_mul]; rfl

abbrev η := Ð 4
abbrev 𝕫 := Æ (Fin 4 × Fin 4)
def Ŀ (u : η) : 𝕫 := Ġ 2 fun a => u a.1 * u a.2
def 𝕶 : Set 𝕫 := Ŀ '' {u : η | ‖u‖ = 1}
def ᾣ : Prop := ∃ C : Fin 10 → Set 𝕫, (∀ i, C i ⊆ 𝕶) ∧ 𝕶 ⊆ ⋃ i, C i ∧ ∀ i, diam (C i) < 𝒮 2
lemma ᾧ (u v : η) (a : ‖u‖ = 1) (b : ‖v‖ = 1) : dist (Ŀ u) (Ŀ v) ^ 2 = 2 - 2 * ⟪u, v⟫ ^ 2 := by
  have c (x y : η) : ⟪Ŀ x, Ŀ y⟫ = ⟪x, y⟫ ^ 2 := by
    simp only [𝕧, Ø, ã, Ŀ]
    change (∑ ij : Fin 4 × Fin 4, (y ij.1 * y ij.2) * (x ij.1 * x ij.2)) = (∑ i : Fin 4, y i * x i) ^ 2
    rw [Fintype.sum_prod_type]; simp only [pow_two, sum_mul_sum]
    exact į rfl fun _ _ => į rfl fun _ _ => by ring
  have d (x : η) : ‖Ŀ x‖ ^ 2 = ‖x‖ ^ 4 := by rw [← Œ, c, Œ]; ring
  rw [𝖔, norm_sub_sq_real, d, d, c, a, b]; ring
structure û {V : Type*} [ħ V] [Ľ ℝ V] {ι : Type*} [Ā ι] (f : V → ι → ℝ) : Prop where
  𝓢 : ∀ i, ContDiff ℝ ∞ (fun u => f u i)
  ώ : ∀ u i, f (-u) i = f u i
  ý : ∀ u, ‖u‖ = 1 → ∀ i, 0 ≤ f u i
  𝒩 : ∀ u, ‖u‖ = 1 → ∑ i, f u i = 1
  𝒦 : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → ∀ i, ¬ (0 < f u i ∧ 0 < f v i)
lemma pX (h : ᾣ) : ∃ f : η → Fin 10 → ℝ, û f := by
  rcases h with ⟨C, e, g, j⟩
  have b : ContDiff ℝ ∞ Ŀ := (contDiff_piLp 2).mpr fun a => (contDiff_piLp_apply (p := 2) (i := a.1)).mul (contDiff_piLp_apply (p := 2) (i := a.2))
  have c : Η 𝕶 := by rw [𝕶, show {u : η | ‖u‖ = 1} = sphere 0 1 by ext u; simp]; exact (â (0 : η) 1).image b.continuous
  let U : Fin 10 → Set 𝕫 := fun i => thickening ((𝒮 2 - diam (C i)) / 4) (C i)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, 𝕫)) c.isClosed U (fun _ => isOpen_thickening)
    fun P t => by rcases 𝓚.mp (g t) with ⟨i, r⟩; exact 𝓚.mpr ⟨i, self_subset_thickening (by linarith [j i]) _ r⟩
  refine ⟨fun u i => ρ i (Ŀ u), fun i => (contMDiff_iff_contDiff.mp (ρ i).contMDiff).comp b,
    fun u i => by rw [show Ŀ (-u) = Ŀ u by ext ⟨p, q⟩; simp [Ŀ]], fun u _ i => ρ.nonneg i (Ŀ u),
    fun u m => by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (show Ŀ u ∈ 𝕶 from ⟨u, m, rfl⟩),
    fun u v m q o i ⟨n, l⟩ => ?_⟩
  rcases mem_thickening_iff.mp (hρ i (subset_tsupport _ (ĥ n))) with ⟨p, D, G⟩
  rcases mem_thickening_iff.mp (hρ i (subset_tsupport _ (ĥ l))) with ⟨A, d, B⟩
  have z : dist (Ŀ u) (Ŀ v) < 𝒮 2 := by
    have := dist_le_diam_of_mem (c.isBounded.subset (e i)) D d
    have := (dist_triangle (Ŀ u) p (Ŀ v)).trans (add_le_add Ń (dist_triangle p A (Ŀ v)))
    rw [dist_comm A (Ŀ v)] at this; linarith [j i]
  have F := ᾧ u v m q; rw [o] at F
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); have := dist_nonneg (x := Ŀ u) (y := Ŀ v); have := 𝓱 (2 : ℝ); nlinarith
def đ {ι : Type*} [Ā ι] {V : Type*} (f : V → ι → ℝ) (u : V) : Ò ι := Finset.univ.filter fun i => 0 < f u i
@[simp] lemma ĵ {ι : Type*} [Ā ι] {V : Type*} (f : V → ι → ℝ) (u : V) (i : ι) : i ∈ đ f u ↔ 0 < f u i := by simp [đ]
lemma û.𝖀 {ι : Type*} [Ā ι] {V : Type*} [ħ V] [Ľ ℝ V] {f : V → ι → ℝ} (b : û f) {u : V} (a : ‖u‖ = 1) : (đ f u).Nonempty := by
  obtain ⟨i, _, c⟩ := (sum_pos_iff_of_nonneg fun i _ => b.ý u a i).mp (by rw [b.𝒩 u a]; norm_num)
  exact ⟨i, (ĵ f u i).mpr c⟩
lemma û.qL {ι : Type*} [Ā ι] {V : Type*} [ħ V] [Ľ ℝ V] {f : V → ι → ℝ} (c : û f) {u v : V}
    (g : ‖u‖ = 1) (h : ‖v‖ = 1) (a : ⟪u, v⟫ = 0) : π (đ f u) (đ f v) :=
  Finset.disjoint_left.mpr fun i j b => c.𝒦 u v g h a i ⟨(ĵ f u i).mp j, (ĵ f v i).mp b⟩

section
variable {V : Type*} [ħ V] [Ľ ℝ V]
  {ι : Type*}
def ĺ (f : V → ι → ℝ) (v : V) : ι → ℝ :=
  fun i => ‖v‖ ^ 2 * f ((‖v‖⁻¹ : ℝ) • v) i
@[simp] lemma jb (f : V → ι → ℝ) : ĺ f 0 = 0 := by
  ext i
  simp [ĺ]
lemma 𝔔 (f : V → ι → ℝ) {v : V} (a : ‖v‖ = 1) :
    ĺ f v = f v := by
  ext i
  simp [ĺ, a]
variable [Ā ι]
lemma û.𝕿 {f : V → ι → ℝ} (a : û f) (v : V) (i : ι) :
    0 ≤ ĺ f v i := by
  by_cases b : v = 0
  · simp [b]
  · exact Ź (𝔄 _) (a.ý _ (𝓤 (𝕜 := ℝ) b) i)
lemma û.Ὼ {f : V → ι → ℝ} (b : û f) (v : V) :
    ∑ i, ĺ f v i = ‖v‖ ^ 2 := by
  by_cases c : v = 0
  · simp [c]
  · simp only [ĺ, ← Ũ]
    have a : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [Ś, Ι, 𝒳 (𝒯.mpr (𝓃 v))]
      exact À (Ų.mpr c)
    rw [b.𝒩 _ a, Į]
lemma û.rG {f : V → ι → ℝ} (a : û f) (v : V) : ĺ f (-v) = ĺ f v := by
  ext i; simp [ĺ, smul_neg, a.ώ]
omit [Ā ι] in
lemma ἐ (f : V → ι → ℝ) (v : V) {t : ℝ} (a : 0 ≤ t) : ĺ f (t • v) = t ^ 2 • ĺ f v := by
  rcases a.eq_or_lt with rfl | c
  · simp
  · ext i
    have b : (‖t • v‖⁻¹ : ℝ) • (t • v) = (‖v‖⁻¹ : ℝ) • v := by
      rw [Ś, Ι, ő c, mul_inv_rev, ů]; congr 1; field_simp
    change ‖t • v‖ ^ 2 * f ((‖t • v‖⁻¹ : ℝ) • (t • v)) i = t ^ 2 * (‖v‖ ^ 2 * f ((‖v‖⁻¹ : ℝ) • v) i)
    rw [b, Ś, Ι, ő c]; ring
lemma û.ἢ {f : V → ι → ℝ} (a : û f) : Ē (ĺ f) := continuous_iff_continuousAt.mpr fun v => by
  by_cases b : v = 0
  · subst v; rw [ContinuousAt, jb]
    apply squeeze_zero_norm fun x => (pi_norm_le_iff_of_nonneg (𝔄 _)).mpr fun i => by
      rw [Ι, 𝒳 (a.𝕿 x i), ← a.Ὼ x]; exact single_le_sum (fun j _ => a.𝕿 x j) (Ω i)
    have c : Ē (fun x : V => ‖x‖ ^ 2) := 𝔈.pow 2; simpa using c.tendsto (0 : V)
  · exact continuousAt_pi.mpr fun i => (𝔈.continuousAt.pow 2).mul
      ((a.𝓢 i).continuous.continuousAt.comp ((𝔈.continuousAt.inv₀ (Ų.mpr b)).smul continuousAt_id))
lemma û.rj {f : V → ι → ℝ} (j : û f) {u v : V} (c : ⟪u, v⟫ = 0) (i : ι) : ĺ f u i * ĺ f v i = 0 := by
  by_cases b : u = 0; · simp [b]
  by_cases a : v = 0; · simp [a]
  have l : ⟪(‖u‖⁻¹ : ℝ) • u, (‖v‖⁻¹ : ℝ) • v⟫ = 0 := by simp [inner_smul_left, ű, c]
  have g : f ((‖u‖⁻¹ : ℝ) • u) i = 0 ∨ f ((‖v‖⁻¹ : ℝ) • v) i = 0 := by
    by_contra d; push Not at d
    exact j.𝒦 _ _ (𝓤 (𝕜 := ℝ) b) (𝓤 (𝕜 := ℝ) a) l i
      ⟨𝒬 (j.ý _ (𝓤 (𝕜 := ℝ) b) i) (Ne.symm d.1), 𝒬 (j.ý _ (𝓤 (𝕜 := ℝ) a) i) (Ne.symm d.2)⟩
  rcases g with g | g <;> simp [ĺ, g]
end

section
variable {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι]
omit [þ ν] [Ā ι] in
def 𝔙 (f : (Æ ν) → ι → ℝ) (T : (Æ ν) →L[ℝ] (Æ ν)) : ι → ℝ :=
  fun i => (Ċ ν : ℝ) * ∫ x : ļ (Æ ν), ĺ f (T x) i ∂ŝ (Æ ν)
omit [ć ν] in
lemma ὧ (Q : ü ν) (a : 0 ≤ Q) (x : (Æ ν)) : ‖(ú ν) (Š Q) x‖ ^ 2 = ⟪x, (ú ν) Q x⟫ := by
  have h : ‖(ú ν) (Š Q) x‖ ^ 2 = ⟪x, (ú ν) (star (Š Q) * Š Q) x⟫ := by
    rw [Í, Ó]; change _ = ⟪x, (star ((ú ν) (Š Q))) ((ú ν) (Š Q) x)⟫; rw [𝓳, 𝕢, Œ]
  rw [h, (𝕠 Q).star_eq, 𝕒 Q a]
omit [ć ν] in
lemma ᾳ {A} (f : ė A) {x} (b : (ú ν) A x = 0) : (ú ν) A⁺ x = 0 ∧ (ú ν) A⁻ x = 0 := by
  have a : (ú ν) (CFC.abs A) x = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have c : ‖(ú ν) (CFC.abs A) x‖ ^ 2 = ⟪x, (ú ν) (star (CFC.abs A) * CFC.abs A) x⟫ := by
      rw [Í, Ó]; change _ = ⟪x, (star ((ú ν) (CFC.abs A))) ((ú ν) (CFC.abs A) x)⟫; rw [𝓳, 𝕢, Œ]
    rw [c, (𝖄 A).star_eq, ἵ, Í, Ó]
    change ⟪x, (star ((ú ν) A)) ((ú ν) A x)⟫ = 0; rw [b, Ď]; simp
  exact ⟨(smul_eq_zero.mp (by simpa only [Ŵ, é, two_smul, b, a, ľ] using (Ć (fun B : ü ν => (ú ν) B x) (CFC.abs_add_self A f)).symm : (2 : ℝ) • (ú ν) A⁺ x = 0)).resolve_left (by norm_num),
    (smul_eq_zero.mp (by simpa only [Μ, Ñ, two_smul, b, a, ζ, Ŵ, é] using (Ć (fun B : ü ν => (ú ν) B x) (CFC.abs_sub_self A f)).symm : (2 : ℝ) • (ú ν) A⁻ x = 0)).resolve_left (by norm_num)⟩
omit [ć ν] in
lemma 𝕽 {A} (a : ė A) {x} (b : (ú ν) A x = 0) (y : (Æ ν)) : ⟪x, (ú ν) A y⟫ = 0 := by
  rw [← 𝖚, ← 𝓳, ← Ó, a.star_eq, b, 𝕥]
omit [ć ν] [Ā ι] in
def ģ (f : (Æ ν) → ι → ℝ) (Q : ü ν) : ι → ℝ := 𝔙 f ((ú ν) (Š Q))
omit [ć ν] in
lemma û.𝓎 {f : (Æ ν) → ι → ℝ} (a : û f) (Q : ü ν) (i : ι) : 0 ≤ ģ f Q i :=
  Ź (Nat.cast_nonneg _) (integral_nonneg fun _ => a.𝕿 _ i)
lemma û.𝕋 {f : (Æ ν) → ι → ℝ} (b : û f) {Q} (a : 0 ≤ Q) : ∑ i, ģ f Q i = ą Q := by
  have d (i : ι) : Integrable (fun x : ļ (Æ ν) => ĺ f ((ú ν) (Š Q) x) i) (ŝ (Æ ν)) :=
    ((È i).comp (b.ἢ.comp (((ú ν) (Š Q)).continuous.comp ı))).integrable_of_hasCompactSupport (𝕞 _)
  simp only [ģ, 𝔙, ← Ũ]; rw [← 𝖅 _ fun i _ => d i]
  simp_rw [b.Ὼ, ὧ Q a, Matrix.inner_toEuclideanCLM]; rw [kH]
  have c : (Ċ ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ĥ 𝕗); field_simp
lemma û.ᾇ {f : (Æ ν) → ι → ℝ} (b : û f) : Đ (ģ f) {Q : ü ν | 0 ≤ Q} := by
  have a : Ē (𝔙 f) := ß fun i => Ĉ.mul <| by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ := ŝ (Æ ν))
      (f := fun (T : (Æ ν) →L[ℝ] (Æ ν)) (x : ļ (Æ ν)) => ĺ f (T x) i)
      ((È i).comp (b.ἢ.comp (Δ.clm_apply (ı.comp Ķ)))) î
  exact a.comp_continuousOn (((ú ν).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp_continuousOn CFC.continuousOn_sqrt)
omit [ć ν] [Ā ι] in
lemma 𝕄 (f : (Æ ν) → ι → ℝ) {Q} (b : 0 ≤ Q) {t : ℝ} (a : 0 ≤ t) : ģ f (t • Q) = t • ģ f Q := by
  have c : Š (t • Q) = 𝒮 t • Š Q :=
    (CFC.sqrt_eq_iff _ _ (ê a b) (ê (𝓱 _) (𝕠 _))).mpr (by rw [smul_mul_smul, 𝕒 Q b, Real.mul_self_sqrt a])
  ext i; simp only [ģ, 𝔙, c, Ę, Á, ἐ f _ (𝓱 t), Α, ġ, integral_const_mul, Real.sq_sqrt a]; ring
lemma û.𝖁 {f : (Æ ν) → ι → ℝ} (b : û f) {Q} (a : 0 ≤ Q) (i : ι) :
    0 < ģ f Q i ↔ ∃ v : (Æ ν), v ∈ Ř ((ú ν) Q).toLinearMap ∧ ‖v‖ = 1 ∧ 0 < f v i := by
  let T := (ú ν) (Š Q)
  have n : Ř T.toLinearMap = Ř ((ú ν) Q).toLinearMap := by
    have m := LinearMap.range_adjoint_comp_self T.toLinearMap
    have h2 : T.toLinearMap.adjoint = T.toLinearMap := by
      change (ContinuousLinearMap.adjoint T).toLinearMap = _; rw [← 𝓳, ← Ó, (𝕠 Q).star_eq]
    have o : T.toLinearMap.comp T.toLinearMap = ((ú ν) Q).toLinearMap := by
      change (T * T).toLinearMap = _; rw [← Í, 𝕒 Q a]
    rw [h2, o] at m; exact m.symm
  rw [← n, ģ, 𝔙, mul_pos_iff_of_pos_left (Nat.cast_pos.mpr 𝕗)]
  constructor
  · intro h; by_contra j; push Not at j
    have p : (fun x : ļ (Æ ν) => ĺ f (T x) i) = 0 := funext fun x => by
      by_cases c : T x = 0
      · simp [c]
      · exact Ň (mul_nonpos_of_nonneg_of_nonpos (𝔄 ‖T x‖) (j (‖T x‖⁻¹ • T x) ⟨‖T x‖⁻¹ • (x : Æ ν), by simp⟩ (𝓤 (𝕜 := ℝ) c))) (b.𝕿 _ i)
    rw [p] at h; change 0 < ∫ _ : ļ (Æ ν), (0 : ℝ) ∂ŝ (Æ ν) at h; simp at h
  · rintro ⟨v, ⟨x, rfl⟩, hv, hf⟩
    have c : x ≠ 0 := by rintro rfl; simp at hv
    have l := 𝔩.mpr (Κ.mpr c)
    have g : 0 < ĺ f (T (⟨‖x‖⁻¹ • x, 𝔉.mpr (𝓤 (𝕜 := ℝ) c)⟩ : ļ (Æ ν))) i := by
      simp only [Ę, ἐ f _ l.le, Α, ġ, 𝔔 f (show ‖T x‖ = 1 from hv)]; exact ř (ᾏ l) hf
    have d : Ē (fun x : ļ (Æ ν) => ĺ f (T x) i) := (È i).comp (b.ἢ.comp (T.continuous.comp ı))
    exact integral_pos_of_integrable_nonneg_nonzero d (d.integrable_of_hasCompactSupport (𝕞 _)) (fun _ => b.𝕿 _ i) g.ne'
lemma û.c8 {f : (Æ ν) → ι → ℝ} (b : û f) {P N} (g : 0 ≤ P) (h : 0 ≤ N) (a : P * N = 0) (i : ι) :
    ģ f P i * ģ f N i = 0 := mul_eq_zero.mpr <| by
  by_contra c; push Not at c
  obtain ⟨v, ⟨x, rfl⟩, hv, m⟩ := (b.𝖁 g i).mp (𝒬 (b.𝓎 P i) (Ne.symm c.1))
  obtain ⟨w, ⟨y, rfl⟩, hw, j⟩ := (b.𝖁 h i).mp (𝒬 (b.𝓎 N i) (Ne.symm c.2))
  have d : ⟪(ú ν) P x, (ú ν) N y⟫ = 0 := by
    rw [← 𝕢, ← 𝓳, ← Ó, g.star_eq]
    change ⟪x, ((ú ν) P * (ú ν) N) y⟫ = 0; rw [← Í, a, Ď]; simp
  exact b.𝒦 _ _ hv hw d i ⟨m, j⟩
omit [ć ν] [Ā ι] in
def ē (f : (Æ ν) → ι → ℝ) (A : ü ν) : ι → ℝ := ģ f A⁺ - ģ f A⁻
omit [ć ν] [Ā ι] in
lemma 𝕱 (f : (Æ ν) → ι → ℝ) (A : ü ν) : ē f (-A) = -ē f A := by simp [ē, CFC.posPart_neg, CFC.negPart_neg]
omit [ć ν] in
lemma 𝓞 : Đ (fun A : ü ν => A⁺) {A | ė A} :=
  ((Ĉ (y := (1 / 2 : ℝ))).smul (𝖐.add Ŝ)).continuousOn.congr fun A a => by
    change A⁺ = (1 / 2 : ℝ) • (CFC.abs A + A); rw [CFC.abs_add_self A a, two_smul, smul_add]; module
omit [ć ν] in
lemma ἕ : Đ (fun A : ü ν => A⁻) {A | ė A} :=
  ((Ĉ (y := (1 / 2 : ℝ))).smul (𝖐.sub Ŝ)).continuousOn.congr fun A a => by
    change A⁻ = (1 / 2 : ℝ) • (CFC.abs A - A); rw [CFC.abs_sub_self A a, two_smul, smul_add]; module
lemma û.ἧ {f : (Æ ν) → ι → ℝ} (a : û f) : Đ (ē f) {A : ü ν | ė A} :=
  (a.ᾇ.comp 𝓞 fun A _ => ź A).sub (a.ᾇ.comp ἕ fun A _ => Θ A)
lemma û.𝕍 {f : (Æ ν) → ι → ℝ} (a : û f) {Q} (b : 0 ≤ Q) {w} (c : ‖w‖ = 1)
    (g : (ú ν) Q w = 0) {i : ι} (h : 0 < f w i) : ģ f Q i = 0 := Ň (Ű fun l => by
  obtain ⟨v, ⟨x, rfl⟩, hv, j⟩ := (a.𝖁 b i).mp l
  exact a.𝒦 _ _ c hv (𝕽 b.isSelfAdjoint g x) i ⟨h, j⟩) (a.𝓎 Q i)
lemma û.jN {f : (Æ ν) → ι → ℝ} (j : û f) {A} (c : ė A) (b : ∀ i, ē f A i ≠ 0) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp fun u v a => by
    have g : (ú ν) A (Ġ 2 u - Ġ 2 v) = 0 := by rw [Μ, Ἲ, Ἲ, a, 𝓭]
    have n : Ġ 2 u - Ġ 2 v = 0 := by
      by_contra m
      have h : ‖‖Ġ 2 u - Ġ 2 v‖⁻¹ • (Ġ 2 u - Ġ 2 v)‖ = 1 := by simp [Ś, m]
      obtain ⟨i, l⟩ := j.𝖀 h; have d := (ĵ f _ i).mp l
      obtain ⟨o, p⟩ := ᾳ c (show (ú ν) A (‖Ġ 2 u - Ġ 2 v‖⁻¹ • (Ġ 2 u - Ġ 2 v)) = 0 by rw [Ę, g, ũ])
      exact b i (by simp only [ē, 𝔬, j.𝕍 (ź A) h o d, j.𝕍 (Θ A) h p d, 𝓭])
    exact Χ 2 (𝔫.mp n)
omit [ć ν] in
lemma Ᾱ {Q : ü ν} (c : 0 ≤ Q) (b : ą Q = 0) : Q = 0 := by
  have a : (Š Q)ᴴ * Š Q = Q := by rw [← 𝖏, (𝕠 Q).star_eq, 𝕒 Q c]
  have f : Š Q = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (a.symm ▸ b)
  rw [← a, f]; simp
lemma û.𝕌 {f : (Æ ν) → ι → ℝ} (c : û f) {A} (i : ė A) : ē f A = 0 ↔ A = 0 := by
  constructor
  · intro g
    have d : ∑ k, |ē f A k| = ą (CFC.abs A) := by
      have h (k : ι) : |ē f A k| = ģ f A⁺ k + ģ f A⁻ k := by
        rcases mul_eq_zero.mp (c.c8 (ź A) (Θ A) (ᾊ A) k) with hz | hz
        · simp [ē, hz, 𝒳 (c.𝓎 A⁻ k)]
        · simp [ē, hz, 𝒳 (c.𝓎 A⁺ k)]
      simp_rw [h]; rw [𝓙, c.𝕋 (ź A), c.𝕋 (Θ A), ← 𝖇, 𝖑 A i]
    have a := Ᾱ (𝖄 A) (by rw [← d, g]; simp)
    have b := ἵ A; rw [a, zero_mul] at b
    exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa only [𝖏] using b.symm)
  · rintro rfl; simp [ē]
end

section
variable {ν : Type*} [Ā ν] [LinearOrder ν]
abbrev ķ (ν : Type*) [LE ν] := {p : ν × ν // p.1 ≤ p.2}
def Ŋ : Æ (ķ ν) →ₗ[ℝ] ü ν where
  toFun x i j := if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),𝓏 h⟩
  map_add' x y := by
    ext i j
    change (if h : i ≤ j then (x+y) ⟨(i,j),h⟩ else (x+y) ⟨(j,i),𝓏 h⟩) =
      (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),𝓏 h⟩) + (if h : i ≤ j then y ⟨(i,j),h⟩ else y ⟨(j,i),𝓏 h⟩)
    split_ifs <;> rfl
  map_smul' t x := by
    ext i j
    change (if h : i ≤ j then (t • x) ⟨(i,j),h⟩ else (t • x) ⟨(j,i),𝓏 h⟩) =
      t * (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),𝓏 h⟩)
    split_ifs <;> rfl
omit [Ā ν] in
lemma 𝓍 (x : Æ (ķ ν)) : ė (Ŋ x) := by
  change (Ŋ x)ᴴ = Ŋ x; ext i j; simp only [Ἵ, Õ]
  change (if h : j ≤ i then x ⟨(j,i),h⟩ else x ⟨(i,j),𝓏 h⟩) = (if h : i ≤ j then x ⟨(i,j),h⟩ else x ⟨(j,i),𝓏 h⟩)
  by_cases c : i ≤ j
  · by_cases a : j ≤ i
    · have b := Ň c a; subst j; rfl
    · simp [c, a]
  · simp [c, 𝓏 c]
omit [Ā ν] in
lemma 𝕹 : 𝓕 (Ŋ (ν := ν)) := fun x y a => 𝔥 fun p => by
  have h := Ć (fun A : ü ν => A p.val.1 p.val.2) a
  change (if h : p.val.1 ≤ p.val.2 then x ⟨(p.val.1,p.val.2),h⟩ else _) =
    (if h : p.val.1 ≤ p.val.2 then y ⟨(p.val.1,p.val.2),h⟩ else _) at h
  simpa only [Ĺ p.2] using h
end

section
variable {ν ι : Type*} [Ā ν] [LinearOrder ν] [ć ν] [Ā ι]
omit [ć ν] [Ā ι] in
def 𝓜 (f : (Æ ν) → ι → ℝ) (x : Æ (ķ ν)) : Æ ι := ‖Ġ 2 (ē f (Ŋ x))‖⁻¹ • Ġ 2 (ē f (Ŋ x))
lemma û.h8 {f : (Æ ν) → ι → ℝ} (g : û f) {x} (c : ‖x‖ = 1) : ‖𝓜 f x‖ = 1 := by
  have h : Ġ 2 (ē f (Ŋ x)) ≠ 0 := fun b => by
    have a : x = 0 := 𝕹 (((g.𝕌 (𝓍 x)).mp (Χ 2 b)).trans (Ď _).symm); simp [a] at c
  simp [𝓜, Ś, h]
omit [ć ν] in
lemma ᾴ (f : (Æ ν) → ι → ℝ) (x : Æ (ķ ν)) : 𝓜 f (-x) = -𝓜 f x := by simp [𝓜, Ū, 𝕱]
lemma û.dZ {f : (Æ ν) → ι → ℝ} (c : û f) : Đ (𝓜 f) {x : Æ (ķ ν) | ‖x‖ = 1} := by
  have b : Đ (fun x : Æ (ķ ν) => Ġ 2 (ē f (Ŋ x))) {x | ‖x‖ = 1} :=
    (𝔊 2 _).comp_continuousOn (c.ἧ.comp (Ἡ (Ŋ (ν := ν))).continuousOn fun x _ => 𝓍 x)
  exact (b.norm.inv₀ fun x d => Ų.mpr fun g => by
    have a : x = 0 := 𝕹 (((c.𝕌 (𝓍 x)).mp (Χ 2 g)).trans (Ď _).symm); simp [a] at d).smul b
end
section
variable {K P Q : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
lemma Ἔ (N : P →ₗ[K] P) (a : 𝔟 N ≤ Ř N) (φ : P →ₗ[K] Q) (hφ : φ.comp N = 0) :
    ∃ ψ : P →ₗ[K] Q, ψ.comp N = φ := by
  have h : 𝔟 N ≤ 𝔟 φ := fun x b => by obtain ⟨y, rfl⟩ := a b; exact Ż hφ y
  let ψ₀ : Ř N →ₗ[K] Q := (N.ker.liftQ φ h).comp N.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := ψ₀.exists_extend
  refine ⟨ψ, ?_⟩; ext x
  simpa only [İ, Submodule.subtype_apply, ψ₀, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] using Ż hψ ⟨N x, 𝖎 N x⟩
end
section
variable {ι : Type*}
def 𝓷 (τ : ι ≃ ι) : (ι →₀ ZMod 2) →ₗ[ZMod 2] (ι →₀ ZMod 2) := ö + (Finsupp.domLCongr τ).toLinearMap
lemma Ὢ (τ : ι ≃ ι) (c : ι →₀ ZMod 2) (a : ι) : 𝓷 τ c a = c a + c (τ.symm a) := by
  simp [𝓷, Finsupp.domCongr, Finsupp.equivMapDomain_apply]
lemma j8 (τ : ι ≃ ι) (hτ : 𝓼 τ) (f : ∀ a, τ a ≠ a) : 𝔟 (𝓷 τ) ≤ Ř (𝓷 τ) := by
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  intro c j
  have d (a : ι) : τ.symm a = τ a := τ.injective (by rw [τ.apply_symm_apply, hτ a])
  have e (a : ι) : c (τ a) = c a := by
    have h := Ć (fun b : ι →₀ ZMod 2 => b a) j; simp only [Ὢ, ἲ, d] at h
    have i := eq_neg_of_add_eq_zero_right h; rwa [CharTwo.neg_eq] at i
  refine ⟨c.filter (fun a => a < τ a), ?_⟩; ext a
  rw [Ὢ, d]; simp only [Finsupp.filter_apply, hτ a]
  by_cases g : a < τ a
  · simp [g, not_lt_of_gt g]
  · simp [g, 𝒬 (Ű g) (f a), e]
lemma qG (τ : ι ≃ ι) (hτ : 𝓼 τ) : (𝓷 τ).comp (𝓷 τ) = 0 := 𝕔 fun c => Ü fun a => by
  have d (a : ι) : τ.symm a = τ a := τ.injective (by rw [τ.apply_symm_apply, hτ a])
  simp only [İ, Ὢ, d, hτ a, 𝕨, ἲ]; simp [add_comm, 𝖆]
end
section
variable {V W : Type*} [þ V] [þ W]
abbrev č := ZMod 2
abbrev ĉ (K : ÿ V) := {s : Ò V // s ∈ K} →₀ č
def ā (K : ÿ V) (s : Ò V) : ĉ K := if h : s ∈ K then 𝒷 ⟨s, h⟩ 1 else 0
omit [þ V] in
lemma Ÿ (K : ÿ V) {s} (a : s ∈ K) : ā K s = 𝒷 ⟨s, a⟩ 1 := by simp [ā, a]
omit [þ V] in
lemma Ő {M : Type*} [AddCommMonoid M] [Module č M] {K : ÿ V} {A B : ĉ K →ₗ[č] M}
    (h : ∀ s ∈ K, A (ā K s) = B (ā K s)) : A = B :=
  ὄ fun s r => by
    have a := h s.val s.2; rw [Ÿ K s.2] at a
    have b : 𝒷 s r = r • 𝒷 s (1 : č) := by simp
    simp only [b, Ę, a]
omit [þ V] in
@[simp] lemma rM (K : ÿ V) : ā K ∅ = 0 := by
  have h : (∅ : Ò V) ∉ K := fun h => ((ŧ K) h).1.ne_empty rfl; simp [ā, h]
def ă (K : ÿ V) : ĉ K →ₗ[č] ĉ K := 𝔡 č fun s => ∑ a ∈ s.val, ā K (s.val.erase a)
lemma Ŧ (K : ÿ V) {s} (b : s ∈ K) : ă K (ā K s) = ∑ a ∈ s, ā K (s.erase a) := by simp [Ÿ K b, ă]
omit [þ V] in
lemma 𝔻 (K : ÿ V) (c : ĉ K) : c + c = 0 := Ü fun _ => 𝖆 _
lemma ὒ (K : ÿ V) : (ă K).comp (ă K) = 0 := Ő fun s c => by
  change ă K (ă K (ā K s)) = 0; rw [Ŧ K c, Ţ]
  have h (a : V) : ă K (ā K (s.erase a)) = ∑ b ∈ s.erase a, ā K ((s.erase a).erase b) := by
    rcases 𝒪 (s.erase a) with e | hn
    · simp [e]
    · exact Ŧ K (((ŧ K) c).2 (ņ a s) hn)
  simp_rw [h]
  let g (p : V × V) : ĉ K := if p.1 = p.2 then 0 else ā K ((s.erase p.1).erase p.2)
  have i : (∑ a ∈ s, ∑ b ∈ s.erase a, ā K ((s.erase a).erase b)) = ∑ p ∈ s ×ˢ s, g p := by
    rw [sum_product]; apply į rfl; intro a _; rw [← 𝖍, sum_filter]; apply į rfl; intro b _
    by_cases f : a = b <;> simp [g, f, 𝖍]
  rw [i]; apply sum_involution (fun p _ => p.swap)
  · intro p _; dsimp [g]; by_cases d : p.1 = p.2
    · simp [d]
    · simp only [d, ite_false, Ne.symm d, ᾍ]; exact 𝔻 K _
  · intro p _ d h2; have j : p.1 = p.2 := Ć 𝔨 h2; exact d (by simp [g, j])
  · intro p _; exact Prod.swap_swap p
  · intro p d; exact 𝖗.mpr (And.symm (𝖗.mp d))
def Ĝ (K : ÿ V) : ĉ K →ₗ[č] č := 𝔡 č fun s => if s.val.card = 1 then 1 else 0
omit [þ V] in
lemma 𝒢 (K : ÿ V) {s} (a : s ∈ K) : Ĝ K (ā K s) = if s.card = 1 then 1 else 0 := by simp [Ÿ K a, Ĝ]
lemma ῃ (K : ÿ V) : (Ĝ K).comp (ă K) = 0 := Ő fun s c => by
  change Ĝ K (ă K (ā K s)) = 0; rw [Ŧ K c, Ţ]
  have f (a : V) (d : a ∈ s) : Ĝ K (ā K (s.erase a)) = if s.card = 2 then 1 else 0 := by
    have j : Ĝ K (ā K (s.erase a)) = if (s.erase a).card = 1 then 1 else 0 := by
      rcases 𝒪 (s.erase a) with e | hn
      · simp [e]
      · exact 𝒢 K (((ŧ K) c).2 (ņ a s) hn)
    rw [j, 𝓴 d]; simp only [show s.card - 1 = 1 ↔ s.card = 2 by omega]
  rw [į rfl f]; by_cases b : s.card = 2
  · simpa [b] using (show (2 : č) = 0 by decide)
  · simp [b]
omit [þ V] in
lemma 𝖟 (K : ÿ V) (c : ĉ K) : c = ∑ s ∈ c.support, c s • ā K s.val := by
  conv_lhs => rw [← c.sum_single]
  simp [Finsupp.sum, Ÿ K, Finsupp.smul_single]
omit [þ V] in
lemma 𝕊 {K : ÿ V} {M : Type*} [AddCommMonoid M] [Module č M] (T U : ĉ K →ₗ[č] M) (c : ĉ K)
    (b : ∀ s ∈ c.support, T (ā K s.val) = U (ā K s.val)) : T c = U c := by
  rw [𝖟 K c, Ţ, Ţ]; exact į rfl fun s a => by rw [Ę, Ę, b s a]

def ĕ (L : ÿ W) (f : V → W) (s : Ò V) : ĉ L := if (s.image f).card = s.card then ā L (s.image f) else 0
omit [þ V] in
@[simp] lemma rE (L : ÿ W) (f : V → W) : ĕ L f ∅ = 0 := by simp [ĕ]
def ċ (K : ÿ V) (L : ÿ W) (f : V → W) : ĉ K →ₗ[č] ĉ L := 𝔡 č fun s => ĕ L f s.val
omit [þ V] in
lemma Τ (K : ÿ V) (L : ÿ W) (f : V → W) {s} (a : s ∈ K) : ċ K L f (ā K s) = ĕ L f s := by simp [Ÿ K a, ċ]
lemma Ὧ (f : V → W) (s : Ò V) (h : Þ f s) {a : V} (l : a ∈ s) :
    (s.erase a).image f = (s.image f).erase (f a) := by
  ext b; constructor
  · intro g; obtain ⟨x, i, rfl⟩ := ĳ.mp g; exact Ψ.mpr ⟨fun j => (Ψ.mp i).1 (h (𝔅 i) l j), 𝓿 f (𝔅 i)⟩
  · intro g; obtain ⟨c, g⟩ := Ψ.mp g; obtain ⟨x, i, rfl⟩ := ĳ.mp g; exact ĳ.mpr ⟨x, Ψ.mpr ⟨fun j => c (Ć f j), i⟩, rfl⟩
lemma Ό (L : ÿ W) (f : V → W) (s : Ò V) (h : ¬ Þ f s) : (∑ a ∈ s, ĕ L f (s.erase a)) = 0 := by
  have q {a b : V} (i : b ∈ s) (c : a ≠ b) (j : f a = f b) : (s.erase a).image f = s.image f := by
    ext y; constructor
    · intro g; obtain ⟨x, d, rfl⟩ := ĳ.mp g; exact 𝓿 f (𝔅 d)
    · intro g; obtain ⟨x, d, rfl⟩ := ĳ.mp g
      by_cases r : x = a
      · subst x; exact ĳ.mpr ⟨b, Ψ.mpr ⟨Ne.symm c, i⟩, j.symm⟩
      · exact ĳ.mpr ⟨x, Ψ.mpr ⟨r, d⟩, rfl⟩
  change ¬ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b at h; push Not at h
  obtain ⟨a, n, b, m, o, e⟩ := h
  rw [sum_eq_add a b e]
  · have p : ĕ L f (s.erase a) = ĕ L f (s.erase b) := by simp only [ĕ, q m e o, q n e.symm o.symm, 𝓴 n, 𝓴 m]
    rw [p]; exact 𝔻 L _
  · intro c _ i
    have l : ¬ Þ f (s.erase c) := fun g => e (g (Ψ.mpr ⟨Ne.symm i.1, n⟩) (Ψ.mpr ⟨Ne.symm i.2, m⟩) o)
    simp only [ĕ, ų, Ã l]
  · exact fun l => (l n).elim
  · exact fun l => (l m).elim
lemma ΐ (K : ÿ V) (L : ÿ W) (f : V → W) {s} (b : s ∈ K) (i : s.image f ∈ L) :
    ă L (ċ K L f (ā K s)) = ċ K L f (ă K (ā K s)) := by
  rw [Τ K L f b, Ŧ K b, Ţ]
  have h (a : V) : ċ K L f (ā K (s.erase a)) = ĕ L f (s.erase a) := by
    rcases 𝒪 (s.erase a) with e | hn
    · simp [e]
    · exact Τ K L f (((ŧ K) b).2 (ņ a s) hn)
  simp_rw [h]; by_cases c : Þ f s
  · rw [ĕ, Â (ų.mpr c), Ŧ L i, 𝖓 c]
    exact į rfl fun a g => by rw [ĕ, Â (ų.mpr (c.mono (ņ a s))), Ὧ f s c g]
  · rw [ĕ, Ã (mt ų.mp c), Ď, Ό L f s c]
lemma ᾩ (K : ÿ V) (L : ÿ W) (f : V → W) (c : ∀ s ∈ K, s.image f ∈ L) :
    (ă L).comp (ċ K L f) = (ċ K L f).comp (ă K) := Ő fun s a => ΐ K L f a (c s a)
lemma dH (K : ÿ V) (L : ÿ W) (f : V → W) (c : ĉ K) (b : ∀ s ∈ c.support, s.val.image f ∈ L) :
    ă L (ċ K L f c) = ċ K L f (ă K c) := 𝕊 ((ă L).comp (ċ K L f)) ((ċ K L f).comp (ă K)) c fun s a => ΐ K L f s.2 (b s a)
omit [þ V] in
lemma ῢ (K : ÿ V) (L : ÿ W) (f : V → W) {s} (b : s ∈ K) (g : s.image f ∈ L) :
    Ĝ L (ċ K L f (ā K s)) = Ĝ K (ā K s) := by
  rw [Τ K L f b, 𝒢 K b]; by_cases d : (s.image f).card = s.card
  · rw [ĕ, Â d, 𝒢 L g, d]
  · have a : s.card ≠ 1 := fun c => by obtain ⟨v, rfl⟩ := 𝔧.mp c; simp at d
    simp [ĕ, d, a]
omit [þ V] in
lemma Ή (K : ÿ V) (L : ÿ W) (f : V → W) (c : ∀ s ∈ K, s.image f ∈ L) :
    (Ĝ L).comp (ċ K L f) = Ĝ K := Ő fun s a => ῢ K L f a (c s a)
omit [þ V] in
lemma dh (K : ÿ V) (L : ÿ W) (f : V → W) (c : ĉ K) (b : ∀ s ∈ c.support, s.val.image f ∈ L) :
    Ĝ L (ċ K L f c) = Ĝ K c := 𝕊 ((Ĝ L).comp (ċ K L f)) (Ĝ K) c fun s a => ῢ K L f s.2 (b s a)

section
variable (K : ÿ V) (e : V ≃ V) (he : ∀ s, s ∈ K ↔ s.image e ∈ K)
def 𝓛 : {s : Ò V // s ∈ K} ≃ {s : Ò V // s ∈ K} where
  toFun s := ⟨s.val.image e, (he s.val).mp s.2⟩
  invFun s := ⟨s.val.image e.symm, (he _).mpr (by simp [𝔤, s.2])⟩
  left_inv s := 𝒻 (by simp [𝔤])
  right_inv s := 𝒻 (by simp [𝔤])
lemma ῧ (a : 𝓼 e) : 𝓼 (𝓛 K e he) := fun s => 𝒻 (by change (s.val.image e).image e = s.val; rw [𝔤, show e ∘ e = id from funext a, Finset.image_id])
lemma ps (b : ∀ s ∈ K, s.image e ≠ s) : ∀ s, 𝓛 K e he s ≠ s := fun s a => b s.val s.2 (Ć 𝓧 a)
lemma rh : ċ K K e = (Finsupp.domLCongr (𝓛 K e he)).toLinearMap := Ő fun s a => by
  rw [Τ K K e a, ĕ, Â (ų.mpr e.injective.injOn), Ÿ K a, Ÿ K ((he s).mp a)]
  simp only [LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_single]; rfl
end

def Ļ (K : ÿ V) (a : V) : ĉ K →ₗ[č] ĉ K := 𝔡 č fun s => if a ∈ s.val then 0 else ā K (insert a s.val)
lemma 𝓈 (K : ÿ V) (a : V) {s} (b : s ∈ K) : Ļ K a (ā K s) = if a ∈ s then 0 else ā K (insert a s) := by simp [Ÿ K b, Ļ]
lemma ἁ (K : ÿ V) (a : V) (c : ĉ K) (f : ∀ s ∈ c.support, insert a s.val ∈ K) :
    ă K (Ļ K a c) = c + Ļ K a (ă K c) + Ĝ K c • ā K {a} := by
  have p {s} (h : s ∈ K) (he : insert a s ∈ K) : ă K (Ļ K a (ā K s)) = ā K s + Ļ K a (ă K (ā K s)) + Ĝ K (ā K s) • ā K {a} := by
    have n (m : s.card ≠ 1) (b : V) (o : b ∈ s) : (s.erase b).Nonempty := by
      have := ((ŧ K) h).1.card_pos; rw [← 𝔀, 𝓴 o]; omega
    by_cases g : a ∈ s
    · by_cases m : s.card = 1
      · obtain ⟨b, rfl⟩ := 𝔧.mp m; have q := 𝔁.mp g; subst b; rw [𝓈 K a h, Â g, Ď, Ŧ K h, 𝒢 K h]; simp [𝔻]
      · have d : Ļ K a (ă K (ā K s)) = ā K s := by
          rw [Ŧ K h, Ţ, 𝓀 a (fun b i j => by rw [𝓈 K a (((ŧ K) h).2 (ņ b s) (n m b i))]; simp [Ψ.mpr ⟨Ne.symm j, g⟩]) (fun l => (l g).elim)]
          rw [𝓈 K a (((ŧ K) h).2 (ņ a s) (n m a g))]; simp [insert_erase g]
        rw [𝓈 K a h, Â g, Ď, d, 𝒢 K h, Ã m, ŀ, ľ, 𝔻]
    · by_cases m : s.card = 1
      · obtain ⟨b, rfl⟩ := 𝔧.mp m; rw [𝓈 K a h, Ã g, Ŧ K he, Ŧ K h, 𝒢 K h]
        simp [g, erase_insert_of_ne (by simpa using g : a ≠ b)]
      · rw [𝓈 K a h, Ã g, Ŧ K he, 𝒢 K h, Ã m, ŀ, ľ, Ŧ K h, Ţ, sum_insert g, erase_insert g]
        exact Ć (ā K s + ·) (į rfl fun b o => by
          rw [𝓈 K a (((ŧ K) h).2 (ņ b s) (n m b o)), Ã (fun j => g (𝔅 j)),
            erase_insert_of_ne (fun j : a = b => g (j ▸ o))])
  conv_lhs => rw [𝖟 K c]
  have o (s : {s : Ò V // s ∈ K}) (h : s ∈ c.support) :
      ă K (Ļ K a (c s • ā K s.val)) = c s • ā K s.val + Ļ K a (ă K (c s • ā K s.val)) + Ĝ K (c s • ā K s.val) • ā K {a} := by
    rw [Ę, Ę, p s.2 (f s h)]; simp only [smul_add, Ę, ů, ġ]
  rw [Ţ, Ţ, į rfl o, 𝓙, 𝓙, ← Ţ, ← Ţ, ← sum_smul, ← Ţ, ← 𝖟 K c]

def Ğ (K : ÿ V) (e : V ≃ V) : ĉ K →ₗ[č] ĉ K := ö + ċ K K e
lemma ᾗ (K : ÿ V) (e : V ≃ V) (he : ∀ s, s ∈ K ↔ s.image e ∈ K) : Ğ K e = 𝓷 (𝓛 K e he) := by unfold Ğ 𝓷; rw [rh K e he]
lemma Ἑ (K : ÿ V) (e : V ≃ V) (a : ∀ s ∈ K, s.image e ∈ K) : (ă K).comp (Ğ K e) = (Ğ K e).comp (ă K) := by unfold Ğ; rw [𝖌, Ἴ, 𝓾, 𝕓, ᾩ K K e a]
lemma Ὦ (K : ÿ V) (e : V ≃ V) (a : ∀ s ∈ K, s.image e ∈ K) : (Ĝ K).comp (Ğ K e) = 0 := by unfold Ğ; rw [𝖌, 𝓾, Ή K K e a]; exact LinearMap.ext fun _ => 𝖆 _
def ĩ (K : ÿ V) (d : ℕ) : Submodule č (ĉ K) := Finsupp.supported č č {s | s.val.card = d}
omit [þ V] in
lemma ῐ (K : ÿ V) {s} (a : s ∈ K) : ā K s ∈ ĩ K s.card := by rw [Ÿ K a]; exact Finsupp.single_mem_supported _ _ rfl
omit [þ V] in
lemma ἒ (K : ÿ V) (s : Ò V) : ā K s ∈ ĩ K s.card :=
  if hs : s ∈ K then ῐ K hs else by simp only [ā, dif_neg hs]; exact 𝔰 _
omit [þ V] [þ W] in
lemma Ὅ (K : ÿ V) (L : ÿ W) (T : ĉ K →ₗ[č] ĉ L) (d e : ℕ) (a : ∀ s ∈ K, s.card = d → T (ā K s) ∈ ĩ L e) :
    ĩ K d ≤ (ĩ L e).comap T := by
  rw [ĩ, Finsupp.supported_eq_span_single]; exact 𝕟.mpr (by rintro _ ⟨s, b, rfl⟩; change T (𝒷 s 1) ∈ ĩ L e; rw [← Ÿ K s.2]; exact a s.val s.2 b)
omit [þ V] in
lemma ἀ (K : ÿ V) (L : ÿ W) (f : V → W) (d : ℕ) : ĩ K d ≤ (ĩ L d).comap (ċ K L f) :=
  Ὅ K L _ d d fun s a b => by
    rw [Τ K L f a, ĕ]; split_ifs with c
    · rw [← b, ← c]; exact ἒ L _
    · exact 𝔰 _
omit [þ V] in
lemma dj (K : ÿ V) (d : ℕ) (b : ∀ s ∈ K, s.card < d) : ĩ K d = ⊥ :=
  eq_bot_iff.mpr fun c f => Ü fun s => (Ä č c).mp f s (ne_of_lt (b s.val s.2))
omit [þ V] in
lemma ῶ (K : ÿ V) (d : ℕ) (f : d ≠ 1) {c} (g : c ∈ ĩ K d) : Ĝ K c = 0 :=
  (by rw [ĩ, Finsupp.supported_eq_span_single]; exact 𝕟.mpr (by rintro _ ⟨s, b, rfl⟩; change Ĝ K (𝒷 s 1) = 0; rw [← Ÿ K s.2, 𝒢 K s.2]; simp [show s.val.card ≠ 1 by simpa only [𝓲] using b ▸ f]) : ĩ K d ≤ 𝔟 (Ĝ K)) g
omit [þ V] in
lemma 𝕀 (K : ÿ V) (s : Ò V) (t : {s : Ò V // s ∈ K}) : t ∈ (ā K s).support ↔ t.val = s := by
  by_cases b : s ∈ K
  · rw [Ÿ K b, Finsupp.support_single _ 𝓔]; simp only [𝔁, ἰ]
  · simp only [ā, dif_neg b, Finsupp.support_zero, Finset.notMem_empty, false_iff]; exact fun a => b (a ▸ t.2)
omit [þ V] [þ W] in
lemma ἇ (K : ÿ V) (L : ÿ W) (T : ĉ K →ₗ[č] ĉ L) (c : ĉ K) {t : {s : Ò W // s ∈ L}} (f : t ∈ (T c).support) :
    ∃ s ∈ c.support, t ∈ (T (ā K s.val)).support := by
  by_contra b; push Not at b
  exact Ἰ.mp f (by conv_lhs => rw [𝖟 K c]; rw [Ţ, Ἧ]; exact 𝕕 fun s a => by rw [Ę, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (b s a), ũ])
lemma 𝕯 (K : ÿ V) (a : V) (c : ĉ K) {t : {s : Ò V // s ∈ K}} (b : t ∈ (Ļ K a c).support) :
    ∃ s ∈ c.support, a ∉ s.val ∧ t.val = insert a s.val := by
  obtain ⟨s, f, b⟩ := ἇ K K (Ļ K a) c b; rw [𝓈 K a s.2] at b
  split_ifs at b with g
  · simp at b
  · exact ⟨s, f, g, (𝕀 K _ t).mp b⟩
lemma Ὄ (K : ÿ V) (a : V) (d : ℕ) : ĩ K d ≤ (ĩ K (d+1)).comap (Ļ K a) := fun c g t h => by
  obtain ⟨s, b, i, f⟩ := 𝕯 K a c h; change t.val.card = d+1; rw [f, 𝖘 i, g b]

def ť (L : ÿ W) (b : Ò V → W) (s : Ò V) : ĉ L :=
  if _hs : s.Nonempty then if s.card = 1 then ā L {b s} else Ļ L (b s) (∑ a ∈ s.attach, ť L b (s.erase a.val)) else 0
termination_by s.card
decreasing_by exact ᾌ a.2
@[simp] lemma pG (L : ÿ W) (b : Ò V → W) : ť L b ∅ = 0 := by rw [ť]; simp
lemma 𝔓 (L : ÿ W) (b : Ò V → W) {s} (c : s.card = 1) : ť L b s = ā L {b s} := by rw [ť, Ĺ (𝔀.mp (by omega)), Â c]
lemma 𝕁 (L : ÿ W) (b : Ò V → W) {s} (c : s.Nonempty) (f : s.card ≠ 1) :
    ť L b s = Ļ L (b s) (∑ a ∈ s, ť L b (s.erase a)) := by
  rw [ť, Ĺ c, Ã f]; exact Ć (Ļ L (b s)) (sum_attach s fun a => ť L b (s.erase a))
def 𝕮 (b : Ò V → W) (s : Ò V) : Set W := {w | ∃ t : Ò V, t.Nonempty ∧ t ⊆ s ∧ b t = w}
omit [þ V] [þ W] in
lemma Ὕ (b : Ò V → W) {s t} (a : s ⊆ t) : 𝕮 b s ⊆ 𝕮 b t := fun _ ⟨u, f, c, g⟩ => ⟨u, f, c.trans a, g⟩
omit [þ V] [þ W] in
lemma 𝕴 (b : Ò V → W) {s} (a : s.Nonempty) : b s ∈ 𝕮 b s := ⟨s, a, Ì _, rfl⟩
lemma 𝕲 (L : ÿ W) {α : Type*} (s : Ò α) (c : α → ĉ L) {t : {s : Ò W // s ∈ L}} (f : t ∈ (∑ a ∈ s, c a).support) :
    ∃ a ∈ s, t ∈ (c a).support := by
  by_contra b; push Not at b
  exact Ἰ.mp f (by rw [Ἧ]; exact 𝕕 fun a d => Finsupp.notMem_support_iff.mp (b a d))
lemma Ὰ (L : ÿ W) (b : Ò V → W) (s : Ò V) {t : {s : Ò W // s ∈ L}} (f : t ∈ (ť L b s).support) : ↑t.val ⊆ 𝕮 b s := by
  induction s using 𝔇 generalizing t with
  | _ s ih =>
    rcases 𝒪 s with rfl | i
    · simp at f
    by_cases j : s.card = 1
    · rw [𝔓 L b j, 𝕀] at f; rw [f]; exact singleton_subset_set_iff.mpr (𝕴 b i)
    · rw [𝕁 L b i j] at f; obtain ⟨u, h, _, c⟩ := 𝕯 L (b s) _ f; obtain ⟨a, g, d⟩ := 𝕲 L s _ h
      rw [c, coe_insert]; exact Set.insert_subset (𝕴 b i) ((ih (s.erase a) (𝓫 g) d).trans (Ὕ b (ņ a s)))
lemma Ᾰ (L : ÿ W) (b : Ò V → W) (s : Ò V) : ť L b s ∈ ĩ L s.card := by
  induction s using 𝔇 with
  | _ s ih =>
    rcases 𝒪 s with rfl | g
    · rw [pG]; exact 𝔰 _
    by_cases d : s.card = 1
    · rw [𝔓 L b d, d]; exact ἒ L {b s}
    · rw [𝕁 L b g d]
      have c : (∑ a ∈ s, ť L b (s.erase a)) ∈ ĩ L (s.card-1) := Submodule.sum_mem _ fun a f => by simpa only [𝓴 f] using ih _ (𝓫 f)
      simpa only [Submodule.mem_comap, ἷ g.card_pos] using Ὄ L (b s) (s.card-1) c
def ὴ (K : ÿ V) (L : ÿ W) (b : Ò V → W) : Prop := ∀ s ∈ K, ∀ t : Ò W, t.Nonempty → ↑t ⊆ 𝕮 b s → t ∈ L
def ō (K : ÿ V) (L : ÿ W) (b : Ò V → W) : ĉ K →ₗ[č] ĉ L := 𝔡 č fun s => ť L b s.val
lemma 𝒜 (K : ÿ V) (L : ÿ W) (b : Ò V → W) {s} (a : s ∈ K) : ō K L b (ā K s) = ť L b s := by simp [Ÿ K a, ō]
lemma Ῐ (K : ÿ V) (L : ÿ W) (b : Ò V → W) (f : ὴ K L b) : (Ĝ L).comp (ō K L b) = Ĝ K := Ő fun s a => by
  change Ĝ L (ō K L b (ā K s)) = Ĝ K (ā K s); rw [𝒜 K L b a, 𝒢 K a]
  by_cases c : s.card = 1
  · rw [𝔓 L b c, 𝒢 L (f s a {b s} (ἱ _) (singleton_subset_set_iff.mpr (𝕴 b ((ŧ K) a).1)))]; simp [c]
  · rw [Ã c]; exact ῶ L _ c (Ᾰ L b s)
lemma q9 (K : ÿ V) (L : ÿ W) (b : Ò V → W) (f : ὴ K L b) : (ă L).comp (ō K L b) = (ō K L b).comp (ă K) := Ő fun s g => by
  change ă L (ō K L b (ā K s)) = ō K L b (ă K (ā K s)); rw [𝒜 K L b g]
  induction s using 𝔇 with
  | _ s ih =>
    have l := ((ŧ K) g).1
    by_cases q : s.card = 1
    · obtain ⟨a, rfl⟩ := 𝔧.mp q
      rw [𝔓 L b q, Ŧ L (f _ g {b {a}} (ἱ _) (singleton_subset_set_iff.mpr (𝕴 b l))), Ŧ K g]; simp
    · have r : ō K L b (ă K (ā K s)) = ∑ a ∈ s, ť L b (s.erase a) := by
        rw [Ŧ K g, Ţ]; exact į rfl fun a _ => by
          rcases 𝒪 (s.erase a) with e | hn
          · simp [e]
          · exact 𝒜 K L b (((ŧ K) g).2 (ņ a s) hn)
      have n : ă L (ō K L b (ă K (ā K s))) = 0 := by
        have o : ă L (ō K L b (ă K (ā K s))) = ō K L b (ă K (ă K (ā K s))) := by
          rw [Ŧ K g]; simp only [Ţ]; exact į rfl fun a m => by
            rcases (s.erase a).eq_empty_or_nonempty with e | hn
            · simp [e]
            · have i := ((ŧ K) g).2 (ņ a s) hn; rw [𝒜 K L b i]; exact ih _ (𝓫 m) i
        rw [o, show ă K (ă K (ā K s)) = 0 from Ż (ὒ K) (ā K s), Ď]
      have hε : Ĝ L (ō K L b (ă K (ā K s))) = 0 := by
        have j := Ż (Ῐ K L b f) (ă K (ā K s))
        rw [İ, show Ĝ K (ă K (ā K s)) = 0 from Ż (ῃ K) (ā K s)] at j; exact j
      have c : ∀ t ∈ (ō K L b (ă K (ā K s))).support, insert (b s) t.val ∈ L := by
        rw [r]; intro t p; obtain ⟨a, m, d⟩ := 𝕲 L s _ p
        exact f s g _ (Ἦ _ _) (by rw [coe_insert]; exact Set.insert_subset (𝕴 b l) ((Ὰ L b _ d).trans (Ὕ b (ņ a s))))
      rw [𝕁 L b l q, ← r, ἁ L (b s) _ c, n, hε, Ď, ŀ, ľ, ľ]
lemma 𝕃 (K : ÿ V) (e : V ≃ V) (a : ∀ s, s ∈ K ↔ s.image e ∈ K) (s : Ò V) : ċ K K e (ā K s) = ā K (s.image e) := by
  by_cases b : s ∈ K
  · rw [Τ K K e b, ĕ, Â (ų.mpr e.injective.injOn)]
  · simp [ā, b, (a s).not.mp b]
lemma r5 (K : ÿ V) (e : V ≃ V) (f : ∀ s, s ∈ K ↔ s.image e ∈ K) (a : V) :
    (ċ K K e).comp (Ļ K a) = (Ļ K (e a)).comp (ċ K K e) := Ő fun s i => by
  change ċ K K e (Ļ K a (ā K s)) = Ļ K (e a) (ċ K K e (ā K s))
  rw [𝓈 K a i, 𝕃 K e f s, 𝓈 K (e a) ((f s).mp i)]
  by_cases c : a ∈ s
  · rw [Â c, Â (𝓿 e c), Ď]
  · have g : e a ∉ s.image e := fun h => by obtain ⟨b, l, d⟩ := ĳ.mp h; exact c (e.injective d ▸ l)
    rw [Ã c, Ã g, 𝕃 K e f, Finset.image_insert]
lemma kG (L : ÿ W) (e : V ≃ V) (d : W ≃ W) (g : ∀ s, s ∈ L ↔ s.image d ∈ L) (b : Ò V → W)
    (h : ∀ s, b (s.image e) = d (b s)) (s : Ò V) : ċ L L d (ť L b s) = ť L b (s.image e) := by
  induction s using 𝔇 with
  | _ s ih =>
    rcases 𝒪 s with rfl | l
    · simp
    have i : (s.image e).card = s.card := ų.mpr e.injective.injOn
    by_cases j : s.card = 1
    · rw [𝔓 L b j, 𝔓 L b (i.trans j), 𝕃 L d g, Finset.image_singleton, h]
    · rw [𝕁 L b l j, 𝕁 L b (l.image e) (by omega)]
      have c := Ż (r5 L d g (b s)) (∑ a ∈ s, ť L b (s.erase a)); rw [İ, İ] at c
      rw [c, Ţ, h, 𝖓 fun a _ b _ he => e.injective he]
      exact Ć (Ļ L (d (b s))) (į rfl fun a f => by rw [ih _ (𝓫 f), Ὧ e s e.injective.injOn f])
lemma rp (K : ÿ V) (L : ÿ W) (e : V ≃ V) (d : W ≃ W) (a : ∀ s, s ∈ K ↔ s.image e ∈ K)
    (c : ∀ s, s ∈ L ↔ s.image d ∈ L) (b : Ò V → W) (f : ∀ s, b (s.image e) = d (b s)) :
    (Ğ L d).comp (ō K L b) = (ō K L b).comp (Ğ K e) := by
  have h : (ċ L L d).comp (ō K L b) = (ō K L b).comp (ċ K K e) := Ő fun s g => by
    change ċ L L d (ō K L b (ā K s)) = ō K L b (ċ K K e (ā K s))
    rw [𝒜 K L b g, kG L e d c b f, 𝕃 K e a, 𝒜 K L b ((a s).mp g)]
  simp only [Ğ, Ἴ, 𝖌, 𝕓, 𝓾, h]
lemma qR (K : ÿ V) (L : ÿ W) (b : Ò V → W) (d : ℕ) : ĩ K d ≤ (ĩ L d).comap (ō K L b) :=
  Ὅ K L _ d d fun s c a => by rw [𝒜 K L b c, ← a]; exact Ᾰ L b s
lemma ᾪ (K : ÿ V) (L : ÿ W) (e : V ≃ V) (d : W ≃ W) (a : ∀ s, s ∈ K ↔ s.image e ∈ K)
    (b : ∀ s, s ∈ L ↔ s.image d ∈ L) (f : V → W) (c : ∀ s ∈ K, ∀ x ∈ s, f (e x) = d (f x)) :
    (Ğ L d).comp (ċ K L f) = (ċ K L f).comp (Ğ K e) := by
  have h : (ċ L L d).comp (ċ K L f) = (ċ K L f).comp (ċ K K e) := Ő fun s g => by
    have j : (s.image e).image f = (s.image f).image d := by simp only [𝔤]; exact ᾈ fun x i => c s g x i
    change ċ L L d (ċ K L f (ā K s)) = ċ K L f (ċ K K e (ā K s))
    rw [Τ K L f g, 𝕃 K e a, Τ K L f ((a s).mp g)]
    simp only [ĕ, j, ų.mpr e.injective.injOn, ų.mpr d.injective.injOn]
    split_ifs
    · exact 𝕃 L d b _
    · exact Ď _
  simp only [Ğ, Ἴ, 𝖌, 𝕓, 𝓾, h]

abbrev Ĭ := ℕ × Bool
def ę : Ĭ ≃ Ĭ :=
  Equiv.prodCongr (Equiv.refl ℕ) Equiv.boolNot
@[simp] lemma ᾖ (v : Ĭ) : ę v = (v.1, !v.2) := rfl
lemma ἠ : 𝓼 ę := by
  intro v
  simp
lemma rQ (v : Ĭ) : ę v ≠ v := fun a => Bool.not_ne_self v.2 (Ć 𝔨 a)
def Ý (n : ℕ) : ÿ Ĭ where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, v.1 < n) ∧ Þ 𝓑 (s : Set Ĭ)}
  isRelLowerSet_faces := by
    intro s a
    refine ⟨a.1, ?_⟩
    intro t b f
    exact ⟨f, fun v c => a.2.1 v (b c), a.2.2.mono b⟩
lemma 𝒵 (n : ℕ) (s : Ò Ĭ) (c : s ∈ Ý n) :
    s.image ę ∈ Ý n := by
  refine ⟨c.1.image _, ?_, ?_⟩
  · intro v f
    obtain ⟨w, a, rfl⟩ := ĳ.mp f
    exact c.2.1 w a
  · intro v f w a h
    obtain ⟨i, b, rfl⟩ := ĳ.mp f
    obtain ⟨j, g, rfl⟩ := ĳ.mp a
    exact Ć ę (c.2.2 b g h)
lemma 𝔖 (n : ℕ) (s : Ò Ĭ) :
    s ∈ Ý n ↔ s.image ę ∈ Ý n := by
  refine ⟨𝒵 n s, ?_⟩
  intro a
  have h := 𝒵 n _ a
  rw [𝔤] at h
  have b : ę ∘ ę = id := funext ἠ
  simpa only [b, Finset.image_id] using h
lemma fE (n : ℕ) (s : Ò Ĭ) (a : s ∈ Ý n) :
    s.image ę ≠ s := by
  intro c
  obtain ⟨v, b⟩ := a.1
  have d := c ▸ 𝓿 ę b
  exact rQ v (a.2.2 d b rfl)
lemma ὐ (n : ℕ) (s : Ò Ĭ) (a : s ∈ Ý n) : s.card ≤ n := by
  calc
    s.card = (s.image 𝓑).card := (ų.mpr a.2.2).symm
    _ ≤ (Finset.range n).card := 𝒹 (by
      intro i b
      obtain ⟨v, c, rfl⟩ := ĳ.mp b
      exact Ἥ.mpr (a.2.1 v c))
    _ = n := card_range n
lemma ᾡ (n i : ℕ) (a : i < n) (b : Bool) :
    ({(i,b)} : Ò Ĭ) ∈ Ý n := by
  refine ⟨ἱ _, ?_, ?_⟩
  · simpa using a
  · simpa only [coe_singleton] using injOn_singleton 𝓑 (i,b)
lemma rz (n i : ℕ) (j : i < n) (s : Ò Ĭ)
    (h : s ∈ Ý n) (a : ∀ v ∈ s, v.1 < i) (b : Bool) :
    insert (i,b) s ∈ Ý n := by
  refine ⟨Ἦ _ _, ?_, ?_⟩
  · intro v c
    rcases 𝓁.mp c with rfl | c
    · exact j
    · exact h.2.1 v c
  · intro v c w f g
    rcases 𝓁.mp c with rfl | c <;>
      rcases 𝓁.mp f with rfl | f
    · rfl
    · exact False.elim ((ne_of_lt (a w f)) g.symm)
    · exact False.elim ((ne_of_lt (a v c)) g)
    · exact h.2.2 c f g
variable {V W : Type*} [þ V] [þ W]
omit [þ V] in
lemma ΰ (K : ÿ V)
    (L : ÿ W) (f : V → W) (g : 𝓕 f)
    (c : ĉ K) {t : {s : Ò W // s ∈ L}}
    (h : t ∈ (ċ K L f c).support) :
    ∃ s ∈ c.support, t.val = s.val.image f := by
  obtain ⟨s, b, a⟩ := ἇ K L (ċ K L f) c h
  rw [Τ K L f s.2, ĕ,
    Â (ų.mpr g.injOn), 𝕀] at a
  exact ⟨s, b, a⟩
lemma ᾑ (K : ÿ V) (e : V ≃ V)
    (he : ∀ s, s ∈ K ↔ s.image e ∈ K) (a : 𝓼 e) :
    (Ğ K e).comp (Ğ K e) = 0 := by
  rw [ᾗ K e he]
  exact qG _ (ῧ K e he a)
lemma 𝔴 (K : ÿ V) (e : V ≃ V) (_ : ∀ s ∈ K, s.image e ∈ K) (d : ℕ) :
    ĩ K d ≤ (ĩ K d).comap (Ğ K e) := fun _ hc => (ĩ K d).add_mem hc (ἀ K K e d hc)
def Ŭ (n : ℕ) : ℕ → ĉ (Ý n)
  | 0 => ā (Ý n) {(0,false)}
  | i+1 => Ļ (Ý n) (i+1,false) (Ğ (Ý n) ę (Ŭ n i))
lemma ᾮ (n i : ℕ) {s : {s : Ò Ĭ // s ∈ Ý n}} (g : s ∈ (Ŭ n i).support) : ∀ v ∈ s.val, v.1 ≤ i := by
  induction i generalizing s with
  | zero => intro v a; rw [(𝕀 (Ý n) {(0,false)} s).mp g] at a; exact 𝔁.mp a ▸ Ń
  | succ i ih =>
    obtain ⟨t, c, _, b⟩ := 𝕯 (Ý n) (i+1,false) _ g; rw [b]; intro v a
    rcases 𝓁.mp a with rfl | a
    · exact Ń
    · rcases 𝓒.mp (𝔱 c) with c | c
      · exact (ih c v a).trans (Nat.le_succ i)
      · obtain ⟨u, f, b⟩ := ΰ (Ý n) (Ý n) ę ę.injective _ c
        obtain ⟨w, h, rfl⟩ := ĳ.mp (b ▸ a); exact (ih f w h).trans (Nat.le_succ i)
lemma m8 (n i : ℕ) : Ŭ n i ∈ ĩ (Ý n) (i+1) := by
  induction i with
  | zero => exact ἒ (Ý n) {(0,false)}
  | succ i ih => exact Ὄ (Ý n) (i+1,false) (i+1) (𝔴 (Ý n) ę (𝒵 n) (i+1) ih)
lemma Ὲ (n i : ℕ) (j : i+1 < n) {s : {s : Ò Ĭ // s ∈ Ý n}} (a : s ∈ (Ğ (Ý n) ę (Ŭ n i)).support) :
    insert (i+1,false) s.val ∈ Ý n := rz n (i+1) j s.val s.2 (fun v b => by
  rcases 𝓒.mp (𝔱 a) with a | a
  · exact ᾉ (ᾮ n i a v b)
  · obtain ⟨t, h, f⟩ := ΰ (Ý n) (Ý n) ę ę.injective _ a
    obtain ⟨w, c, rfl⟩ := ĳ.mp (f ▸ b); exact ᾉ (ᾮ n i h w c)) false
lemma ῒ (n i : ℕ) (c : i < n) : ă (Ý n) (Ğ (Ý n) ę (Ŭ n i)) = 0 := by
  induction i with
  | zero =>
    have a := Ż (Ἑ (Ý n) ę (𝒵 n)) (Ŭ n 0); rw [İ, İ] at a; rw [a]
    change Ğ (Ý n) ę (ă (Ý n) (ā (Ý n) {(0,false)})) = 0; rw [Ŧ (Ý n) (ᾡ n 0 c false)]; simp
  | succ i ih =>
    have a := Ż (Ἑ (Ý n) ę (𝒵 n)) (Ŭ n (i+1)); rw [İ, İ] at a; rw [a]
    change Ğ (Ý n) ę (ă (Ý n) (Ļ (Ý n) (i+1,false) (Ğ (Ý n) ę (Ŭ n i)))) = 0
    have b := Ż (Ὦ (Ý n) ę (𝒵 n)) (Ŭ n i); rw [İ, 𝕨] at b
    rw [ἁ (Ý n) _ _ (fun _ hs => Ὲ n i c hs), ih (by omega), b, Ď, ŀ, ľ, ľ]
    exact Ż (ᾑ (Ý n) ę (𝔖 n) ἠ) _
lemma jK (n i : ℕ) (b : i+1 < n) : ă (Ý n) (Ŭ n (i+1)) = Ğ (Ý n) ę (Ŭ n i) := by
  change ă (Ý n) (Ļ (Ý n) (i+1,false) (Ğ (Ý n) ę (Ŭ n i))) = _
  have a := Ż (Ὦ (Ý n) ę (𝒵 n)) (Ŭ n i); rw [İ, 𝕨] at a
  rw [ἁ (Ý n) _ _ (fun _ hs => Ὲ n i b hs), ῒ n i (by omega), a, Ď, ŀ, ľ, ľ]
lemma fR (n : ℕ) (a : 0 < n) : Ĝ (Ý n) (Ŭ n 0) = 1 := by rw [Ŭ, 𝒢 (Ý n) (ᾡ n 0 a false)]; simp

variable {E : Type*} [ħ E] [Ľ ℝ E]
def Ŏ (s : Ò E) : E := (s.card : ℝ)⁻¹ • ∑ x ∈ s, x
lemma ῄ {A : Set E} (f : Convex ℝ A) {s : Ò E} (c : s.Nonempty) (a : (s : Set E) ⊆ A) : Ŏ s ∈ A := by
  rw [show Ŏ s = s.centerMass (fun _ => (1 : ℝ)) id by simp [Ŏ, centerMass]]
  exact f.centerMass_mem (fun _ _ => š) (by simpa using (Nat.cast_pos.mpr c.card_pos : (0 : ℝ) < s.card)) fun _ hb => a hb
def Ě (R : ℝ) : ÿ E where
  faces := {s | s.Nonempty ∧ ∃ w : E, ‖w‖ ≤ R ∧ ∀ x ∈ s, ‖x‖ ≤ 1 ∧ ⟪w,x⟫ = 1}
  isRelLowerSet_faces := fun _ ⟨f, w, c, b⟩ => ⟨f, fun _ a g => ⟨g, w, c, fun x h => b x (a h)⟩⟩
lemma Ά {a n : ℕ} (c : 0 < a) (b : a ≤ n) : ((a : ℝ)-1) / a ≤ ((n : ℝ)-1) / n := by
  have d : (0 : ℝ) < a := by exact_mod_cast c
  have h2 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le c b
  have f : (a : ℝ) ≤ n := by exact_mod_cast b
  exact (div_le_div_iff₀ d h2).mpr (by nlinarith)
lemma 𝔶 [þ E] (R : ℝ) (s : Ò E) : s ∈ Ě R ↔ s.image (Φ E) ∈ Ě R :=
  ⟨fun ⟨c,w,a,b⟩ => ⟨c.image _, -w, by simpa using a, fun x f => by obtain ⟨y,g,rfl⟩ := ĳ.mp f; simpa using b y g⟩,
   fun ⟨c,w,a,b⟩ => ⟨image_nonempty.mp c, -w, by simpa using a, fun x f => by simpa using b (-x) (𝓿 (Φ E) f)⟩⟩
lemma ῷ (R : ℝ) : ὴ (Ě R : ÿ E) (Ě R) Ŏ := fun _ ⟨_,w,g,c⟩ _ h hts =>
  ⟨h,w,g,fun _ i => by
    obtain ⟨u,f,a,rfl⟩ := hts i
    refine ⟨by simpa only [mem_closedBall, 𝖂] using ῄ (convex_closedBall (0 : E) 1) f (fun y b => by simpa only [mem_closedBall, 𝖂] using (c y (a b)).1),?_⟩
    rw [Ŏ, Ô, inner_sum]
    simp only [į rfl (fun y b => (c y (a b)).2), 𝓓, Î, Į]
    exact À (by exact_mod_cast f.card_ne_zero)⟩
lemma q8 [þ E] (R : ℝ) (s : Ò E) (n : ℕ) (h : s.card ≤ n) (D : ℝ) (p : 0 ≤ D)
    (k : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) {t : {s : Ò E // s ∈ Ě R}} (m : t ∈ (ť (Ě R) Ŏ s).support) :
    ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ ((n : ℝ)-1) / n * D := by
  have B {u : Ò E} {x : E} (a : x ∈ u) (G : ∀ y ∈ u, ∀ z ∈ u, dist y z ≤ D) :
      dist (Ŏ u) x ≤ ((u.card : ℝ)-1) / u.card * D := by
    have b : u.Nonempty := ⟨x,a⟩; have c : (0 : ℝ) < u.card := by exact_mod_cast b.card_pos
    have H : Ŏ u - x = (u.card : ℝ)⁻¹ • ∑ y ∈ u, (y - x) := by
      rw [Ἶ, 𝓓, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, ů, À (by exact_mod_cast b.card_ne_zero), Ĵ]; rfl
    rw [𝖔, H, Ś, Ι, 𝒳 (𝒯.mpr c.le), show (∑ y ∈ u, (y - x)) = ∑ y ∈ u.erase x, (y - x) by rw [← sum_erase_add _ _ a]; simp]
    calc (u.card : ℝ)⁻¹ * ‖∑ y ∈ u.erase x, (y - x)‖
        ≤ (u.card : ℝ)⁻¹ * ∑ y ∈ u.erase x, ‖y - x‖ := 𝔭 (norm_sum_le _ _) (𝒯.mpr c.le)
      _ ≤ (u.card : ℝ)⁻¹ * ∑ y ∈ u.erase x, D := 𝔭 (Ἤ fun y g => by simpa only [𝖔] using G y (𝔅 g) x a) (𝒯.mpr c.le)
      _ = ((u.card : ℝ)-1) / u.card * D := by rw [𝓓, Î, 𝓴 a, Nat.cast_sub b.card_pos, Nat.cast_one]; ring
  induction s using 𝔇 generalizing t with
  | _ s ih =>
    rcases 𝒪 s with rfl | o
    · simp at m
    have b : 0 ≤ ((n : ℝ)-1) / n := div_nonneg (by have : (1 : ℝ) ≤ n := (by exact_mod_cast le_trans o.card_pos h); linarith) (by positivity)
    by_cases A : s.card = 1
    · rw [𝔓 _ _ A, 𝕀] at m; intro x i y l; rw [m, 𝔁] at i l; subst x; subst y; simpa only [dist_self] using Ź b p
    · rw [𝕁 _ _ o A] at m; obtain ⟨u,q,_,f⟩ := 𝕯 _ (Ŏ s) _ m; obtain ⟨a,z,g⟩ := 𝕲 _ s _ q
      have c := ih (s.erase a) (𝓫 z) (le_trans (𝒹 (ņ a s)) h) (fun x i y l => k x (𝔅 i) y (𝔅 l)) g
      have d := (Ὰ _ Ŏ _ g).trans (Ὕ Ŏ (ņ a s))
      have e (x : E) (i : x ∈ u.val) : dist (Ŏ s) x ≤ ((n : ℝ)-1) / n * D := by
        obtain ⟨v,r,j,rfl⟩ := d i
        exact ((mem_closedBall').mp (ῄ (convex_closedBall (Ŏ s) (((s.card : ℝ)-1) / s.card * D)) r
          fun y C => (mem_closedBall').mpr (B (j C) k))).trans (𝖕 (Ά o.card_pos h) p)
      intro x i y l; rw [f, 𝓁] at i l
      rcases i with rfl | i <;> rcases l with rfl | l
      · simpa only [dist_self] using Ź b p
      · exact e y l
      · rw [dist_comm]; exact e x i
      · exact c x i y l
def 𝓋 (n : ℕ) (v : Ĭ) : Ð n := if h : v.1 < n then (if v.2 then (-1:ℝ) else 1) • 𝔠 ⟨v.1,h⟩ 1 else 0
lemma Ὶ (n : ℕ) (s : Ò Ĭ) (c : s ∈ Ý n) : s.image (𝓋 n) ∈ Ě (n:ℝ) := by
  have d (v : Ĭ) (a : v.1 < n) : ‖𝓋 n v‖ = 1 := by simp only [𝓋, Ĺ a, Ś, PiLp.norm_single]; cases v.2 <;> norm_num
  refine ⟨c.1.image _, ∑ v ∈ s, 𝓋 n v, (norm_sum_le _ _).trans (by
    simp only [į rfl fun v b => d v (c.2.1 v b), 𝓓, Î, Į]; exact_mod_cast ὐ n s c), fun x g => ?_⟩
  obtain ⟨v,b,rfl⟩ := ĳ.mp g
  refine ⟨(d v (c.2.1 v b)).le, ?_⟩
  rw [sum_inner, 𝓀 v (fun w h f => by
    have j : w.1 ≠ v.1 := fun he => f (c.2.2 h b he)
    unfold 𝓋; split_ifs <;> simp_all [EuclideanSpace.inner_single_left]) (fun i => (i b).elim), Œ, d v (c.2.1 v b)]
  norm_num
def ŵ [þ E] (R : ℝ) : ℕ → ĉ (Ě R : ÿ E) →ₗ[č] ĉ (Ě R : ÿ E)
  | 0 => ö
  | r+1 => (ō (Ě R) (Ě R) Ŏ).comp (ŵ R r)
lemma ῌ [þ E] (R : ℝ) (r d : ℕ) : ĩ (Ě R : ÿ E) d ≤ (ĩ (Ě R) d).comap (ŵ R r) := by
  induction r with
  | zero => exact fun _ a => a
  | succ r ih => rw [ŵ, Submodule.comap_comp]; exact ih.trans (Submodule.comap_mono (qR (Ě R : ÿ E) (Ě R) Ŏ d))
def ᾓ {m : ℕ} [NeZero m] (g : Fin m → ℝ) : Fin m := (exists_max_image Υ g Ἣ).choose
lemma ᾔ {m : ℕ} [NeZero m] (g : Fin m → ℝ) (i : Fin m) : g i ≤ g (ᾓ g) := (exists_max_image Υ g Ἣ).choose_spec.2 i (Ω _)
def ţ {m : ℕ} [NeZero m] (y : Ð m) : Fin m := ᾓ fun i => |y i|
lemma Ὂ {m : ℕ} [NeZero m] (y : Ð m) (b : ‖y‖ = 1) : (1:ℝ) / m ≤ |y (ţ y)| := by
  have h : ‖y‖ ≤ ∑ i, |y i| := by
    have a : y = ∑ i, 𝔠 i (y i) := by ext i; simp
    calc ‖y‖ = ‖∑ i, 𝔠 i (y i)‖ := Ć norm a
      _ ≤ ∑ i, ‖𝔠 i (y i)‖ := norm_sum_le _ _
      _ = ∑ i, |y i| := by simp
  rw [b] at h
  have a : ∑ i : Fin m, |y i| ≤ (m:ℝ) * |y (ţ y)| :=
    (Ἤ fun i _ => ᾔ (fun j => |y j|) i).trans (by simp [ţ])
  exact (div_le_iff₀ (by exact_mod_cast 𝒲 m)).mpr (by nlinarith)
def Ģ {m : ℕ} [NeZero m] (y : Ð m) : Ĭ := ((ţ y).val, decide (y (ţ y) < 0))
lemma ῗ {m : ℕ} [NeZero m] (y : Ð m) : (Ģ y).1 < m := (ţ y).isLt
lemma ὑ {m : ℕ} [NeZero m] (y : Ð m) (c : ‖y‖ = 1) : Ģ (-y) = ę (Ģ y) := by
  have d : ţ (-y) = ţ y := by unfold ţ; congr 1; ext i; simp
  have a : y (ţ y) ≠ 0 := fun b => by have := Ὂ y c; have : (0:ℝ) < (1:ℝ)/m := 𝒱 𝓨 (by exact_mod_cast 𝒲 m); rw [b, abs_zero] at *; linarith
  refine Prod.ext (by simp only [Ģ, d, ᾖ]) ?_
  simp only [Ģ, d, ᾖ, PiLp.neg_apply]
  by_cases h : y (ţ y) < 0
  · simp [h, show ¬ -y (ţ y) < 0 by linarith]
  · simp [h, show -y (ţ y) < 0 by rcases lt_or_gt_of_ne a with hn | hp <;> linarith]
lemma 𝕺 {m : ℕ} [NeZero m] (y z : Ð m) (l : ‖y‖ = 1) (j : ‖z‖ = 1) (n : dist y z < (1:ℝ)/m) (i : (Ģ y).1 = (Ģ z).1) :
    Ģ y = Ģ z := by
  have h := ä i; have a : |y (ţ y) - z (ţ y)| ≤ dist y z := by simpa only [Real.dist_eq] using PiLp.dist_apply_le y z (ţ y)
  have b := Ὂ y l; have c := Ὂ z j; rw [← h] at c
  refine Prod.ext i ?_; change decide (y (ţ y) < 0) = decide (z (ţ z) < 0); rw [← h]; congr 1; apply propext
  constructor
  · intro g; by_contra f; have := Ű f; rw [abs_of_neg g] at b; rw [abs_of_nonpos (by linarith)] at a; linarith
  · intro f; by_contra g; have := Ű g; rw [abs_of_neg f] at c; rw [𝒳 (by linarith)] at a; linarith
def ŗ (n r : ℕ) : ĉ (Ý n) →ₗ[č] ĉ (Ě (n:ℝ) : ÿ (Ð n)) := (ŵ (n:ℝ) r).comp (ċ (Ý n) (Ě (n:ℝ)) (𝓋 n))
lemma ῤ (n r : ℕ) : (ă (Ě (n:ℝ))).comp (ŗ n r) = (ŗ n r).comp (ă (Ý n)) := by
  have a : (ă (Ě (n:ℝ) : ÿ (Ð n))).comp (ŵ (n:ℝ) r) = (ŵ (n:ℝ) r).comp (ă (Ě (n:ℝ))) := by
    induction r with
    | zero => simp only [ŵ, 𝓾, 𝕓]
    | succ r ih => rw [ŵ, ← ś, q9 _ _ _ (ῷ (n:ℝ)), ś, ih, ← ś]
  rw [ŗ, ← ś, a, ś, ᾩ _ _ _ (Ὶ n), ← ś]
lemma eQ (n r : ℕ) : (Ĝ (Ě (n:ℝ))).comp (ŗ n r) = Ĝ (Ý n) := by
  have a : (Ĝ (Ě (n:ℝ) : ÿ (Ð n))).comp (ŵ (n:ℝ) r) = Ĝ (Ě (n:ℝ)) := by
    induction r with
    | zero => simp only [ŵ, 𝓾]
    | succ r ih => rw [ŵ, ← ś, Ῐ _ _ _ (ῷ (n:ℝ)), ih]
  rw [ŗ, ← ś, a, Ή _ _ _ (Ὶ n)]
lemma m7 (n r : ℕ) : (Ğ (Ě (n:ℝ)) (Φ _)).comp (ŗ n r) = (ŗ n r).comp (Ğ (Ý n) ę) := by
  have a (s : Ò (Ð n)) : Ŏ (s.image (Φ (Ð n))) = Φ (Ð n) (Ŏ s) := by
    change Ŏ (s.image Neg.neg) = -Ŏ s
    rw [Ŏ, ų.mpr neg_injective.injOn, 𝖓 neg_injective.injOn, sum_neg_distrib, smul_neg, Ŏ]
  have c : (Ğ (Ě (n:ℝ) : ÿ (Ð n)) (Φ _)).comp (ŵ (n:ℝ) r) = (ŵ (n:ℝ) r).comp (Ğ (Ě (n:ℝ)) (Φ _)) := by
    induction r with
    | zero => simp only [ŵ, 𝓾, 𝕓]
    | succ r ih => rw [ŵ, ← ś, rp _ _ (Φ _) (Φ _) (𝔶 (n:ℝ)) (𝔶 (n:ℝ)) Ŏ a, ś, ih, ← ś]
  have d : (Ğ (Ě (n:ℝ)) (Φ _)).comp (ċ (Ý n) (Ě (n:ℝ)) (𝓋 n)) = (ċ (Ý n) (Ě (n:ℝ)) (𝓋 n)).comp (Ğ (Ý n) ę) :=
    ᾪ _ _ ę (Φ _) (𝔖 n) (𝔶 (n:ℝ)) _ fun _ _ ⟨i,b⟩ _ => by by_cases f : i < n <;> cases b <;> simp [𝓋, f]
  rw [ŗ, ← ś, c, ś, d, ← ś]
lemma Ί (n r d : ℕ) : ĩ (Ý n) d ≤ (ĩ (Ě (n:ℝ)) d).comap (ŗ n r) := fun _ a => ῌ (E := Ð n) (n:ℝ) r d (ἀ _ _ _ d a)
lemma Ύ (n r : ℕ) {s : Ò Ĭ} (a : s ∈ Ý n) {t : {s : Ò (Ð n) // s ∈ Ě (n:ℝ)}}
    (b : t ∈ (ŗ n r (ā (Ý n) s)).support) : ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ (((n:ℝ)-1)/n)^r * 2 := by
  let D := ċ (Ý n) (Ě (n:ℝ)) (𝓋 n) (ā (Ý n) s)
  have i : D ∈ ĩ (Ě (n:ℝ)) s.card := ἀ _ _ _ s.card (ῐ _ a)
  have h (g : ℕ) {u : {s : Ò (Ð n) // s ∈ Ě (n:ℝ)}} (o : u ∈ (ŵ (n:ℝ) g D).support) :
      ∀ x ∈ u.val, ∀ y ∈ u.val, dist x y ≤ (((s.card:ℝ)-1)/s.card)^g * 2 := by
    induction g generalizing u with
    | zero =>
      intro x B y A; simp only [pow_zero, 𝔪]
      exact (dist_le_norm_add_norm x y).trans (by obtain ⟨_,_,_,q⟩ := u.2; linarith [(q x B).1, (q y A).1])
    | succ g z =>
      rw [ŵ, İ] at o; obtain ⟨v,m,p⟩ := ἇ _ _ _ _ o; rw [𝒜 _ _ _ v.2] at p
      have c : v.val.card = s.card := ῌ (n:ℝ) g s.card i m
      have d : 0 ≤ ((s.card:ℝ)-1)/s.card := div_nonneg (by have : (1:ℝ) ≤ s.card := (by exact_mod_cast c ▸ v.2.1.card_pos); linarith) (by positivity)
      simpa only [pow_succ', 𝔃] using q8 (n:ℝ) v.val s.card c.le ((((s.card:ℝ)-1)/s.card)^g * 2) (Ź (pow_nonneg d _) (by norm_num)) (z m) p
  have f : 0 < s.card := a.1.card_pos
  have C : 0 ≤ ((s.card:ℝ)-1)/s.card := div_nonneg (by have : (1:ℝ) ≤ s.card := (by exact_mod_cast f); linarith) (by positivity)
  exact fun x l y j => (h r b x l y j).trans (𝖕 (pow_le_pow_left₀ C (Ά f (ὐ n s a)) r) (by norm_num))
def Ą (n : ℕ) : Set (Ð n) :=
  {x | (1:ℝ)/n ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
lemma Ἂ (n : ℕ) : Η (Ą n) := by
  apply (isCompact_closedBall (0 : Ð n) 1).of_isClosed_subset
  · exact (Û Ĉ 𝔈).inter
      (Û 𝔈 Ĉ)
  · intro x a
    simpa only [mem_closedBall, 𝖂] using a.2
lemma 𝓸 (n : ℕ) (g : 0 < n)
    {s} (f : s ∈ Ě (n:ℝ))
    {x} (b : x ∈ s) : x ∈ Ą n := by
  obtain ⟨_,w,c,a⟩ := f
  refine ⟨?_,(a x b).1⟩
  apply (div_le_iff₀ (by exact_mod_cast g)).mpr
  have h := real_inner_le_norm w x
  rw [(a x b).2] at h
  calc
    1 ≤ ‖w‖ * ‖x‖ := h
    _ ≤ (n:ℝ) * ‖x‖ := 𝖕 c (𝓃 x)
    _ = ‖x‖ * (n:ℝ) := 𝓪 _ _
def Č {E : Type*} [ħ E] [𝔞 ℝ E] (x : E) : E :=
  ‖x‖⁻¹ • x
lemma Ŗ {E : Type*} [ħ E] [𝔞 ℝ E]
    {x : E} (a : x ≠ 0) : ‖Č x‖ = 1 := by
  rw [Č, Ś, Ι, 𝒳 (𝒯.mpr (𝓃 _)),
    À (Ų.mpr a)]
lemma 𝕳 {E : Type*} [ħ E] [𝔞 ℝ E] (x : E) :
    Č (-x) = -Č x := by simp [Č]
lemma 𝓠 {E : Type*} [ħ E] [𝔞 ℝ E]
    {S : Set E} (a : ∀ x ∈ S, x ≠ 0) : Đ Č S := (𝔈.continuousOn.inv₀ (fun x b => Ų.mpr (a x b))).smul
    Ŝ.continuousOn
section
def Ħ (n : ℕ) : ĉ (Ý n) := Ğ (Ý n) ę (Ŭ n (n-1))
lemma Ἒ (n : ℕ) (a : 0 < n) : ă (Ý n) (Ħ n) = 0 := ῒ n (n-1) (by omega)
lemma 𝕷 (n : ℕ) (a : 0 < n) : Ħ n ∈ ĩ (Ý n) n :=
  Submodule.mem_comap.mp (by simpa only [ἷ (by omega : 1 ≤ n)] using 𝔴 (Ý n) ę (𝒵 n) (n-1+1) (m8 n (n-1)))
lemma 𝔵 (n : ℕ) : 𝔟 (Ğ (Ý n) ę) ≤ Ř (Ğ (Ý n) ę) := by
  rw [ᾗ _ _ (𝔖 n)]; exact j8 _ (ῧ _ _ (𝔖 n) ἠ) (ps _ _ (𝔖 n) (fE n))
def ň (n : ℕ) : ℕ → {φ : ĉ (Ý n) →ₗ[č] č // φ.comp (Ğ (Ý n) ę) = 0 ∧ φ.comp (ă (Ý n)) = 0}
  | 0 => ⟨Ĝ (Ý n),Ὦ _ _ (𝒵 n),ῃ _⟩
  | k+1 =>
    let φ := ň n k
    ⟨(Classical.choose (Ἔ _ (𝔵 n) φ.1 φ.2.1)).comp (ă (Ý n)),
      by rw [ś,Ἑ _ _ (𝒵 n),← ś,Classical.choose_spec (Ἔ _ (𝔵 n) φ.1 φ.2.1),φ.2.2],
      by rw [ś,ὒ,LinearMap.comp_zero]⟩
def 𝓶 (n k : ℕ) : ĉ (Ý n) →ₗ[č] č := Classical.choose (Ἔ _ (𝔵 n) (ň n k).1 (ň n k).2.1)
lemma 𝔾 (n k : ℕ) (c : ĉ (Ý n)) : 𝓶 n k (Ğ (Ý n) ę c) = (ň n k).1 c :=
  Ż (Classical.choose_spec (Ἔ _ (𝔵 n) (ň n k).1 (ň n k).2.1)) c
lemma ὼ (n : ℕ) (a : 0 < n) : 𝓶 n (n-1) (Ħ n) = 1 := by
  have c : ∀ k < n, (ň n k).1 (Ŭ n k) = 1 := by
    intro k; induction k with
    | zero => intro _; exact fR n a
    | succ k ih => intro b; change 𝓶 n k (ă (Ý n) (Ŭ n (k+1))) = 1; rw [jK n k b,𝔾]; exact ih (by omega)
  exact (𝔾 n (n-1) _).trans (c (n-1) (by omega))
lemma jw (n : ℕ) (d : 0 < n) (T : ĉ (Ý n) →ₗ[č] ĉ (Ý n))
    (j : (ă (Ý n)).comp T = T.comp (ă (Ý n)))
    (f : (Ğ (Ý n) ę).comp T = T.comp (Ğ (Ý n) ę))
    (i : (Ĝ (Ý n)).comp T = Ĝ (Ý n)) : 𝓶 n (n-1) (T (Ħ n)) = 1 := by
  have g : ∀ k (c : ĉ (Ý n)), Ğ (Ý n) ę c = 0 → ă (Ý n) c = 0 → 𝓶 n k (T c) = 𝓶 n k c := by
    intro k; induction k with
    | zero =>
      intro c b _; obtain ⟨x,a⟩ := 𝔵 n b
      rw [← a,← İ T _,← f,İ,𝔾,𝔾]; exact Ż i x
    | succ k ih =>
      intro c b h; obtain ⟨x,a⟩ := 𝔵 n b
      rw [← a,← İ T _,← f,İ,𝔾,𝔾]
      change 𝓶 n k (ă (Ý n) (T x)) = 𝓶 n k (ă (Ý n) x)
      rw [← İ _ T,j,İ]
      exact ih _ (by rw [← İ _ (ă _),← Ἑ _ _ (𝒵 n),İ,a,h]) (by rw [← İ,ὒ (Ý n),𝕨])
  rw [g (n-1) (Ħ n) (by rw [Ħ,← İ,ᾑ (Ý n) ę (𝔖 n) ἠ,𝕨]) (Ἒ n d),ὼ n d]
end

lemma ἂ {V : Type*} [þ V] (K : ÿ V) (s : Ò V) (t : {t : Ò V // t ∈ K}) :
    ā K s t = if s = t.val then 1 else 0 := by
  by_cases a : s ∈ K
  · rw [Ÿ K a]; simp only [Finsupp.single_apply]; congr 1; exact propext ἰ
  · simp [ā, a, show s ≠ t.val from fun h => a (h ▸ t.2)]
def ĭ (n : ℕ) (b : Fin n → Bool) : Ò Ĭ := Finset.univ.image fun i : Fin n => (i.val,b i)
lemma ο (n : ℕ) (b : Fin n → Bool) (v : Ĭ) : v ∈ ĭ n b ↔ ∃ i : Fin n, v = (i.val,b i) := by
  simp only [ĭ, ĳ, Ω, true_and]; exact exists_congr fun _ => eq_comm
lemma ᾱ (n : ℕ) (b : Fin n → Bool) : (ĭ n b).card = n := by
  rw [ĭ, ų.mpr (fun _ _ _ _ a => ä (Ć 𝓑 a)), 𝔦, 𝒽]
lemma Ŕ (n : ℕ) (h : 0 < n) (b : Fin n → Bool) : ĭ n b ∈ Ý n :=
  ⟨𝔀.mp (by rw [ᾱ]; exact h), fun v c => by obtain ⟨i,rfl⟩ := (ο n b v).mp c; exact i.isLt,
   fun v c w f g => by obtain ⟨i,rfl⟩ := (ο n b v).mp c; obtain ⟨j,rfl⟩ := (ο n b w).mp f; rw [ä g]⟩
lemma ά (n : ℕ) (s : Ò Ĭ) (h : s ∈ Ý n) (d : s.card = n) : ∃ b : Fin n → Bool, s = ĭ n b := by
  have a : s.image 𝓑 = Finset.range n := 𝓽 (fun _ m => by obtain ⟨v,j,rfl⟩ := ĳ.mp m; exact Ἥ.mpr (h.2.1 v j)) (by rw [ų.mpr h.2.2, card_range, d])
  have c (i : Fin n) : ∃ v ∈ s, v.1 = i.val := ĳ.mp (a ▸ Ἥ.mpr i.isLt)
  choose v j f using c
  refine ⟨fun i => (v i).2, Finset.ext fun w => ⟨fun g => ?_, fun g => ?_⟩⟩
  · let i : Fin n := ⟨w.1,h.2.1 w g⟩; have l := h.2.2 g (j i) (f i).symm; exact (ο n _ w).mpr ⟨i, Prod.ext rfl (by rw [l])⟩
  · obtain ⟨i,rfl⟩ := (ο n _ w).mp g; rw [show (i.val,(v i).2) = v i from Prod.ext (f i).symm rfl]; exact j i
lemma ῦ (n : ℕ) (a : 1 < n) (c : ĉ (Ý n)) (f : c ∈ ĩ (Ý n) n) (g : ă (Ý n) c = 0) (b d : Fin n → Bool) :
    c ⟨ĭ n b,Ŕ n (by omega) b⟩ = c ⟨ĭ n d,Ŕ n (by omega) d⟩ := by
  have z (b : Fin n → Bool) (i : Fin n) :
      c ⟨ĭ n b,Ŕ n (by omega) b⟩ = c ⟨ĭ n (ç b i (!b i)),Ŕ n (by omega) _⟩ := by
    let q := ç b i (!b i)
    let p := (ĭ n b).erase (i.val,b i)
    have 𝓅 : p.card = n - 1 := by rw [𝓴 ((ο n b _).mpr ⟨i,rfl⟩), ᾱ]
    have N : p ∈ Ý n := ((Ý n).isRelLowerSet_faces (Ŕ n (by omega) b)).2 (ņ _ _) (𝔀.mp (by omega))
    let r : {s : Ò Ĭ // s ∈ Ý n} := ⟨p, N⟩
    let 𝓛 : {s : Ò Ĭ // s ∈ Ý n} := ⟨ĭ n b, Ŕ n (by omega) b⟩
    let C : {s : Ò Ĭ // s ∈ Ý n} := ⟨ĭ n q, Ŕ n (by omega) q⟩
    have S {u : Ò Ĭ} (H : u ∈ Ý n) (U : p.card + 1 = u.card) : ă (Ý n) (ā (Ý n) u) r = if p ⊆ u then 1 else 0 := by
      rw [Ŧ (Ý n) H, Ἧ]; simp_rw [ἂ]
      by_cases o : p ⊆ u
      · rw [Â o]; obtain ⟨x,G,rfl⟩ := exists_eq_insert_iff.mpr ⟨o,U⟩
        rw [sum_insert G, erase_insert G, Â rfl]
        rw [𝕕 fun y Z => Ã fun A : (insert x p).erase y = p => G (A ▸ Ψ.mpr ⟨fun he => G (he ▸ Z), mem_insert_self _ _⟩), ľ]
      · rw [Ã o]; exact 𝕕 fun x _ => Ã fun A : u.erase x = p => o (A ▸ ņ x u)
    have M : 𝓕 (ĭ n) := fun 𝓍 𝒜 t => funext fun j => by
      obtain ⟨k,B⟩ := (ο n 𝒜 _).mp (t ▸ (ο n 𝓍 _).mpr ⟨j,rfl⟩)
      simpa only [← ä (Ć 𝓑 B)] using Ć 𝔨 B
    have L (e : Fin n → Bool) : p ⊆ ĭ n e ↔ e = b ∨ e = q := by
      have R : p ⊆ ĭ n e ↔ ∀ j : Fin n, j ≠ i → e j = b j :=
        ⟨fun h j l => by
          obtain ⟨k,B⟩ := (ο n e _).mp (h (Ψ.mpr ⟨fun he => l (ä (Ć 𝓑 he)), (ο n b _).mpr ⟨j,rfl⟩⟩))
          simpa only [← ä (Ć 𝓑 B)] using (Ć 𝔨 B).symm,
         fun h v F => by
          obtain ⟨J,I⟩ := Ψ.mp F; obtain ⟨j,rfl⟩ := (ο n b _).mp I
          exact (ο n e _).mpr ⟨j, by rw [h j fun he => J (he ▸ rfl)]⟩⟩
      rw [R]; constructor
      · intro h; by_cases A : e i = b i
        · exact Or.inl (funext fun j => if l : j = i then l ▸ A else h j l)
        · have ħ : e i = !b i := by cases t : e i <;> cases h2 : b i <;> simp_all
          exact Or.inr (funext fun j => if l : j = i then by subst j; simpa [q] using ħ else by simpa [q, l] using h j l)
      · rintro (rfl | rfl) j l
        · rfl
        · simp [q, l]
    have D : ă (Ý n) c r = c 𝓛 + c C := by
      change ((𝔢 r).comp (ă (Ý n))) c = ((𝔢 𝓛 + 𝔢 C : ĉ (Ý n) →ₗ[č] č)) c
      apply 𝕊; intro u H
      have he : u.val.card = n := by by_contra t; exact Ἰ.mp H ((Ä č c).mp f u t)
      obtain ⟨e,T⟩ := ά n u.val u.2 he
      simp only [İ, Finsupp.lapply_apply, LinearMap.add_apply]
      rw [S u.2 (by omega), ἂ, ἂ]
      change (if p ⊆ u.val then (1:č) else 0) = (if u.val = ĭ n b then 1 else 0) + (if u.val = ĭ n q then 1 else 0)
      rw [T]; simp only [L, M.eq_iff]
      have Ľ : q ≠ b := fun t => by have := congrFun t i; simp [q] at this
      by_cases Y : e = b <;> by_cases 𝖛 : e = q <;> simp_all
    rw [g, ἲ] at D
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left D.symm
  suffices hs : ∀ (s : Ò (Fin n)) (b d : Fin n → Bool), (∀ i ∉ s, b i = d i) →
      c ⟨ĭ n b,Ŕ n (by omega) b⟩ = c ⟨ĭ n d,Ŕ n (by omega) d⟩ from hs Υ b d (by simp)
  intro s; induction s using Finset.induction_on with
  | empty => intro b d h; rw [show b = d from funext fun i => h i (by simp)]
  | @insert i s _ ih =>
    intro b d h; let e := ç b i (d i)
    have þ : ∀ j ∉ s, e j = d j := fun j m => if l : j = i then by subst j; simp [e] else by simpa [e, l] using h j (by simp [m, l])
    have Ā : c ⟨ĭ n b,Ŕ n (by omega) b⟩ = c ⟨ĭ n e,Ŕ n (by omega) e⟩ := by
      by_cases Y : b i = d i
      · rw [show b = e from funext fun j => if l : j = i then by subst j; simpa [e] using Y else by simp [e, l]]
      · have ć : d i = !b i := by cases t : b i <;> cases h2 : d i <;> simp_all
        rw [show e = ç b i (!b i) by simp only [e, ć]]; exact z b i
    exact Ā.trans (ih e d þ)
lemma ἓ (n : ℕ) (j : 1 < n) (b : Fin n → Bool) : Ħ n ⟨ĭ n b,Ŕ n (by omega) b⟩ = 1 := by
  have a : Ħ n ≠ 0 := fun h => zero_ne_one (by have g := ὼ n (by omega); rwa [h, Ď] at g)
  obtain ⟨s,i⟩ : ∃ s, Ħ n s ≠ 0 := by by_contra h; push Not at h; exact a (Ü h)
  have c : s.val.card = n := by by_contra f; exact i ((Ä č _).mp (𝕷 n (by omega)) s f)
  obtain ⟨d,g⟩ := ά n s.val s.2 c
  rw [show s = ⟨ĭ n d,Ŕ n (by omega) d⟩ from 𝒻 g] at i
  rw [ῦ n j (Ħ n) (𝕷 n (by omega)) (Ἒ n (by omega)) b d]
  exact ((by decide : ∀ x : č, x = 0 ∨ x = 1) _).resolve_left i
lemma ᾨ (n : ℕ) (h : 1 < n) (c : ĉ (Ý n)) (g : c ∈ ĩ (Ý n) n) (i : ă (Ý n) c = 0) (b : Fin n → Bool) :
    c = c ⟨ĭ n b,Ŕ n (by omega) b⟩ • Ħ n := Ü fun s => by
  rw [Finsupp.smul_apply, ġ]
  by_cases j : s.val.card = n
  · obtain ⟨d,f⟩ := ά n s.val s.2 j
    rw [show s = ⟨ĭ n d,Ŕ n (by omega) d⟩ from 𝒻 f, ἓ n h d, Į]; exact ῦ n h c g i d b
  · rw [show c s = 0 by by_contra a; exact j (by by_contra l; exact a ((Ä č c).mp g s l)),
      show Ħ n s = 0 by by_contra a; exact j (by by_contra l; exact a ((Ä č _).mp (𝕷 n (by omega)) s l)), Ç]
section
variable {V W : Type*} [þ V] [þ W]
omit [þ V] in
lemma Ἆ (L : ÿ W) (f : V → W) (s : Ò V) {t : {t : Ò W // t ∈ L}}
    (a : t ∈ (ĕ L f s).support) : t.val = s.image f := by
  unfold ĕ at a; split_ifs at a
  · exact (𝕀 L _ t).mp a
  · simp at a
def ŉ (L : ÿ W) (f g : V → W) (s : Ò V) : ĉ L :=
  if hs : s.Nonempty then
    Ļ L (f hs.choose) (ĕ L f s + ĕ L g s + ∑ a ∈ s.attach, ŉ L f g (s.erase a.val))
  else 0
termination_by s.card
decreasing_by exact ᾌ a.2
lemma ῲ (L : ÿ W) (f g : V → W) {s} (b : s.Nonempty) :
    ŉ L f g s = Ļ L (f b.choose) (ĕ L f s + ĕ L g s + ∑ a ∈ s, ŉ L f g (s.erase a)) := by
  rw [ŉ, Ĺ b]
  exact Ć (fun z => Ļ L (f b.choose) (ĕ L f s + ĕ L g s + z)) (sum_attach s fun a => ŉ L f g (s.erase a))
lemma 𝔗 (L : ÿ W) (f g : V → W) (s : Ò V) :
    ŉ L f g s ∈ ĩ L (s.card+1) ∧ ∀ t ∈ (ŉ L f g s).support, t.val ⊆ s.image f ∪ s.image g := by
  have n (h : V → W) (u : Ò V) : ĕ L h u ∈ ĩ L u.card := by
    unfold ĕ; split_ifs with c
    · rw [← c]; exact ἒ L _
    · exact 𝔰 _
  induction s using 𝔇 with
  | _ s m =>
    rcases 𝒪 s with rfl | d
    · exact ⟨by simp [ŉ],by simp [ŉ]⟩
    rw [ῲ L f g d]
    refine ⟨Ὄ L _ s.card (Submodule.add_mem _ (Submodule.add_mem _ (n f s) (n g s))
      (Submodule.sum_mem _ fun a b => by simpa only [𝓴 b,ἷ d.card_pos] using (m _ (𝓫 b)).1)),fun t j => ?_⟩
    obtain ⟨u,h,_,c⟩ := 𝕯 L _ _ j; rw [c]
    apply ἴ (mem_union_left _ (𝓿 f d.choose_spec))
    rcases 𝓒.mp (𝔱 h) with h | h
    · rcases 𝓒.mp (𝔱 h) with h | h
      · rw [Ἆ L f s h]; exact 𝕘
      · rw [Ἆ L g s h]; exact Ἷ
    · obtain ⟨a,l,i⟩ := 𝕲 L s _ h
      exact ((m _ (𝓫 l)).2 _ i).trans (á (𝔣 (ņ a s)) (𝔣 (ņ a s)))
lemma np (L : ÿ W) (f g : V → W) {s} (j : s.image f ∪ s.image g ∈ L) :
    ă L (ŉ L f g s) = ĕ L f s + ĕ L g s + ∑ a ∈ s, ŉ L f g (s.erase a) := by
  have x (h : V → W) {u : Ò V} (A : u.image h ∈ L) : ă L (ĕ L h u) = ∑ a ∈ u, ĕ L h (u.erase a) := by
    by_cases v : Þ h u
    · rw [ĕ,Â (ų.mpr v),Ŧ L A,𝖓 v]
      exact į rfl fun a c => by rw [ĕ,Â (ų.mpr (v.mono (ņ a u))),Ὧ h u v c]
    · rw [ĕ,Ã (mt ų.mp v),Ď,Ό L h u v]
  have y (h : V → W) {u : Ò V} (A : u.image h ∈ L) : Ĝ L (ĕ L h u) = if u.card = 1 then 1 else 0 := by
    by_cases v : (u.image h).card = u.card
    · rw [ĕ,Â v,𝒢 L A,v]
    · have c : u.card ≠ 1 := fun e => by obtain ⟨a,rfl⟩ := 𝔧.mp e; simp at v
      simp [ĕ,v,c]
  induction s using 𝔇 with
  | _ s ih =>
    have i : s.Nonempty := by
      by_contra h; have n := Finset.not_nonempty_iff_eq_empty.mp h
      simpa using ((ŧ L) (by simpa [n] using j : (∅ : Ò W) ∈ L)).1
    have o := ((ŧ L) j).2 𝕘 (i.image f)
    have q := ((ŧ L) j).2 Ἷ (i.image g)
    have r : f i.choose ∈ s.image f ∪ s.image g := mem_union_left _ (𝓿 f i.choose_spec)
    let z := ĕ L f s + ĕ L g s + ∑ a ∈ s, ŉ L f g (s.erase a)
    have u (a : V) (p : a ∈ s) : ă L (ŉ L f g (s.erase a)) =
        ĕ L f (s.erase a) + ĕ L g (s.erase a) + ∑ b ∈ s.erase a, ŉ L f g ((s.erase a).erase b) := by
      rcases (s.erase a).eq_empty_or_nonempty with n | hne
      · simp [n,ĕ,ŉ]
      · exact ih _ (𝓫 p) (((ŧ L) j).2 (á (𝔣 (ņ a s)) (𝔣 (ņ a s))) ((hne.image f).mono 𝕘))
    have B : (∑ a ∈ s, ∑ b ∈ s.erase a, ŉ L f g ((s.erase a).erase b)) = 0 := by
      let h (p : V × V) : ĉ L := if p.1 = p.2 then 0 else ŉ L f g ((s.erase p.1).erase p.2)
      have e : (∑ a ∈ s, ∑ b ∈ s.erase a, ŉ L f g ((s.erase a).erase b)) = ∑ p ∈ s ×ˢ s, h p := by
        rw [sum_product]; apply į rfl; intro a _
        rw [← 𝖍,sum_filter]; apply į rfl; intro b _; by_cases D : a = b <;> simp [h,D,𝖍]
      rw [e]; apply sum_involution (fun p _ => p.swap)
      · intro p _; dsimp [h]; by_cases c : p.1 = p.2
        · simp [c]
        · simp only [c,ite_false,Ne.symm c,ᾍ]; exact 𝔻 L _
      · intro p _ l c; have q : p.1 = p.2 := Ć 𝔨 c; exact l (by simp [h,q])
      · intro p _; exact Prod.swap_swap p
      · intro p l; exact 𝖗.mpr (And.symm (𝖗.mp l))
    have c : ă L z = 0 := by
      simp only [z,Ŵ,Ţ,x f o,x g q]; rw [į rfl u]; simp only [𝓙]; rw [B,ľ]; exact 𝔻 L _
    have d : Ĝ L z = 0 := by
      have C (u : Ò V) : Ĝ L (ŉ L f g u) = 0 := by
        rcases 𝒪 u with rfl | G
        · simp [ŉ]
        · exact ῶ L (u.card+1) (by have := G.card_pos; omega) (𝔗 L f g u).1
      simp only [z,Ŵ,Ţ,y f o,y g q,C,sum_const_zero,ľ]; exact 𝖆 _
    have e : ∀ t ∈ z.support, insert (f i.choose) t.val ∈ L := by
      intro t l; apply ((ŧ L) j).2 _ (Ἦ _ _); apply ἴ r
      rcases 𝓒.mp (𝔱 l) with l | l
      · rcases 𝓒.mp (𝔱 l) with h | h
        · rw [Ἆ L f s h]; exact 𝕘
        · rw [Ἆ L g s h]; exact Ἷ
      · obtain ⟨a,p,m⟩ := 𝕲 L s _ l
        exact ((𝔗 L f g _).2 _ m).trans (á (𝔣 (ņ a s)) (𝔣 (ņ a s)))
    rw [ῲ L f g i]; change ă L (Ļ L (f i.choose) z) = z; rw [ἁ L _ z e,c,d,Ď,ŀ,ľ,ľ]
end
def χ (n r : ℕ) (f : Ð n → Ĭ) : ĉ (Ý n) →ₗ[č] ĉ (Ý n) :=
  (ċ (Ě (n:ℝ)) (Ý n) f).comp (ŗ n r)
lemma ὖ (n r : ℕ) (c : ĉ (Ý n)) {t : {s : Ò (Ð n) // s ∈ Ě (n:ℝ)}}
    (a : t ∈ (ŗ n r c).support) : ∀ x ∈ t.val, ∀ y ∈ t.val, dist x y ≤ (((n:ℝ)-1)/n)^r * 2 := by
  obtain ⟨s,_,a⟩ := ἇ (Ý n) (Ě (n:ℝ)) _ c a; exact Ύ n r s.2 a
lemma έ (n : ℕ) (i : 0 < n) [NeZero n] (H : ℝ × Ð n → Ð n)
    (c : Đ H (Ĕ ×ˢ Ą n)) (b : ∀ p ∈ Ĕ ×ˢ Ą n, H p ≠ 0) :
    ∃ δ > 0, ∀ r, (((n:ℝ)-1)/n)^r * 2 < δ →
      χ n r (fun x => Ģ (Č (H (0,x)))) (Ħ n) = χ n r (fun x => Ģ (Č (H (1,x)))) (Ħ n) := by
  let G : ℝ × Ð n → Ð n := fun p => Č (H p)
  have T : Đ G (Ĕ ×ˢ Ą n) := (𝓠 (S := {y | y ≠ 0}) fun _ h => h).comp c b
  have g : ∀ p ∈ Ĕ ×ˢ Ą n, ‖G p‖ = 1 := fun p Y => Ŗ (b p Y)
  obtain ⟨δ,hδ,f⟩ := uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (Ἂ n)).uniformContinuousOn_of_continuous T) ((1:ℝ)/n) (𝒱 𝓨 (by exact_mod_cast 𝒲 n))
  refine ⟨δ,hδ,fun r B => ?_⟩
  let C : Ĕ → ĉ (Ý n) := fun t => χ n r (fun x => Ģ (G (t.val,x))) (Ħ n)
  have R : IsLocallyConstant C := (IsLocallyConstant.iff_eventually_eq C).mpr fun t => by
    filter_upwards [ball_mem_nhds t hδ] with u q
    let f₁ : Ð n → Ĭ := fun x => Ģ (G (u.val,x))
    let f₂ : Ð n → Ĭ := fun x => Ģ (G (t.val,x))
    let K := Ě (n:ℝ) (E := Ð n)
    let F := ŗ n r (Ħ n)
    let A : ĉ K →ₗ[č] ĉ (Ý n) := 𝔡 č fun s => ŉ (Ý n) f₁ f₂ s.val
    have I {s} (D : s ∈ K) : A (ā K s) = ŉ (Ý n) f₁ f₂ s := by simp [Ÿ K D,A]
    have L : ∀ s ∈ F.support, s.val.image f₁ ∪ s.val.image f₂ ∈ Ý n := fun s þ => by
      have o : ∀ x ∈ s.val, x ∈ Ą n := fun x m => 𝓸 n i s.2 m
      have l (v w : Ĕ) (U : dist v.val w.val < δ) (x) (m : x ∈ s.val) (y) (z : y ∈ s.val) :
          dist (G (v.val,x)) (G (w.val,y)) < (1:ℝ)/n :=
        f (v.val,x) ⟨v.2,o x m⟩ (w.val,y) ⟨w.2,o y z⟩ (by rw [Prod.dist_eq]; exact max_lt U ((ὖ n r (Ħ n) þ x m y z).trans_lt B))
      have d : dist u.val t.val < δ := q
      refine ⟨(s.2.1.image _).mono 𝕘,fun v j => by
        rcases 𝓒.mp j with h | h <;> obtain ⟨x,_,rfl⟩ := ĳ.mp h <;> exact ῗ _,fun v j w k e => ?_⟩
      rcases 𝓒.mp j with h | h <;> obtain ⟨x,m,rfl⟩ := ĳ.mp h <;>
        rcases 𝓒.mp k with h' | h' <;> obtain ⟨y,z,rfl⟩ := ĳ.mp h'
      · exact 𝕺 _ _ (g _ ⟨u.2,o x m⟩) (g _ ⟨u.2,o y z⟩) (l u u (by simpa using hδ) x m y z) e
      · exact 𝕺 _ _ (g _ ⟨u.2,o x m⟩) (g _ ⟨t.2,o y z⟩) (l u t d x m y z) e
      · exact 𝕺 _ _ (g _ ⟨t.2,o x m⟩) (g _ ⟨u.2,o y z⟩) (l t u (by simpa only [dist_comm] using d) x m y z) e
      · exact 𝕺 _ _ (g _ ⟨t.2,o x m⟩) (g _ ⟨t.2,o y z⟩) (l t t (by simpa using hδ) x m y z) e
    have M : A F = 0 := by
      have j := Ὅ K (Ý n) A n (n+1) (fun s D Z => by rw [I D]; simpa only [← Z] using (𝔗 (Ý n) f₁ f₂ s).1)
        (Ί n r n (𝕷 n i))
      rwa [dj (Ý n) (n+1) (fun s D => by have := ὐ n s D; omega)] at j
    have J : ă (Ý n) (A F) = ċ K (Ý n) f₁ F + ċ K (Ý n) f₂ F + A (ă K F) := by
      change ((ă (Ý n)).comp A) F = (ċ K (Ý n) f₁ + ċ K (Ý n) f₂ + A.comp (ă K)) F
      apply 𝕊; intro s D
      simp only [İ,LinearMap.add_apply]
      rw [I s.2,np (Ý n) f₁ f₂ (L s D),Τ K (Ý n) f₁ s.2,Τ K (Ý n) f₂ s.2,Ŧ K s.2,Ţ]
      congr 1; apply į rfl; intro a _
      rcases 𝒪 (s.val.erase a) with e | hn
      · simp [e,ŉ]
      · exact (I (((ŧ K) s.2).2 (ņ a s.val) hn)).symm
    have N : ă K F = 0 := by rw [← İ,ῤ,İ,Ἒ n i,Ď]
    rw [M,Ď,N,Ď,ľ] at J
    exact (eq_neg_of_add_eq_zero_left J.symm).trans (Ü fun _ => CharTwo.neg_eq _)
  let : PreconnectedSpace Ĕ := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact R.apply_eq_of_preconnectedSpace ⟨0,Ń,š⟩ ⟨1,š,Ń⟩
lemma Ῑ (n : ℕ) (b : 0 < n) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℕ, (((n:ℝ)-1)/n)^r * 2 < δ := by
  have a : ((n:ℝ)-1)/n < 1 := (div_lt_one (by exact_mod_cast b)).mpr (by linarith)
  obtain ⟨r,c⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < δ/2 by linarith) a; exact ⟨r,by linarith⟩
def Ξ {m : ℕ} (i : Fin m) (b : Bool) : Set (Ð m) :=
  {y | (∀ j, |y j| ≤ |y i|) ∧ if b then y i ≤ 0 else 0 ≤ y i}
lemma Ἄ {m : ℕ} (i : Fin m) (b : Bool) : 𝕎 (Ξ i b) := by
  have a (j : Fin m) : Ē (fun y : Ð m => y j) := 𝓗 2 _ j
  refine IsClosed.inter (by change 𝕎 {y : Ð m | ∀ j, |y j| ≤ |y i|}; rw [ofPred_forall]; exact isClosed_iInter fun j => Û (a j).abs (a i).abs) ?_
  cases b
  · exact Û Ĉ (a i)
  · exact Û (a i) Ĉ
lemma ἔ {m : ℕ} [NeZero m] (y : Ð m) (i : Fin m) (b : Bool) (c : Ģ y = (i.val,b)) : y ∈ Ξ i b := by
  have a := ä (Ć 𝓑 c); have f : decide (y (ţ y) < 0) = b := Ć 𝔨 c
  refine ⟨fun j => by rw [← a]; exact ᾔ (fun j => |y j|) j,?_⟩
  rw [← f,a]; by_cases h : y i < 0
  · simp only [h,decide_true,↓reduceIte]; exact h.le
  · simp only [h,decide_false]; exact Ű h
lemma Ἕ {V W : Type*} [þ V] [þ W] (L : ÿ W) (f : V → W) (s : Ò V)
    (t : {s : Ò W // s ∈ L}) (a : s.image f ≠ t.val) : ĕ L f s t = 0 := by
  rw [ĕ]; split_ifs <;> simp_all [ἂ]
lemma ἡ {V : Type*} [þ V] {m : ℕ} (s : Ò V) (f : V → Ĭ) (b : Fin m → Bool)
    (i : Fin m) (a : ∀ x ∈ s, f x ≠ (i.val,b i)) : s.image f ≠ ĭ m b := fun h => by
  obtain ⟨x,g,c⟩ := ĳ.mp (h ▸ (ο m b _).mpr ⟨i,rfl⟩); exact a x g c
def 𝖞 (m : ℕ) (b : Fin m → Bool) : Ð m := Ġ 2 fun i => if b i then (-1:ℝ) else 1
lemma ᾢ (m : ℕ) (b : Fin m → Bool) : ‖𝖞 m b‖ = 𝒮 m := by
  rw [EuclideanSpace.norm_eq]; congr 1
  have h (i : Fin m) : ‖𝖞 m b i‖ ^ 2 = (1:ℝ) := by change ‖if b i then (-1:ℝ) else 1‖ ^ 2 = 1; cases b i <;> norm_num
  simp only [h,𝓓,Î,𝔦,𝒽,Į]
def 𝒟 (m : ℕ) (b : Fin m → Bool) : Ð m := (𝒮 m)⁻¹ • 𝖞 m b
lemma 𝔽 (m : ℕ) [NeZero m] (b : Fin m → Bool) : ‖𝒟 m b‖ = 1 := by
  rw [𝒟,Ś,ᾢ,Ι,𝒳 (𝒯.mpr (𝓱 _))]
  exact À (ĥ (Real.sqrt_pos_of_pos (by exact_mod_cast 𝒲 m)))
lemma ύ (m : ℕ) [NeZero m] (b : Fin m → Bool) (y : Ð m) (l : ‖y‖ = 1) :
    (∀ i, y ∈ Ξ i (b i)) ↔ y = 𝒟 m b := by
  refine ⟨fun f => ?_,fun g i => by
    subst g
    have a (j : Fin m) : |𝒟 m b j| = (𝒮 m)⁻¹ := by
      change |(𝒮 m)⁻¹ * (if b j then (-1:ℝ) else 1)| = _; rw [abs_mul,𝒳 (𝒯.mpr (𝓱 _))]; cases b j <;> norm_num
    refine ⟨fun j => by rw [a j,a i],?_⟩
    change if b i then (𝒮 m)⁻¹ * (if b i then (-1:ℝ) else 1) ≤ 0 else 0 ≤ (𝒮 m)⁻¹ * (if b i then (-1:ℝ) else 1)
    have h := 𝒯.mpr (𝓱 (m:ℝ)); cases b i <;> simp_all⟩
  let i₀ : Fin m := ⟨0,𝒲 m⟩; let d := |y i₀|
  have a (i : Fin m) : |y i| = d := Ň ((f i₀).1 i) ((f i).1 i₀)
  have h : y = d • 𝖞 m b := by
    ext i; change y i = d * (if b i then (-1:ℝ) else 1)
    have c := (f i).2; change (if b i then y i ≤ 0 else 0 ≤ y i) at c
    cases hb : b i
    · simp only [hb,Bool.false_eq_true,↓reduceIte] at c ⊢; simpa only [𝒳 c,Į] using a i
    · simp only [hb,↓reduceIte] at c ⊢; have g := a i; rw [abs_of_nonpos c] at g; linarith
  have e : d = (𝒮 m)⁻¹ := by
    have g := l; rw [h,Ś,Ι,𝒳 (abs_nonneg _),ᾢ] at g; exact eq_inv_of_mul_eq_one_left g
  rw [h,e]; rfl
lemma Ῠ (n : ℕ) (g : 0 < n) [NeZero n] (b : Fin n → Bool) (f : Ð n → Ð n)
    (o : Đ f (Ą n)) (c : ∀ x ∈ Ą n, ‖f x‖ = 1) (d : ∀ x ∈ Ą n, f x ≠ 𝒟 n b) :
    ∃ δ > 0, ∀ r : ℕ, (((n:ℝ)-1)/n)^r * 2 < δ →
      χ n r (fun x => Ģ (f x)) (Ħ n) ⟨ĭ n b,Ŕ n (𝒲 n) b⟩ = 0 := by
  let : CompactSpace (Ą n) := isCompact_iff_compactSpace.mp (Ἂ n)
  obtain ⟨δ,hδ,l⟩ := lebesgue_number_lemma_of_metric î
    (fun i : Fin n => ((Ἄ i (b i)).preimage o.domRestrict).isOpen_compl) fun x _ => by
      obtain ⟨i,j⟩ := not_forall.mp fun h => d x.val x.2 ((ύ n b _ (c _ x.2)).mp h)
      exact 𝓚.mpr ⟨i,j⟩
  refine ⟨δ,hδ,fun r u => ?_⟩
  let K := Ě (n:ℝ) (E := Ð n)
  let t : {s : Ò Ĭ // s ∈ Ý n} := ⟨ĭ n b,Ŕ n (𝒲 n) b⟩
  change ((𝔢 t).comp (ċ K (Ý n) (fun x => Ģ (f x)))) (ŗ n r (Ħ n)) = 0
  rw [show (0:č) = (0 : ĉ K →ₗ[č] č) (ŗ n r (Ħ n)) from rfl]
  apply 𝕊; intro s B
  change ċ K (Ý n) (fun x => Ģ (f x)) (ā K s.val) t = 0
  rw [Τ K (Ý n) _ s.2]
  obtain ⟨x,a⟩ := s.2.1
  obtain ⟨i,j⟩ := l ⟨x,𝓸 n g s.2 a⟩ (Set.mem_univ _)
  exact Ἕ (Ý n) _ s.val t (ἡ s.val _ b i fun y m h =>
    j (show dist (⟨y,𝓸 n g s.2 m⟩ : Ą n) ⟨x,𝓸 n g s.2 a⟩ < δ from (ὖ n r (Ħ n) B y m x a).trans_lt u) (ἔ _ _ _ h))
lemma ή (n : ℕ) (j : 1 < n) [NeZero n] (g : Ð n → Ð n)
    (l : Đ g (Ą n)) (a : ∀ x ∈ Ą n, ‖g x‖ = 1) (b : ∀ x ∈ Ą n, g (-x) = -g x) :
    ∃ δ > 0, ∀ r, (((n:ℝ)-1)/n)^r * 2 < δ → χ n r (fun x => Ģ (g x)) (Ħ n) = Ħ n := by
  obtain ⟨δ,hδ,u⟩ := uniformContinuousOn_iff.mp
    ((Ἂ n).uniformContinuousOn_of_continuous l) ((1:ℝ)/n) (𝒱 𝓨 (by exact_mod_cast 𝒲 n))
  refine ⟨δ,hδ,fun r G => ?_⟩
  let f : Ð n → Ĭ := fun x => Ģ (g x)
  let T := χ n r f
  have m : ∀ s ∈ Ý n, ∀ t ∈ (ŗ n r (ā (Ý n) s)).support, t.val.image f ∈ Ý n := fun s p t H =>
    ⟨t.2.1.image _,fun v c => by obtain ⟨x,_,rfl⟩ := ĳ.mp c; exact ῗ _,fun v c w o q => by
      obtain ⟨x,z,rfl⟩ := ĳ.mp c; obtain ⟨y,B,rfl⟩ := ĳ.mp o
      have d := 𝓸 n (by omega) t.2 z; have i := 𝓸 n (by omega) t.2 B
      exact 𝕺 _ _ (a x d) (a y i) (u x d y i ((Ύ n r p H x z y B).trans_lt G)) q⟩
  have D : (ă (Ý n)).comp T = T.comp (ă (Ý n)) := by
    apply ὄ; intro s e
    have h : ă (Ý n) (T (ā (Ý n) s.val)) = T (ă (Ý n) (ā (Ý n) s.val)) := by
      change ă (Ý n) (ċ (Ě (n:ℝ)) (Ý n) f (ŗ n r (ā (Ý n) s.val))) = _
      rw [dH _ (Ý n) f _ (m s.val s.2)]; have c := Ż (ῤ n r) (ā (Ý n) s.val); rw [İ,İ] at c; rw [c]; rfl
    rw [Ÿ (Ý n) s.2] at h; have k : 𝒷 s e = e • 𝒷 s (1:č) := by simp
    simp only [İ,k,Ę,h]
  have J : (Ĝ (Ý n)).comp T = Ĝ (Ý n) := by
    apply ὄ; intro s e
    have h : Ĝ (Ý n) (T (ā (Ý n) s.val)) = Ĝ (Ý n) (ā (Ý n) s.val) := by
      change Ĝ (Ý n) (ċ (Ě (n:ℝ)) (Ý n) f (ŗ n r (ā (Ý n) s.val))) = _
      rw [dh _ (Ý n) f _ (m s.val s.2)]; exact Ż (eQ n r) _
    rw [Ÿ (Ý n) s.2] at h; have k : 𝒷 s e = e • 𝒷 s (1:č) := by simp
    simp only [İ,k,Ę,h]
  have L : (Ğ (Ý n) ę).comp T = T.comp (Ğ (Ý n) ę) := by
    have c : (Ğ (Ý n) ę).comp (ċ (Ě (n:ℝ)) (Ý n) f) = (ċ (Ě (n:ℝ)) (Ý n) f).comp (Ğ (Ě (n:ℝ)) (Φ _)) :=
      ᾪ _ (Ý n) (Φ _) ę (𝔶 (n:ℝ)) (𝔖 n) f fun s I x z => by
        have d := 𝓸 n (by omega) I z; change Ģ (g (-x)) = ę (Ģ (g x)); rw [b x d,ὑ _ (a x d)]
    rw [show T = (ċ (Ě (n:ℝ)) (Ý n) f).comp (ŗ n r) from rfl,← ś,c,ś,m7,← ś]
  have C : T (Ħ n) ∈ ĩ (Ý n) n := ἀ _ (Ý n) f n (Ί n r n (𝕷 n (by omega)))
  have A : ă (Ý n) (T (Ħ n)) = 0 := by rw [← İ,D,İ,Ἒ n (by omega),Ď]
  have M : T (Ħ n) ⟨ĭ n (fun _ => false),Ŕ n (by omega) (fun _ => false)⟩ = 1 := by
    have := jw n (by omega) T D L J
    conv_lhs at this => rw [ᾨ n j _ C A (fun _ => false)]
    rwa [Ę,ὼ n (by omega),ġ,Į] at this
  rw [ᾨ n j _ C A (fun _ => false),M,Ĵ]
lemma ᾥ (n : ℕ) (i : 1 < n) [NeZero n] (H : ℝ × Ð n → Ð n)
    (o : Đ H (Ĕ ×ˢ Ą n)) (q : ∀ p ∈ Ĕ ×ˢ Ą n, H p ≠ 0)
    (u : ∀ x ∈ Ą n, H (0,-x) = -H (0,x)) {y} (s : ‖y‖ = 1) : ∃ x ∈ Ą n, Č (H (1,x)) = y := by
  by_contra B; push Not at B
  let b : Fin n → Bool := fun _ => false
  let L := ò (ℝ ∙ (y - 𝒟 n b))ᗮ
  have a : L y = 𝒟 n b := 𝖈 (s.trans (𝔽 n b).symm)
  let K : ℝ × Ð n → Ð n := fun p => L (H p)
  have j : Đ K (Ĕ ×ˢ Ą n) := L.continuous.comp_continuousOn o
  have d : ∀ p ∈ Ĕ ×ˢ Ą n, K p ≠ 0 := fun p D C => q p D (L.injective (C.trans (Ď L).symm))
  have m : Đ (fun p => Č (K p)) (Ĕ ×ˢ Ą n) := (𝓠 (S := {z | z ≠ 0}) (fun _ h => h)).comp j d
  obtain ⟨δ₀,hδ₀,w⟩ := ή n i (fun x => Č (K (0,x))) (m.comp (Ĉ.prodMk Ŝ).continuousOn fun _ A => ⟨⟨Ń,š⟩,A⟩)
    (fun x A => Ŗ (d (0,x) ⟨⟨Ń,š⟩,A⟩)) (fun x A => by simp only [K,u x A,Ū,𝕳])
  obtain ⟨δ₁,hδ₁,t⟩ := έ n (by omega) K j d
  obtain ⟨δ₂,hδ₂,v⟩ := Ῠ n (by omega) b (fun x => Č (K (1,x)))
    (m.comp (Ĉ.prodMk Ŝ).continuousOn fun _ A => ⟨⟨š,Ń⟩,A⟩)
    (fun x A => Ŗ (d (1,x) ⟨⟨š,Ń⟩,A⟩))
    (fun x A f => B x A (L.injective ((by simp [Č,K] : L (Č (H (1,x))) = Č (K (1,x))).trans (f.trans a.symm))))
  obtain ⟨r,g⟩ := Ῑ n (by omega) (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  have f := t r (g.trans_le ((𝒰 _ _).trans (𝔂 _ _)))
  rw [w r (g.trans_le (𝔂 _ _))] at f
  have l := Ć (fun c : ĉ (Ý n) => c ⟨ĭ n b,Ŕ n (𝒲 n) b⟩) f
  rw [ἓ n i b,v r (g.trans_le ((𝒰 _ _).trans (𝒰 _ _)))] at l; exact 𝓔 l
lemma ᾟ (n : ℕ) (f : Ð (n+1) → Ð (n+1)) (r : Đ f {x | ‖x‖ = 1})
    (p : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) (q : ∀ x, ‖x‖ = 1 → f (-x) = -f x) :
    ∀ y, ‖y‖ = 1 → ∃ x, ‖x‖ = 1 ∧ f x = y := by
  intro y l
  by_cases z : n = 0
  · subst z
    let d : Ð 1 := 𝔠 0 1
    have a : ‖d‖ = 1 := by simp [d]
    have o (v : Ð 1) (B : ‖v‖ = 1) : v = d ∨ v = -d := by
      have h : v 0 ^ 2 = 1 := by have := 𝕐 v; simp [B] at this; linarith
      rcases sq_eq_one_iff.mp h with h | h
      · left; ext i; fin_cases i; simp [d, h]
      · right; ext i; fin_cases i; simp [d, h]
    rcases o (f d) (p d a) with h | h <;> rcases o y l with rfl | rfl
    · exact ⟨d, a, h⟩
    · exact ⟨-d, by simpa using a, by rw [q d a, h]⟩
    · exact ⟨-d, by simpa using a, by rw [q d a, h, neg_neg]⟩
    · exact ⟨d, a, h⟩
  · have g : ∀ x ∈ Ą (n+1), x ≠ 0 := fun x c b => by
      have A : (0:ℝ) < (n+1 : ℕ) := by positivity
      have j : (0:ℝ) < 1 / ((n+1 : ℕ) : ℝ) := 𝒱 𝓨 A
      simp only [Ą, 𝓲, b, 𝔳] at c; linarith [c.1]
    have s : Đ (fun u : ℝ × Ð (n+1) => f (Č u.2)) (Ĕ ×ˢ Ą (n+1)) :=
      r.comp ((𝓠 g).comp Ķ.continuousOn fun _ j => j.2) fun _ j => Ŗ (g _ j.2)
    have t : ∀ u ∈ Ĕ ×ˢ Ą (n+1), f (Č u.2) ≠ 0 := fun u C => Ų.mp (by rw [p _ (Ŗ (g _ C.2))]; norm_num)
    obtain ⟨x, c, m⟩ := ᾥ (n+1) (by omega) (fun u => f (Č u.2)) s t (fun x c => by rw [𝕳, q _ (Ŗ (g x c))]) l
    refine ⟨Č x, Ŗ (g x c), ?_⟩
    rw [Č, p _ (Ŗ (g x c)), inv_one, Ĵ] at m; exact m
end
section
variable {ν ι : Type*} [Ā ν] [LinearOrder ν] [ć ν] [Ā ι]
lemma û.Ώ {f : Æ ν → ι → ℝ} (b : û f) : Ċ (ķ ν) ≤ Ċ ι := by
  let : ć (ķ ν) := ⟨⟨(É ν, É ν), Ń⟩⟩
  let B := 𝓂 2 ℝ ℝ (𝒶 ι)
  by_contra d; push Not at d
  obtain ⟨k, m⟩ := Nat.exists_eq_succ_of_ne_zero (ĥ (𝕗 (α := ķ ν)))
  have a : Ċ ι < k + 1 := by change Ċ (ķ ν) = k + 1 at m; omega
  let e : Ð (Ċ ι) →ₗᵢ[ℝ] Ð (k+1) :=
    { toFun := fun v => Ġ 2 fun i => if h : i.1 < Ċ ι then v ⟨i.1, h⟩ else 0
      map_add' := fun u v => by ext i; by_cases h : i.1 < Ċ ι <;> simp [h]
      map_smul' := fun r v => by ext i; by_cases h : i.1 < Ċ ι <;> simp [h]
      norm_map' := fun v => (sq_eq_sq₀ (𝓃 _) (𝓃 _)).mp <| by
        rw [𝕐, 𝕐]
        have s : ∑ i : Fin (k+1), (if h : i.1 < Ċ ι then v ⟨i.1, h⟩ else 0) ^ 2 = ∑ j : Fin (Ċ ι), v j ^ 2 := by
          rw [← sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE a.le))) fun i _ t => by
            have o : ¬ i.1 < Ċ ι := fun h => t (Finset.mem_image.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, ä rfl⟩); simp [o],
            sum_image (g := Fin.castLE a.le) fun _ _ _ _ h => Fin.castLE_injective a.le h]
          exact į rfl fun j _ => by simp [j.2]
        simpa using s }
  let n := 𝓂 2 ℝ ℝ ((𝒶 (ķ ν)).trans (æ m))
  obtain ⟨x, l, q⟩ := ᾟ k (fun x => e (B (𝓜 f (n.symm x))))
    (e.continuous.comp_continuousOn (B.continuous.comp_continuousOn (b.dZ.comp n.symm.continuous.continuousOn fun x c => by simpa using c)))
    (fun x l => by rw [e.norm_map, B.norm_map, b.h8 (by simpa using l)])
    (fun x l => by rw [Ū, ᾴ, Ū, Ū]) (𝔠 (Fin.last k) 1) (by simp)
  have s := Ć (fun v : Ð (k+1) => v (Fin.last k)) q
  simp [e, show ¬ k < Ċ ι by omega] at s
lemma û.pK {f : Æ ν → ι → ℝ} (c : û f) (l : Ċ (ķ ν) = Ċ ι) {y : ι → ℝ} (m : y ≠ 0) :
    ∃ A : ü ν, ė A ∧ ∃ t : ℝ, 0 < t ∧ ē f A = t • y := by
  let : ć (ķ ν) := ⟨⟨(É ν, É ν), Ń⟩⟩
  let Y := Ġ 2 y; have i : Y ≠ 0 := fun b => m (Χ 2 b)
  obtain ⟨n, ň⟩ := Nat.exists_eq_succ_of_ne_zero (ĥ (𝕗 (α := ķ ν)))
  let q := 𝓂 2 ℝ ℝ ((𝒶 (ķ ν)).trans (æ ň))
  let j := 𝓂 2 ℝ ℝ ((𝒶 ι).trans (æ (l.symm.trans ň)))
  obtain ⟨v, r, u⟩ := ᾟ n (fun x => j (𝓜 f (q.symm x)))
    (j.continuous.comp_continuousOn (c.dZ.comp q.symm.continuous.continuousOn fun x p => by simpa using p))
    (fun x p => by rw [j.norm_map, c.h8 (by simpa using p)])
    (fun x _ => by rw [Ū, ᾴ, Ū]) (j (Č Y)) (by simpa using Ŗ i)
  let x := q.symm v
  have o : ‖x‖ = 1 := by simpa [x] using r
  have g : 𝓜 f x = Č Y := j.injective u
  let A := Ŋ x
  have ὑ : A ≠ 0 := fun a => by have b : x = 0 := 𝕹 (a.trans (Ď _).symm); simp [b] at o
  let Z := Ġ 2 (ē f A)
  have h : Z ≠ 0 := fun b => ὑ ((c.𝕌 (𝓍 x)).mp (Χ 2 b))
  refine ⟨A, 𝓍 x, ‖Z‖ / ‖Y‖, 𝒱 (Κ.mpr h) (Κ.mpr i), ?_⟩
  change ‖Z‖⁻¹ • Z = ‖Y‖⁻¹ • Y at g
  have d := Ć (fun z => ‖Z‖ • z) g
  rw [ů, 𝓩 (Ų.mpr h), Ĵ, ů, ← ὀ] at d
  exact Χ 2 d
end

section
variable {V W ι : Type*} [ħ V] [Ľ ℝ V]
  [ħ W] [Ľ ℝ W] [Ā ι]
lemma û.ᾀ {f : V → ι → ℝ} (a : û f) (e : W →ₗᵢ[ℝ] V) :
    û (fun x => f (e x)) := by
  refine ⟨fun i => (a.𝓢 i).comp e.contDiff,?_,?_,?_,?_⟩
  · intro x i
    rw [Ū,a.ώ]
  · intro x b i
    exact a.ý _ ((e.norm_map x).trans b) i
  · intro x b
    exact a.𝒩 _ ((e.norm_map x).trans b)
  · intro x y b g c i
    exact a.𝒦 _ _ ((e.norm_map x).trans b) ((e.norm_map y).trans g)
      ((e.inner_map_map x y).trans c) i
lemma û.ᾁ {f : V → ι → ℝ} (c : û f)
    (s : Ò ι) (a : ∀ x, ‖x‖ = 1 → ∀ i ∉ s, f x i = 0) :
    û (fun x (i : s) => f x i.val) := by
  refine ⟨fun i => c.𝓢 i.val,fun x i => c.ώ x i.val,
    fun x b i => c.ý x b i.val,?_,fun x y b h g i => c.𝒦 x y b h g i.val⟩
  intro x b
  rw [← c.𝒩 x b, 𝖋]
  exact 𝓐 (Γ s) (fun i _ d => a x b i d)
end
lemma ὥ (k : ℕ) {u} (f : ‖u‖ = 1) :
    ∃ e : Ð k →ₗᵢ[ℝ] Ð (k+1),
      ∀ x, ⟪u,e x⟫ = 0 := by
  let W := (𝓥 ℝ {u})ᗮ
  have a : u ≠ 0 := by intro h; simp [h] at f
  have c : Module.finrank ℝ W = k := by
    let : Fact (Module.finrank ℝ (Ð (k+1)) = k+1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton a
  let b := (ô ℝ W).reindex (æ c)
  refine ⟨W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,?_⟩
  intro x
  exact (Ἢ.mp (b.repr.symm x).2)
lemma û.h6 {f : η → Fin 10 → ℝ} (c : û f)
    {u : η} (h : ‖u‖ = 1) : (đ f u).card ≤ 4 := by
  obtain ⟨e,m⟩ := ὥ 3 h
  let s := (đ f u)ᶜ
  have a : ∀ x, ‖x‖ = 1 → ∀ i ∉ s, f (e x) i = 0 := by
    intro x j i l
    have b : 0 < f u i := (ĵ _ _ _).mp (by simpa [s] using l)
    have p := c.ý (e x) (by simpa using j) i
    exact Ň (Ű (fun o => c.𝒦 u (e x) h
      (by simpa using j) (m x) i ⟨b,o⟩)) p
  have g := ((c.ᾀ e).ᾁ s a).Ώ
  have n : Ċ (ķ (Fin 3)) = 6 := by decide
  rw [n,Ċ,𝖊,𝒿] at g
  rw [𝒽] at g
  omega

section
variable {E : Type*} [ħ E] [Ľ ℝ E]
def Ž (Z : Set E) : Set E := {x | ∀ z ∈ Z, ⟪x,z⟫ ≠ 0}
def Ĩ (Z : Set E) (c : E) : Set E := {x | ∀ z ∈ Z, 0 < ⟪c,z⟫ * ⟪x,z⟫}
lemma ὕ {Z : Set E} {c : E} (a : c ∈ Ž Z) :
    c ∈ Ĩ Z c := fun z b => mul_self_pos.mpr (a z b)
lemma Ῡ (Z : Set E) (c : E) :
    Ĩ Z c ⊆ Ž Z := by
  intro x a z b h
  simpa [h] using a z b
lemma ᾘ (Z : Set E) (c : E) : Convex ℝ (Ĩ Z c) := by
  intro x n y m a b h j f z g
  simp only [Ὀ,ð,mul_add]
  have i := n z g
  have h2 := m z g
  have d := Ź h i.le
  have e := Ź j h2.le
  have l : ⟪c,z⟫ * (a * ⟪x,z⟫) + ⟪c,z⟫ * (b * ⟪y,z⟫) =
      a * (⟪c,z⟫ * ⟪x,z⟫) + b * (⟪c,z⟫ * ⟪y,z⟫) := by ring
  rw [l]
  rcases lt_or_eq_of_le h with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (ř ha' i) e
  · have o : b = 1 := by linarith
    simp [← ha',o,h2]
lemma k4 (Z : Set E) (c d : E) : Ĩ Z c = Ĩ Z d ∨ π (Ĩ Z c) (Ĩ Z d) := by
  by_cases h : π (Ĩ Z c) (Ĩ Z d)
  · exact Or.inr h
  · rw [π,Β] at h; push Not at h; obtain ⟨x,a,b⟩ := h
    left; ext y; constructor <;> intro i z f <;>
    · have p := a z f; have q := b z f; have r := i z f
      rcases mul_pos_iff.mp p with p | p <;> rcases mul_pos_iff.mp q with q | q <;> rcases mul_pos_iff.mp r with r | r
      all_goals first | exact ř q.1 r.2 | exact ë q.1 r.2 | exact ř p.1 r.2 | exact ë p.1 r.2 | linarith [p.1,p.2,q.1,q.2,r.1,r.2]
lemma ῳ {Z : Set E} {c : E} (a : c ∈ ŏ (Ž Z)) : c ∈ ŏ (Ĩ Z c) := by
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds c hε) fun y j z i => ?_
  have f := ὕ (𝒸 a) z i
  have g : Đ (fun w : E => ⟪w,z⟫) (ball c ε) := (Ŝ.inner Ĉ).continuousOn
  have d : c ∈ ball c ε := mem_ball_self hε
  rcases mul_pos_iff.mp f with f | f
  · exact ř f.1 ((convex_ball c ε).isPreconnected.lt_of_ne g (fun w n => b n z i) ⟨c,d,f.2⟩ j)
  · exact ë f.1 ((convex_ball c ε).isPreconnected.gt_of_ne g (fun w n => b n z i) ⟨c,d,f.2⟩ j)
lemma mY {Z K : Set E} (h : Η K) (f : K ⊆ ŏ (Ž Z)) :
    ∃ C : Ò E, (↑C : Set E) ⊆ K ∧ K ⊆ ⋃ c ∈ (↑C : Set E), ŏ (Ĩ Z c) := by
  obtain ⟨C,a,d,e⟩ := h.elim_finite_subcover_image
    (b := K) (c := fun c : E => ŏ (Ĩ Z c)) (fun _ _ => isOpen_interior)
    (fun c g => Set.mem_iUnion₂.mpr ⟨c,g,ῳ (f g)⟩)
  exact ⟨d.toFinset,by simpa using a,by simpa using e⟩
end

section
variable {E W ι : Type*} [ħ E] [Ľ ℝ E]
  [ħ W] [Ľ ℝ W] [Ā ι]
def Ť (f : E → ι → ℝ) (I : Ò ι) : Set E := {z | ∃ i ∈ I, 0 < ĺ f z i}
def Ζ (f : E → ι → ℝ) (I : Ò ι) : Set E := {z | ∀ i ∈ I, 0 < ĺ f z i}
lemma û.eT {f : E → ι → ℝ} (b : û f) (I : Ò ι) : Ō (Ζ f I) := by
  rw [show Ζ f I = ⋂ i ∈ (I : Set ι), {x | 0 < ĺ f x i} by ext x; simp [Ζ]]
  exact isOpen_biInter_finset fun i _ => σ Ĉ ((È i).comp b.ἢ)
lemma û.𝓻 {f : E → ι → ℝ} (l : û f) (I : Ò ι) : Ζ f I ⊆ Ž (Ť f I) := fun x h z ⟨i,g,b⟩ c => by
  have a := ř (h i g) b; rw [l.rj c i] at a; exact 𝖜 0 a
lemma û.dr {f : E → ι → ℝ} (a : û f) (I : Ò ι) : Ζ f I ⊆ ŏ (Ž (Ť f I)) := interior_maximal (a.𝓻 I) (a.eT I)
omit [Ā ι] in
lemma 𝕼 {f : E → ι → ℝ} {I} (g : I.Nonempty) {c : E} (b : c ∈ Ζ f I) : c ∈ Ť f I := by
  obtain ⟨i,a⟩ := g; exact ⟨i,a,b i a⟩
end

section
variable {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι]
def Ă (u : (Æ ν)) : ü ν := fun i j => u i * u j
omit [ć ν] in
lemma Ņ (u x : (Æ ν)) : (ú ν) (Ă u) x = ⟪u, x⟫ • u := by
  ext i; change ∑ j, (u i * u j) * x j = ⟪u, x⟫ * u i; simp_rw [𝔃]; rw [← Ũ, 𝕧]; simp only [Ø, ã, 𝓪]
omit [þ ν] [ć ν] in
lemma 𝓉 (u : (Æ ν)) : 0 ≤ Ă u := 𝓖.mpr <| Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  ⟨by ext i j; simp [Ă, 𝓪], fun x => by
    have a : star x ⬝ᵥ (Ă u) *ᵥ x = (∑ i, u i * x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Ă, Pi.star_apply, Õ]
      simp_rw [𝔃, ← Ũ]; simp_rw [← 𝔃, 𝓪 (x _) (u _)]; rw [← sum_mul, pow_two]
    rw [a]; exact 𝔄 _⟩
omit [þ ν] [ć ν] in
lemma 𝕭 (u : (Æ ν)) : Matrix.trace (Ă u) = ‖u‖ ^ 2 := by rw [← Œ, 𝕧]; simp [Matrix.trace, Matrix.diag, Ă, pow_two]
omit [ć ν] in
lemma qW (u : (Æ ν)) (a : ‖u‖ = 1) : Ă u * Ă u = Ă u := ((ú ν)).injective <| by
  rw [Í]; exact 𝓬 fun x => by change (ú ν) (Ă u) ((ú ν) (Ă u) x) = (ú ν) (Ă u) x; simp only [Ņ, ű, Œ, a, Ů, Į]
omit [ć ν] in
lemma ᾙ (u : (Æ ν)) (a : ‖u‖ = 1) : Š (Ă u) = Ă u := (CFC.sqrt_eq_iff _ _ (𝓉 u) (𝓉 u)).mpr (qW u a)
lemma û.ἦ {f : (Æ ν) → ι → ℝ} (g : û f) (u : (Æ ν)) (c : ‖u‖ = 1) : ģ f (Ă u) = f u := by
  have d (t : ℝ) : ĺ f (t • u) = t ^ 2 • ĺ f u := by
    rcases le_total 0 t with ht | ht
    · exact ἐ f u ht
    · have h := ἐ f u (neg_nonneg.mpr ht); rwa [neg_smul, g.rG, neg_sq] at h
  have a (x : ļ (Æ ν)) (i : ι) : ĺ f ((ú ν) (Ă u) x) i = ⟪u, (x : (Æ ν))⟫ ^ 2 * f u i := by
    rw [Ņ, d, 𝔔 f c]; rfl
  have h : (Ċ ν : ℝ) * ∫ x : ļ (Æ ν), ⟪u, (x : (Æ ν))⟫ ^ 2 ∂ŝ (Æ ν) = 1 := by
    have b := g.𝕋 (𝓉 u); rw [ą,𝕭, c, Ů] at b; simp only [ģ, ᾙ u c, 𝔙] at b
    simp_rw [a] at b; simp only [integral_mul_const, ← Ũ] at b; rwa [g.𝒩 u c, Į] at b
  ext i; simp only [ģ, ᾙ u c, 𝔙]; simp_rw [a]; rw [integral_mul_const, ← 𝔃, h, 𝔪]
lemma û.ἣ {f : (Æ ν) → ι → ℝ} (b : û f) (A : ü ν) (i : ι) : 0 < ē f A i ↔ 0 < ģ f A⁺ i := by
  have j := b.𝓎 A⁺ i; have g := b.𝓎 A⁻ i; have a := b.c8 (ź A) (Θ A) (ᾊ A) i
  change 0 < ģ f A⁺ i - ģ f A⁻ i ↔ _
  exact ⟨fun h => by linarith, fun h => by have c := (mul_eq_zero.mp a).resolve_left (ĥ h); rwa [c,ζ]⟩
lemma û.mD {f : (Æ ν) → ι → ℝ} (b : û f) (A : ü ν) (i : ι) : ē f A i < 0 ↔ 0 < ģ f A⁻ i := by
  simpa [𝕱, CFC.posPart_neg, Left.neg_pos_iff] using b.ἣ (-A) i
lemma û.Ἠ {f : (Æ ν) → ι → ℝ} (a : û f)
    (A : ü ν) (i : ι) :
    0 < ē f A i ↔ ∃ v : (Æ ν),
      v ∈ Ř ((ú ν) A⁺).toLinearMap ∧ ‖v‖ = 1 ∧ 0 < f v i := by
  rw [a.ἣ,a.𝖁 (ź A)]
lemma û.e0 {f : (Æ ν) → ι → ℝ} (b : û f)
    {A : ü ν} {I : Ò ι}
    (h : ∀ i ∉ I, ē f A i ≤ 0)
    {v : (Æ ν)} (c : v ∈ Ř ((ú ν) A⁺).toLinearMap) (a : ‖v‖ = 1)
    {i : ι} (j : i ∉ I) : f v i = 0 := by
  apply Ň _ (b.ý v a i)
  by_contra d
  have g := lt_of_not_ge d
  exact (not_lt_of_ge (h i j)) ((b.Ἠ A i).mpr ⟨v,c,a,g⟩)
omit [þ ν] [ć ν] in
lemma Ὸ (W : Submodule ℝ (Æ ν)) (w u : (Æ ν))
    (c : u ∈ W) (a : ⟪w,u⟫ ≠ 0)
    (b : ∀ v ∈ W, ⟪w,v⟫ = 0 → v = 0) : W = 𝓥 ℝ {u} := by
  apply Ň
  · intro v g
    have f : v - (⟪w,v⟫ / ⟪w,u⟫) • u = 0 := b _
      (W.sub_mem g (W.smul_mem _ c)) (by rw [𝕝,ű]; field_simp; ring)
    rw [𝔫] at f
    rw [f]
    exact 𝓮 _ _ (Ἳ (Set.mem_singleton u))
  · exact 𝕟.mpr (by simpa using c)
omit [ć ν] in
lemma ῴ {A} (g : ė A) {u} (f : ‖u‖ = 1) (h : Ř ((ú ν) A).toLinearMap ≤ 𝓥 ℝ {u}) :
    A = ⟪u,(ú ν) A u⟫ • Ă u := by
  have b (v : Æ ν) : (ú ν) A v = ⟪u,(ú ν) A v⟫ • u := by
    obtain ⟨t,c⟩ := Submodule.mem_span_singleton.mp (h (𝖎 _ v))
    change t • u = ((ú ν) A) v at c; rw [← c,ű,Œ,f,Ů,Į]
  have a (v : Æ ν) : ⟪u,(ú ν) A v⟫ = ⟪u,(ú ν) A u⟫ * ⟪u,v⟫ := by
    rw [show ⟪u,(ú ν) A v⟫ = ⟪(ú ν) A u,v⟫ by rw [← 𝕢,← 𝓳,← Ó,g.star_eq]]
    conv_lhs => rw [b u]
    simp only [inner_smul_left,ã]
  apply (ú ν).injective; change (ú ν) A = (ú ν) (⟪u,(ú ν) A u⟫ • Ă u); rw [Ę]
  exact 𝓬 fun v => by rw [Á,Ņ,ů,← a,← b]
lemma û.g1 {f : Æ ν → ι → ℝ} (o : û f) {A : ü ν} {I : Ò ι} {w : Æ ν} (q : ‖w‖ = 1)
    (j : ∀ i ∈ I, 0 < f w i) (r : ∀ i ∉ I, ē f A i ≤ 0) (k : ∃ i, 0 < ē f A i) :
    ∃ u : Æ ν, ‖u‖ = 1 ∧ ∃ l : ℝ, 0 < l ∧ A⁺ = l • Ă u := by
  have h {v : Æ ν} (n : v ∈ Ř ((ú ν) A⁺).toLinearMap) (d : ⟪w,v⟫ = 0) : v = 0 := by
    by_contra z; let u := ‖v‖⁻¹ • v
    have t : ‖u‖ = 1 := by simp [u,Ś,z]
    obtain ⟨i,p⟩ := o.𝖀 t; have b : 0 < f u i := by simpa [đ] using p
    by_cases g : i ∈ I
    · exact o.𝒦 w u q t (by simp [u,ű,d]) i ⟨j i g,b⟩
    · rw [o.e0 r (𝓮 _ _ n) t g] at b; exact 𝖜 0 b
  obtain ⟨i,x⟩ := k; obtain ⟨u,g,m,_⟩ := (o.Ἠ A i).mp x
  have a : ⟪w,u⟫ ≠ 0 := fun y => by simp [h g y] at m
  have s := ῴ (ź A).isSelfAdjoint m (Ὸ _ w u g a fun _ n => h n).le
  have b : 0 ≤ ⟪u,(ú ν) A⁺ u⟫ := by rw [← ὧ A⁺ (ź A) u]; positivity
  have c : ⟪u,(ú ν) A⁺ u⟫ ≠ 0 := fun p => by
    have d : A⁺ = 0 := by simpa only [p,ŀ] using s
    obtain ⟨v,n⟩ := g; rw [d,Ď] at n; simp [show u = 0 by simpa using n.symm] at m
  exact ⟨u,m,_,𝒬 b (Ne.symm c),s⟩
lemma û.kK {f : Æ ν → ι → ℝ} (h : û f) {A} (j : ė A) {u} (i : ‖u‖ = 1) {a : ℝ} (b : 0 < a) (c : A⁺ = a • Ă u) :
    A = a • Ă u - A⁻ ∧ ģ f A⁺ = a • f u ∧ ē f A = a • f u - ģ f A⁻ := by
  have g : ģ f A⁺ = a • f u := by rw [c,𝕄 f (𝓉 u) b.le,h.ἦ u i]
  exact ⟨by rw [← c]; exact (𝓯 A j).symm,g,Ć (fun v => v - ģ f A⁻) g⟩
lemma û.ej {f : Æ ν → ι → ℝ} (c : û f) {A u} (h : ‖u‖ = 1) {a : ℝ} (b : 0 < a) (g : A⁺ = a • Ă u) (i : ι) :
    0 < ē f A i ↔ 0 < f u i := by
  rw [c.ἣ,g,𝕄 f (𝓉 u) b.le,c.ἦ u h,Α,ġ]; exact mul_pos_iff_of_pos_left b
end

section
variable {ν : Type*} [Ā ν] [þ ν] [ć ν]
def ě (w : Æ ν) (A : ü ν) : Æ ν := ‖(ú ν) A⁺ w‖⁻¹ • (ú ν) A⁺ w
def Ο (A : ü ν) : Prop := ∃ u : Æ ν, ‖u‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧ A⁺ = lam • Ă u
omit [ć ν] in
lemma 𝕆 {w A} (a : (ú ν) A⁺ w ≠ 0) : ‖ě w A‖ = 1 := by simp [ě,Ś,a]
omit [ć ν] in
lemma 𝓺 {A : ü ν} (b : Ο A) : 0 < ą A⁺ := by obtain ⟨u,c,a,g,f⟩ := b; rwa [ą,f,𝒾,𝕭,c,Ů,ġ,Į]
omit [ć ν] in
lemma 𝓹 {w A} (i : Ο A) (c : (ú ν) A⁺ w ≠ 0) : A⁺ = ą A⁺ • Ă (ě w A) := by
  obtain ⟨u,g,b,_,f⟩ := i
  have a : ě w A ∈ 𝓥 ℝ {u} := by rw [ě,f,Ę,Á,Ņ]; exact 𝓮 _ _ (𝓮 _ _ (𝓮 _ _ (Ἳ (Set.mem_singleton u))))
  obtain ⟨t,d⟩ := Submodule.mem_span_singleton.mp a; change t • u = ě w A at d
  have j : |t| = 1 := by simpa only [← d,Ś,Ι,g,Į] using 𝕆 c
  have h2 : t^2 = 1 := by nlinarith [sq_abs t]
  have h : Ă (ě w A) = Ă u := by
    rw [← d]; ext p q; simp only [Ă,υ,ġ]; linear_combination u p * u q * h2
  rw [ą,h,f,𝒾,𝕭,g,Ů,ġ,Į]
omit [ć ν] in
lemma Ἃ {w A} (i : Ο A) (b : (ú ν) A⁺ w ≠ 0) : 0 < ⟪w,ě w A⟫ := by
  obtain ⟨u,_,a,g,c⟩ := i
  have j : ⟪u,w⟫ ≠ 0 := fun f => b (by rw [c,Ę,Á,Ņ,f,ŀ,ũ])
  have h : 0 < ⟪w,(ú ν) A⁺ w⟫ := by
    rw [c,Ę,Á,Ņ,ű,ű,𝔮 w u]; exact ř g (mul_self_pos.mpr (by simpa only [𝔮] using j))
  rw [ě,ű]; exact ř (𝔩.mpr (Κ.mpr b)) h
omit [ć ν] in
lemma ὺ {X : Type*} [𝓅 X] (A : X → ü ν) (f : Ē A) (b : ∀ x, ė (A x)) (w : Æ ν) :
    Đ (fun x => ě w (A x)) {x | (ú ν) (A x)⁺ w ≠ 0} := by
  have c : Ē (fun x => (ú ν) (A x)⁺ w) :=
    (((ú ν).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp (𝓞.comp_continuous f b)).clm_apply Ĉ
  exact (c.norm.continuousOn.inv₀ fun _ hx => Ų.mpr hx).smul c.continuousOn
omit [ć ν] in
lemma ᾷ {X : Type*} [𝓅 X] (A : X → ü ν) (i : Ē A) (b : ∀ x, ė (A x)) :
    Ō {x | IsUnit (A x) ∧ Ο (A x)} := isOpen_iff_mem_nhds.mpr fun x ⟨q,w,l,j,k,r⟩ => by
  let a : ü ν → ü ν := fun B => Ring.inverse B * B⁺
  have H : Ē (fun B : ü ν => (ú ν) B) := (ú ν).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have G : Ē (fun y => (A y)⁺) := 𝓞.comp_continuous i b
  have t : ContinuousAt (a ∘ A) x := by
    obtain ⟨𝔰,h⟩ := q
    exact ((h ▸ NormedRing.inverse_continuousAt 𝔰).comp i.continuousAt).mul G.continuousAt
  have R : ∀ᶠ y in 𝓝 x, ‖(ú ν) (a (A y)) - (ú ν) (a (A x))‖ < 1 :=
    (((H.continuousAt.comp t).sub (õ (y := (ú ν) (a (A x))))).norm).eventually_lt õ (by simp)
  have he : (ú ν) (A x)⁺ w ≠ 0 := by
    rw [r,Ę,Á,Ņ,Œ,l]
    simpa only [Ů,Ĵ] using smul_ne_zero (ĥ k) fun m => by simp only [m,𝔳] at l; norm_num at l
  have J : ∀ᶠ y in 𝓝 x, (ú ν) (A y)⁺ w ≠ 0 := ((H.comp G).clm_apply Ĉ).continuousAt.eventually_ne he
  have N : ∀ᶠ y in 𝓝 x, IsUnit (A y) := i.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds q)
  filter_upwards [R,J,N] with y hy o D
  have c : ∀ v ∈ Ř ((ú ν) (A y)⁺).toLinearMap, ⟪w,v⟫ = 0 → v = 0 := fun v ⟨z,I⟩ f => by
    have p : (ú ν) (a (A y)) v = v := by
      have d : A y * (A y)⁺ = (A y)⁺ * (A y)⁺ := by rw [← sub_zero ((A y)⁺ * _),← CFC.negPart_mul_posPart (A y),← sub_mul,𝓯 (A y) (b y)]
      have C : a (A y) * (A y)⁺ = (A y)⁺ := by dsimp [a]; rw [𝔃,← d,← 𝔃,Ring.inverse_mul_cancel _ D,𝔪]
      rw [← I]; simpa only [Í,ø,ContinuousLinearMap.coe_coe] using Ć (fun B : ü ν => (ú ν) B z) C
    have n : (ú ν) (a (A x)) v = 0 := by simp only [a,Í,ø,r,Ę,Á,Ņ,f,ŀ,Ď,ũ]
    have M := ContinuousLinearMap.le_opNorm ((ú ν) (a (A y)) - (ú ν) (a (A x))) v
    rw [Ñ,p,n,ζ] at M; exact norm_eq_zero.mp (by nlinarith [𝓃 v])
  let v := (ú ν) (A y)⁺ w; let u := ‖v‖⁻¹ • v
  have g : ‖u‖ = 1 := by simp [u,Ś,o,v]
  have d : u ∈ Ř ((ú ν) (A y)⁺).toLinearMap := 𝓮 _ _ (𝖎 _ w)
  have h2 := ῴ (ź (A y)).isSelfAdjoint g (Ὸ _ w u d (fun e => by simp [c u d e] at g) c).le
  have L : 0 ≤ ⟪u,(ú ν) (A y)⁺ u⟫ := by rw [← ὧ _ (ź (A y)) u]; positivity
  have f : ⟪u,(ú ν) (A y)⁺ u⟫ ≠ 0 := fun e => o (by simp [show (A y)⁺ = 0 by simpa only [e,ŀ] using h2])
  exact ⟨D,u,g,_,𝒬 L (Ne.symm f),h2⟩
lemma ῡ {A} (_hA : Ο A) {w u} (g : ‖u‖ = 1) {a : ℝ} (c : 0 < a) (f : A⁺ = a • Ă u) (b : ⟪w,u⟫ ≠ 0) :
    (ú ν) A⁺ w ≠ 0 := by
  rw [f,Ę,Á,Ņ]; exact smul_ne_zero (ĥ c) (smul_ne_zero (by simpa only [𝔮] using b) fun h => by simp [h] at g)
end

section
variable {ν : Type*} [Ā ν] [þ ν]
omit [þ ν] in
lemma 𝔜 : Ē (ą : ü ν → ℝ) := (Matrix.traceLinearMap ν ℝ ℝ).continuous_of_finiteDimensional
omit [þ ν] in
lemma ὤ {A : ü ν} (a : 0 ≤ A) : 0 ≤ ą A := (𝓖.mp a).trace_nonneg
lemma 𝕪 (P : ℝ → Prop) (m : ∀ x : ℝ, 0 ≤ x → (P (x ^ 2) ↔ P x)) (n : Η {x : Æ (ν × ν) | P ‖x‖}) :
    Η {Q : ü ν | 0 ≤ Q ∧ P (ą Q)} := by
  let g : Æ (ν × ν) →ₗ[ℝ] ü ν := { toFun x i j := x (i,j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let d : Æ (ν × ν) → ü ν := fun x => g x * (g x)ᴴ
  have b (x : Æ (ν × ν)) : ą (d x) = ‖x‖ ^ 2 := by
    rw [𝕐]; simp only [d,ą,Matrix.trace,Matrix.diag,Matrix.mul_apply,Ἵ,Õ,Fintype.sum_prod_type,pow_two]; rfl
  have l : {Q : ü ν | 0 ≤ Q ∧ P (ą Q)} = d '' {x : Æ (ν × ν) | P ‖x‖} := by
    ext Q; constructor
    · rintro ⟨_,c⟩
      let x : Æ (ν × ν) := Ġ 2 fun p => Š Q p.1 p.2
      have a : d x = Q := by change Š Q * star (Š Q) = Q; rw [(𝕠 Q).isSelfAdjoint.star_eq]; exact 𝕒 Q
      exact ⟨x,(m _ (𝓃 x)).mp (by rwa [← b,a]),a⟩
    · rintro ⟨x,f,rfl⟩; exact ⟨(Matrix.posSemidef_self_mul_conjTranspose _).nonneg,by rw [b]; exact (m _ (𝓃 x)).mpr f⟩
  rw [l]; have h := g.continuous_of_finiteDimensional; exact n.image (h.mul h.star)
lemma nf : Η {Q : ü ν | 0 ≤ Q ∧ ą Q = 1} :=
  𝕪 (· = 1) (fun x a => ⟨fun h => by nlinarith,fun h => by nlinarith⟩) (by rw [show {x : Æ (ν × ν) | ‖x‖ = 1} = sphere 0 1 from by ext x; simp]; exact â 0 1)
def ğ (ν : Type*) [Ā ν] [þ ν] : Set (ü ν) := {A | ė A ∧ ą (CFC.abs A) = 1}
lemma q6 : 𝕎 (ğ ν) := (Å continuous_star Ŝ).inter (Å (𝔜.comp 𝖐) Ĉ)
lemma pF : Η (ğ ν) := by
  have c : Η {Q : ü ν | 0 ≤ Q ∧ ą Q ≤ 1} :=
    𝕪 (· ≤ 1) (fun x d => ⟨fun h => by nlinarith,fun h => by nlinarith⟩) (by rw [show {x : Æ (ν × ν) | ‖x‖ ≤ 1} = closedBall 0 1 from by ext x; simp]; exact isCompact_closedBall 0 1)
  refine ((c.prod c).image (Δ.sub Ķ)).of_isClosed_subset q6 fun A b => ?_
  have a : ą A⁺ + ą A⁻ = 1 := by rw [← 𝖇,𝖑 A b.1]; exact b.2
  exact ⟨(A⁺,A⁻),⟨⟨ź A,by linarith [ὤ (Θ A)]⟩,⟨Θ A,by linarith [ὤ (ź A)]⟩⟩,𝓯 A b.1⟩
lemma Ὠ {A} (a : A ∈ ğ ν) : A ≠ 0 := fun h => by simpa [h] using a.2
lemma ᾕ {A : ü ν} (c : A ≠ 0) : 0 < ą (CFC.abs A) := 𝒬 (ὤ (𝖄 A)) fun g => by
  have b := ἵ A; rw [(𝓖.mp (𝖄 A)).trace_eq_zero_iff.mp g.symm,zero_mul] at b
  exact c (Matrix.conjTranspose_mul_self_eq_zero.mp b.symm)
def 𝔎 (A : ü ν) : ü ν := (ą (CFC.abs A))⁻¹ • A
lemma ᾜ {A} (c : ė A) (a : A ≠ 0) : 𝔎 A ∈ ğ ν := by
  have b := ᾕ a; refine ⟨(à (_ : ℝ)).smul c,?_⟩
  change ą (CFC.abs ((ą (CFC.abs A))⁻¹ • A)) = 1
  rw [ą,CFC.abs_smul,𝒾,Ι,ő (𝔩.mpr b)]; exact À (ĥ b)
lemma ῖ : Đ (𝔎 (ν := ν)) {A | A ≠ 0} := ((𝔜.comp 𝖐).continuousOn.inv₀ fun _ hA => ĥ (ᾕ hA)).smul Ŝ.continuousOn
lemma ᾝ (A : ü ν) : 𝔎 (-A) = -𝔎 A := by simp only [𝔎,CFC.abs_neg,smul_neg]
lemma nP {Q} (b : ė Q) {u} (c : (ú ν) Q u = 0) : Ă u * Q = 0 := by
  apply (ú ν).injective; change (ú ν) (Ă u * Q) = (ú ν) 0; rw [Í,Ď]
  exact 𝓬 fun v => by
    change (ú ν) (Ă u) ((ú ν) Q v) = 0; rw [Ņ]
    rw [show ⟪u,(ú ν) Q v⟫ = 0 by rw [← 𝖚,← 𝓳,← Ó,b.star_eq,c,𝕥],ŀ]
lemma ὦ {Q} (b : 0 ≤ Q) {u} (g : (ú ν) Q u = 0) {a d : ℝ} (c : 0 ≤ a) (f : 0 ≤ d) :
    (a • Ă u - d • Q)⁺ = a • Ă u ∧ (a • Ă u - d • Q)⁻ = d • Q :=
  CFC.posPart_negPart_unique rfl (by rw [Matrix.smul_mul,Matrix.mul_smul,nP b.isSelfAdjoint g,ũ,ũ])
    (ê c (𝓉 u)) (ê f b)
lemma nY {Q} (n : 0 ≤ Q) (u : Æ ν) (d : ¬ IsUnit (Ă u + Q)) :
    ∃ v : Æ ν, ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ (ú ν) Q v = 0 := by
  have f : (Ă u + Q).det = 0 := by by_contra h; exact d ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨𝒹,g,j⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr f
  let v := Ġ 2 𝒹
  have m : v ≠ 0 := fun h => g (Χ 2 h)
  have c : (ú ν) (Ă u + Q) v = 0 := by rw [Ἲ,j,WithLp.toLp_zero]
  have a : ⟪v,(ú ν) (Ă u + Q) v⟫ = 0 := by rw [c,𝕤]
  rw [Ŵ,é,𝕣,Ņ,ű,𝔮 u v] at a
  have o : 0 ≤ ⟪v,(ú ν) Q v⟫ := by
    simp only [𝕧,Ø,ã]; change 0 ≤ ∑ i, (Q *ᵥ v.ofLp) i * v i
    simpa only [RCLike.re_to_real,dotProduct,Pi.star_apply,Õ,𝓪] using (𝓖.mp n).re_dotProduct_nonneg v.ofLp
  have l : ⟪u,v⟫ = 0 := by nlinarith [𝔄 ⟪u,v⟫]
  have b : (ú ν) Q v = 0 := by simpa only [Ŵ,é,Ņ,l,ŀ,𝒴] using c
  exact ⟨‖v‖⁻¹ • v,by simp [Ś,m],by simp only [ű,l,Ç],by rw [Ę,b,ũ]⟩
def Ρ (u : (Æ ν)) : Set (ü ν) :=
  {Q | 0 ≤ Q ∧ ą Q = 1 ∧ (ú ν) Q u = 0}
end

section
variable {ν : Type*} [Ā ν] [þ ν] [ć ν]
lemma ό {A} {u} (g : ‖u‖ = 1)
    {a : ℝ} (c : 0 < a) (f : A⁺ = a • Ă u) : (ú ν) A⁻ u = 0 := by
  have b : (ú ν) A⁻ ((ú ν) A⁺ u) = 0 := by
    have h := Ć (fun B : (ü ν) => (ú ν) B u) (CFC.negPart_mul_posPart A)
    simpa only [Í,Ď,ø,zero_apply] using h
  rw [f,Ę,Á,Ņ,Œ,
    g,Ů,Ĵ,Ę] at b
  exact (smul_eq_zero.mp b).resolve_left (ĥ c)
def ş (A : (ü ν)) : (ü ν) := (ą A⁻)⁻¹ • A⁻
lemma qC {A} (c : Ο A) {w}
    (a : (ú ν) A⁺ w ≠ 0) (b : 0 < ą A⁻) :
    ş A ∈ Ρ (ě w A) := by
  have d := 𝕆 a
  have f := 𝓺 c
  have he := 𝓹 c a
  refine ⟨ê (𝒯.mpr b.le) (Θ A),?_,?_⟩
  · rw [ą,ş,𝒾,ġ,À (ĥ b)]
  · rw [ş,Ę,Á,
      ό d f he,ũ]
omit [ć ν] in
lemma ᾭ {A : (ü ν)} (a : ą A⁻ ≠ 0) :
    ą A⁻ • ş A = A⁻ := by
  rw [ş,ů,𝓩 a,Ĵ]
omit [ć ν] in
lemma mL {A} (a : ė A) (c : Ο A)
    {w} (b : (ú ν) A⁺ w ≠ 0) (f : 0 < ą A⁻) :
    A = ą A⁺ • Ă (ě w A) - ą A⁻ • ş A := by
  rw [ᾭ (ĥ f),← 𝓹 c b,
    𝓯 A a]
omit [ć ν] in
lemma kc {X : Type*} [𝓅 X]
    (A : X → (ü ν)) (c : Ē A) (a : ∀ x, ė (A x)) :
    Đ (fun x => ş (A x)) {x | ą (A x)⁻ ≠ 0} := by
  have b : Ē (fun x => (A x)⁻) :=
    ἕ.comp_continuous c a
  exact ((𝔜.comp b).continuousOn.inv₀ (fun _ hx => hx)).smul b.continuousOn
end

section
variable {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι]
def 𝓇 (f : (Æ ν) → ι → ℝ) (I : Ò ι) (w c : (Æ ν)) : Set (ü ν) :=
  {A | IsUnit A ∧ Ο A ∧ (ú ν) A⁺ w ≠ 0 ∧ 0 < ą A⁻ ∧
    ě w A ∈ Ζ f I ∧
    ě w A ∈ ŏ (Ĩ (Ť f I) c)}
omit [ć ν] in
lemma û.qc {f : (Æ ν) → ι → ℝ} (j : û f)
    (I : Ò ι) (w c : (Æ ν)) {X : Type*} [𝓅 X]
    (A : X → (ü ν)) (h : Ē A) (g : ∀ x, ė (A x)) :
    Ō (A ⁻¹' 𝓇 f I w c) := by
  have a : Ē (fun x => (ú ν) (A x)⁺ w) :=
    ((((ú ν)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp
      (𝓞.comp_continuous h g)).clm_apply Ĉ
  have b : Ō {x | (ú ν) (A x)⁺ w ≠ 0} := (Å a Ĉ).isOpen_compl
  have d := ὺ A h g w
  have e : Ō ({x | (ú ν) (A x)⁺ w ≠ 0} ∩
      (fun x => ě w (A x)) ⁻¹'
      (Ζ f I ∩ ŏ (Ĩ (Ť f I) c))) :=
    d.isOpen_inter_preimage b ((j.eT I).inter isOpen_interior)
  have i : Ō {x | 0 < ą (A x)⁻} := σ Ĉ
    (𝔜.comp (ἕ.comp_continuous h g))
  have l : A ⁻¹' 𝓇 f I w c =
      ({x | IsUnit (A x) ∧ Ο (A x)} ∩ {x | 0 < ą (A x)⁻}) ∩
        ({x | (ú ν) (A x)⁺ w ≠ 0} ∩ (fun x => ě w (A x)) ⁻¹'
          (Ζ f I ∩ ŏ (Ĩ (Ť f I) c))) := by
    ext x
    simp only [𝓇,Set.mem_preimage,mem_ofPred_eq,mem_inter_iff]
    tauto
  rw [l]
  exact ((ᾷ A h g).inter i).inter e
omit [Ā ι] in
omit [ć ν] in
lemma 𝔑 {f : (Æ ν) → ι → ℝ} {I} {w c} {A}
    (a : A ∈ 𝓇 f I w c) : ‖ě w A‖ = 1 :=
  𝕆 a.2.2.1
omit [Ā ι] in
lemma 𝓵 {f : (Æ ν) → ι → ℝ} {I} {w c} {A}
    (a : A ∈ 𝓇 f I w c) : ş A ∈ Ρ (ě w A) :=
  qC a.2.1 a.2.2.1 a.2.2.2.1
end

section
variable {ν : Type*} [Ā ν] [þ ν]
lemma ἅ {u w : Æ ν} (i : ‖u‖ = 1) {A} {b : ℝ} (g : 0 < b) (h : A⁺ = b • Ă u) (c : 0 < ⟪w,u⟫) : ě w A = u := by
  have f : 0 < b * ⟪u,w⟫ := ř g (by simpa only [𝔮] using c)
  have a : (ú ν) A⁺ w = (b * ⟪u,w⟫) • u := by rw [h,Ę,Á,Ņ,ů]
  rw [ě,a,Ś,Ι,ő f,i,Į,ů,À (ĥ f),Ĵ]
lemma q2 [ć ν] {ι : Type*} [Ā ι] {f : Æ ν → ι → ℝ} {I w c u} (l : ‖u‖ = 1) (d : 0 < ⟪w,u⟫)
    (e : u ∈ Ζ f I) (g : u ∈ ŏ (Ĩ (Ť f I) c)) {Q} (j : Q ∈ Ρ u) (h : IsUnit (Ă u + Q)) :
    ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) ∈ 𝓇 f I w c := by
  have i : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨m,n⟩ := ὦ j.1 j.2.2 i.le i.le
  have a : Ο ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) := ⟨u,l,1/2,i,m⟩
  have b := ἅ l i m d
  have y : IsUnit ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) := (í (ú ν) _).mp (𝖙.mpr (by
    have o : 𝓕 ((ú ν) ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q)) := LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v t => by
      have r : (ú ν) ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) v = 0 := t
      have p := Ć (fun x : Æ ν => ⟪u,x⟫) r
      have z : ⟪u,(ú ν) Q v⟫ = 0 := 𝕽 j.1.isSelfAdjoint j.2.2 v
      simp only [Μ,Ę,Ñ,Á,Ņ,𝕝,ű,Œ,l,Ů,Į,z,Ç,ζ,𝕤] at p
      have q : ⟪u,v⟫ = 0 := (mul_eq_zero.mp p).resolve_left (ĥ i)
      have he : (ú ν) Q v = 0 := (smul_eq_zero.mp (by simpa only [Μ,Ę,Ñ,Á,Ņ,q,ŀ,ũ,å,neg_eq_zero] using r)).resolve_left (ĥ i)
      exact (𝖙.mp (h.map (ú ν).toMonoidHom)).1 (by change (ú ν) (Ă u + Q) v = (ú ν) (Ă u + Q) 0; simp only [Ŵ,é,Ņ,q,ŀ,he,ľ,Ď]))
    exact ⟨o,LinearMap.injective_iff_surjective.mp o⟩))
  exact ⟨y,a,ῡ a l i m (ĥ d),by rw [ą,n,𝒾,← ą,j.2.1,ġ,Į]; exact i,by rwa [b],by rwa [b]⟩
def Ī (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) : ü ν ≃⋆ₐ[ℝ] ü ν := (ú ν).trans (e.conjStarAlgEquiv.trans (ú ν).symm)
lemma 𝔘 (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) (A : ü ν) (v : Æ ν) : (ú ν) (Ī e A) v = e ((ú ν) A (e.symm v)) := by
  simp only [Ī,StarAlgEquiv.trans_apply,StarAlgEquiv.apply_symm_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
lemma ὲ (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) {A} (a : 0 ≤ A) : 0 ≤ Ī e A := map_nonneg _ a
lemma Ὴ (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) (A : ü ν) : ą (Ī e A) = ą A := by
  have a (B : ü ν) : LinearMap.trace ℝ (Æ ν) ((ú ν) B).toLinearMap = ą B := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.trace_toLin_eq B _
  rw [← a,← a,show ((ú ν) (Ī e A)).toLinearMap = e.toLinearEquiv.conj ((ú ν) A).toLinearMap from 𝕔 fun v => 𝔘 e A v,LinearMap.trace_conj']
lemma ἑ (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) {A v} (a : (ú ν) A v = 0) : (ú ν) (Ī e A) (e v) = 0 := by rw [𝔘,e.symm_apply_apply,a,Ď]
def ĝ {E : Type*} [ħ E] [Ľ ℝ E] (c x : E) : E ≃ₗᵢ[ℝ] E := (𝓥 ℝ {c+x}).reflection
lemma 𝕬 {E : Type*} [ħ E] [Ľ ℝ E] (c x v : E) : ĝ c x v = (2 * (⟪c+x,v⟫ / ‖c+x‖ ^ 2)) • (c+x) - v := by
  rw [ĝ,Submodule.reflection_singleton_apply]; simp only [RCLike.ofReal_real_eq_id,id_eq,two_smul,two_mul,add_smul]
lemma Ὡ {E : Type*} [ħ E] [Ľ ℝ E] {c x : E} (h : ‖c‖ = ‖x‖) : ĝ c x c = x := by
  have a := 𝖈 (v := c) (w := -x) (by simpa using h); rw [sub_neg_eq_add,Submodule.reflection_orthogonal_apply] at a; exact neg_injective a
omit [Ā ν] [þ ν] in
lemma ᾯ : Ē (Ă (ν := ν)) := continuous_matrix fun i j => (𝓗 2 (fun _ : ν => ℝ) i).mul (𝓗 2 (fun _ : ν => ℝ) j)
def 𝒞 (c u : Æ ν) : ü ν := (2 / ‖c+u‖^2) • Ă (c+u) - 1
omit [þ ν] in
lemma 𝕵 (c u : Æ ν) : 𝓼 (ĝ c u) := (𝓥 ℝ {c+u}).reflection_involutive
lemma ῠ (c u : Æ ν) (B : ü ν) : Ī (ĝ c u) B = 𝒞 c u * B * 𝒞 c u := by
  have a (v : Æ ν) : (ú ν) (𝒞 c u) v = ĝ c u v := by
    rw [𝒞,Μ,Ę,map_one,Ñ,Á,one_apply_eq_self,Ņ,𝕬,ů]; congr 2; ring
  apply (ú ν).injective; change (ú ν) (Ī (ĝ c u) B) = (ú ν) (𝒞 c u * B * 𝒞 c u); rw [Í,Í]
  exact 𝓬 fun v => by rw [𝔘]; change _ = (ú ν) (𝒞 c u) ((ú ν) B ((ú ν) (𝒞 c u) v)); rw [a,a]; congr 2
lemma ί (c : Æ ν) : Đ (𝒞 c) {u | c+u ≠ 0} := by
  have a : Ē (fun u : Æ ν => ‖c+u‖^2) := (Ĉ.add Ŝ).norm.pow 2
  have b : Đ (fun u : Æ ν => 2 / ‖c+u‖^2) {u | c+u ≠ 0} := Ĉ.continuousOn.div a.continuousOn fun _ hu => pow_ne_zero 2 (Ų.mpr hu)
  exact (b.smul (ᾯ.comp (Ĉ.add Ŝ)).continuousOn).sub Ĉ.continuousOn
lemma eN (c : Æ ν) : Đ (fun p : Æ ν × ü ν => Ī (ĝ c p.1) p.2) {p | c+p.1 ≠ 0} := by
  simp_rw [ῠ]; have a : Đ (fun p : Æ ν × ü ν => 𝒞 c p.1) {p | c+p.1 ≠ 0} := (ί c).comp Δ.continuousOn fun _ h => h
  exact (a.mul Ķ.continuousOn).mul a
omit [þ ν] in
lemma Ἁ {c u : Æ ν} (h : ‖c‖ = ‖u‖) : ĝ c u u = c := (Ć (ĝ c u) (Ὡ h).symm).trans (𝕵 c u c)
def ż (c u v : Æ ν) (Q : ü ν) : ü ν := Ī (ĝ c v) (Ī (ĝ c u) Q)
lemma nZ (c u v : Æ ν) {Q} (a : 0 ≤ Q) : 0 ≤ ż c u v Q := ὲ _ (ὲ _ a)
lemma pq (c u v : Æ ν) (Q : ü ν) : ą (ż c u v Q) = ą Q := by simp only [ż,Ὴ]
lemma p0 {c u v Q} (f : ‖c‖ = ‖u‖) (g : ‖c‖ = ‖v‖) (b : (ú ν) Q u = 0) : (ú ν) (ż c u v Q) v = 0 := by
  have a : (ú ν) (Ī (ĝ c u) Q) c = 0 := by simpa only [Ἁ f] using ἑ (ĝ c u) b
  simpa only [ż,Ὡ g] using ἑ (ĝ c v) a
lemma pV (c u : Æ ν) (Q : ü ν) : ż c u u Q = Q := by
  have a (v : Æ ν) : (ĝ c u).symm v = ĝ c u v := (ĝ c u).injective (by rw [Ê]; exact (𝕵 c u v).symm)
  apply (ú ν).injective; change (ú ν) (Ī (ĝ c u) (Ī (ĝ c u) Q)) = (ú ν) Q
  exact 𝓬 fun v => by rw [𝔘,𝔘,a,a,𝕵 c u,𝕵 c u]
lemma 𝖝 {c u Q} (a : ė Q) (f : ‖c‖ = ‖u‖) (b : (ú ν) Q u = 0) : ż c u c Q = Ī (ĝ c u) Q := by
  let j := Ī (ĝ c u) Q
  have g : ė j := by rw [ė,IsSelfAdjoint,← Ó,a.star_eq]
  have d : (ú ν) j c = 0 := by simpa only [Ἁ f] using ἑ (ĝ c u) b
  apply (ú ν).injective; change (ú ν) (Ī (ĝ c c) j) = (ú ν) j
  exact 𝓬 fun v => by
    rw [𝔘,show (ĝ c c).symm v = ĝ c c v from (ĝ c c).injective (by rw [Ê]; exact (𝕵 c c v).symm)]
    have i : (ú ν) j (ĝ c c v) = -((ú ν) j v) := by rw [𝕬,Μ,Ę,Ŵ,d,ľ,ũ,å]
    have h : ⟪c,(ú ν) j v⟫ = 0 := by rw [← 𝖚,← 𝓳,← Ó,g.star_eq,d,𝕥]
    rw [i,Ū,𝕬]; simp [Ὀ,h]
lemma mV {c u v : Æ ν} {Q} (b : ‖c‖ = ‖u‖) (f : ‖c‖ = ‖v‖) : IsUnit (Ă v + ż c u v Q) ↔ IsUnit (Ă u + Q) := by
  have a (e : Æ ν ≃ₗᵢ[ℝ] Æ ν) (x : Æ ν) : Ī e (Ă x) = Ă (e x) := (ú ν).injective (𝓬 fun y => by
    change (ú ν) (Ī e (Ă x)) y = (ú ν) (Ă (e x)) y; rw [𝔘,Ņ,Ņ,Ę]; congr 1; simpa using (e.inner_map_map x (e.symm y)).symm)
  rw [show Ă v + ż c u v Q = Ī (ĝ c v) (Ī (ĝ c u) (Ă u + Q)) by rw [Ŵ,Ŵ,a,Ἁ b,a,Ὡ f]; rfl]
  exact (í (Ī (ĝ c v)) _).trans (í (Ī (ĝ c u)) _)
lemma jS (c : Æ ν) : Đ (fun p : Æ ν × Æ ν × ü ν => ż c p.1 p.2.1 p.2.2) {p | c+p.1 ≠ 0 ∧ c+p.2.1 ≠ 0} := by
  have a : Đ (fun p : Æ ν × Æ ν × ü ν => 𝒞 c p.1) {p | c+p.1 ≠ 0 ∧ c+p.2.1 ≠ 0} := (ί c).comp Δ.continuousOn fun _ h => h.1
  have h2 : Đ (fun p : Æ ν × Æ ν × ü ν => 𝒞 c p.2.1) {p | c+p.1 ≠ 0 ∧ c+p.2.1 ≠ 0} := (ί c).comp Ķ.fst.continuousOn fun _ h => h.2
  simp only [ż,ῠ]; exact (h2.mul ((a.mul Ķ.snd.continuousOn).mul a)).mul h2
end

section
variable {E : Type*} [ħ E] [Ľ ℝ E]
def Ŷ (c u : E) (t : ℝ) : E := ‖(1-t) • u + t • c‖⁻¹ • ((1-t) • u + t • c)
lemma ὶ {Z : Set E} {c u : E} (a : c ∈ Z) (g : c ∈ Ž Z) (i : u ∈ Ĩ Z c) {t : ℝ} (b : t ∈ Set.Icc 0 1) :
    (1-t) • u + t • c ≠ 0 := fun f => by have h := ᾘ Z c i (ὕ g) (sub_nonneg.mpr b.2) b.1 (by ring) c a; simp [f] at h
lemma ᾤ {Z : Set E} {c u : E} (a : c ∈ Z) (g : c ∈ Ž Z) (h : u ∈ Ĩ Z c) {t : ℝ} (b : t ∈ Set.Icc 0 1) :
    ‖Ŷ c u t‖ = 1 := by simp only [Ŷ,Ś,norm_inv,norm_norm,À (Ų.mpr (ὶ a g h b))]
lemma ὔ {Z : Set E} {c u : E} (a : c ∈ Z) (f : c ∈ Ž Z) (g : u ∈ Ĩ Z c) {t : ℝ} (b : t ∈ Set.Icc 0 1) :
    Ŷ c u t ∈ Ĩ Z c := fun z d => by
  rw [Ŷ,ð,mul_left_comm]
  exact ř (𝔩.mpr (Κ.mpr (ὶ a f g b))) (ᾘ Z c g (ὕ f) (sub_nonneg.mpr b.2) b.1 (by ring) z d)
lemma r6 (c u : E) (a : ‖u‖ = 1) : Ŷ c u 0 = u := by simp [Ŷ,a]
lemma rm (c u : E) (a : ‖c‖ = 1) : Ŷ c u 1 = c := by simp [Ŷ,a]
lemma ὣ {Z : Set E} {c u : E} (b : c ∈ Z) (_ : c ∈ Ž Z) (i : u ∈ Ĩ Z c) : c+u ≠ 0 := fun f => by
  have h := i c b; have a : ⟪c,c⟫ + ⟪u,c⟫ = 0 := by rw [← Ὀ,f,𝕥]
  rw [show ⟪u,c⟫ = -⟪c,c⟫ by linarith] at h; nlinarith [𝔄 ⟪c,c⟫]
lemma mw {Z : Set E} {c : E} (a : c ∈ Z) (f : c ∈ Ž Z) : Đ (fun p : ℝ × E => Ŷ c p.2 p.1) (Ĕ ×ˢ Ĩ Z c) := by
  have b : Ē (fun p : ℝ × E => (1-p.1) • p.2 + p.1 • c) := ((Ĉ.sub Δ).smul Ķ).add (Δ.smul Ĉ)
  exact (b.norm.continuousOn.inv₀ fun _ hp => Ų.mpr (ὶ a f hp.2 hp.1)).smul b.continuousOn
end

section
variable {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι]
omit [þ ν] [ć ν] [þ ι] in
lemma û.hE {f : (Æ ν) → ι → ℝ} (c : û f)
    {I} {u v} (g : u ∈ Ž (Ť f I))
    (b : ‖v‖ = 1) (a : ⟪u,v⟫ = 0) {i : ι} (h : i ∈ I) : f v i = 0 := by
  apply Ň _ (c.ý v b i)
  apply Ű
  intro j
  exact g v ⟨i,h,by rwa [𝔔 f b]⟩ a
omit [þ ι] in
lemma û.ek {f : (Æ ν) → ι → ℝ} (c : û f)
    {I} {u} (j : u ∈ Ž (Ť f I))
    {Q} (g : 0 ≤ Q) (b : (ú ν) Q u = 0) {i : ι} (h : i ∈ I) :
    ģ f Q i = 0 := by
  apply Ň _ (c.𝓎 Q i)
  apply Ű
  intro m
  obtain ⟨v,⟨x,l⟩,hv,hvi⟩ := (c.𝖁 g i).mp m
  have a : ⟪u,v⟫ = 0 := by rw [← l]; exact 𝕽 g.isSelfAdjoint b x
  exact (ĥ hvi) (c.hE j hv a h)
lemma û.nj {f : (Æ ν) → ι → ℝ} (g : û f)
    {I} {u} (n : u ∈ Ž (Ť f I))
    {Q} (l : 0 ≤ Q) (d : ¬ IsUnit (Ă u + Q)) :
    ∃ i ∈ Iᶜ, ģ f Q i = 0 := by
  obtain ⟨v,j,b,c⟩ := nY l u d
  obtain ⟨i,m⟩ := g.𝖀 j
  have a := (ĵ f v i).mp m
  refine ⟨i,?_,g.𝕍 l j c a⟩
  exact ž.mpr (fun h => (ĥ a) (g.hE n j b h))
def Ł (f : (Æ ν) → ι → ℝ) (w : (Æ ν)) (r : ι → ℝ) : Set (Æ ν) :=
  {u | ‖u‖ = 1 ∧ f u = r ∧ 0 ≤ ⟪w,u⟫}
omit [þ ν] [ć ν] [þ ι] in
lemma û.ᾃ {f : (Æ ν) → ι → ℝ} (c : û f)
    (w : (Æ ν)) (r : ι → ℝ) : Η (Ł f w r) := by
  have b : Ē f := ß (fun i => (c.𝓢 i).continuous)
  have a : Ł f w r = sphere (0:(Æ ν)) 1 ∩
      {u | f u = r ∧ 0 ≤ ⟪w,u⟫} := by ext u; simp [Ł]
  rw [a]
  exact (â (0:(Æ ν)) 1).inter_right ((Å b Ĉ).inter
    (Û Ĉ (show Ē (fun u : (Æ ν) => ⟪w,u⟫) from
      (Ĉ.inner Ŝ))))
omit [þ ν] [ć ν] [þ ι] in
lemma û.ᾆ {f : (Æ ν) → ι → ℝ} (j : û f)
    {I : Ò ι} (m : I.Nonempty) {w : (Æ ν)} (h : ‖w‖ = 1)
    (a : ∀ i ∈ I, 0 < f w i) {r : ι → ℝ} (g : ∀ i ∈ I, 0 < r i)
    {u : (Æ ν)} (b : u ∈ Ł f w r) : 0 < ⟪w,u⟫ := by
  apply 𝒬 b.2.2
  intro l
  obtain ⟨i,c⟩ := m
  exact j.𝒦 w u h b.1 l.symm i ⟨a i c,by rw [b.2.1]; exact g i c⟩
omit [þ ν] [ć ν] [Ā ι] [þ ι] in
lemma Ἅ {f : (Æ ν) → ι → ℝ} {I} {w} {r : ι → ℝ}
    (c : ∀ i ∈ I, 0 < r i) {u} (a : u ∈ Ł f w r) :
    u ∈ Ζ f I := by
  intro i b
  rw [𝔔 f a.1,a.2.1]
  exact c i b
def ū (f : (Æ ν) → ι → ℝ) (w : (Æ ν)) (r : ι → ℝ) : Set ((Æ ν) × (ü ν)) :=
  {p | p.1 ∈ Ł f w r ∧ 0 ≤ p.2 ∧ ą p.2 = 1 ∧ (ú ν) p.2 p.1 = 0}
omit [ć ν] [þ ι] in
lemma û.qp {f : (Æ ν) → ι → ℝ} (b : û f)
    (w : (Æ ν)) (r : ι → ℝ) : Η (ū f w r) := by
  have a : Ē (fun p : (Æ ν) × (ü ν) => (ú ν) p.2) :=
    ((ú ν)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp Ķ
  have c : ū f w r = (Ł f w r ×ˢ {Q : (ü ν) | 0 ≤ Q ∧ ą Q = 1}) ∩
      {p | (ú ν) p.2 p.1 = 0} := by ext p; simp only [ū,𝓲,Set.mem_inter_iff,mem_prod,and_assoc]
  rw [c]
  exact ((b.ᾃ w r).prod nf).inter_right
    (Å (a.clm_apply Δ) Ĉ)
omit [ć ν] in
lemma qP {u} (h : ‖u‖ = 1) {Q}
    (f : 0 ≤ Q) (b : ą Q = 1) (c : (ú ν) Q u = 0) :
    ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) ∈ ğ ν := by
  have a : ė ((1/2:ℝ) • Ă u - (1/2:ℝ) • Q) :=
    ((à (_:ℝ)).smul (𝓉 u).isSelfAdjoint).sub
      ((à (_:ℝ)).smul f.isSelfAdjoint)
  refine ⟨a,?_⟩
  obtain ⟨i,g⟩ := ὦ f c (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [ą,← 𝖑 _ a,i,g,𝖇,𝒾,𝒾,
    𝕭,h,Ů,← ą,b]
  norm_num
def 𝒥 (f : Æ ν → ι → ℝ) (I : Ò ι) (Q : ü ν) : Æ ↥(Iᶜ : Ò ι) := Ġ 2 fun i => ģ f Q i.val
lemma û.ἤ {f : Æ ν → ι → ℝ} (b : û f) {I u} (h : u ∈ Ž (Ť f I)) {Q} (a : Q ∈ Ρ u) :
    (∑ i, 𝒥 f I Q i) = 1 := by
  have c := b.𝕋 a.1; rw [a.2.1] at c; change ∑ i : ↥(Iᶜ : Ò ι), ģ f Q i.val = 1
  rw [𝖋]; exact (𝓐 (Γ _) fun i _ d => b.ek h a.1 a.2.2 (by simpa using d)).trans c
lemma û.ᾅ {f : Æ ν → ι → ℝ} (a : û f) (I : Ò ι) : Đ (𝒥 f I) {Q : ü ν | 0 ≤ Q} :=
  (𝔊 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => (È i.val).comp_continuousOn a.ᾇ)
end
section
variable {ι : Type*} [Ā ι] [þ ι]
def ŷ (I : Ò ι) (a : ℝ) (r : ι → ℝ) (b : ℝ) (z : Æ ↥(Iᶜ : Ò ι)) : Æ ι :=
  Ġ 2 fun i => if c : i ∈ I then a * r i else -b * z ⟨i,ž.mpr c⟩
lemma 𝕰 (I : Ò ι) (a : ℝ) (r : ι → ℝ) (b : ℝ) (z : Æ ↥(Iᶜ : Ò ι)) {i : ι} (c : i ∈ I) :
    ŷ I a r b z i = a * r i := by simp [ŷ,c]
lemma ἃ (I : Ò ι) (a : ℝ) (r : ι → ℝ) (b : ℝ) (z : Æ ↥(Iᶜ : Ò ι)) (i : ↥(Iᶜ : Ò ι)) :
    ŷ I a r b z i.val = -b * z i := by simp [ŷ,ž.mp i.2]
lemma ὡ {I} (j : I.Nonempty) {a d : ℝ} (g : 0 < a) {r : ι → ℝ} (f : ∀ i ∈ I, 0 < r i)
    (z : Æ ↥(Iᶜ : Ò ι)) : ŷ I a r d z ≠ 0 := fun h => by
  obtain ⟨i,c⟩ := j; have b := Ć (fun v : Æ ι => v i) h; rw [𝕰 _ _ _ _ _ c] at b; exact ĥ (ř g (f i c)) b
lemma ᾠ {I} {m y t : ℝ} (n : m + y = 1) {a r : ι → ℝ}
    (p : ∀ i ∉ I, a i = 0) (q : ∀ i ∉ I, r i = 0) (s : ∑ i, a i = 1) (u : ∑ i, r i = 1)
    {b z} (w : ∑ i, b i = 1) (x : ∑ i, z i = 1) (o : ŷ I m a y b = t • ŷ I (1/2:ℝ) r (1/2:ℝ) z) :
    t = 1 ∧ m = 1/2 ∧ y = 1/2 ∧ a = r ∧ b = z := by
  have c (i) (l : i ∈ I) : m * a i = t * ((1/2:ℝ) * r i) := by
    simpa only [υ,ġ,𝕰 _ _ _ _ _ l] using Ć (fun v : Æ ι => v i) o
  have d (i : ↥(Iᶜ : Ò ι)) : -y * b i = t * (-(1/2:ℝ) * z i) := by
    simpa only [υ,ġ,ἃ] using Ć (fun v : Æ ι => v i.val) o
  have e : ∑ i ∈ I, a i = 1 := by rw [← s]; exact 𝓐 (Γ I) fun i _ l => p i l
  have f : ∑ i ∈ I, r i = 1 := by rw [← u]; exact 𝓐 (Γ I) fun i _ l => q i l
  have B : m = t*(1/2:ℝ) := by simpa only [← Ũ,e,f,Į] using į (s₁ := I) rfl c
  have A : -y = t*(-(1/2:ℝ)) := by
    simpa only [← Ũ,w,x,Į] using Ć (fun v : ↥(Iᶜ : Ò ι) → ℝ => ∑ i, v i) (funext d)
  have g : t = 1 := by linarith
  have j : m = 1/2 := by linarith
  have k : y = 1/2 := by linarith
  refine ⟨g,j,k,funext fun i => ?_,𝔥 fun i => by have h := d i; rw [g,k] at h; linarith⟩
  by_cases l : i ∈ I
  · have h := c i l; rw [g,j] at h; linarith
  · rw [p i l,q i l]
end
section
variable {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι]
omit [þ ν] [ć ν] [þ ι] in
lemma û.ᾂ {f : Æ ν → ι → ℝ} (h : û f) {I}
    (a : ∀ u : Æ ν, ‖u‖ = 1 → I ⊆ đ f u → đ f u = I) {u} (b : ‖u‖ = 1) (l : u ∈ Ζ f I) :
    ∀ i ∉ I, f u i = 0 := fun i c => by
  have j : đ f u = I := a u b fun i e => (ĵ f u i).mpr (by simpa only [𝔔 f b] using l i e)
  apply Ň _ (h.ý u b i); by_contra d
  exact c (j ▸ (ĵ f u i).mpr (lt_of_not_ge d))
omit [ć ν] in
lemma ᾶ {A} (a : A ∈ ğ ν) : ą A⁺ + ą A⁻ = 1 := by rw [← 𝖇,𝖑 A a.1]; exact a.2
lemma û.𝕾 {f : Æ ν → ι → ℝ} (m : û f) {I}
    (h : ∀ u : Æ ν, ‖u‖ = 1 → I ⊆ đ f u → đ f u = I) {w c A} (k : ė A) (l : A ∈ 𝓇 f I w c) :
    ŷ I (ą A⁺) (f (ě w A)) (ą A⁻) (𝒥 f I (ş A)) = Ġ 2 (ē f A) := by
  have o := 𝔑 l; have p := 𝓵 l; have q := l.2.2.2.1
  have s := (m.kK k o (𝓺 l.2.1) (𝓹 l.2.1 l.2.2.1)).2.2
  have a : ģ f A⁻ = ą A⁻ • ģ f (ş A) := (Ć (ģ f) (ᾭ (ĥ q)).symm).trans (𝕄 f p.1 q.le)
  have d := m.ᾂ h o l.2.2.2.2.1; have e := m.𝓻 I l.2.2.2.2.1
  apply 𝔥; intro i; change ŷ I _ _ _ _ i = ē f A i; rw [s,a]
  by_cases n : i ∈ I
  · rw [𝕰 _ _ _ _ _ n]; simp only [𝔬,Α,ġ,m.ek e p.1 p.2.2 n,Ç,ζ]
  · rw [ἃ I _ _ _ _ ⟨i,ž.mpr n⟩]; simp only [𝔬,Α,ġ,d i n,Ç,å]; exact neg_mul _ _
lemma û.k9 {f : Æ ν → ι → ℝ} (l : û f) {I : Ò ι} (N : I.Nonempty) [ć ↥(Iᶜ : Ò ι)]
    (p : ∀ u : Æ ν, ‖u‖ = 1 → I ⊆ đ f u → đ f u = I)
    {w : Æ ν} (Y : ‖w‖ = 1) (q : ∀ i ∈ I, 0 < f w i)
    {r : ι → ℝ} (Z : ∀ i ∈ I, 0 < r i) (s : ∀ i ∉ I, r i = 0) (t : ∑ i, r i = 1)
    {z : Æ ↥(Iᶜ : Ò ι)} (C : ∀ i, 0 < z i) (x : ∑ i, z i = 1)
    {A : ü ν} (S : A ∈ ğ ν) {d : ℝ} (M : 0 < d) (R : Ġ 2 (ē f A) = d • ŷ I (1/2:ℝ) r (1/2:ℝ) z) :
    IsUnit A ∧ Ο A ∧ (ú ν) A⁺ w ≠ 0 ∧ 0 < ą A⁻ ∧ ě w A ∈ Ł f w r := by
  have a (i) (y : i ∈ I) : 0 < ē f A i := by
    have B := Ć (fun v : Æ ι => v i) R; change ē f A i = d * ŷ I _ _ _ _ i at B
    rw [B,𝕰 _ _ _ _ _ y]; exact ř M (ř (by norm_num) (Z i y))
  have b (i : ↥(Iᶜ : Ò ι)) : ē f A i.val < 0 := by
    have B := Ć (fun v : Æ ι => v i.val) R; change ē f A i.val = d * ŷ I _ _ _ _ i.val at B
    rw [B,ἃ]; exact mul_neg_of_pos_of_neg M (mul_neg_of_neg_of_pos (by norm_num) (C i))
  have c : IsUnit A := l.jN S.1 fun i => if y : i ∈ I then ĥ (a i y) else ne_of_lt (b ⟨i,ž.mpr y⟩)
  obtain ⟨i,y⟩ := N
  have e : Ο A := l.g1 Y q (fun j O => (b ⟨j,ž.mpr O⟩).le) ⟨i,a i y⟩
  have g : (ú ν) A⁺ w ≠ 0 := by
    obtain ⟨u,o,n,H,L⟩ := e
    exact ῡ ⟨u,o,n,H,L⟩ o H L fun h => l.𝒦 w u Y o h i ⟨q i y,(l.ej o H L i).mp (a i y)⟩
  have o := 𝕆 g
  have G : ě w A ∈ Ζ f I := fun j O => by rw [𝔔 f o]; exact (l.ej o (𝓺 e) (𝓹 e g) j).mp (a j O)
  have J : 0 < ą A⁻ := ((l.mD A _).mp (b (É ↥(Iᶜ : Ò ι)))).trans_le
    (by rw [← l.𝕋 (Θ A)]; exact single_le_sum (fun j _ => l.𝓎 A⁻ j) (Ω _))
  have m : A ∈ 𝓇 f I w (ě w A) := ⟨c,e,g,J,G,ῳ (l.dr I G)⟩
  obtain ⟨-,-,-,D,-⟩ := ᾠ (ᾶ S) (l.ᾂ p o G) s (l.𝒩 _ o) t (l.ἤ (l.𝓻 I G) (𝓵 m)) x ((l.𝕾 p S.1 m).trans R)
  exact ⟨c,e,g,J,o,D,(Ἃ e g).le⟩
end
def Ν {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι] (f : Æ ν → ι → ℝ) (I : Ò ι) (c : Æ ν)
    (g : ü ν → Æ ↥(Iᶜ : Ò ι)) (t : ℝ) (u : Æ ν) (Q : ü ν) :=
  𝒥 f I (ż c u (Ŷ c u t) Q) + t • (g (Ī (ĝ c u) Q) - 𝒥 f I (Ī (ĝ c u) Q))
lemma Ὺ {κ X Y : Type*} [Ā κ] [𝓅 X] [𝓅 Y] [AddCommMonoid Y] {T : κ → Set X}
    (n : ∀ i, Ō (T i)) (g : 𝓦 fun i j => π (T i) (T j)) (F : κ → ℝ × X → Y) (o : ∀ i, Đ (F i) (Ĕ ×ˢ T i)) :
    Đ (fun p : ℝ × X => ∑ i, if p.2 ∈ T i then F i p else 0) (Ĕ ×ˢ ⋃ i, T i) := fun p h => by
  have a (i) (q : ℝ × X) (m : q.2 ∈ T i) : (∑ j, if q.2 ∈ T j then F j q else 0) = F i q :=
    (𝓀 i (fun j _ f => Ã fun c => Β.mp (g f) c m) (fun c => (c (Ω _)).elim)).trans (Â m)
  obtain ⟨i,b⟩ := 𝓚.mp h.2
  have l : ∀ᶠ q in 𝓝 p, q.2 ∈ T i := Ķ.continuousAt.preimage_mem_nhds ((n i).mem_nhds b)
  refine ((o i p ⟨h.1,b⟩).mono_of_mem_nhdsWithin (by
    filter_upwards [𝕏 Ë l,self_mem_nhdsWithin] with q r d; exact ⟨d.1,r⟩)).congr_of_eventuallyEq
    (by filter_upwards [𝕏 Ë l] with q r using a i q r) (a i p b)
lemma û.mv {ν ι κ : Type*} [Ā ν] [LinearOrder ν] [ć ν] [Ā ι] [þ ι] [Ā κ]
    {f : Æ ν → ι → ℝ} (M : û f) (ᾏ : Ċ (ķ ν) = Ċ ι) (𝓨 : 1 < Ċ ι)
    {I : Ò ι} (Ŵ : I.Nonempty) [ć ↥(Iᶜ : Ò ι)]
    (𝕤 : ∀ u : Æ ν, ‖u‖ = 1 → I ⊆ đ f u → đ f u = I)
    {w : Æ ν} (𝖔 : ‖w‖ = 1) (𝖘 : ∀ i ∈ I, 0 < f w i)
    {r : ι → ℝ} (Λ : ∀ i ∈ I, 0 < r i) (𝔲 : ∀ i ∉ I, r i = 0) (𝖗 : ∑ i, r i = 1)
    (c : κ → Æ ν) (Œ : ∀ j, c j ∈ Ζ f I) (Ľ : ∀ j, ‖c j‖ = 1)
    (Ὀ : 𝓦 fun i j => π (ŏ (Ĩ (Ť f I) (c i))) (ŏ (Ĩ (Ť f I) (c j))))
    (Y : Ł f w r ⊆ ⋃ j, ŏ (Ĩ (Ť f I) (c j)))
    {ε : ℝ} (hε : 0 < ε) (g : κ → ü ν → Æ ↥(Iᶜ : Ò ι))
    (𝕝 : ∀ j, Ē (g j)) (𝓮 : ∀ j, ∀ Q ∈ Ρ (c j), ∑ i, g j Q i = 1)
    (𝒾 : ∀ j, ∀ Q ∈ Ρ (c j), ‖g j Q - 𝒥 f I Q‖ < ε)
    (z : Æ ↥(Iᶜ : Ò ι)) (Ű : ∀ i, ε < z i) (Ψ : ∑ i, z i = 1)
    (𝕟 : ∀ j, ∀ Q ∈ Ρ (c j), g j Q ≠ z) : False := by
  have İ (j) {u} (𝖜 : ‖u‖ = 1) {Q} (ő : Q ∈ Ρ u) : Ī (ĝ (c j) u) Q ∈ Ρ (c j) :=
    ⟨ὲ _ ő.1,by rw [Ὴ,ő.2.1],by simpa only [Ἁ ((Ľ j).trans 𝖜.symm)] using ἑ (ĝ (c j) u) ő.2.2⟩
  have į (j) {u} (𝖜 : ‖u‖ = 1) (𝒳 : u ∈ Ĩ (Ť f I) (c j)) {t} (D : t ∈ Set.Icc 0 1) {Q} (ő : Q ∈ Ρ u) :
      ż (c j) u (Ŷ (c j) u t) Q ∈ Ρ (Ŷ (c j) u t) :=
    ⟨nZ _ _ _ ő.1,by rw [pq,ő.2.1],p0 ((Ľ j).trans 𝖜.symm) ((Ľ j).trans (ᾤ (𝕼 Ŵ (Œ j)) (M.𝓻 I (Œ j)) 𝒳 D).symm) ő.2.2⟩
  have ζ (j) : Đ (fun p : ℝ × Æ ν × ü ν => Ν f I (c j) (g j) p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Set.Icc 0 1 ∧ ‖p.2.1‖ = 1 ∧ p.2.1 ∈ Ĩ (Ť f I) (c j) ∧ p.2.2 ∈ Ρ p.2.1} := by
    have a := M.𝓻 I (Œ j); have b := 𝕼 Ŵ (Œ j)
    let T : Set (ℝ × Æ ν × ü ν) := {p | p.1 ∈ Set.Icc 0 1 ∧ ‖p.2.1‖ = 1 ∧ p.2.1 ∈ Ĩ (Ť f I) (c j) ∧ p.2.2 ∈ Ρ p.2.1}
    have 𝔉 : Đ (fun p : ℝ × Æ ν × ü ν => Ŷ (c j) p.2.1 p.1) T :=
      Ú (g := fun p : ℝ × Æ ν => Ŷ (c j) p.2 p.1) (f := fun p : ℝ × Æ ν × ü ν => (p.1,p.2.1))
        (mw b a) (Δ.prodMk Ķ.fst).continuousOn fun _ l => ⟨l.1,l.2.2.1⟩
    have 𝔰 : Đ (fun p : ℝ × Æ ν × ü ν => ż (c j) p.2.1 (Ŷ (c j) p.2.1 p.1) p.2.2) T :=
      Ú (g := fun p : Æ ν × Æ ν × ü ν => ż (c j) p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × Æ ν × ü ν => (p.2.1,Ŷ (c j) p.2.1 p.1,p.2.2))
        (jS (c j)) (Ķ.fst.continuousOn.prodMk (𝔉.prodMk Ķ.snd.continuousOn))
        fun _ l => ⟨ὣ b a l.2.2.1,ὣ b a (ὔ b a l.2.2.1 l.1)⟩
    have 𝔱 : Đ (fun p : ℝ × Æ ν × ü ν => Ī (ĝ (c j) p.2.1) p.2.2) T :=
      (eN (c j)).comp Ķ.continuousOn fun _ l => ὣ b a l.2.2.1
    exact ((M.ᾅ I).comp 𝔰 fun _ l => (į j l.2.1 l.2.2.1 l.1 l.2.2.2).1).add
      (Δ.continuousOn.smul (((𝕝 j).comp_continuousOn 𝔱).sub ((M.ᾅ I).comp 𝔱 fun _ l => (İ j l.2.1 l.2.2.2).1)))
  let S : κ → Set (ğ ν) := fun j => {A | A.val ∈ 𝓇 f I w (c j)}
  let U : Set (ğ ν) := ⋃ j, S j
  let 𝓳 : ū f w r → ğ ν := fun p => ⟨(1/2:ℝ) • Ă p.val.1 - (1/2:ℝ) • p.val.2,qP p.2.1.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2⟩
  let 𝔩 : κ → Set (ū f w r) := fun j => {p | p.val.1 ∈ ŏ (Ĩ (Ť f I) (c j))}
  let 𝓁 : ℝ × ū f w r → Æ ↥(Iᶜ : Ò ι) := fun p => ∑ j, if p.2 ∈ 𝔩 j then Ν f I (c j) (g j) p.1 p.2.val.1 p.2.val.2 else 0
  have ź (p : ū f w r) (j) (l : p.val.1 ∈ ŏ (Ĩ (Ť f I) (c j))) (t : ℝ) : 𝓁 (t,p) = Ν f I (c j) (g j) t p.val.1 p.val.2 :=
    (𝓀 j (fun i _ ĳ => Ã fun h => Β.mp (Ὀ ĳ) h l) (fun h => (h (Ω _)).elim)).trans (Â l)
  let C : Set (ğ ν) := {A | ∃ p : ū f w r, 𝓳 p = A ∧ ∃ t ∈ Ĕ, 𝓁 (t,p) = z}
  let K : ℝ × ğ ν → Æ ι := fun p => ∑ j, if p.2 ∈ S j then ŷ I (ą p.2.val⁺) (f (ě w p.2.val)) (ą p.2.val⁻) (Ν f I (c j) (g j) p.1 (ě w p.2.val) (ş p.2.val)) else 0
  let H : ğ ν → Æ ι := fun A => Ġ 2 (ē f A.val)
  let y := ŷ I (1/2:ℝ) r (1/2:ℝ) z
  let B : Set (Æ ι) := {v | ∃ d : ℝ, 0 < d ∧ v = d • y}
  have ņ (j) : Ō (S j) := M.qc I w (c j) 𝓧 ı fun A => A.2.1
  have Θ : 𝓦 fun i j => π (S i) (S j) := fun _ _ 𝖜 => Β.mpr fun _ F hB => Β.mp (Ὀ 𝖜) F.2.2.2.2.2 hB.2.2.2.2.2
  have Ţ (j) (A : ğ ν) (F : A ∈ S j) (t : ℝ) :
      K (t,A) = ŷ I (ą A.val⁺) (f (ě w A.val)) (ą A.val⁻) (Ν f I (c j) (g j) t (ě w A.val) (ş A.val)) :=
    (𝓀 j (fun i _ ĳ => Ã fun h => Β.mp (Θ ĳ) h F) (fun h => (h (Ω _)).elim)).trans (Â F)
  have 𝓔 : Đ K (Ĕ ×ˢ U) := Ὺ ņ Θ _ fun j => by
    let T : Set (ℝ × ğ ν) := Ĕ ×ˢ S j
    have 𝕨 : Ē (fun p : ℝ × ğ ν => p.2.val) := ı.comp Ķ
    have 𝔂 : Đ (fun p : ℝ × ğ ν => ě w p.2.val) T := (ὺ _ 𝕨 (fun p => p.2.2.1) w).mono fun _ l => l.2.2.2.1
    have Ὁ : Đ (fun p : ℝ × ğ ν => ş p.2.val) T := (kc _ 𝕨 fun p => p.2.2.1).mono fun _ l => ĥ l.2.2.2.2.1
    have Ὃ : Đ (fun p : ℝ × ğ ν => Ν f I (c j) (g j) p.1 (ě w p.2.val) (ş p.2.val)) T :=
      Ú (g := fun p : ℝ × Æ ν × ü ν => Ν f I (c j) (g j) p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ğ ν => (p.1,ě w p.2.val,ş p.2.val)) (ζ j)
        (Δ.continuousOn.prodMk (𝔂.prodMk Ὁ)) fun _ l => ⟨l.1,𝔑 l.2,𝒸 l.2.2.2.2.2.2,𝓵 l.2⟩
    have 𝕥 : Ē (fun p : ℝ × ğ ν => ą p.2.val⁺) := 𝔜.comp (𝓞.comp_continuous 𝕨 fun p => p.2.2.1)
    have 𝓛 : Ē (fun p : ℝ × ğ ν => ą p.2.val⁻) := 𝔜.comp (ἕ.comp_continuous 𝕨 fun p => p.2.2.1)
    have 𝔒 : Đ (fun p : ℝ × ğ ν => f (ě w p.2.val)) T := (ß fun i => (M.𝓢 i).continuous).comp_continuousOn 𝔂
    refine (𝔊 2 (fun _ : ι => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    by_cases Ŝ : i ∈ I
    · simp only [Ĺ Ŝ]; exact 𝕥.continuousOn.mul ((È i).comp_continuousOn 𝔒)
    · simp only [dif_neg Ŝ]; exact 𝓛.continuousOn.neg.mul ((𝓗 2 (fun _ : ↥(Iᶜ : Ò ι) => ℝ) ⟨i,ž.mpr Ŝ⟩).comp_continuousOn Ὃ)
  have ὄ (j) {t d : ℝ} (D : t ∈ Set.Icc 0 1) (𝕙 : 0 < d) {A} (F : A ∈ ğ ν) (Ż : A ∈ 𝓇 f I w (c j))
      (σ : ŷ I (ą A⁺) (f (ě w A)) (ą A⁻) (Ν f I (c j) (g j) t (ě w A) (ş A)) = d • y) :
      ě w A ∈ Ł f w r ∧ Ν f I (c j) (g j) t (ě w A) (ş A) = z ∧ A = (1/2:ℝ) • Ă (ě w A) - (1/2:ℝ) • ş A := by
    have o := 𝔑 Ż; have O := 𝓵 Ż; have 𝒳 := M.𝓻 I (Œ j)
    have 𝕦 : (∑ i, Ν f I (c j) (g j) t (ě w A) (ş A) i) = 1 := by
      simp only [Ν,𝖉,υ,PiLp.sub_apply,ġ,𝓙]
      rw [← Ũ,Ἶ,M.ἤ (Ῡ _ _ (ὔ (𝕼 Ŵ (Œ j)) 𝒳 (𝒸 Ż.2.2.2.2.2) D)) (į j o (𝒸 Ż.2.2.2.2.2) D O),
        𝓮 j _ (İ j o O),M.ἤ 𝒳 (İ j o O)]; ring
    obtain ⟨-,e1',h1',L,𝒯⟩ := ᾠ (ᾶ F) (M.ᾂ 𝕤 o Ż.2.2.2.2.1) 𝔲 (M.𝒩 _ o) 𝖗 𝕦 Ψ σ
    exact ⟨⟨o,L,(Ἃ Ż.2.1 Ż.2.2.1).le⟩,𝒯,(mL F.1 Ż.2.1 Ż.2.2.1 Ż.2.2.2.1).trans (by rw [e1',h1'])⟩
  have 𝒲 : Η C := by
    let : CompactSpace (ū f w r) := isCompact_iff_compactSpace.mp (M.qp w r)
    have 𝓃 : Đ 𝓁 (Ĕ ×ˢ univ) := by
      rw [show (univ : Set (ū f w r)) = ⋃ j, 𝔩 j from (eq_univ_of_forall fun p : ū f w r => by obtain ⟨j,m⟩ := mem_iUnion.mp (Y p.2.1); exact mem_iUnion.mpr ⟨j,m⟩).symm]
      refine Ὺ (fun j => isOpen_interior.preimage ı.fst) (fun _ _ a => Β.mpr fun _ l hq => Β.mp (Ὀ a) l hq) _ fun j => ?_
      exact Ú (g := fun p : ℝ × Æ ν × ü ν => Ν f I (c j) (g j) p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ū f w r => (p.1,p.2.val.1,p.2.val.2)) (ζ j)
        (Δ.prodMk ((ı.comp Ķ).fst.prodMk (ı.comp Ķ).snd)).continuousOn fun p l => ⟨l.1,p.2.2.1.1,𝒸 l.2,p.2.2.2⟩
    have ř : Η ((Ĕ ×ˢ (univ : Set (ū f w r))) ∩ 𝓁 ⁻¹' {z}) :=
      ((isCompact_Icc.prod î) : Η (Ĕ ×ˢ (univ : Set (ū f w r)))).of_isClosed_subset
        (𝓃.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_singleton) inter_subset_left
    have 𝓖 : Ē 𝓳 := Continuous.subtype_mk
      (((Ĉ : Ē fun _ : ū f w r => (1/2:ℝ)).smul (ᾯ.comp ı.fst)).sub ((Ĉ : Ē fun _ : ū f w r => (1/2:ℝ)).smul ı.snd)) _
    rw [show C = (fun q : ℝ × ū f w r => 𝓳 q.2) '' ((Ĕ ×ˢ (univ : Set (ū f w r))) ∩ 𝓁 ⁻¹' {z}) by
      ext A; exact ⟨fun ⟨p,l,t,D,𝓰⟩ => ⟨(t,p),⟨⟨D,mem_univ _⟩,𝓰⟩,l⟩,fun ⟨⟨t,p⟩,⟨⟨D,_⟩,𝓰⟩,l⟩ => ⟨p,l,t,D,𝓰⟩⟩]
    exact ř.image (𝓖.comp Ķ)
  have 𝔃 : C ⊆ U := by
    rintro A ⟨p,rfl,t,D,he⟩
    obtain ⟨j,m⟩ := mem_iUnion.mp (Y p.2.1)
    have 𝓴 := (ź p j m t).symm.trans he
    have 𝖜 : IsUnit (Ă p.val.1 + p.val.2) := by
      by_contra 𝓱
      have 𝒳 := M.𝓻 I (Œ j); have Γ := ὔ (𝕼 Ŵ (Œ j)) 𝒳 (𝒸 m) D
      have O := į j p.2.1.1 (𝒸 m) D p.2.2
      obtain ⟨i,J,𝓚⟩ := M.nj (Ῡ _ _ Γ) O.1 fun h => 𝓱 ((mV ((Ľ j).trans p.2.1.1.symm) ((Ľ j).trans (ᾤ (𝕼 Ŵ (Œ j)) 𝒳 (𝒸 m) D).symm)).mp h)
      have 𝕣 : |(g j (Ī (ĝ (c j) p.val.1) p.val.2) - 𝒥 f I (Ī (ĝ (c j) p.val.1) p.val.2)) ⟨i,J⟩| < ε :=
        ὁ (by simpa only [Ι] using PiLp.norm_apply_le (g j (Ī (ĝ (c j) p.val.1) p.val.2) - 𝒥 f I (Ī (ĝ (c j) p.val.1) p.val.2)) ⟨i,J⟩) (𝒾 j _ (İ j p.2.1.1 p.2.2))
      have F := Ć (fun v : Æ ↥(Iᶜ : Ò ι) => v ⟨i,J⟩) 𝓴
      change ģ f (ż (c j) p.val.1 (Ŷ (c j) p.val.1 t) p.val.2) i + t * ((g j (Ī (ĝ (c j) p.val.1) p.val.2) - 𝒥 f I (Ī (ĝ (c j) p.val.1) p.val.2)) ⟨i,J⟩) = z ⟨i,J⟩ at F
      rw [𝓚,𝒴] at F; have := Ű ⟨i,J⟩; have := (abs_lt.mp 𝕣).2; have := 𝔭 this.le D.1; nlinarith [D.2]
    exact mem_iUnion.mpr ⟨j,q2 p.2.1.1 (M.ᾆ Ŵ 𝖔 𝖘 Λ p.2.1) (Ἅ Λ p.2.1) m p.2.2 𝖜⟩
  have 𝕣 : Ē H := (𝔊 2 _).comp (M.ἧ.comp_continuous ı fun A => A.2.1)
  have 𝔄 (A : ğ ν) : H A ≠ 0 := fun h => Ὠ A.2 ((M.𝕌 A.2.1).mp (Χ 2 h))
  have 𝓯 (A) (F : A ∈ U) : K (0,A) = H A := by
    obtain ⟨j,m⟩ := mem_iUnion.mp F; rw [Ţ j A m 0]
    simpa only [Ν,ŀ,ľ,r6 (c j) _ (𝔑 m),pV] using M.𝕾 𝕤 A.2.1 m
  have 𝒽 (t) (D : t ∈ Ĕ) (A) (F : A ∈ U) : K (t,A) ≠ 0 := by
    obtain ⟨j,m⟩ := mem_iUnion.mp F; rw [Ţ j A m t]
    exact ὡ Ŵ (𝓺 m.2.1) (fun i Ŝ => by simpa only [𝔔 f (𝔑 m)] using m.2.2.2.2.1 i Ŝ) _
  let : CompactSpace (ğ ν) := isCompact_iff_compactSpace.mp pF
  obtain ⟨q,ὅ,-,𝖙,𝖛⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen 𝒲 (isOpen_iUnion ņ) 𝔃
  let G : ℝ × ğ ν → Æ ι := fun p => if p.2 ∈ U then K (p.1 * q p.2,p.2) else H p.2
  have 𝔍 (t) (D : t ∈ Ĕ) (A : ğ ν) : t * q A ∈ Ĕ := ⟨Ź D.1 (𝖛 A).1,(𝖕 D.2 (𝖛 A).1).trans (by simpa using (𝖛 A).2)⟩
  have 𝔈 : Đ G (Ĕ ×ˢ univ) := fun p l => by
    by_cases Z : p.2 ∈ U
    · have 𝓕 : Đ (fun o : ℝ × ğ ν => K (o.1 * q o.2,o.2)) (Ĕ ×ˢ U) :=
        𝓔.comp ((Δ.mul (q.continuous.comp Ķ)).prodMk Ķ).continuousOn fun o 𝓅 => ⟨𝔍 o.1 𝓅.1 o.2,𝓅.2⟩
      have Γ : ∀ᶠ o in 𝓝 p, o.2 ∈ U := Ķ.continuousAt.preimage_mem_nhds ((isOpen_iUnion ņ).mem_nhds Z)
      refine ((𝓕 p ⟨l.1,Z⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [𝕏 Ë Γ,self_mem_nhdsWithin] with o 𝓅 Ŝ
        exact ⟨Ŝ.1,𝓅⟩)).congr_of_eventuallyEq ?_ (by simp [G,Z])
      filter_upwards [𝕏 Ë Γ] with o 𝓅 using by simp [G,𝓅]
    · have Γ : ∀ᶠ o in 𝓝 p, o.2 ∉ tsupport q :=
        Ķ.continuousAt.preimage_mem_nhds ((isClosed_tsupport q).isOpen_compl.mem_nhds fun h => Z (𝖙 h))
      refine (𝕣.comp Ķ).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [G,Z])
      filter_upwards [𝕏 Ë Γ] with o 𝓅
      have 𝖚 : q o.2 = 0 := image_eq_zero_of_notMem_tsupport 𝓅
      by_cases 𝕞 : o.2 ∈ U <;> simp [G,𝕞,𝖚,𝓯 o.2]
  have 𝕠 (t) (D : t ∈ Ĕ) (A : ğ ν) : G (t,A) ≠ 0 := by
    by_cases Z : A ∈ U
    · simpa only [G,Â Z] using 𝒽 _ (𝔍 t D A) A Z
    · simpa only [G,Ã Z] using 𝔄 A
  let n := Ċ ι
  have 𝒿 : n ≠ 0 := by dsimp [n]; omega
  let : NeZero n := ⟨𝒿⟩
  let b := 𝓂 2 ℝ ℝ ((𝒶 _).trans (æ ᾏ))
  let ũ := 𝓂 2 ℝ ℝ (𝒶 ι)
  let 𝕢 : Ð n → ü ν := fun x => Ŋ (b.symm x)
  have 𝕧 (x) (R : x ∈ Ą n) : 𝕢 x ≠ 0 := fun h => by
    have Α : x = 0 := b.symm.injective ((𝕹 (h.trans (Ď _).symm)).trans (Ď _).symm)
    have 𝕨 := R.1; rw [Α,𝔳] at 𝕨; norm_num at 𝕨; exact 𝒿 𝕨
  let N : Ą n → ğ ν := fun x => ⟨𝔎 (𝕢 x.val),ᾜ (𝓍 _) (𝕧 _ x.2)⟩
  have 𝓭 : Ē N := (ῖ.comp_continuous (((Ἡ Ŋ).comp b.symm.continuous).comp ı) fun x => 𝕧 _ x.2).subtype_mk _
  let Μ : ℝ × Ð n → Ð n := fun p => if R : p.2 ∈ Ą n then ũ (G (p.1,N ⟨p.2,R⟩)) else 0
  have 𝔫 : Đ Μ (Ĕ ×ˢ Ą n) := 𝕡.mpr ((ũ.continuous.comp
    (𝔈.comp_continuous (ı.fst.prodMk (𝓭.comp (ı.snd.subtype_mk fun p : (Ĕ ×ˢ Ą n : Set _) => p.2.2))) fun p : (Ĕ ×ˢ Ą n : Set _) => ⟨p.2.1,mem_univ _⟩)).congr
    fun p => by simp only [𝕚,𝕛,Μ,Ĺ p.2.2])
  have Ś : ∀ p ∈ Ĕ ×ˢ Ą n, Μ p ≠ 0 := fun p l h => 𝕠 _ l.1 _ (ũ.injective (by simpa only [Μ,Ĺ l.2,Ď] using h))
  have ű : ∀ x ∈ Ą n, Μ (0,-x) = -Μ (0,x) := fun x R => by
    have 𝕨 : -x ∈ Ą n := by simpa only [Ą,𝓲,norm_neg] using R
    have 𝓪 (A : ğ ν) : G (0,A) = H A := by by_cases Z : A ∈ U <;> simp [G,Z,𝓯]
    simp only [Μ,Ĺ R,Ĺ 𝕨,𝓪,H,N,𝕢,Ū,ᾝ,𝕱,ὃ]
  have Į : y ≠ 0 := ὡ Ŵ (by norm_num) Λ z
  obtain ⟨x,R,he⟩ := ᾥ n 𝓨 Μ 𝔫 Ś ű (by rw [ũ.norm_map,Ŗ Į])
  let A := N ⟨x,R⟩
  have Ň : G (1,A) ≠ 0 := 𝕠 _ ⟨š,Ń⟩ _
  have 𝔯 : Č (G (1,A)) = Č y := ũ.injective (by rw [show ũ (Č (G (1,A))) = Č (ũ (G (1,A))) by simp only [Č,Ę,ũ.norm_map]]; simpa only [Μ,Ĺ R] using he)
  have ὂ : G (1,A) ∈ B := ⟨‖G (1,A)‖ / ‖y‖,𝒱 (Κ.mpr Ň) (Κ.mpr Į),by simpa only [Č,ů,𝓩 (Ų.mpr Ň),Ĵ,← ὀ] using Ć (‖G (1,A)‖ • ·) 𝔯⟩
  by_cases Z : A ∈ U
  · have ų : K (q A,A) ∈ B := by simpa only [G,Â Z,𝔪] using ὂ
    obtain ⟨j,m⟩ := mem_iUnion.mp Z
    have 𝒰 : A ∈ C := by
      obtain ⟨d,ś,ħ⟩ := ų; rw [Ţ j A m (q A)] at ħ
      obtain ⟨𝖖,𝓴,F⟩ := ὄ j (𝖛 A) ś A.2 m ħ
      exact ⟨⟨(ě w A.val,ş A.val),𝖖,𝓵 m⟩,𝒻 F.symm,q A,𝖛 A,(ź _ j m.2.2.2.2.2 (q A)).trans 𝓴⟩
    rw [show q A = 1 from ὅ 𝒰] at ų
    obtain ⟨d,ś,ħ⟩ := ų; rw [Ţ j A m 1] at ħ
    obtain ⟨-,𝓴,-⟩ := ὄ j ⟨š,Ń⟩ ś A.2 m ħ
    simp only [Ν,Ĵ,rm (c j) _ (Ľ j),𝖝 (𝓵 m).1.isSelfAdjoint ((Ľ j).trans (𝔑 m).symm) (𝓵 m).2.2] at 𝓴
    exact 𝕟 j _ (İ j (𝔑 m) (𝓵 m)) (by simpa only [add_sub_cancel] using 𝓴)
  · obtain ⟨d,ś,ħ⟩ := (by simpa only [G,Ã Z] using ὂ : H A ∈ B)
    obtain ⟨𝕥,Ŝ,𝓰,𝔮,𝓅⟩ := M.k9 Ŵ 𝕤 𝖔 𝖘 Λ 𝔲 𝖗 (fun i => hε.trans (Ű i)) Ψ A.2 ś ħ
    obtain ⟨j,m⟩ := mem_iUnion.mp (Y 𝓅)
    exact Z (mem_iUnion.mpr ⟨j,𝕥,Ŝ,𝓰,𝔮,Ἅ Λ 𝓅,m⟩)

section
variable {E : Type*} [ħ E] [Ľ ℝ E]
lemma kX {Z K : Set E} (o : Η K)
    (n : K ⊆ ŏ (Ž Z)) :
    ∃ C : Ò E, (↑C : Set E) ⊆ K ∧
      (𝓦 (fun c d : ↥C => π (ŏ (Ĩ Z c.val))
        (ŏ (Ĩ Z d.val)))) ∧
      K ⊆ ⋃ c : ↥C, ŏ (Ĩ Z c.val) := by
  obtain ⟨C,b,e⟩ := mY o n
  let g : E → Set E := fun c => ŏ (Ĩ Z c)
  have a : (↑C : Set E).SurjOn g (↑(C.image g) : Set (Set E)) := by
    intro U q
    obtain ⟨c,i,rfl⟩ := ĳ.mp q
    exact ⟨c,i,rfl⟩
  obtain ⟨D,f,h,j⟩ := exists_subset_injOn_image_eq_of_surjOn
    (↑C : Set E) (C.image g) a
  refine ⟨D,fun c i => b (f i),?_,?_⟩
  · intro c d l
    rcases k4 Z c.val d.val with he | hdj
    · exfalso
      exact l (𝒻 (h c.2 d.2 (Ć ŏ he)))
    · exact hdj.mono 𝒸 𝒸
  · intro x r
    obtain ⟨c,i,k⟩ := Set.mem_iUnion₂.mp (e r)
    have s : g c ∈ D.image g := by rw [j]; exact ĳ.mpr ⟨c,i,rfl⟩
    obtain ⟨d,p,m⟩ := ĳ.mp s
    exact 𝓚.mpr ⟨⟨d,p⟩,by change x ∈ g d; rw [m]; exact k⟩
end
section
variable {μ ν : Type*} [Ā μ] [Ā ν] [þ μ] [þ ν]
lemma 𝓊 {α β γ : Type*} [Ā β] [Ā γ] [þ β] [þ γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Ĥ (A*B) = (Ĥ A).comp (Ĥ B) := by
  apply 𝕔
  intro v
  apply 𝔥
  intro i
  change ((A*B)*ᵥ v) i = (A *ᵥ (B *ᵥ v)) i
  rw [Matrix.mulVec_mulVec]
def Ė (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) : Matrix ν μ ℝ :=
  Matrix.toEuclideanLin.symm e.toLinearMap
omit [þ ν] in
lemma 𝔚 (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (x : (Æ μ)) :
    Ĥ (Ė e) x = e x :=
  Ż (Matrix.toEuclideanLin.apply_symm_apply e.toLinearMap) x
lemma Ἐ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) :
    (Ė e)ᴴ * Ė e = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [𝓊,Ἱ]
  have a : Ĥ (Ė e) = e.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  rw [a, e.adjoint_comp_self']
  apply 𝕔
  intro x
  simp only [LinearMap.id_apply,ó,ù,ὂ]
def Ε (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) : ü μ →ₗ[ℝ] ü ν where
  toFun B := Ė e * B * (Ė e)ᴴ
  map_add' B C := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' t B := by simp only [Matrix.mul_smul,Matrix.smul_mul]; rfl
omit [þ ν] in
lemma ᾬ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {B} (a : 0 ≤ B) :
    0 ≤ Ε e B := ((𝓖.mp a).mul_mul_conjTranspose_same _).nonneg
lemma ᾦ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (B : ü μ) :
    ą (Ε e B) = ą B := by
  change ą (Ė e * B * (Ė e)ᴴ) = ą B
  rw [ą,Matrix.trace_mul_comm,← 𝔯,Ἐ,Matrix.one_mul]
lemma qm (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (B : ü μ) (x : (Æ μ)) :
    ì (n := ν) (𝕜 := ℝ) (Ε e B) (e x) =
      e (ì (n := μ) (𝕜 := ℝ) B x) := by
  change Ĥ (Ε e B) (e x) = e (Ĥ B x)
  change Ĥ (Ė e * B * (Ė e)ᴴ) (e x) = _
  rw [𝓊,𝓊]
  change Ĥ (Ė e)
    (Ĥ B (Ĥ (Ė e)ᴴ (e x))) = _
  have a : Ĥ (Ė e)ᴴ (e x) = x := by
    rw [← 𝔚 e x]
    change ((Ĥ (Ė e)ᴴ).comp
      (Ĥ (Ė e))) x = x
    rw [← 𝓊,Ἐ]
    simp only [ó,ù,ὂ]
  rw [a,𝔚]
lemma ᾫ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (B : ü μ) {u}
    (a : ∀ x : (Æ μ), ⟪u,e x⟫ = 0) :
    ì (n := ν) (𝕜 := ℝ) (Ε e B) u = 0 := by
  have b : Ĥ (Ė e)ᴴ u = 0 := by
    apply ext_inner_left ℝ
    intro x
    rw [𝕤,Ἱ]
    change ⟪x,(Ĥ (Ė e)).adjoint u⟫ = 0
    rw [LinearMap.adjoint_inner_right,𝔚,𝔮]
    exact a x
  change Ĥ (Ė e * B * (Ė e)ᴴ) u = 0
  rw [𝓊]
  change Ĥ (Ė e * B) (Ĥ (Ė e)ᴴ u) = 0
  rw [b,Ď]
def ī (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) : ü ν →ₗ[ℝ] ü μ where
  toFun Q := (Ė e)ᴴ * Q * Ė e
  map_add' Q R := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' t Q := by simp only [Matrix.mul_smul,Matrix.smul_mul]; rfl
omit [þ ν] in
lemma Ὑ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {Q} (a : 0 ≤ Q) :
    0 ≤ ī e Q :=
  ((𝓖.mp a).conjTranspose_mul_mul_same _).nonneg
lemma j7 (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (x : (Æ μ)) :
    Ĥ (Ė e)ᴴ (e x) = x := by
  rw [← 𝔚 e x]
  change ((Ĥ (Ė e)ᴴ).comp
    (Ĥ (Ė e))) x = x
  rw [← 𝓊,Ἐ]
  simp only [ó,ù,ὂ]
lemma Ὣ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {Q}
    (g : ė Q)
    (h : Ř (Ĥ Q) ≤ Ř e.toLinearMap) :
    Ε e (ī e Q) = Q := by
  let T := Ė e
  have a : (T * Tᴴ) * Q = Q := by
    apply Matrix.toEuclideanLin.injective
    apply 𝕔
    intro v
    obtain ⟨x,c⟩ := h (𝖎 (Ĥ Q) v)
    change e x = Ĥ Q v at c
    rw [𝓊,𝓊]
    change Ĥ T (Ĥ Tᴴ (Ĥ Q v)) = _
    rw [← c,j7,𝔚]
  have b : Q * (T*Tᴴ) = Q := by
    have f := Ć Matrix.conjTranspose a
    rw [ἳ,ἳ,Matrix.conjTranspose_conjTranspose] at f
    simpa only [← 𝖏,g.star_eq] using f
  change T * (Tᴴ * Q * T) * Tᴴ = Q
  calc
    _ = ((T*Tᴴ)*Q)*(T*Tᴴ) := by simp only [𝔯]
    _ = Q := by rw [a,b]
lemma ᾛ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {Q}
    (a : ė Q)
    (b : Ř (Ĥ Q) ≤ Ř e.toLinearMap) :
    ą (ī e Q) = ą Q := by
  rw [← ᾦ e,Ὣ e a b]
end

section
variable {ν : Type*} [Ā ν] [LinearOrder ν]
def 𝔐 : ü ν →ₗ[ℝ] Æ (ķ ν) where
  toFun Q := Ġ 2 (fun p => Q p.val.1 p.val.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [Ā ν] in
lemma Ῥ {Q : ü ν} (b : ė Q) :
    Ŋ (𝔐 Q) = Q := by
  ext i j
  change (if h : i ≤ j then Q i j else Q j i) = Q i j
  split_ifs with h
  · rfl
  · have a := Ć (fun B : ü ν => B i j) b.star_eq
    simpa only [𝖏,Ἵ,Õ] using a
end
lemma ὗ (k : ℕ) {u} (f : ‖u‖ = 1) :
    ∃ e : Ð k →ₗᵢ[ℝ] Ð (k+1),
      (∀ x, ⟪u,e x⟫ = 0) ∧
      (∀ v, ⟪u,v⟫ = 0 → ∃ x, e x = v) := by
  let W := (𝓥 ℝ {u})ᗮ
  have a : u ≠ 0 := by intro h; simp [h] at f
  have c : Module.finrank ℝ W = k := by
    let : Fact (Module.finrank ℝ (Ð (k+1)) = k+1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton a
  let b := (ô ℝ W).reindex (æ c)
  refine ⟨W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry,?_,?_⟩
  · intro x
    exact (Ἢ.mp (b.repr.symm x).2)
  · intro v g
    have d := Ἢ.mpr g
    refine ⟨b.repr ⟨v,d⟩,?_⟩
    change (b.repr.symm (b.repr ⟨v,d⟩)).val = v
    rw [ὅ]

def θ (ι : Type*) [Ā ι] : Æ ι := Ġ 2 fun _ => (Ċ ι : ℝ)⁻¹
lemma ῇ (ι : Type*) [Ā ι] [ć ι] : ∑ i, θ ι i = 1 := by
  simp only [θ,𝓓,𝔦,Î]; exact 𝓩 (Nat.cast_ne_zero.mpr (ĥ 𝕗))
lemma û.dn {k : ℕ} {ι : Type*} [Ā ι] [þ ι] {f : Ð (k+1) → ι → ℝ} (b : û f)
    (r : Ċ (ķ (Fin (k+1))) = Ċ ι) (𝓴 : 1 < Ċ ι) {w} (B : ‖w‖ = 1)
    (s : ∀ u : Ð (k+1), ‖u‖ = 1 → đ f w ⊆ đ f u → đ f u = đ f w) :
    Ċ ↥((đ f w)ᶜ : Ò ι) ≤ Ċ (ķ (Fin k)) := by
  by_contra Λ; have ő : Ċ (ķ (Fin k)) < Ċ ↥((đ f w)ᶜ : Ò ι) := lt_of_not_ge Λ
  let I := đ f w; have 𝓁 := b.𝖀 B
  have A : ∀ i ∈ I, 0 < f w i := fun i Ď => (ĵ f w i).mp Ď
  have 𝓰 : ∀ i ∉ I, f w i = 0 := fun i Ď => Ň (not_lt.mp fun Γ => Ď ((ĵ f w i).mpr Γ)) (b.ý w B i)
  obtain ⟨C,𝔽,𝔶,Ψ⟩ := kX (b.ᾃ w (f w)) fun u ņ => b.dr I (Ἅ A ņ)
  let c : ↥C → Ð (k+1) := 𝓧
  have ĳ : ∀ j, c j ∈ Ζ f I := fun j => Ἅ A (𝔽 j.2)
  have z : ∀ j, ‖c j‖ = 1 := fun j => (𝔽 j.2).1
  let : ć ↥(Iᶜ : Ò ι) := Fintype.card_pos_iff.mp (ὁ (Nat.zero_le _) ő)
  let ε : ℝ := (2 * (Ċ ↥(Iᶜ : Ò ι) : ℝ))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  choose e he M using fun j => ὗ k (z j)
  let Œ : Æ ↥(Iᶜ : Ò ι) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, x i, map_add' := fun _ _ => by simp only [𝖉,𝓙], map_smul' := fun _ _ => by simp only [υ,ġ,Ũ,RingHom.id_apply] }
  let d : Æ ↥(Iᶜ : Ò ι) →L[ℝ] Æ ↥(Iᶜ : Ò ι) := è ℝ _ - Œ.smulRight (θ ↥(Iᶜ : Ò ι))
  have Z (j) : ∃ a : Æ (ķ (Fin k)) → Æ ↥(Iᶜ : Ò ι), ContDiff ℝ (⊤ : ℕ∞) a ∧
      (∀ x, ∑ i, a x i = 1) ∧ ∀ x, 0 ≤ Ŋ x → ą (Ŋ x) = 1 → ‖a x - 𝒥 f I (Ε (e j) (Ŋ x))‖ < ε := by
    let ň : Æ (ķ (Fin k)) → Æ ↥(Iᶜ : Ò ι) := fun x => 𝒥 f I (Ε (e j) ((Ŋ x)⁺))
    have S : Ē ň := (b.ᾅ I).comp_continuous ((Ε (e j)).continuous_of_finiteDimensional.comp
      (𝓞.comp_continuous Ŋ.continuous_of_finiteDimensional fun x => 𝓍 x)) fun x => ᾬ (e j) (ź _)
    obtain ⟨Ł,𝖜,Ż,-⟩ := S.exists_contDiff_approx (⊤ : ℕ∞) (Ĉ : Ē fun _ => ε / (‖d‖ + 1)) fun _ => 𝒱 hε (by positivity)
    refine ⟨fun x => d (Ł x) + θ _,(d.contDiff.comp 𝖜).add contDiff_const,fun x => by
      change Œ (d (Ł x) + θ _) = 1
      simp only [d,Ñ,Ö,ContinuousLinearMap.smulRight_apply,Ŵ,Μ,Ę,show Œ (θ _) = 1 from ῇ _,ġ,Į,𝓭,𝒴],
      fun x y ų => ?_⟩
    have 𝖛 : Œ (ň x) = 1 := by
      change ∑ i, 𝒥 f I (Ε (e j) ((Ŋ x)⁺)) i = 1; rw [(CFC.posPart_eq_self _).mpr y]
      exact b.ἤ (b.𝓻 I (ĳ j)) ⟨ᾬ _ y,(ᾦ _ _).trans ų,ᾫ (e j) _ (he j)⟩
    have h2 : d (Ł x) + θ _ - ň x = d (Ł x - ň x) := by
      rw [Μ]; have Ţ : d (ň x) + θ _ = ň x := by simp only [d,Ñ,Ö,ContinuousLinearMap.smulRight_apply,𝖛,Ĵ,sub_add_cancel]
      calc d (Ł x) + θ _ - ň x = d (Ł x) + θ _ - (d (ň x) + θ _) := by rw [Ţ]
        _ = _ := by abel
    have Ţ : ‖Ł x - ň x‖ < ε / (‖d‖ + 1) := by simpa only [𝖔] using Ż x
    have Ū : ‖d (Ł x) + θ _ - ň x‖ < ε := by
      rw [h2]; have 𝓀 := (d.le_opNorm (Ł x - ň x)).trans (𝔭 Ţ.le (𝓃 d))
      have 𝖘 : (‖d‖ + 1) * (ε / (‖d‖ + 1)) = ε := mul_div_cancel₀ ε (by positivity)
      nlinarith [𝒱 hε (show (0:ℝ) < ‖d‖ + 1 by positivity)]
    simpa only [ň,(CFC.posPart_eq_self _).mpr y] using Ū
  choose a l o O using Z
  let L : Æ (ķ (Fin k)) →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin k) ℝ ℝ).toContinuousLinearMap.comp (Ŋ (ν := Fin k)).toContinuousLinearMap
  let m := (ô ℝ (Æ (ķ (Fin k)))).repr
  let t := 𝓂 2 ℝ ℝ (𝒶 ↥(Iᶜ : Ò ι))
  let Ľ := Module.finrank ℝ (Æ (ķ (Fin k))); let F := Ċ ↥(Iᶜ : Ò ι)
  have š : Ľ < F := by dsimp only [Ľ,F]; rw [finrank_euclideanSpace]; exact ő
  let U : Ð Ľ →L[ℝ] ℝ := L.comp m.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let į (j : ↥C) (x : Ð Ľ) : Ð F := t (a j (m.symm x))
  let ħ (j : ↥C) (x : Ð Ľ) : Ð F := U x • į j ((U x)⁻¹ • x)
  have 𝕨 : volume (⋃ j : ↥C, ħ j '' {x | U x ≠ 0}) = 0 := measure_iUnion_null fun j => by
    let p : Ð F →L[ℝ] Ð Ľ := LinearMap.toContinuousLinearMap
      { toFun := fun x => Ġ 2 fun i => x (Fin.castLE š.le i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
    have ľ : Function.Surjective p := fun x => ⟨Ġ 2 fun i : Fin F => if h : i.val < Ľ then x ⟨i.val,h⟩ else 0,
      𝔥 fun i => by change (if Ω : i.val < Ľ then x ⟨i.val,Ω⟩ else 0) = x i; simp only [Ĺ i.isLt]⟩
    have ζ : ¬ 𝓕 p := fun h => by have := LinearMap.finrank_le_finrank_of_injective (f := p.toLinearMap) h; simp only [finrank_euclideanSpace_fin] at this; omega
    have ı : ∀ x ∈ {x | U x ≠ 0}, DifferentiableAt ℝ (ħ j) x := fun x T =>
      U.differentiableAt.smul (((t.toContinuousLinearEquiv.contDiff.comp ((l j).comp m.symm.toContinuousLinearEquiv.contDiff)).differentiable (by simp)).differentiableAt.comp x
        ((U.differentiableAt.inv T).smul differentiableAt_id))
    have Δ : (fun x => ħ j (p x)) '' (p ⁻¹' {x | U x ≠ 0}) = ħ j '' {x | U x ≠ 0} := by
      ext y; exact ⟨fun ⟨x,T,h⟩ => ⟨p x,T,h⟩,fun ⟨x,T,h⟩ => by obtain ⟨u,rfl⟩ := ľ x; exact ⟨u,T,h⟩⟩
    rw [← Δ]
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun x => (fderiv ℝ (ħ j) (p x)).comp p)
      (fun x T => ((ı (p x) T).hasFDerivAt.comp x p.hasFDerivAt).hasFDerivWithinAt) fun x _ =>
        LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp fun Ż =>
          ζ fun u v ũ => Ż (by change fderiv ℝ (ħ j) (p x) (p u) = fderiv ℝ (ħ j) (p x) (p v); rw [ũ]))
  let V : Set (Ð F) := {y | ∀ i, 1 < y i ∧ y i < 2}
  have 𝒳 : Ō V := by
    rw [show V = ⋂ i, {y : Ð F | 1 < y i ∧ y i < 2} by ext y; simp [V]]
    exact Ï fun i => (σ Ĉ (𝓗 2 (fun _ : Fin F => ℝ) i)).inter (σ (𝓗 2 (fun _ : Fin F => ℝ) i) Ĉ)
  obtain ⟨N,İ,ŀ⟩ : ∃ y ∈ V, y ∉ ⋃ j : ↥C, ħ j '' {x | U x ≠ 0} := by
    by_contra 𝖛; push Not at 𝖛
    exact 𝒳.measure_ne_zero volume ⟨Ġ 2 fun _ => (3/2:ℝ),fun _ => by norm_num⟩ (Ň ((measure_mono 𝖛).trans 𝕨.le) zero_le)
  have 𝓅 : 0 < F := by omega
  have G : 0 < ∑ i, N i := sum_pos (fun i _ => by linarith [(İ i).1]) (univ_nonempty_iff.mpr ⟨⟨0,𝓅⟩⟩)
  have Ķ : ∑ i, N i < 2 * (F : ℝ) := by
    simpa only [𝓓,𝔦,𝒽,Î,𝓪] using sum_lt_sum_of_nonempty (s := Υ) (univ_nonempty_iff.mpr ⟨⟨0,𝓅⟩⟩) fun i _ => (İ i).2
  let Ŝ : Ð F := (∑ i, N i)⁻¹ • N
  have Y (i) : ε < Ŝ i := ((inv_lt_inv₀ (by positivity) G).mpr Ķ).trans (by change (∑ i, N i)⁻¹ < (∑ i, N i)⁻¹ * N i; nlinarith [(İ i).1,𝔩.mpr G])
  have H : ∑ i, Ŝ i = 1 := by change (∑ i, (∑ j, N j)⁻¹ * N i) = 1; rw [← Ũ]; exact À (ĥ G)
  have R (j) (x) (T : U x = 1) (ś : į j x = Ŝ) : False := ŀ (𝓚.mpr ⟨j,(∑ i, N i) • x,by simp only [𝓲,Ę,T,ġ,Į]; exact ĥ G,
    by simp only [ħ,Ę,T,ġ,Į,inv_smul_smul₀ (ĥ G),ś,Ŝ,smul_inv_smul₀ (ĥ G)]⟩)
  have n (q : Æ (Fin (Ċ ↥(Iᶜ : Ò ι)))) (i) : (t.symm q) i = q ((𝒶 ↥(Iᶜ : Ò ι)) i) := by
    simp [t,LinearIsometryEquiv.piLpCongrLeft_symm,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']
  have p (j) {Q} (D : Q ∈ Ρ (c j)) : Ř (Ĥ Q) ≤ Ř (e j).toLinearMap := by
    rintro v ⟨Ł,rfl⟩; exact M j _ (𝕽 D.1.isSelfAdjoint D.2.2 Ł)
  let g : ↥C → ü (Fin (k+1)) → Æ ↥(Iᶜ : Ò ι) := fun j Q => a j (𝔐 (ī (e j) Q))
  exact b.mv r 𝓴 𝓁 s B A A 𝓰 (b.𝒩 w B) c ĳ z 𝔶 Ψ hε g
    (fun j => (l j).continuous.comp (𝔐.continuous_of_finiteDimensional.comp (ī (e j)).continuous_of_finiteDimensional))
    (fun j _ _ => o j _)
    (fun j Q D => by
      have 𝖛 : 0 ≤ ī (e j) Q := Ὑ (e j) D.1
      have h2 : ą (ī (e j) Q) = 1 := (ᾛ (e j) D.1.isSelfAdjoint (p j D)).trans D.2.1
      have J := Ῥ 𝖛.isSelfAdjoint
      have Ū := Ὣ (e j) D.1.isSelfAdjoint (p j D)
      simpa only [J,Ū,g,ε] using O j (𝔐 (ī (e j) Q)) (J.symm ▸ 𝖛) (J.symm ▸ h2))
    (t.symm Ŝ) (fun i => by rw [n]; exact Y _) (by simp only [n]; rw [ἶ]; exact H)
    fun j Q D ś => R j (m (𝔐 (ī (e j) Q))) (by
      change ą (Ŋ (m.symm (m (𝔐 (ī (e j) Q))))) = 1
      rw [ὅ,Ῥ (Ὑ (e j) D.1).isSelfAdjoint]
      exact (ᾛ (e j) D.1.isSelfAdjoint (p j D)).trans D.2.1) (by
      change t (a j (m.symm (m (𝔐 (ī (e j) Q))))) = Ŝ
      rw [ὅ]; exact (Ć t ś).trans (Ê _ _))
section
variable {E ι : Type*} [ħ E] [Ľ ℝ E]
  [Ā ι] [þ ι]
omit [Ľ ℝ E] [þ ι] in
lemma ι (f : E → ι → ℝ) {w : E} (c : ‖w‖ = 1) :
    ∃ u, ‖u‖ = 1 ∧ đ f w ⊆ đ f u ∧
      ∀ v, ‖v‖ = 1 → đ f u ⊆ đ f v →
        đ f v = đ f u := by
  let S : Set (Ò ι) := {s | ∃ u, ‖u‖ = 1 ∧ đ f w ⊆ s ∧ đ f u = s}
  obtain ⟨s,g,j⟩ := (Set.toFinite S).exists_maximal (show S.Nonempty from ⟨_,w,c,Finset.Subset.rfl,rfl⟩)
  obtain ⟨u,h,a,rfl⟩ := g
  refine ⟨u,h,a,?_⟩
  intro v i b
  exact Ň (j ⟨v,i,a.trans b,rfl⟩ b) b
end
lemma û.p9 {f : η → Fin 10 → ℝ} (h : û f) {w : η} (c : ‖w‖ = 1) :
    ∃ u, ‖u‖ = 1 ∧ đ f w ⊆ đ f u ∧ (đ f u).card = 4 := by
  obtain ⟨u,b,a,g⟩ := ι f c
  have i := h.h6 b; have d := h.dn (k := 3) (by decide) (by decide) b g
  have e : Ċ (ķ (Fin 3)) = 6 := by decide
  rw [e,Ċ,𝖊,𝒿,𝒽] at d; exact ⟨u,b,a,by omega⟩

section
variable {E W : Type*} [ħ E] [Ľ ℝ E] [𝓣 E]
  [ħ W] [Ľ ℝ W] [𝓣 W]
variable (w : E) (e : W →ₗᵢ[ℝ] E)
def ŭ (v : W) : E := Č (w + e v)
def ď (u : E) : W := ⟪w,u⟫⁻¹ • (ς e) u
lemma ὰ (v : W) : (ς e) (e v) = v := Ć (fun T : W →L[ℝ] W => T v) e.adjoint_comp_self
lemma 𝔷 (a : ∀ v, ⟪w,e v⟫ = 0) : (ς e) w = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [𝕥,𝖚]
  exact a v
lemma 𝔒 (f : ‖w‖ = 1)
    (g : ∀ v, ⟪w,e v⟫ = 0) (a : ∀ u, ⟪w,u⟫ = 0 → ∃ v, e v = u) (u : E) :
    e ((ς e) u) = u - ⟪w,u⟫ • w := by
  obtain ⟨v,b⟩ := a (u - ⟪w,u⟫ • w) (by simp [𝕝,ű,f])
  have c := Ć (ς e) b
  rw [ὰ,Μ,Ę,𝔷 w e g,ũ,ζ] at c
  rw [← c,b]
omit [𝓣 E] [𝓣 W] in
lemma Ἇ (a : ‖w‖ = 1) (c : ∀ v, ⟪w,e v⟫ = 0) (v : W) :
    w + e v ≠ 0 := by
  intro b
  have h := Ć (fun u => ⟪w,u⟫) b
  simp [𝕣,c,a] at h
omit [𝓣 E] [𝓣 W] in
lemma 𝕂 (a : ‖w‖ = 1) (c : ∀ v, ⟪w,e v⟫ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (ŭ w e) := by
  have b : ContDiff ℝ (⊤ : ℕ∞) (fun v => w + e v) := contDiff_const.add e.contDiff
  exact (b.norm ℝ (Ἇ w e a c)).inv
    (fun v => Ų.mpr (Ἇ w e a c v)) |>.smul b
omit [𝓣 E] [𝓣 W] in
lemma ᾲ (a : ‖w‖ = 1) (b : ∀ v, ⟪w,e v⟫ = 0) (v : W) :
    ‖ŭ w e v‖ = 1 := Ŗ (Ἇ w e a b v)
lemma mS (b : ‖w‖ = 1) (a : ∀ v, ⟪w,e v⟫ = 0) (v : W) :
    ď w e (ŭ w e v) = v := by
  have c := Ų.mpr (Ἇ w e b a v)
  simp only [ď,ŭ,Č,ű,𝕣,
    Œ,b,Ů,a,ľ,Į,inv_inv,Ę,Ŵ,
    𝔷 w e a,ὰ,𝒴,ů,𝓩 c,Ĵ]
lemma 𝓌 (f : ‖w‖ = 1) (h : ∀ v, ⟪w,e v⟫ = 0)
    (b : ∀ u, ⟪w,u⟫ = 0 → ∃ v, e v = u) {u : E} (g : ‖u‖ = 1) (c : 0 < ⟪w,u⟫) :
    ŭ w e (ď w e u) = u := by
  have a : w + e (ď w e u) = ⟪w,u⟫⁻¹ • u := by
    rw [ď,Ę,𝔒 w e f h b,smul_sub,ů,
      À (ĥ c),Ĵ]
    abel
  rw [ŭ,a,Č,Ś,Ι,
    ő (𝔩.mpr c),g,Į,inv_inv,ů,
    𝓩 (ĥ c),Ĵ]
lemma ὸ :
    Đ (ď w e) {u | 0 < ⟪w,u⟫} :=
  ((Ĉ.inner Ŝ).continuousOn.inv₀ (fun _ h => ĥ h)).smul
    (ς e).continuous.continuousOn
end

section
variable {E X : Type*} [ħ E] [Ľ ℝ E]
  [𝖛 ℝ E] [𝓅 X]
def 𝕻 (B : E →L[ℝ] E) : Prop := ∀ v, v ≠ 0 → ⟪v,B v⟫ < 0
lemma mm (B : X → E →L[ℝ] E) (f : Ē B) : Ō {x | 𝕻 (B x)} := isOpen_iff_mem_nhds.mpr fun x c => by
  have a : Ē (fun p : X × E => ⟪p.2,B p.1 p.2⟫) := Ķ.inner ((f.comp Δ).clm_apply Ķ)
  have b := (â (0:E) 1).eventually_forall_of_forall_eventually
    (P := fun y v => ⟪v,B y v⟫ < 0) (x₀ := x) fun v d => a.continuousAt.eventually_lt õ (c v fun he => by simp [he] at d)
  filter_upwards [b] with y hy v hv
  have g := Κ.mpr hv
  have h := hy (‖v‖⁻¹ • v) (by simp [Ś,hv])
  rw [Ę,ð,Ô] at h
  by_contra d; exact not_lt_of_ge (Ź (𝒯.mpr g.le) (Ź (𝒯.mpr g.le) (Ű d))) h
omit [𝖛 ℝ E] in
lemma kN {B : E →L[ℝ] E} (f : 𝕻 B) {v : E} (c : v ≠ 0) {a : ℝ} (b : 0 < a) : 0 < ⟪v,a • v - B v⟫ := by
  rw [𝕝,Ô,Œ]; exact sub_pos.mpr ((f v c).trans_le (Ź b.le (𝔄 _)))
end
section
variable {μ ν : Type*} [Ā μ] [Ā ν] [þ μ] [þ ν]
lemma pm (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (B : ü μ) : ī e (Ε e B) = B := by
  change (Ė e)ᴴ * (Ė e * B * (Ė e)ᴴ) * Ė e = B
  calc _ = ((Ė e)ᴴ * Ė e) * B * ((Ė e)ᴴ * Ė e) := by simp only [𝔯]
    _ = B := by rw [Ἐ,Matrix.one_mul,Matrix.mul_one]
lemma Έ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (A : (ü ν)) (v : (Æ μ)) :
    (Ĳ) (ī e A) v = (ς e) ((Ĳ) A (e v)) := by
  have a (u : Æ ν) : Ĥ (Ė e)ᴴ u = (ς e) u := ext_inner_left ℝ fun x => by
    rw [Ἱ]; change ⟪x,(Ĥ (Ė e)).adjoint u⟫ = _; rw [LinearMap.adjoint_inner_right,𝔚,𝕢]; rfl
  change Ĥ ((Ė e)ᴴ * A * Ė e) v = _; rw [𝓊,𝓊]; change Ĥ (Ė e)ᴴ (Ĥ A (Ĥ (Ė e) v)) = _; rw [𝔚,a]; rfl
def ĸ (c : (Æ ν)) (A : (ü ν)) : ℝ := ⟪c,(Ĳ) A c⟫
def œ (c : (Æ ν)) (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (A : (ü ν)) : (Æ μ) := (ς e) ((Ĳ) A c)
def ŋ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (A : (ü ν)) : (ü ν) := Ε e (ī e A)
omit [þ ν] in
lemma 𝔛 (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {A} (a : ė A) : ė (ŋ e A) := by
  change ((Ė e) * ((Ė e)ᴴ * A * (Ė e)) * (Ė e)ᴴ)ᴴ = (Ė e) * ((Ė e)ᴴ * A * (Ė e)) * (Ė e)ᴴ
  simp only [ἳ,Matrix.conjTranspose_conjTranspose,show Aᴴ = A from a.star_eq,𝔯]
lemma Ὗ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {c} (a : ∀ v, ⟪c,e v⟫ = 0) (A : (ü ν)) :
    (Ĳ) (ŋ e A) c = 0 := ᾫ e _ a
lemma ῆ (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) {c}
    (a : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u) {A} (f : ė A) (b : (Ĳ) A c = 0) :
    ŋ e A = A := Ὣ e f fun _ ⟨x,h⟩ => h ▸ a _ (𝕽 f b x)
lemma ᾼ (c : (Æ ν)) : Ē (ĸ c : (ü ν) → ℝ) := Ĉ.inner ((𝖒).clm_apply Ĉ)
omit [þ μ] in
lemma Ὃ (c : (Æ ν)) (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) : Ē (œ c e : (ü ν) → (Æ μ)) :=
  (ς e).continuous.comp ((𝖒).clm_apply Ĉ)
lemma pA {c u} (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (l : ‖c‖ = 1)
    (j : ∀ v, ⟪c,e v⟫ = 0) (a : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {A : (ü ν)} {f : ℝ} (_hu : ‖u‖ = 1) (g : 0 < ⟪c,u⟫) (h : (Ĳ) A u = f • u) :
    œ c e A = f • ď c e u - (Ĳ) (ī e A) (ď c e u) := by
  let v := ď c e u
  have b : c + e v = ⟪c,u⟫⁻¹ • u := by
    rw [show v = ď c e u from rfl,ď,Ę,
      𝔒 c e l j a,smul_sub,ů,À (ĥ g),Ĵ]
    abel
  have d : (Ĳ) A (c + e v) = f • (c + e v) := by
    rw [b,Ę,h,smul_comm]
  have i := Ć (ς e) d
  rw [Ŵ,Ŵ,Ę,Ŵ,𝔷 c e j,𝒴] at i
  rw [ὰ,← Έ] at i
  exact eq_sub_iff_add_eq.mpr i
end

section
variable {k : ℕ} {ι : Type*} [Ā ι] [þ ι]
def ξ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) : Ð k →ₗ[ℝ] (ι → ℝ) where
  toFun v i := if b : i ∈ I then Fin.cases (-∑ j, v j) (fun j => v j) (a.symm ⟨i,b⟩) else 0
  map_add' x y := by
    ext i
    dsimp
    split_ifs with b
    · generalize a.symm ⟨i,b⟩ = j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [𝓙]; ring
      · rfl
    · simp
  map_smul' t x := by
    ext i
    dsimp
    split_ifs with b
    · generalize a.symm ⟨i,b⟩ = j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [Ũ]
      · rfl
    · simp
omit [Ā ι] in
lemma ὠ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (v : Ð k) (j : Fin (k+1)) :
    ξ a v (a j).val = Fin.cases (-∑ j, v j) (fun j => v j) j := by
  simp [ξ]
omit [Ā ι] in
lemma ῥ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (v : Ð k) {i : ι} (b : i ∉ I) :
    ξ a v i = 0 := by simp [ξ,b]
omit [Ā ι] in
lemma Ὁ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (v : Ð k) : ∑ i ∈ I, ξ a v i = 0 := by
  calc
    _ = ∑ i : ↥I, ξ a v i.val := (𝖋 I _).symm
    _ = ∑ j : Fin (k+1), ξ a v (a j).val := (ἶ a _).symm
    _ = 0 := by simp only [ὠ,Fin.sum_univ_succ,Fin.cases_zero,ï]; ring
omit [Ā ι] in
lemma ῂ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) : 𝓕 (ξ a) := by
  intro x y h
  ext j
  have b := congrFun h (a j.succ).val
  simpa only [ὠ,ï] using b
end

section
variable {k : ℕ} {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι]
omit [þ ι] in
lemma û.df {f : (Æ ν) → ι → ℝ} (b : û f)
    {A} (m : ė A) {c} (g : ‖c‖ = 1) (a : (ú ν) A c = 0)
    {i : ι} (h : 0 < f c i) : ē f A i = 0 := by
  obtain ⟨j,l⟩ := ᾳ m a
  simp only [ē,𝔬,
    b.𝕍 (ź A) g j h,
    b.𝕍 (Θ A) g l h,𝓭]
def Ş (f : (Æ ν) → ι → ℝ) (c : (Æ ν)) (e : Ð k →ₗᵢ[ℝ] (Æ ν))
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (D : Ð k ≃L[ℝ] Ð k) (A : (ü ν)) : ι → ℝ :=
  ĸ c A • f c + ξ a (D (œ c e A)) + ē f (ŋ e A)
omit [ć ν] [Ā ι] in
lemma pR (f : (Æ ν) → ι → ℝ) (c : (Æ ν)) (e : Ð k →ₗᵢ[ℝ] (Æ ν))
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (D : Ð k ≃L[ℝ] Ð k) (A : (ü ν)) :
    Ş f c e a D (-A) = -Ş f c e a D A := by
  simp only [Ş,ĸ,œ,ŋ,Ū,neg_apply,𝖖,neg_smul,
    𝕱,neg_add_rev]
  abel
lemma û.js {f : (Æ ν) → ι → ℝ} (b : û f)
    (c : (Æ ν)) (e : Ð k →ₗᵢ[ℝ] (Æ ν)) {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (D : Ð k ≃L[ℝ] Ð k) :
    Đ (Ş f c e a D) {A : (ü ν) | ė A} :=
  (((ᾼ c).smul Ĉ).continuousOn.add
    ((ξ a).continuous_of_finiteDimensional.comp (D.continuous.comp (Ὃ c e))).continuousOn).add
    (b.ἧ.comp ((Ε e).continuous_of_finiteDimensional.comp (ī e).continuous_of_finiteDimensional).continuousOn fun _ hA => 𝔛 e hA)
lemma û.ἥ {f : (Æ ν) → ι → ℝ} (b : û f)
    {c : (Æ ν)} (h : ‖c‖ = 1) (e : Ð k →ₗᵢ[ℝ] (Æ ν)) (g : ∀ v, ⟪c,e v⟫ = 0)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (l : ∀ i ∈ I, 0 < f c i)
    (D : Ð k ≃L[ℝ] Ð k) {A : (ü ν)} (m : ė A) {i : ι} (n : i ∈ I) :
    Ş f c e a D A i = ĸ c A * f c i + ξ a (D (œ c e A)) i := by
  have j := b.df (𝔛 e m) h (Ὗ e g A) (l i n); simp only [Ş,𝕙,Α,ġ,j,ľ]
lemma û.ᾄ {f : (Æ ν) → ι → ℝ} (j : û f)
    {c : (Æ ν)} (l : ‖c‖ = 1) (e : Ð k →ₗᵢ[ℝ] (Æ ν)) (n : ∀ v, ⟪c,e v⟫ = 0)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (b : đ f c = I)
    (D : Ð k ≃L[ℝ] Ð k) {A : (ü ν)} (p : ė A) :
    ∑ i ∈ I, Ş f c e a D A i = ĸ c A := by
  have o : ∀ i ∈ I, 0 < f c i := fun i g => (ĵ f c i).mp (b.symm ▸ g)
  have m : ∑ i ∈ I, f c i = 1 := by
    rw [← j.𝒩 c l]
    exact 𝓐 (Γ I) fun i _ g => Ň (Ű fun h => g (b ▸ (ĵ f c i).mpr h)) (j.ý c l i)
  calc _ = ∑ i ∈ I, (ĸ c A * f c i + ξ a (D (œ c e A)) i) := į rfl fun i g => j.ἥ l e n a o D p g
    _ = _ := by rw [𝓙,← Ũ,m,Ὁ,Į,ľ]
lemma û.mP {f : (Æ ν) → ι → ℝ} (l : û f)
    {c : (Æ ν)} (n : ‖c‖ = 1) (e : Ð k →ₗᵢ[ℝ] (Æ ν)) (m : ∀ v, ⟪c,e v⟫ = 0)
    (b : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (d : đ f c = I)
    (D : Ð k ≃L[ℝ] Ð k) {A : (ü ν)} (h : ė A) (g : A ≠ 0) :
    Ş f c e a D A ≠ 0 := by
  intro o
  have p : ĸ c A = 0 := by rw [← l.ᾄ n e m a d D h,o]; simp
  have r : œ c e A = 0 := D.injective <| ῂ a <| by
    rw [Ď,Ď]; ext i
    by_cases x : i ∈ I
    · have q := l.ἥ n e m a (fun j y => (ĵ f c j).mp (d.symm ▸ y)) D h x
      rw [o,p] at q; simpa using q.symm
    · exact ῥ a _ x
  have s : ŋ e A = 0 := (l.𝕌 (𝔛 e h)).mp (by simpa only [Ş,p,r,ŀ,Ď,𝒴] using o)
  have t : (Ĳ) A c = 0 := by
    have q := 𝔒 c e n m b ((Ĳ) A c); change e (œ c e A) = (Ĳ) A c - ĸ c A • c at q
    simpa only [r,p,Ď,ŀ,ζ] using q.symm
  rw [ῆ e b h t] at s; exact g s
end

section
variable {μ ν ι : Type*} [Ā μ] [Ā ν] [þ μ] [þ ν]
  [ć ν] [Ā ι]
omit [ć ν] in
lemma ὢ {c} (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (i : ‖c‖ = 1)
    (h : ∀ v, ⟪c,e v⟫ = 0) (b : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {A} (o : ė A) (l : œ c e A = 0) : A = ĸ c A • Ă c + ŋ e A := by
  have a : (Ĳ) A c = ĸ c A • c := by
    have f := 𝔒 c e i h b ((Ĳ) A c); change e (œ c e A) = (Ĳ) A c - ĸ c A • c at f
    rw [l,Ď] at f; exact 𝔫.mp f.symm
  have n : ė (A - ĸ c A • Ă c) := o.sub ((à _).smul (𝓉 c).isSelfAdjoint)
  have m : (Ĳ) (A - ĸ c A • Ă c) c = 0 := by rw [Μ,Ñ,Ę,Á,Ņ,Œ,i,Ů,Ĵ,a,𝓭]
  have d : ī e (Ă c) = 0 := (ú μ).injective (𝓬 fun v => by change (Ĳ) (ī e (Ă c)) v = (Ĳ) (0 : ü μ) v; rw [Έ,Ņ,h,ŀ,Ď,Ď,zero_apply])
  have g := ῆ e b n m; simp only [ŋ,Μ,Ę,d,ũ,ζ] at g; change ŋ e A = _ at g; rw [g]; abel
lemma û.na {f : (Æ ν) → ι → ℝ} (a : û f) {A} (o : ė A) (j : ∀ i, ē f A i ≤ 0) : A ≤ 0 := by
  have m (i : ι) : ģ f A⁺ i = 0 := Ň (Ű fun h => not_lt_of_ge (j i) ((a.ἣ A i).mpr h)) (a.𝓎 A⁺ i)
  have l : A⁺ = 0 := Ᾱ (ź A) (by rw [← a.𝕋 (ź A)]; simp [m])
  have c := 𝓯 A o; rw [l,å] at c; rw [← c]; exact neg_nonpos.mpr (Θ A)
omit [ć ν] in
lemma ᾒ {c} (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (l : ‖c‖ = 1)
    (f : ∀ v, ⟪c,e v⟫ = 0) (b : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {A} (n : ė A) (i : œ c e A = 0)
    (m : 0 ≤ ĸ c A) (h : ŋ e A ≤ 0) :
    A⁺ = ĸ c A • Ă c ∧ A⁻ = -ŋ e A := by
  have j : (Ĳ) (-ŋ e A) c = 0 := by
    rw [Ū,neg_apply,Ὗ e f,neg_zero]
  have g := ὦ (neg_nonneg.mpr h) j m (show (0:ℝ) ≤ 1 by norm_num)
  have a : A = ĸ c A • Ă c - (1:ℝ) • (-ŋ e A) := by
    rw [Ĵ,sub_neg_eq_add]
    exact ὢ e l f b n i
  rw [← a] at g
  simpa only [Ĵ] using g
lemma û.nG {f : (Æ ν) → ι → ℝ} (o : û f)
    {c} (e : (Æ μ) →ₗᵢ[ℝ] (Æ ν)) (l : ‖c‖ = 1)
    (p : ∀ v, ⟪c,e v⟫ = 0) (d : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {A} (g : ė A) (n : œ c e A = 0)
    (m : 0 ≤ ĸ c A) (j : ŋ e A ≤ 0) :
    ē f A = ĸ c A • f c + ē f (ŋ e A) := by
  obtain ⟨r,s⟩ := ᾒ e l p d g n m j
  have a : (ŋ e A)⁺ = 0 := (CFC.posPart_eq_zero_iff _ (𝔛 e g)).mpr j
  have b : (ŋ e A)⁻ = -ŋ e A := by
    have h := 𝓯 (ŋ e A) (𝔛 e g)
    rw [a,å] at h
    exact (neg_eq_iff_eq_neg.mp h)
  ext i
  simp only [ē,𝔬,r,s,a,b,𝕄 f (𝓉 c) m,
    o.ἦ c l,𝕙,Α,ġ]
  have q : ģ f (0:(ü ν)) = 0 := by
    simpa only [ŀ] using 𝕄 f (Q := (0:(ü ν))) Ń (t := 0) Ń
  rw [q]
  simp only [ᾐ,sub_eq_add_neg,𝒴]
end

section
variable {k : ℕ} {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι]
lemma û.pQ {f : (Æ ν) → ι → ℝ} (o : û f)
    {c : (Æ ν)} (r : ‖c‖ = 1) (e : Ð k →ₗᵢ[ℝ] (Æ ν)) (z : ∀ v, ⟪c,e v⟫ = 0)
    (j : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (m : đ f c = I)
    (D : Ð k ≃L[ℝ] Ð k) {A : (ü ν)} (s : ė A)
    {y : ι → ℝ} {n d : ℝ} (O : 0 < n) (G : 0 < d)
    (p : ∀ i ∈ I, y i = n * f c i) (q : ∀ i ∉ I, y i ≤ 0)
    (B : Ş f c e a D A = d • y) :
    œ c e A = 0 ∧ 0 < ĸ c A ∧
    Ş f c e a D A = ē f A ∧
    A⁺ = ĸ c A • Ă c := by
  have M : ∀ i ∈ I, 0 < f c i := fun i l => (ĵ f c i).mp (m.symm ▸ l)
  have b : ∀ i ∉ I, f c i = 0 := by
    intro i l
    apply Ň _ (o.ý c r i)
    exact Ű (fun h => l (m ▸ (ĵ f c i).mpr h))
  have R : ∑ i ∈ I, f c i = 1 := by
    rw [← o.𝒩 c r]
    exact 𝓐 (Γ I) (fun i _ l => b i l)
  have J : ĸ c A = d*n := by
    rw [← o.ᾄ r e z a m D s,B]
    simp only [Α,ġ]
    calc
      _ = ∑ i ∈ I, d * (n * f c i) := į rfl (fun i l => by rw [p i l])
      _ = _ := by simp only [← Ũ,R,Į]
  have S (i : ι) (l : i ∈ I) : ξ a (D (œ c e A)) i = 0 := by
    have t := o.ἥ r e z a M D s l
    rw [B,J] at t
    simp only [Α,ġ,p i l] at t
    nlinarith
  have x : œ c e A = 0 := by
    apply D.injective
    apply (ῂ a)
    rw [Ď,Ď]
    ext i
    by_cases l : i ∈ I
    · exact S i l
    · exact ῥ a _ l
  have H : ŋ e A ≤ 0 := by
    apply o.na (𝔛 e s)
    intro i
    by_cases l : i ∈ I
    · exact (o.df (𝔛 e s) r
        (Ὗ e z A) (M i l)).le
    · have t := congrFun B i
      simp only [Ş,𝕙,Α,ġ,x,Ď,
        ľ,b i l,Ç,𝒴] at t
      rw [t]
      exact mul_nonpos_of_nonneg_of_nonpos G.le (q i l)
  have g := J ▸ ř G O
  refine ⟨x,g,?_,(ᾒ e r z j s x g.le H).1⟩
  rw [o.nG e r z j s x g.le H]
  simp only [Ş,x,Ď,ľ]
end

def 𝔹 {n : ℕ} (z : Ð n) : Fin (n+1) → ℝ := Fin.cases (1 - ∑ i, z i) fun i => z i
def Ἓ (n : ℕ) : Set (Ð n) := {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}
lemma ἆ {n : ℕ} (z : Ð n) (i : Fin n) : 𝔹 z i.succ = z i := rfl

section
variable {k : ℕ} {ι : Type*} [Ā ι] [þ ι]
def ń (f : Ð (k+1) → ι → ℝ) (w : Ð (k+1)) (e : Ð k →ₗᵢ[ℝ] Ð (k+1))
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) : Ð k → Ð k :=
  fun v => Ġ 2 fun j => f (ŭ w e v) (a j.succ).val
def ŕ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (z : Ð k) : ι → ℝ :=
  fun i => if b : i ∈ I then 𝔹 z (a.symm ⟨i,b⟩) else 0
omit [Ā ι] in
lemma Ἀ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (z : Ð k) (j : Fin (k+1)) : ŕ a z (a j).val = 𝔹 z j := by simp [ŕ]
omit [Ā ι] in
lemma 𝔸 {I : Ò ι} (a : Fin (k+1) ≃ ↥I) {z : Ð k} (c : z ∈ Ἓ k) : ∀ i ∈ I, 0 < ŕ a z i := fun i b => by
  simp only [ŕ,Ĺ b]; exact Fin.cases (motive := fun j => 0 < 𝔹 z j) (sub_pos.mpr c.2) c.1 (a.symm ⟨i,b⟩)
omit [Ā ι] in
lemma ἄ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (z : Ð k) {i : ι} (b : i ∉ I) : ŕ a z i = 0 := by simp [ŕ,b]
lemma ᾚ {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (z : Ð k) : ∑ i, ŕ a z i = 1 := by
  have h : ∑ i, ŕ a z i = ∑ i : ↥I, 𝔹 z (a.symm i) :=
    ((𝓐 (Γ I) fun _ _ b => ἄ a z b).symm.trans (𝖋 I _).symm).trans (į rfl fun _ _ => by simp [ŕ])
  rw [h,ἶ a.symm,Fin.sum_univ_succ]; simp only [𝔹,Fin.cases_zero,ï]; ring
lemma û.kx {f : Ð (k+1) → ι → ℝ} (o : û f) {I : Ò ι} (a : Fin (k+1) ≃ ↥I)
    {w : Ð (k+1)} (m : ‖w‖ = 1) (h : ∀ i ∈ I, 0 < f w i) :
    ∃ (e : Ð k →ₗᵢ[ℝ] Ð (k+1)) (z : Ð k), (∀ v, ⟪w,e v⟫ = 0) ∧
      (∀ u, ⟪w,u⟫ = 0 → ∃ v, e v = u) ∧ z ∈ Ἓ k ∧
      (∀ v, ń f w e a v = z → (fderiv ℝ (ń f w e a) v).det ≠ 0) ∧
      (Ł f w (ŕ a z)).Finite := by
  obtain ⟨e,n,d⟩ := ὗ k m
  have y : ContDiff ℝ (⊤ : ℕ∞) (ń f w e a) := (contDiff_piLp 2).mpr fun j => (o.𝓢 (a j.succ).val).comp (𝕂 w e m n)
  have C : Ō (Ἓ k) := (show Ō {z : Ð k | ∀ i, 0 < z i} from by
    rw [show {z : Ð k | ∀ i, 0 < z i} = ⋂ i, {z : Ð k | 0 < z i} from by ext; simp]
    exact Ï fun i => σ Ĉ (EuclideanSpace.proj i).continuous).inter
    (σ (ñ Υ fun i _ => (EuclideanSpace.proj i).continuous) Ĉ)
  have D : (Ἓ k).Nonempty := ⟨Ġ 2 fun _ : Fin k => (1:ℝ)/(k+1),fun _ => by change 0 < (1:ℝ)/(k+1); positivity,by
    change ∑ _i : Fin k, (1:ℝ)/(k+1) < 1; simp only [𝓓,𝔦,𝒽,Î,mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)⟩
  let μ := (Module.finBasis ℝ (Ð k)).addHaar
  have hμ : μ (ń f w e a '' {x | (fderiv ℝ (ń f w e a) x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (y.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) fun _ h => h
  obtain ⟨z,s,G⟩ := not_subset.mp fun j => (not_le_of_gt (C.measure_pos μ D)) (hμ ▸ measure_mono j)
  have q : ∀ v, ń f w e a v = z → (fderiv ℝ (ń f w e a) v).det ≠ 0 := fun v b l => G ⟨v,l,b⟩
  refine ⟨e,z,n,d,s,q,?_⟩
  let K := Ł f w (ŕ a z)
  have p : K ⊆ {u | 0 < ⟪w,u⟫} := fun u l => o.ᾆ ⟨(a 0).val,(a 0).2⟩ m h (𝔸 a s) l
  have t : ∀ v ∈ ď w e '' K, ń f w e a v = z := by
    rintro v ⟨u,l,rfl⟩; ext j; change f (ŭ w e (ď w e u)) (a j.succ).val = z j
    rw [𝓌 w e m n d l.1 (p l),l.2.1,Ἀ,ἆ]
  have c : (ď w e '' K).Finite := ((o.ᾃ w (ŕ a z)).image_of_continuousOn ((ὸ w e).mono p)).finite (by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]; intro x g
    let A : Ð k ≃L[ℝ] Ð k := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ (ń f w e a) x).toLinearMap)
      (isUnit_iff_ne_zero.mpr (q x (t x g)))).toContinuousLinearEquiv
    have B : HasStrictFDerivAt (ń f w e a) A.toContinuousLinearMap x := by
      rw [show A.toContinuousLinearMap = fderiv ℝ (ń f w e a) x from ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v]
      exact (y.of_le (by simp)).hasStrictFDerivAt 𝓔
    let 𝔴 := B.toOpenPartialHomeomorph (ń f w e a)
    refine ⟨𝔴.source,𝔴.open_source,by ext v; exact ⟨fun F => mem_singleton_iff.mpr
      (𝔴.injOn F.1 B.mem_toOpenPartialHomeomorph_source ((t v F.2).trans (t x g).symm)),
      by rintro rfl; exact ⟨B.mem_toOpenPartialHomeomorph_source,g⟩⟩⟩)
  exact (finite_image_iff fun u l v r g => by
    have x := Ć (ŭ w e) g; rwa [𝓌 w e m n d l.1 (p l),𝓌 w e m n d r.1 (p r)] at x).mp c
end

lemma 𝕸 {E W : Type*} [ħ E] [Ľ ℝ E] [ħ W] [Ľ ℝ W] {c : E} (a : ‖c‖ = 1) (e : W →ₗᵢ[ℝ] E) : ŭ c e 0 = c := by
  simp [ŭ,Č,a]

section
variable {μ ν : Type*} [Ā μ] [Ā ν] [þ μ] [þ ν] [ć ν]
lemma Ὥ {A : ü ν} (h : ė A) {c} (b : ‖c‖ = 1) {a : ℝ} (g : 0 < a) (f : A⁺ = a • Ă c) : Ĳ A c = a • c := by
  rw [← 𝓯 A h,Μ,Ñ,ό b g f,ζ,f,Ę,Á,Ņ,Œ,b,Ů,Ĵ]
lemma Ὤ {A : ü ν} (g : ė A) {c} (b : ‖c‖ = 1) {a : ℝ} (f : 0 < a) (h : A⁺ = a • Ă c) : ĸ c A = a := by
  rw [ĸ,Ὥ g b f h,ű,Œ,b,Ů,Į]
omit [þ μ] in
lemma 𝔏 (e : Æ μ →ₗᵢ[ℝ] Æ ν) {A} (h : ė A) {c} (f : ‖c‖ = 1) (b : ∀ v, ⟪c,e v⟫ = 0)
    {a : ℝ} (g : 0 < a) (i : A⁺ = a • Ă c) : œ c e A = 0 := by
  rw [œ,Ὥ h f g i,Ę,𝔷 c e b,ũ]
lemma ῑ (e : Æ μ →ₗᵢ[ℝ] Æ ν) {A} (f : ė A) {c} (g : ‖c‖ = 1) (j : ∀ v, ⟪c,e v⟫ = 0)
    (a : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u) {b : ℝ} (l : 0 < b) (h : A⁺ = b • Ă c) : ŋ e A = -A⁻ := by
  have i := ὢ e g j a f (𝔏 e f g j l h); rw [Ὤ f g l h] at i
  have m := 𝓯 A f; rw [h] at m
  exact (add_left_cancel (show b • Ă c + -A⁻ = b • Ă c + ŋ e A by simpa only [sub_eq_add_neg] using m.trans i)).symm
lemma nv (e : Æ μ →ₗᵢ[ℝ] Æ ν) {A} (l : ė A) (s : IsUnit A) {c} (j : ‖c‖ = 1) (i : ∀ v, ⟪c,e v⟫ = 0)
    (f : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u) {g : ℝ} (n : 0 < g) (o : A⁺ = g • Ă c) : 𝕻 (Ĳ (ī e A)) := by
  have a : -(ī e A) = ī e A⁻ := neg_eq_iff_eq_neg.mpr (by have m := Ć (ī e) (ῑ e l j i f n o); rwa [ŋ,pm,Ū] at m)
  have b : IsUnit (ī e A) := (í Ĳ _).mp (𝖙.mpr (by
    have p : 𝓕 (Ĳ (ī e A)) := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]; intro v m; exact e.injective ((𝖙.mp (IsUnit.map (ú ν) s)).1 (by
        have h2 : Ĳ A (e v) = 0 := by
          conv_lhs => rw [ὢ e j i f l (𝔏 e l j i n o)]
          rw [Ŵ,é,Ę,Á,Ņ,i,ŀ,ũ,𝒴]
          change Ĳ (Ε e (ī e A)) (e v) = 0; rw [show Ĳ (Ε e (ī e A)) (e v) = e (Ĳ (ī e A) v) from qm e _ v,show Ĳ (ī e A) v = 0 from m,Ď]
        simpa only [Ď] using h2)))
    exact ⟨p,LinearMap.injective_iff_surjective.mp p⟩))
  have d := (𝓖.mp (a ▸ Ὑ e (Θ A))).posDef_iff_isUnit.mpr b.neg
  intro v q
  have h := d.dotProduct_mulVec_pos (fun p => q (WithLp.ofLp_injective 2 p))
  have r : 0 < ⟪v,Ĳ (-(ī e A)) v⟫ := by
    simp only [𝕧,Ø,ã]
    change 0 < ∑ k, (-(ī e A) *ᵥ v.ofLp) k * v k
    simpa only [dotProduct,Pi.star_apply,Õ,𝓪] using h
  rw [Ū,neg_apply,𝖖] at r; exact neg_pos.mp r
end

lemma ᾰ {E : Type*} [ħ E] [Ľ ℝ E] (D : E ≃L[ℝ] E) {g : E → E} {v b : E} {a t : ℝ}
    (l : v ≠ 0 → 0 < ⟪v,D.symm (g v)⟫) (h : v ≠ 0 → 0 < ⟪v,b⟫)
    (j : 0 < a) (m : t ∈ Ĕ) (i : (1-t) • (a • g v) + t • D b = 0) : v = 0 := by
  by_contra n
  have c : 0 < ⟪v,(1-t) • (a • D.symm (g v)) + t • b⟫ := by
    simp only [𝕣,Ô]
    by_cases d : t = 0
    · simpa [d] using ř j (l n)
    · exact add_pos_of_nonneg_of_pos (Ź (sub_nonneg.mpr m.2) (ř j (l n)).le) (ř (𝒬 m.1 (Ne.symm d)) (h n))
  have f := Ć D.symm i; simp only [Ŵ,Ę,D.symm_apply_apply,Ď] at f
  rw [f,𝕤] at c; exact 𝖜 (0:ℝ) c

def 𝓆 {k : ℕ} {ι : Type*} [Ā ι] {I : Ò ι} (a : Fin (k+1) ≃ ↥I) : (ι → ℝ) →ₗ[ℝ] Ð k where
  toFun r := Ġ 2 fun j => r (a j.succ).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable {k : ℕ} {ν ι : Type*} [Ā ν] [þ ν] [ć ν] [Ā ι] [þ ι]
lemma û.ῼ {f : Æ ν → ι → ℝ} (H : û f)
    {A : ü ν} (G : ė A) {c u : Æ ν} (o : ‖c‖ = 1) (R : ‖u‖ = 1)
    (e : Ð k →ₗᵢ[ℝ] Æ ν) (B : ∀ v, ⟪c,e v⟫ = 0) (j : ∀ u, ⟪c,u⟫ = 0 → ∃ v, e v = u)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) (m : đ f c = I) (n : đ f u = I)
    (D : Ð k ≃L[ℝ] Ð k) {p : ℝ} (s : 0 < p) (S : A⁺ = p • Ă u) :
    (0 < ĸ c A → ∀ t ∈ Ĕ, (1-t) • ē f A + t • Ş f c e a D A ≠ 0) ∧
    (0 < ⟪c,u⟫ → 𝕻 (Ĳ (ī e A)) → (ď c e u ≠ 0 → 0 < ⟪ď c e u,D.symm (𝓆 a (f u - f c))⟫) →
      ∀ {y : ι → ℝ} {C d t : ℝ}, (∀ i ∈ I, y i = C * f c i) → t ∈ Ĕ →
        (1-t) • ē f A + t • Ş f c e a D A = d • y →
        u = c ∧ (1-t) • ē f A + t • Ş f c e a D A = ē f A) := by
  have T {v} (ć : ‖v‖ = 1) (Ā : đ f v = I) : ∑ i ∈ I, f v i = 1 :=
    (𝓐 (Γ I) fun i _ 𝒜 => Ň (Ű fun h => 𝒜 (Ā ▸ (ĵ f v i).mpr h)) (H.ý v ć i)).trans (H.𝒩 v ć)
  have F {i} (l : 0 < f u i) : ē f A i = p * f u i := by
    simp only [ē,𝔬,H.𝕍 (Θ A) R (ό R s S) l,ζ,S,𝕄 f (𝓉 u) s.le,H.ἦ u R,Α,ġ]
  have U (t : ℝ) : ∑ i ∈ I, ((1-t) • ē f A + t • Ş f c e a D A) i = (1-t)*p + t*ĸ c A := by
    have ı : ∑ i ∈ I, ē f A i = p :=
      (į rfl fun i ś => F ((ĵ f u i).mp (n.symm ▸ ś))).trans (by rw [← Ũ,T R n,Į])
    simp only [𝕙,Α,ġ,𝓙,← Ũ,ı,H.ᾄ o e B a m D G]
  refine ⟨fun 𝕨 t þ Ŝ => ?_,fun q Ĉ M {y C d t} O þ ħ => ?_⟩
  · have i := U t; rw [Ŝ] at i; simp only [ᾐ,sum_const_zero] at i
    have x : 0 < (1-t)*p + t*ĸ c A := by
      by_cases N : t = 0
      · simpa [N] using s
      · exact add_pos_of_nonneg_of_pos (Ź (sub_nonneg.mpr þ.2) s.le) (ř (𝒬 þ.1 (Ne.symm N)) 𝕨)
    linarith
  · have Ľ : (1-t) • (p • 𝓆 a (f u - f c)) + t • D (œ c e A) = 0 := by
      have 𝖛 : ∀ i ∈ I, 0 < f c i := fun i r => (ĵ f c i).mp (m.symm ▸ r)
      have b : ∀ i ∈ I, 0 < f u i := fun i r => (ĵ f u i).mp (n.symm ▸ r)
      have 𝓅 : (1-t)*p + t*ĸ c A = d*C := by
        rw [← U t,ħ]; simp only [Α,ġ]
        exact (į rfl fun i r => by rw [O i r]).trans (by rw [← Ũ,← Ũ,T o m,Į])
      refine 𝔥 fun l => ?_
      have r := (a l.succ).2; have Y := congrFun ħ (a l.succ).val
      simp only [𝕙,Α,ġ,F (b _ r),H.ἥ o e B a 𝖛 D G r,ὠ,ï,O _ r] at Y
      change (1-t)*(p*(f u (a l.succ).val - f c (a l.succ).val)) + t*(D (œ c e A)) l = 0
      nlinarith [Ć (fun x : ℝ => x * f c (a l.succ).val) 𝓅]
    have Ż : ď c e u ≠ 0 → 0 < ⟪ď c e u,œ c e A⟫ := fun Z => by
      rw [pA e o B j R q (Ὥ G R s S)]; exact kN Ĉ Z s
    have Z : ď c e u = 0 := ᾰ D (g := fun _ : Ð k => 𝓆 a (f u - f c)) (v := ď c e u) (b := œ c e A) M Ż s þ Ľ
    have h : u = c := by have Y := 𝓌 c e o B j R q; rw [Z] at Y; simpa only [ŭ,Č,Ď,ľ,o,inv_one,Ĵ] using Y.symm
    refine ⟨h,?_⟩
    have z : A⁺ = p • Ă c := h ▸ S; have J := 𝔏 e G o B s z
    have İ : Ş f c e a D A = ē f A := by
      rw [H.nG e o B j G J (by rw [Ὤ G o s z]; exact s.le) (by rw [ῑ e G o B j s z]; exact neg_nonpos.mpr (Θ A))]
      simp only [Ş,J,Ď,ľ]
    rw [İ,← add_smul,sub_add_cancel,Ĵ]
end

lemma û.k5 {k : ℕ} {ι : Type*} [Ā ι] [þ ι] {f : Ð (k+1) → ι → ℝ} (x : û f)
    {I : Ò ι} (a : Fin (k+1) ≃ ↥I) {w c : Ð (k+1)} (t : ‖w‖ = 1) (i : ‖c‖ = 1)
    (e : Ð k →ₗᵢ[ℝ] Ð (k+1)) (y : ∀ v, ⟪w,e v⟫ = 0) (q : ∀ u, ⟪w,u⟫ = 0 → ∃ v, e v = u)
    (r : 0 < ⟪w,c⟫) {z : Ð k} (s : f c = ŕ a z)
    (A : ∀ v, ń f w e a v = z → (fderiv ℝ (ń f w e a) v).det ≠ 0) :
    ∃ (d : Ð k →ₗᵢ[ℝ] Ð (k+1)) (D : Ð k ≃L[ℝ] Ð k) (δ : ℝ),
      (∀ v, ⟪c,d v⟫ = 0) ∧ (∀ u, ⟪c,u⟫ = 0 → ∃ v, d v = u) ∧ 0 < δ ∧
      ∀ u : Ð (k+1), ‖u‖ = 1 → 0 < ⟪c,u⟫ → ‖ď c d u‖ < δ →
        ď c d u ≠ 0 → 0 < ⟪ď c d u,D.symm (𝓆 a (f u - f c))⟫ := by
  obtain ⟨d,l,n⟩ := ὗ k i
  let F : Ð (k+1) → Ð k := fun u => 𝓆 a (f u)
  have 𝓅 : ContDiff ℝ (⊤ : ℕ∞) F := (contDiff_piLp 2).mpr fun j => x.𝓢 (a j.succ).val
  have Ŝ : ń f w e a (ď w e c) = z := by ext j; change f (ŭ w e (ď w e c)) (a j.succ).val = z j; rw [𝓌 w e t y q i r,s,Ἀ,ἆ]
  have M (𝓽 : Ð (k+1)) (İ : Ð k →ₗᵢ[ℝ] Ð (k+1)) {u : Ð (k+1)} (ś : ⟪𝓽,u⟫ ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (ď 𝓽 İ) u :=
    ((contDiffAt_const.inner ℝ contDiffAt_id).inv ś).smul (ς İ).contDiff.contDiffAt
  have Ľ : (fderiv ℝ (ń f c d a) 0).det ≠ 0 := by
    let T : Ð k → Ð k := fun v => ď w e (ŭ c d v)
    let S : Ð k → Ð k := fun v => ď c d (ŭ w e v)
    let v₀ := ď w e c
    have R : T 0 = v₀ := by simp [T,v₀,𝕸 i]
    have 𝕨 : ContDiffAt ℝ (⊤ : ℕ∞) T 0 := (M w e (by simpa only [𝕸 i] using ĥ r)).comp 0 (𝕂 c d i l).contDiffAt
    have ı : ContDiffAt ℝ (⊤ : ℕ∞) S v₀ := (M c d (by rw [𝓌 w e t y q i r]; simp [i])).comp v₀ (𝕂 w e t y).contDiffAt
    have J : ∀ᶠ v in 𝓝 (0 : Ð k), 0 < ⟪w,ŭ c d v⟫ :=
      (Ĉ.inner (𝕂 c d i l).continuous).continuousAt (isOpen_Ioi.mem_nhds (by simpa only [𝕸 i,Set.mem_Ioi] using r))
    have Z : (fun v => S (T v)) =ᶠ[𝓝 (0 : Ð k)] id := by
      filter_upwards [J] with v C; dsimp [S,T]; rw [𝓌 w e t y q (ᾲ c d i l v) C,mS c d i l]
    have N := (𝕨.differentiableAt (by simp)).hasFDerivAt
    have Y : HasFDerivAt S (fderiv ℝ S v₀) (T 0) := R.symm ▸ (ı.differentiableAt (by simp)).hasFDerivAt
    have B : (fderiv ℝ S v₀).comp (fderiv ℝ T 0) = è ℝ (Ð k) :=
      (Y.comp 0 N).unique ((hasFDerivAt_id (0 : Ð k)).congr_of_eventuallyEq Z)
    have m : (fderiv ℝ T 0).det ≠ 0 := by
      have p := Ć ContinuousLinearMap.det B
      change LinearMap.det ((fderiv ℝ S v₀).toLinearMap.comp (fderiv ℝ T 0).toLinearMap) = LinearMap.det (ö : Ð k →ₗ[ℝ] Ð k) at p
      rw [LinearMap.det_comp,LinearMap.det_id] at p
      exact (mul_ne_zero_iff.mp (p ▸ 𝓔)).2
    have b : HasFDerivAt (ń f w e a) (fderiv ℝ (ń f w e a) v₀) (T 0) :=
      R.symm ▸ ((𝓅.comp (𝕂 w e t y)).differentiable (by simp) v₀).hasFDerivAt
    have U : ń f c d a =ᶠ[𝓝 (0 : Ð k)] fun v => ń f w e a (T v) := by
      filter_upwards [J] with v C; exact Ć F (𝓌 w e t y q (ᾲ c d i l v) C).symm
    rw [((b.comp 0 N).congr_of_eventuallyEq U).fderiv]
    change LinearMap.det ((fderiv ℝ (ń f w e a) v₀).toLinearMap.comp (fderiv ℝ T 0).toLinearMap) ≠ 0
    rw [LinearMap.det_comp]; exact mul_ne_zero (A _ Ŝ) m
  let D : Ð k ≃L[ℝ] Ð k := (fderiv ℝ (ń f c d a) 0).toContinuousLinearEquivOfDetNeZero Ľ
  let g : Ð k → Ð k := fun v => ń f c d a v - F c
  let H : Ð k → Ð k := fun v => D.symm (g v)
  have b : HasFDerivAt g D.toContinuousLinearMap 0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ Ľ]
    exact ((𝓅.comp (𝕂 c d i l)).differentiable (by simp) 0).hasFDerivAt.sub_const (F c)
  have ć : HasFDerivAt H (è ℝ (Ð k)) 0 := by
    convert D.symm.hasFDerivAt.comp 0 b using 1 <;> ext v <;> simp [H]
  have ħ : H 0 = 0 := by simp [H,g,show ń f c d a 0 = F c from by change F (ŭ c d 0) = F c; rw [𝕸 i]]
  obtain ⟨δ,hδ,Ż⟩ := Metric.eventually_nhds_iff.mp (ć.isLittleO.def (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨d,D,δ,l,n,hδ,fun u G o hδu C => ?_⟩
  have 𝖛 := Ż (by simpa only [𝖂] using hδu); simp only [ħ,ζ,Ö] at 𝖛
  have h2 : |⟪ď c d u,H (ď c d u) - ď c d u⟫| ≤ ‖ď c d u‖ * ((1/2:ℝ) * ‖ď c d u‖) :=
    (abs_real_inner_le_norm _ _).trans (𝔭 𝖛 (𝓃 _))
  have Δ := Κ.mpr C; rw [𝕝,Œ] at h2
  have Ķ : g (ď c d u) = 𝓆 a (f u - f c) := by
    change F (ŭ c d (ď c d u)) - F c = _; rw [𝓌 c d i l n G o]; exact (Μ (𝓆 a) _ _).symm
  rw [← Ķ]; change 0 < ⟪ď c d u,H (ď c d u)⟫
  nlinarith [neg_abs_le ⟪ď c d u,H (ď c d u)⟫,neg_abs_le (⟪ď c d u,H (ď c d u)⟫ - ‖ď c d u‖^2)]

section
variable {k : ℕ} {ι : Type*} [Ā ι] [þ ι]
def ᾞ (f : (Ð (k+1)) → ι → ℝ) (I : Ò ι) (w c : (Ð (k+1)))
    (e : Ð k →ₗᵢ[ℝ] (Ð (k+1))) (δ : ℝ) : Set (ğ (Fin (k+1))) :=
  {A | IsUnit A.val ∧ Ο A.val ∧ (ú (Fin (k+1))) A.val⁺ w ≠ 0 ∧
    (∀ i ∈ I, 0 < f (ě w A.val) i) ∧
    0 < ⟪c,ě w A.val⟫ ∧
    ‖ď c e (ě w A.val)‖ < δ ∧
    0 < ĸ c A.val ∧
    𝕻 (Ĳ (ī e A.val))}
end
lemma û.pL {k : ℕ} {ι : Type*} [Ā ι] {f : Ð (k+1) → ι → ℝ} (h : û f)
    (I : Ò ι) (w c : Ð (k+1)) (e : Ð k →ₗᵢ[ℝ] Ð (k+1)) (δ : ℝ) : Ō (ᾞ f I w c e δ) := by
  let T := ğ (Fin (k+1))
  have b : Ē (fun A : T => A.val) := ı
  have a : ∀ A : T, ė A.val := fun A => A.2.1
  have n : Ō {g : Ð (k+1) | ∀ i ∈ I, 0 < f g i} := by
    rw [show {g : Ð (k+1) | ∀ i ∈ I, 0 < f g i} = ⋂ i ∈ I, {g | 0 < f g i} by ext g; simp]
    exact isOpen_biInter_finset (fun i _ => σ Ĉ (h.𝓢 i).continuous)
  have o := n.inter ((ὸ c e).norm.isOpen_inter_preimage (σ Ĉ (Ĉ.inner Ŝ)) (isOpen_Iio : Ō (Iio δ)))
  have m : Ē (fun j : T => j.val⁺) := 𝓞.comp_continuous b a
  have h2 := (ὺ _ b a w).isOpen_inter_preimage (Å (((𝖒 (ι := Fin (k+1))).comp m).clm_apply Ĉ) Ĉ).isOpen_compl o
  have l : Ō {A : T | 0 < ĸ c A.val} := σ Ĉ ((ᾼ c).comp b)
  have u := mm _ ((𝖒 (ι := Fin k)).comp ((ī e).continuous_of_finiteDimensional.comp b))
  refine isOpen_iff_mem_nhds.mpr fun p ⟨𝓮,𝕟,𝒾,𝓖,𝔯,𝔉,𝓕,𝕞⟩ => ?_
  filter_upwards [(ᾷ _ b a).mem_nhds ⟨𝓮,𝕟⟩, h2.mem_nhds ⟨𝒾,𝓖,𝔯,𝔉⟩, l.mem_nhds 𝓕, u.mem_nhds 𝕞]
    with q 𝖝 d t r
  exact ⟨𝖝.1,𝖝.2,d.1,d.2.1,d.2.2.1,d.2.2.2,t,r⟩

lemma Ὓ {E F : Type*} [ħ E] [𝔞 ℝ E] [ħ F] [𝔞 ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) {v y : E} {z : F} (a : v ≠ 0) (c : y ≠ 0)
    (f : L (Č y) = z) (h : Č (L v) = z) : ∃ d : ℝ, 0 < d ∧ v = d • y := by
  have b : Č v = Č y := L.injective (by rw [f]; simpa only [Č,Ę,L.norm_map] using h)
  exact ⟨‖v‖ / ‖y‖,𝒱 (Κ.mpr a) (Κ.mpr c),by simpa only [Č,ů,𝓩 (Ų.mpr a),Ĵ,ὀ] using Ć (‖v‖ • ·) b⟩

lemma ὓ (n : ℕ) (c : 0 < n) {x} (b : x ∈ Ą n) : x ≠ 0 := by
  intro a; have : (0:ℝ) < 1/(n:ℝ) := 𝒱 𝓨 (by exact_mod_cast c)
  simp only [Ą,𝓲,a,𝔳] at b; linarith [b.1]

lemma gG {A X : Type*} [Ā A] [þ A] [𝓅 X] [NormalSpace X]
    (K S : A → Set X) (x : ∀ a, 𝕎 (K a)) (H : ∀ a, Ō (S a))
    (u : ∀ a, K a ⊆ S a) (v : 𝓦 fun a b => π (K a) (K b)) :
    ∃ U : A → Set X, ∃ q : A → X → ℝ, (∀ a, Ō (U a)) ∧ (∀ a, Ē (q a)) ∧
      (∀ a, K a ⊆ U a) ∧ (∀ a y, q a y ∈ Ĕ) ∧ (∀ a y, y ∈ U a → q a y = 1) ∧
      (∀ a y, q a y ≠ 0 → y ∈ S a) ∧ 𝓦 fun a b => π (ᾋ (q a)) (ᾋ (q b)) := by
  have B (a) := exists_continuous_zero_one_of_isClosed
    ((H a).isClosed_compl.union (isClosed_biUnion_finset (s := Finset.univ.erase a) fun c _ => x c)) (x a)
    (Β.mpr fun p C r => C.elim (· (u a r)) fun F => by
      obtain ⟨c,i,D⟩ := Set.mem_iUnion₂.mp F
      exact Β.mp (v (ne_of_mem_erase i)) D r)
  choose p l n j using B
  let d : A → X → ℝ := fun a y => 2 * p a y - ∑ c, p c y
  have t (a) : Ē (d a) := ((p a).continuous.const_mul 2).sub (ñ _ fun c _ => (p c).continuous)
  let U : A → Set X := fun a => {y | (1/2:ℝ) < d a y}
  let q : A → X → ℝ := fun a y => max 0 (min 1 (2 * d a y))
  have g (a y) (f : q a y ≠ 0) : 0 < d a y := by
    by_contra h2; exact f (max_eq_left (le_trans (𝒰 _ _) (by linarith)))
  refine ⟨U,q,fun a => σ Ĉ (t a),fun a => Ĉ.max (Ĉ.min ((t a).const_mul 2)),fun a y f => ?_,
    fun a y => ⟨le_max_left _ _,max_le (by norm_num) (𝔂 _ _)⟩,fun a y f => ?_,fun a y f => ?_,fun a c o => Β.mpr fun y G i => ?_⟩
  · change (1/2:ℝ) < 2 * p a y - ∑ c, p c y
    rw [𝓀 a (fun c _ i => l c (Or.inr (Set.mem_iUnion₂.mpr ⟨a,Ψ.mpr ⟨i.symm,Ω _⟩,f⟩))) (fun h => (h (Ω _)).elim),n a f]
    norm_num
  · change max 0 (min 1 (2 * d a y)) = 1
    rw [min_eq_left (by change (1/2:ℝ) < d a y at f; linarith)]; norm_num
  · by_contra h2; have z := g a y f; dsimp [d] at z
    have J : 0 ≤ ∑ c, p c y := sum_nonneg fun c _ => (j c y).1
    have I : p a y = 0 := l a (Or.inl h2); linarith
  · have f := g a y G; have h2 := g c y i; dsimp [d] at f h2
    have z : p a y + p c y ≤ ∑ m, p m y := by
      calc _ = ∑ m ∈ ({a,c} : Ò A), p m y := by simp [o]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Γ _) fun m _ _ => (j m y).1
    linarith

lemma 𝕩 {X ι κ : Type*} [𝓅 X] [NormalSpace X] [Ā ι] [Ā κ] [þ κ]
    {n : ℕ} (ὂ : 1 < n) [NeZero n] (b : Fin n → Bool)
    (N : Ą n → X) (𝓁 : Ē N) (L : Æ ι ≃ₗᵢ[ℝ] Ð n)
    {y} (ὃ : y ≠ 0) (ľ : L (Č y) = 𝒟 n b)
    (F : X → Æ ι) (υ : Ē F) (k : ∀ A, F A ≠ 0)
    (d₀ : č) (𝖘 : ∃ δ > 0, ∀ r, (((n:ℝ)-1)/n)^r * 2 < δ →
      χ n r (fun x => Ģ (Č (if 𝖛 : x ∈ Ą n then L (F (N ⟨x,𝖛⟩)) else 0))) (Ħ n) ⟨ĭ n b,Ŕ n (𝒲 n) b⟩ = d₀)
    (G : κ → X → Æ ι) (𝓗 : ∀ a, Ē (G a)) (r : ∀ a A, G a A ≠ 0)
    (𝕠 : ∀ a x (𝖛 : x ∈ Ą n) (m : -x ∈ Ą n), G a (N ⟨-x,m⟩) = -G a (N ⟨x,𝖛⟩))
    (K S : κ → Set X) (ű : ∀ a, 𝕎 (K a)) (Ś : ∀ a, Ō (S a))
    (u : ∀ a, K a ⊆ S a) (v : 𝓦 (fun a b => π (K a) (K b)))
    (w : ∀ A, (∃ d : ℝ, 0 < d ∧ F A = d • y) → ∃ a, A ∈ K a)
    (x : ∀ a A, (∃ d : ℝ, 0 < d ∧ G a A = d • y) → A ∈ K a)
    (z : ∀ a A, A ∈ S a → ∀ t ∈ Ĕ, (1-t) • F A + t • G a A ≠ 0)
    (Ų : ∀ a A, A ∈ S a → ∀ t ∈ Ĕ, (∃ d : ℝ, 0 < d ∧ (1-t) • F A + t • G a A = d • y) → A ∈ K a) :
    (Ċ κ : č) = d₀ := by
  obtain ⟨U,q,𝔳,Ĵ,𝕨,Ż,ħ,ŀ,ũ⟩ := gG K S ű Ś u v
  let H : ℝ × X → Æ ι := fun o => F o.2 + ∑ a, (o.1 * q a o.2) • (G a o.2 - F o.2)
  have 𝓯 : Ē H := (υ.comp Ķ).add (ñ _ fun a _ =>
    (Δ.mul ((Ĵ a).comp Ķ)).smul (((𝓗 a).comp Ķ).sub (υ.comp Ķ)))
  have Œ (t y) (a) (p : q a y ≠ 0) : H (t,y) = (1 - t * q a y) • F y + (t * q a y) • G a y := by
    dsimp [H]; rw [𝓀 a (fun c _ Ŵ => by
      have : q c y = 0 := by by_contra m; exact Β.mp (ũ Ŵ) m p
      simp [this]) (fun h => (h (Ω _)).elim)]; module
  have ζ (t y) (m : ∀ a, q a y = 0) : H (t,y) = F y := by simp [H,m]
  have ņ (y) : H (0,y) = F y := by simp [H]
  have 𝒴 (t) (𝓴 : t ∈ Ĕ) (y) : H (t,y) ≠ 0 := by
    by_cases m : ∃ a, q a y ≠ 0
    · obtain ⟨a,p⟩ := m; rw [Œ t y a p]
      exact z a y (ŀ a y p) _ ⟨Ź 𝓴.1 (Ż a y).1,(𝔭 (Ż a y).2 𝓴.1).trans (by simpa using 𝓴.2)⟩
    · push Not at m; rw [ζ t y m]; exact k y
  let Z : ℝ × Ð n → Ð n := fun o => if 𝖛 : o.2 ∈ Ą n then L (H (o.1,N ⟨o.2,𝖛⟩)) else 0
  have ĥ : Đ Z (Ĕ ×ˢ Ą n) := 𝕡.mpr ((L.continuous.comp
    (𝓯.comp (ı.fst.prodMk (𝓁.comp (ı.snd.subtype_mk fun o : (Ĕ ×ˢ Ą n : Set _) => o.2.2))))).congr
    fun o => by simp only [𝕚,𝕛,Z,Ĺ o.2.2])
  have D : ∀ o ∈ Ĕ ×ˢ Ą n, Z o ≠ 0 := fun o l Γ =>
    𝒴 _ l.1 _ (L.injective (by simpa only [Z,Ĺ l.2,Ď] using Γ))
  let Y : κ → Ð n → Ð n := fun a y => if 𝖛 : y ∈ Ą n then L (G a (N ⟨y,𝖛⟩)) else 0
  have Χ (a) : Đ (Y a) (Ą n) := 𝕡.mpr ((L.continuous.comp ((𝓗 a).comp 𝓁)).congr
    fun y => by simp only [𝕚,𝕛,Y,Ĺ y.2])
  have I (a y) (m : y ∈ Ą n) : Y a y ≠ 0 := fun Γ =>
    r a _ (L.injective (by simpa only [Y,Ĺ m,Ď] using Γ))
  let f : Ð n → Ð n := fun y => Č (Z (1,y))
  let g : κ → Ð n → Ð n := fun a y => Č (Y a y)
  have Κ : Đ f (Ą n) := (𝓠 (S := {z | z ≠ 0}) fun _ h => h).comp
    (ĥ.comp (Ĉ.prodMk Ŝ).continuousOn fun _ m => ⟨⟨š,Ń⟩,m⟩) fun y m => D (1,y) ⟨⟨š,Ń⟩,m⟩
  have 𝓰 (a) : Đ (g a) (Ą n) := (𝓠 (S := {z | z ≠ 0}) fun _ h => h).comp (Χ a) (I a)
  let V : κ → Set (Ą n) := fun a => N ⁻¹' U a
  have 𝓃 (a) : Ō (V a) := (𝔳 a).preimage 𝓁
  have į (a) (o : Ą n) (l : o ∈ V a) : f o.val = g a o.val := by
    simp only [f,g,Z,Y,Ĺ o.2]; congr 2
    rw [Œ 1 (N o) a (by rw [ħ a _ l]; exact 𝓔),ħ a _ l]; simp
  have ġ (o : Ą n) (l : ∀ i, f o.val ∈ Ξ i (b i)) : ∃ a, o ∈ V a := by
    have m := Ὓ L (𝒴 _ ⟨š,Ń⟩ _) ὃ ľ (by simpa only [f,Z,Ĺ o.2] using (ύ n b _ (Ŗ (D (1,o.val) ⟨⟨š,Ń⟩,o.2⟩))).mp l)
    by_cases h2 : ∃ a, q a (N o) ≠ 0
    · obtain ⟨a,p⟩ := h2
      exact ⟨a,𝕨 a (Ų a (N o) (ŀ a _ p) (q a (N o)) (Ż a _) (by simpa only [Œ 1 _ a p,𝔪] using m))⟩
    · push Not at h2; obtain ⟨a,p⟩ := w (N o) (by simpa only [ζ 1 _ h2] using m); exact ⟨a,𝕨 a p⟩
  have J (a) (o : Ą n) (l : ∀ i, g a o.val ∈ Ξ i (b i)) : o ∈ V a :=
    𝕨 a (x a (N o) (Ὓ L (r a _) ὃ ľ (by simpa only [g,Y,Ĺ o.2] using (ύ n b _ (Ŗ (I a _ o.2))).mp l)))
  have Θ : 𝓦 fun a c => π (V a) (V c) := fun a c 𝔱 =>
    ((ũ 𝔱).mono (fun A Ψ => by change q a A ≠ 0; rw [ħ a A Ψ]; exact 𝓔)
      (fun A Ψ => by change q c A ≠ 0; rw [ħ c A Ψ]; exact 𝓔)).preimage N
  let : CompactSpace (Ą n) := isCompact_iff_compactSpace.mp (Ἂ n)
  let P : Set (Ą n) → Prop := fun W =>
    ((∃ i, ∀ o ∈ W, f o.val ∉ Ξ i (b i)) ∧ ∀ a, ∃ j, ∀ o ∈ W, g a o.val ∉ Ξ j (b j)) ∨
    ∃ a, W ⊆ V a ∧ ∀ c ≠ a, ∃ j, ∀ o ∈ W, g c o.val ∉ Ξ j (b j)
  obtain ⟨δa,hδa,𝒳⟩ := lebesgue_number_lemma_of_metric (c := (Subtype.val : {W : Set (Ą n) // Ō W ∧ P W} → Set (Ą n)))
    î (fun W => W.2.1) fun o _ => by
      by_cases l : ∃ a, o ∈ V a
      · obtain ⟨a,p⟩ := l
        have 𝕦 (c : {c : κ // c ≠ a}) : ∃ j, g c.val o.val ∉ Ξ j (b j) :=
          not_forall.mp fun m => Β.mp (Θ c.2) (J c.val o m) p
        choose j İ using 𝕦
        refine 𝓚.mpr ⟨⟨V a ∩ ⋂ c : {c : κ // c ≠ a}, (fun o : Ą n => g c.val o.val) ⁻¹' (Ξ (j c) (b (j c)))ᶜ,
          (𝓃 a).inter (Ï fun c => ((Ἄ _ _).preimage (𝓰 c.val).domRestrict).isOpen_compl),
          Or.inr ⟨a,inter_subset_left,fun c Ŵ => ⟨j ⟨c,Ŵ⟩,fun o l => 𝖃.mp l.2 ⟨c,Ŵ⟩⟩⟩⟩,
          p,𝖃.mpr fun c => İ c⟩
      · have 𝔲 : ∃ i, f o.val ∉ Ξ i (b i) := not_forall.mp fun m => l (ġ o m)
        have 𝖗 (a) : ∃ j, g a o.val ∉ Ξ j (b j) := not_forall.mp fun m => l ⟨a,J a o m⟩
        obtain ⟨i,Λ⟩ := 𝔲; choose j İ using 𝖗
        refine 𝓚.mpr ⟨⟨((fun o : Ą n => f o.val) ⁻¹' (Ξ i (b i))ᶜ) ∩
            ⋂ a, (fun o : Ą n => g a o.val) ⁻¹' (Ξ (j a) (b (j a)))ᶜ,
          (((Ἄ _ _).preimage Κ.domRestrict).isOpen_compl).inter
            (Ï fun a => ((Ἄ _ _).preimage (𝓰 a).domRestrict).isOpen_compl),
          Or.inl ⟨⟨i,fun _ l => l.1⟩,fun a => ⟨j a,fun _ l => 𝖃.mp l.2 a⟩⟩⟩,
          Λ,𝖃.mpr fun a => İ a⟩
  obtain ⟨δh,hδh,𝓙⟩ := έ n (by omega) Z ĥ D
  obtain ⟨δ0,hδ0,𝖘⟩ := 𝖘
  have 𝒿 (a) : ∃ δ > 0, ∀ r, (((n:ℝ)-1)/n)^r * 2 < δ → χ n r (fun o => Ģ (g a o)) (Ħ n) = Ħ n :=
    ή n ὂ _ (𝓰 a) (fun o l => Ŗ (I a o l)) fun o l => by
      have m : -o ∈ Ą n := by simpa only [Ą,𝓲,norm_neg] using l
      change Č (Y a (-o)) = -Č (Y a o); simp only [Y,Ĺ l,Ĺ m,𝕠 a o l m,Ū,𝕳]
  choose 𝔊 ὄ M using 𝒿
  have hδgE : ∃ δ > 0, ∀ a, δ < 𝔊 a := by
    by_cases 𝔍 : ć κ
    · let ų : ℝ := Finset.univ.inf' Ἣ 𝔊
      have Ţ : 0 < ų := (lt_inf'_iff _).mpr (by simpa using ὄ)
      exact ⟨ų/2,by positivity,fun a => (by linarith : ų/2 < ų).trans_le (inf'_le _ (Ω a))⟩
    · exact ⟨1,𝓨,fun a => False.elim (𝔍 ⟨a⟩)⟩
  obtain ⟨δg,hδg,hδ𝕬⟩ := hδgE
  obtain ⟨r,Ţ⟩ := Ῑ n (by omega) (lt_min hδ0 (lt_min hδh (lt_min hδa hδg)))
  let Ľ := Ě (n:ℝ) (E := Ð n)
  let ő : {s : Ò Ĭ // s ∈ Ý n} := ⟨ĭ n b,Ŕ n (𝒲 n) b⟩
  have C : χ n r (fun o => Ģ (f o)) (Ħ n) ő = ∑ a, χ n r (fun o => Ģ (g a o)) (Ħ n) ő := by
    let T : ĉ Ľ →ₗ[č] č := (𝔢 ő).comp (ċ Ľ (Ý n) fun o => Ģ (f o))
    let R : κ → ĉ Ľ →ₗ[č] č := fun a => (𝔢 ő).comp (ċ Ľ (Ý n) fun o => Ģ (g a o))
    change T (ŗ n r (Ħ n)) = ∑ a, R a (ŗ n r (Ħ n))
    rw [← LinearMap.sum_apply]
    refine 𝕊 T (∑ a, R a) _ fun s 𝕧 => ?_
    rw [LinearMap.sum_apply]
    have Ἃ : T (ā Ľ s.val) = ĕ (Ý n) (fun o => Ģ (f o)) s.val ő := Ć (· ő) (Τ Ľ (Ý n) _ s.2)
    have 𝕥 (a) : R a (ā Ľ s.val) = ĕ (Ý n) (fun o => Ģ (g a o)) s.val ő := Ć (· ő) (Τ Ľ (Ý n) _ s.2)
    simp only [Ἃ,𝕥]
    have p : ∀ o ∈ s.val, o ∈ Ą n := fun o l => 𝓸 n (by omega) s.2 l
    obtain ⟨Μ,ś⟩ := s.2.1
    have Ę := ὖ n r (Ħ n) 𝕧
    have B (o) (l : o ∈ s.val) : dist (⟨o,p o l⟩ : Ą n) ⟨Μ,p Μ ś⟩ < δa :=
      (Ę o l Μ ś).trans_lt (Ţ.trans_le ((𝒰 _ _).trans ((𝒰 _ _).trans (𝔂 _ _))))
    obtain ⟨W,Ũ⟩ := 𝒳 ⟨Μ,p Μ ś⟩ (mem_univ _)
    rcases W.2.2 with ⟨⟨i,Λ⟩,Ĵ⟩ | ⟨a,ź,Ĵ⟩
    · rw [Ἕ (Ý n) _ s.val ő (ἡ s.val (fun o => Ģ (f o)) b i fun o l m => Λ ⟨o,p o l⟩ (Ũ (B o l)) (ἔ _ _ _ m))]
      exact (𝕕 fun a _ => by
        obtain ⟨j,İ⟩ := Ĵ a
        exact Ἕ (Ý n) _ s.val ő (ἡ s.val (fun o => Ģ (g a o)) b j fun o l m => İ ⟨o,p o l⟩ (Ũ (B o l)) (ἔ _ _ _ m))).symm
    · rw [𝓀 a (fun c _ Ŵ => by
        obtain ⟨j,İ⟩ := Ĵ c Ŵ
        exact Ἕ (Ý n) _ s.val ő (ἡ s.val (fun o => Ģ (g c o)) b j fun o l m => İ ⟨o,p o l⟩ (Ũ (B o l)) (ἔ _ _ _ m))) (fun h => (h (Ω _)).elim)]
      have ĳ : s.val.image (fun o => Ģ (f o)) = s.val.image (fun o => Ģ (g a o)) :=
        ᾈ fun o l => Ć Ģ (į a ⟨o,p o l⟩ (ź (Ũ (B o l))))
      simp only [ĕ,ĳ]
  have 𝖜 : χ n r (fun o => Ģ (f o)) (Ħ n) ő = d₀ := by
    have m := Ć (· ő) (𝓙 r (Ţ.trans_le ((𝒰 _ _).trans (𝔂 _ _))))
    dsimp [f]; rw [← m]
    simpa only [Z,ņ] using 𝖘 r (Ţ.trans_le (𝔂 _ _))
  have Ň (a : κ) : χ n r (fun o => Ģ (g a o)) (Ħ n) ő = 1 := by
    rw [M a r ((Ţ.trans_le ((𝒰 _ _).trans ((𝒰 _ _).trans (𝒰 _ _)))).trans (hδ𝕬 a)),ἓ n ὂ b]
  rw [𝖜] at C; simpa only [Ň,𝓓,𝔦,nsmul_one] using C.symm

lemma û.q4 {k : ℕ} {ι : Type*} [Ā ι] [þ ι] {f : Ð (k+1) → ι → ℝ} (Z : û f)
    (𝖔 : 0 < k) (p : Ċ (ķ (Fin (k+1))) = Ċ ι)
    (𝔪 : 1 < Ċ ι) {I U} [ć ↥(Iᶜ : Ò ι)]
    (𝖓 : I.card = k+1) (r : U ⊆ I) (Ἲ : U.card = k)
    (𝒴 : ∀ u : Ð (k+1), ‖u‖ = 1 → I ⊆ đ f u → đ f u = I)
    {w} (𝕤 : ‖w‖ = 1) (Λ : ∀ i ∈ I, 0 < f w i) :
    ∃ u : Ð (k+1), ‖u‖ = 1 ∧ U ⊆ đ f u ∧ ¬ đ f u ⊆ I := by
  obtain ⟨Ἷ,𝓬⟩ := 𝔀.mp (by rw [𝔲 r,𝖓,Ἲ]; omega : 0 < (I \ U).card)
  obtain ⟨ὄ,𝔅⟩ := 𝓰.mp 𝓬
  let 𝕟 : Fin (k+1) ≃ ↥I := (Fintype.equivFinOfCardEq (by simpa using 𝖓)).symm
  let a : Fin (k+1) ≃ ↥I := (Equiv.swap 0 (𝕟.symm ⟨Ἷ,ὄ⟩)).trans 𝕟
  have 𝔁 : (a 0).val = Ἷ := by simp [a]
  suffices R : ∃ u : Ð (k+1), ‖u‖ = 1 ∧ (∀ j : Fin k, 0 < f u (a j.succ).val) ∧ ¬ đ f u ⊆ I by
    obtain ⟨u,ħ,ὁ,hn'⟩ := R
    refine ⟨u,ħ,fun j 𝓃 => ?_,hn'⟩
    obtain ⟨l,𝕧⟩ := a.surjective ⟨j,r 𝓃⟩
    have 𝕥 : (a l).val = j := Ć 𝓧 𝕧
    have 𝕙 : l ≠ 0 := fun h => 𝔅 (by rw [h,𝔁] at 𝕥; exact 𝕥 ▸ 𝓃)
    obtain ⟨q,rfl⟩ := Fin.eq_succ_of_ne_zero 𝕙
    exact (ĵ f u _).mpr (𝕥 ▸ ὁ q)
  by_contra Ũ; push Not at Ũ
  obtain ⟨e,z,he,𝓓,Y,ὂ,𝓕⟩ := Z.kx a 𝕤 Λ
  let L := Ł f w (ŕ a z)
  let : Ā L := 𝓕.fintype
  have ņ : I.Nonempty := ⟨(a 0).val,(a 0).2⟩
  have Ľ (c : L) : ‖c.val‖ = 1 := c.2.1
  have Ŵ (c : L) : f c.val = ŕ a z := c.2.2.1
  have Ę (c : L) : 0 < ⟪w,c.val⟫ := Z.ᾆ ņ 𝕤 Λ (𝔸 a Y) c.2
  have İ (c : L) : đ f c.val = I := by
    ext i; rw [ĵ,Ŵ c]; by_cases M : i ∈ I
    · exact iff_of_true (𝔸 a Y i M) M
    · rw [ἄ a z M]; simp [M]
  choose d D δ 𝓴 𝖛 hδ hreg using fun c : L => Z.k5 a 𝕤 (Ľ c) e he 𝓓 (Ę c) (Ŵ c) ὂ
  have 𝔯 : (Ċ L : č) = 1 := by
    let v := θ ↥(Iᶜ : Ò ι)
    have Ż (i : ↥(Iᶜ : Ò ι)) : 0 < v i := by change 0 < (Ċ ↥(Iᶜ : Ò ι) : ℝ)⁻¹; positivity
    let y := ŷ I (1/2:ℝ) (ŕ a z) (1/2:ℝ) v
    have Ψ : y ≠ 0 := ὡ ņ (by norm_num) (𝔸 a Y) _
    let F : ğ (Fin (k+1)) → Æ ι := fun A => Ġ 2 (ē f A.val)
    let G : L → ğ (Fin (k+1)) → Æ ι := fun c A => Ġ 2 (Ş f c.val (d c) a (D c) A.val)
    let K : L → Set (ğ (Fin (k+1))) := fun c => {A | F A = (‖F A‖ / ‖y‖) • y ∧ A.val⁺ = ą A.val⁺ • Ă c.val}
    let S : L → Set (ğ (Fin (k+1))) := fun c => ᾞ f I w c.val (d c) (δ c)
    have 𝓳 : Ē F := (𝔊 2 _).comp (Z.ἧ.comp_continuous ı fun A => A.2.1)
    have Ţ (A : ğ (Fin (k+1))) : F A ≠ 0 := fun 𝕣 => Ὠ A.2 ((Z.𝕌 A.2.1).mp (Χ 2 𝕣))
    have ľ (A : ğ (Fin (k+1))) (T : F A = (‖F A‖ / ‖y‖) • y) :
        IsUnit A.val ∧ Ο A.val ∧ (ú (Fin (k+1))) A.val⁺ w ≠ 0 ∧ 0 < ą A.val⁻ ∧ ě w A.val ∈ L :=
      Z.k9 ņ 𝒴 𝕤 Λ (𝔸 a Y) (fun i M => ἄ a z M) (ᾚ a z) Ż (ῇ _) A.2
        (𝒱 (Κ.mpr (Ţ A)) (Κ.mpr Ψ)) T
    have 𝕢 (c : L) (i) (M : i ∈ I) : y i = (1/2:ℝ) * f c.val i := by rw [Ŵ c]; exact 𝕰 I _ _ _ _ M
    have 𝓖 (i) (M : i ∉ I) : y i ≤ 0 := by
      have n := ἃ I (1/2:ℝ) (ŕ a z) (1/2:ℝ) v ⟨i,ž.mpr M⟩; change y i = _ at n
      rw [n]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Ż _).le
    have 𝖗 (𝒹 : Æ ι) {t : ℝ} (J : 0 < t) (𝓫 : 𝒹 = t • y) : 𝒹 = (‖𝒹‖ / ‖y‖) • y := by
      rw [𝓫,Ś,Ι,ő J,mul_div_cancel_right₀ _ (Ų.mpr Ψ)]
    let m := Ċ ι
    let : NeZero m := ⟨by dsimp [m]; omega⟩
    let 𝔏 := 𝓂 2 ℝ ℝ ((𝒶 _).trans (æ p))
    let 𝔩 := 𝓂 2 ℝ ℝ (𝒶 ι)
    let b : Fin m → Bool := fun _ => false
    let 𝕨 : Æ ι ≃ₗᵢ[ℝ] Ð m := 𝔩.trans (ò (ℝ ∙ (𝔩 (Č y) - 𝒟 m b))ᗮ)
    have 𝓁 : 𝕨 (Č y) = 𝒟 m b := 𝖈 ((𝔩.norm_map _).trans (Ŗ Ψ) |>.trans (𝔽 m b).symm)
    let 𝕝 : Ð m → ü (Fin (k+1)) := fun x => Ŋ (𝔏.symm x)
    have 𝓮 (x) (H : x ∈ Ą m) : 𝕝 x ≠ 0 := fun Y =>
      ὓ m (by omega) H (𝔏.symm.injective ((𝕹 (Y.trans (Ď _).symm)).trans (Ď _).symm))
    let N : Ą m → ğ (Fin (k+1)) := fun x => ⟨𝔎 (𝕝 x.val),ᾜ (𝓍 _) (𝓮 _ x.2)⟩
    have Ὀ : Ē N := (ῖ.comp_continuous (((Ἡ Ŋ).comp 𝔏.symm.continuous).comp ı)
      fun x => 𝓮 _ x.2).subtype_mk _
    have 𝓱 (x) (H : x ∈ Ą m) (n : -x ∈ Ą m) : (N ⟨-x,n⟩).val = -(N ⟨x,H⟩).val := by simp only [N,𝕝,Ū,ᾝ]
    let 𝖘 : Ð m → Ð m := fun x => if H : x ∈ Ą m then 𝕨 (F (N ⟨x,H⟩)) else 0
    have 𝔄 : Đ 𝖘 (Ą m) := 𝕡.mpr ((𝕨.continuous.comp (𝓳.comp Ὀ)).congr fun x => by simp only [𝕚,𝕛,𝖘,Ĺ x.2])
    have 𝔍 (x) (H : x ∈ Ą m) : 𝖘 x ≠ 0 := fun Y => Ţ _ (𝕨.injective (by simpa only [𝖘,Ĺ H,Ď] using Y))
    obtain ⟨δ0,hδ0,ὄ⟩ := ή m 𝔪 (fun x => Č (𝖘 x)) ((𝓠 (S := {z | z ≠ 0}) fun _ h => h).comp 𝔄 𝔍)
      (fun x H => Ŗ (𝔍 x H)) fun x H => by
        have n : -x ∈ Ą m := by simpa only [Ą,𝓲,norm_neg] using H
        have h2 : F (N ⟨-x,n⟩) = -F (N ⟨x,H⟩) := by simp only [F,𝓱 x H n,𝕱,ὃ]
        change Č (𝖘 (-x)) = -Č (𝖘 x); simp only [𝖘,Ĺ H,Ĺ n,h2,Ū,𝕳]
    refine 𝕩 𝔪 b N Ὀ 𝕨 Ψ 𝓁 F 𝓳 Ţ 1 ⟨δ0,hδ0,fun r ὂ => by rw [ὄ r ὂ,ἓ m 𝔪 b]⟩
      G (fun c => (𝔊 2 _).comp ((Z.js c.val (d c) a (D c)).comp_continuous ı fun A => A.2.1))
      (fun c A 𝕣 => Z.mP (Ľ c) (d c) (𝓴 c) (𝖛 c) a (İ c) (D c) A.2.1 (Ὠ A.2) (Χ 2 𝕣))
      (fun c x H n => by simp only [G,𝓱 x H n,pR,ὃ]) K S
      (fun c => ((Å Ŝ ((𝔈.div_const _).smul Ĉ)).preimage 𝓳).inter
        (Å (𝓞.comp_continuous ı fun A => A.2.1) ((𝔜.comp (𝓞.comp_continuous ı fun A => A.2.1)).smul Ĉ)))
      (fun c => Z.pL I w c.val (d c) (δ c))
      (fun c A T => by
        have O := ľ A T.1; have J := 𝓺 O.2.1
        have 𝒿 : ě w A.val = c.val := ἅ (Ľ c) J T.2 (Ę c)
        refine ⟨O.1,O.2.1,O.2.2.1,by simpa only [𝒿,Ŵ c] using 𝔸 a Y,by rw [𝒿,Œ,Ľ c]; norm_num,
          by rw [𝒿,ď,𝔷 c.val (d c) (𝓴 c),ũ,𝔳]; exact hδ c,by rw [Ὤ A.2.1 (Ľ c) J T.2]; exact J,
          nv (d c) A.2.1 O.1 (Ľ c) (𝓴 c) (𝖛 c) J T.2⟩)
      (fun c 𝔮 𝔱 => Β.mpr fun A T 𝕘 => by
        have J := 𝓺 (ľ A T.1).2.1
        exact 𝔱 (𝒻 ((ἅ (Ľ c) J T.2 (Ę c)).symm.trans (ἅ (Ľ 𝔮) J 𝕘.2 (Ę 𝔮)))))
      (fun A ⟨t,J,𝓪⟩ => by
        have n := 𝖗 _ J 𝓪; have O := ľ A n
        exact ⟨⟨ě w A.val,O.2.2.2.2⟩,n,𝓹 O.2.1 O.2.2.1⟩)
      (fun c A ⟨t,J,𝓪⟩ => by
        obtain ⟨_,_,𝒯,ᾌ⟩ := Z.pQ (Ľ c) (d c) (𝓴 c) (𝖛 c) a (İ c) (D c) A.2.1 (by norm_num : (0:ℝ)<1/2) J (𝕢 c) 𝓖 (Χ 2 𝓪)
        exact ⟨𝖗 _ J (by simpa only [F,G,𝒯] using 𝓪),by rw [show ą A.val⁺ = ĸ c.val A.val by rw [ą,ᾌ,𝒾,𝕭,Ľ c,Ů,ġ,Į]]; exact ᾌ⟩)
      (fun c A T t J 𝕣 => by
        have R := 𝕆 T.2.2.1
        exact (Z.ῼ A.2.1 (Ľ c) R (d c) (𝓴 c) (𝖛 c) a (İ c) (𝒴 _ R fun i M => (ĵ f _ i).mpr (T.2.2.2.1 i M))
          (D c) (𝓺 T.2.1) (𝓹 T.2.1 T.2.2.1)).1 T.2.2.2.2.2.2.1 t J (Χ 2 𝕣))
      (fun c A T t J ⟨b',hb',𝒯⟩ => by
        have R := 𝕆 T.2.2.1; have 𝔃 := Χ 2 𝒯
        obtain ⟨𝖇,Ἱ⟩ := (Z.ῼ A.2.1 (Ľ c) R (d c) (𝓴 c) (𝖛 c) a (İ c)
          (𝒴 _ R fun i M => (ĵ f _ i).mpr (T.2.2.2.1 i M)) (D c)
          (𝓺 T.2.1) (𝓹 T.2.1 T.2.2.1)).2 T.2.2.2.2.1 T.2.2.2.2.2.2.2
          (hreg c _ R T.2.2.2.2.1 T.2.2.2.2.2.1) (𝕢 c) J 𝔃
        exact ⟨𝖗 _ hb' (Ć (Ġ 2) (Ἱ.symm.trans 𝔃)),𝖇 ▸ 𝓹 T.2.1 T.2.2.1⟩)
  have 𝕠 : (Ċ L : č) = 0 := by
    let B := {u : Ð (k+1) | ‖u‖ = 1}
    let Γ (s : ℝ) (v : Ð k) : Ð (k+1) := Ġ 2 (Fin.cases s fun i => v i)
    have į (s : ℝ) (v : Ð k) : Γ s v 0 = s := rfl
    have ś (s : ℝ) (v : Ð k) (i : Fin k) : Γ s v i.succ = v i := rfl
    have ĳ {X : Type} [𝓅 X] {s : X → ℝ} {v : X → Ð k} (R : Ē s) (Ż : Ē v) :
        Ē (fun x => Γ (s x) (v x)) :=
      (𝔊 2 _).comp (ß fun i => Fin.cases R (fun j => (𝓗 2 _ j).comp Ż) i)
    have 𝒳 {s : ℝ} {v : Ð k} (h : Γ s v = 0) : s = 0 ∧ v = 0 :=
      ⟨Ć (fun u : Ð (k+1) => u 0) h,by ext i; exact Ć (fun u : Ð (k+1) => u i.succ) h⟩
    have 𝕞 (s : ℝ) (v : Ð k) : Γ (-s) (-v) = -Γ s v := by
      ext i; exact Fin.cases rfl (fun _ => rfl) i
    let g : Ð (k+1) → Ð k := fun u => 𝓆 a (f u)
    have 𝕥 : Ē g := (𝓆 a).continuous_of_finiteDimensional.comp (ß fun i => (Z.𝓢 i).continuous)
    let C : ℝ × B → Ð (k+1) := fun o => Γ ⟪w,o.2.val⟫ (o.1 • g o.2.val - z)
    have 𝔃 : Ē C := ĳ (Ĉ.inner Ķ.subtype_val) ((Δ.smul (𝕥.comp Ķ.subtype_val)).sub Ĉ)
    have Θ (t) (J : t ∈ Ĕ) (u : B) : C (t,u) ≠ 0 := fun H => by
      obtain ⟨𝓃,Ż⟩ := 𝒳 H
      have R : g u.val = 0 := by
        ext j; exact Ň (Ű fun Ἳ => Z.𝒦 w u.val 𝕤 u.2 𝓃 (a j.succ).val ⟨Λ _ (a j.succ).2,Ἳ⟩) (Z.ý _ u.2 _)
      change t • g u.val - z = 0 at Ż; rw [R,ũ,å,neg_eq_zero] at Ż
      have n := Y.1 (⟨0,𝖔⟩ : Fin k); rw [Ż] at n; exact 𝖜 0 n
    let F : B → Ð (k+1) := fun u => Γ ⟪w,u.val⟫ (g u.val - z)
    have 𝓳 : Ē F := ĳ (Ĉ.inner ı) ((𝕥.comp ı).sub Ĉ)
    have Ţ (u : B) : F u ≠ 0 := by simpa only [C,F,Ĵ] using Θ 1 ⟨š,Ń⟩ u
    let G : L → B → Ð (k+1) := fun c u => Γ ⟪c.val,u.val⟫ (D c ((d c).toContinuousLinearMap.adjoint u.val))
    let K : L → Set B := fun c => {u | u.val = c.val}
    let S : L → Set B := fun c => {u | 0 < ⟪w,u.val⟫ ∧ 0 < ⟪c.val,u.val⟫ ∧ ‖ď c.val (d c) u.val‖ < δ c}
    let y := Γ 1 (0 : Ð k)
    have Ψ : y ≠ 0 := fun h => 𝓔 (𝒳 h).1
    have ὅ (c : L) (u : B) (𝓒 : 0 < ⟪c.val,u.val⟫) (𝕔 : ď c.val (d c) u.val = 0) : u.val = c.val := by
      have n := 𝓌 c.val (d c) (Ľ c) (𝓴 c) (𝖛 c) u.2 𝓒; rw [𝕔,𝕸 (Ľ c)] at n; exact n.symm
    let b : Fin (k+1) → Bool := fun _ => false
    let 𝕨 := ò (ℝ ∙ (Č y - 𝒟 (k+1) b))ᗮ
    have 𝓁 : 𝕨 (Č y) = 𝒟 (k+1) b := 𝖈 ((Ŗ Ψ).trans (𝔽 (k+1) b).symm)
    let N : Ą (k+1) → B := fun o => ⟨Č o.val,Ŗ (ὓ (k+1) (by omega) o.2)⟩
    have Ὀ : Ē N := ((𝓠 fun _ H => ὓ (k+1) (by omega) H).domRestrict).subtype_mk _
    let 𝓙 : ℝ × Ð (k+1) → Ð (k+1) := fun o => if H : o.2 ∈ Ą (k+1) then 𝕨 (C (o.1,N ⟨o.2,H⟩)) else 0
    have 𝔰 : Đ 𝓙 (Ĕ ×ˢ Ą (k+1)) := 𝕡.mpr ((𝕨.continuous.comp
      (𝔃.comp (ı.fst.prodMk (Ὀ.comp (ı.snd.subtype_mk fun o : (Ĕ ×ˢ Ą (k+1) : Set _) => o.2.2))))).congr
      fun o => by simp only [𝕚,𝕛,𝓙,Ĺ o.2.2])
    have ų : ∀ o ∈ Ĕ ×ˢ Ą (k+1), 𝓙 o ≠ 0 := fun o ᾍ Y =>
      Θ _ ᾍ.1 _ (𝕨.injective (by simpa only [𝓙,Ĺ ᾍ.2,Ď] using Y))
    obtain ⟨δc,hδc,𝔉⟩ := έ (k+1) (by omega) 𝓙 𝔰 ų
    have ᾎ : Đ (fun x => Č (𝓙 (0,x))) (Ą (k+1)) := (𝓠 (S := {z | z ≠ 0}) fun _ h => h).comp
      (𝔰.comp (Ĉ.prodMk Ŝ).continuousOn fun _ H => ⟨⟨Ń,š⟩,H⟩) fun x H => ų (0,x) ⟨⟨Ń,š⟩,H⟩
    obtain ⟨δm,hδm,𝓯⟩ := Ῠ (k+1) (by omega) b _ ᾎ
      (fun x H => Ŗ (ų (0,x) ⟨⟨Ń,š⟩,H⟩)) fun x H he => by
        obtain ⟨b',_,𝒽⟩ := Ὓ 𝕨 (Θ _ ⟨Ń,š⟩ (N ⟨x,H⟩)) Ψ 𝓁 (by simpa only [𝓙,Ĺ H] using he)
        have Ż := Ć (fun v : Ð (k+1) => v (Fin.succ ⟨0,𝖔⟩)) 𝒽
        have n := Y.1 (⟨0,𝖔⟩ : Fin k)
        simp only [C,y,ŀ,å,ś,PiLp.neg_apply,υ,𝕦,ġ,Ç] at Ż; linarith
    refine 𝕩 (by omega : 1 < k+1) b N Ὀ 𝕨 Ψ 𝓁 F 𝓳 Ţ 0
      ⟨min δc δm,lt_min hδc hδm,fun r ὂ => by
        have n := 𝔉 r (ὂ.trans_le (𝔂 _ _))
        simp only [𝓙,C,Ĵ] at n; rw [← n]; exact 𝓯 r (ὂ.trans_le (𝒰 _ _))⟩
      G (fun c => ĳ (Ĉ.inner ı) ((D c).continuous.comp ((d c).toContinuousLinearMap.adjoint.continuous.comp ı)))
      (fun c u Y => by
        obtain ⟨n,h2⟩ := 𝒳 Y
        have ὀ : (d c).toContinuousLinearMap.adjoint u.val = 0 := (D c).injective (h2.trans (D c).map_zero.symm)
        have 𝕕 := 𝔒 c.val (d c) (Ľ c) (𝓴 c) (𝖛 c) u.val
        rw [n,ὀ,ŀ,Ď,ζ] at 𝕕; exact Ų.mp (by rw [u.2]; exact 𝓔) 𝕕.symm)
      (fun c x H n => by simp only [G,N,𝕳,𝖖,Ū,𝕞]) K S
      (fun c => Å ı Ĉ)
      (fun c => ((σ (f := fun _ : Ð (k+1) => (0:ℝ)) Ĉ (Ĉ.inner Ŝ)).inter
        ((ὸ c.val (d c)).norm.isOpen_inter_preimage (σ Ĉ (Ĉ.inner Ŝ)) (isOpen_Iio : Ō (Iio (δ c))))).preimage ı)
      (fun c u ħ => by
        change u.val = c.val at ħ; change 0 < ⟪w,u.val⟫ ∧ 0 < ⟪c.val,u.val⟫ ∧ ‖ď c.val (d c) u.val‖ < δ c
        rw [ħ,Œ,Ľ c,Ů]; refine ⟨Ę c,𝓨,?_⟩; rw [ď,𝔷 c.val (d c) (𝓴 c),ũ,𝔳]; exact hδ c)
      (fun c 𝔮 𝔱 => Β.mpr fun u ħ 𝔭 => 𝔱 (𝒻 (ħ.symm.trans 𝔭)))
      (fun u ⟨b',hb',R⟩ => by
        have 𝓃 : 0 < ⟪w,u.val⟫ := (by simpa only [F,y,į,υ,ġ,Į] using Ć (fun v : Ð (k+1) => v 0) R : ⟪w,u.val⟫ = b') ▸ hb'
        have 𝕧 : g u.val = z := by
          ext j; exact 𝔫.mp (by simpa only [F,y,ś,PiLp.sub_apply,υ,𝕦,ġ,Ç] using Ć (fun v : Ð (k+1) => v j.succ) R)
        have 𝒲 : đ f u.val ⊆ I := Ũ u.val u.2 fun j => by
          have n : f u.val (a j.succ).val = z j := Ć (· j) 𝕧; rw [n]; exact Y.1 j
        have 𝖙 (i) (M : i ≠ (a 0).val) : f u.val i = ŕ a z i := by
          by_cases ź : i ∈ I
          · obtain ⟨j,𝔬⟩ := a.surjective ⟨i,ź⟩
            have 𝓚 : (a j).val = i := Ć 𝓧 𝔬
            have ᾐ : j ≠ 0 := fun h => M (by simpa only [h] using 𝓚.symm)
            obtain ⟨l,rfl⟩ := Fin.eq_succ_of_ne_zero ᾐ
            rw [← 𝓚,Ἀ,ἆ]; exact Ć (· l) 𝕧
          · rw [ἄ a z ź]; exact Ň (Ű fun h => ź (𝒲 ((ĵ f u.val i).mpr h))) (Z.ý _ u.2 _)
        have 𝖚 : ∑ i, (f u.val i - ŕ a z i) = f u.val (a 0).val - ŕ a z (a 0).val :=
          𝓀 (a 0).val (fun i _ M => 𝔫.mpr (𝖙 i M)) (fun h => (h (Ω _)).elim)
        rw [Ἶ,Z.𝒩 _ u.2,ᾚ,𝓭] at 𝖚
        have 𝔇 : f u.val = ŕ a z := funext fun i => if M : i = (a 0).val then M ▸ 𝔫.mp 𝖚.symm else 𝖙 i M
        exact ⟨⟨u.val,u.2,𝔇,𝓃.le⟩,rfl⟩)
      (fun c u ⟨b',hb',R⟩ => by
        have Α : ⟪c.val,u.val⟫ = b' := by simpa only [G,y,į,υ,Į,ġ] using Ć (fun v : Ð (k+1) => v 0) R
        have 𝖕 : D c ((d c).toContinuousLinearMap.adjoint u.val) = 0 := by
          ext i; simpa only [G,y,ś,υ,𝕦,ġ,Ç] using Ć (fun v : Ð (k+1) => v i.succ) R
        exact ὅ c u (Α ▸ hb') (by rw [ď,(D c).injective (𝖕.trans (D c).map_zero.symm),ũ]))
      (fun c u ħ t J Y => by
        have n := Ć (fun v : Ð (k+1) => v 0) Y
        simp only [𝖉,υ,F,G,į,ġ,𝕦] at n
        rcases lt_or_eq_of_le J.2 with 𝕧 | rfl
        · have := ř (sub_pos.mpr 𝕧) ħ.1; have := Ź J.1 ħ.2.1.le; linarith
        · linarith [ħ.2.1])
      (fun c u ħ t J ⟨b',_,ὁ⟩ => by
        have n : (1-t) • (g u.val - z) + t • D c ((d c).toContinuousLinearMap.adjoint u.val) = 0 := by
          ext i; simpa only [𝖉,υ,F,G,y,ś,𝕦,ġ,Ç] using Ć (fun v : Ð (k+1) => v i.succ) ὁ
        have h2 : ď c.val (d c) u.val ≠ 0 → 0 < ⟪ď c.val (d c) u.val,(d c).toContinuousLinearMap.adjoint u.val⟫ := fun Ż => by
          rw [show (d c).toContinuousLinearMap.adjoint u.val = ⟪c.val,u.val⟫ • ď c.val (d c) u.val by rw [ď,ů,𝓩 (ĥ ħ.2.1),Ĵ],ű,Œ]
          exact ř ħ.2.1 (ᾏ (Κ.mpr Ż))
        have ὀ : g u.val - z = 𝓆 a (f u.val - f c.val) := by
          rw [Μ,Ŵ c]; congr 1; ext j; exact ((Ἀ a z j.succ).trans (ἆ z j)).symm
        exact ὅ c u ħ.2.1 (ᾰ (D c) (g := fun _ : Ð k => g u.val - z) (v := ď c.val (d c) u.val)
          (b := (d c).toContinuousLinearMap.adjoint u.val) (ὀ ▸ hreg c u.val u.2 ħ.2.1 ħ.2.2) h2 𝓨 J (by simpa only [Ĵ] using n)))
  exact zero_ne_one (𝕠.symm.trans 𝔯)

def ł {V ι : Type*} [ħ V] [Ā ι] (f : V → ι → ℝ) (S : Ò ι) : Prop :=
  ∃ u : V, ‖u‖ = 1 ∧ S ⊆ đ f u

lemma û.fQ {k n : ℕ} {ι : Type*} [Ā ι] {f : Ð k → ι → ℝ} (b : û f) (q : n < k)
    (v : Fin n → Ð k) (l : ∀ j, ‖v j‖ = 1) : ∃ i, ∀ j, i ∉ đ f (v j) := by
  let W := 𝓥 ℝ (Set.range v)
  have p : W ≠ ⊤ := fun he => by
    have g := finrank_le_of_span_eq_top he
    rw [show Module.finrank ℝ (Ð k) = k by simp,𝒽] at g; omega
  obtain ⟨w,h,m⟩ := (Submodule.ne_bot_iff Wᗮ).mp fun he => p (Submodule.orthogonal_eq_bot_iff.mp he)
  have a : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := 𝓤 m
  obtain ⟨i,o⟩ := b.𝖀 a
  exact ⟨i,fun j c => Finset.disjoint_left.mp (b.qL (l j) a (by
    rw [ű,Submodule.inner_right_of_mem_orthogonal (Ἳ (mem_range_self j)) h,Ç])) c o⟩

lemma û.kZ {ι : Type*} [Ā ι] [þ ι] {f : Ð 3 → ι → ℝ} (r : û f) (c : Fintype.card ι = 6) :
    (∀ U : Ò ι, U.card = 3 → (ł f U ↔ ¬ ł f Uᶜ)) ∧
    (∀ P : Ò ι, P.card = 2 → ((Pᶜ : Ò ι).filter fun w => ł f (insert w P)).card = 2) := by
  have Ŵ {u} (o : ‖u‖ = 1) : (đ f u).card ≤ 3 := by
    obtain ⟨e,z⟩ := ὥ 2 o
    have 𝓴 := ((r.ᾀ e).ᾁ (đ f u)ᶜ fun x Ś i ő => Ň (Ű fun ś => r.𝒦 u (e x) o (by simpa using Ś)
      (z x) i ⟨(ĵ _ _ _).mp (by simpa using ő),ś⟩) (r.ý _ (by simpa using Ś) i)).Ώ
    have Ũ : Ċ (ķ (Fin 2)) = 3 := by decide
    rw [Ũ,Ċ,𝖊,𝒿,c] at 𝓴; omega
  have Ę {U} (G : ł f U) : ∃ I : Ò ι, I.card = 3 ∧ ł f I ∧ U ⊆ I := by
    obtain ⟨w,g,a⟩ := G; obtain ⟨u,o,b,𝓂⟩ := ι f g
    have İ := Ŵ o
    have 𝓴 := r.dn (k := 2) (by rw [Ċ,Ċ,c]; decide) (by rw [Ċ,c]; omega) o 𝓂
    have Ũ : Ċ (ķ (Fin 2)) = 3 := by decide
    rw [Ũ,Ċ,𝖊,𝒿,c] at 𝓴
    exact ⟨đ f u,by omega,⟨u,o,Ì _⟩,a.trans b⟩
  have ź {i j : ι} (M : i ≠ j) : ∃ u : Ð 3, ‖u‖ = 1 ∧ 0 < f u i ∧ 0 < f u j := by
    let y : ι → ℝ := fun l => if l = i ∨ l = j then 1 else -1
    have 𝖙 : y ≠ 0 := fun h => by have := congrFun h i; simp [y] at this
    obtain ⟨A,_,t,𝕥,z⟩ := r.pK (by rw [Ċ,Ċ,c]; decide) 𝖙
    obtain ⟨u,ı,o,𝔱⟩ := (r.Ἠ A i).mp (by rw [z]; simpa [y] using 𝕥)
    obtain ⟨v,𝕨,𝖛,𝖗⟩ := (r.Ἠ A j).mp (by rw [z]; simpa [y] using 𝕥)
    let W := Ř ((ú (Fin 3)) A⁺).toLinearMap
    have Β (w) (D : w ∈ W) (g : ‖w‖ = 1) (l) (𝕠 : l ≠ i) (𝓯 : l ≠ j) : f w l = 0 :=
      r.e0 (I := {i,j}) (fun 𝓃 Χ => by
        have 𝕢 : ¬ (𝓃 = i ∨ 𝓃 = j) := by simpa only [𝓁,𝔁] using Χ
        rw [z]; simp only [Α,ġ,y,Ã 𝕢,mul_neg_one]; linarith) D g (by simp [𝕠,𝓯])
    have Δ {w} (D : w ∈ W) (g : ‖w‖ = 1) : f w i + f w j = 1 := by
      have a : ∑ l, f w l = ∑ l ∈ ({i,j} : Ò ι), f w l :=
        (𝓐 (Γ _) fun l _ İ => Β w D g l (by aesop) (by aesop)).symm
      simpa only [sum_pair M] using a.symm.trans (r.𝒩 w g)
    by_contra ų
    have T (w) (g : ‖w‖ = 1) : ¬ (0 < f w i ∧ 0 < f w j) := fun h => ų ⟨w,g,h⟩
    have Ţ : f u i = 1 := by have := Ň (not_lt.mp fun ś => T u o ⟨𝔱,ś⟩) (r.ý u o j); linarith [Δ ı o]
    have Y : f v i = 0 := Ň (not_lt.mp fun ś => T v 𝖛 ⟨ś,𝖗⟩) (r.ý v 𝖛 i)
    obtain ⟨O,Ū,hv',Μ,ὄ⟩ : ∃ O : Ð 3, O ∈ W ∧ ‖O‖ = 1 ∧ f O i = 0 ∧ 0 ≤ ⟪u,O⟫ :=
      if h : 0 ≤ ⟪u,v⟫ then ⟨v,𝕨,𝖛,Y,h⟩
      else ⟨-v,W.neg_mem 𝕨,by simpa using 𝖛,by simpa only [r.ώ] using Y,by simp only [𝖖]; linarith⟩
    let p : ℝ → Ð 3 := fun s => (1-s) • u + s • O
    have N (s) (L : s ∈ Ĕ) : p s ≠ 0 := fun 𝔳 => by
      have 𝓱 : (1-s) + s * ⟪u,O⟫ = 0 := by simpa only [p,𝕣,ű,Œ,o,Ů,Į,𝕤] using Ć (⟪u,·⟫) 𝔳
      have 𝓲 : s = 1 := by nlinarith [L.2,Ź L.1 ὄ]
      have : O = 0 := by simpa only [p,𝓲,𝓭,ŀ,Ĵ,𝒴] using 𝔳
      simp [this] at hv'
    let q : ℝ → Ð 3 := fun s => Č (p s)
    have 𝕡 : Đ q Ĕ := (𝓠 (S := p '' Ĕ) (by rintro _ ⟨s,L,rfl⟩; exact N s L)).comp
      (((Ĉ.sub Ŝ).smul Ĉ).add (Ŝ.smul Ĉ)).continuousOn fun s L => ⟨s,L,rfl⟩
    obtain ⟨s,L,ὂ⟩ := intermediate_value_Icc' (š : (0:ℝ) ≤ 1) ((r.𝓢 i).continuous.comp_continuousOn 𝕡)
      (show (1/2:ℝ) ∈ Set.Icc (f (q 1) i) (f (q 0) i) by
        rw [show q 0 = u by simp only [q,p,ζ,Ĵ,ŀ,ľ,Č,o,inv_one,Ĵ],
          show q 1 = O by simp only [q,p,𝓭,ŀ,Ĵ,𝒴,Č,hv',inv_one,Ĵ],Ţ,Μ]; constructor <;> norm_num)
    have Ι : f (q s) i + f (q s) j = 1 := Δ (W.smul_mem _ (W.add_mem (W.smul_mem _ ı) (W.smul_mem _ Ū))) (Ŗ (N s L))
    change f (q s) i = 1/2 at ὂ
    exact T (q s) (Ŗ (N s L)) ⟨by linarith,by linarith⟩
  let A : Ò (Ò ι) := (Finset.univ.powersetCard 3).filter (ł f)
  have m {U} : U ∈ A ↔ U.card = 3 ∧ ł f U := by simp only [A,Λ,𝔍,Γ,true_and]
  have Ď {U} (G : ł f U) : ¬ ł f Uᶜ := fun ⟨v,𝖛,𝕧⟩ => by
    obtain ⟨u,o,a⟩ := G
    obtain ⟨i,ő⟩ := r.fQ (n := 2) (by decide) ![u,v] fun j => by fin_cases j <;> simp [o,𝖛]
    exact if h : i ∈ U then ő 0 (a h) else ő 1 (𝕧 (ž.mpr h))
  have Ķ {P : Ò ι} (𝓀 : P.card = 2) : 2 ≤ (A.filter (P ⊆ ·)).card := by
    obtain ⟨i,j,M,rfl⟩ := card_eq_two.mp 𝓀
    obtain ⟨u,o,𝓮,𝔰⟩ := ź M
    obtain ⟨I,H,Κ,R⟩ := Ę (U := {i,j}) ⟨u,o,fun l İ => by
      simp only [𝓁,𝔁] at İ; rcases İ with rfl | rfl <;> exact (ĵ _ _ _).mpr (by assumption)⟩
    obtain ⟨w,g,Ż⟩ := Κ
    have Θ : (Iᶜ : Ò ι).Nonempty := 𝔀.mp (by rw [𝒿,c,H]; decide)
    let : ć ↥(Iᶜ : Ò ι) := Θ.to_subtype
    obtain ⟨u',hu',e',g'⟩ := r.q4 (k := 2) (by decide) (by rw [Ċ,Ċ,c]; decide) (by rw [Ċ,c]; omega) H R (by simp [M])
      (fun u o Ų => (𝓽 Ų (by rw [H]; exact Ŵ o)).symm) g fun l İ => (ĵ f w l).mp (Ż İ)
    obtain ⟨I',ĥ,𝖜,Z⟩ := Ę ⟨u',hu',Ì _⟩
    have 𝓅 : I' ≠ I := fun z => g' (z ▸ Z)
    have Ľ : {I,I'} ⊆ A.filter ({i,j} ⊆ ·) := fun J 𝓳 => by
      simp only [𝓁,𝔁] at 𝓳; rcases 𝓳 with rfl | rfl
      · exact Λ.mpr ⟨m.mpr ⟨H,w,g,Ż⟩,R⟩
      · exact Λ.mpr ⟨m.mpr ⟨ĥ,𝖜⟩,e'.trans Z⟩
    simpa [𝓅.symm] using 𝒹 Ľ
  have B : A.image compl ⊆ Finset.univ.powersetCard 3 \ A := fun U G => by
    obtain ⟨V,Ω,rfl⟩ := ĳ.mp G; obtain ⟨𝓗,υ⟩ := m.mp Ω
    exact 𝓰.mpr ⟨𝔍.mpr ⟨Γ _,by rw [𝒿,c,𝓗]⟩,fun ὅ => Ď υ (m.mp ὅ).2⟩
  have d : Þ compl (↑A : Set (Ò ι)) := fun _ _ _ _ h => compl_injective h
  have 𝖚 : A.card ≤ 10 := by
    have 𝕢 : A.card ≤ (Finset.univ.powersetCard 3 \ A).card :=
      (card_image_of_injOn d).symm.trans_le (𝒹 B)
    have h2 : (Finset.univ.powersetCard 3 \ A).card = 20 - A.card := by
      rw [𝔲 (filter_subset _ _),𝕖,show (Υ : Ò ι).card = 6 by simpa using c]; norm_num [Nat.choose]; rfl
    omega
  have ὃ : ∑ P ∈ (Υ : Ò ι).powersetCard 2, (A.filter (P ⊆ ·)).card = 3 * A.card := by
    simp_rw [card_filter]; rw [sum_comm]
    calc ∑ U ∈ A, ∑ P ∈ (Υ : Ò ι).powersetCard 2, (if P ⊆ U then (1:ℕ) else 0)
        = ∑ U ∈ A, (U.powersetCard 2).card := į rfl fun U _ => by
          rw [← card_filter]; congr 1; ext P; simp only [Λ,𝔍,Γ,true_and]; tauto
      _ = 3 * A.card := by
          rw [į rfl fun U G => by rw [𝕖,(m.mp G).1]]; simp [𝓪]
  have ņ : 30 ≤ ∑ P ∈ (Υ : Ò ι).powersetCard 2, (A.filter (P ⊆ ·)).card :=
    (by norm_num [𝕖,show (Υ : Ò ι).card = 6 by simpa using c,Nat.choose] :
      30 = ∑ _P ∈ (Υ : Ò ι).powersetCard 2, 2).trans_le (Ἤ fun P 𝓀 => Ķ (𝔍.mp 𝓀).2)
  have C : A.card = 10 := by omega
  refine ⟨fun U F => ⟨Ď,fun ų => ?_⟩,fun P ħ => ?_⟩
  · have 𝒳 : A.image compl = Finset.univ.powersetCard 3 \ A := 𝓽 B (by
      rw [card_image_of_injOn d,𝔲 (filter_subset _ _),𝕖,
        show (Υ : Ò ι).card = 6 by simpa using c,C]; decide)
    have ũ : Uᶜ ∈ A.image compl := 𝒳.symm ▸ 𝓰.mpr ⟨𝔍.mpr ⟨Γ _,by rw [𝒿,c,F]⟩,fun h => ų (m.mp h).2⟩
    obtain ⟨V,Ω,𝔊⟩ := ĳ.mp ũ
    exact (compl_injective 𝔊) ▸ (m.mp Ω).2
  · have 𝕦 : (A.filter (P ⊆ ·)).card = 2 := ((sum_eq_sum_iff_of_le fun Q 𝓚 => Ķ (𝔍.mp 𝓚).2).mp
      (by rw [ὃ,C]; norm_num [𝕖,show (Υ : Ò ι).card = 6 by simpa using c,Nat.choose])
      P (𝔍.mpr ⟨Γ _,ħ⟩)).symm
    rw [← 𝕦]
    refine card_bij (fun w _ => insert w P) (fun w g => ?_) (fun w g v _ z => ?_) (fun U G => ?_)
    · obtain ⟨g,Ψ⟩ := Λ.mp g
      exact Λ.mpr ⟨m.mpr ⟨by rw [𝖘 (ž.mp g),ħ],Ψ⟩,subset_insert _ _⟩
    · exact (𝓁.mp (z ▸ mem_insert_self w P)).resolve_right (ž.mp (Λ.mp g).1)
    · obtain ⟨G,Ὀ⟩ := Λ.mp G; obtain ⟨F,Ψ⟩ := m.mp G
      obtain ⟨w,g⟩ := 𝔧.mp (by rw [𝔲 Ὀ,F,ħ] : (U \ P).card = 1)
      have 𝓙 : w ∈ U \ P := by rw [g]; simp
      have z : insert w P = U := by simpa only [g,Finset.singleton_union] using Finset.sdiff_union_of_subset Ὀ
      exact ⟨w,Λ.mpr ⟨ž.mpr (𝓰.mp 𝓙).2,z ▸ Ψ⟩,z⟩

theorem h2 : ∀ U : Fin 10 → Set (EuclideanSpace ℝ (Fin 4)),
    (∀ x, ‖x‖ = 1 → ∃ i, x ∈ U i) →
    (∀ i, ∃ b : ℝ, b < 2 ∧ ∀ x ∈ U i, ∀ y ∈ U i,
      ‖x‖ = 1 → ‖y‖ = 1 → 2*(1-⟪x,y⟫^2) ≤ b) →
    ∃ T Q : (Finset (Fin 10) → Prop), (
      (∀ S, Q S → S.card = 4) ∧
      (∀ S U, Q S → U ⊆ S → U.card = 3 → T U) ∧
      (∀ U, T U → ∃ S, Q S ∧ U ⊆ S) ∧
      (∀ S U, Q S → U ⊆ S → U.card = 3 →
      ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S) ∧
      (∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
      (T U ↔ ¬ T (Sᶜ \ U))) ∧
      (∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
      ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)) ∧ ∃ S, Q S := by
  intro U Ĵ ŀ
  have Ŝ : ᾣ := ⟨fun i => Ŀ '' (U i ∩ {x : η | ‖x‖ = 1}),
    by rintro i _ ⟨x,z,rfl⟩; exact ⟨x,z.2,rfl⟩,
    by rintro _ ⟨x,z,rfl⟩; obtain ⟨i,l⟩ := Ĵ x z; exact 𝓚.mpr ⟨i,x,⟨l,z⟩,rfl⟩,
    fun i => by
      obtain ⟨b,Ū,D⟩ := ŀ i
      refine ὁ (diam_le_of_forall_dist_le (𝓱 (max b 0)) ?_)
        (Real.sqrt_lt_sqrt (by positivity) (max_lt Ū (by norm_num)))
      rintro _ ⟨x,z,rfl⟩ _ ⟨y,𝖛,rfl⟩
      have := D x z.1 y 𝖛.1 z.2 𝖛.2; have := ᾧ x y z.2 𝖛.2; have := Real.sq_sqrt (le_max_right b 0)
      nlinarith [le_max_left b 0,𝓱 (max b 0),dist_nonneg (x := Ŀ x) (y := Ŀ y)]⟩
  obtain ⟨f,O⟩ := pX Ŝ
  let T (s : Finset (Fin 10)) := s.card = 3 ∧ ł f s
  let Q (s : Finset (Fin 10)) := s.card = 4 ∧ ł f s
  have M {W} (H : ł f W) : ∃ I : Finset (Fin 10), I.card = 4 ∧ ł f I ∧ W ⊆ I := by
    obtain ⟨w,L,a⟩ := H; obtain ⟨u,J,b,c⟩ := O.p9 L
    exact ⟨đ f u,c,⟨u,J,Ì _⟩,a.trans b⟩
  have Y {S : Finset (Fin 10)} (Œ : S.card = 4) (ġ : ł f S) :
      (∀ W ⊆ Sᶜ, W.card = 3 → (ł f W ↔ ¬ ł f (Sᶜ \ W))) ∧
      (∀ P ⊆ Sᶜ, P.card = 2 → ((Sᶜ \ P).filter fun w => ł f (insert w P)).card = 2) := by
    obtain ⟨w,L,t⟩ := ġ; obtain ⟨e,he⟩ := ὥ 3 L
    let C : Finset (Fin 10) := Sᶜ
    let g : Ð 3 → C → ℝ := fun x i => f (e x) i.val
    have Ľ : C.card = 6 := by dsimp [C]; rw [𝒿,𝒽,Œ]
    have ś := ((O.ᾀ e).ᾁ C fun x z i l => Ň (Ű fun Ţ => O.𝒦 w (e x) L (by simpa using z)
      (he x) i ⟨(ĵ _ _ _).mp (t (by simpa [C] using l)),Ţ⟩) (O.ý _ (by simpa using z) i)).kZ (by simpa using Ľ)
    let m (W : Finset (Fin 10)) : Finset C := W.subtype (· ∈ C)
    have R {W} (H : W ⊆ C) : (m W).card = W.card := by
      rw [card_subtype,filter_true_of_mem fun _ l => H l]
    have F (W) : m (C \ W) = (m W)ᶜ := by ext i; simp [m,i.2]
    have N {W} (o : W ⊆ C) (H : ł g (m W)) : ł f W := by
      obtain ⟨x,z,a⟩ := H
      exact ⟨e x,by simpa using z,fun i l => (ĵ _ _ _).mpr ((ĵ _ _ (⟨i,o l⟩ : C)).mp (a (mem_subtype.mpr l)))⟩
    have Ķ {W} (H : ł f W) : ¬ ł f (C \ W) := fun ⟨v,Μ,Ę⟩ => by
      obtain ⟨u,J,b⟩ := H
      obtain ⟨i,l⟩ := O.fQ (n := 3) (by decide) ![w,u,v] fun j => by fin_cases j <;> simp [L,J,Μ]
      by_cases Ā : i ∈ S
      · exact l 0 (t Ā)
      by_cases þ : i ∈ W
      · exact l 1 (b þ)
      exact l 2 (Ę (𝓰.mpr ⟨ž.mpr Ā,þ⟩))
    have İ {W} (o : W ⊆ C) (B : W.card = 3) : ł g (m W) ↔ ł f W :=
      ⟨N o,fun H => (ś.1 (m W) (by rw [R o,B])).mpr (by rw [← F]; exact fun y => Ķ H (N ᾎ y))⟩
    refine ⟨fun W o B => ?_,fun P G A => ?_⟩
    · rw [← İ o B,← İ ᾎ (by rw [𝔲 o,Ľ,B]),F]; exact ś.1 (m W) (by rw [R o,B])
    · have Ď {i : C} (l : i ∉ m P) : ł g (insert i (m P)) ↔ ł f (insert i.val P) := by
        have r : i.val ∉ P := by simpa only [m,Ù] using l
        simpa only [show m (insert i.val P) = insert i (m P) by ext j; simp only [m,Ù,𝓁,ἰ]]
          using İ (ἴ i.2 G) (by rw [𝖘 r,A])
      refine (card_bij (fun i _ => i.val) (fun i l => ?_) (fun _ _ _ _ hij => 𝒻 hij) (fun i l => ?_)).symm.trans
        (ś.2 (m P) (by rw [R G,A]))
      · obtain ⟨r,u⟩ := Λ.mp l; have Z := ž.mp r
        exact Λ.mpr ⟨𝓰.mpr ⟨i.2,by simpa only [m,Ù] using Z⟩,(Ď Z).mp u⟩
      · obtain ⟨v,u⟩ := Λ.mp l; obtain ⟨v,r⟩ := 𝓰.mp v
        have Z : (⟨i,v⟩ : C) ∉ m P := by simpa only [m,Ù] using r
        exact ⟨⟨i,v⟩,Λ.mpr ⟨ž.mpr Z,(Ď Z).mpr u⟩,rfl⟩
  obtain ⟨Ŵ,Ĉ,𝓅,_⟩ := M ⟨EuclideanSpace.single 0 1,by simp,Finset.empty_subset _⟩
  refine ⟨T,Q,⟨fun _ q => q.1,fun _ _ q D p => by obtain ⟨u,J,Ż⟩ := q.2; exact ⟨p,u,J,D.trans Ż⟩,
    fun _ hU => by obtain ⟨S,b,c,d⟩ := M hU.2; exact ⟨S,⟨b,c⟩,d⟩,fun S U q D p => ?_,
    fun S U q ħ p => ?_,fun S P q G A => ?_⟩,Ŵ,Ĉ,𝓅⟩
  · obtain ⟨w,L,𝕨⟩ := q.2
    have ı : (Sᶜ : Finset (Fin 10)).Nonempty := 𝔀.mp (by rw [𝒿,𝒽,q.1]; decide)
    let : ć ↥(Sᶜ : Finset (Fin 10)) := ı.to_subtype
    obtain ⟨u,J,d,e⟩ := O.q4 (k := 3) (by decide) (by decide) (by decide) q.1 D p
      (fun u J Δ => (𝓽 Δ (by rw [q.1]; exact O.h6 J)).symm) L fun i l => (ĵ f w i).mp (𝕨 l)
    obtain ⟨S',g,h,j⟩ := M ⟨u,J,Ì _⟩
    exact ⟨S',⟨g,h⟩,d.trans j,fun he => e (he ▸ j)⟩
  · have Ż : (Sᶜ \ U).card = 3 := by rw [𝔲 ħ,𝒿,𝒽,q.1,p]
    simpa only [T,p,Ż,true_and] using (Y q.1 q.2).1 U ħ p
  · refine (Ć card (by ext w; simp only [T,Λ]; exact ⟨fun h => ⟨h.1,h.2.2⟩,
      fun h => ⟨h.1,by rw [𝖘 (𝓰.mp h.1).2,A],h.2⟩⟩)).trans ((Y q.1 q.2).2 P G A)

end
end OMA_BorsukH2

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H2 :=
  OMA_BorsukH2.h2
